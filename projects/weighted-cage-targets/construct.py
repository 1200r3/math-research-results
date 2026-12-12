"""Construct a weighted graph with a prescribed number of weight-five cycles."""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import sys

from verify import verify

BLOCKS = json.loads(Path(__file__).with_name("blocks.json").read_bytes())
LIGHT = (0, 1, 3)
# Counts of non-backtracking three-step paths by signed displacement.
COST = {-3: 1, -2: 2, -1: 2, 2: 3, 4: 2, 5: 1, 6: 1}
WIDTH = 11


def recipe(n):
    if type(n) is not int or n < 34 or n % 2:
        raise ValueError("expected even n >= 34")
    base = n if n < 144 else 120 + (n - 120) % 24
    return BLOCKS["recipes"][str(base)], (n - base) // 24


def bounds(n):
    """Inclusive range of guaranteed cycle counts, without allocating a graph."""
    row, copies = recipe(n)
    baseline = 3 * n * (n - 12) // 2
    return baseline, baseline + row["high"] + 40 * copies


@lru_cache(maxsize=24)
def window(m, shift):
    costs = {d % m: w for d, w in COST.items()}
    weights = []
    for i in range(WIDTH):
        delta = [(shift + j - i) % m for j in range(WIDTH)]
        weights.append([None if d in LIGHT else costs.get(d, 0) for d in delta])
    # Bit k denotes a legal completion of score k on the remaining columns.
    dp = [1] + [0] * ((1 << WIDTH) - 1)
    for mask in range(1, len(dp)):
        row = weights[WIDTH - mask.bit_count()]
        for j, cost in enumerate(row):
            bit = 1 << j
            if mask & bit and cost is not None:
                dp[mask] |= dp[mask ^ bit] << cost
    return weights, dp


def prefix(m, shift, target):
    if not 0 <= target <= 3 * WIDTH:
        return None
    weights, dp = window(min(m, 22), shift)
    if not (dp[-1] >> target) & 1:
        return None
    mask = len(dp) - 1
    pairs = []
    for i, row in enumerate(weights):
        for j, cost in enumerate(row):
            bit = 1 << j
            if (mask & bit and cost is not None and cost <= target
                    and (dp[mask ^ bit] >> (target - cost)) & 1):
                pairs.append((i, m + (shift + j) % m))
                mask ^= bit
                target -= cost
                break
        else:
            raise ArithmeticError("window reconstruction failed")
    return pairs


def cyclic_matching(m, d):
    if m < 22:
        for shift in (2, 4, 5, 7):
            pairs = prefix(m, shift, d - (m - WIDTH) * COST.get(shift, 0))
            if pairs is not None:
                return pairs + [(i, m + (i + shift) % m) for i in range(WIDTH, m)]
    else:
        # f identity rows after the window, then a zero-score tail.
        for f in range(max(0, (d - 28 + 2) // 3), min(m - WIDTH, d // 3) + 1):
            start = WIDTH + f
            t = m - start
            if t and t < (11 if t % 2 else 8):
                continue
            pairs = prefix(m, 2, d - 3 * f)
            if pairs is None:
                continue
            pairs.extend((i, m + (i + 2) % m) for i in range(WIDTH, start))
            if t % 2:
                for i in range(t):
                    j = start + (i + t // 2) % t
                    pairs.append((start + i, m + (j + 2) % m))
            else:
                for i in range(start, start + t // 2):
                    j = i + t // 2
                    pairs.extend([(i, j), (m + (i + 2) % m, m + (j + 2) % m)])
            return pairs
    raise ArithmeticError("no cyclic matching in promised range")


def assembly(n, d):
    row, copies = recipe(n)
    extra = d - row["low"] - 12 * copies
    edges, pairs, ports, free = [], [], [], []
    offset = 0

    def add(block, matches, left, right):
        nonlocal offset
        edges.extend((offset + u, offset + v) for u, v in block["edges"])
        pairs.extend((offset + u, offset + v) for u, v in matches)
        ports.append([None if x is None else offset + x for x in (left, right)])
        offset += block["n"]

    def cap(size, first):
        block = BLOCKS["caps"][str(size)]
        free.append(offset + block["free"])
        p = block["port"]
        add(block, block["pairs"], None if first else p, p if first else None)

    if row["caps"]:
        cap(row["caps"][0], True)
    for size in row["tiles"] + [24] * copies:
        block = BLOCKS["tiles"][str(size)]
        matches = block["matches"]
        lo, hi = min(map(int, matches)), max(map(int, matches))
        gain = min(extra, hi - lo)
        extra -= gain
        add(block, matches[str(lo + gain)], *block["ports"])
    if row["caps"]:
        cap(row["caps"][1], False)
        pairs.append(tuple(free))
    else:
        edges.append((ports[-1][1], ports[0][0]))
    edges.extend((a[1], b[0]) for a, b in zip(ports, ports[1:]))
    if extra or offset != n:
        raise ArithmeticError("inconsistent assembly recipe")
    return edges, pairs


def construct(n, cycles):
    """Return a sparse certificate for a prescribed total N5."""
    lo, hi = bounds(n)
    if type(cycles) is not int or not lo <= cycles <= hi:
        raise ValueError(f"outside guaranteed interval [{lo}, {hi}]. No impossibility claimed.")
    d = cycles - lo
    m = n // 2
    if d <= 3 * m - 5:
        edges = [(i, m + (i + s) % m) for i in range(m) for s in LIGHT]
        pairs = cyclic_matching(m, d)
    else:
        edges, pairs = assembly(n, d)
    return {"n": n, "N5": cycles, "D": d, "light_edges": edges, "residual_matching": pairs}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    group = cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--range", action="store_true", help="print guaranteed inclusive N5 range")
    group.add_argument("--cycles", type=int, help="target N5")
    group.add_argument("--excess", type=int, help="target D above the baseline")
    cli.add_argument("-o", "--output", type=Path, help="new JSON file, defaults to stdout")
    args = cli.parse_args()
    try:
        a, b = bounds(args.n)
        if args.range:
            result = {"n": args.n, "N5": [a, b], "D": [0, b - a]}
        else:
            result = construct(args.n, args.cycles if args.cycles is not None else a + args.excess)
            verify(result)
        line = json.dumps(result, separators=(",", ":")) + "\n"
        if args.output:
            with args.output.open("x", encoding="utf-8") as out:
                out.write(line)
        else:
            sys.stdout.write(line)
    except (ValueError, OSError) as exc:
        cli.error(str(exc))

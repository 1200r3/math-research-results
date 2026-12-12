"""Count cycles directly, independently of the constructor and block tables."""
import argparse
import json
from pathlib import Path


def verify(obj):
    n = obj["n"]
    if type(n) is not int or n < 12 or n % 2:
        raise ValueError("invalid order")
    if len(obj["light_edges"]) != 3*n//2 or len(obj["residual_matching"]) != n//2:
        raise ValueError("bad edge counts")

    def endpoints(key):
        for u, v in obj[key]:
            if any(type(x) is not int or not 0 <= x < n for x in (u, v)) or u == v:
                raise ValueError("invalid pair")
            yield u, v

    adj = [set() for _ in range(n)]
    for u, v in endpoints("light_edges"):
        adj[u].add(v)
        adj[v].add(u)
    if any(len(neighbors) != 3 for neighbors in adj):
        raise ValueError("light graph must be simple and cubic")
    seen, stack = {0}, [0]
    while stack:
        for v in adj[stack.pop()] - seen:
            seen.add(v)
            stack.append(v)
    if len(seen) != n:
        raise ValueError("disconnected light graph")
    mate = {}
    for u, v in endpoints("residual_matching"):
        if u in mate or v in mate:
            raise ValueError("matching repeats a vertex")
        mate[u], mate[v] = v, u

    second, excluded = [], []
    for u in range(n):
        ball = {u} | adj[u]
        for v in adj[u]:
            ball.update(adj[v])
        if len(ball) != 10:
            raise ValueError("light triangle or quadrangle")
        if mate[u] in ball:
            raise ValueError("matched endpoints too close")
        second.append(ball - adj[u] - {u})
        excluded.append(ball | {mate[u]})

    incidence = one = two = 0
    for u, v in obj["light_edges"]:
        incidence += len(second[u] & second[v])
        two += n - len(excluded[u] | excluded[v])
    for u in range(n):
        for x in adj[u]:
            for y in adj[x] - {u}:
                for v in adj[y] - {x}:
                    if u < v and v not in excluded[u]:
                        one += 1
    if incidence % 5:
        raise ValueError("inconsistent pentagon count")
    zero = incidence // 5
    total = zero + one + two
    d = total - 3*n*(n-12)//2
    if (type(obj["N5"]) is not int or type(obj["D"]) is not int
            or total != obj["N5"] or d != obj["D"] or total == 0):
        raise ValueError(f"direct count gives N5={total}, D={d}")
    return {"n": n, "N5": total, "D": d, "by_heavy_edges": [zero, one, two]}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("certificate", type=Path)
    try:
        print(json.dumps(verify(json.loads(cli.parse_args().certificate.read_bytes()))))
    except (ValueError, TypeError, KeyError, OSError) as exc:
        cli.error(str(exc))

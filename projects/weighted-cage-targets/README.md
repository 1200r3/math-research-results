# Weighted cages by target cycle count · P01

Give an even order and a desired number of shortest cycles. Get a graph, with a separate checker that recounts the cycles. Python 3.10+ and the standard library suffice. Run from this directory.

```sh
python construct.py 130 --range
python construct.py 130 --cycles 23226 -o graph.json
python verify.py graph.json
python construct.py 34 --excess 55 -o another.json
python test_targets.py --full
```

At 130 vertices the guaranteed interval is **23,010 to 23,226**. For the upper endpoint the checker counts 56 cycles with zero heavy edges, 340 with one and 22,830 with two. Omit `-o` to write JSON to stdout. Existing files are never overwritten.

**中文使用说明**　指定偶数点数和最短圈总数即可造图。先用 `--range` 查保证范围，输入总数用 `--cycles`，输入相对基准的增量用 `--excess`。验证器只需图文件，独立按三种圈型计数。超出范围只表示本程序不保证构造，不能据此断定无解。

## Guarantee

For every even n ≥ 34, let B = 3n(n−12)/2. The tool constructs every integer target N₅ = B + D with 0 ≤ D ≤ H(n). The exact **software coverage** H(n) is given by `bounds(n)` minus the baseline. For 34 ≤ n < 120 the recipes guarantee at least 3n/2 + 3. At n = 34 they cover D = 0 through 55. For n ≥ 120 the endpoint is (5n − c)/3.

| n mod 12 | 0 | 2 | 4 | 6 | 8 | 10 |
|---|---:|---:|---:|---:|---:|---:|
| c | 0 | −2 | −1 | 0 | 1 | 2 |

The graph uses labels 0 through n−1. `light_edges` have weight 1 and form a connected simple cubic graph L of ordinary girth at least five. All pairs at light distance at least three **except** `residual_matching` are the weight-2 edges. Matching pairs are absent. Each vertex has n−11 heavy neighbors. N₅ counts undirected simple cycles of total weight five once each. This sparse representation takes linear space in machine words. Generating and checking use O(n) bounded-degree operations, without listing all heavy edges.

## Evidence and scope

- [Construction and counting argument](METHOD.md) · [Finite certificates](blocks.json) · [Verifier](verify.py)
- `python test_targets.py --full` checks 8,346 constructed graphs, including every promised target at every even n from 34 through 144, plus selected larger cases. It also checks the tile tables and invalid inputs.
- The [weighted-cage model](https://doi.org/10.1016/j.dam.2025.12.047) and [fixed-order generation](https://xamanek.izt.uam.mx/map/sup/wcages/) are prior work. This tool targets a specified cycle count directly. The [unweighted pentagon problem](https://arxiv.org/abs/2601.20988) involves a different objective.
- This is constructive software with executable checks. It does not certify upper bounds, the full spectrum in general, the limiting density, worldwide priority or formal proof acceptance.

Version 1.0.0 · AI-assisted implementation and testing. Code and program tables follow the repository MIT license. Prose is CC BY 4.0.

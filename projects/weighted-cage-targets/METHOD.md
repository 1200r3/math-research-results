# Why the construction works

## Counting

Each closed light ball of radius two has 10 vertices because L is cubic and has no triangles or quadrangles. The matching M removes one more possible neighbor per vertex. Thus the heavy degree is n−11. A heavy edge cannot close a light two-step path. No cycle has weight less than five.

Let p be the number of light pentagons and w the number of unoriented three-edge light paths whose ends form a pair of M. The cycle count is

    N₅ = 3n(n−12)/2 + p + w.

Indeed there are 6n unoriented nonbacktracking light paths of length three. Exactly 5p close by a two-step path, and w end on M, leaving 6n−5p−w cycles with one heavy edge. For a light edge uv the two radius-two balls intersect in the six vertices of the closed neighborhoods of u and v, plus one vertex per pentagon through uv. Add each center's mate to its ball. Over all uv this adds 2w to the sum of intersection sizes, once at each end of each matched three-step path. Each enlarged ball has size 11. By inclusion-exclusion, the total number of common heavy neighbors over light edges is 3n(n−16)/2 + 5p + 2w. Add the p all-light cycles and simplify.

The checker computes these three counts directly. For each light edge, intersect the two distance-two spheres to count pentagons through it. Divide the total by five. Test three-step paths for a closing heavy edge, keeping one orientation. Finally subtract the union size of the two enlarged balls from n for each light edge. This needs neither the displayed identity nor the recipe tables to compute N₅.

## Low scores

Put m=n/2. Join left i to right i+s modulo m for s in {0,1,3}. Shifts 0 and 1 give connectivity. All six nonzero ordered differences are distinct modulo m, excluding quadrangles. Here p=0. A cross-pair has multiplicity given by displacements a−b+c with a,b,c light shifts and a≠b, b≠c. The nonzero costs are

    displacement   -3 -2 -1  2  4  5  6
    paths           1  2  2  3  2  1  1

Permute the first 11 columns of a shifted matching. The bitset recurrence in `window` tries every remaining legal column for the current row and shifts the completion bitset by the cost. For m=17 through 21, trying shifts 2,4,5,7 with all outside rows fixed covers 0 through 3m−5 by finite test.

For m≥22 use shift 2. Window displacements lie in [−8,12], so their costs and legality are independent of m. The finite recurrence gives all costs 0 through 28. After the window leave f rows at shift 2 (cost 3 each) and use a zero-cost tail of size t=m−11−f on each side. Allow t=0, even t≥8 or odd t≥11. For even t pair opposite positions within each side, separated by at least four in both circular directions. For odd t rotate the remaining columns by floor(t/2), giving displacements 2+floor(t/2) and 2−ceil(t/2), both legal and of cost zero even modulo m. As t ranges from 0 to m−11, consecutive allowed sizes differ by at most eight. Thus [3f,3f+28] covers without gaps from 0 through 3m−5.

## Higher scores

Each tile in `blocks.json` has two degree-two ports at distance at least four. Its other vertices have degree three. The table gives internal matchings for a consecutive interval of scores p+w. The test closes two copies in a ring to check every stored score, together with the port distance. The caps have one port and one unmatched vertex each.

Connect the tiles around a ring of at least two, or between two caps with at least one intervening tile. In the capped case pair the two free vertices. That pair is farther apart than three. Seams are bridges in the path. On a ring a cycle using a seam must traverse every tile. Consequently all pentagons and all scoring paths for internal pairs remain internal, and the pair distances stay legal. Integer intervals add, so distributing extra score greedily realizes every intermediate value.

The 55 base recipes for even n from 34 through 142 are finite certificates. Check their endpoints, including the overlap with the low scores, using `test_targets.py --full`. For n≥144 start at the unique even b in [120,142] congruent to n modulo 24. Each additional 24-tile contributes [12,40]. The low-score endpoint rises by 36, preserving overlap. The high endpoint rises by 40, preserving 5n−3H(n). This proves the stated guarantee for every larger even order.

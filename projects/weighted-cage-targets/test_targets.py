"""Run with python -m unittest -v. Add --full when running this file directly."""
import sys
import unittest
from construct import BLOCKS, bounds, construct, prefix
from verify import verify

FULL = "--full" in sys.argv


class Targets(unittest.TestCase):
    def test_window(self):
        for d in range(29):
            self.assertIsNotNone(prefix(22, 2, d))

    def test_blocks(self):
        for name, b in BLOCKS["tiles"].items():
            scores = sorted(map(int, b["matches"]))
            self.assertEqual(scores, list(range(scores[0], scores[-1]+1)))
            n = int(name)
            a, z = b["ports"]
            # Two identical copies close into a ring. Check each stored matching.
            edges = b["edges"] + [(x+n, y+n) for x, y in b["edges"]] + [(a, z+n), (z, a+n)]
            for score in scores:
                pairs = b["matches"][str(score)]
                verify(dict(n=2*n, light_edges=edges, D=2*score, N5=3*n*(2*n-12)+2*score,
                            residual_matching=pairs+[(x+n, y+n) for x, y in pairs]))
            neighbors = {a}
            for _ in range(3):
                neighbors |= {v for x, y in b["edges"] for u, v in [(x,y),(y,x)] if u in neighbors}
            self.assertNotIn(z, neighbors)

    def test_recipes(self):
        corrections = [0, -2, -1, 0, 1, 2]
        for n in range(34, 144, 2):
            row = BLOCKS["recipes"][str(n)]
            cap_scores = sum(BLOCKS["caps"][str(k)]["score"] for k in row["caps"])
            scores = [list(map(int, BLOCKS["tiles"][str(k)]["matches"])) for k in row["tiles"]]
            self.assertEqual(sum(row["tiles"] + row["caps"]), n)
            self.assertEqual(row["low"], cap_scores + sum(map(min, scores)))
            self.assertEqual(row["high"], cap_scores + sum(map(max, scores)))
            self.assertLessEqual(row["low"], 3*n//2-4)
            self.assertGreaterEqual(row["high"], 3*n//2+3)
            if n >= 120:
                self.assertEqual(3*row["high"], 5*n-corrections[(n%12)//2])

    def test_construct(self):
        count = 0
        for n in [*range(34, 144, 2), 144, 166, 240, 1000]:
            a, b = bounds(n)
            selected = {a, a+1, a+3*n//2-5, a+3*n//2-4, b-1, b}
            if (FULL and n <= 144) or n < 44:
                selected = range(a, b+1)
            for target in selected:
                obj = construct(n, target)
                self.assertEqual(verify(obj)["N5"], target)
                count += 1
        print(f"Verified {count} graph certificates")

    def test_invalid(self):
        for n in (32, 35, 34.0):
            with self.assertRaises(ValueError):
                bounds(n)
        a, b = bounds(34)
        for target in (a-1, b+1, float(a)):
            with self.assertRaises(ValueError):
                construct(34, target)
        obj = construct(34, b)
        with self.assertRaises(ValueError):
            verify(dict(obj, N5=a))
        obj["residual_matching"][0] = obj["light_edges"][0]
        with self.assertRaises(ValueError):
            verify(obj)


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]], verbosity=2)

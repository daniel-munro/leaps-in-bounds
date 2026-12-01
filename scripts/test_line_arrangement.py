"""Regression cases for the line-arrangement covectors and canonical form."""
import hashlib
import unittest

from certificates.families.line_arrangement import arrangement_covectors, arrangement_type


class LineArrangementTest(unittest.TestCase):
    def test_simultaneous_crossing_and_parallel_line(self):
        lines = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 2)]
        # For this arrangement every vertex, edge and face meets the half-unit
        # grid in the rectangle [-4, 4] x [-6, 6]. Use integer coordinates
        # scaled by two to evaluate those signs independently.
        def sign(x):
            return (x > 0) - (x < 0)

        expected = {
            tuple(sign(a*x + b*y - 2*c) for a, b, c in lines)
            for x in range(-8, 9) for y in range(-12, 13)
        }
        self.assertEqual(arrangement_covectors(lines), expected)

    def test_balanced_ternary_cutoff(self):
        expected = {
            40: "795bc7ee4942924358958c70af9ba00bcb9117bbc8ebf60b3946c386dcc56c2d",
            41: "94c8c26707802a3ddfce092a155a5b3072ef9e78d6088e080a20b83c6287b66b",
        }
        for n, digest in expected.items():
            with self.subTest(n=n):
                # The two unbounded faces exercise the extreme signed keys.
                lines = [(1, 0, i) for i in range(n)]
                form = arrangement_type(lines)
                self.assertEqual(hashlib.sha256(repr(form).encode()).hexdigest(), digest)
                self.assertEqual(form, arrangement_type([(-a, -b, -c) for a, b, c in reversed(lines)]))


if __name__ == "__main__":
    unittest.main()

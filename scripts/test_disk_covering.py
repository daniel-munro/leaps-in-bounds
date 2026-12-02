"""Regression tests for exact coverage, including tight and degenerate cases."""
from itertools import product
import unittest

from certificates.errors import CertificateError
from certificates.families.disk_covering import disk_covering_check_witness, signed_root_sum
from certificates.values import Radical

def verify(points, radius, fmt='voronoi'):
    data = '\n'.join(f'{x}, {y}' for x, y in points)
    disk_covering_check_witness({'n':len(points)}, 'upper', radius,
        {'witness':{'format':fmt, 'data':data}})

class Coverage(unittest.TestCase):
    def test_quadratic_comparisons(self):
        for a,b,q in product(range(-2,3),range(-2,3),range(5)):
            exact = signed_root_sum(*(Radical({1:x}) for x in (a,b,q)))
            v = a + b*q**.5
            self.assertEqual(exact, int(v>0)-int(v<0))

    def test_single_and_duplicate_centers(self):
        verify([(0,0)], 1)
        verify([(0,0),(0,0)], 1)
        verify([(1,0)], 2)
        with self.assertRaises(CertificateError):
            verify([(1,0)], '1.999')

    def test_rational_four(self):
        points = list(product(['0.5','-0.5'], repeat=2))
        verify(points, r'\frac{\sqrt{2}}{2}')
        with self.assertRaises(CertificateError):
            verify(points, '0.70710678')
        verify(points, '0.708', 'points')

    def test_uncovered_interior(self):
        points = [(1,0),(-1,0),(0,1),(0,-1)]
        with self.assertRaisesRegex(CertificateError, 'uncovered circumcenter'):
            verify(points, '0.9')
        verify(points, 1)

    def test_collinear_boundary_gap(self):
        with self.assertRaises(CertificateError):
            verify([(1,0),(-1,0)], '1.4')
        verify([(1,0),(-1,0)], r'\sqrt{2}')

    def test_nine_disk_tight_cover(self):
        t = r'\frac{\sqrt{2}}{2}'
        axis = [(t, '1-'+t), ('-'+t, '1-'+t), (t, '-1+'+t), ('-'+t, '-1+'+t)]
        points = [(0,0)] + axis + [(y,x) for x,y in axis]
        verify(points, r'\sqrt{2}-1')
        with self.assertRaises(CertificateError):
            verify(points, '0.41421356')
        # A tiny rational displacement opens a gap at the claimed sharp radius.
        points[1] = (t+'+0.00000001', '1-'+t)
        with self.assertRaises(CertificateError):
            verify(points, r'\sqrt{2}-1')

if __name__ == '__main__':
    unittest.main()

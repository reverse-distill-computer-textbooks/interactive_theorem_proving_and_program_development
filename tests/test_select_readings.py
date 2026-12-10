from itertools import product
import unittest

from examples.select_readings import select_readings


class StableSelection(unittest.TestCase):
    def test_fixed_case_keeps_order_and_duplicates(self):
        self.assertEqual(select_readings([2, 7, 5, 2, 9, 5]), [7, 5, 9, 5])

    def test_finite_lists_and_every_split(self):
        for n in range(8):
            for xs in product((4, 5, 9), repeat=n):
                out = select_readings(xs)
                self.assertEqual(select_readings(out), out)
                for k in range(n + 1):
                    self.assertEqual(
                        select_readings(xs[:k]) + select_readings(xs[k:]),
                        out,
                    )

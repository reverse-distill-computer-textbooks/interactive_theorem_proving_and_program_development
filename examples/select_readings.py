"""Stable selection, corresponding to the checked Rocq function."""
from collections.abc import Iterable


def select_readings(values: Iterable[int]) -> list[int]:
    return [v for v in values if v >= 5]


if __name__ == "__main__":
    print(*select_readings([2, 7, 5, 2, 9, 5]))

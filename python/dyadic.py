"""Outward-rounded dyadic intervals, including all intermediate arithmetic."""

from math import isqrt
from os import environ

PRECISION = int(environ.get("PRISMATOID_PRECISION", "100"))
if PRECISION < 40:
    raise ValueError("Use at least 40 bits of fractional precision")
UNIT = 1 << PRECISION


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    @classmethod
    def integer(cls, value):
        return cls(value * UNIT, value * UNIT)

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        bounds = (self.lo * other.lo, self.lo * other.hi,
                  self.hi * other.lo, self.hi * other.hi)
        return Interval(min(bounds) // UNIT, -(-max(bounds) // UNIT))

    def __truediv__(self, other):
        assert other.lo > 0, "division requires a strictly positive denominator"
        return self * Interval(UNIT * UNIT // other.hi,
                               -((-UNIT * UNIT) // other.lo))

    def sqrt(self):
        assert self.lo >= 0
        a, b = self.lo * UNIT, self.hi * UNIT
        return Interval(isqrt(a), isqrt(b - 1) + 1 if b else 0)


class Jet:
    """An interval enclosure of a function and of its first derivative."""

    __slots__ = ("value", "derivative")

    def __init__(self, value, derivative):
        self.value, self.derivative = value, derivative

    @classmethod
    def constant(cls, value):
        return cls(value, Interval.integer(0))

    def __add__(self, other):
        return Jet(self.value + other.value, self.derivative + other.derivative)

    def __neg__(self):
        return Jet(-self.value, -self.derivative)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Jet(self.value * other.value,
                   self.derivative * other.value + self.value * other.derivative)

    def __truediv__(self, other):
        value = self.value / other.value
        return Jet(value, (self.derivative - value * other.derivative) / other.value)

    def sqrt(self):
        value = self.value.sqrt()
        return Jet(value, self.derivative / (value + value))

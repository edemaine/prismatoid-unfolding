"""Exact planar developments for rational polygon coordinates and squared height."""

from fractions import Fraction
from functools import cmp_to_key, lru_cache
from math import gcd, isqrt


@lru_cache(None)
def square_parts(n):
    """Extract easy square factors; the sign test handles arbitrary residuals."""
    root = isqrt(n)
    if root * root == n:
        return root, 1
    if n > 10**7:
        return 1, n
    square, residual, p = 1, 1, 2
    while p * p <= n:
        count = 0
        while n % p == 0:
            n //= p
            count += 1
        square *= p ** (count // 2)
        if count % 2:
            residual *= p
        p = 3 if p == 2 else p + 2
    return square, residual * n


class Radical:
    """A rational linear combination of square roots of positive integers."""

    def __init__(self, terms):
        self.terms = {k: v for k, v in terms.items() if v}

    @classmethod
    def rational(cls, value):
        return cls({1: value})

    @classmethod
    def sqrt(cls, value):
        s, q = square_parts(value.numerator * value.denominator)
        return cls({q: Fraction(s, value.denominator)})

    def __add__(self, other):
        result = self.terms.copy()
        for k, v in other.terms.items():
            result[k] = result.get(k, 0) + v
        return Radical(result)

    def __sub__(self, other):
        return self + other.scale(-1)

    def scale(self, factor):
        return Radical({k: v * factor for k, v in self.terms.items()})

    def __mul__(self, other):
        result = {}
        for a, x in self.terms.items():
            for b, y in other.terms.items():
                common = gcd(a, b)
                k = (a // common) * (b // common)
                result[k] = result.get(k, 0) + common * x * y
        return Radical(result)

    def sign(self):
        if not self.terms:
            return 0
        terms = self.terms
        bits = 32
        while True:
            low = high = 0
            for q, v in terms.items():
                floor = scaled_root(q, bits)
                ceil = floor + (q != 1)
                left, right = v * floor, v * ceil
                low += min(left, right)
                high += max(left, right)
            if low > 0 or high < 0:
                return 1 if low > 0 else -1
            if bits == 32:
                # Terms in the same rational square class can cancel. Once
                # collected, distinct classes are linearly independent.
                terms = collect_square_classes(terms)
                if not terms:
                    return 0
            bits *= 2


@lru_cache(None)
def scaled_root(q, bits):
    return isqrt(q << (2 * bits))


def collect_square_classes(terms):
    result = {}
    for q, v in terms.items():
        for representative in result:
            g = gcd(q, representative)
            a, b = q // g, representative // g
            x, y = isqrt(a), isqrt(b)
            if x*x == a and y*y == b:
                result[representative] += v * Fraction(x, y)
                break
        else:
            result[q] = v
    return {k: v for k, v in result.items() if v}


def edges(face):
    return zip(face, face[1:] + face[:1])


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def overlaps(first, second):
    for source, target in ((first, second), (second, first)):
        for p, q in edges(source):
            v = sub(q, p)
            if all(det(v, sub(r, p)).sign() <= 0 for r in target):
                return False
    return True


def direction_order(a, b):
    def half(v):
        return int(v[1] < 0 or (v[1] == 0 and v[0] < 0))
    if half(a) != half(b):
        return half(a) - half(b)
    cross = det(a, b)
    return (cross < 0) - (cross > 0)


class Prismatoid:
    def __init__(self, bottom, top, height_squared):
        self.h2 = Fraction(str(height_squared))
        if self.h2 <= 0:
            raise ValueError("The squared height must be positive")
        caps = [tuple((Fraction(str(x)), Fraction(str(y))) for x, y in polygon)
                for polygon in (bottom, top)]
        for polygon in caps:
            if len(set(polygon)) != len(polygon) or len(polygon) < 3:
                raise ValueError("Each footprint needs at least three distinct vertices")
            for p, q in edges(polygon):
                if any(det(sub(q, p), sub(r, p)) <= 0 for r in polygon if r not in (p, q)):
                    raise ValueError("Supply strictly convex footprints in counterclockwise order")
        self.xy = caps[0] + caps[1]
        b = tuple(range(len(bottom)))
        a = tuple(range(len(bottom), len(self.xy)))
        self.levels = (0,) * len(b) + (1,) * len(a)
        self.faces = [b[::-1], a]
        self.names = ["B", "A"]
        self.native = {}
        events = {}
        for cap, vertices in enumerate((b, a)):
            for j, (p, q) in enumerate(edges(vertices)):
                dx, dy = sub(self.xy[q], self.xy[p])
                scale = abs(dy or dx)
                events.setdefault((dy / scale, -dx / scale), {})[cap] = (p, q, j)
        for n in sorted(events, key=cmp_to_key(direction_order)):
            sides = events[n]
            i = len(self.faces)
            self.native[i] = tuple(sorted(sides))
            name = "/".join(self.names[c] + str(sides[c][2]) for c in sorted(sides))
            self.names.append(name)
            if len(sides) == 2:
                p, q, _ = sides[0]
                r, s, _ = sides[1]
                face = (p, q, s, r)
            else:
                c, = sides
                p, q, _ = sides[c]
                tip = max(a if c == 0 else b, key=lambda v: dot(n, self.xy[v]))
                face = (p, q, tip) if c == 0 else (q, p, tip)
            self.faces.append(face)
        self.sides = tuple(range(2, len(self.faces)))
        incident = {(a, b): i for i, f in enumerate(self.faces) for a, b in edges(f)}
        self.hinges = {(incident[b, a], i): (a, b) for (a, b), i in incident.items()}
        self.coefficients = lru_cache(None)(self.coefficients)

    def coefficients(self, a, b, c):
        u, v = sub(self.xy[b], self.xy[a]), sub(self.xy[c], self.xy[a])
        d, e = self.levels[b] - self.levels[a], self.levels[c] - self.levels[a]
        norm = dot(u, u) + self.h2 * d * d
        scalar = (dot(u, v) + self.h2 * d * e) / norm
        tilt = (e * u[0] - d * v[0], e * u[1] - d * v[1])
        radicand = det(u, v)**2 + self.h2 * dot(tilt, tilt)
        return scalar, Radical.sqrt(radicand).scale(1 / norm)

    def root(self):
        return {v: (Radical.rational(self.xy[v][0]), Radical.rational(-self.xy[v][1]))
                for v in self.faces[0]}

    def attach(self, parent, position, child):
        a, b = self.hinges[parent, child]
        origin = position[a]
        dx, dy = sub(position[b], origin)
        result = {a: origin, b: position[b]}
        for v in self.faces[child]:
            if v not in result:
                along, across = self.coefficients(a, b, v)
                result[v] = (origin[0] + dx.scale(along) - across * dy,
                             origin[1] + dy.scale(along) + across * dx)
        return result

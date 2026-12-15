"""Select a minimum-change reattachment for a prescribed bridge at one height.

Read JSON from a file or stdin. See README.md for the input and face labels.
Only the Python standard library is required.
"""

import argparse
import json
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

from exact_development import Prismatoid, overlaps


def satisfy(count, forbidden):
    """2-SAT on forbidden pairs of literals; a repeated literal is a unit."""
    graph = [[] for _ in range(2 * count)]
    rev = [[] for _ in graph]
    for a, b in forbidden:
        for p, q in ((a, b ^ 1), (b, a ^ 1)):
            graph[p].append(q)
            rev[q].append(p)
    seen, order = set(), []
    for start in range(len(graph)):
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(graph[start]))]
        while stack:
            p, nxt = stack[-1]
            q = next(nxt, None)
            if q is None:
                order.append(p)
                stack.pop()
            elif q not in seen:
                seen.add(q)
                stack.append((q, iter(graph[q])))
    component = {}
    for i, start in enumerate(reversed(order)):
        if start in component:
            continue
        component[start] = i
        pending = [start]
        while pending:
            for q in rev[pending.pop()]:
                if q not in component:
                    component[q] = i
                    pending.append(q)
    if any(component[2*j] == component[2*j+1] for j in range(count)):
        return None
    return [int(component[2*j+1] > component[2*j]) for j in range(count)]


def complement(sides, path):
    if not path or len(set(path)) != len(path) or not set(path) <= set(sides):
        raise ValueError("The bridge must be a simple path of lateral faces")
    n = len(sides)
    start = sides.index(path[0])
    for step in (1, -1):
        tour = tuple(sides[(start + step*j) % n] for j in range(n))
        if tour[:len(path)] == path:
            return tour[len(path):]
    raise ValueError("The bridge faces must follow the lateral cycle in order")


class Selector:
    def __init__(self, solid, bridge):
        self.solid = solid
        self.arc = complement(solid.sides, bridge)
        if 0 not in solid.native[bridge[0]] or 1 not in solid.native[bridge[-1]]:
            raise ValueError("Supply the bridge in order from the bottom cap to the top cap")
        self.core = (0,) + bridge + (1,)
        self.core_path = {p: self.core[:j+1] for j, p in enumerate(self.core)}
        self.initial = {i: solid.native[i][0] for i in self.arc}
        self.search_nodes = 0
        self.positions = {(0,): solid.root()}
        self.polygon = lru_cache(None)(self.polygon)
        self.collision = lru_cache(None)(self.collision)

    def position(self, path):
        missing = []
        prefix = path
        while prefix not in self.positions:
            missing.append(prefix)
            prefix = prefix[:-1]
        pos = self.positions[prefix]
        for step in reversed(missing):
            pos = self.solid.attach(step[-2], pos, step[-1])
            self.positions[step] = pos
        return pos

    def polygon(self, path):
        pos = self.position(path)
        return tuple(pos[v] for v in self.solid.faces[path[-1]])

    def collision(self, a, b):
        if a[:-1] == b or b[:-1] == a:
            return False
        return overlaps(self.polygon(a), self.polygon(b))

    def test(self, changes):
        """Return a tree, or a set of native roots hitting every possible repair."""
        fixed = self.core_path.copy()
        mutable = set(self.arc) - changes.keys()
        for p in self.arc:
            cap = changes.get(p, self.initial[p])
            if cap is not None:
                fixed[p] = self.core_path[cap] + (p,)
        for a, b in combinations(fixed, 2):
            if self.collision(fixed[a], fixed[b]):
                return None, {a, b} & mutable

        path = (self.core[-2],) + self.arc + (self.core[1],)
        anchors = [j for j, p in enumerate(path) if p in fixed]
        choices, blockers, forbidden = [], set(), []
        for left, right in zip(anchors, anchors[1:]):
            if right == left + 1:
                continue
            lo, hi = path[left], path[right]
            blockers.update((lo, hi))
            for j in range(left + 1, right):
                # Literal 2*i selects the right anchor; 2*i+1 selects the left.
                opts = (fixed[hi] + path[j:right][::-1], fixed[lo] + path[left+1:j+1])
                i = len(choices)
                choices.append(opts)
                if j != left + 1:
                    forbidden.append((2*i + 1, 2*(i-1)))
                for side, option in enumerate(opts):
                    for f, pos in fixed.items():
                        if self.collision(option, pos):
                            lit = 2*i + side
                            forbidden.append((lit, lit))
                            blockers.add(f)
                            break
        for i, j in combinations(range(len(choices)), 2):
            for a, b in product(range(2), repeat=2):
                if self.collision(choices[i][a], choices[j][b]):
                    forbidden.append((2*i+a, 2*j+b))
        assignment = satisfy(len(choices), forbidden)
        if assignment is None:
            return None, blockers & mutable
        paths = list(fixed.values()) + [opts[a] for opts, a in zip(choices, assignment)]
        return sorted(p[-2:] for p in paths if len(p) > 1), set()

    def search(self, budget):
        visited = set()
        pending = [{}]
        while pending:
            changes = pending.pop()
            key = frozenset(changes.items())
            if key in visited:
                continue
            visited.add(key)
            self.search_nodes += 1
            hinges, blockers = self.test(changes)
            if hinges is not None:
                return changes, hinges
            if len(changes) < budget:
                for face in sorted(blockers, reverse=True):
                    alternatives = [None] + [c for c in self.solid.native[face]
                                             if c != self.initial[face]]
                    for cap in reversed(alternatives):
                        next_changes = changes.copy()
                        next_changes[face] = cap
                        pending.append(next_changes)
        return None


def bridges(solid):
    n = len(solid.sides)
    for size in range(1, n + 1):
        for i, first in enumerate(solid.sides):
            if 0 not in solid.native[first]:
                continue
            for step in ((1,) if size == 1 else (1, -1)):
                path = tuple(solid.sides[(i + j*step) % n] for j in range(size))
                if 1 in solid.native[path[-1]]:
                    yield path


def solve(data):
    h2 = data.get("height_squared")
    if h2 is None:
        height = Fraction(str(data["height"]))
        if height <= 0:
            raise ValueError("The height must be positive")
        h2 = height ** 2
    solid = Prismatoid(data["bottom"], data["top"], h2)
    labels = {name: i for i, name in enumerate(solid.names)}
    prescribed = None
    if "bridge" in data:
        prescribed = Selector(solid, tuple(labels[name] for name in data["bridge"]))
    # With several bridges, finish the inexpensive budgets first. Counts
    # measure changes outside each bridge, so the baseline depends on the path.
    shortest = 1 if any(len(s) == 2 for s in solid.native.values()) else 2
    needed = len(prescribed.arc) if prescribed else len(solid.sides) - shortest
    maximum = data.get("max_changes", needed)
    if not isinstance(maximum, int) or maximum < 0:
        raise ValueError("max_changes must be a nonnegative integer")
    states = 0
    for budget in range(min(maximum, needed) + 1):
        selectors = ((prescribed,) if prescribed else
                     (Selector(solid, path) for path in bridges(solid)))
        for selector in selectors:
            if budget > len(selector.arc):
                continue
            previous = selector.search_nodes
            result = selector.search(budget)
            states += selector.search_nodes - previous
            if result is not None:
                changes, hinges = result
                return {"bridge": [solid.names[p] for p in selector.core[1:-1]],
                        "minimum_changes": len(changes),
                        "changed_faces": {solid.names[f]: None if c is None else solid.names[c]
                                          for f, c in sorted(changes.items())},
                        "retained_hinges": [[solid.names[a], solid.names[b]] for a, b in hinges],
                        "states_tested": states}
    return {"bridge": data.get("bridge"), "net_found": False,
            "exhausted_all_choices": maximum >= needed,
            "changes_tested_through": min(maximum, needed),
            "states_tested": states}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON file (default: stdin)")
    args = parser.parse_args()
    if args.input:
        with open(args.input, encoding="utf8") as f:
            data = json.load(f, parse_float=Fraction)
    else:
        data = json.load(sys.stdin, parse_float=Fraction)
    print(json.dumps(solve(data), indent=2))

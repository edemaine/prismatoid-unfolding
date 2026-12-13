"""Reproduce the minimum repairs and the incompatible local choices in the note."""

from fractions import Fraction

from choose_reattachments import Selector, solve
from exact_development import Prismatoid, Radical, det, edges, sub
from verify_bridge_cuts import A, B


def verify():
    if not __debug__:
        raise RuntimeError("The verifier needs assertions enabled")
    data = dict(bottom=B, top=A, height=1, bridge=["B0", "A0"])
    assert not solve(dict(data, max_changes=1))["net_found"]
    result = solve(data)
    assert result["minimum_changes"] == 2
    assert result["changed_faces"] == {"A3": None, "B1": None}
    assert solve(dict(data, bridge=["B2", "A2"]))["minimum_changes"] == 0

    bottom = [(0, 0), (60, -6), (192, 0)]
    top = [(90, 7), (120, -1), (126, -1)]
    solid = Prismatoid(bottom, top, 1)
    number = {name: i for i, name in enumerate(solid.names)}
    selector = Selector(solid, (number["B2"], number["A2"]))
    left = (0, number["B2"], number["A0"])
    right = (0, number["B2"], number["A2"], number["B1"])
    witness = tuple(Radical.rational(Fraction(i)) for i in (105, -16))
    for wing in (left, right):
        assert all(not selector.collision(wing, p) for p in selector.core_path.values())
        for p, q in edges(selector.polygon(wing)):
            signed_area = det(sub(q, p), sub(witness, p))
            assert (signed_area - Radical.rational(58)).sign() > 0
    assert selector.collision(left, right)
    assert selector.search(0) is not None
    print("Certified the two-cut optimum, a zero-change bridge on the same "
          "quadrilaterals, and the six strict overlap signs for the two wings.")


if __name__ == "__main__":
    verify()

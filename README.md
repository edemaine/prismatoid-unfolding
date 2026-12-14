# Edge unfoldings of convex prismatoids

[**Read the paper (PDF)**](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf)
· [**Animate the unfolding**](https://edemaine.github.io/prismatoid-unfolding/)

**Every convex three-dimensional polytope whose vertices lie in two
parallel planes has an edge unfolding.** For two polygonal caps,
prescribe either one as the base. One choice of cuts works for every
positive distance between the planes, for the given footprints.

The [merged manuscript](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf) proves the edge
unfolding theorem, opens the same net continuously, and corrects the
published height bound for arbitrary petal choices. See also the
[Mathematica examples](mathematica/).

The [paper and visualizer workflow](https://github.com/edemaine/prismatoid-unfolding/actions/workflows/paper.yml)
rebuilds the PDF and checks the JavaScript animation on each push to
`main`. Only the PDF and self-contained HTML are published to GitHub
Pages when the repository variable `PUBLISH_PAGES` is `true`.
For offline use, download **paper-and-visualizer** from a successful run, extract
both files together, and open `index.html`. Press **Play** to unfold the
solid one hinge at a time, or drag to rotate it. Switch to **Flat net**
to inspect the cuts. The paper link opens the PDF from the same build.

Choose **Random example** to generate two editable polygons. **Undo**
restores your previous drawing. Or choose **Draw your own** to place
points for B, then select **A** and
place its points. Each polygon is the convex hull of its points. Drag
a point or change the height to update the net. Switch to **3D unfolding**
and press **Play** to animate your prismatoid.

| Question | Where to look |
| --- | --- |
| What is the exact mathematical statement? | [Theorem 1](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#page=1), [Lean definitions](certificates/PrismatoidGraphSpec.lean), [formal proof guide](certificates/FORMAL.md) |
| What if I only know the 3D vertices? | [Appendix B](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=appendix.B), [spatial selector](certificates/unfold_vertices.py), [input format](certificates/README.md#unordered-spatial-vertices) |
| Which edges do I cut? | [Construction](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=subsection.2.1), [selector](certificates/unfold_prismatoid.py) with `--cuts` |
| Why do the petals clear one another? | [Comparison arcs and fans](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=subsection.2.4) |
| Why does the lid clear every petal? | [Lid separation](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=subsection.2.5), including the unmarked triangles and the wide hinge |
| Why must we choose the direction and split carefully? | [Three certified failures and corrections](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=appendix.A) |
| Can the same net be opened continuously? | [Continuous blooming](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=section.3), [one-hinge order and checks](certificates/README.md#opening-the-net) |
| What if I already have a different petal net? | [Two sufficient conditions](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=appendix.C), [test a supplied net](certificates/README.md#starting-with-a-particular-petal-tree) |
| Does every petal choice work for tall prismatoids? | [An overlap above the published threshold and a replacement bound](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=section.4), [exact witness](certificates/verify_tall_petals.py) |
| How can I check the formal proof? | [Lean proof](certificates/PrismatoidBloomAbstract.lean) with Lean and Mathlib 4.35.0, [instructions](certificates/FORMAL.md#continuous-opening) |

## The choice that shortens the bridge

Merge the outward edge normals of the two caps in cyclic order.
A common normal gives a trapezoid. Other normals give triangles on
the edges of one cap or the other. Mark a base edge precisely when
its face is a trapezoid or neighbors a lid-edge triangle.

For a unit normal, score how far the base support line lies past
the lid support line, with sign. Maximize this score **over the
marked base edges**. This restriction guarantees a path to the
lid through just one or two lateral faces. No base face has to move
to another attachment. Each base vertex supplies one cut rib. On
the lid, cut every edge except its chosen hinge. These cuts form
a spanning tree with a path through the lid vertices.

If either choice of base is acceptable, compare the marked scores
from both caps together, reversing the sign when the caps exchange
roles. The opposite triangle is itself marked on the other cap.
Consequently the sum of the two scores in the winning base's frame
is nonnegative. This eliminates the positive-turn case in the
[shorter proof](petal-unfolding.tex).

## Why the choice works

* **Separation of fans.** Each comparison arc begins at a base
  support point. It runs to the developed tip and then outward in
  the normal direction. Arcs of distinct normals cannot intersect
  outside the base. A split in each gap assigns disjoint intervals
  of normals to its two fans. These intervals control whole
  triangles, including their boundaries.
* **Separation from the lid.** An unmarked triangle can extend
  beyond the reference line of the chosen root. A single global
  half-plane estimate would miss it. The two neighboring marks
  bound its projection onto a tilted line. For a fan, use the
  smallest developed angle so far to choose the tilt. The loss in
  projection along the developed edges covers the change in the
  support of the lid.
* **The wide hinge.** Part of the first triangle can pass through
  the initial comparison ray. Every such point lies on the lid
  hinge or a translate of it along the initial normal. All the
  separators used for the other faces still separate that translate.
* **Height.** Only the proof of separation uses the developed
  angles. The scores, walk, splits and physical cuts depend only
  on the two footprints.

## Reproduce Figure 1

Save this input as `figure.json`.

~~~json
{"bottom":[[3,2],[16,15],[3,15]],
 "top":[[1,2],[7,3],[18,10],[15,17],[4,18]]}
~~~

From the project root run

~~~sh
python certificates/unfold_prismatoid.py figure.json --base B --cuts --order --height 1/2 --height 4
~~~

The cap path is `B – B2 – A0 – A`. The triangle `A1` continues
the first fan. Each of the 45 pairs of faces passes the exact
checks at both heights. See the [certificate guide](certificates/README.md)
for input conventions and additional tests. Given only spatial triples, use
`python certificates/unfold_vertices.py input.json --order --check`.

## Scope of the checks

Lean verifies an edge unfolding and a continuous rigid opening for every
convex prismatoid. The proof identifies the actual supporting faces,
gives a disk with exactly the prescribed contacts, and proves that no
new contact forms during opening. It also certifies an all-height choice
of cuts with a caterpillar structure for polygonal caps. The paper
proves the hinge schedule, time bound, and corrected height bound.
The [verification guide](certificates/README.md) describes the Lean checks and
the separate exact-arithmetic tests of the selector and examples.

The [longer bridge proof](prismatoid-unfolding.tex) gives
a separate stopping rule when base triangles are reattached. The
[acute-face examples](acute-petals.tex) refute a stronger
universal-choice claim. A bad choice of petals can overlap even
for a cyclic quadrilateral base with every other face strictly acute.

## Correction to the height bound

The numerical threshold in
[Bian, Demaine and Madhukara, Theorem 1.2](https://erikdemaine.org/papers/Prismatoids_CCCG2021/paper.pdf#page=4)
allows an overlap within one petal. For the two nested triangles in
[the counterexample](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=subsection.4.1), the threshold is
below 398.5. At height 400 the lid overlaps a side triangle for one
of the 18 choices with the outer triangle fixed. For this particular
choice the [last contact](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=appendix.E) occurs at
a height of about 420.04159249. The [interactive close-up](certificates/height-example.html)
shows the overlap and the transition to separation.

Write \(D\) for the joint footprint diameter, \(P\) for the lid perimeter
and \(\Delta\) for the least exterior angle of the base in radians.
All choices are embedded and bloom continuously if
\[
h \ge \max\{\sqrt{1+\sqrt{3/2}}\,D,\ (2D+3P)/\Delta\}.
\]
The [equilateral example](https://edemaine.github.io/prismatoid-unfolding/edge-unfolding.pdf#nameddest=appendix.D) proves
the first coefficient is best possible in this formula. When base
edges are [nearly parallel](tall-petals.tex), a second
sufficient bound is \(\max\{7D,2D+D_A/\Delta\}\) with \(D_A\) the lid
diameter. The leading term \(D_A/\Delta\) is sharp as \(\Delta\) tends to
zero with a positive limiting ratio of diameters. The main existence
proofs work directly for all positive heights.

TeX sources are [prescribed base](prescribed-base.tex),
[continuous opening](blooming.tex), [free choice](petal-unfolding.tex),
[longer bridges](prismatoid-unfolding.tex),
[acute faces](acute-petals.tex), and [the height bound](tall-petals.tex).


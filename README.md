# Edge Unfolding and Continuous Blooming of Convex Prismatoids

*Erik D. Demaine and Joseph O'Rourke*

[**Paper (PDF)**](https://edemaine.github.io/prismatoid-unfolding/paper.pdf)
· [**Technical overview (PDF)**](https://edemaine.github.io/prismatoid-unfolding/slop.pdf)
· [**Lean formalization**](lean/Abstract.lean)
· [**Interactive visualizer**](https://edemaine.github.io/prismatoid-unfolding/)
· [**Mathematica examples**](mathematica/)

**Every convex three-dimensional polytope whose vertices lie in two
parallel planes has an edge unfolding.** One hinge tree works for every
positive distance between the planes, including when a cap is a point
or segment. When both caps are polygons, either can be prescribed as
the base $B$ of a petal unfolding.

We establish this all-height prescribed-base edge-unfolding theorem
with a linear-time construction, prove that every resulting net blooms
continuously into the plane one hinge at a time in a height-independent
order, and correct the published height threshold above which *every*
petal choice is nonoverlapping. The existence and continuous-blooming
theorems are formally verified in Lean 4, and all examples and
constructions are checked in exact arithmetic.

## Overview

This repository hosts a **hybrid human/AI paper** together with a Lean 4
formalization and interactive visualizer:

- **[Paper (PDF)](https://edemaine.github.io/prismatoid-unfolding/paper.pdf)**
  ([paper.tex](paper.tex)): the **human half** — a human-readable overview of
  the results, historical context, proof ideas, and formal statements. Start here.
  Also [arXiv:2612.32785](https://arxiv.org/abs/2612.32785).
- **[Technical overview (PDF)](https://edemaine.github.io/prismatoid-unfolding/slop.pdf)**
  ([slop.tex](slop.tex)): the **AI half** — LLM-written definitions, theorem
  statements, constructions, complete proofs, and corrected height bound,
  intended for AI consumption rather than human reading.
- **[Lean formalization](lean/Abstract.lean)**: complete machine-checked proofs
  of edge unfolding, continuous monotone blooming, and all-height caterpillar
  cuts. Start with [Abstract.lean](lean/Abstract.lean): its definitions and five
  theorem statements are all you need to review to check that the results are
  stated correctly; Lean checks the proofs.
- **[Interactive visualizer](https://edemaine.github.io/prismatoid-unfolding/)**:
  browser tool to explore examples and custom prismatoids in 3D and as flat nets.

Both documents share [paper.bib](paper.bib) and build independently.

## Quick reference

The theorem, section, and appendix links below point into the AI half
([slop.pdf](https://edemaine.github.io/prismatoid-unfolding/slop.pdf));
for the human half, start with
[paper.pdf](https://edemaine.github.io/prismatoid-unfolding/paper.pdf).

| Question | Where to look |
| --- | --- |
| What is the exact mathematical statement? | [Theorem 1](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=theorem.1), [Lean overview](lean/Abstract.lean), [formal proof guide](lean/README.md) |
| Which edges are cut? | [Choosing the hinges](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=subsection.2.1), [hinge selector](python/unfold_prismatoid.py) (`--cuts`) |
| What if I only know the 3D vertices? | [Appendix B](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=appendix.B), [spatial selector](python/unfold_vertices.py), [input format](python/README.md#unordered-spatial-vertices) |
| Why do distinct petals clear one another? | [Comparison arcs and petal separation](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=subsection.2.4) |
| Why does the lid clear every petal? | [Supporting lines for the lid](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=subsection.2.5) (including unmarked triangles and the exceptional hinge triangle) |
| Why must the bridge direction and split be chosen carefully? | [Three certified failures and corrections](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=appendix.A) |
| Can the same net be opened continuously? | [Continuous blooming](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=section.3), [opening schedule and checks](python/README.md#opening-the-net) |
| What if I start with a different embedded petal net? | [Sufficient conditions for blooming](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=appendix.C), [test a supplied net](python/README.md#starting-with-a-particular-petal-tree) |
| Does every petal choice work for tall prismatoids? | [Counterexample and corrected height bound](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=section.4), [exact witness](python/verify_tall_petals.py) |
| How can I check the formal Lean proof? | [Abstract.lean](lean/Abstract.lean), [rechecking instructions](lean/README.md#rechecking) (Lean & Mathlib 4.35.0) |

[Lean proofs](lean/) · [Python tools and checks](python/) · [Visualizer source](web/) · [Mathematica](mathematica/)

## Interactive visualizer

Open the [online unfolding visualizer](https://edemaine.github.io/prismatoid-unfolding/)
to explore examples in 3D and as flat nets:

* Press **Play** to unfold the prismatoid one hinge at a time, or drag
  to rotate the 3D model.
* Switch to **Flat net** to inspect the cuts and hinges.
* Choose **Random example** to generate two editable convex footprints
  (with **Undo** to restore the previous drawing), or choose
  **Draw your own** to place vertices for **B** and then select **A** to
  place its vertices. Each cap is the convex hull of its points; drag
  any point or adjust the height to update the net live, then switch to
  **3D unfolding** and press **Play**.

## How the hinge selection works

Merge the outward unit edge normals of the two caps $B$ and $A$ in
cyclic order. A shared normal yields a trapezoid; every other normal
yields a triangle incident to an edge of $B$ (a bottom triangle) or an
edge of $A$ (an upper triangle). *Mark* each bottom face that is a
trapezoid or is immediately adjacent to an upper triangle in this cyclic
list.

For each unit normal $n_x$, define the signed support gap
$p(x) = s_B(n_x) - s_A(n_x)$ measuring how far the supporting line of
$B$ extends past that of $A$. Rotating a pair of parallel supporting
lines around $B$ and $A$—a **rotating calipers** sweep over the merged
normal cycle and its quarter-turns—tracks both supporting
vertices and evaluates all scores, bridge choices, and gap splits in
linear time using only rational arithmetic. Maximizing $p$ **over the
marked bottom faces** chooses a root face that connects directly to the
lid through either one trapezoid or two triangles, while keeping every
bottom face attached to its own base edge. Each gap between consecutive
bottom faces contributes exactly one cut rib (splitting its upper
triangles into at most two fans), and every edge of $A$ except the
chosen lid hinge is cut. The resulting cuts form a spanning caterpillar
whose spine runs through the vertices of $A$.

## Why the construction works

* **Separating distinct petals.** Each *comparison arc* starts at a
  supporting point of $B$, runs linearly to the developed tip of the
  corresponding supporting point of $A$, and continues outward as a ray
  in the normal direction. Comparison arcs for distinct normals never
  intersect outside $B$. Splitting each gap assigns disjoint intervals
  of normals to its two fans, controlling whole triangles including
  their boundaries.
* **Separating the lid.** An unmarked bottom triangle can extend past
  the reference supporting line of the root, so a single global
  half-plane does not suffice. Its two enclosing marked faces bound its
  projection onto a tilted supporting line. For each fan, tilting the
  reference line to match the smallest developed edge angle so far
  ensures that the projection lost along the developed upper chain
  covers the change in the lid's support function.
* **The exceptional hinge triangle.** When the first upper triangle
  turns by at least a clockwise quarter-turn, part of it can cross the
  initial comparison ray. Every such point lies on the lid hinge or a
  strictly rightward translate of it, and every separating normal used
  for the other faces has positive component along the root normal, so
  it separates those translates as well.
* **Height independence.** Developed angles appear only in the proof of
  nonoverlap. The support scores, bridge walk, gap splits, and cut edges
  depend solely on the two planar footprints $B$ and $A$.

## Reproducing Figure 1

Save the following footprints as `figure.json`:

```json
{"bottom":[[3,2],[16,15],[3,15]],
 "top":[[1,2],[7,3],[18,10],[15,17],[4,18]]}
```

From the repository root, run:

```sh
python python/unfold_prismatoid.py figure.json --base B --cuts --order --height 1/2 --height 4
```

The bridge between caps is `B – B2 – A0 – A`, and `A1` continues the
initial fan past the lid hinge. All 45 pairs of faces pass the exact
nonoverlap checks at both heights. See the
[Python guide](python/README.md) for input conventions and
additional checks. When starting from unordered 3D vertices without the
parallel planes given, run:

```sh
python python/unfold_vertices.py input.json --order --check
```

## Formal verification and exact checks

The Lean 4 formalization in [lean/](lean/) (starting from
[Abstract.lean](lean/Abstract.lean)) verifies both an embedded
edge unfolding and a continuous rigid blooming for every convex
prismatoid, including point and segment caps. It identifies the actual
supporting facets, builds a planar disk with only prescribed contacts,
proves that no new contact forms during opening, and verifies that
the same hinges open one at a time on the same schedule at every
height. For polygonal caps it also verifies the caterpillar cut tree.
The AI half ([slop.tex](slop.tex)) gives the
linear-time rational algorithm and proves the corrected height bound.
See the [formal proof guide](lean/README.md) and the
[Python guide](python/README.md) for replay instructions and
the separate exact-arithmetic Python verifiers.

## Correction to the height bound

The numerical height threshold in
[Bian, Demaine, and Madhukara (CCCG 2021, Theorem 1.2)](https://erikdemaine.org/papers/Prismatoids_CCCG2021/paper.pdf#page=4)
permits an overlap within a single petal. For the two nested triangles in
[Section 4.1](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=subsection.4.1),
that threshold is below $398.5$, yet at height $h = 400$ the lid
overlaps a side triangle in its own petal for one of the 18 petal
choices with the outer triangle as base. For this choice, the
[exact overlap transition](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=appendix.E)
occurs at $h_0 \approx 420.04159249$. You can inspect the overlap and
transition interactively by opening
[web/height-example.html](web/height-example.html)
locally in a browser.

Writing $D = \mathrm{diam}(A \cup B)$, $P = \mathrm{perimeter}(A)$,
and $\Delta$ for the minimum exterior angle of $B$ in radians, every
petal choice embeds and blooms continuously whenever

$$
h \ge \max\left\lbrace \sqrt{1+\sqrt{3/2}} D, \frac{2D+3P}{\Delta} \right\rbrace.
$$

The [equilateral example](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=appendix.D)
proves that the coefficient $\sqrt{1+\sqrt{3/2}} \simeq 1.492$ is best
possible. When consecutive base edges are
[nearly parallel](https://edemaine.github.io/prismatoid-unfolding/slop.pdf#nameddest=appendix.F)
(small $\Delta$), a second sufficient bound is
$h \ge \max\lbrace 7D, 2D + D_A/\Delta \rbrace$ where $D_A = \mathrm{diam}(A)$,
with the leading term $D_A/\Delta$ asymptotically sharp as
$\Delta \to 0$.

## TeX sources and companion notes

* **Human half:** [paper.tex](paper.tex) — human-readable overview
  of the results, historical context, proof ideas, and formal statements
  (figures in [figures/](figures/)).
* **AI half:** [slop.tex](slop.tex) — LLM-written full technical article
  covering the prescribed-base unfolding, continuous blooming, and
  corrected height bound.
* **Bibliography:** [paper.bib](paper.bib) — shared by `paper.tex` and
  `slop.tex`.
* **Companion notes:**
  * [petal-unfolding.tex](petal-unfolding.tex) — a shorter proof when
    either cap may be chosen as the base (comparing marked scores from
    both caps together eliminates the positive-turn case).
  * [prismatoid-unfolding.tex](prismatoid-unfolding.tex) — an
    alternative proof using a longer bridge and a stopping rule when
    base triangles are reattached.
  * [acute-petals.tex](acute-petals.tex) — counterexamples showing that
    an arbitrary petal choice can overlap even for a cyclic
    quadrilateral base whose other faces are all strictly acute.

## Building and CI

The [paper and visualizer workflow](https://github.com/edemaine/prismatoid-unfolding/actions/workflows/paper.yml)
compiles both `paper.tex` (`paper.pdf`) and `slop.tex` (`slop.pdf`),
verifies the examples, and builds the self-contained HTML website and
visualizer (`index.html`) on every push to `main`. For offline use,
download the **paper-and-visualizer** artifact from a workflow run,
extract the files together, and open `index.html`.

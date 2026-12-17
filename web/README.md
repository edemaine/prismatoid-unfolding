# Prismatoid unfolding visualizer

Open the [interactive examples](https://edemaine.github.io/prismatoid-unfolding/), choose the
base, and press **Play** in **3D unfolding** or move a single hinge
with the slider. Drag to rotate the view. The third example has both
fans of a trapezoid below the base plane after the first two steps.
In **Flat net**, click a cut to see its two copies.

**Draw your own** opens a grid with integer coordinates from 0 to 32.
Place at least three noncollinear points for B, then select A and repeat.
Drag points to move them or click to delete. The [JavaScript selector](custom_prismatoid.js)
uses the two convex hulls and recomputes the cuts and opening order
on each edit. Changing height preserves the cuts. During a drag the
animation pauses at the same fraction of its duration, even when the
number of hinges changes. The viewer test compares both base choices
against the Python selector on a reproducible sample of point sets.

## Build locally

From the repository root, use [the Python builder](../python/draw_prismatoid.py)
to embed the examples and selector in [the template](prismatoid_view.html).

~~~sh
python python/draw_prismatoid.py --check --out gallery.html
python python/draw_prismatoid.py --out example.html input.json
python python/verify_prismatoid_opening.py --viewer
~~~

The first command builds the gallery and checks the example nets.
The second accepts one or more files in the [selector format](../python/#selecting-the-hinges).
Choose a new output filename for each build. Open the resulting HTML
directly in a browser. The last command requires Node.js and tests the
animation and editor against the Python implementation.

The separate [height example](height-example.html) opens directly
and illustrates the overlap transition in Section 4 of the technical overview (`slop.pdf`).

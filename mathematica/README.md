# Mathematica

Open [Prismatoid.nb](Prismatoid.nb) for a self-contained notebook
with the paper's worked examples and saved diagrams. Choose **Evaluation >
Evaluate Notebook** in a fresh kernel. The closed setup group contains the
package and example helpers. The overlap tests use 30-digit arithmetic.
The [Python certificates](../certificates/) provide the exact checks.

To use the package separately, load [Prismatoid.wl](Prismatoid.wl) from
the project root. This example reproduces the two nets in Figure 1.

~~~wolfram
Get["mathematica/Prismatoid.wl"];
b = {{3, 2}, {16, 15}, {3, 15}};
a = {{1, 2}, {7, 3}, {18, 10}, {15, 17}, {4, 18}};
tree = PrismatoidCuts[b, a];
Print[tree["Cuts"]];
GraphicsRow[Table[PrismatoidPlot[PrismatoidNet[tree, h]], {h, {1/2, 4}}]]
~~~

Supply the base first, then the lid. Each list must contain the strict
corners of a convex polygon in counterclockwise order. Omit the repeated
closing point. Use exact integers or rationals for ties and parallel
edges. The package applies `Rationalize[x, 0]` to approximate coordinates.
Swap the arguments to prescribe the other base.

* `"Cuts"`, `"CutRibs"`, and `"Hinges"` give pairs of **one-based vertex
  indices** into `Join[b, a]`. In this example the cut ribs are
  `{{1, 6}, {2, 6}, {3, 8}}`.
* `"Faces"` lists vertex indices around each facet. Faces 1 and 2 are the
  base and lid. `"Root"` and `"LidCarrier"` index this list. `"FaceTree"`
  gives the retained parent-child face pairs in development order.
* `net = PrismatoidNet[tree, h]` adds the spatial `"Vertices"`, the planar
  polygons `"FlatFaces"` in face order, and the segments `"FlatHinges"`.
  The plot shows the base in blue, the lid in green, and hinges dashed.

The selector sorts the normal events and sweeps both polygons. Its
angular key increases by one modulo four per quarter-turn. It implements
the ordinary and first-gap comparisons in Section 2.1 using rational
arithmetic on rational inputs. The paper's linear-time implementation
uses a cyclic merge.

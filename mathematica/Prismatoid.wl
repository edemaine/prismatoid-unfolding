(* ::Package:: *)
BeginPackage["Prismatoid`"];

PrismatoidCuts::usage =
  "PrismatoidCuts[base, lid] chooses the all-height cut tree of Section 2.1. Give counterclockwise lists of strict convex corners. Indices start at 1 in Join[base, lid].";
PrismatoidNet::usage =
  "PrismatoidNet[tree, h] develops a cut tree at positive height h. PrismatoidNet[base, lid, h] also selects the tree.";
PrismatoidPlot::usage =
  "PrismatoidPlot[net] draws the planar faces with dashed hinges and solid cuts.";

Begin["`Private`"];
PrismatoidCuts::poly = "Give two strictly convex counterclockwise polygons of real coordinate pairs, without repeating the first point.";
PrismatoidCuts::walk = "Could not decide the bridge direction. Check the input or use exact coordinates.";
PrismatoidNet::height = "The height must be a positive real number.";

realNumberQ[x_] := NumericQ[x] && TrueQ[Im[x] == 0];
exact[x_Real] := Rationalize[x, 0];
exact[x_] := x;

(* Angular order starting at +x. A quarter-turn adds exactly 1 modulo 4.
   Only order and quarter-turns matter in the split formulas. *)
rayKey[{x_, y_}] := Module[{u = x/(Abs[x] + Abs[y])},
  If[y >= 0, 1 - u, 3 + u]
];

normals[poly_] := ({#[[2]], -#[[1]]} & /@ (RotateLeft[poly] - poly));

validPolygon[poly_] := Module[{ns, keys},
  If[!MatrixQ[poly, realNumberQ] || Length[poly] < 3 ||
     Length[First[poly]] != 2, Return[False]];
  ns = normals[poly];
  If[!And @@ MapThread[Det[{#1, #2}] > 0 &, {ns, RotateLeft[ns]}],
    Return[False]];
  keys = rayKey /@ ns;
  Count[MapThread[Greater, {keys, RotateLeft[keys]}], True] == 1
];

(* Each row contains the ray key, normal, base edge and lid edge.
   Zero in an edge column means a single supporting vertex on that cap. *)
eventRows[b_, a_] := Module[{rows, groups},
  rows = Join[
    MapIndexed[{rayKey[#1], #1, First[#2], 0} &, normals[b]],
    MapIndexed[{rayKey[#1], #1, 0, First[#2]} &, normals[a]]];
  groups = Split[Sort[rows, First[#1] < First[#2] &], TrueQ[First[#1] == First[#2]] &];
  ({#[[1, 1]], #[[1, 2]], Total[#[[All, 3]]], Total[#[[All, 4]]]} & /@ groups)
];

PrismatoidCuts[base_, lid_] := Module[
  {b = base /. x_Real :> exact[x], a = lid /. x_Real :> exact[x], nb, na, rows, count,
   next, bottom, upper, shared, markedQ, marked, best, bi, ai, bpart, apart, sides, scores,
   n, delta, root, carrier, sign = 1, admissible, walk, angles, gaps, left, right,
   split, prefix, firstGap, eta, bridges, cutRibs, cutLid, faces, hinges,
   faceEdges, case, i, j, k, last},

  If[!TrueQ[validPolygon[b] && validPolygon[a]],
    Message[PrismatoidCuts::poly]; Return[$Failed]];
  nb = Length[b]; na = Length[a];
  rows = eventRows[b, a];
  count = Length[rows];
  next[i_, step_] := 1 + Mod[i - 1 + step, count];
  bottom[i_] := rows[[i, 3]] != 0;
  upper[i_] := rows[[i, 4]] != 0;
  shared[i_] := bottom[i] && upper[i];
  markedQ[i_] := bottom[i] && (shared[i] ||
    Or @@ Table[upper[next[i, j]] && !bottom[next[i, j]], {j, {1, -1}}]);

  (* Sweep both supporting vertices. Orient sides consistently with
     the base drawn counterclockwise. A shared event stays a quadrilateral. *)
  bi = First[Select[rows[[All, 3]], # > 0 &]];
  ai = First[Select[rows[[All, 4]], # > 0 &]];
  scores = ConstantArray[0, count];
  sides = Table[
    n = rows[[i, 2]];
    delta = n . (b[[bi]] - a[[ai]]);
    scores[[i]] = delta Abs[delta]/(n . n);
    bpart = {bi}; apart = {nb + ai};
    If[bottom[i], bi = 1 + Mod[bi, nb]; bpart = Append[bpart, bi]];
    If[upper[i], ai = 1 + Mod[ai, na]; apart = Append[apart, nb + ai]];
    Join[Reverse[bpart], apart],
    {i, count}];

  (* Signed squares preserve order and the sign of a sum of two gaps.
     Break root ties by the first normal, and walk ties counterclockwise. *)
  marked = Select[Range[count], markedQ];
  best = Max[scores[[marked]]];
  root = First[Select[marked, scores[[#]] == best &]];
  admissible[step_] := Module[{neighbor = next[root, step], rib, tangent},
    If[!upper[neighbor] || bottom[neighbor], Return[False]];
    rib = Intersection[sides[[root]], sides[[neighbor]]];
    tangent = step {-rows[[root, 2, 2]], rows[[root, 2, 1]]};
    scores[[root]] + scores[[neighbor]] >= 0 ||
      (a[[Last[rib] - nb]] - b[[First[rib]]]) . tangent <= 0
  ];
  If[shared[root],
    carrier = root; case = "shared",
    If[!admissible[1], sign = -1];
    If[!TrueQ[admissible[sign]], Message[PrismatoidCuts::walk]; Return[$Failed]];
    carrier = next[root, sign];
    case = Which[
      scores[[root]] + scores[[carrier]] < 0, "adjacent-positive",
      rows[[root, 2]] . rows[[carrier, 2]] < 0, "adjacent-wide",
      True, "adjacent"]
  ];

  walk = Table[next[root, sign i], {i, 0, count}];
  angles = sign (rows[[walk, 1]] - rows[[root, 1]]);
  angles = (If[# < 0, # + 4, #] & /@ angles);
  angles[[count + 1]] = 4;
  gaps = Select[Range[count + 1], bottom[walk[[#]]] &];
  bridges = {}; cutRibs = {};
  Do[
    left = gaps[[k]]; right = gaps[[k + 1]];
    firstGap = k == 1 && !shared[root];
    If[firstGap,
      eta = angles[[2]];
      split = Min[angles[[right]], If[case == "adjacent-positive", eta + 1, Max[eta, 1]]],
      split = Max[angles[[left]], angles[[right]] - 1, Min[2, angles[[right]], angles[[left]] + 1]]
    ];
    prefix[j_] := angles[[j]] < split || (angles[[j]] == split && (firstGap || split <= 2));
    last = left;
    While[last + 1 < right && prefix[last + 1], last++];
    AppendTo[cutRibs, Intersection[sides[[walk[[last]]]], sides[[walk[[last + 1]]]]]];
    (* Parent before child on each fan, including the backwards suffix. *)
    Do[AppendTo[bridges, {walk[[j - 1]], walk[[j]]} + 2], {j, left + 1, last}];
    Do[AppendTo[bridges, {walk[[j + 1]], walk[[j]]} + 2], {j, right - 1, last + 1, -1}],
    {k, nb}];

  cutLid = Table[nb + {i, 1 + Mod[i, na]}, {i, na}];
  cutLid = Delete[cutLid, rows[[carrier, 4]]];
  faces = Join[{Range[nb], nb + Reverse[Range[na]]}, sides];
  hinges = Join[({1, # + 2} & /@ Select[Range[count], bottom]), bridges, {{carrier + 2, 2}}];
  faceEdges = (Intersection[faces[[First[#]]], faces[[Last[#]]]] & /@ hinges);
  <|"Base" -> b, "Lid" -> a, "Faces" -> faces, "Root" -> root + 2,
    "LidCarrier" -> carrier + 2, "Direction" -> If[sign == 1, "CCW", "CW"],
    "Case" -> case, "CutRibs" -> cutRibs, "Cuts" -> Join[cutLid, cutRibs],
    "Hinges" -> faceEdges, "FaceTree" -> hinges|>
];

(* The child lies to the left of its directed boundary edge. Express its
   points in that edge frame by projection and unsigned triangle area. *)
PrismatoidNet[tree_Association, height_] := Module[
  {h = exact[height], vertices, faces = tree["Faces"], flat, lines, parent,
   child, common, ring, u, v, start, edge, across, axis, len2, place, p, pair},
  If[!TrueQ[realNumberQ[h] && h > 0], Message[PrismatoidNet::height]; Return[$Failed]];
  vertices = Join[Append[#, 0] & /@ tree["Base"], Append[#, h] & /@ tree["Lid"]];
  flat = ConstantArray[{}, Length[faces]];
  flat[[1]] = tree["Base"];
  lines = Table[
    {parent, child} = pair;
    common = Intersection[faces[[parent]], faces[[child]]];
    ring = faces[[child]];
    {u, v} = First[Select[Transpose[{ring, RotateLeft[ring]}], Sort[#] == common &]];
    p = flat[[parent]];
    start = p[[First[First[Position[faces[[parent]], u]]]]];
    edge = p[[First[First[Position[faces[[parent]], v]]]]] - start;
    across = {-edge[[2]], edge[[1]]};
    axis = vertices[[v]] - vertices[[u]];
    len2 = axis . axis;
    place[id_] := Module[{d = vertices[[id]] - vertices[[u]], area},
      area = Cross[axis, d];
      start + ((axis . d) edge + Sqrt[area . area] across)/len2
    ];
    flat[[child]] = place /@ ring;
    {start, start + edge},
    {pair, tree["FaceTree"]}];
  Join[tree, <|"Vertices" -> vertices, "FlatFaces" -> flat, "FlatHinges" -> lines|>]
];

PrismatoidNet[base_, lid_, h_] := Module[{tree = PrismatoidCuts[base, lid]},
  If[tree === $Failed, $Failed, PrismatoidNet[tree, h]]
];

PrismatoidPlot[net_Association] := Module[{faces = N[net["FlatFaces"]], hinges = N[net["FlatHinges"]]},
  Graphics[{
    EdgeForm[Directive[Black, Thin]], RGBColor[.98, .83, .6], Polygon /@ Drop[faces, 2],
    RGBColor[.7, .83, .94], Polygon[faces[[1]]],
    RGBColor[.65, .88, .76], Polygon[faces[[2]]],
    White, AbsoluteThickness[2], Line /@ hinges,
    Black, Dashed, AbsoluteThickness[1], Line /@ hinges
  }, ImageSize -> 480, PlotRange -> All]
];

End[];
EndPackage[];

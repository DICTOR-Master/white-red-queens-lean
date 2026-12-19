# Claims and the theorems that check them

Every claim of the entry, the Challenge theorem that states it, and its kind. "Exact" means: proved for the real
points of the Challenge's definitions, through exact ℤ[φ] lists checked by `decide +kernel` and the injectivity of
ℤ[φ] → ℝ. No claim rests on an example.

| Claim | Theorem (Challenge) | Kind | Library proof |
|---|---|---|---|
| The White Queen has 120 corners, all at distance 1 from the centre | `Queens.whiteQueen_card` | exact count | `whiteQueen_eq`, `wq_corners` |
| Her least distance is `1/φ` | `Queens.whiteQueen_dist_ge` | exact bound | `wq_edge_min`; attained: `ctrl_white_dist` |
| She has exactly 600 cells (4-sets pairwise at `1/φ`) | `Queens.whiteCells_card` | exact count | `whiteCells_eq` (`rq_corners`, clique check) |
| The Red Queen (cell centres) has 600 corners | `Queens.redQueen_card` | exact count | `redQueen_eq`, `C120_nodup'` |
| Her least distance is `1/4` | `Queens.redQueen_dist_ge` | exact bound | `edge_min` (record 079); attained: `ctrl_red_dist` |
| She has 1200 edges | `Queens.redQueen_edges` | exact count | graph isomorphism with `rqGraph`, `rq_edges` |
| She has 720 faces (one at each edge of the White Queen) | `Queens.redFaces_card` | exact count | `wq_edges`, `rq_pentagon_inj` |
| Each face is a regular pentagon of side `1/4` | `Queens.redFace_pentagon` | every face | `rq_pentagon` (matching with the model) |
| Each face lies in exactly two cells | `Queens.redFace_two_cells` | every face | `rq_pentagon` |
| She has 120 cells (one at each corner of the White Queen) | `Queens.redCells_card` | exact count | `rq_cell_inj` |
| Each cell is a regular dodecahedron of edge `1/4`, centred on the ray to its corner | `Queens.redCell_dodecahedron` | every cell | `rq_cell` (matching with `dod`, centre sum) |
| Fifteen layers of the Red Queen along `(1,0,0,0)` | `Queens.redQueen_layers` | exact counts | `levRQ_count` |
| Nine layers of the White Queen along `(1,0,0,0)` | `Queens.whiteQueen_layers` | exact counts | `levWQ_count` |

Controls (`Queens/Controls.lean`): `ctrl_odd_ordering` (the even orderings matter), `ctrl_white_dist`, `ctrl_red_dist`
(the bounds are attained), `ctrl_cell_centre` (the centre of a red cell is not its corner), `ctrl_counts` (the
neighbouring counts 600, 120, 120, 720, 1200, 600 are refuted). Statement controls: copies of `Solution.lean` with one headline
perturbed (600 cells -> 601, 1200 edges -> 1201, side 1/4 -> 1/5, two cells -> three, factor φ/8 -> φ/7, two layers
swapped in each layer theorem) fail to typecheck.

Regularity is stated by distances (a configuration with the distances of a regular pentagon or of a scaled regular
dodecahedron is congruent to it: the distances fix the Gram matrix; this standard fact is not formalized).

Scope: the faces and cells of the Red Queen are defined by the construction (the centres of the cells round an edge,
and round a corner, of the White Queen). That they are exactly the faces and cells of the convex hull of the 600
centres is not formalized.

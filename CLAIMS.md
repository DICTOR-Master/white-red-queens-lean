# Claims and the theorems that check them

Every claim of the entry, its kind, the Challenge theorem that states it, and why it is more than examples (one line each: claim :: kind :: theorem :: why). "Exact" means: proved for the real
points of the Challenge's definitions, through exact ℤ[φ] lists checked by `decide +kernel` and the injectivity of
ℤ[φ] → ℝ. No claim rests on an example.

- The White Queen has 120 corners, all at distance 1 from the centre :: structure :: Queens.whiteQueen_card :: exact count, proved for the real points of the Challenge's definitions (library proof whiteQueen_eq, wq_corners), not by examples
- No two of her corners are closer than `1/φ` :: structure :: Queens.whiteQueen_dist_ge :: exact bound, proved for the real points of the Challenge's definitions (library proof wq_edge_min; attained: ctrl_white_dist), not by examples
- She has exactly 600 cells (4-sets pairwise at `1/φ`) :: structure :: Queens.whiteCells_card :: exact count, proved for the real points of the Challenge's definitions (library proof whiteCells_eq (rq_corners, clique check)), not by examples
- The Red Queen (cell centres) has 600 corners :: structure :: Queens.redQueen_card :: exact count, proved for the real points of the Challenge's definitions (library proof redQueen_eq, C120_nodup'), not by examples
- No two of her corners are closer than `1/4` :: structure :: Queens.redQueen_dist_ge :: exact bound, proved for the real points of the Challenge's definitions (library proof edge_min (record 079); attained: ctrl_red_dist), not by examples
- She has 1200 edges :: structure :: Queens.redQueen_edges :: exact count, proved for the real points of the Challenge's definitions (library proof graph isomorphism with rqGraph, rq_edges), not by examples
- She has 720 faces (one at each edge of the White Queen) :: structure :: Queens.redFaces_card :: exact count, proved for the real points of the Challenge's definitions (library proof wq_edges, rq_pentagon_inj), not by examples
- Each face is a regular pentagon of side `1/4` :: structure :: Queens.redFace_pentagon :: every face, proved for the real points of the Challenge's definitions (library proof rq_pentagon (matching with the model)), not by examples
- Each face lies in exactly two cells :: structure :: Queens.redFace_two_cells :: every face, proved for the real points of the Challenge's definitions (library proof rq_pentagon), not by examples
- She has 120 cells (one at each corner of the White Queen) :: structure :: Queens.redCells_card :: exact count, proved for the real points of the Challenge's definitions (library proof rq_cell_inj), not by examples
- Each cell is a regular dodecahedron of edge `1/4`, centred on the ray to its corner :: structure :: Queens.redCell_dodecahedron :: every cell, proved for the real points of the Challenge's definitions (library proof rq_cell (matching with dod, centre sum)), not by examples
- Fifteen layers of the Red Queen along `(1,0,0,0)` :: structure :: Queens.redQueen_layers :: exact counts, proved for the real points of the Challenge's definitions (library proof levRQ_count), not by examples
- Nine layers of the White Queen along `(1,0,0,0)` :: structure :: Queens.whiteQueen_layers :: exact counts, proved for the real points of the Challenge's definitions (library proof levWQ_count), not by examples

Controls (`Queens/Controls.lean`): `ctrl_odd_ordering` (the even orderings matter), `ctrl_white_dist`, `ctrl_red_dist`
(the bounds are attained), `ctrl_cell_centre` (the centre of a red cell is not its corner), `ctrl_counts` (the
interchanged counts 600, 120, 120, 720, 1200, 600 are refuted). Statement controls: copies of `Solution.lean` with one headline
perturbed (600 cells -> 601, 1200 edges -> 1201, side 1/4 -> 1/5, two cells -> three, factor φ/8 -> φ/7, two layers
swapped in each layer theorem) fail to typecheck (run outside this repository; the copies are not included).

Regularity is stated by distances (a configuration with the distances of a regular pentagon or of a scaled regular
dodecahedron is congruent to it: the distances fix the Gram matrix; this standard fact is not formalized).

Scope: the faces and cells of the Red Queen are defined by the construction (the centres of the cells round an edge,
and round a corner, of the White Queen). That they are exactly the faces and cells of the convex hull of the 600
centres is not formalized.

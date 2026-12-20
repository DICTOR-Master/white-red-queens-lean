# The White Queen and the Red Queen: the 120-cell built from the 600-cell (Lean 4 + Mathlib)

Author: DICTO. Names (the White Queen, the Red Queen) and the formalization posed by DICTO (20 December 2026). The construction of the 120-cell from the centres of the cells of the 600-cell (its polar) is classical (Coxeter, *Regular Polytopes*); the entry claims no new mathematics.

**The White Queen** is the regular 600-cell with its 120 corners on the unit sphere, in the standard coordinates:
the 8 points `±eᵢ`, the 16 points `(±1/2, ±1/2, ±1/2, ±1/2)` and the 96 sign changes of the even orderings of
`(φ/2, 1/2, 1/(2φ), 0)`. **Her cells** are the sets of four corners pairwise at distance `1/φ`, her edge.
**The Red Queen** is the set of the centres of her cells. `Challenge.lean` defines all of this from the coordinates
(no data lists) and states, in thirteen theorems:

| Theorem | Statement |
|---|---|
| `whiteQueen_card` | the White Queen has 120 corners, all on the unit sphere |
| `whiteQueen_dist_ge` | no two of her corners are closer than `1/φ` |
| `whiteCells_card` | she has exactly 600 cells |
| `redQueen_card` | the Red Queen has 600 corners |
| `redQueen_dist_ge` | no two of them are closer than `1/4` |
| `redQueen_edges` | 1200 pairs of corners at distance `1/4` (edges of `redQueenGraph`) |
| `redFaces_card` | 720 faces: round each edge of the White Queen, the centres of the cells containing it |
| `redFace_pentagon` | each face is a regular pentagon of side `1/4` (sides `1/4`, diagonals `φ/4`, in cyclic order) |
| `redFace_two_cells` | each face lies in exactly two cells of the Red Queen |
| `redCells_card` | 120 cells: round each corner `w` of the White Queen, the centres of the cells containing `w` |
| `redCell_dodecahedron` | each has 20 corners, is similar to the standard dodecahedron with factor `φ/8` (edge `1/4`), centre `((2 + 3φ)/8) w` |
| `redQueen_layers` | along the corner `(1, 0, 0, 0)`: fifteen layers 20, 20, 30, 60, 60, 60, 20, 60, 20, 60, 60, 60, 30, 20, 20 |
| `whiteQueen_layers` | along the same corner: nine layers 1, 12, 20, 12, 30, 12, 20, 12, 1 of her corners |

- `Challenge.lean`: the definitions and the thirteen statements, every proof `sorry`; Mathlib only.
- `Solution.lean`: the Challenge word for word, each proof taken from the library (`Queens.Proof.*'`).
- `Queens/Statement.lean`: the definitions of the Challenge, copied verbatim.
- `Queens/Rec079/`, `Queens/Rec040/`: DICTO's records 079 (the 600 corners of the 120-cell of radius √8 over ℤ[φ],
  their least distance) and 040 (the Red Queen built from the White Queen: cells, edges, pentagons, dodecahedra,
  layers), as Lean modules. The two corner lists are copied verbatim from DICTO's Lean entry [dehn-hadwiger-4d-lean](https://github.com/DICTOR-Master/dehn-hadwiger-4d-lean/blob/5a2cf4ca1b3a5f14f9e2cfd5596189219bdd31e9/DehnHadwiger/DH12Data.lean) (lists L8 and V8, commit 5a2cf4c; listed under related_formalizations); every fact used about them is re-checked here. Every list is checked by `decide +kernel`; nothing about the data is assumed.
- `Queens/BridgeW.lean`: ℤ[φ] → ℝ is injective (φ is irrational); the readable White Queen and model dodecahedron are
  exactly the images of the exact lists (membership checked over all orderings and sign changes).
- `Queens/CliqueDefs.lean`, `Queens/Clique0..7.lean`: new check, every four corners pairwise one edge apart lie on
  one cell (so the cells of the Challenge are exactly the 600 cells of record 040).
- `Queens/Bridge.lean`, `Queens/Proofs.lean`: the statements, carried over.
- `Queens/Controls.lean`: controls (perturbed statements proved false: an odd ordering is not a corner, the least
  distances are attained, a cell's centre is not the corner itself, the counts are not interchanged).

The lists of records 079 and 040 hold the mirror image of the White Queen (their 96 corners of the third kind are
odd orderings); the proof maps them by the reflection that swaps the last two coordinates, which keeps all distances
and the corner `(1, 0, 0, 0)`.

The heavy kernel checks (record 079 sweeps, record 040 scans and rounds, the clique check, the least distance and the
generation of the White Queen) are split into one row per `decide +kernel` (`Queens/Chunks.lean`), so that each is a
small declaration for every kernel, and the files are chained by their imports so that they build one at a time.

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. All thirteen theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry` outside `Challenge.lean`; no `native_decide`. Every Lean file uses the module
system. Check locally with `lake build` and `scripts/verify-comparator.sh`. The entry is submitted through the Palomar submission form, https://submit.palomar-registry.org/.

## How it was made

DICTO posed the formalization and directed it; the Lean code was written by a Claude Code agent (Claude, Anthropic).

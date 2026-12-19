module

public import Queens.Rec040.RoundDefs

@[expose] public section

/-!
# The White Queen and the Red Queen: every four corners pairwise one edge apart form a cell

Record 040 lists, round each corner `a` of the White Queen, its twelve neighbours (`tabNb`, first entries, checked
there to be exactly the corners one edge `wE2` from `a`) and for each neighbour `b` the five cells on `a` and `b`
(checked there: exactly the cells of `rqCell a` that hold `b`). `cliqueRow` adds: for any two neighbours `b`, `c` of
`a` one edge apart and any neighbour `d` one edge from both, one of the five cells on `a` and `b` also holds `c` and
`d`. So every set of four corners pairwise one edge apart lies on one cell (`Queens.Proof.clique_cell`).
-/

namespace Queens.Proof

open Rec079 Rec040

/-- The new check on an entry of `R` (corner, cells, dodecahedron matching, neighbours). -/
def cliqueRow (x : Q8 × List Q8 × List ℕ × List (Q8 × List Q8 × List ℕ)) : Bool :=
  x.2.2.2.all fun b => x.2.2.2.all fun c => !(d2 b.1 c.1 == wE2) || x.2.2.2.all fun d =>
    !(d2 b.1 d.1 == wE2 && d2 c.1 d.1 == wE2) || b.2.1.any fun n => onCell n c.1 && onCell n d.1

end Queens.Proof

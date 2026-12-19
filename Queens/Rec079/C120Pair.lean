module

public import Queens.Rec079.C120Data

@[expose] public section

/-! # Record 079: the test applied to every ordered pair of corners of the 120-cell -/

namespace Rec079

/-- The segment `v w` strictly crosses height `H` upwards in direction `d`. -/
def crosses (d : Q8) (H : G) (v w : Q8) : Bool := glt (hgt d v) H && glt H (hgt d w)

/-- For an ordered pair of corners: equal, or farther apart than an edge, or an edge (squared length `E2`) that crosses
neither of the heights `hG`, `hI`, and crosses `hLm`, `hB1`, `hB2` only if it is listed (`crossC`, `crossB`). -/
def pairOK (v w : Q8) : Bool :=
  v == w || glt E2 (d2 v w) ||
    (d2 v w == E2 && !crosses dC hG v w && !crosses dC hI v w &&
      (!crosses dC hLm v w || crossC.elem (v, w)) &&
      (!crosses dF hB1 v w || crossB.elem (v, w)) && (!crosses dF hB2 v w || crossB.elem (v, w)))

end Rec079

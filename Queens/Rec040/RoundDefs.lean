module

public import Queens.Rec040.Defs

@[expose] public section

/-! # Record 040: the rows round each corner of the White Queen, zipped -/

namespace Rec040

open Rec079

def tabD : List (List Q8) := tabD0 ++ tabD1 ++ tabD2 ++ tabD3
def fD : List (List ℕ) := fD0 ++ fD1 ++ fD2 ++ fD3
def tabNb : List (List (Q8 × List Q8 × List ℕ)) := tabNb0 ++ tabNb1 ++ tabNb2 ++ tabNb3

/-- each corner of the White Queen with its cells, dodecahedron matching and neighbour data -/
def R : List (Q8 × List Q8 × List ℕ × List (Q8 × List Q8 × List ℕ)) := W.zip (tabD.zip (fD.zip tabNb))

/-- `roundRow` on an entry of `R` -/
def roundP (x : Q8 × List Q8 × List ℕ × List (Q8 × List Q8 × List ℕ)) : Bool :=
  roundRow x.1 x.2.1 x.2.2.1 x.2.2.2

end Rec040

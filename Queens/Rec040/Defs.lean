module

public import Queens.Rec040.Tables

@[expose] public section

/-!
# Record 040 (paper #65, "The Red Queen 120-cell"): the checks

The White Queen (600-cell) is given by her 120 corners `W` (doubled, so the corner is `(1/2) • w`), the Red Queen
(120-cell) by her 600 corners `C120` (Rec079, radius √8). The cell of the White Queen with normal `n ∈ C120` is the
face `⟪n, x⟫ = 1` of `{x | ⟪n, x⟫ ≤ 1 for all n}`: in doubled coordinates the corners `w` with `dot8 n w = 2`
(`onCell n w`). Every check below is a Boolean function evaluated by `decide +kernel` on the exact `ℤ[φ]` data;
the files `Scan*`, `Round*` run them in chunks and `Main` turns them into statements.

With Claude (Anthropic).
-/

namespace Rec040

open Rec079

/-- The doubled corner `w` of the White Queen lies on her cell with normal `n`. -/
def onCell (n w : Q8) : Bool := dot8 n w == (2, 0)

/-- `dot8 n m` for two corners of the Red Queen one edge apart (`16 − 2 · dot = E2`). -/
def eDot : G := (-2, 6)

/-- The sum of a list of vectors. -/
def sumQ (L : List Q8) : Q8 := L.foldr add8 q0

/-- For the cell with normal `n` and listed corners `F`: the corners of the White Queen on it are exactly `F`, in the
order of `W`; every corner of the White Queen gives one of the values `dotVals` (all at most 2, `dotVals_le`); the
four corners of `F` are pairwise one edge `wE2` apart; and they sum to `n` (so `n` is four times the cell's
centre). -/
def cellRow (n : Q8) (F : List Q8) : Bool :=
  W.filter (onCell n) == F && W.all (fun w => dotVals.elem (dot8 n w)) &&
    F.all (fun a => F.all fun b => a == b || d2 a b == wE2) && sumQ F == n

/-- For the corner `n` of the Red Queen with cell corners `F`: `n` occurs once in `C120`; exactly four corners `m`
have `dot8 n m = eDot`; and for every corner `m` (with cell corners `Fm`), `dot8 n m = eDot` exactly when `m ≠ n`
and the two cells share three corners. -/
def edgeRow (n : Q8) (F : List Q8) : Bool :=
  (C120.filter (· == n)).length == 1 && (C120.filter fun m => dot8 n m == eDot).length == 4 &&
    (C120.zip tabF).all fun p => (dot8 n p.1 == eDot) == (n != p.1 && (F.filter (p.2.elem ·)).length == 3)

/-- Both rows. -/
def rowOK (n : Q8) (F : List Q8) : Bool := cellRow n F && edgeRow n F

/-- For the corner `w` of the White Queen with listed cells `D` (normals), dodecahedron matching `f` and neighbour data
`nb`: the cells on `w` are exactly `D`, in the order of `C120`; they match the model dodecahedron `dod` with factor
`2 − φ` on squared distances; they sum to `(20 + 30 φ) w`; `w` is the only corner on all of them; the corners one
edge from `w` are exactly the first entries of `nb`; and for each entry `(w', P, g)`: the cells of `D` on `w'` are
exactly `P`, five of them, matching the model pentagon `pent` (factor `2 − φ`), and exactly two corners of the
White Queen (`w` and `w'`) lie on all five. -/
def roundRow (w : Q8) (D : List Q8) (f : List ℕ) (nb : List (Q8 × List Q8 × List ℕ)) : Bool :=
  C120.filter (fun n => onCell n w) == D && matchOK dod D f (1, 0) (2, -1) &&
    sumQ D == smul8 (20, 30) w && (W.filter fun u => D.all fun n => onCell n u).length == 1 &&
    W.filter (fun u => d2 w u == wE2) == nb.map (·.1) &&
    nb.all fun e => D.filter (fun n => onCell n e.1) == e.2.1 && e.2.1.length == 5 &&
      matchOK pent e.2.1 e.2.2 (1, 0) (2, -1) && (W.filter fun u => e.2.1.all fun n => onCell n u).length == 2

end Rec040

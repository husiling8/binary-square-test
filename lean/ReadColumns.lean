import UnitStrip
import Comparison

/-! Coordinate conventions connecting §§4 and 6. -/
namespace AT14
noncomputable section

def bit (i : Fin 2) : Bool := if i.val = 0 then false else true

/-- The argument order is (input, output), so the top right entry
    has input 1 and output 0. -/
def blockEntry {K : Type} (R : Mat K) (i j : Fin 2) : K :=
  if bit i then (if bit j then R.d else R.b)
  else (if bit j then R.c else R.a)

def rowColumn (R : Row) : Column 2 := fun i j => blockEntry (blockEntry R i j)

def tensorColumn (U : Tensor) : Column 2 :=
  fun i j v w => U (bit i) (bit j) (bit v) (bit w)

def onSquare (U : Tensor) := oneColumn (tensorColumn U) 1

theorem rowOrientation (U : Tensor) : rowColumn (readRow U) = tensorColumn U := by
  funext i j v w
  unfold rowColumn tensorColumn blockEntry
  cases bit i <;> cases bit j <;> cases bit v <;> cases bit w <;> rfl

theorem squareNonzero {U : Tensor} (h : liftModTwo U) : Active (onSquare U) := by
  obtain ⟨k,e⟩ := h false false false false
  simp [wires] at e
  refine ⟨(((0 : Fin 2),(0 : Fin 2)),((0 : Fin 2),(0 : Fin 2))),?_⟩
  change (U false false false false : ℚ) ≠ 0
  exact_mod_cast (show U false false false false ≠ 0 by omega)

def basisV (v : Fin 2) : Vect := if bit v then (0,1) else (1,0)
def projectV (w : Fin 2) (x : Vect) := if bit w then x.2 else x.1

def basisC {j : ℕ} (i : Fin (j+1)) (v : Fin 2) : Coeff j :=
  fun l => if l = i then basisV v else 0

def symColumn (j : ℕ) (A : Coeff j → Coeff j) : Column (j+1) :=
  fun i l v w => projectV w (A (basisC i v) l)

/-- A horizontal index codes a pair (symmetric weight, last bit)
    using the same quotient/remainder convention as packIx. -/
def basisLegs {j : ℕ} (i : Fin ((j+1)*2)) (v : Fin 2) : Legs j :=
  if bit i.modNat then (0,basisC i.divNat v) else (basisC i.divNat v,0)

def pileColumn (j : ℕ) (A : Legs j → Legs j) : Column ((j+1)*2) :=
  fun i l v w =>
    let y := A (basisLegs i v)
    projectV w ((if bit l.modNat then y.2 else y.1) l.divNat)

theorem symIdentity : symColumn 0 id = unitColumn := by
  funext i j v w
  have E : j = i := Fin.ext (by omega)
  subst j
  have e (x : Fin 2) : x = 0 ∨ x = 1 := by omega
  rcases e v with rfl|rfl <;> rcases e w with rfl|rfl <;>
    simp [symColumn,unitColumn,basisC,basisV,projectV,bit]

def concretePrices (F : ArrayValue) : Prices where
  row R := stripValue (expenses F (rowColumn R))
  sym j A := stripValue (expenses F (symColumn j A))
  total j A := stripValue (expenses F (pileColumn j A))

theorem squareUpper {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F) (U : Tensor) :
    F.val (onSquare U) ≤ 4*Real.log 2 := by
  have b := columnBound Z H (tensorColumn U) (by decide) zero_lt_one
  rw [firstExpense] at b
  norm_num at b
  unfold onSquare
  linarith

theorem squareLower {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (U : Tensor) (L : (concretePrices F).row (readRow U) = 2) :
    4*Real.log 2 ≤ F.val (onSquare U) := by
  have u := squarePrice (actualCost Z H V (rowColumn (readRow U)) (by decide))
  change stripValue (expenses F (rowColumn (readRow U))) = 2 at L
  rw [L,firstExpense,rowOrientation] at u
  have b := Real.log_le_log (by norm_num : (0 : ℝ) < 2) u
  rw [Real.log_exp] at b
  unfold onSquare
  linarith

end
end AT14

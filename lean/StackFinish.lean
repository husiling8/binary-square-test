import StackMap
import FiniteFinish

namespace AT14

/-- Proposition 5.2 for the limiting strip value, obtained
    along pairs of equal positive half-heights. -/
theorem orderedStack {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    {m n : ℕ} (C : Column m) (P : Column n) (hm : 0 < m) (hn : 0 < n) :
    stripValue (expenses F (star C P)) ≤ stripValue (expenses F P) * stripValue (expenses F C) :=
  stripStack (actualCost Z H V _ hn) (actualCost Z H V _ hm)
    (actualCost Z H V _ (Nat.mul_pos hm hn))
    (fun _ p => ⟨_, starPrice Z H V C P hm hn p⟩)

theorem stackFromGeometry {F : ArrayValue}
    (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F) : FiniteStack F := by
  intro r j _ _ h p g q
  unfold stackCost symCost
  rw [pileLetter]
  have e := starPrice Z H V (symColumn j (symAct r j)) (rowColumn (r j))
      (by omega) (by decide) p g q
  push_cast at e
  exact e

/-- The sole remaining comparison in the finite-array model is the
    finite type estimate in Proposition 5.1. -/
theorem squareFromTypes {F : ArrayValue}
    (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (T : FiniteTypes F) {U : Tensor} (h : liftModTwo U) :
    F.val (onSquare U) = 4 * Real.log 2 :=
  squareFromFinite Z H V T (stackFromGeometry Z H V) h

end AT14

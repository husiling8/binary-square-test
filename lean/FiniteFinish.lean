import ReadColumns
import StripComparisons

/-! Finite statements still to construct. No strip limits, asymptotic
    inequalities or choices of auxiliary prices appear in these hypotheses. -/
namespace AT14
noncomputable section

def symCost (F : ArrayValue) (r : ℕ → Row) (j : ℕ) :=
  expenses F (symColumn j (symAct r j))

def stackCost (F : ArrayValue) (r : ℕ → Row) (j : ℕ) :=
  expenses F (pileColumn j (piled r j))

/-- Proposition 5.1 at fixed length, height, multiplicity and type.
    deltaCost is the sum of all endpoint detours by exactDetour. -/
def FiniteTypes (F : ArrayValue) : Prop :=
  ∀ (r : ℕ → Row) (j : ℕ),
    Function.Injective (@emb (j+1)) → Function.Surjective (@kappa j) →
    (∀ z : Legs (j+1), kappa z = 0 ↔ ∃ x, emb x = z) →
    Function.Bijective (symAct r (j+2)) → Function.Bijective (symAct r j) →
    Function.Bijective (piled r (j+1)) →
    Restricts r (j+1) →
    (∀ z, kappa (piled r (j+1) z) = symAct r j (kappa z)) →
    ∀ h : ℝ, 0 < h → ∀ g : ℕ, 0 < g → ∀ N : ℕ, 0 < N → ∀ k ≤ N,
      (k : ℝ)*symCost F r (j+2) h g + ((N-k : ℕ) : ℝ)*symCost F r j h g +
        (2*g - deltaCost h g)*Real.log (N.choose k : ℝ) ≤
      (N : ℝ)*stackCost F r (j+1) h g

/-- Proposition 5.2 with equal half-heights. Only the added row is binary. -/
def FiniteStack (F : ArrayValue) : Prop :=
  ∀ (r : ℕ → Row) (j : ℕ), invertibleRow (r j) → Function.Bijective (symAct r j) →
    ∀ h : ℝ, 0 < h → ∀ g : ℕ, 0 < g →
    stackCost F r j (h+h) g ≤ expenses F (rowColumn (r j)) h g + symCost F r j h g +
      (2*h*Real.log ((j : ℝ)+1) + 2*h*Real.log 2)

variable {F : ArrayValue}

theorem lawsFromFinite (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (T : FiniteTypes F) (S : FiniteStack F) :
    StripLaws (concretePrices F) where
  base := by
    change stripValue (expenses F (symColumn 0 id)) = 1
    rw [symIdentity,unitPrice Z H V]
  cap := by
    intro R _
    simpa using realColumnCap Z H V (rowColumn R) (by decide)
  nonneg := fun _ _ _ => valueNonnegative _
  subquot := by
    intro r j a b c d e f g k
    have L : TypeCost (symCost F r (j+2)) (symCost F r j) (stackCost F r (j+1)) :=
      fun h p => ⟨deltaCost h,detourLimit h,T r j a b c d e f g k h p⟩
    exact stripSubquot (actualCost Z H V _ (by positivity))
      (actualCost Z H V _ (by positivity)) (actualCost Z H V _ (by positivity)) L
  stack := by
    intro r j a b
    have L : StackCost (expenses F (rowColumn (r j))) (symCost F r j) (stackCost F r j) :=
      fun h p => ⟨_,S r j a b h p⟩
    exact stripStack (actualCost Z H V _ (by decide)) (actualCost Z H V _ (by positivity))
      (actualCost Z H V _ (by positivity)) L

/-- Conditional reduction of Theorem 1.1 for the same finite-array value F. -/
theorem squareFromFinite (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (T : FiniteTypes F) (S : FiniteStack F) {U : Tensor} (h : liftModTwo U) :
    F.val (onSquare U) = 4 * Real.log 2 :=
  le_antisymm (squareUpper Z H U)
    (squareLower Z H V U (binaryStrip (lawsFromFinite Z H V T S) h))

end
end AT14

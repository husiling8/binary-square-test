import FlatLaws
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

variable {E : I → Type}
abbrev doubled (E : I → Type) (i : I) := Bool × E i

def branch (b : Bool) (A : family E → ℚ) (z : family (doubled E)) :=
  if ∀ i, (z i).1 = b then A (fun i => (z i).2) else 0

def diagonalSum (A B : family E → ℚ) : family (doubled E) → ℚ :=
  branch false A + branch true B

def foldLeg (E : I → Type) (i : I) (y : E i) (x : doubled E i) : ℚ :=
  if x.2 = y then 1 else 0

variable [Fintype I] [∀ i, Fintype (E i)]

theorem foldEntry (b : Bool) (A : family E → ℚ) (y : family E) :
    matrixAction (foldLeg E) (branch b A) y = A y := by
  let z : family (doubled E) := fun i => (b,y i)
  unfold matrixAction
  rw [Finset.sum_eq_single z]
  · simp [branch,foldLeg,z]
  · intro x _ hx
    by_cases e : ∀ i, (x i).1 = b
    · have h : ∃ i, (x i).2 ≠ y i := by
        by_contra! h
        exact hx (funext fun i => Prod.ext (e i) (h i))
      obtain ⟨i,hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [foldLeg,hi]),zero_mul]
    · simp [branch,e]
  · simp

theorem foldSum (A B : family E → ℚ) :
    matrixAction (foldLeg E) (diagonalSum A B) = A+B := by
  funext y
  simp only [matrixAction,diagonalSum,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (foldEntry false A y) (foldEntry true B y)

theorem sourceLive {D : I → Type} (M : ∀ i, D i → E i → ℚ)
    {A : family E → ℚ} (h : NonzeroEntries (matrixAction M A)) : NonzeroEntries A := by
  obtain ⟨x,hx⟩ := h
  by_contra H
  unfold NonzeroEntries at H
  push Not at H
  simp [matrixAction,H] at hx

/-- Only the same-format direct-sum identity is needed. -/
structure SpectrumAt (p : I → Site) (Q : BasisValue) (u : ℝ) (R : BasisValue) : Prop where
  prices : ∀ {D : I → Type} [∀ i, Fintype (D i)] (A : family D → ℚ),
    NonzeroEntries A → 0 < R p D A ∧ Q p D A = u * Real.log (R p D A)
  unit : R p (fun _ => Fin 2) (labelTensor I 2) = 2
  monotone : ∀ {D G : I → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (G i)]
    (M : ∀ i, G i → D i → ℚ) (A : family D → ℚ),
    NonzeroEntries A → NonzeroEntries (matrixAction M A) →
    R p G (matrixAction M A) ≤ R p D A
  multiply : ∀ {D G : I → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (G i)]
    (A : family D → ℚ) (B : family G → ℚ), NonzeroEntries A → NonzeroEntries B →
    R p (fun i => D i × G i) (legProduct A B) = R p D A * R p G B
  direct : ∀ {D : I → Type} [∀ i, Fintype (D i)] (A B : family D → ℚ),
    NonzeroEntries A → NonzeroEntries B →
    R p (doubled D) (diagonalSum A B) = R p D A + R p D B

theorem spectralFold {p : I → Site} {u : ℝ} {R : BasisValue} (S : SpectrumAt p Q u R)
    (A B : family E → ℚ) (a : NonzeroEntries A) (b : NonzeroEntries B)
    (h : NonzeroEntries (A+B)) : R p E (A+B) ≤ R p E A + R p E B := by
  have e : NonzeroEntries (matrixAction (foldLeg E) (diagonalSum A B)) := by
    rw [foldSum]; exact h
  have L := S.monotone (foldLeg E) _ (sourceLive _ e) e
  rwa [foldSum,S.direct A B a b] at L

end
end AT14

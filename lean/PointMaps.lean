import Fold
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

def justRename {X Y : Type} (K : Y → X → ℚ) :=
  ∃ e : X ≃ Y, ∀ y x, K y x = if e x = y then 1 else 0

theorem splitAtSite {X Y : Type} [Fintype X] [Fintype Y] (K : Y → X → ℚ) (b : Prop) :
    ∃ (Z : Type) (_ : Fintype Z) (M : Z → X → ℚ) (N : Y → Z → ℚ),
      (¬ b → justRename M) ∧ (b → justRename N) ∧
      (¬ b → justRename K → justRename N) ∧
      ∀ y x, (∑ z, N y z * M z x) = K y x := by
  by_cases h : b
  · refine ⟨Y,inferInstance,K,fun y z => if z = y then 1 else 0,by simp [h],
      fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩,by simp [h],?_⟩
    intro y x
    simp [ite_mul]
  · refine ⟨X,inferInstance,fun z x => if x = z then 1 else 0,K,
      fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩,by simp [h],fun _ e => e,?_⟩
    intro y x
    simp [mul_ite]

variable [Fintype I] {E D G : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (G i)]

theorem composePoint (M : ∀ i, G i → E i → ℚ) (N : ∀ i, D i → G i → ℚ)
    (K : ∀ i, D i → E i → ℚ) (A : family E → ℚ)
    (e : ∀ i y x, (∑ z, N i y z * M i z x) = K i y x) :
    matrixAction N (matrixAction M A) = matrixAction K A := by
  funext y
  unfold matrixAction
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [← e,Fintype.prod_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib,mul_assoc]

def PointLaw (Q : BasisValue) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Site), Function.Injective p →
  ∀ {E D : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    (M : ∀ i, D i → E i → ℚ), (∃ a, ∀ i, i ≠ a → justRename (M i)) →
    ∀ A : family E → ℚ, NonzeroEntries A → NonzeroEntries (matrixAction M A) →
      Q p D (matrixAction M A) ≤ Q p E A

theorem applyPoints (H : PointLaw Q) (C : ConstLaw Q) (p : I → Site)
    (inj : Function.Injective p) (S : Finset I) [∀ i, Fintype (D i)]
    (K : ∀ i, D i → E i → ℚ) (h : ∀ i ∉ S, justRename (K i)) (A : family E → ℚ)
    (a : NonzeroEntries A) (k : NonzeroEntries (matrixAction K A)) :
    Q p D (matrixAction K A) ≤ Q p E A := by
  induction S using Finset.induction_on generalizing E D with
  | empty =>
    by_cases w : Nonempty I
    · exact H p inj K ⟨w.some,fun i _ => h i (by simp)⟩ A a k
    · have g : posConstant p := fun i _ => False.elim (w ⟨i⟩)
      exact le_of_eq ((C p g _ k).trans (C p g _ a).symm)
  | @insert j S _ ih =>
    choose L inst M N r using fun i => splitAtSite (K i) (i = j)
    letI : ∀ i, Fintype (L i) := inst
    have eq := composePoint M N K A (fun i => (r i).2.2.2)
    have out : NonzeroEntries (matrixAction N (matrixAction M A)) := by rw [eq]; exact k
    have mid := sourceLive N out
    have step := H p inj M ⟨j,fun i => (r i).1⟩ A a mid
    have rest : ∀ i ∉ S, justRename (N i) := by
      intro i hi
      by_cases d : i = j
      · exact (r i).2.1 d
      · exact (r i).2.2.1 d (h i (by simp [d,hi]))
    have m := ih N rest _ mid out
    rw [eq] at m
    exact m.trans step

end
end AT14

import FibreMaps
namespace AT14
noncomputable section

open scoped Classical
variable {s t : Shape} {I : Type}

/-- A value on placed rational tensors with arbitrary finite leg sets and
    arbitrary finite bases. No laws on this function are built in. -/
abbrev BasisValue := ∀ {I : Type} [Fintype I], (I → Site) →
  (E : I → Type) → [∀ i, Fintype (E i)] → (((i : I) → E i) → ℚ) → ℝ

def rebase (A : Arr s) {E : I → Type} (e : Ix s ≃ ((i : I) → E i)) :
    ((i : I) → E i) → ℚ := fun x => A (e.symm x)

def plain (Q : BasisValue) (A : Arr s) :=
  Q (location s) (Letters s) (rebase A (Equiv.ofBijective _ (coordsIso s)))

def grouped (Q : BasisValue) [Fintype I] (p : I → Site) (f : Leaf s → I) (A : Arr s) :=
  Q p (Fibre s f) (rebase A (bundleIx s f))

def legProduct {E D : I → Type} (A : ((i : I) → E i) → ℚ) (B : ((i : I) → D i) → ℚ) :
    ((i : I) → E i × D i) → ℚ := fun z => A (fun i => (z i).1) * B (fun i => (z i).2)

def matrixAction [Fintype I] {E D : I → Type} [∀ i, Fintype (E i)]
    (M : ∀ i, D i → E i → ℚ) (A : ((i : I) → E i) → ℚ) :
    ((i : I) → D i) → ℚ :=
  fun y => ∑ x, (∏ i, M i (y i) (x i)) * A x

def NonzeroEntries {α : Type} (A : α → ℚ) := ∃ x, A x ≠ 0

/-- Coordinate fragment of §2. Grouping is needed only from individual
    leaves. The translation assumption is listed separately. -/
structure PreflatRules (Q : BasisValue) : Prop where
  zero : ∀ s, plain Q (s := s) (fun _ => 0) = 0
  wireLaw : ∀ p q, plain Q (wire p q 2) = euclid p q * Real.log 2
  group : ∀ {s : Shape} {I : Type} [Fintype I] (p : I → Site) (f : Leaf s → I),
    (∀ a, p (f a) = location s a) → ∀ A : Arr s, grouped Q p f A = plain Q A
  mono : ∀ {I : Type} [Fintype I] (p : I → Site) {E D : I → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)] (M : ∀ i, D i → E i → ℚ)
    (A : ((i : I) → E i) → ℚ), NonzeroEntries A → NonzeroEntries (matrixAction M A) →
    Q p D (matrixAction M A) ≤ Q p E A
  product : ∀ {I : Type} [Fintype I] (p : I → Site) {E D : I → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    (A : ((i : I) → E i) → ℚ) (B : ((i : I) → D i) → ℚ),
    NonzeroEntries A → NonzeroEntries B →
    Q p (fun i => E i × D i) (legProduct A B) = Q p E A + Q p D B

def ShiftLaw (Q : BasisValue) : Prop :=
  ∀ (v : Site) (s t : Shape) (f : Ix t → Ix s), Shift v s t f →
    ∀ A : Arr s, plain Q (s := t) (fun y => A (f y)) = plain Q A

def ixFinite : (s : Shape) → Fintype (Ix s)
  | .leg _ n => inferInstanceAs (Fintype (Fin n))
  | .pair s t =>
    letI := ixFinite s
    letI := ixFinite t
    inferInstanceAs (Fintype (Ix s × Ix t))

theorem sumGrid (s : Shape) (A : Arr s) :
    letI := ixFinite s
    (∑ x, A x) = grid s A := by
  induction s with
  | leg p n => exact (fsumUniv (n := n) A).symm
  | pair s t L R =>
    letI := ixFinite s
    letI := ixFinite t
    exact (Fintype.sum_prod_type (fun x : Ix s × Ix t => A x)).trans
      (by simp_rw [R,L]; rfl)

theorem rebaseNZ {A : Arr s} (h : Active A) {E : I → Type}
    (e : Ix s ≃ ((i : I) → E i)) : NonzeroEntries (rebase A e) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨e x,by simpa [rebase] using hx⟩

theorem actionGrid [Fintype I] (f : Leaf s → I) (g : Leaf t → I)
    (M : ∀ i, Fibre t g i → Fibre s f i → ℚ) (A : Arr s) :
    matrixAction M (rebase A (bundleIx s f)) =
    rebase (act (legMap f g M) A) (bundleIx t g) := by
  letI := ixFinite s
  funext y
  unfold matrixAction
  rw [← Equiv.sum_comp (bundleIx s f)]
  simp only [rebase,Equiv.symm_apply_apply,act,legMap,Equiv.apply_symm_apply]
  exact sumGrid s _

end
end AT14

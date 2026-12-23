import FlatLaws
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

/-- The representative Q gives prices only on the nonzero domain.
    No use is made of its value on zero. -/
def atZero (Q : BasisValue) : BasisValue :=
  fun p E _ A => if NonzeroEntries A then Q p E A else 0

theorem atZeroLive [Fintype I] (p : I → Site) {E : I → Type} [∀ i, Fintype (E i)]
    {A : family E → ℚ} (h : NonzeroEntries A) : atZero Q p E A = Q p E A :=
  if_pos h

theorem atZeroEmpty (Q : BasisValue) : AllZero (atZero Q) := by
  intro I _ p E _
  simp [atZero,NonzeroEntries]

theorem labelNZ (I : Type) (n : ℕ) (h : 0 < n) :
    NonzeroEntries (labelTensor I n) :=
  ⟨fun _ => ⟨0,h⟩,by simp [labelTensor]⟩

theorem pushNZ {E : I → Type} (f : I → J) {A : family E → ℚ} (h : NonzeroEntries A) :
    NonzeroEntries (pushEntries f A) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨fun _ i => x i.val,hx⟩

theorem tensorNZ {E D : I → Type} {A : family E → ℚ} {B : family D → ℚ}
    (h : NonzeroEntries A) (k : NonzeroEntries B) : NonzeroEntries (legProduct A B) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨fun i => (x i,y i),mul_ne_zero hx hy⟩

theorem normalizeFlat (R : NZRules Q) (W : WireLaw Q) (C : ConstLaw Q) (S : SumLaw Q) :
    EtoFlat (atZero Q) where
  mono := by
    intro I _ p E D _ _ M A h k
    rw [atZeroLive p k,atZeroLive p h]
    exact R.mono p M A h k
  mul := by
    intro I _ p E D _ _ A B h k
    rw [atZeroLive p (tensorNZ h k),atZeroLive p h,atZeroLive p k]
    exact R.mul p A B h k
  push := by
    intro I J _ _ p f E _ A h
    rw [atZeroLive p (pushNZ f h),atZeroLive _ h]
    exact R.push p f A h
  zero := atZeroEmpty Q
  add := by
    intro I _ p E _ A B h k l
    simpa only [atZero,if_pos h,if_pos k,if_pos l,if_pos (labelNZ I 2 (by decide))] using S p A B h k l
  constant := by
    intro I _ p c E _ A h
    exact (atZeroLive p h).trans (C p c A h)
  wirePrice := by
    intro p q
    have h := rebaseNZ (activeWire p q (by decide : 0 < 2))
      (Equiv.ofBijective _ (coordsIso (wireShape p q 2)))
    exact (atZeroLive _ h).trans (W p q)

theorem positiveFold {u a b c : ℝ} (hu : 0 < u)
    (h : Real.exp (c/u) ≤ Real.exp (a/u) + Real.exp (b/u)) :
    c ≤ max a b + u * Real.log 2 := by
  have L := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left a b) hu.le)
  have R := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right a b) hu.le)
  have t : c/u ≤ Real.log 2 + max a b/u := by
    rw [← Real.exp_le_exp,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith
  rw [div_le_iff₀ hu,add_mul,div_mul_cancel₀ _ hu.ne'] at t
  linarith

theorem sumFromFold (C : ConstLaw Q)
    (h : ∀ {I : Type} [Fintype I] (p : I → Site), ¬posConstant p →
      ∃ u : ℝ, 0 < u ∧ Q p (fun _ => Fin 2) (labelTensor I 2) = u * Real.log 2 ∧
        ∀ {E : I → Type} [∀ i, Fintype (E i)] (A B : family E → ℚ),
        NonzeroEntries A → NonzeroEntries B → NonzeroEntries (A+B) →
        Real.exp (Q p E (A+B)/u) ≤ Real.exp (Q p E A/u) + Real.exp (Q p E B/u)) :
    SumLaw Q := by
  intro I _ p E _ A B a b d
  change Q p E (A+B) ≤ max (Q p E A) (Q p E B) + Q p (fun _ => Fin 2) (labelTensor I 2)
  by_cases t : posConstant p
  · simp only [C p t _ d,C p t _ a,C p t _ b,C p t _ (labelNZ I 2 (by decide))]
    simp
  · obtain ⟨u,hu,L,H⟩ := h p t
    rw [L]
    exact positiveFold hu (H A B a b d)

end
end AT14

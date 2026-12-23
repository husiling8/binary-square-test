import Fold
import ZeroExtension
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

/-- Only the width and label identities used in the forward inclusion.
    On nonconstant placements the witness is fixed by the binary label. -/
def LabelFold (Q : BasisValue) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Site), ¬posConstant p →
    ∃ u : ℝ, 0 < u ∧
      (∀ n : ℕ, 0 < n → Q p (fun _ => Fin n) (labelTensor I n) = u * Real.log n) ∧
      ∀ {E : I → Type} [∀ i, Fintype (E i)] (A B : family E → ℚ),
        NonzeroEntries A → NonzeroEntries B → NonzeroEntries (A+B) →
        Real.exp (Q p E (A+B)/u) ≤ Real.exp (Q p E A/u) + Real.exp (Q p E B/u)

/-- Coordinate consequences of G1--G7. Reindexing, regrouping and insertion
    are used together as push, point maps as simultaneous leg restrictions. -/
structure GR2Data (Q : BasisValue) : Prop extends NZRules Q where
  constant : ConstLaw Q
  wirePrice : WireLaw Q
  normalized : LabelFold Q

theorem geometricFlat (H : GR2Data Q) : EtoFlat (atZero Q) := by
  apply normalizeFlat H.toNZRules H.wirePrice H.constant
  apply sumFromFold H.constant
  intro I _ p hp
  obtain ⟨u,hu,g,t⟩ := H.normalized p hp
  exact ⟨u,hu,by simpa using g 2 (by decide),t⟩

/-- Prices on original leg coordinates after identifying tensors with
    their grouped versions. No homogeneity is needed in the forward direction. -/
structure SpectralData (Q : BasisValue) : Prop where
  constant : ConstLaw Q
  wirePrice : WireLaw Q
  push : ∀ {I J : Type} [Fintype I] [Fintype J] (p : J → Site) (f : I → J)
    {E : I → Type} [∀ i, Fintype (E i)] (A : family E → ℚ), NonzeroEntries A →
    Q p (pushed E f) (pushEntries f A) = Q (p ∘ f) E A
  point : ∀ {I : Type} [Fintype I] (p : I → Site), ¬posConstant p →
    ∃ (u : ℝ) (R : BasisValue), 0 < u ∧ SpectrumAt p Q u R

theorem spectralNZ (H : SpectralData Q) : NZRules Q where
  push := H.push
  mono := by
    intro I _ p E D _ _ M A a b
    by_cases t : posConstant p
    · exact le_of_eq ((H.constant p t _ b).trans (H.constant p t _ a).symm)
    obtain ⟨u,R,hu,S⟩ := H.point p t
    obtain ⟨h1,e1⟩ := S.prices A a
    obtain ⟨h2,e2⟩ := S.prices _ b
    rw [e1,e2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log h2 (S.monotone M A a b)) hu.le
  mul := by
    intro I _ p E D _ _ A B a b
    by_cases t : posConstant p
    · simp only [H.constant p t _ a,H.constant p t _ b,H.constant p t _ (tensorNZ a b),
        add_zero]
    obtain ⟨u,R,hu,S⟩ := H.point p t
    obtain ⟨h1,e1⟩ := S.prices A a
    obtain ⟨h2,e2⟩ := S.prices B b
    rw [(S.prices _ (tensorNZ a b)).2,e1,e2,S.multiply _ _ a b,
      Real.log_mul h1.ne' h2.ne',mul_add]

theorem spectralFlat (H : SpectralData Q) : EtoFlat (atZero Q) := by
  apply normalizeFlat (spectralNZ H) H.wirePrice H.constant
  apply sumFromFold H.constant
  intro I _ p hp
  obtain ⟨u,R,hu,S⟩ := H.point p hp
  refine ⟨u,hu,?_,?_⟩
  · rw [(S.prices _ (labelNZ I 2 (by decide))).2,S.unit]
  · intro E _ A B a b d
    have eq (X : family E → ℚ) (hx : NonzeroEntries X) :
        Real.exp (Q p E X/u) = R p E X := by
      obtain ⟨r,k⟩ := S.prices X hx
      rw [k,mul_div_cancel_left₀ _ hu.ne',Real.exp_log r]
    rw [eq A a,eq B b,eq _ d]
    exact spectralFold S A B a b d

end
end AT14

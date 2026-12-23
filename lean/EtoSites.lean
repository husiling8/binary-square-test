import SiteRules
import PointMaps
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

/-- On distinct sites only. All tensor laws here concern nonzero tensors.
    These are the implications needed from G1--G7 in Eto 3.8. -/
structure GeometricSites (Q : BasisValue) : Prop where
  gather : GatherLaw Q
  same : ConstLaw Q
  wire : WireLaw Q
  pointRule : PointLaw Q
  multiply : ∀ {I : Type} [Fintype I] (p : I → Site), Function.Injective p →
    ∀ {E D : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
      (A : family E → ℚ) (B : family D → ℚ), NonzeroEntries A → NonzeroEntries B →
      Q p (fun i => E i × D i) (legProduct A B) = Q p E A + Q p D B
  normalized : ∀ {I : Type} [Fintype I] (p : I → Site), Function.Injective p →
    ¬posConstant p → ∃ u : ℝ, 0 < u ∧
      (∀ n : ℕ, 0 < n → Q p (fun _ => Fin n) (labelTensor I n) = u * Real.log n) ∧
      ∀ {E : I → Type} [∀ i, Fintype (E i)] (A B : family E → ℚ),
        NonzeroEntries A → NonzeroEntries B → NonzeroEntries (A+B) →
        Real.exp (Q p E (A+B)/u) ≤ Real.exp (Q p E A/u) + Real.exp (Q p E B/u)

/-- Forward spectral consequences needed only on distinct sites.
    δ is the local price scale. The existential R is used only at p. -/
structure SpectralSites (Q : BasisValue) : Prop where
  gather : GatherLaw Q
  same : ConstLaw Q
  wire : WireLaw Q
  point : ∀ {I : Type} [Fintype I] (p : I → Site), Function.Injective p →
    ¬posConstant p → ∃ (δ : ℝ) (R : BasisValue), 0 < δ ∧ SpectrumAt p Q δ R

theorem atConstant (C : ConstLaw Q) [Fintype I] (p : I → Site) (t : posConstant p)
    {E : I → Type} [∀ i, Fintype (E i)] (A B : family E → ℚ)
    (a : NonzeroEntries A) (b : NonzeroEntries B) (c : NonzeroEntries (A+B)) :
    Q p E (A+B) ≤ max (Q p E A) (Q p E B) + Q p (fun _ => Fin 2) (labelTensor I 2) := by
  simp only [C p t _ c,C p t _ a,C p t _ b,C p t _ (labelNZ I 2 (by decide))]
  simp

theorem geometryAtSites (H : GeometricSites Q) : SiteRules Q where
  gather := H.gather
  same := H.same
  wire := H.wire
  restrict := by
    intro I _ p inj E D _ _ M A h k
    exact applyPoints H.pointRule H.same p inj Finset.univ M (by simp) A h k
  multiply := H.multiply
  sum := by
    intro I _ p i E _ A B a b c
    by_cases t : posConstant p
    · exact atConstant H.same p t A B a b c
    obtain ⟨u,hu,g,d⟩ := H.normalized p i t
    have e : Q p (fun _ => Fin 2) (labelTensor I 2) = u * Real.log 2 :=
      by simpa using g 2 (by decide)
    rw [e]
    exact positiveFold hu (d A B a b c)

theorem spectrumAtSites (H : SpectralSites Q) : SiteRules Q where
  gather := H.gather
  same := H.same
  wire := H.wire
  restrict := by
    intro I _ p i E D _ _ M A a b
    by_cases t : posConstant p
    · exact le_of_eq ((H.same p t _ b).trans (H.same p t _ a).symm)
    obtain ⟨u,R,hu,S⟩ := H.point p i t
    obtain ⟨h1,e1⟩ := S.prices A a
    obtain ⟨h2,e2⟩ := S.prices _ b
    rw [e1,e2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log h2 (S.monotone M A a b)) hu.le
  multiply := by
    intro I _ p i E D _ _ A B a b
    by_cases t : posConstant p
    · simp only [H.same p t _ a,H.same p t _ b,H.same p t _ (tensorNZ a b),
        add_zero]
    obtain ⟨u,R,hu,S⟩ := H.point p i t
    obtain ⟨h1,e1⟩ := S.prices A a
    obtain ⟨h2,e2⟩ := S.prices B b
    rw [(S.prices _ (tensorNZ a b)).2,e1,e2,S.multiply _ _ a b,
      Real.log_mul h1.ne' h2.ne',mul_add]

  sum := by
    intro I _ p i E _ A B a b c
    by_cases t : posConstant p
    · exact atConstant H.same p t A B a b c
    obtain ⟨u,R,hu,S⟩ := H.point p i t
    rw [(S.prices _ (labelNZ I 2 (by decide))).2,S.unit]
    apply positiveFold hu
    have eq (X : family E → ℚ) (hx : NonzeroEntries X) :
        Real.exp (Q p E X/u) = R p E X := by
      obtain ⟨r,k⟩ := S.prices X hx
      rw [k,mul_div_cancel_left₀ _ hu.ne',Real.exp_log r]
    rw [eq A a,eq B b,eq _ c]
    exact spectralFold S A B a b c

/-- Forward transfer avoiding any identification of entire classes. -/
theorem etoSquare (M : EtoMidpoints)
    (H : EtoFlat Q ∨ GAlp Q ∨ (GeometricSites Q ∧ HomogeneousPrice Q) ∨
      (SpectralSites Q ∧ HomogeneousPrice Q)) : TwoLetterConclusion Q := by
  rcases H with h|h|h|h
  · exact flatSquare M h
  · exact alpSquare M h
  · exact restorePrice (flatSquare M (sitesFlat (geometryAtSites h.1)))
  · exact restorePrice (flatSquare M (sitesFlat (spectrumAtSites h.1)))

end
end AT14

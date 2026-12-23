import Midpoint
import Spectral
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

/-- The external input, separated from the four sets of source laws.
    It asks only for the parallel, equally spaced instance of A.11(a). -/
def EtoMidpoints : Prop := ∀ Q : BasisValue, EtoFlat Q → CommonMidpoint Q

def TwoLetterConclusion (Q : BasisValue) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α], Fintype.card α = 2 →
    ∀ U : α → α → α → α → ℤ,
    (∀ i j v w, ∃ k : ℤ, U i j v w = (if i = j ∧ v = w then 1 else 0) + 2*k) →
    Q (location four) (fun _ => α) (squareEntries U) = 4 * Real.log 2

theorem originalLive {α : Type} [Fintype α] [DecidableEq α] (size : Fintype.card α = 2)
    (U : α → α → α → α → ℤ)
    (h : ∀ i j v w, ∃ k : ℤ, U i j v w = (if i = j ∧ v = w then 1 else 0) + 2*k) :
    NonzeroEntries (squareEntries U) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  obtain ⟨k,hk⟩ := h i i i i
  simp at hk
  refine ⟨fun _ => i,?_⟩
  change (U i i i i : ℚ) ≠ 0
  exact_mod_cast (show U i i i i ≠ 0 by omega)

theorem restorePrice (h : TwoLetterConclusion (atZero Q)) : TwoLetterConclusion Q := by
  intro α _ _ size U e
  exact (atZeroLive (Q := Q) (location four) (originalLive size U e)).symm.trans (h size U e)

theorem flatSquare (M : EtoMidpoints) (H : EtoFlat Q) : TwoLetterConclusion Q := by
  intro α _ _ size U e
  exact squareTest (etoRules H) (translationFromMidpoint (etoRules H) (M Q H)) size U e

theorem alpSquare (M : EtoMidpoints) (H : GAlp Q) : TwoLetterConclusion Q :=
  flatSquare M H.1

theorem geometricSquare (M : EtoMidpoints) (H : GR2Data Q) : TwoLetterConclusion Q :=
  restorePrice (flatSquare M (geometricFlat H))

theorem spectralSquare (M : EtoMidpoints) (H : SpectralData Q) : TwoLetterConclusion Q :=
  restorePrice (flatSquare M (spectralFlat H))

/-- Four coordinate packages. G_R2 and G_EUC require only the forward
    consequences of the definitions, not a converse classification. -/
theorem fourClassSquare (M : EtoMidpoints)
    (H : EtoFlat Q ∨ GAlp Q ∨ (GR2Data Q ∧ HomogeneousPrice Q) ∨
      (SpectralData Q ∧ HomogeneousPrice Q)) : TwoLetterConclusion Q := by
  rcases H with h|h|h|h
  · exact flatSquare M h
  · exact alpSquare M h
  · exact geometricSquare M h.1
  · exact spectralSquare M h.1

end
end AT14

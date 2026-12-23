import ShiftPath
import MixStep
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

theorem zeroShiftPrice (P : PreflatRules Q) {s t : Shape} {f : Ix t → Ix s}
    (h : Shift 0 s t f) (A : Arr s) :
    plain Q (s := t) (fun i => A (f i)) = plain Q A := by
  symm
  apply pathCost P ⟨s,Equiv.refl _⟩ A f (shiftRead h).1
  intro p i j
  simpa [matchAt] using ((shiftRead h).2 p i j).symm

theorem flatMidpoint (V : EtoFlat Q) : CommonMidpoint Q := by
  intro v s t u f g h k A
  let P := etoRules V
  by_cases n : v = 0
  · subst v
    rw [zeroShiftPrice P k (fun i => A (f i)),zeroShiftPrice P h,two_mul]
  obtain ⟨ps,C,w,a,b,c⟩ := walkShape n s
  obtain ⟨hf,d⟩ := shiftRead h
  obtain ⟨hg,e⟩ := shiftRead k
  have T := jointWalk V ps w A
  have r := pathCost (s := s) P (C 0) A id Function.bijective_id a
  have m := pathCost P (C 1) A f hf (fun p i j => (b p _ _).trans (d p i j).symm)
  have z := pathCost (s := u) P (C 2) A (f ∘ g) (hf.comp hg)
    (fun p i j => ((c p _ _).trans (d (p-v) _ _).symm).trans (e p i j).symm)
  rw [r,m,z] at T
  exact T

theorem provedMidpoints : EtoMidpoints := fun _ V => flatMidpoint V

theorem flatTranslation (V : EtoFlat Q) : ShiftLaw Q :=
  translationFromMidpoint (etoRules V) (flatMidpoint V)

theorem flatBinary (V : EtoFlat Q) : TwoLetterConclusion Q :=
  flatSquare provedMidpoints V

theorem etoBinary
    (H : EtoFlat Q ∨ GAlp Q ∨ (GeometricSites Q ∧ HomogeneousPrice Q) ∨
      (SpectralSites Q ∧ HomogeneousPrice Q)) : TwoLetterConclusion Q :=
  etoSquare provedMidpoints H

/-- Expanded quantifiers. Neither positive homogeneity nor a midpoint
    hypothesis is required for this forward implication. -/
theorem siteBinary {α : Type} [Fintype α] [DecidableEq α]
    (H : EtoFlat Q ∨ GeometricSites Q ∨ SpectralSites Q)
    (size : Fintype.card α = 2) (U : α → α → α → α → ℤ)
    (h : ∀ i j v w, ∃ k : ℤ, U i j v w = (if i = j ∧ v = w then 1 else 0) + 2*k) :
    Q (location four) (fun _ => α) (squareEntries U) = 4 * Real.log 2 := by
  rcases H with a|a|a
  · exact flatBinary a size U h
  · exact restorePrice (flatBinary (sitesFlat (geometryAtSites a))) size U h
  · exact restorePrice (flatBinary (sitesFlat (spectrumAtSites a))) size U h

theorem etoBinaryData
    (H : EtoFlat Q ∨ GAlp Q ∨ (GR2Data Q ∧ HomogeneousPrice Q) ∨
      (SpectralData Q ∧ HomogeneousPrice Q)) : TwoLetterConclusion Q :=
  fourClassSquare provedMidpoints H


end
end AT14

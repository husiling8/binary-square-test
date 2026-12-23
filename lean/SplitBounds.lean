import WalkBounds
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

def splitLoss (p : Segment) := euclid p.x p.z * Real.log 2
theorem splitLossPos (p : Segment) : 0 ≤ splitLoss p :=
  mul_nonneg p.pos.le (Real.log_nonneg (by norm_num))

def Improvements (p : Segment) (c r : ℝ) (f g : Site → ℕ → ℝ) : Prop :=
  (∀ j, g p.x j ≤ r + f p.x j) ∧ (∀ j, g p.z j ≤ r + f p.z j) ∧
  ((∀ j, g p.y j ≤ r + f p.z j + c/2 + splitLoss p ∧
    g p.x j ≤ r + f p.z j + c + splitLoss p) ∨
   (∀ j, g p.y j ≤ r + f p.x j - c/2 + splitLoss p ∧
    g p.z j ≤ r + f p.x j - c + splitLoss p))

variable {I : Type} [Fintype I]
theorem improveTop (O : ZeroRule F) (H : BinaryWire F)
    (p : Segment) (C : ℕ → Frame Y) (A : I × Y → ℚ) (h : NonzeroEntries A)
    (c : ℝ) (S : SliceData I (c/euclid p.x p.z)) (j : ℕ) :
    let r := euclid p.x p.z * logSize S.R
    let f := score F C A
    let g := score F (fun i => twin p.x p.z S.R ⊠ₐ C i) (cutArray (channel S.top) A)
    g p.y j ≤ r + f p.z j + c/2 + splitLoss p ∧ g p.x j ≤ r + f p.z j + c + splitLoss p := by
  have k := mul_le_mul_of_nonneg_left S.upper p.pos.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ p.pos.ne'] at k
  have m := channelCost O H (C j) p.y p.x p.z A h S.top
  have x := channelCost O H (C j) p.x p.x p.z A h S.top
  rw [p.left,p.right] at m
  rw [selfDist] at x
  have n := splitLossPos p
  dsimp only [score,splitLoss] at *
  constructor <;> linarith

theorem improveBot (O : ZeroRule F) (H : BinaryWire F)
    (p : Segment) (C : ℕ → Frame Y) (A : I × Y → ℚ) (h : NonzeroEntries A)
    (c : ℝ) (S : SliceData I (c/euclid p.x p.z)) (j : ℕ) :
    let r := euclid p.x p.z * logSize S.R
    let f := score F C A
    let g := score F (fun i => twin p.x p.z S.R ⊠ₐ C i) (cutArray (reverseK (channel S.bot)) A)
    g p.y j ≤ r + f p.x j - c/2 + splitLoss p ∧ g p.z j ≤ r + f p.x j - c + splitLoss p := by
  have k := mul_le_mul_of_nonneg_left S.lower p.pos.le
  rw [mul_sub,mul_div_cancel₀ _ p.pos.ne'] at k
  have m := channelCost O H (C j) p.y p.z p.x A h S.bot
  have x := channelCost O H (C j) p.z p.z p.x A h S.bot
  rw [turnDist p.z p.y,turnDist p.y p.x,p.left,p.right] at m
  rw [selfDist,turnDist p.z p.x] at x
  have n := splitLossPos p
  dsimp only [score,splitLoss] at *
  rw [swapCut O, swapCut O]
  constructor <;> linarith

theorem chooseHalf (V : EtoFlat Q) (p : Segment) {ps : List Segment}
    {C : ℕ → Frame Y} (w : Walk ps C) (A : I × Y → ℚ) (h : NonzeroEntries A)
    (c : ℝ) (P : Finset Site) (x : p.x ∈ P) (y : p.y ∈ P) (z : p.z ∈ P)
    (e : covered P (C 1)) :
    let G := model Q (etoRules V)
    ∃ (Z : Type) (D : ℕ → Frame Z) (B : I × Z → ℚ) (r : ℝ), Walk ps D ∧
      r + score G C A p.y 1 ≤ score G D B p.y 1 + toll Q P ∧
        Improvements p c r (score G C A) (score G D B) := by
  let G := model Q (etoRules V)
  have O : ZeroRule G := (etoRules V).zero
  have H : BinaryWire G := (etoRules V).wireLaw
  obtain ⟨S⟩ := makeSlices I (c/euclid p.x p.z)
  let D (j : ℕ) := twin p.x p.z S.R ⊠ₐ C j
  let r := euclid p.x p.z * logSize S.R
  have l : covered P (pin p.y I ⊠ₐ D 1) := pairCover (fun _ => y)
    (pairCover (pairCover (fun _ => x) (fun _ => z)) e)
  have a := costSum V l (cutArray (channel S.top) A) (cutArray (reverseK (channel S.bot)) A)
  unfold D at a
  rw [splitValue O H _ _ _ _ _ h] at a
  have b (K : I → S.R → S.R → I → ℚ) :
      (∀ j, score G D (cutArray K A) p.x j ≤ r + score G C A p.x j) ∧
      (∀ j, score G D (cutArray K A) p.z j ≤ r + score G C A p.z j) :=
    ⟨fun j => baseCut O H _ _ _ _ h K,fun j => otherBase O H _ _ _ _ h K⟩
  change r + score G C A p.y 1 ≤ max (score G D (cutArray (channel S.top) A) p.y 1)
    (score G D (cutArray (reverseK (channel S.bot)) A) p.y 1) + toll Q P at a
  rcases le_total (score G D (cutArray (channel S.top) A) p.y 1)
      (score G D (cutArray (reverseK (channel S.bot)) A) p.y 1) with u|u
  · rw [max_eq_right u] at a
    exact ⟨_,D,cutArray (reverseK (channel S.bot)) A,r,walkStatic w _,a,(b _).1,(b _).2,Or.inr (improveBot O H p C A h c S)⟩
  · rw [max_eq_left u] at a
    exact ⟨_,D,cutArray (channel S.top) A,r,walkStatic w _,a,(b _).1,(b _).2,Or.inl (improveTop O H p C A h c S)⟩


end
end AT14

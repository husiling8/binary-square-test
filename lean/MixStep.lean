import Weights
import SplitBounds
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

theorem fixedScore (O : ZeroRule F) {I : Type} [Fintype I] {C : ℕ → Frame Y}
    (h : Walk [] C) (A : I × Y → ℚ) (x : Site) (j : ℕ) :
    score F C A x j = score F C A x 0 := by
  rw [Walk] at h
  apply sameCost (e := Equiv.refl _) O
  intro q a b
  exact and_congr Iff.rfl (h j q _ _)

theorem singleMix (V : EtoFlat Q) (p : Segment) :
    Mix (model Q (etoRules V)) p [] 0 := by
  let G := model Q (etoRules V)
  have O : ZeroRule G := (etoRules V).zero
  apply eraseError O _ _ _ (fun P => toll Q P + splitLoss p)
  intro I Y f C w A h P x y z e
  obtain ⟨Z,D,B,r,_,d,_,_,k⟩ :=
    chooseHalf V p w A h (score G C A p.x 1 - score G C A p.z 1) P x y z e
  unfold gap blend
  rw [fixedScore O w A p.z 2]
  have l := fixedScore O w A p.x 1
  have m := fixedScore O w A p.z 1
  rcases k with u|u <;> linarith [(u 1).1]

theorem halveMix (V : EtoFlat Q) (p : Segment) (ps : List Segment) {t : ℝ}
    (l : 0 ≤ t) (u : t ≤ 1/4) (H : Mix (model Q (etoRules V)) p ps t) :
    Mix (model Q (etoRules V)) p ps (t/2) := by
  let G := model Q (etoRules V)
  have O : ZeroRule G := (etoRules V).zero
  apply eraseError O _ _ _ (fun P => toll Q P + splitLoss p)
  intro I Y f C w A h P x y z e
  let g := score G C A
  obtain ⟨Z,D,B,r,v,d,L,R,k⟩ :=
    chooseHalf V p w A h (((g p.x 0 - g p.z 0)+(g p.x 2 - g p.z 2))/2) P x y z e
  have m := lowerWeight l u (splitLossPos p) (L 0) (L 2) (R 0) (R 2)
    (k.imp (fun a => (a 2).2) (fun b => (b 0).2))
  have n := H v B
  unfold gap at n ⊢
  linarith

def Joint (F : ArrayValue) (ps : List Segment) :=
  ∀ {X : Type} {C : ℕ → Frame X}, Walk ps C → ∀ A : X → ℚ,
    2 * cost F (C 1) A ≤ cost F (C 0) A + cost F (C 2) A

theorem startMix (V : EtoFlat Q) (p : Segment) (ps : List Segment)
    (H : Joint (model Q (etoRules V)) ps) :
    Mix (model Q (etoRules V)) p ps (1/4) := by
  intro I Y f C w A
  have m : Walk [] (fun _ => C 1) := by rw [Walk]; intro j q x y; rfl
  have n := singleMix V p m A
  have a := H (walkStatic w (pin p.x I)) A
  have b := H (walkStatic w (pin p.z I)) A
  unfold gap blend score at n ⊢
  linarith

theorem jointWalk (V : EtoFlat Q) (ps : List Segment) :
    Joint (model Q (etoRules V)) ps := by
  have O : ZeroRule (model Q (etoRules V)) := (etoRules V).zero
  induction ps with
  | nil =>
    intro X C h A
    rw [Walk] at h
    have e (j : ℕ) : cost (model Q (etoRules V)) (C j) A =
        cost (model Q (etoRules V)) (C 0) A := sameCost O (h j) A
    rw [e 1,e 2,two_mul]
  | cons p ps ih =>
    intro X C h A
    rw [Walk] at h
    obtain ⟨I,Y,f,D,r,w,d⟩ := h
    rw [sameCost O (d 1),sameCost O (d 0),sameCost O (d 2)]
    have B (n : ℕ) : let t : ℝ := 1/4 / 2^n
                     0 ≤ t ∧ t ≤ 1/4 ∧ Mix (model Q (etoRules V)) p ps t := by
      induction n with
      | zero =>
        dsimp only
        rw [pow_zero,div_one]
        exact ⟨by norm_num,le_rfl,startMix V p ps ih⟩
      | succ n a =>
        dsimp only at a ⊢
        rw [pow_succ,← div_div] 
        exact ⟨by linarith [a.1],by linarith [a.2.1],halveMix V p ps a.1 a.2.1 a.2.2⟩
    exact dyadicEnd (b := score (model Q (etoRules V)) D (fun y => A (r.symm y)) p.x 2)
      (c := score (model Q (etoRules V)) D (fun y => A (r.symm y)) p.z 0)
      (fun n => sub_nonpos.mp ((B n).2.2 w (fun y => A (r.symm y))))


end
end AT14

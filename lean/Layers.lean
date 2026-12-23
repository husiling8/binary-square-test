import StackEntries
namespace AT14
noncomputable section

def track (a b : ℝ) : ℕ → Shape
  | 0 => wireShape (2*((0 : ℕ) : ℝ),a) (2*((0 : ℕ) : ℝ),b) 2
  | g+1 => .pair (track a b g) (wireShape (2*((g+1 : ℕ) : ℝ),a) (2*((g+1 : ℕ) : ℝ),b) 2)

def readTrack (h a b : ℝ) : (g : ℕ) → Ix (track a b g) → Ix (ports h g)
  | 0, x => x
  | g+1, x => (readTrack h a b g x.1,x.2)

theorem shiftTrack (h a b u : ℝ) (e : a = -h+u) (f : b = h+u) (g : ℕ) :
    Shift (0,u) (ports h g) (track a b g) (readTrack h a b g) := by
  have v (i : ℕ) : Shift (0,u) (side h i)
      (wireShape (2*i,a) (2*i,b) 2) (fun x => x) :=
    .join (.leg (2*i,-h) (2*i,a) 2 (by ext <;> simp [e]))
      (.leg (2*i,h) (2*i,b) 2 (by ext <;> simp [f]))
  induction g with
  | zero => exact v 0
  | succ g ih => exact Shift.join ih (v (g+1))

theorem sameWireRoute (p q : Site) :
    Route (wireShape p q 2) (wireShape p q 2) id 0 := by
  have e := Route.join (.leg p p 2 (by decide)) (.leg q q 2 (by decide))
  simp [euclid] at e
  exact e

theorem trackRoute (a b : ℝ) (g : ℕ) :
    Route (track a b g) (track a b g) id 0 := by
  induction g with
  | zero => exact sameWireRoute _ _
  | succ g ih =>
    have u := Route.join ih (sameWireRoute (2*((g+1 : ℕ) : ℝ),a) (2*((g+1 : ℕ) : ℝ),b))
    rw [add_zero] at u
    exact u

def layerShape (a b : ℝ) (d g : ℕ) := Shape.pair (ends d g) (track a b g)

variable {d : ℕ}
def layer (C : Column d) (h a b : ℝ) (g : ℕ) : Arr (layerShape a b d g) :=
  fun x => entries C h g (readTrack h a b g x.2) x.1.1 x.1.2

theorem layerCost {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (C : Column d) (hd : 0 < d) (h a b u : ℝ) (e : a = -h+u) (f : b = h+u) (g : ℕ) :
    F.val (layer C h a b g) ≤ expenses F C h (g+1) + 2 * |u| * Real.log d := by
  let S := Rail (-1,u) (2*g+1,u) d (track a b g)
  let w : Ix S → Ix (layout d h g) := fun x => ((x.1.1,x.1.2),readTrack h a b g x.2)
  have q : Shift (0,u) (layout d h g) S w :=
    .join (.join (.leg (-1,0) (-1,u) d (by ext <;> simp))
      (.leg (2*g+1,0) (2*g+1,u) d (by ext <;> simp))) (shiftTrack h a b u e f g)
  let A : Arr S := fun x => strip C h g (w x)
  have price : F.val A = expenses F C h (g+1) := V _ _ _ _ q _
  have D (r : ℝ) : Route (.leg (r,u) d) (.leg (r,0) d)
      (fun i => i) (|u| * Real.log d) := by
    have t := Route.leg (r,u) (r,0) d hd
    simpa [euclid,Real.sqrt_sq_eq_abs] using t
  have r := Route.join (Route.join (D (-1)) (D (2*g+1))) (trackRoute a b g)
  rw [add_zero,← two_mul,← mul_assoc] at r
  by_cases live : Active (layer C h a b g)
  · have l : Active A := by
      obtain ⟨x,p⟩ := live
      exact ⟨((x.1.1,x.1.2),x.2),p⟩
    rw [← price]
    exact transport H r l live (fun y => rfl)
  · rw [inactiveValue Z live]
    exact add_nonneg (expenseNonneg Z _ _ _)
      (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))

end
end AT14

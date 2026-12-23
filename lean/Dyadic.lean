import Local
import Mathlib.Tactic.Linarith

namespace AT14

/-- Membership in 2 ℤ_(2), stated without any choices of reduced fraction. -/
def evenLocal (x : ℚ) : Prop := ∃ a b : ℤ, x * (2*(b : ℚ)+1) = 2*(a : ℚ)

theorem evenClosed : Closed evenLocal where
  zero := ⟨0,0,by simp⟩
  neg := by
    rintro x ⟨a,b,h⟩
    exact ⟨-a,b,by simp [h]⟩
  add := by
    rintro x y ⟨a,b,h⟩ ⟨c,d,k⟩
    refine ⟨a*(2*d+1)+c*(2*b+1), 2*b*d+b+d, ?_⟩
    push_cast
    calc
      _ = (x*(2*(b : ℚ)+1))*(2*d+1) + (y*(2*(d : ℚ)+1))*(2*b+1) := by ring
      _ = _ := by rw [h,k]; ring
  mul := by
    rintro x y ⟨a,b,h⟩ ⟨c,d,k⟩
    refine ⟨2*a*c, 2*b*d+b+d, ?_⟩
    push_cast
    calc
      _ = (x*(2*(b : ℚ)+1))*(y*(2*(d : ℚ)+1)) := by ring
      _ = _ := by rw [h,k]; ring

theorem oddNe (b : ℤ) : 2*(b : ℚ)+1 ≠ 0 := by
  intro h
  have : 2*b+1 = 0 := by exact_mod_cast h
  omega

theorem evenInv : HasInv evenLocal := by
  rintro x ⟨a,b,h⟩
  have e : x*(2*(b : ℚ)+1) = 2*((b+a : ℤ) : ℚ)+1 := by push_cast; linarith
  have nx : x ≠ 0 := by
    intro z
    apply oddNe (b+a)
    rw [← e,z,zero_mul]
  refine ⟨x⁻¹, ⟨-a,b+a,?_⟩, inv_mul_cancel₀ nx, mul_inv_cancel₀ nx⟩
  rw [← e, sub_mul, one_mul, ← mul_assoc, inv_mul_cancel₀ nx, one_mul]
  push_cast
  linarith

abbrev Row := Mat (Mat ℚ)
def good (X : Row) := small (small evenLocal) (X-1)

theorem goodInv (X : Row) (h : good X) :
    ∃ B, good B ∧ B*X = 1 ∧ X*B = 1 :=
  liftInv (closedMat evenClosed) (liftInv evenClosed evenInv) X h

theorem goodTau {X : Row} (h : good X) : good (tau X) := by
  obtain ⟨a,b,c,d⟩ := nearMat.mp h
  exact nearMat.mpr ⟨d, (closedMat evenClosed).neg b, (closedMat evenClosed).neg c, a⟩

end AT14

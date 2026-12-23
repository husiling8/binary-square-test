import Blocks
import Mathlib.Tactic.Abel

namespace AT14
variable {K : Type} [Ring K]

structure Closed (s : K → Prop) : Prop where
  zero : s 0
  add : ∀ {x y}, s x → s y → s (x+y)
  neg : ∀ {x}, s x → s (-x)
  mul : ∀ {x y}, s x → s y → s (x*y)

def HasInv (s : K → Prop) : Prop :=
  ∀ x, s (x-1) → ∃ u, s (u-1) ∧ u*x = 1 ∧ x*u = 1

def small (s : K → Prop) (X : Mat K) : Prop := s X.a ∧ s X.b ∧ s X.c ∧ s X.d

theorem closedMat {s : K → Prop} (C : Closed s) : Closed (small s) where
  zero := ⟨C.zero, C.zero, C.zero, C.zero⟩
  add := by
    rintro x y ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    exact ⟨C.add a e, C.add b f, C.add c g, C.add d h⟩
  neg := by
    rintro x ⟨a,b,c,d⟩
    exact ⟨C.neg a, C.neg b, C.neg c, C.neg d⟩
  mul := by
    rintro x y ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    exact ⟨C.add (C.mul a e) (C.mul b g), C.add (C.mul a f) (C.mul b h),
      C.add (C.mul c e) (C.mul d g), C.add (C.mul c f) (C.mul d h)⟩

theorem nearMat {s : K → Prop} {X : Mat K} :
    small s (X-1) ↔ s (X.a-1) ∧ s X.b ∧ s X.c ∧ s (X.d-1) := by
  simp [small, sub_eq_add_neg]

theorem nearMul {s : K → Prop} (C : Closed s) {x y : K}
    (hx : s (x-1)) (hy : s (y-1)) : s (x*y-1) := by
  have eq : x*y-1 = (x-1)*(y-1) + (x-1) + (y-1) := by
    rw [sub_mul, mul_sub, mul_one, one_mul]
    abel
  rw [eq]
  exact C.add (C.add (C.mul hx hy) hx) hy

theorem invProduct {s : K → Prop} (C : Closed s) {x y : K}
    (hx : ∃ u, s (u-1) ∧ u*x = 1 ∧ x*u = 1)
    (hy : ∃ v, s (v-1) ∧ v*y = 1 ∧ y*v = 1) :
    ∃ z, s (z-1) ∧ z*(x*y) = 1 ∧ (x*y)*z = 1 := by
  obtain ⟨u, U, L, R⟩ := hx
  obtain ⟨v, V, A, B⟩ := hy
  exact ⟨v*u, nearMul C V U, by rw [mul_assoc, ← mul_assoc u, L, one_mul, A],
    by rw [mul_assoc, ← mul_assoc y, B, one_mul, R]⟩

def lower (r : K) : Mat K := ⟨1,0,r,1⟩
def upper (r : K) : Mat K := ⟨1,r,0,1⟩
def diag (r t : K) : Mat K := ⟨r,0,0,t⟩

/-- Noncommutative block elimination. Only the two diagonal pivots
    require inversion, both congruent to the identity. -/
theorem liftInv {s : K → Prop} (C : Closed s) (H : HasInv s) :
    HasInv (small s) := by
  intro X h
  obtain ⟨a,b,c,d⟩ := nearMat.mp h
  obtain ⟨u,U,L,R⟩ := H _ a
  have cl : s (X.c*u) := by
    simpa [mul_sub] using C.add (C.mul c U) c
  have bu : s (u*X.b) := by
    simpa [sub_mul] using C.add (C.mul U b) b
  let e := X.d - X.c*u*X.b
  have ep : s (e-1) := by
    unfold e
    rw [sub_right_comm]
    simpa only [sub_eq_add_neg] using C.add d (C.neg (C.mul cl b))
  obtain ⟨v,V,A,B⟩ := H _ ep
  have fac : X = lower (X.c*u) * diag X.a e * upper (u*X.b) := by
    ext <;> simp [lower, diag, upper, e, mul_assoc, L, ← mul_assoc X.a u, R]
  rw [fac]
  apply invProduct (closedMat C)
  · apply invProduct (closedMat C)
    · exact ⟨lower (-(X.c*u)), nearMat.mpr ⟨by simpa [lower, upper] using C.zero, C.zero, C.neg cl,
        by simpa [lower, upper] using C.zero⟩, by ext <;> simp [lower], by ext <;> simp [lower]⟩
    · exact ⟨diag u v, nearMat.mpr ⟨U, C.zero, C.zero, V⟩,
        by ext <;> simp [diag, L, A], by ext <;> simp [diag, R, B]⟩
  · exact ⟨upper (-(u*X.b)), nearMat.mpr ⟨by simpa [lower, upper] using C.zero, C.neg bu, C.zero,
      by simpa [lower, upper] using C.zero⟩, by ext <;> simp [upper], by ext <;> simp [upper]⟩

end AT14

import Transport
import StripLimit

namespace AT14
noncomputable section

/-- Inputs precede outputs on each axis. The first column is centred at
    (0,0), so a single column at height one is literally the square. -/
abbrev Column (d : ℕ) := Fin d → Fin d → Fin 2 → Fin 2 → ℚ
def side (h : ℝ) (n : ℕ) := wireShape (2*n,-h) (2*n,h) 2

/-- n counts the columns after the first. -/
def ports (h : ℝ) : ℕ → Shape
  | 0 => side h 0
  | n+1 => .pair (ports h n) (side h (n+1))

def ends (d n : ℕ) := wireShape (-1,0) (2*n+1,0) d
def layout (d : ℕ) (h : ℝ) (n : ℕ) := Shape.pair (ends d n) (ports h n)

variable {d : ℕ}

def entries (C : Column d) (h : ℝ) :
    (n : ℕ) → Ix (ports h n) → Fin d → Fin d → ℚ
  | 0, v, i, j => C i j v.1 v.2
  | n+1, v, i, j => fsum d (fun k => entries C h n v.1 i k * C k j v.2.1 v.2.2)

def strip (C : Column d) (h : ℝ) (n : ℕ) : Arr (layout d h n) :=
  fun x => entries C h n x.2 x.1.1 x.1.2

def oneColumn (C : Column d) (h : ℝ) : Arr (columnShape d h) :=
  fun x => C x.1.1 x.1.2 x.2.1 x.2.2

def expenses (F : ArrayValue) (C : Column d) (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => F.val (strip C h n)

theorem firstExpense (F : ArrayValue) (C : Column d) (h : ℝ) :
    expenses F C h 1 = F.val (oneColumn C h) := by
  let A (u : ℝ) : Arr (.pair (wireShape (-1,0) (u+1,0) d) (wireShape (u,-h) (u,h) 2)) :=
    fun x => C x.1.1 x.1.2 x.2.1 x.2.2
  change F.val (A (2*((0 : ℕ) : ℝ))) = _
  rw [Nat.cast_zero,mul_zero]
  let B (u : ℝ) : Arr (.pair (wireShape (-1,0) (u,0) d) (wireShape (0,-h) (0,h) 2)) :=
    fun x => C x.1.1 x.1.2 x.2.1 x.2.2
  change F.val (B (0+1)) = _
  rw [zero_add]
  rfl

/-- This is the zero rule in Section 2, separate from the two laws
    applying only to nonzero arrays. -/
def ZeroRule (F : ArrayValue) : Prop := ∀ s : Shape, F.val (s := s) (fun _ => 0) = 0

theorem inactiveValue {F : ArrayValue} (Z : ZeroRule F) {s : Shape} {A : Arr s}
    (u : ¬ Active A) : F.val A = 0 := by
  have e : A = fun _ => 0 := funext (fun x => by by_contra h; exact u ⟨x,h⟩)
  rw [e,Z]

theorem arrayNonneg {F : ArrayValue} (Z : ZeroRule F) {s : Shape} (A : Arr s) :
    0 ≤ F.val A := by
  by_cases p : Active A
  · exact allActiveNonneg F p
  · exact (inactiveValue Z p).ge

theorem expenseNonneg {F : ArrayValue} (Z : ZeroRule F) (C : Column d) (h : ℝ) (n : ℕ) :
    0 ≤ expenses F C h n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact arrayNonneg Z _

theorem columnBound {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F)
    (C : Column d) (hd : 0 < d) {h : ℝ} (p : 0 < h) :
    expenses F C h 1 ≤ 2 * Real.log d + 2 * h * Real.log 2 := by
  rw [firstExpense]
  by_cases e : Active (oneColumn C h)
  · exact centreBound H p hd e
  · rw [inactiveValue Z e]
    have v := Real.log_natCast_nonneg d
    have w : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity

def samePorts (h k : ℝ) : (n : ℕ) → Ix (ports k n) → Ix (ports h n)
  | 0, v => v
  | n+1, v => (samePorts h k n v.1, v.2)

theorem sameEntries (C : Column d) (h k : ℝ) (n : ℕ) (v : Ix (ports k n))
    (i j : Fin d) : entries C h n (samePorts h k n v) i j = entries C k n v i j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [entries,samePorts,ih]

theorem portsRoute {h k : ℝ} (e : h ≤ k) (n : ℕ) :
    Route (ports h n) (ports k n) (samePorts h k n)
      (2*((n : ℝ)+1)*(k-h)*Real.log 2) := by
  have v (j : ℕ) : Route (side h j) (side k j) (fun x => x)
      (2*(k-h)*Real.log 2) := by
    have r := Route.join (.leg (2*j,-h) (2*j,-k) 2 (by decide))
      (.leg (2*j,h) (2*j,k) 2 (by decide))
    have a : euclid (2*j,-h) (2*j,-k) = k-h := by
      simp [euclid,Real.sqrt_sq_eq_abs]
      rw [abs_of_nonpos (by linarith : -k+h ≤ 0)]
      ring
    have b : euclid (2*j,h) (2*j,k) = k-h := by
      simp [euclid,Real.sqrt_sq_eq_abs,abs_of_nonneg (sub_nonneg.mpr e)]
    rw [a,b] at r
    convert r using 1
    push_cast; ring
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,mul_one]
    exact v 0
  | succ n ih =>
    convert Route.join ih (v (n+1)) using 1
    push_cast
    ring

theorem raiseCost {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F)
    (C : Column d) (hd : 0 < d) {h k : ℝ} (e : h ≤ k) (n : ℕ) :
    expenses F C k n ≤ expenses F C h n + 2*n*(k-h)*Real.log 2 := by
  cases n with
  | zero => simp [expenses]
  | succ n =>
    rw [expenses,expenses]
    push_cast
    by_cases a : Active (strip C k n)
    · let f : Ix (layout d k n) → Ix (layout d h n) := fun y => (y.1, samePorts h k n y.2)
      have D (y) : strip C h n (f y) = strip C k n y := sameEntries C h k n y.2 _ _
      have b : Active (strip C h n) := by
        obtain ⟨y,hy⟩ := a
        exact ⟨f y,by rw [D]; exact hy⟩
      have v := Route.join (.leg (-1,0) (-1,0) d hd) (.leg (2*n+1,0) (2*n+1,0) d hd)
      have w : Route (ends d n) (ends d n) id 0 := by
        simp only [euclid,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
          add_zero,Real.sqrt_zero,zero_mul] at v
        exact v
      have r := Route.join w (portsRoute e n)
      rw [zero_add] at r
      exact transport H r b a D
    · rw [inactiveValue Z a]
      have A := arrayNonneg Z (strip C h n)
      have U := sub_nonneg.mpr e
      have W : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity

theorem expensesRegular {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F)
    (C : Column d) (hd : 0 < d) (J : ∀ h, 0 < h → Subadditive (expenses F C h)) :
    FiniteCost (expenses F C) :=
  ⟨fun h _ => expenseNonneg Z C h,J,fun _ _ _ e n _ => raiseCost Z H C hd e n⟩

end
end AT14

import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! AT14 §6. Numerical consequences of the strip inequalities, over the reals. -/
namespace AT14

theorem leftSlope (x : ℕ → ℝ) (a : ℕ)
    (h : ∀ i < a, x (i+2) + x i ≤ 2 * x (i+1)) :
    ((a : ℝ)+1) * (x (a+1) - x a) ≤ x (a+1) - x 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := mul_le_mul_of_nonneg_left (h a (by omega))
      (show (0 : ℝ) ≤ (a : ℝ)+1 by positivity)
    push_cast
    linarith

theorem rightSlope (x : ℕ → ℝ) (p n : ℕ)
    (h : ∀ i < n, x (p+i+2) + x (p+i) ≤ 2 * x (p+i+1)) :
    x (p+n+1) - x p ≤ ((n : ℝ)+1) * (x (p+1) - x p) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have prev := ih (p+1) (by
      intro i hi
      rw [show p+1+i = p+(i+1) by omega]
      exact h (i+1) (by omega))
    rw [show p+1+n+1 = p+n.succ+1 by omega] at prev
    have step := mul_le_mul_of_nonneg_left (h 0 (by omega))
      (show (0 : ℝ) ≤ (n : ℝ)+1 by positivity)
    simp only [Nat.add_zero] at step
    push_cast
    linarith!

/-- j=1,...,m+n. r j is the price of the row indexed by j-m.
    t j is the price of the stack. No price or row is presumed to exist. -/
structure Window (m n : ℕ) (w : ℝ) (x r t : ℕ → ℝ) : Prop where
  start : x 0 = 1
  nonneg : ∀ j ≤ m+n+1, 0 ≤ x j
  centre : r m = w
  subquot : ∀ j, 1 ≤ j → j ≤ m+n → x (j+1) + x (j-1) ≤ t j
  stack : ∀ j, 1 ≤ j → j ≤ m+n → t j ≤ r j * x j
  binary : ∀ j, 1 ≤ j → j ≤ m+n → r j ≤ 2

theorem finiteWindow {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {w : ℝ} {x r t : ℕ → ℝ} (W : Window m n w x r t) :
    2 - 1/(m : ℝ) - 1/((n : ℝ)+1) < w := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a+1 := ⟨m-1, by omega⟩
  have step (i : ℕ) (hi : i < a+1+n) : x (i+2) + x i ≤ r (i+1) * x (i+1) :=
    (W.subquot (i+1) (by omega) hi).trans (W.stack (i+1) (by omega) hi)
  have conc (i : ℕ) (hi : i < a+1+n) : x (i+2) + x i ≤ 2 * x (i+1) :=
    (step i hi).trans (mul_le_mul_of_nonneg_right (W.binary (i+1) (by omega) hi)
      (W.nonneg (i+1) (by omega)))
  have L := leftSlope x a (fun i hi => conc i (by omega))
  rw [W.start] at L
  have R := rightSlope x (a+1) n (fun i hi => conc _ (by omega))
  have Fa : 0 < (a : ℝ)+1 := by positivity
  have Fn : 0 < (n : ℝ)+1 := by positivity
  have pos : 0 < x (a+1) := by
    by_contra! H
    have z := le_antisymm H (W.nonneg _ (by omega))
    have q := step a (by omega)
    rw [z, mul_zero] at q
    have za : x a = 0 := by linarith [W.nonneg (a+2) (by omega), W.nonneg a (by omega)]
    rw [z, za] at L
    linarith
  have l : x (a+1) - x a < x (a+1) / ((a : ℝ)+1) := by
    apply (lt_div_iff₀ Fa).2
    linarith
  have u : -x (a+1) / ((n : ℝ)+1) ≤ x (a+1+1) - x (a+1) := by
    apply (div_le_iff₀ Fn).2
    linarith [W.nonneg (a+1+n+1) le_rfl]
  have mid := step a (by omega)
  rw [W.centre] at mid
  push_cast
  apply lt_of_mul_lt_mul_right _ pos.le
  simp only [div_eq_mul_inv] at l u ⊢
  linarith

/-- The witnesses may depend on N, but not the price w being tested. -/
theorem allWindows {w : ℝ}
    (H : ∀ N : ℕ, 1 ≤ N → ∃ x r t, Window N N w x r t) : w = 2 := by
  obtain ⟨_, _, _, W⟩ := H 1 le_rfl
  have top : w ≤ 2 := W.centre ▸ W.binary 1 le_rfl (by omega)
  apply le_antisymm top
  by_contra! h
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2-w))
  have d : 0 < 2-w := by linarith
  have p : 0 < (N : ℝ)+1 := by positivity
  have small : 2 / ((N : ℝ)+1) < 2-w := by
    apply (div_lt_iff₀ p).2
    linarith [(div_lt_iff₀ d).1 hN]
  have mono : 1 / ((N : ℝ)+1+1) ≤ 1 / ((N : ℝ)+1) :=
    one_div_le_one_div_of_le p (by linarith)
  obtain ⟨x, r, t, V⟩ := H (N+1) (by omega)
  have L := finiteWindow (by omega) (by omega) V
  push_cast at L
  simp only [div_eq_mul_inv] at small mono L
  linarith

end AT14

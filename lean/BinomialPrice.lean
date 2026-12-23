import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AT14

/-- A linear factor cannot dominate powers with base strictly above one.
    Use exponent 2n and Bernoulli twice. -/
theorem powerLeOne {q : ℝ} (bound : ∀ m : ℕ, 0 < m → q^m ≤ (m : ℝ)+1) : q ≤ 1 := by
  by_contra! h
  let d := q-1
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / d^2)
  have pn : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have pn' : 0 < n := by exact_mod_cast pn
  have big := (div_lt_iff₀ (show 0 < d^2 by positivity)).mp hn
  have v := mul_lt_mul_of_pos_left big pn
  have W := one_add_mul_le_pow (show -2 ≤ d by linarith) n
  rw [show 1+d=q by unfold d; ring] at W
  have V := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1+n*d by positivity) W 2
  have X := bound (n*2) (by omega)
  rw [pow_mul] at X
  push_cast at X
  linarith [mul_pos pn hd]

theorem typePrices {x y z : ℝ} (pz : 0 < z)
    (H : ∀ N : ℕ, 0 < N → ∀ k ≤ N, x^k * y^(N-k) * (N.choose k : ℝ) ≤ z^N) :
    x+y ≤ z := by
  apply (div_le_one pz).mp
  apply powerLeOne
  intro N hN
  rw [div_pow,div_le_iff₀ (by positivity),add_pow]
  calc
    _ ≤ ∑ _k ∈ Finset.range (N+1), z^N :=
      Finset.sum_le_sum (fun k hk => H N hN k (by simp at hk; omega))
    _ = _ := by simp

/-- The normalized type inequalities imply the sum comparison.
    This avoids any entropy asymptotic and any uniformity in the type. -/
theorem exponentialPrices {x y z : ℝ}
    (H : ∀ N : ℕ, 0 < N → ∀ k ≤ N, (k : ℝ)*x + ((N-k : ℕ) : ℝ)*y +
      Real.log (N.choose k : ℝ) ≤ (N : ℝ)*z) :
    Real.exp x + Real.exp y ≤ Real.exp z := by
  apply typePrices (Real.exp_pos z)
  intro N hN k hk
  have p : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have e := Real.exp_le_exp.mpr (H N hN k hk)
  rw [Real.exp_add,Real.exp_add,Real.exp_log p,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_nat_mul] at e
  exact e

end AT14

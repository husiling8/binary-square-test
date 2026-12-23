import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 4. Only the finite inequalities are taken as input. -/
namespace AT14
noncomputable section
open Filter Set Topology

abbrev Costs := ℝ → ℕ → ℝ

structure FiniteCost (f : Costs) : Prop where
  positive : ∀ h, 0 < h → ∀ n, 0 ≤ f h n
  join : ∀ h, 0 < h → Subadditive (f h)
  move : ∀ h k, 0 < h → h ≤ k → ∀ n : ℕ, 0 < n →
    f k n ≤ f h n + 2 * n * (k-h) * Real.log 2

def rate (f : Costs) (h : ℝ) : ℝ := sInf ((fun n : ℕ => f h n / n) '' Ici 1)
def adjusted (f : Costs) (h : ℝ) : ℝ := rate f h / 2 - h * Real.log 2
def atHeight (f : Costs) (h : ℝ) : ℝ := Real.exp (adjusted f h)
def stripValue (f : Costs) : ℝ := sInf (atHeight f '' Ioi 0)

variable {f : Costs} {h k : ℝ}

theorem ratesBounded (H : FiniteCost f) (p : 0 < h) :
    BddBelow (range fun n : ℕ => f h n / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (H.positive _ p _) (by positivity)

theorem rateLimit (H : FiniteCost f) (p : 0 < h) :
    Tendsto (fun n : ℕ => f h n / n) atTop (𝓝 (rate f h)) := by
  have r := (H.join _ p).tendsto_lim (ratesBounded H p)
  rw [Subadditive.lim] at r
  exact r

theorem columnLimit (H : FiniteCost f) (p : 0 < h) :
    Tendsto (fun n : ℕ => f h n / (2*n)) atTop (𝓝 (rate f h / 2)) := by
  convert (rateLimit H p).div_const 2 using 1
  funext n
  ring

theorem rateLe (H : FiniteCost f) (p : 0 < h) {n : ℕ} (hn : 0 < n) :
    rate f h ≤ f h n / n := by
  have r := (H.join _ p).lim_le_div (ratesBounded H p) hn.ne'
  rw [Subadditive.lim] at r
  exact r

theorem heightDecreases (H : FiniteCost f) (p : 0 < h) (u : h ≤ k) :
    atHeight f k ≤ atHeight f h := by
  have L : rate f k ≤ rate f h + 2 * (k-h) * Real.log 2 := by
    apply le_of_tendsto_of_tendsto (rateLimit H (p.trans_le u))
      ((rateLimit H p).add_const _)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have P : (0 : ℝ) < n := by exact_mod_cast hn
    change f k n / n ≤ f h n / n + _
    rw [div_le_iff₀ P,add_mul,div_mul_cancel₀ _ P.ne']
    linarith [H.move _ _ p u n hn]
  unfold atHeight adjusted
  rw [Real.exp_le_exp]
  linarith

theorem atHeightPos (f : Costs) (h : ℝ) : 0 < atHeight f h := Real.exp_pos _

theorem valueNonnegative (f : Costs) : 0 ≤ stripValue f := by
  apply le_csInf ((show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi).image (atHeight f))
  rintro _ ⟨h,_,rfl⟩
  exact (atHeightPos _ _).le

theorem valueLe (f : Costs) (p : 0 < h) : stripValue f ≤ atHeight f h := by
  apply csInf_le _ (mem_image_of_mem _ (show h ∈ Ioi (0 : ℝ) from p))
  refine ⟨0,?_⟩
  rintro _ ⟨k,_,rfl⟩
  exact (atHeightPos _ _).le

theorem heightLimit (H : FiniteCost f) :
    Tendsto (atHeight f) atTop (𝓝 (stripValue f)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact ha.trans_le (valueLe f hk)
  · intro a ha
    obtain ⟨_,⟨h,p,rfl⟩,L⟩ := exists_lt_of_csInf_lt ((show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi).image (atHeight f)) ha
    filter_upwards [eventually_ge_atTop h] with k hk
    exact (heightDecreases H p hk).trans_lt L

theorem columnPrice (H : FiniteCost f) (p : 0 < h) :
    atHeight f h ≤ Real.exp (f h 1 / 2 - h * Real.log 2) := by
  have r := rateLe H p (n := 1) (by decide)
  norm_num at r
  unfold atHeight adjusted
  rw [Real.exp_le_exp]
  linarith

theorem squarePrice (H : FiniteCost f) :
    stripValue f ≤ Real.exp (f 1 1 / 2 - Real.log 2) := by
  apply (valueLe f zero_lt_one).trans
  simpa using columnPrice H zero_lt_one

theorem dimensionCap (H : FiniteCost f) {d : ℝ} (hd : 0 < d) (p : 0 < h)
    (b : f h 1 ≤ 2 * Real.log d + 2 * h * Real.log 2) :
    atHeight f h ≤ d := by
  apply (columnPrice H p).trans
  exact (Real.exp_le_exp.mpr (show _ ≤ Real.log d by linarith)).trans_eq (Real.exp_log hd)

theorem basePrice (H : FiniteCost f)
    (b : ∀ k, 0 < k → ∀ n : ℕ, 0 < n → f k n = 2*n*k*Real.log 2) :
    stripValue f = 1 := by
  apply tendsto_nhds_unique (heightLimit H)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have L : rate f k = 2*k*Real.log 2 := by
    apply tendsto_nhds_unique (rateLimit H hk)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [b k hk n hn]
    have pn : (n : ℝ) ≠ 0 := by positivity
    apply (eq_div_iff pn).mpr
    ring
  simp [atHeight,adjusted,L,show 2*k*Real.log 2 / 2 = k*Real.log 2 by ring]

end
end AT14

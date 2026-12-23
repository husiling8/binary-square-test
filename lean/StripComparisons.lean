import StripLimit
import BinomialPrice

namespace AT14
open Filter Topology
noncomputable section

/-- The error may depend on the height but not on the length. Equal
    half-heights suffice for the final comparison. -/
def StackCost (x y z : Costs) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ g : ℕ, 0 < g →
    z (h+h) g ≤ x h g + y h g + C

/-- The finite type inequality of Proposition 5.1. The total label detour b
    has sublinear growth at each fixed height. -/
def TypeCost (x y z : Costs) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ b : ℕ → ℝ,
    Tendsto (fun g : ℕ => b g / g) atTop (𝓝 0) ∧
    ∀ g : ℕ, 0 < g → ∀ N : ℕ, 0 < N → ∀ k ≤ N,
    (k : ℝ)*x h g + ((N-k : ℕ) : ℝ)*y h g +
      (2*g - b g)*Real.log (N.choose k : ℝ) ≤ (N : ℝ)*z h g

variable {x y z : Costs}

theorem stackHeight (X : FiniteCost x) (Y : FiniteCost y) (Z : FiniteCost z)
    (S : StackCost x y z) {h : ℝ} (p : 0 < h) :
    atHeight z (h+h) ≤ atHeight x h * atHeight y h := by
  obtain ⟨C,B⟩ := S h p
  have a : Tendsto (fun g : ℕ => C / (g : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have l : rate z (h+h) ≤ rate x h + rate y h + 0 := by
    apply le_of_tendsto_of_tendsto (rateLimit Z (add_pos p p))
      (((rateLimit X p).add (rateLimit Y p)).add a)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with g hg
    simpa only [add_div] using div_le_div_of_nonneg_right (B g hg) (Nat.cast_nonneg (α := ℝ) g)
  unfold atHeight adjusted
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem stripStack (X : FiniteCost x) (Y : FiniteCost y) (Z : FiniteCost z)
    (S : StackCost x y z) : stripValue z ≤ stripValue x * stripValue y := by
  apply ge_of_tendsto ((heightLimit X).mul (heightLimit Y))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h p
  exact (valueLe _ (add_pos p p)).trans (stackHeight X Y Z S p)

theorem typeHeight (X : FiniteCost x) (Y : FiniteCost y) (Z : FiniteCost z)
    (T : TypeCost x y z) {h : ℝ} (p : 0 < h) :
    atHeight x h + atHeight y h ≤ atHeight z h := by
  obtain ⟨b,E,B⟩ := T h p
  apply exponentialPrices
  intro N hN k hk
  let m : ℝ := ((N-k : ℕ) : ℝ)
  let c := Real.log (N.choose k : ℝ)
  have l : (k : ℝ)*rate x h + m*rate y h + (2-0)*c ≤ (N : ℝ)*rate z h := by
    have e := ((tendsto_const_nhds (x := (2 : ℝ))).sub E).mul_const c
    apply le_of_tendsto_of_tendsto
      ((((rateLimit X p).const_mul (k : ℝ)).add ((rateLimit Y p).const_mul m)).add e)
      ((rateLimit Z p).const_mul (N : ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with g hg
    have G : (g : ℝ) ≠ 0 := by positivity
    change (k : ℝ)*(x h g / g) + m*(y h g / g) + (2-b g/g)*c ≤ (N : ℝ)*(z h g/g)
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < g by positivity)
    rw [add_mul,add_mul,mul_assoc,mul_assoc m,div_mul_cancel₀ _ G,div_mul_cancel₀ _ G,
        mul_assoc (N : ℝ),div_mul_cancel₀ _ G,mul_right_comm _ c,sub_mul,div_mul_cancel₀ _ G]
    exact B g hg N hN k hk
  change (k : ℝ)*adjusted x h + m*adjusted y h + c ≤ (N : ℝ)*adjusted z h
  have r : m = (N : ℝ)-k := Nat.cast_sub hk
  rw [r] at l ⊢
  unfold adjusted
  linarith

theorem stripSubquot (X : FiniteCost x) (Y : FiniteCost y) (Z : FiniteCost z)
    (T : TypeCost x y z) : stripValue x + stripValue y ≤ stripValue z := by
  apply le_of_tendsto_of_tendsto ((heightLimit X).add (heightLimit Y)) (heightLimit Z)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h p
  exact typeHeight X Y Z T p

end
end AT14

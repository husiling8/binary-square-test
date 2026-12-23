import WireFormula
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace AT14
open Filter Topology
noncomputable section

def euclid (p q : Site) : ℝ := Real.sqrt ((q.1-p.1)^2 + (q.2-p.2)^2)
def natLog (n : ℕ) : ℝ := Real.log n
def BinaryWire (F : ArrayValue) : Prop :=
  ∀ p q, F.val (wire p q 2) = euclid p q * Real.log 2

theorem euclidLog {F : ArrayValue} (h : BinaryWire F) : Calibration F euclid natLog where
  lengths := fun _ _ => Real.sqrt_nonneg _
  logs := by
    constructor
    · intro m n p u
      exact Real.log_le_log (by positivity) (by exact_mod_cast u)
    · intro m n p u
      unfold natLog
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  binary := by intro p q; simpa [natLog] using h p q

theorem linePrice {F : ArrayValue} (h : BinaryWire F) (p q : Site) {m : ℕ} (hm : 0 < m) :
    F.val (wire p q m) = euclid p q * Real.log m := wireFormula (euclidLog h) _ _ hm

theorem euclidCopy {F : ArrayValue} (c : BinaryWire F) (a b z : Site)
    {m : ℕ} {s : Shape} {T : Fin m → Arr s} (h : live T) :
    F.val (extra a b z T) ≤ F.val (tag a b T) +
      (euclid a z + euclid b z - euclid a b) * Real.log m :=
  metricCopy (euclidLog c) a b z h

/-- Columns are numbered from zero. One endpoint excess for a half-strip. -/
def bump (h : ℝ) (i : ℕ) :=
  Real.sqrt ((2*(i : ℝ)+1)^2 + h^2) - (2*i+1)

def deltaCost (h : ℝ) (g : ℕ) := 4 * ∑ i ∈ Finset.range g, bump h i

theorem bumpPos (h : ℝ) (i : ℕ) : 0 ≤ bump h i := by
  have e := Real.sq_sqrt (show 0 ≤ (2*(i : ℝ)+1)^2 + h^2 by positivity)
  have u := Real.sqrt_nonneg ((2*(i : ℝ)+1)^2 + h^2)
  unfold bump
  nlinarith [sq_nonneg h]

theorem bumpLe (h : ℝ) (i : ℕ) :
    bump h i ≤ h^2 / (2*(2*(i : ℝ)+1)) := by
  apply (le_div_iff₀ (by positivity)).2
  have u := sq_nonneg (bump h i)
  unfold bump at *
  nlinarith [Real.sq_sqrt (show 0 ≤ (2*(i : ℝ)+1)^2 + h^2 by positivity)]

theorem bumpLimit (h : ℝ) : Tendsto (bump h) atTop (𝓝 0) := by
  have t : Tendsto (fun i : ℕ => 2*(2*(i : ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ))
      (fun i => by dsimp; linarith [Nat.cast_nonneg (α := ℝ) i]) tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (t.const_div_atTop (h^2)) (bumpPos h) (bumpLe h)

theorem detourLimit (h : ℝ) : Tendsto (fun g : ℕ => deltaCost h g / g) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards with g
    exact ha.trans_le (div_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun i _ => bumpPos h i))) (by positivity))
  · intro a ha
    obtain ⟨n,H⟩ := eventually_atTop.1 ((bumpLimit h).eventually (gt_mem_nhds
      (show 0 < a / 8 by positivity)))
    let C := ∑ i ∈ Finset.range n, bump h i
    have e (g : ℕ) (hg : n ≤ g) :
        (∑ i ∈ Finset.range g, bump h i) ≤ C + g * (a/8) := by
      induction g, hg using Nat.le_induction with
      | base => exact le_add_of_nonneg_right (by positivity)
      | succ i hi ih =>
        rw [Finset.sum_range_succ]
        push_cast
        linarith [H i hi]
    have v : Tendsto (fun g : ℕ => 4*C / (g : ℝ)) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop _
    filter_upwards [eventually_ge_atTop n,eventually_gt_atTop (0 : ℕ),
      v.eventually (gt_mem_nhds (show 0 < a/2 by positivity))] with g hg pg w
    have p : (0 : ℝ) < g := by positivity
    apply (div_lt_iff₀ p).2
    unfold deltaCost
    linarith [(div_lt_iff₀ p).mp w, e g hg]

def vertexExcess (h : ℝ) (g i : ℕ) :=
  euclid (0,0) (2*i+1,h) + euclid (2*g,0) (2*i+1,h) - euclid (0,0) (2*g,0)

theorem endpointFormula (h : ℝ) (g i : ℕ) (hi : i < g) :
    vertexExcess h g i = bump h i + bump h (g-1-i) := by
  have e : 2*((g-1-i : ℕ) : ℝ)+1 = -((2*(i : ℝ)+1)-2*g) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    ring
  unfold vertexExcess euclid bump
  simp only [sub_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,e,neg_sq,Real.sqrt_sq (show (0 : ℝ) ≤ 2*g by positivity)]
  ring

theorem exactDetour (h : ℝ) (g : ℕ) :
    (∑ i ∈ Finset.range g, (vertexExcess h g i + vertexExcess (-h) g i)) = deltaCost h g := by
  have e (w : ℝ) :
      (∑ i ∈ Finset.range g, vertexExcess w g i) = 2 * ∑ i ∈ Finset.range g, bump w i := by
    calc
      _ = ∑ i ∈ Finset.range g, (bump w i + bump w (g-1-i)) :=
        Finset.sum_congr rfl (fun i hi => endpointFormula w g i (Finset.mem_range.mp hi))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_reflect, two_mul]
  have r : bump (-h) = bump h := by funext i; simp [bump]
  rw [Finset.sum_add_distrib,e,e,r,deltaCost]
  ring

end
end AT14

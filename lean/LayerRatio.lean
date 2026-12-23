import Exterior
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

def logSize (I : Type) [Fintype I] := Real.log (Fintype.card I)

theorem levelBounds (t : ℝ) (r : ℕ) :
    ∃ q k : ℕ, r ≤ q ∧ 0 < k ∧ k < q ∧
      logSize (Layer q (k+1)) ≤ logSize (Layer q k) + t + Real.log 2 ∧
      logSize (Layer q (k-1)) ≤ logSize (Layer q k) - t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/Real.exp t)
  let k := n+r+1
  let a := ⌈(k : ℝ)*Real.exp t⌉₊
  let q := k+a
  have nk : n ≤ k := by unfold k; omega
  have kp : 0 < k := by unfold k; omega
  have E := Real.exp_pos t
  have one : 1 < (k : ℝ)*Real.exp t :=
    (div_lt_iff₀ E).mp (hn.trans_le (by exact_mod_cast nk))
  have lo : (k : ℝ)*Real.exp t ≤ a := Nat.le_ceil _
  have hi : (a : ℝ) < (k : ℝ)*Real.exp t + 1 := Nat.ceil_lt_add_one (by positivity)
  have ap : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith)
  have kq : k < q := by unfold q; omega
  refine ⟨q,k,by unfold q k; omega,kp,kq,?_⟩
  unfold logSize
  simp only [layerSize]
  have rp : 0 < (q.choose k : ℝ) := by exact_mod_cast Nat.choose_pos kq.le
  have up : 0 < (q.choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos kq
  have dn : 0 < (q.choose (k-1) : ℝ) := by exact_mod_cast Nat.choose_pos (show k-1 ≤ q by omega)
  constructor
  · have e := Nat.choose_succ_right_eq q k
    rw [show q-k = a by unfold q; omega] at e
    have L : (q.choose (k+1):ℝ) * ((k:ℝ)+1) = (q.choose k:ℝ)*a := by exact_mod_cast e
    have b : (q.choose (k+1):ℝ) ≤ q.choose k * Real.exp t * 2 := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < k+1 by positivity)
      rw [L]
      calc
        _ ≤ (q.choose k:ℝ) * (Real.exp t * 2 * (k+1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) rp.le
        _ = _ := by ring
    simpa [Real.log_mul rp.ne' E.ne',Real.log_mul (mul_pos rp E).ne' (by norm_num : (2:ℝ) ≠ 0)]
      using Real.log_le_log up b
  · have e := Nat.choose_succ_right_eq q (k-1)
    rw [show q-(k-1) = a+1 by unfold q; omega, Nat.sub_add_cancel kp] at e
    have L : (q.choose k:ℝ) * k = (q.choose (k-1):ℝ)*(a+1) := by exact_mod_cast e
    have b : (q.choose (k-1):ℝ) * Real.exp t ≤ q.choose k := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < k by positivity)
      rw [L,mul_assoc,mul_comm (Real.exp t)]
      exact mul_le_mul_of_nonneg_left (by linarith) dn.le
    have w := Real.log_le_log (mul_pos dn E) b
    rw [Real.log_mul dn.ne' E.ne',Real.log_exp] at w
    linarith

structure SliceData (I : Type) (t : ℝ) where
  R : Type
  U : Type
  D : Type
  [fr : Fintype R]
  [fu : Fintype U]
  [fd : Fintype D]
  [nr : Nonempty R]
  [nu : Nonempty U]
  [nd : Nonempty D]
  top : I → R → U → ℚ
  bot : I → R → D → ℚ
  car : ∀ i j a b, (∑ c, top i a c * top j b c) + (∑ c, bot i b c * bot j a c) =
    if i = j ∧ a = b then 1 else 0
  upper : logSize U ≤ logSize R + t + Real.log 2
  lower : logSize D ≤ logSize R - t
attribute [instance] SliceData.fr SliceData.fu SliceData.fd SliceData.nr SliceData.nu SliceData.nd

theorem inhabitedLayer {q k : ℕ} (h : k ≤ q) : Nonempty (Layer q k) :=
  Fintype.card_pos_iff.mp (by rw [layerSize]; exact Nat.choose_pos h)

theorem makeSlices (I : Type) [Fintype I] (t : ℝ) : Nonempty (SliceData I t) := by
  obtain ⟨q,k,r,h,g,u,d⟩ := levelBounds t (Fintype.card I)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin q) (by simpa)
  refine ⟨{ R := Layer q k, U := Layer q (k+1), D := Layer q (k-1)
            nr := inhabitedLayer g.le, nu := inhabitedLayer g, nd := inhabitedLayer (by omega)
            top := fun i => raiseEntry (e i), bot := fun i => dropEntry (e i)
            upper := u, lower := d, car := ?_ }⟩
  intro i j a b
  by_cases d : a = b <;> simpa [d] using wedgeIdentity (e i) (e j) a b


end
end AT14

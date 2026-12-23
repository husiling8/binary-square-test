import Wires

namespace AT14

/-- One actual local restriction for every positive copy count.
    The number of sample labels can be padded to any larger size. -/
theorem leadingMap {s t : Shape} (A : Arr s) (P : ℚ → Arr t)
    {D : ℕ} (hp : ∀ y, Degree D (fun a => P a y))
    {ps : List Site} {M : ℕ → Kernel s t} (hm : Factors ps M)
    (he : ∀ i, act (M i) A = P (node i))
    (o : Site) (r n : ℕ) (hn : (r+1)*D < n) :
    ∃ L : Kernel (network (repeatAt s r) o n ps) (repeatAt t r),
      LocalMap L ∧ act L (supply (copies A r) o n ps) = copies (P 0) r := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+1 := ⟨n-1,by omega⟩
  obtain ⟨w,h⟩ := interpolate d
  obtain ⟨L,loc,e⟩ := broadcast (repeatFactors hm r) (copies A r) o (d+1) w
  refine ⟨L,loc,?_⟩
  rw [e]
  funext y
  simp only [repeatAct,he]
  exact (h (fun a => copies (P a) r y) (degreeWeaken (copiesDegree P hp r y) (by omega))).symm

theorem bitsEnough (k D : ℕ) : (k+1)*(k+1)*D < 2^((k+1)*(D+2)) := by
  have e (j : ℕ) : j+1 ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  calc
    _ < (k+1)*(k+1)*(D+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 2^k*2^k*2^D := Nat.mul_le_mul (Nat.mul_le_mul (e k) (e k)) (e D)
    _ = 2^(k+k+D) := by rw [pow_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem shrinkFee (x y c : ℝ)
    (H : ∀ k : ℕ, ((k : ℝ)+1)*((k : ℝ)+1)*y ≤
      ((k : ℝ)+1)*((k : ℝ)+1)*x + ((k : ℝ)+1)*c) : y ≤ x := by
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (c / (y-x))
  have p : 0 < y-x := by linarith
  have z : c < ((k : ℝ)+1)*(y-x) := by linarith [(div_lt_iff₀ p).mp hk]
  have g := mul_lt_mul_of_pos_left z (show (0 : ℝ) < (k : ℝ)+1 by positivity)
  linarith [H k]

/-- The degeneration comparison. Each sample is allowed to have zero output.
    Only the common leading array and the original input must be nonzero. -/
theorem pathBound (F : ArrayValue) {s t : Shape} (A : Arr s) (P : ℚ → Arr t)
    (ha : Active A) (hb : Active (P 0))
    {D : ℕ} (hp : ∀ y, Degree D (fun a => P a y))
    {ps : List Site} {M : ℕ → Kernel s t} (hm : Factors ps M)
    (he : ∀ i, act (M i) A = P (node i)) : F.val (P 0) ≤ F.val A := by
  let o : Site := (0,0)
  apply shrinkFee _ _ (((D : ℝ)+2)*fee F o ps)
  intro k
  obtain ⟨r,hr⟩ : ∃ r : ℕ, (k+1)*(k+1) = r+1 :=
    ⟨(k+1)*(k+1)-1,by have : 0 < (k+1)*(k+1) := by positivity
                      omega⟩
  obtain ⟨b,hb'⟩ : ∃ b : ℕ, (k+1)*(D+2) = b+1 :=
    ⟨(k+1)*(D+2)-1,by have : 0 < (k+1)*(D+2) := by positivity
                      omega⟩
  have fit := bitsEnough k D
  rw [hr,hb'] at fit
  obtain ⟨L,loc,E⟩ := leadingMap A P hp hm he o r _ fit
  have a := activeCopies ha r
  have u := F.restrict _ _ (activeSupply a o (show 0 < 2^(b+1) by positivity) ps) loc
    (by rw [E]; exact activeCopies hb r)
  have v := u.trans (supplyCost F a o b ps)
  rw [E,copiesValue F ha,copiesValue F hb] at v
  have cr : ((k : ℝ)+1)*((k : ℝ)+1) = (r : ℝ)+1 := by exact_mod_cast hr
  have cb : ((k : ℝ)+1)*((D : ℝ)+2) = (b : ℝ)+1 := by exact_mod_cast hb'
  rw [cr, ← mul_assoc _ _ (fee F o ps),cb]
  exact v

/-- Lemma 2.1 in factored form. The sampled Laurent output is
    u(i) times a rational polynomial path with nonzero constant.
    The nonvanishing scalar may in particular be any power of node i. -/
theorem leadingBound (F : ArrayValue) {s t : Shape} (A : Arr s) (P : ℚ → Arr t)
    (ha : Active A) (hb : Active (P 0))
    {D : ℕ} (hp : ∀ y, Degree D (fun a => P a y))
    {ps : List Site} {M : ℕ → Kernel s t} (hm : Factors ps M)
    (u : ℕ → ℚ) (hu : ∀ i, u i ≠ 0)
    (he : ∀ i y, act (M i) A y = u i * P (node i) y) :
    F.val (P 0) ≤ F.val A := by
  have atO (i : ℕ) : AtPort (s := s) (t := t) (0,0) (fun _ _ => (u i)⁻¹) :=
    fun _ _ _ _ _ _ => rfl
  apply pathBound F A P ha hb hp (Factors.cons atO hm)
  intro i
  funext y
  simp only [act,mul_assoc,gridScale]
  change (u i)⁻¹ * act (M i) A y = _
  rw [he,← mul_assoc,inv_mul_cancel₀ (hu i),one_mul]

end AT14

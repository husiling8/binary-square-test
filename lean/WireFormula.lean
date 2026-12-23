import Detour

namespace AT14

/-- Only laws on positive integers are required of the logarithm. -/
structure LogLaw (f : ℕ → ℝ) : Prop where
  mono : ∀ {m n}, 0 < m → m ≤ n → f m ≤ f n
  product : ∀ {m n}, 0 < m → 0 < n → f (m*n) = f m + f n

theorem logPower {f : ℕ → ℝ} (h : LogLaw f) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    f (m^r) = (r : ℝ) * f m := by
  induction r with
  | zero =>
    have e := h.product (m := 1) (n := 1) (by decide) (by decide)
    norm_num at e ⊢
    linarith
  | succ r ih =>
    rw [pow_succ,h.product (by positivity) hm,ih]
    push_cast
    ring

theorem binaryBracket (m : ℕ) (h : 0 < m) :
    ∃ k : ℕ, 2^k ≤ m ∧ m < 2^(k+1) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨0, by decide, by decide⟩
  | succ m hm ih =>
    obtain ⟨k,L,R⟩ := ih
    by_cases e : m+1 < 2^(k+1)
    · exact ⟨k,by omega,e⟩
    · exact ⟨k+1,by omega,by rw [pow_succ _ (k+1)]; omega⟩

theorem compareLogs {f g : ℕ → ℝ} (hf : LogLaw f) (hg : LogLaw g)
    (eq : f 2 = g 2) {m : ℕ} (hm : 0 < m) : f m ≤ g m := by
  by_contra! pos
  obtain ⟨r,H⟩ := exists_nat_gt (g 2 / (f m-g m))
  obtain ⟨k,A,B⟩ := binaryBracket (m^r) (by positivity)
  have u := hf.mono (by positivity) B.le
  have v := hg.mono (by positivity) A
  rw [logPower hf hm,logPower hf (by decide),eq] at u
  rw [logPower hg (by decide),logPower hg hm] at v
  push_cast at u
  linarith [(div_lt_iff₀ (show 0 < f m-g m by linarith)).1 H]

theorem wireLaw (F : ArrayValue) (p q : Site) :
    LogLaw (fun n => F.val (wire p q n)) :=
  ⟨fun h u => wireSmall F p q h u, fun h k => wireProduct F p q h k⟩

/-- The normalization is required only for the two-letter identity. -/
structure Calibration (F : ArrayValue) (dist : Site → Site → ℝ) (log : ℕ → ℝ) : Prop where
  lengths : ∀ p q, 0 ≤ dist p q
  logs : LogLaw log
  binary : ∀ p q, F.val (wire p q 2) = dist p q * log 2

theorem wireFormula {F : ArrayValue} {dist : Site → Site → ℝ} {log : ℕ → ℝ}
    (h : Calibration F dist log) (p q : Site) {m : ℕ} (hm : 0 < m) :
    F.val (wire p q m) = dist p q * log m := by
  have g : LogLaw (fun n => dist p q * log n) := by
    constructor
    · exact fun a b => mul_le_mul_of_nonneg_left (h.logs.mono a b) (h.lengths p q)
    · intro u v a b
      dsimp only
      rw [h.logs.product a b,mul_add]
  exact le_antisymm (compareLogs (wireLaw F p q) g (h.binary p q) hm)
    (compareLogs g (wireLaw F p q) (h.binary p q).symm hm)

/-- Lemma 3.1 in distance and logarithm notation. -/
theorem metricCopy {F : ArrayValue} {dist : Site → Site → ℝ} {log : ℕ → ℝ}
    (c : Calibration F dist log) (a b z : Site) {m : ℕ} {s : Shape}
    {T : Fin m → Arr s} (h : live T) :
    F.val (extra a b z T) ≤ F.val (tag a b T) + (dist a z + dist b z - dist a b) * log m := by
  have L := copyDetour F a b z h
  rw [wireFormula c _ _ (livePos h),wireFormula c _ _ (livePos h),
    wireFormula c _ _ (livePos h)] at L
  rw [sub_mul,add_mul]
  exact L

end AT14

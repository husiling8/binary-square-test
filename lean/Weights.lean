import WalkBounds
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

theorem lowerWeight {a b c d e f g h u r t : ℝ} (z : 0 ≤ t) (l : t ≤ 1/4)
    (w : 0 ≤ u) (A : e ≤ r+a) (B : f ≤ r+b) (C : g ≤ r+c) (D : h ≤ r+d)
    (M : f ≤ r+d+((a-c)+(b-d))/2+u ∨ g ≤ r+a-((a-c)+(b-d))/2+u) :
    blend t e f g h ≤ r + blend (t/2) a b c d + u := by
  have v := mul_le_mul_of_nonneg_left (add_le_add A D) (show 0 ≤ 1/2-t by linarith)
  have m : t*u ≤ u := by nlinarith
  unfold blend
  rcases M with N|N
  · linarith [mul_le_mul_of_nonneg_left (add_le_add N C) z]
  · linarith [mul_le_mul_of_nonneg_left (add_le_add B N) z]

theorem dyadicEnd {a b c d s : ℝ}
    (H : ∀ n : ℕ, s ≤ blend (1/4 / 2^n) a b c d) : 2*s ≤ a+d := by
  by_contra! e
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (((b+c)-(a+d))/4 / (s-(a+d)/2))
    (by norm_num : (1:ℝ)<2)
  have k := (div_lt_iff₀ (show 0 < s-(a+d)/2 by linarith)).mp h
  have w := mul_le_mul_of_nonneg_left (H n) (show 0 ≤ (2:ℝ)^n by positivity)
  unfold blend at w
  have t : (2:ℝ)^n * (1/4 / 2^n) = 1/4 := mul_div_cancel₀ _ (by positivity)
  linarith [congrArg (fun x : ℝ => x*((b+c)-(a+d))) t]


end
end AT14

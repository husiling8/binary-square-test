import SquareTest
namespace AT14
noncomputable section
open scoped Classical
variable {s t : Shape} {I : Type}

theorem powProductInt (u : ℚ) (h : u ≠ 0) (b : Finset I) (e : I → ℤ) :
    (∏ i ∈ b, u ^ e i) = u ^ (∑ i ∈ b, e i) := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert i b k ih => rw [Finset.prod_insert k,Finset.sum_insert k,ih,zpow_add₀ h]

theorem sampleFactors (p : I → Site) (K : I → ℕ → Kernel s t)
    (h : ∀ i j, AtPort (p i) (K i j)) (b : Finset I) :
    ∃ ps, Factors (s := s) (t := t) ps (fun j y x => ∏ i ∈ b, K i j y x) := by
  induction b using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨[],.nil⟩
  | @insert i b k ih =>
    obtain ⟨ps,d⟩ := ih
    simp only [Finset.prod_insert k]
    exact ⟨p i :: ps,Factors.cons (h i) d⟩

variable [Fintype I]
/-- Each site has a finite exponent set, with signed exponents. Entries
    of its rational coefficient matrices may vanish independently. -/
def laurentKernel (D : I → Finset ℤ) (K : I → ℤ → Kernel s t) (u : ℚ) :
    Kernel s t := fun y x => ∏ i, ∑ j ∈ D i, u^j * K i j y x

def powerIndex (e : I → ℤ) := ∑ i, e i
def degreesOf (D : I → Finset ℤ) := (Fintype.piFinset D).image powerIndex

def coefficient (D : I → Finset ℤ) (K : I → ℤ → Kernel s t) (A : Arr s)
    (z : ℤ) : Arr t := fun y =>
  ∑ e ∈ Fintype.piFinset D with powerIndex e = z,
    act (s := s) (t := t) (fun w x => ∏ i, K i (e i) w x) A y

theorem laurentEval (D : I → Finset ℤ) (K : I → ℤ → Kernel s t) (A : Arr s)
    (u : ℚ) (h : u ≠ 0) (y : Ix t) :
    act (laurentKernel D K u) A y = ∑ z ∈ degreesOf D, u^z * coefficient D K A z y := by
  let T := Fintype.piFinset D
  let W := fun e : I → ℤ => act (s := s) (t := t) (fun w x => ∏ i, K i (e i) w x) A y
  have eq : act (laurentKernel D K u) A y = ∑ e ∈ T, u ^ powerIndex e * W e := by
    unfold act laurentKernel
    simp only [Finset.prod_univ_sum,
      Finset.prod_mul_distrib,powProductInt u h,Finset.sum_mul,gridSum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [mul_assoc,gridScale,W,act,powerIndex]
  rw [eq]
  symm
  apply Finset.sum_image' (fun e => u ^ powerIndex e * W e)
  intro e _
  rw [coefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem sumDegreeInt (D : Finset ℤ) (c : ℤ → ℚ) (z : ℤ) (n : ℕ)
    (h : ∀ j ∈ D, (j-z).toNat ≤ n) :
    Degree n (fun u => ∑ j ∈ D, c j * u ^ (j-z).toNat) := by
  induction D using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact degreeConst _ _
  | @insert i b k ih =>
    simp only [Finset.sum_insert k]
    exact degreeAdd (degreeScale (degreeWeaken (degreePower _) (h i (by simp))) _)
      (ih (fun j hj => h j (by simp [hj])))

/-- The first nonvanishing output coefficient is taken after all
    cancellations, not separately in each matrix factor. -/
theorem laurentLeading (F : ArrayValue) (p : I → Site) (D : I → Finset ℤ)
    (K : I → ℤ → Kernel s t) (L : ∀ i j, AtPort (p i) (K i j))
    (A : Arr s) (a : Active A) (z : ℤ) (hz : z ∈ degreesOf D)
    (zero : ∀ j < z, ∀ y, coefficient D K A j y = 0)
    (nonzero : Active (coefficient D K A z)) :
    F.val (coefficient D K A z) ≤ F.val A := by
  let C := coefficient D K A
  let P : ℚ → Arr t := fun u y => ∑ j ∈ degreesOf D, C j y * u ^ (j-z).toNat
  have e : P 0 = C z := by
    funext y
    unfold P
    rw [Finset.sum_eq_single z]
    · simp
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with l|l
      · rw [show C j y = 0 from zero j l y,zero_mul]
      · rw [zero_pow (show (j-z).toNat ≠ 0 by omega),mul_zero]
    · exact fun h => False.elim (h hz)
  let n := (degreesOf D).sup (fun j => (j-z).toNat)
  have d (y : Ix t) : Degree n (fun u => P u y) :=
    sumDegreeInt _ (fun j => C j y) z n (fun _ h => Finset.le_sup (f := fun j : ℤ => (j-z).toNat) h)
  let B : I → ℕ → Kernel s t := fun i r y x => ∑ j ∈ D i, node r ^ j * K i j y x
  have b (i r) : AtPort (p i) (B i r) := by
    intro y w x u h g
    apply Finset.sum_congr rfl
    intro j _
    rw [L i j y w x u h g]
  obtain ⟨ps,hps⟩ := sampleFactors p B b Finset.univ
  change F.val (C z) ≤ F.val A
  rw [← e]
  apply leadingBound F A P a (by rw [e]; exact nonzero) d hps (fun r => node r ^ z)
    (fun r => zpow_ne_zero _ (nodeNZ r))
  intro r y
  change act (laurentKernel D K (node r)) A y = node r ^ z * P (node r) y
  rw [laurentEval D K A _ (nodeNZ r)]
  unfold P
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < z
  · simp [C,zero j h y]
  · have pow : node r ^ j = node r ^ z * node r ^ (j-z).toNat := by
      rw [← zpow_natCast,← zpow_add₀ (nodeNZ r),show z + ((j-z).toNat : ℤ) = j by omega]
    rw [pow]
    unfold C
    ring

end
end AT14

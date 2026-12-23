import StripJoin

namespace AT14
noncomputable section

def unitColumn : Column 1 := fun _ _ i j => if j.val = i.val then 1 else 0

def upright (h : ℝ) (i : ℕ) : Arr (side h i) := wire (2*i,-h) (2*i,h) 2

def bundle (h : ℝ) : (n : ℕ) → Arr (ports h n)
  | 0 => upright h 0
  | n+1 => outer (bundle h n) (upright h (n+1))

theorem unitEntries (h : ℝ) (n : ℕ) (x : Ix (ports h n)) (i j : Fin 1) :
    entries unitColumn h n x i j = bundle h n x := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [entries,fsumPick (0 : Fin 1)]
    · rw [ih]; rfl
    · intro a e; exact False.elim (e (Fin.ext (by omega)))

theorem unitFactor (h : ℝ) (n : ℕ) :
    strip unitColumn h n = outer (wire (-1,0) (2*n+1,0) 1) (bundle h n) := by
  funext y
  have e : y.1.2.val = y.1.1.val := by
    have a : y.1.2.val < 1 := y.1.2.isLt
    have b : y.1.1.val < 1 := y.1.1.isLt
    omega
  simp only [strip,unitEntries,outer,wire,e,if_true,one_mul]

theorem bundleActive (h : ℝ) (n : ℕ) : Active (bundle h n) := by
  induction n with
  | zero => exact activeWire _ _ (by decide)
  | succ n ih => exact activeOuter ih (activeWire _ _ (by decide))

variable {F : ArrayValue}

theorem bundleValue (H : BinaryWire F) {h : ℝ} (p : 0 < h) (n : ℕ) :
    F.val (bundle h n) = 2*((n : ℝ)+1)*h*Real.log 2 := by
  have w (i : ℕ) : F.val (upright h i) = 2*h*Real.log 2 := by
    unfold upright
    rw [H]
    have e : h - -h = 2*h := by ring
    simp only [euclid,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,
      e,Real.sqrt_sq (show 0 ≤ 2*h by positivity)]
  induction n with
  | zero => simp [bundle,w]
  | succ n ih =>
    have u : Active (upright h (n+1)) := activeWire _ _ (by decide)
    rw [bundle,F.add _ _ (bundleActive h n) u,ih,w]
    push_cast
    ring

theorem unitExpense (H : BinaryWire F) (h : ℝ) (p : 0 < h) (g : ℕ) (hg : 0 < g) :
    expenses F unitColumn h g = 2*g*h*Real.log 2 := by
  obtain ⟨n,rfl⟩ : ∃ n, g = n+1 := ⟨g-1,by omega⟩
  rw [expenses,unitFactor,F.add _ _ (activeWire _ _ (by decide)) (bundleActive h n),
    bundleValue H p, linePrice H _ _ (by decide)]
  simp

theorem unitPrice (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F) :
    stripValue (expenses F unitColumn) = 1 :=
  basePrice (actualCost Z H V _ (by decide)) (unitExpense H)

theorem realColumnCap (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    {d : ℕ} (C : Column d) (hd : 0 < d) :
    stripValue (expenses F C) ≤ d := by
  apply (valueLe _ zero_lt_one).trans
  exact dimensionCap (actualCost Z H V _ hd) (by positivity) zero_lt_one
    (columnBound Z H C hd zero_lt_one)

end
end AT14

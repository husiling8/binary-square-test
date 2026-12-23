import FlatLaws
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

def radiusFee (o : Site) : Shape → ℝ
  | .leg p n => euclid o p * Real.log n
  | .pair u w => radiusFee o u + radiusFee o w

theorem centreRoute (o : Site) (s : Shape) (x : Ix s) :
    ∃ (u : Shape) (f : Ix s → Ix u) (g : Ix u → Ix s),
      Route u s f (radiusFee o s) ∧ (∀ a b, agrees o u a b → a = b) ∧
        ∀ i, g (f i) = i := by
  induction s with
  | leg p n =>
    exact ⟨.leg o n,fun i => i,fun i => i,Route.leg o p n (Nat.zero_lt_of_lt x.isLt),
      fun _ _ h => h rfl,fun _ => rfl⟩
  | pair u w L R =>
    obtain ⟨a,f,g,h,k,e⟩ := L x.1
    obtain ⟨b,r,q,m,n,d⟩ := R x.2
    refine ⟨.pair a b,_,fun i => (g i.1,q i.2),Route.join h m,
      fun _ _ j => Prod.ext (k _ _ j.1) (n _ _ j.2),?_⟩
    intro i
    exact Prod.ext (e i.1) (d i.2)

theorem originBound {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F)
    (o : Site) (A : Arr s) : F.val A ≤ radiusFee o s := by
  by_cases h : Active A
  · obtain ⟨u,f,g,r,k,d⟩ := centreRoute o s h.choose
    exact fromCentre H r o k (fun i => A (g i)) h (fun y => congrArg A (d y))
  · rw [inactiveValue Z h]
    clear A h
    induction s with
    | leg p n => exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg n)
    | pair u v l r => exact add_nonneg l r

variable {v : Site} {f : Ix t → Ix s}

theorem shiftFee (e : Shift v s t f) (o : Site) : radiusFee (o+v) t = radiusFee o s := by
  induction e with
  | leg p q n h => simp [h,radiusFee,euclid]
  | join _ _ l r => simp only [radiusFee,l,r]

theorem shiftAgain (v : Site) (s : Shape) : ∃ t f, Shift v s t f := by
  induction s with
  | leg p n => exact ⟨_,_,.leg p (p+v) n rfl⟩
  | pair u w l r =>
    obtain ⟨a,f,h⟩ := l
    obtain ⟨b,g,k⟩ := r
    exact ⟨_,_,.join h k⟩

theorem shiftBack (e : Shift v s t f) :
    ∃ g, Shift (-v) t s g ∧ ∀ x, f (g x) = x := by
  induction e with
  | leg p q n h => exact ⟨_,.leg q p n (by rw [h,add_neg_cancel_right]),fun _ => rfl⟩
  | join _ _ L R =>
    obtain ⟨g,h,k⟩ := L
    obtain ⟨i,j,l⟩ := R
    exact ⟨_,.join h j,fun x => Prod.ext (k x.1) (l x.2)⟩

/-- The common-shift instance only of the midpoint conclusion in Eto A.11(a). -/
def CommonMidpoint (Q : BasisValue) : Prop :=
  ∀ {v : Site} {s t u : Shape} {f : Ix t → Ix s} {g : Ix u → Ix t},
    Shift v s t f → Shift v t u g → ∀ A : Arr s,
    2 * plain Q (s := t) (fun x => A (f x)) ≤
    plain Q A + plain Q (s := u) (fun x => A (f (g x)))

theorem successiveBound (P : PreflatRules Q) (M : CommonMidpoint Q) (e : Shift v s t f)
    (o : Site) (A : Arr s) (n : ℕ) :
    plain Q A + n * (plain Q (s := t) (fun x => A (f x)) - plain Q A) ≤ radiusFee o s := by
  induction n generalizing s t o with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact originBound (F := model Q P) P.zero P.wireLaw o A
  | succ n ih =>
    obtain ⟨u,g,d⟩ := shiftAgain v t
    have h := ih d (o+v) (fun x => A (f x))
    rw [shiftFee e] at h
    push_cast
    linarith [mul_le_mul_of_nonneg_left (M e d A) (Nat.cast_nonneg (α := ℝ) n)]

theorem shiftLe (P : PreflatRules Q) (M : CommonMidpoint Q) (e : Shift v s t f)
    (A : Arr s) : plain Q (s := t) (fun x => A (f x)) ≤ plain Q A := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt ((radiusFee (0,0) s - plain Q A) /
    (plain Q (s := t) (fun x => A (f x)) - plain Q A))
  linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hn,successiveBound P M e (0,0) A n]

theorem translationFromMidpoint (P : PreflatRules Q) (M : CommonMidpoint Q) :
    ShiftLaw Q := by
  intro v s t f e A
  obtain ⟨g,d,h⟩ := shiftBack e
  apply le_antisymm (shiftLe P M e A)
  have L := shiftLe P M d (fun x => A (f x))
  simp_rw [h] at L
  exact L

end
end AT14

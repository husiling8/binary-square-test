import SquareTest
namespace AT14
noncomputable section
variable {m n d : ℕ}

/-- Vertical index first, then the horizontal state. -/
def columnOp (C : Column d) : (Fin 2 → State d) →ₗ[ℚ] (Fin 2 → State d) where
  toFun x w := ∑ v, step C v w (x v)
  map_add' x y := by
    funext w i
    simp [Finset.sum_apply,step,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    funext w i
    simp [Finset.sum_apply,step,mul_assoc]
    rw [mul_add,Finset.mul_sum,Finset.mul_sum]

def Intertwines (X : Column m) (Y : Column n) (L : State m →ₗ[ℚ] State n) : Prop :=
  ∀ x v w, L (step X v w x) = step Y v w (L x)

theorem columnCommute {X : Column m} {Y : Column n} {L : State m →ₗ[ℚ] State n}
    (H : Intertwines X Y L) (x : Fin 2 → State m) (w : Fin 2) :
    L (columnOp X x w) = columnOp Y (fun i => L (x i)) w := by
  change L (∑ v, step X v w (x v)) = ∑ v, step Y v w (L (x v))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => H _ _ _

theorem invariantInjective {X : Column m} {Z : Column d} {E : State m →ₗ[ℚ] State d}
    (H : Intertwines X Z E) (e : Function.Injective E) (h : Function.Injective (columnOp Z)) :
    Function.Injective (columnOp X) := by
  intro x y k
  have eq : columnOp Z (fun i => E (x i)) = columnOp Z (fun i => E (y i)) := by
    funext w
    rw [← columnCommute H,← columnCommute H,k]
  exact funext fun i => e (congrFun (h eq) i)

theorem quotientSurjective {Z : Column d} {Y : Column n} {L : State d →ₗ[ℚ] State n}
    (H : Intertwines Z Y L) (e : Function.Surjective L)
    (h : Function.Surjective (columnOp Z)) : Function.Surjective (columnOp Y) := by
  intro x
  choose y hy using fun i => e (x i)
  obtain ⟨z,hz⟩ := h y
  refine ⟨fun i => L (z i),?_⟩
  funext w
  rw [← columnCommute H,hz,hy]

theorem columnNext (C : Column d) (H : Function.Injective (columnOp C))
    (x : State d) (hx : ∃ i, x i ≠ 0) :
    ∃ w l, step C 0 w x l ≠ 0 := by
  by_contra! e
  let y : Fin 2 → State d := fun i => if i = 0 then x else 0
  have k : columnOp C y = columnOp C 0 := by
    rw [map_zero]
    funext w l
    change (∑ v, step C v w (y v)) l = 0
    rw [Fin.sum_univ_two,Pi.add_apply]
    have f : step C 1 w 0 l = 0 := by simp [step]
    simpa [y,f] using e w l
  obtain ⟨i,hi⟩ := hx
  exact hi (congrFun (congrFun (H k) 0) i)

theorem columnLive (C : Column d) (hd : 0 < d) (H : Function.Injective (columnOp C))
    (h : ℝ) (g : ℕ) : Active (strip C h g) := by
  induction g with
  | zero =>
    let i : Fin d := ⟨0,hd⟩
    obtain ⟨w,l,hx⟩ := columnNext C H (singleState i) ⟨i,by simp [singleState]⟩
    refine ⟨((i,l),((0 : Fin 2),w)),?_⟩
    change C i l 0 w ≠ 0
    simpa [step,singleState,ite_mul] using hx
  | succ g ih =>
    obtain ⟨⟨⟨i,t⟩,v⟩,hv⟩ := ih
    have e : evolve C h g v (singleState i) t ≠ 0 := by rw [evolveSingle]; exact hv
    obtain ⟨w,l,hx⟩ := columnNext C H _ ⟨t,e⟩
    refine ⟨((i,l),v,(0 : Fin 2),w),?_⟩
    change entries C h (g+1) (v,(0 : Fin 2),w) i l ≠ 0
    rw [← evolveSingle,evolveNext]
    exact hx

theorem stateRead (L : State d →ₗ[ℚ] State m) (x : State d) (i : Fin m) :
    (∑ t, L (singleState t) i * x t) = L x i := by
  have a : ∑ t, x t • singleState t = x := by
    funext j
    simp [Finset.sum_apply,singleState]
  calc
    _ = L (∑ t, x t • singleState t) i := by
      rw [map_sum]
      simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [a]

def stepLinear (C : Column d) (v w : Fin 2) : State d →ₗ[ℚ] State d where
  toFun := step C v w
  map_add' x y := by funext i; simp [step,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [step,mul_assoc]
    rw [Finset.mul_sum]

theorem stepSpan (C : Column d) (H : Function.Surjective (columnOp C))
    (L : State d →ₗ[ℚ] ℚ) (h : ∀ v w x, L (step C v w x) = 0) (y : State d) :
    L y = 0 := by
  obtain ⟨x,e⟩ := H (fun _ => y)
  have a : ∑ v, step C v 0 (x v) = y := congrFun e 0
  rw [← a,map_sum]
  simp only [h,Finset.sum_const_zero]

theorem stripSpan (C : Column d) (H : Function.Surjective (columnOp C)) (h : ℝ)
    (g : ℕ) (L : State d →ₗ[ℚ] ℚ)
    (e : ∀ v i, L (evolve C h g v (singleState i)) = 0) (y : State d) : L y = 0 := by
  induction g generalizing L y with
  | zero =>
    apply stepSpan C H L _ y
    intro v w x
    have a : ∑ i, x i • singleState i = x := by
      funext j
      simp [Finset.sum_apply,singleState]
    change L (stepLinear C v w x) = 0
    rw [← a,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,map_smul,show L (stepLinear C v w (singleState i)) = 0 from e (v,w) i,smul_zero]
  | succ g ih =>
    apply stepSpan C H L _ y
    intro v w x
    apply ih (L.comp (stepLinear C v w)) _ x
    intro u i
    have a := e (u,v,w) i
    rw [evolveNext] at a
    exact a

theorem surjectiveLive (C : Column d) (hd : 0 < d) (H : Function.Surjective (columnOp C))
    (h : ℝ) (g : ℕ) : Active (strip C h g) := by
  by_contra hn
  let i : Fin d := ⟨0,hd⟩
  let L : State d →ₗ[ℚ] ℚ := LinearMap.proj i
  have e : ∀ v j, L (evolve C h g v (singleState j)) = 0 := by
    intro v j
    change evolve C h g v (singleState j) i = 0
    rw [evolveSingle]
    by_contra ne
    exact hn ⟨((j,i),v),ne⟩
  have a := stripSpan C H h g L e (singleState i)
  change singleState i i = 0 at a
  simp [singleState] at a

end
end AT14

import Vertical

namespace AT14
noncomputable section

theorem gridSum {I : Type} (s : Shape) (a : Finset I) (f : I → Arr s) :
    grid s (fun x => ∑ i ∈ a, f i x) = ∑ i ∈ a, grid s (f i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [gridZero]
  | @insert i b h ih => simp only [Finset.sum_insert h,gridAdd,ih]

theorem sumRead {I : Type} [Fintype I] {s t : Shape} (A : Arr s) (f : Ix t → I → Ix s) :
    act (s := s) (t := t) (fun y x => ∑ z, delta s (f y z) x) A =
      fun y => ∑ z, A (f y z) := by
  funext y
  simp only [act,Finset.sum_mul,gridSum,gridDelta]

def doubleLayer (h : ℝ) (g m n : ℕ) :=
  Shape.pair (layerShape (-(h+h)) 0 m g) (layerShape 0 (h+h) n g)

variable {m n : ℕ}

def chosen (h : ℝ) (g m n : ℕ) (y : Ix (layout (m*n) (h+h) g)) (z : Middle g) :
    Ix (doubleLayer h g m n) :=
  (((y.1.1.divNat,y.1.2.divNat),downWord h g y.2 z),
    ((y.1.1.modNat,y.1.2.modNat),upWord h g y.2 z))

def combine (h : ℝ) (g m n : ℕ) :
    Kernel (doubleLayer h g m n) (layout (m*n) (h+h) g) :=
  fun y x => ∑ z : Middle g, delta _ (chosen h g m n y z) x

theorem combineLocal (h : ℝ) (g m n : ℕ) : LocalMap (combine h g m n) := by
  let S := doubleLayer h g m n
  let T := layout (m*n) (h+h) g
  have A := deltaFactors (s := S) (t := T) (ends m g)
    (fun y => (y.1.1.divNat,y.1.2.divNat)) (fun x => x.1.1)
    (fun _ _ _ e => ⟨fun a => congrArg Fin.divNat (e.1.1 a),
      fun a => congrArg Fin.divNat (e.1.2 a)⟩) (fun _ _ _ e => e.1.1)
  have B := deltaFactors (s := S) (t := T) (ends n g)
    (fun y => (y.1.1.modNat,y.1.2.modNat)) (fun x => x.2.1)
    (fun _ _ _ e => ⟨fun a => congrArg Fin.modNat (e.1.1 a),
      fun a => congrArg Fin.modNat (e.1.2 a)⟩) (fun _ _ _ e => e.2.1)
  have L := localMiddle (s := S) (t := T) h g (fun y => y.2)
    (fun x => x.1.2) (fun x => x.2.2)
    (fun _ _ _ e => e.2) (fun _ _ _ e => e.1.2) (fun _ _ _ e => e.2.2)
  convert localMul (s := S) (t := T) (A := (fun y x => delta (ends m g) (y.1.1.divNat,y.1.2.divNat) x.1.1 *
    delta (ends n g) (y.1.1.modNat,y.1.2.modNat) x.2.1)) ⟨_,factorsMul A B⟩ L using 1
  funext y x
  unfold combine
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [chosen,doubleLayer,layerShape,delta,low,high]
  ring

theorem combineResult (C : Column m) (P : Column n) (h : ℝ) (g : ℕ) :
    act (combine h g m n) (outer (layer C h (-(h+h)) 0 g) (layer P h 0 (h+h) g)) =
      strip (star C P) (h+h) g := by
  unfold combine
  rw [sumRead]
  funext y
  unfold strip
  rw [stackedEntries]
  apply Finset.sum_congr rfl
  intro z _
  simp only [chosen,outer,layer,(readWords h g y.2 z).1,(readWords h g y.2 z).2]

theorem layerBound {F : ArrayValue} (Z : ZeroRule F) (C : Column m) (P : Column n)
    (h : ℝ) (g : ℕ) :
    expenses F (star C P) (h+h) (g+1) ≤
      F.val (layer C h (-(h+h)) 0 g) + F.val (layer P h 0 (h+h) g) := by
  rw [expenses,← combineResult]
  let A := layer C h (-(h+h)) 0 g
  let B := layer P h 0 (h+h) g
  by_cases p : Active (act (combine h g m n) (outer A B))
  · have l : Active (outer A B) := by
      by_contra k
      have E : outer A B = fun _ => 0 := funext (fun x => by by_contra e; exact k ⟨x,e⟩)
      obtain ⟨y,w⟩ := p
      simp [act,E,gridZero] at w
    obtain ⟨a,b⟩ := outerActiveLeft l
    exact (F.restrict _ _ l (combineLocal h g m n) p).trans_eq (F.add _ _ a b)
  · exact (inactiveValue Z p).le.trans (add_nonneg (arrayNonneg Z A) (arrayNonneg Z B))

theorem starPrice {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (C : Column m) (P : Column n) (hm : 0 < m) (hn : 0 < n)
    {h : ℝ} (p : 0 < h) (g : ℕ) (hg : 0 < g) :
    expenses F (star C P) (h+h) g ≤ expenses F P h g + expenses F C h g +
      (2*h*Real.log m + 2*h*Real.log n) := by
  obtain ⟨l,rfl⟩ : ∃ l, g = l+1 := ⟨g-1,by omega⟩
  have A := layerCost Z H V C hm h (-(h+h)) 0 (-h) (by ring) (by ring) l
  have B := layerCost Z H V P hn h 0 (h+h) h (by ring) rfl l
  rw [abs_neg,abs_of_pos p] at A
  rw [abs_of_pos p] at B
  linarith [layerBound Z C P h l]

end
end AT14

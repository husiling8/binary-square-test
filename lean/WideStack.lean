import WideSeam
namespace AT14
noncomputable section
def wideDoubleLayer (h k : ℝ) (g m n : ℕ) :=
  Shape.pair (layerShape (-(h+k)) (h-k) m g) (layerShape (h-k) (h+k) n g)

variable {m n : ℕ}

def wideChosen (h k : ℝ) (g m n : ℕ) (y : Ix (layout (m*n) (h+k) g)) (z : Middle g) :
    Ix (wideDoubleLayer h k g m n) :=
  (((y.1.1.divNat,y.1.2.divNat),wideDownWord h k g y.2 z),
    ((y.1.1.modNat,y.1.2.modNat),wideUpWord h k g y.2 z))

def wideCombine (h k : ℝ) (g m n : ℕ) :
    Kernel (wideDoubleLayer h k g m n) (layout (m*n) (h+k) g) :=
  fun y x => ∑ z : Middle g, delta _ (wideChosen h k g m n y z) x

theorem wideCombineLocal (h k : ℝ) (g m n : ℕ) : LocalMap (wideCombine h k g m n) := by
  let S := wideDoubleLayer h k g m n
  let T := layout (m*n) (h+k) g
  have A := deltaFactors (s := S) (t := T) (ends m g)
    (fun y => (y.1.1.divNat,y.1.2.divNat)) (fun x => x.1.1)
    (fun _ _ _ e => ⟨fun a => congrArg Fin.divNat (e.1.1 a),
      fun a => congrArg Fin.divNat (e.1.2 a)⟩) (fun _ _ _ e => e.1.1)
  have B := deltaFactors (s := S) (t := T) (ends n g)
    (fun y => (y.1.1.modNat,y.1.2.modNat)) (fun x => x.2.1)
    (fun _ _ _ e => ⟨fun a => congrArg Fin.modNat (e.1.1 a),
      fun a => congrArg Fin.modNat (e.1.2 a)⟩) (fun _ _ _ e => e.2.1)
  have L := wideLocalMiddle (s := S) (t := T) h k g (fun y => y.2)
    (fun x => x.1.2) (fun x => x.2.2)
    (fun _ _ _ e => e.2) (fun _ _ _ e => e.1.2) (fun _ _ _ e => e.2.2)
  convert localMul (s := S) (t := T) (A := (fun y x => delta (ends m g) (y.1.1.divNat,y.1.2.divNat) x.1.1 *
    delta (ends n g) (y.1.1.modNat,y.1.2.modNat) x.2.1)) ⟨_,factorsMul A B⟩ L using 1
  funext y x
  unfold wideCombine
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [wideChosen,wideDoubleLayer,layerShape,delta,wideLow,wideHigh]
  ring

theorem wideCombineResult (C : Column m) (P : Column n) (h k : ℝ) (g : ℕ) :
    act (wideCombine h k g m n) (outer (layer C h (-(h+k)) (h-k) g) (layer P k (h-k) (h+k) g)) =
      strip (star C P) (h+k) g := by
  unfold wideCombine
  rw [sumRead]
  funext y
  unfold strip
  rw [stackedEntries]
  apply Finset.sum_congr rfl
  intro z _
  simp only [wideChosen,outer,layer,(wideReadWords h k g y.2 z).1,(wideReadWords h k g y.2 z).2]

theorem wideLayerBound {F : ArrayValue} (Z : ZeroRule F) (C : Column m) (P : Column n)
    (h k : ℝ) (g : ℕ) :
    expenses F (star C P) (h+k) (g+1) ≤
      F.val (layer C h (-(h+k)) (h-k) g) + F.val (layer P k (h-k) (h+k) g) := by
  rw [expenses,← wideCombineResult]
  let A := layer C h (-(h+k)) (h-k) g
  let B := layer P k (h-k) (h+k) g
  by_cases p : Active (act (wideCombine h k g m n) (outer A B))
  · have l : Active (outer A B) := by
      by_contra k
      have E : outer A B = fun _ => 0 := funext (fun x => by by_contra e; exact k ⟨x,e⟩)
      obtain ⟨y,w⟩ := p
      simp [act,E,gridZero] at w
    obtain ⟨a,b⟩ := outerActiveLeft l
    exact (F.restrict _ _ l (wideCombineLocal h k g m n) p).trans_eq (F.add _ _ a b)
  · exact (inactiveValue Z p).le.trans (add_nonneg (arrayNonneg Z A) (arrayNonneg Z B))

theorem wideStarPrice {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (C : Column m) (P : Column n) (hm : 0 < m) (hn : 0 < n)
    {h k : ℝ} (p : 0 < h) (q : 0 < k) (g : ℕ) (hg : 0 < g) :
    expenses F (star C P) (h+k) g ≤ expenses F P k g + expenses F C h g +
      (2*k*Real.log m + 2*h*Real.log n) := by
  obtain ⟨l,rfl⟩ : ∃ l, g = l+1 := ⟨g-1,by omega⟩
  have A := layerCost Z H V C hm h (-(h+k)) (h-k) (-k) (by ring) (by ring) l
  have B := layerCost Z H V P hn k (h-k) (h+k) h (by ring) (by ring) l
  rw [abs_neg,abs_of_pos q] at A
  rw [abs_of_pos p] at B
  linarith [wideLayerBound Z C P h k l]

end
end AT14

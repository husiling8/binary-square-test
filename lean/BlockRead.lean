import Shuffle
import Control
namespace AT14
noncomputable section

variable {a b : Site} {s : Shape} {m n d k l N M : ℕ}

def corner (Z : Arr (Rail a b d s)) (A B : Slots m n → Fin d → ℚ)
    (u v : Slots m n) (w : Ix s) :=
  ∑ i, ∑ j, A u i * B v j * Z ((i,j),w)

structure Triangular (X : Arr (Rail a b m s)) (Y : Arr (Rail a b n s))
    (Z : Arr (Rail a b d s)) where
  A : Slots m n → Fin d → ℚ
  B : Slots m n → Fin d → ℚ
  first : ∀ i j w, corner Z A B (.inl i) (.inl j) w = X ((i,j),w)
  last : ∀ i j w, corner Z A B (.inr i) (.inr j) w = Y ((i,j),w)
  cross : ∀ i j w, corner Z A B (.inl i) (.inr j) w = 0

def pickEnds (a b : Site) (A B : Slots m n → Fin d → ℚ)
    (u v : Slots m n) (w : Ix s) : Arr (Rail a b d s) :=
  fun x => A u x.1.1 * B v x.1.2 * delta s w x.2

theorem pickGrid (Z : Arr (Rail a b d s)) (A B : Slots m n → Fin d → ℚ)
    (u v : Slots m n) (w : Ix s) :
    grid _ (fun x => pickEnds a b A B u v w x * Z x) = corner Z A B u v w := by
  simp only [pickEnds,wireShape,grid,fsumUniv,mul_assoc,gridScale,gridDelta,corner]

variable {X : Arr (Rail a b m s)} {Y : Arr (Rail a b n s)} {Z : Arr (Rail a b d s)}
    (C : Triangular X Y Z) (E : Fin M → Fin N ≃ Slots k l) (W : Fin N ≃ Slots k l)

def pickKernel (A B : Slots m n → Fin d → ℚ) (E : Fin M → Fin N ≃ Slots k l)
    (W : Fin N ≃ Slots k l) (a b : Site) (s : Shape) :
    Kernel (powShape (Rail a b d s) N) (Rail a b M (mixedShape a b s m n k l)) :=
  fun y x => ∏ r, pickEnds a b A B (leftSlot y.2 (E y.1.1 r))
    (rightSlot y.2 (E y.1.2 r)) (vertSlot y.2 (W r)) (copyAt (Rail a b d s) N x r)

theorem pickLocal (A B : Slots m n → Fin d → ℚ) (E : Fin M → Fin N ≃ Slots k l)
    (W : Fin N ≃ Slots k l) (a b : Site) (s : Shape) :
    LocalMap (pickKernel A B E W a b s) := by
  unfold pickKernel pickEnds
  apply localProduct
  intro r
  apply localMul
  · apply localMul
    · apply localOne (p := a)
      intro y z x w h g
      dsimp only
      rw [h.1.1 rfl,(slotsLocal a _ _ h.2 _).1 rfl,
        ((tupleAgrees a _ _ _ _).mp g r).1.1 rfl]
    · apply localOne (p := b)
      intro y z x w h g
      dsimp only
      rw [h.1.2 rfl,(slotsLocal b _ _ h.2 _).2.1 rfl,
        ((tupleAgrees b _ _ _ _).mp g r).1.2 rfl]
  · refine ⟨_,deltaFactors s _ _ ?_ ?_⟩
    · exact fun p _ _ h => (slotsLocal p _ _ h.2 _).2.2
    · exact fun p _ _ g => ((tupleAgrees p _ _ _ _).mp g r).2

def wordArray (C : Triangular X Y Z) (E : Fin M → Fin N ≃ Slots k l)
    (W : Fin N ≃ Slots k l) (i : Fin M) : Arr (mixedShape a b s m n k l) :=
  fun y => ∏ r, corner Z C.A C.B (leftSlot y (E i r))
    (rightSlot y (E i r)) (vertSlot y (W r))

theorem pickAct (P : ∀ i j, i ≠ j → ∃ r u v, E i r = .inl u ∧ E j r = .inr v) :
    act (pickKernel C.A C.B E W a b s) (powArr Z N) = tag a b (wordArray C E W) := by
  funext y
  obtain ⟨⟨i,j⟩,y⟩ := y
  unfold act pickKernel tag
  dsimp only
  rw [gridProduct Z N (fun r => pickEnds a b C.A C.B (leftSlot y (E i r))
    (rightSlot y (E j r)) (vertSlot y (W r))),wireEq]
  simp_rw [pickGrid]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,one_mul]
    rfl
  · rw [if_neg h,zero_mul]
    obtain ⟨r,u,v,hu,hv⟩ := P i j h
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    rw [hu,hv]
    exact C.cross _ _ _

theorem sortedEntry (i : Fin M) (y : Ix (mixedShape a b s m n k l)) :
    wordArray C E W i (shuffle (fun u => E i (W.symm u)) y) =
    outer (powArr X k) (powArr Y l) y := by
  obtain ⟨L,R,V⟩ := shuffleSlots (fun u => E i (W.symm u)) y
  unfold wordArray
  simp only [L,R,V,Equiv.symm_apply_apply]
  rw [Equiv.prod_comp (E i)
    (fun u => corner Z C.A C.B (leftSlot y u) (rightSlot y u) (vertSlot y u)),
    Fintype.prod_sum_type]
  simp only [leftSlot,rightSlot,vertSlot,C.first,C.last,outer,powEntry]
  rfl

theorem fixedTypePrice {F : ArrayValue} (H : BinaryWire F)
    (hx : Active X) (hy : Active Y) (D : Triangular X Y Z) (k l : ℕ) :
    (k : ℝ)*F.val X + (l : ℝ)*F.val Y +
      (euclid a b - detours a b (sites s)) * Real.log ((k+l).choose k : ℝ) ≤
      ((k+l : ℕ) : ℝ)*F.val Z := by
  have hz : Active Z := by
    by_contra hn
    unfold Active at hn
    push Not at hn
    obtain ⟨⟨⟨i,j⟩,w⟩,h⟩ := hx
    apply h
    rw [← D.first i j w]
    simp [corner,hn]
  have hm : 0 < (k+l).choose k := Nat.choose_pos (by omega)
  obtain ⟨e,P⟩ := allWords k l
  let w := e ⟨0,hm⟩
  let σ := fun i u => e i (w.symm u)
  have hb := activeOuter (powActive hx k) (powActive hy l)
  have E : ∀ i y, wordArray D e w i (shuffle (σ i) y) = outer (powArr X k) (powArr Y l) y :=
    sortedEntry D e w
  have ht : live (wordArray D e w) := by
    obtain ⟨x,h⟩ := hb
    exact ⟨⟨0,hm⟩,shuffle (σ ⟨0,hm⟩) x,by rw [E]; exact h⟩
  have U := F.restrict _ _ (powActive hz (k+l)) (pickLocal D.A D.B e w a b s)
    (by rw [pickAct D e w P]; exact tagActive a b ht)
  rw [pickAct D e w P,powPrice H hz] at U
  have L := labelRestriction H a b (sites s) (fun i => shuffle (σ i))
    (shuffleLocal σ) _ _ hb hm E
  rw [F.add _ _ (powActive hx k) (powActive hy l),powPrice H hx,powPrice H hy] at L
  exact L.trans U

end
end AT14

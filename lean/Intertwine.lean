import States
namespace AT14
noncomputable section

variable {j d m n : ℕ}

def widen (x : State (j+2)) : State ((j+1)*2) :=
  fun i => if bit i.modNat then x i.divNat.succ else x i.divNat.castSucc

def quotientState (x : State ((j+2)*2)) : State (j+1) :=
  fun i => x (packIx i.castSucc 1) - x (packIx i.succ 0)

theorem inflateWide (x : State (j+2)) (v : Fin 2) :
    inflatePair (widen x) v = emb (inflate x v) := by
  simp [inflatePair,emb,widen,inflate,packDiv,packMod,bit]
  exact ⟨rfl,rfl⟩

theorem inflateQuotient (x : State ((j+2)*2)) (v : Fin 2) :
    inflate (quotientState x) v = kappa (inflatePair x v) := by
  funext i
  simp [inflate,quotientState,sub_smul,kappa,inflatePair,emb]

theorem stepWide (r : ℕ → Row) (H : Restricts r j)
    (x : State (j+2)) (v w : Fin 2) :
    step (pileColumn j (piled r j)) v w (widen x) =
    widen (step (symColumn (j+1) (symAct r (j+1))) v w x) := by
  funext i
  rw [pileStep,inflateWide]
  have u : piled r j (emb (inflate x v)) = emb (symAct r (j+1) (inflate x v)) := (H _).symm
  rw [u]
  unfold widen
  split <;> rw [symStep] <;> rfl

theorem stepQuotient (r : ℕ → Row)
    (H : ∀ z, kappa (piled r (j+1) z) = symAct r j (kappa z))
    (x : State ((j+2)*2)) (v w : Fin 2) :
    quotientState (step (pileColumn (j+1) (piled r (j+1))) v w x) =
    step (symColumn j (symAct r j)) v w (quotientState x) := by
  funext i
  rw [symStep,inflateQuotient,← H]
  simp only [quotientState,pileStep,packDiv,packMod,kappa,emb,Pi.sub_apply]
  unfold projectV
  cases bit w <;> simp [bit]

theorem evolveCommutes (C : Column m) (D : Column n) (f : State m → State n)
    (H : ∀ x v w, f (step C v w x) = step D v w (f x))
    (h : ℝ) (g : ℕ) (v : Ix (ports h g)) (x : State m) :
    f (evolve C h g v x) = evolve D h g v (f x) := by
  induction g with
  | zero => exact H x v.1 v.2
  | succ g ih => rw [evolveNext,evolveNext,H,ih]

theorem symSuccessor (r : ℕ → Row) (H : Function.Injective (symAct r j))
    (x : State (j+1)) (hx : ∃ i, x i ≠ 0) :
    ∃ w l, step (symColumn j (symAct r j)) 0 w x l ≠ 0 := by
  by_contra! e
  have h : symAct r j (inflate x 0) = symAct r j 0 := by
    rw [symZero]
    funext i
    have u := e 0 i
    have t := e 1 i
    rw [symStep] at u t
    exact Prod.ext u t
  obtain ⟨i,hi⟩ := hx
  have z := congrArg Prod.fst (congrFun (H h) i)
  exact hi (by simpa [inflate,basisV,bit] using z)

theorem symLive (r : ℕ → Row) (H : Function.Injective (symAct r j))
    (h : ℝ) (g : ℕ) : Active (strip (symColumn j (symAct r j)) h g) := by
  let C := symColumn j (symAct r j)
  induction g with
  | zero =>
    obtain ⟨w,l,hx⟩ := symSuccessor r H (singleState 0) ⟨0,by simp [singleState]⟩
    refine ⟨(((0 : Fin (j+1)),l),((0 : Fin 2),w)),?_⟩
    change C 0 l 0 w ≠ 0
    simpa [C,step,singleState,ite_mul] using hx
  | succ g ih =>
    obtain ⟨⟨⟨i,t⟩,v⟩,hv⟩ := ih
    have e : evolve C h g v (singleState i) t ≠ 0 := by rw [evolveSingle]; exact hv
    obtain ⟨w,l,hx⟩ := symSuccessor r H _ ⟨t,e⟩
    refine ⟨((i,l),v,(0 : Fin 2),w),?_⟩
    change entries C h (g+1) (v,(0 : Fin 2),w) i l ≠ 0
    rw [← evolveSingle,evolveNext]
    exact hx

end
end AT14

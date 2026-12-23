import StackFinish
namespace AT14
noncomputable section

abbrev State (d : ℕ) := Fin d → ℚ
variable {d j : ℕ}
def singleState (i : Fin d) : State d := fun u => if u = i then 1 else 0
def step (C : Column d) (v w : Fin 2) (x : State d) : State d :=
  fun l => ∑ i, x i * C i l v w
def evolve (C : Column d) (h : ℝ) (n : ℕ) (v : Ix (ports h n)) (x : State d) : State d :=
  fun l => ∑ i, x i * entries C h n v i l

theorem evolveSingle (C : Column d) (h : ℝ) (n : ℕ) (v : Ix (ports h n)) (i l : Fin d) :
    evolve C h n v (singleState i) l = entries C h n v i l := by
  simp [evolve,singleState,ite_mul]

theorem evolveNext (C : Column d) (h : ℝ) (n : ℕ) (v : Ix (ports h (n+1))) (x : State d) :
    evolve C h (n+1) v x = step C v.2.1 v.2.2 (evolve C h n v.1 x) := by
  funext l
  simp only [evolve,entries,fsumUniv,step,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

def inflate (x : State (j+1)) (v : Fin 2) : Coeff j := fun i => x i • basisV v

def inflatePair (x : State ((j+1)*2)) (v : Fin 2) : Legs j :=
  (inflate (fun i => x (packIx i 0)) v,inflate (fun i => x (packIx i 1)) v)

theorem inflateSum (x : State (j+1)) (v : Fin 2) :
    inflate x v = ∑ i, x i • basisC i v := by
  funext u
  simp [inflate,Finset.sum_apply,basisC,smul_ite]

theorem inflatePairSum (x : State ((j+1)*2)) (v : Fin 2) :
    inflatePair x v = ∑ i, x i • basisLegs i v := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin (j+1) × Fin 2 ≃ Fin ((j+1)*2))
    (fun i => x i • basisLegs i v),Fintype.sum_prod_type]
  change _ = ∑ i : Fin (j+1), ∑ t : Fin 2, x (packIx i t) • basisLegs (packIx i t) v
  apply Prod.ext <;>
    simp [inflatePair,inflateSum,Prod.fst_sum,Prod.snd_sum,Fin.sum_univ_two,
      basisLegs,packDiv,packMod,bit]

def symHom (r : ℕ → Row) (j : ℕ) : Coeff j →+ Coeff j :=
  AddMonoidHom.mk' (symAct r j) (by
    intro x y
    have h := symSub r j (x+y) y
    rw [add_sub_cancel_right] at h
    exact (sub_eq_iff_eq_add.mp h.symm))

def pileHom (r : ℕ → Row) (j : ℕ) : Legs j →+ Legs j :=
  AddMonoidHom.mk' (piled r j) (by
    intro x y
    have e (u v : Coeff j) : symAct r j (u+v) = symAct r j u + symAct r j v :=
      map_add (symHom r j) _ _
    apply Prod.ext <;> funext i <;>
      simp only [piled,stackRow,Prod.fst_add,Prod.snd_add,e,Pi.add_apply,mv_add] <;> abel)

theorem symStep (r : ℕ → Row) (x : State (j+1)) (v w : Fin 2) (l : Fin (j+1)) :
    step (symColumn j (symAct r j)) v w x l =
    projectV w (symAct r j (inflate x v) l) := by
  change _ = projectV w (symHom r j (inflate x v) l)
  rw [inflateSum,map_sum]
  simp only [map_rat_smul,Finset.sum_apply,Pi.smul_apply,step,symColumn,projectV]
  cases bit w <;> simp [Prod.fst_sum,Prod.snd_sum,symHom]

theorem pileStep (r : ℕ → Row) (x : State ((j+1)*2)) (v w : Fin 2) (l : Fin ((j+1)*2)) :
    step (pileColumn j (piled r j)) v w x l =
    let y := piled r j (inflatePair x v)
    projectV w ((if bit l.modNat then y.2 else y.1) l.divNat) := by
  let y := pileHom r j (inflatePair x v)
  change _ = projectV w ((if bit l.modNat then y.2 else y.1) l.divNat)
  unfold y
  rw [inflatePairSum,map_sum]
  simp only [map_rat_smul,step,pileColumn,projectV]
  cases bit l.modNat <;> cases bit w <;>
    simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,pileHom]

end
end AT14

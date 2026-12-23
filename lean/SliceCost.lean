import FrameMaps
import LayerRatio
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

variable {I R U : Type} [Fintype I] [Fintype R] [Nonempty R] [Fintype U] [Nonempty U]
theorem turnDist (p q : Site) : euclid p q = euclid q p := by
  unfold euclid; congr 1; ring
theorem selfDist (p : Site) : euclid p p = 0 := by simp [euclid]

theorem assocCost (O : ZeroRule F) (C : Frame X) (D : Frame Y) (E : Frame Z)
    (A : X × Y × Z → ℚ) :
    cost F (C ⊠ₐ D ⊠ₐ E) A =
      cost F ((C ⊠ₐ D) ⊠ₐ E) (fun x => A (x.1.1,x.1.2,x.2)) := by
  apply sameCost (e := (Equiv.prodAssoc X Y Z).symm) O
  intro p x y
  simp only [pairMatch,Equiv.prodAssoc_symm_apply,and_assoc]

def cutArray (K : I → R → R → I → ℚ) (A : I × Y → ℚ) (x : I × (R × R) × Y) : ℚ :=
  ∑ j, K x.1 x.2.1.1 x.2.1.2 j * A (j,x.2.2)
def channel (M : I → R → U → ℚ) (i : I) (a b : R) (j : I) := ∑ c, M i a c * M j b c
def reverseK (K : I → R → R → I → ℚ) (i : I) (a b : R) (j : I) := K i b a j

omit [Nonempty R] in
theorem swapCut (O : ZeroRule F) (C : Frame Y) (p a b : Site) (A : I × Y → ℚ)
    (K : I → R → R → I → ℚ) :
    cost F (pin p I ⊠ₐ twin a b R ⊠ₐ C) (cutArray (reverseK K) A) =
    cost F (pin p I ⊠ₐ twin b a R ⊠ₐ C) (cutArray K A) := by
  apply sameCost (e := Equiv.prodCongr (Equiv.refl I)
    (Equiv.prodCongr (Equiv.prodComm R R) (Equiv.refl Y))) O
  intro s x y
  simp [twin,pairMatch,and_comm]

theorem baseCut (O : ZeroRule F) (H : BinaryWire F) (C : Frame Y) (a b : Site)
    (A : I × Y → ℚ) (h : NonzeroEntries A) (K : I → R → R → I → ℚ) :
    cost F (pin a I ⊠ₐ twin a b R ⊠ₐ C) (cutArray K A) ≤
      euclid a b * logSize R + cost F (pin a I ⊠ₐ C) A := by
  rw [← show cost F (twin a b R) (unitPair R) = euclid a b * logSize R from twinCost H a b R,
    ← pairCost F _ _ (unitNZ R) h,assocCost O,assocCost O (twin a b R)]
  let L (y : I × R × R) (x : (R × R) × I) := K y.1 y.2.1 x.1.1 x.2
  let N (y : I × R × R) (x : (R × R) × I) : ℚ := if y.2.2 = x.1.2 then 1 else 0
  have l : link (twin a b R ⊠ₐ pin a I) (pin a I ⊠ₐ twin a b R) L := by
    apply atLink a; intro y w x z d e
    simp only [twin,pairMatch,pinMatch,forall_const] at d e
    unfold L; rw [d.1,d.2.1,e.1.1,e.2]
  have n : link (twin a b R ⊠ₐ pin a I) (pin a I ⊠ₐ twin a b R) N := by
    apply atLink b; intro y w x z d e
    simp only [twin,pairMatch,pinMatch,forall_const] at d e
    unfold N; rw [d.2.2,e.1.2]
  apply linkAux O (linkMul l n)
  intro y z
  simp [Fintype.sum_prod_type,L,N,unitPair,ite_mul,mul_ite,cutArray]

theorem splitValue (O : ZeroRule F) (H : BinaryWire F) (C : Frame Y) (p a b : Site)
    (A : I × Y → ℚ) (h : NonzeroEntries A) (t : ℝ) (S : SliceData I t) :
    cost F (pin p I ⊠ₐ twin a b S.R ⊠ₐ C)
      (cutArray (channel S.top) A + cutArray (reverseK (channel S.bot)) A) =
      euclid a b * logSize S.R + cost F (pin p I ⊠ₐ C) A := by
  have e : cutArray (channel S.top) A + cutArray (reverseK (channel S.bot)) A =
      fun x => unitPair S.R x.2.1 * A (x.1,x.2.2) := by
    funext x
    simp only [Pi.add_apply,cutArray,reverseK,channel,← Finset.sum_add_distrib,← add_mul,S.car]
    by_cases m : x.2.1.1 = x.2.1.2 <;> simp [unitPair,m,ite_mul]
  rw [e,← show cost F (twin a b S.R) (unitPair S.R) = euclid a b * logSize S.R from
    twinCost H a b S.R,← pairCost F _ _ (unitNZ S.R) h]
  apply sameCost (e := (Equiv.prodAssoc I (S.R × S.R) Y).symm.trans
    ((Equiv.prodCongr (Equiv.prodComm I (S.R × S.R)) (Equiv.refl Y)).trans
      (Equiv.prodAssoc (S.R × S.R) I Y))) O
  intro s x y
  simp [pairMatch,and_left_comm]


end
end AT14

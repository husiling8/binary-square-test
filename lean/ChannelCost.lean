import SliceCost
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

variable {I R U : Type} [Fintype I] [Fintype R] [Nonempty R] [Fintype U] [Nonempty U]

theorem channelCost (O : ZeroRule F) (H : BinaryWire F) (C : Frame Y) (p a b : Site)
    (A : I × Y → ℚ) (h : NonzeroEntries A) (M : I → R → U → ℚ) :
    cost F (pin p I ⊠ₐ twin a b R ⊠ₐ C) (cutArray (channel M) A) ≤
      euclid a p * logSize R + (euclid p b * logSize U + cost F (pin b I ⊠ₐ C) A) := by
  rw [← show cost F (twin a p R) (unitPair R) = euclid a p * logSize R from twinCost H a p R,
    ← show cost F (twin p b U) (unitPair U) = euclid p b * logSize U from twinCost H p b U,
    ← pairCost F _ _ (unitNZ U) h,← pairCost F _ _ (unitNZ R) (productNZ (unitNZ U) h),
    assocCost O,assocCost O (twin a p R),assocCost O (twin a p R ⊠ₐ twin p b U)]
  let S := (twin a p R ⊠ₐ twin p b U) ⊠ₐ pin b I
  let T := pin p I ⊠ₐ twin a b R
  let L (y : I × R × R) (x : ((R × R) × U × U) × I) : ℚ := if y.2.1 = x.1.1.1 then 1 else 0
  let N (y : I × R × R) (x : ((R × R) × U × U) × I) := M y.1 x.1.1.2 x.1.2.1
  let J (y : I × R × R) (x : ((R × R) × U × U) × I) := M x.2 y.2.2 x.1.2.2
  have l : link S T L := by
    apply atLink a; intro y w x z d e
    simp only [S,T,twin,pairMatch,pinMatch,forall_const] at d e
    unfold L; rw [d.2.1,e.1.1.1]
  have n : link S T N := by
    apply atLink p; intro y w x z d e
    simp only [S,T,twin,pairMatch,pinMatch,forall_const] at d e
    unfold N; rw [d.1,e.1.1.2,e.1.2.1]
  have j : link S T J := by
    apply atLink b; intro y w x z d e
    simp only [S,T,twin,pairMatch,pinMatch,forall_const] at d e
    unfold J; rw [e.2,d.2.2,e.1.2.2]
  apply linkAux O (linkMul (linkMul l n) j)
  intro y z
  simp [Fintype.sum_prod_type,L,N,J,unitPair,ite_mul,mul_ite,cutArray,channel,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem otherBase (O : ZeroRule F) (H : BinaryWire F) (C : Frame Y) (a b : Site)
    (A : I × Y → ℚ) (h : NonzeroEntries A) (K : I → R → R → I → ℚ) :
    cost F (pin b I ⊠ₐ twin a b R ⊠ₐ C) (cutArray K A) ≤
      euclid a b * logSize R + cost F (pin b I ⊠ₐ C) A := by
  rw [turnDist a b]
  exact (swapCut O C b a b A (reverseK K)).le.trans (baseCut O H C b a A h _)


end
end AT14

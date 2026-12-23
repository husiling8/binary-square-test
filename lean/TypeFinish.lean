import Intertwine
import TypeGeometry
namespace AT14
noncomputable section

variable {j m n d : ℕ}

def representative (j : ℕ) : Fin (j+3) → Fin ((j+2)*2) :=
  Fin.cases (packIx 0 0) (fun i => packIx i 1)

def viewIn (j : ℕ) : Slots (j+3) (j+1) → State ((j+2)*2)
  | .inl i => widen (singleState i)
  | .inr i => singleState (packIx i.castSucc 1)

def viewOut (j : ℕ) : Slots (j+3) (j+1) → State ((j+2)*2)
  | .inl i => singleState (representative j i)
  | .inr i => singleState (packIx i.castSucc 1) - singleState (packIx i.succ 0)

theorem representativeWide (x : State (j+3)) (i : Fin (j+3)) :
    widen x (representative j i) = x i := by
  cases i using Fin.cases <;> simp [widen,representative,packMod,packDiv,bit]

theorem quotientSection (i : Fin (j+1)) :
    quotientState (viewIn j (.inr i)) = singleState i := by
  funext u
  simp [quotientState,viewIn,singleState,packEqual]

theorem quotientWide (x : State (j+3)) (i : Fin (j+1)) :
    quotientState (widen x) i = 0 := by
  simp [quotientState,widen,packDiv,packMod,bit]

theorem stripCorner (C : Column d) (h : ℝ) (g : ℕ)
    (A B : Slots m n → State d) (u v : Slots m n) (w : Ix (ports h g)) :
    corner (a := (-1,0)) (b := (2*g+1,0)) (s := ports h g) (strip C h g) A B u v w =
    ∑ i, B v i * evolve C h g w (A u) i := by
  simp only [corner,strip,evolve,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem readFirst (x : State ((j+2)*2)) (i : Fin (j+3)) :
    (∑ t, viewOut j (.inl i) t * x t) = x (representative j i) := by
  simp [viewOut,singleState,ite_mul]

theorem readQuotient (x : State ((j+2)*2)) (i : Fin (j+1)) :
    (∑ t, viewOut j (.inr i) t * x t) = quotientState x i := by
  simp [viewOut,singleState,ite_mul,sub_mul,Finset.sum_sub_distrib,quotientState]

def symTriangular (r : ℕ → Row) (j : ℕ) (R : Restricts r (j+1))
    (Q : ∀ z, kappa (piled r (j+1) z) = symAct r j (kappa z)) (h : ℝ) (g : ℕ) :
    Triangular (a := (-1,0)) (b := (2*g+1,0)) (s := ports h g)
      (m := j+3) (n := j+1) (d := (j+2)*2)
      (strip (symColumn (j+2) (symAct r (j+2))) h g)
      (strip (symColumn j (symAct r j)) h g)
      (strip (pileColumn (j+1) (piled r (j+1))) h g) where
  A := viewIn j
  B := viewOut j
  first := by
    intro i l w
    rw [stripCorner,readFirst,viewIn,← evolveCommutes _ _ widen
      (fun x v t => (stepWide r R x v t).symm),representativeWide,evolveSingle]
    rfl
  last := by
    intro i l w
    rw [stripCorner,readQuotient,evolveCommutes _ _ quotientState (stepQuotient r Q),
      quotientSection,evolveSingle]
    rfl
  cross := by
    intro i l w
    rw [stripCorner,readQuotient,viewIn,← evolveCommutes _ _ widen
      (fun x v t => (stepWide r R x v t).symm),quotientWide]

theorem typesFromGeometry {F : ArrayValue} (H : BinaryWire F) : FiniteTypes F := by
  intro r j _ _ _ L D _ R Q h _ g hg N _ k hk
  cases g with
  | zero => omega
  | succ g =>
    exact stripTriangular H _ _ _ h g (symLive r L.1 h g) (symLive r D.1 h g)
      (symTriangular r j R Q h g) N k hk

/-- Binary square theorem in the placed rational array model. -/
theorem binarySquare {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F)
    (V : Translation F) {U : Tensor} (h : liftModTwo U) :
    F.val (onSquare U) = 4 * Real.log 2 :=
  squareFromTypes Z H V (typesFromGeometry H) h

end
end AT14

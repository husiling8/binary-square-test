import Layers

namespace AT14
noncomputable section

def low (h : ℝ) (g : ℕ) := track (-(h+h)) 0 g
def high (h : ℝ) (g : ℕ) := track 0 (h+h) g

def downWord (h : ℝ) : (g : ℕ) → Ix (ports (h+h) g) → Middle g → Ix (low h g)
  | 0, v, z => (v.1,z)
  | g+1, v, z => (downWord h g v.1 z.1,v.2.1,z.2)

def upWord (h : ℝ) : (g : ℕ) → Ix (ports (h+h) g) → Middle g → Ix (high h g)
  | 0, v, z => (z,v.2)
  | g+1, v, z => (upWord h g v.1 z.1,z.2,v.2.2)

theorem readWords (h : ℝ) (g : ℕ) (v : Ix (ports (h+h) g)) (z : Middle g) :
    readTrack h (-(h+h)) 0 g (downWord h g v z) = below h h g v z ∧
    readTrack h 0 (h+h) g (upWord h g v z) = above h h g v z := by
  induction g with
  | zero => exact ⟨rfl,rfl⟩
  | succ g ih =>
    obtain ⟨A,B⟩ := ih v.1 z.1
    simp only [readTrack,downWord,upWord,below,above,A,B,and_self]

variable {s t : Shape}

theorem localMiddleBit (x h : ℝ)
    (V : Ix t → Ix (wireShape (x,-(h+h)) (x,h+h) 2))
    (A : Ix s → Ix (wireShape (x,-(h+h)) (x,0) 2))
    (B : Ix s → Ix (wireShape (x,0) (x,h+h) 2))
    (v : respects V) (a : respects A) (b : respects B) :
    LocalMap (s := s) (t := t) (fun y w =>
      ∑ j : Fin 2, delta (wireShape (x,-(h+h)) (x,0) 2) ((V y).1,j) (A w) *
        delta (wireShape (x,0) (x,h+h) 2) (j,(V y).2) (B w)) := by
  let P : Kernel s t := fun y w => delta (.leg (x,-(h+h)) 2) (V y).1 (A w).1
  let Q : Kernel s t := fun y w => delta (.leg (x,h+h) 2) (V y).2 (B w).2
  let R : Kernel s t := fun _ w => ∑ j : Fin 2,
    delta (.leg (x,0) 2) j (A w).2 * delta (.leg (x,0) 2) j (B w).1
  have lp : AtPort (x,-(h+h)) P := by
    intro y y' w w' u e
    unfold P
    rw [(v _ _ _ u).1 rfl,(a _ _ _ e).1 rfl]
  have lq : AtPort (x,h+h) Q := by
    intro y y' w w' u e
    unfold Q
    rw [(v _ _ _ u).2 rfl,(b _ _ _ e).2 rfl]
  have lr : AtPort (x,0) R := by
    intro y y' w w' _ e
    unfold R
    rw [(a _ _ _ e).2 rfl,(b _ _ _ e).1 rfl]
  convert localMul (localMul (localOne lp) (localOne lq)) (localOne lr) using 1
  funext y w
  unfold P Q R
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [wireShape,delta]
  ring

theorem localMiddle (h : ℝ) (g : ℕ) (V : Ix t → Ix (ports (h+h) g))
    (A : Ix s → Ix (low h g)) (B : Ix s → Ix (high h g))
    (v : respects V) (a : respects A) (b : respects B) :
    LocalMap (s := s) (t := t) (fun y w =>
      ∑ z : Middle g, delta (low h g) (downWord h g (V y) z) (A w) *
        delta (high h g) (upWord h g (V y) z) (B w)) := by
  induction g with
  | zero => exact localMiddleBit (2*((0 : ℕ) : ℝ)) h V A B v a b
  | succ g ih =>
    have L := ih (fun y => (V y).1) (fun w => (A w).1) (fun w => (B w).1)
      (fun p x y e => (v p x y e).1) (fun p x y e => (a p x y e).1)
      (fun p x y e => (b p x y e).1)
    have R := localMiddleBit (s := s) (t := t) (2*((g+1 : ℕ) : ℝ)) h
      (fun y => (V y).2) (fun w => (A w).2) (fun w => (B w).2)
      (fun p x y e => (v p x y e).2) (fun p x y e => (a p x y e).2)
      (fun p x y e => (b p x y e).2)
    convert localMul L R using 1
    funext y w
    rw [middleSplit]
    simp only [downWord,upWord,low,high,track,delta]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro j _
    ring

end
end AT14

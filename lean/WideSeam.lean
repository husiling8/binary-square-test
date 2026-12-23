import SquareTest

namespace AT14
noncomputable section

def wideLow (h k : ℝ) (g : ℕ) := track (-(h+k)) (h-k) g
def wideHigh (h k : ℝ) (g : ℕ) := track (h-k) (h+k) g

def wideDownWord (h k : ℝ) : (g : ℕ) → Ix (ports (h+k) g) → Middle g → Ix (wideLow h k g)
  | 0, v, z => (v.1,z)
  | g+1, v, z => (wideDownWord h k g v.1 z.1,v.2.1,z.2)

def wideUpWord (h k : ℝ) : (g : ℕ) → Ix (ports (h+k) g) → Middle g → Ix (wideHigh h k g)
  | 0, v, z => (z,v.2)
  | g+1, v, z => (wideUpWord h k g v.1 z.1,z.2,v.2.2)

theorem wideReadWords (h k : ℝ) (g : ℕ) (v : Ix (ports (h+k) g)) (z : Middle g) :
    readTrack h (-(h+k)) (h-k) g (wideDownWord h k g v z) = below h k g v z ∧
    readTrack k (h-k) (h+k) g (wideUpWord h k g v z) = above h k g v z := by
  induction g with
  | zero => exact ⟨rfl,rfl⟩
  | succ g ih =>
    obtain ⟨A,B⟩ := ih v.1 z.1
    simp only [readTrack,wideDownWord,wideUpWord,below,above,A,B,and_self]

variable {s t : Shape}

theorem wideLocalMiddleBit (x h k : ℝ)
    (V : Ix t → Ix (wireShape (x,-(h+k)) (x,h+k) 2))
    (A : Ix s → Ix (wireShape (x,-(h+k)) (x,h-k) 2))
    (B : Ix s → Ix (wireShape (x,h-k) (x,h+k) 2))
    (v : respects V) (a : respects A) (b : respects B) :
    LocalMap (s := s) (t := t) (fun y w =>
      ∑ j : Fin 2, delta (wireShape (x,-(h+k)) (x,h-k) 2) ((V y).1,j) (A w) *
        delta (wireShape (x,h-k) (x,h+k) 2) (j,(V y).2) (B w)) := by
  let P : Kernel s t := fun y w => delta (.leg (x,-(h+k)) 2) (V y).1 (A w).1
  let Q : Kernel s t := fun y w => delta (.leg (x,h+k) 2) (V y).2 (B w).2
  let R : Kernel s t := fun _ w => ∑ j : Fin 2,
    delta (.leg (x,h-k) 2) j (A w).2 * delta (.leg (x,h-k) 2) j (B w).1
  have lp : AtPort (x,-(h+k)) P := by
    intro y y' w w' u e
    unfold P
    rw [(v _ _ _ u).1 rfl,(a _ _ _ e).1 rfl]
  have lq : AtPort (x,h+k) Q := by
    intro y y' w w' u e
    unfold Q
    rw [(v _ _ _ u).2 rfl,(b _ _ _ e).2 rfl]
  have lr : AtPort (x,h-k) R := by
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

theorem wideLocalMiddle (h k : ℝ) (g : ℕ) (V : Ix t → Ix (ports (h+k) g))
    (A : Ix s → Ix (wideLow h k g)) (B : Ix s → Ix (wideHigh h k g))
    (v : respects V) (a : respects A) (b : respects B) :
    LocalMap (s := s) (t := t) (fun y w =>
      ∑ z : Middle g, delta (wideLow h k g) (wideDownWord h k g (V y) z) (A w) *
        delta (wideHigh h k g) (wideUpWord h k g (V y) z) (B w)) := by
  induction g with
  | zero => exact wideLocalMiddleBit (2*((0 : ℕ) : ℝ)) h k V A B v a b
  | succ g ih =>
    have L := ih (fun y => (V y).1) (fun w => (A w).1) (fun w => (B w).1)
      (fun p x y e => (v p x y e).1) (fun p x y e => (a p x y e).1)
      (fun p x y e => (b p x y e).1)
    have R := wideLocalMiddleBit (s := s) (t := t) (2*((g+1 : ℕ) : ℝ)) h k
      (fun y => (V y).2) (fun w => (A w).2) (fun w => (B w).2)
      (fun p x y e => (v p x y e).2) (fun p x y e => (a p x y e).2)
      (fun p x y e => (b p x y e).2)
    convert localMul L R using 1
    funext y w
    rw [middleSplit]
    simp only [wideDownWord,wideUpWord,wideLow,wideHigh,track,delta]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro j _
    ring


end
end AT14

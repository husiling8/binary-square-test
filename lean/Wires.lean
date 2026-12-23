import Broadcast
import Copies

namespace AT14

/-- Only two laws on nonzero finite arrays. For a preflat these use grouping
    at each site and multiplicativity, with trivial legs inserted as needed. -/
structure ArrayValue where
  val : {s : Shape} → Arr s → ℝ
  restrict : ∀ {s t : Shape} (A : Arr s) (M : Kernel s t), Active A → LocalMap M →
    Active (act M A) → val (act M A) ≤ val A
  add : ∀ {s t : Shape} (A : Arr s) (B : Arr t), Active A → Active B →
    val (outer A B) = val A + val B

theorem activeWire (p q : Site) {n : ℕ} (hn : 0 < n) : Active (wire p q n) :=
  ⟨(⟨0,hn⟩,⟨0,hn⟩),by simp [wire]⟩

def delta : (s : Shape) → Ix s → Ix s → ℚ
  | .leg _ _, a, x => if x.val = a.val then 1 else 0
  | .pair s t, a, x => delta s a.1 x.1 * delta t a.2 x.2

theorem gridDelta (s : Shape) (a : Ix s) (A : Arr s) :
    grid s (fun x => delta s a x * A x) = A a := by
  induction s with
  | leg p n =>
    simp only [grid,delta,ite_mul,one_mul,zero_mul]
    exact fsumDelta n a.val a.isLt A
  | pair s t L R =>
    simp only [grid,delta,mul_assoc,gridScale,R,L]; rfl

theorem evaluate {s t : Shape} (A : Arr s) (f : Ix t → Ix s) :
    act (s := s) (t := t) (fun y => delta s (f y)) A = fun y => A (f y) :=
  funext (fun y => gridDelta s (f y) A)

def wireShape (p q : Site) (n : ℕ) := Shape.pair (.leg p n) (.leg q n)

def splitBits (p q : Site) (n : ℕ) (y : Ix (wireShape p q (n*2))) :
    Ix (.pair (wireShape p q n) (wireShape p q 2)) :=
  ((⟨y.1.val / 2,by have := y.1.isLt; omega⟩, ⟨y.2.val / 2,by have := y.2.isLt; omega⟩),
   (⟨y.1.val % 2,by omega⟩,⟨y.2.val % 2,by omega⟩))

theorem splitLocal (p q : Site) (n : ℕ) :
    LocalMap (s := .pair (wireShape p q n) (wireShape p q 2)) (t := wireShape p q (n*2))
      (fun y => delta _ (splitBits p q n y)) := by
  let S := Shape.pair (wireShape p q n) (wireShape p q 2)
  let T := wireShape p q (n*2)
  let A : Kernel S T := fun y x =>
    (if x.1.1.val = y.1.val / 2 then 1 else 0) * (if x.2.1.val = y.1.val % 2 then 1 else 0)
  let B : Kernel S T := fun y x =>
    (if x.1.2.val = y.2.val / 2 then 1 else 0) * (if x.2.2.val = y.2.val % 2 then 1 else 0)
  have ha : AtPort p A := by
    intro y y' x x' h k
    unfold A
    rw [h.1 rfl,k.1.1 rfl,k.2.1 rfl]
  have hb : AtPort q B := by
    intro y y' x x' h k
    unfold B
    rw [h.2 rfl,k.1.2 rfl,k.2.2 rfl]
  convert localMul (localOne ha) (localOne hb) using 1
  funext y x
  simp only [A,B,splitBits,wireShape,delta]
  ring

theorem wireDouble (P : ArrayValue) (p q : Site) {n : ℕ} (hn : 0 < n) :
    P.val (wire p q (n*2)) ≤ P.val (wire p q n) + P.val (wire p q 2) := by
  let U := outer (wire p q n) (wire p q 2)
  have e : act (t := wireShape p q (n*2)) (fun y => delta _ (splitBits p q n y)) U =
      wire p q (n*2) := by
    rw [evaluate]
    funext y
    simp only [U,outer,wire,splitBits]
    split_ifs <;> norm_num <;> omega
  rw [← P.add _ _ (activeWire p q hn) (activeWire p q (by decide)), ← e]
  apply P.restrict _ _ (activeOuter (activeWire p q hn) (activeWire p q (by decide))) (splitLocal p q n)
  rw [e]
  exact activeWire p q (by omega)

theorem wireBits (P : ArrayValue) (p q : Site) (k : ℕ) :
    P.val (wire p q (2^(k+1))) ≤ ((k : ℝ)+1) * P.val (wire p q 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1)]
    push_cast
    linarith [wireDouble P p q (show 0 < 2^(k+1) by positivity)]

def fee (P : ArrayValue) (o : Site) : List Site → ℝ
  | [] => 0
  | p::ps => P.val (wire o p 2) + fee P o ps

theorem activeSupply {s : Shape} {A : Arr s} (h : Active A) (o : Site) {n : ℕ}
    (hn : 0 < n) (ps : List Site) : Active (supply A o n ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact activeOuter (activeWire o p hn) ih

theorem supplyCost (P : ArrayValue) {s : Shape} {A : Arr s} (h : Active A)
    (o : Site) (k : ℕ) (ps : List Site) :
    P.val (supply A o (2^(k+1)) ps) ≤ P.val A + ((k : ℝ)+1) * fee P o ps := by
  induction ps with
  | nil => simp [fee,supply]
  | cons p ps ih =>
    have hp : 0 < 2^(k+1) := by positivity
    rw [supply,P.add _ _ (activeWire _ _ hp) (activeSupply h o hp ps),fee]
    linarith [wireBits P o p k]

theorem copiesValue (P : ArrayValue) {s : Shape} {A : Arr s} (h : Active A) (r : ℕ) :
    P.val (copies A r) = ((r : ℝ)+1)*P.val A := by
  induction r with
  | zero => simp [copies]
  | succ r ih =>
    rw [copies,P.add _ _ h (activeCopies h r),ih]
    push_cast
    ring

end AT14

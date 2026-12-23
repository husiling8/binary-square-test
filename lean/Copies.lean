import Arrays

namespace AT14

/-- The parameter r means r+1 copies. There is no empty tensor power. -/
def repeatAt (s : Shape) : ℕ → Shape
  | 0 => s
  | r+1 => .pair s (repeatAt s r)

def copies {s : Shape} (A : Arr s) : (r : ℕ) → Arr (repeatAt s r)
  | 0 => A
  | r+1 => outer A (copies A r)

def repeatMap {s t : Shape} (M : Kernel s t) :
    (r : ℕ) → Kernel (repeatAt s r) (repeatAt t r)
  | 0 => M
  | r+1 => parallel M (repeatMap M r)

theorem repeatAct {s t : Shape} (M : Kernel s t) (A : Arr s) (r : ℕ) :
    act (repeatMap M r) (copies A r) = copies (act M A) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [repeatMap,copies,actParallel,ih,copies]

theorem repeatAtPort {s t : Shape} {p : Site} {M : Kernel s t}
    (h : AtPort p M) (r : ℕ) : AtPort p (repeatMap M r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro y y' x x' a b
    rw [repeatMap]
    exact congrArg₂ (· * ·) (h _ _ _ _ a.1 b.1) (ih _ _ _ _ a.2 b.2)

theorem repeatMul {s t : Shape} (M N : Kernel s t) (r : ℕ) :
    repeatMap (s := s) (t := t) (fun y x => M y x * N y x) r =
      fun y x => repeatMap M r y x * repeatMap N r y x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [repeatMap,repeatMap,repeatMap,ih]
    funext y x
    simp only [parallel]
    ring

theorem repeatOne {s t : Shape} (r : ℕ) :
    repeatMap (s := s) (t := t) (fun _ _ => 1) r = fun _ _ => 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [repeatMap,ih]; funext y x; simp [parallel]

/-- The list of ports remains unchanged even when the number of copies grows. -/
theorem repeatFactors {s t : Shape} {ps : List Site} {F : ℕ → Kernel s t}
    (H : Factors ps F) (r : ℕ) : Factors ps (fun i => repeatMap (F i) r) := by
  induction H with
  | nil => simp only [repeatOne]; exact Factors.nil
  | cons l _ ih =>
    simp only [repeatMul]
    exact Factors.cons (fun i => repeatAtPort (l i) r) ih

theorem copiesDegree {s : Shape} (P : ℚ → Arr s) {D : ℕ}
    (h : ∀ x, Degree D (fun a => P a x)) (r : ℕ) (x : Ix (repeatAt s r)) :
    Degree ((r+1)*D) (fun a => copies (P a) r x) := by
  induction r with
  | zero => rw [Nat.zero_add,one_mul]; exact h x
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact degreeMul (h x.1) (ih x.2)

def Active {s : Shape} (A : Arr s) := ∃ x, A x ≠ 0

theorem activeOuter {s t : Shape} {A : Arr s} {B : Arr t}
    (a : Active A) (b : Active B) : Active (outer A B) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨(x,y),mul_ne_zero hx hy⟩

theorem activeCopies {s : Shape} {A : Arr s} (h : Active A) (r : ℕ) :
    Active (copies A r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact activeOuter h ih

end AT14

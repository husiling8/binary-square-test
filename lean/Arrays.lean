import Horner

/-! Finite placed rational arrays. A binary tree records tensor products.
    We keep the original position of every leaf, including repeated sites. -/
namespace AT14

abbrev Site := ℝ × ℝ

inductive Shape where
  | leg (p : Site) (n : ℕ)
  | pair (s t : Shape)

def Ix : Shape → Type
  | .leg _ n => Fin n
  | .pair s t => Ix s × Ix t

abbrev Arr (s : Shape) := Ix s → ℚ
abbrev Kernel (s t : Shape) := Ix t → Ix s → ℚ

def outer {s t : Shape} (A : Arr s) (B : Arr t) : Arr (.pair s t) :=
  fun x => A x.1 * B x.2

def fsum (n : ℕ) (f : Fin n → ℚ) : ℚ := total n (fun i => if h : i < n then f ⟨i,h⟩ else 0)

def grid : (s : Shape) → Arr s → ℚ
  | .leg _ n, f => fsum n f
  | .pair s t, f => grid s (fun x => grid t (fun y => f (x,y)))

theorem gridScale (s : Shape) (a : ℚ) (f : Arr s) :
    grid s (fun x => a * f x) = a * grid s f := by
  induction s with
  | leg p n =>
    simp only [grid, fsum]
    rw [← totalScale]
    apply totalExt
    intro i hi
    simp [hi]
  | pair s t L R =>
    simp only [grid,R,L]

theorem gridRight (s : Shape) (f : Arr s) (a : ℚ) :
    grid s (fun x => f x * a) = grid s f * a := by
  simp only [mul_comm _ a, gridScale]

theorem gridAdd (s : Shape) (f g : Arr s) :
    grid s (fun x => f x + g x) = grid s f + grid s g := by
  induction s with
  | leg p n =>
    simp only [grid, fsum]
    rw [← totalAdd]
    apply totalExt
    intro i hi
    simp [hi]
  | pair s t L R => simp only [grid,R,L]

theorem gridZero (s : Shape) : grid s (fun _ => 0) = 0 := by
  simpa using gridScale s 0 (fun _ => 0)

theorem gridTotal (s : Shape) (n : ℕ) (f : ℕ → Ix s → ℚ) :
    grid s (fun x => total n (fun i => f i x)) = total n (fun i => grid s (f i)) := by
  induction n with
  | zero => exact gridZero s
  | succ n ih => simp only [total, gridAdd, ih]

theorem totalDelta (n k : ℕ) (f : ℕ → ℚ) :
    total n (fun i => if i = k then f i else 0) = if k < n then f k else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    rcases Nat.lt_trichotomy k n with h|h|h
    · simp [h,h.ne',show k < n+1 by omega]
    · subst k; simp
    · simp [h.ne,show ¬k < n by omega,show ¬k < n+1 by omega]

theorem fsumDelta (n k : ℕ) (hk : k < n) (f : Fin n → ℚ) :
    fsum n (fun i => if i.val = k then f i else 0) = f ⟨k,hk⟩ := by
  let g : ℕ → ℚ := fun i => if h : i < n then f ⟨i,h⟩ else 0
  calc
    _ = total n (fun i => if i = k then g i else 0) := by
      apply totalExt
      intro i hi
      simp [g,hi]
    _ = _ := by rw [totalDelta]; simp [g,hk]

def act {s t : Shape} (M : Kernel s t) (A : Arr s) : Arr t :=
  fun y => grid s (fun x => M y x * A x)

def parallel {s t u v : Shape} (M : Kernel s t) (N : Kernel u v) :
    Kernel (.pair s u) (.pair t v) := fun y x => M y.1 x.1 * N y.2 x.2

theorem actParallel {s t u v : Shape} (M : Kernel s t) (N : Kernel u v)
    (A : Arr s) (B : Arr u) :
    act (parallel M N) (outer A B) = outer (act M A) (act N B) := by
  funext y
  simp only [act,parallel,outer,grid]
  simp_rw [mul_mul_mul_comm (M _ _) (N _ _) (A _) (B _),gridScale,gridRight]

/-- Two indices coincide at all ports located at p. -/
def agrees (p : Site) : (s : Shape) → Ix s → Ix s → Prop
  | .leg q _, x, y => p = q → x = y
  | .pair s t, x, y => agrees p s x.1 y.1 ∧ agrees p t x.2 y.2

def AtPort {s t : Shape} (p : Site) (M : Kernel s t) : Prop :=
  ∀ y y' x x', agrees p t y y' → agrees p s x x' → M y x = M y' x'

/-- Product of site-local coefficients. Each kernel represents a matrix
    with rows indexed by outputs and columns by inputs. -/
inductive Factors {s t : Shape} : List Site → (ℕ → Kernel s t) → Prop
  | nil : Factors [] (fun _ _ _ => 1)
  | cons {p ps} {A B : ℕ → Kernel s t} (L : ∀ i, AtPort p (A i))
      (R : Factors ps B) : Factors (p::ps) (fun i y x => A i y x * B i y x)

def LocalMap {s t : Shape} (M : Kernel s t) : Prop :=
  ∃ ps, Factors ps (fun _ => M)

theorem localOne {s t : Shape} {M : Kernel s t} {p : Site} (h : AtPort p M) : LocalMap M := by
  refine ⟨[p], ?_⟩
  simpa using (Factors.cons (A := fun _ => M) (fun _ => h) Factors.nil)

theorem localMul {s t : Shape} {A B : Kernel s t} (L : LocalMap A) (R : LocalMap B) :
    LocalMap (fun y x => A y x * B y x) := by
  obtain ⟨ps,h⟩ := L
  obtain ⟨qs,k⟩ := R
  suffices ∀ F : ℕ → Kernel s t, Factors ps F →
      Factors (ps ++ qs) (fun i y x => F i y x * B y x) from ⟨_, this _ h⟩
  clear h
  intro F H
  induction H with
  | nil => simpa
  | cons l _ ih =>
    simp only [List.cons_append,mul_assoc]
    exact Factors.cons l ih

end AT14

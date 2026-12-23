import Leading

namespace AT14

theorem totalDegree {D : ℕ} (n : ℕ) (f : ℕ → ℚ → ℚ)
    (h : ∀ i < n, Degree D (f i)) : Degree D (fun a => total n (fun i => f i a)) := by
  induction n with
  | zero => exact degreeConst _ _
  | succ n ih => exact degreeAdd (ih (fun i hi => h _ (by omega))) (h _ (by omega))

theorem degreePower (k : ℕ) : Degree k (fun a => a^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact degreeConst _ _
  | succ k ih =>
    exact ⟨_,ih,fun t => by simp [pow_succ,mul_comm]⟩

theorem factorsMul {s t : Shape} {ps qs : List Site} {F G : ℕ → Kernel s t}
    (a : Factors ps F) (b : Factors qs G) :
    Factors (ps ++ qs) (fun i y x => F i y x * G i y x) := by
  induction a with
  | nil => simpa
  | cons l _ ih =>
    simp only [List.cons_append,mul_assoc]
    exact Factors.cons l ih

theorem factorsSite {s t : Shape} {p : Site} {M : ℕ → Kernel s t}
    (h : ∀ i, AtPort p (M i)) : Factors [p] M := by
  simpa using (Factors.cons h Factors.nil)

def sites : Shape → List Site
  | .leg p _ => [p]
  | .pair s t => sites s ++ sites t

theorem deltaFactors {s t : Shape} (v : Shape) (f : Ix t → Ix v) (g : Ix s → Ix v)
    (hf : ∀ p y y', agrees p t y y' → agrees p v (f y) (f y'))
    (hg : ∀ p x x', agrees p s x x' → agrees p v (g x) (g x')) :
    Factors (s := s) (t := t) (sites v) (fun _ y x => delta v (f y) (g x)) := by
  induction v with
  | leg p n =>
    apply factorsSite
    intro i y y' x x' a b
    dsimp only
    rw [hf p _ _ a rfl,hg p _ _ b rfl]
  | pair u v L R =>
    exact factorsMul (L (fun y => (f y).1) (fun x => (g x).1)
      (fun p y y' h => (hf p y y' h).1) (fun p x x' h => (hg p x x' h).1))
      (R (fun y => (f y).2) (fun x => (g x).2)
      (fun p y y' h => (hf p y y' h).2) (fun p x x' h => (hg p x x' h).2))

def tag {m : ℕ} {s : Shape} (a b : Site) (T : Fin m → Arr s) :
    Arr (.pair (wireShape a b m) s) :=
  fun x => wire a b m x.1 * T x.1.1 x.2

theorem wireSum (a b : Site) (m : ℕ) (f : Ix (wireShape a b m) → ℚ) :
    grid (wireShape a b m) (fun x => f x * wire a b m x) = fsum m (fun i => f (i,i)) := by
  simp only [wireShape,grid,wire,mul_ite,mul_one,mul_zero]
  apply congrArg (fsum _)
  funext i
  exact fsumDelta m i.val i.isLt (fun j => f (i,j))

theorem tagGrid {s : Shape} {m : ℕ} (a b : Site) (T : Fin m → Arr s)
    (f : Ix (.pair (wireShape a b m) s) → ℚ) :
    grid _ (fun x => f x * tag a b T x) =
      fsum m (fun i => grid s (fun d => f ((i,i),d) * T i d)) := by
  rw [grid]
  let h := fun u : Ix (wireShape a b m) => grid s (fun d => f (u,d) * T u.1 d)
  change _ = fsum m (fun i => h (i,i))
  rw [← wireSum a b m h]
  apply congrArg (grid _)
  funext u
  dsimp only [h,tag]
  rw [← gridRight]
  apply congrArg (grid _)
  funext d
  ring

theorem wireGrid {s : Shape} {m : ℕ} (a b : Site) (T : Arr s)
    (f : Ix (.pair (wireShape a b m) s) → ℚ) :
    grid _ (fun x => f x * outer (wire a b m) T x) =
      fsum m (fun i => grid s (fun d => f ((i,i),d) * T d)) :=
  tagGrid a b (fun _ => T) f

theorem fsumPick {m : ℕ} (i : Fin m) (f : Fin m → ℚ)
    (h : ∀ j, j ≠ i → f j = 0) : fsum m f = f i := by
  have e : f = fun j => if j.val = i.val then f j else 0 := by
    funext j
    split
    · rfl
    · exact h j (by intro eq; subst j; contradiction)
  calc
    _ = fsum m (fun j => if j.val = i.val then f j else 0) := congrArg (fsum m) e
    _ = _ := fsumDelta m i.val i.isLt f

theorem fsumZero (m : ℕ) : fsum m (fun _ => 0) = 0 := gridZero (.leg (0,0) m)

end AT14

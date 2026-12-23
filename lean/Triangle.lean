import Tags

namespace AT14

/-- The first endpoint is the horizontal output, the second the input.
    True labels the invariant block. The other coordinates are arbitrary. -/
abbrev Ends (a b : Site) (m : ℕ) (s : Shape) := Shape.pair (wireShape a b m) s

variable {a b : Site} {m : ℕ} {s : Shape}

def triangular (c : Fin m → Bool) (A : Arr (Ends a b m s)) : Prop :=
  ∀ x, c x.1.1 = false → c x.1.2 = true → A x = 0

def diagonal (c : Fin m → Bool) (A : Arr (Ends a b m s)) : Arr (Ends a b m s) :=
  fun x => if c x.1.1 = c x.1.2 then A x else 0

def lowerPath (c : Fin m → Bool) (A : Arr (Ends a b m s)) (t : ℚ) :
    Arr (Ends a b m s) := fun x =>
  if c x.1.1 = c x.1.2 then A x else t*A x

def twistOut (c : Fin m → Bool) (i : ℕ) : Kernel (Ends a b m s) (Ends a b m s) :=
  fun y _ => if c y.1.1 then node i else 1

def twistIn (c : Fin m → Bool) (i : ℕ) : Kernel (Ends a b m s) (Ends a b m s) :=
  fun y _ => if c y.1.2 then (node i)⁻¹ else 1

/-- First degeneration in Proposition 5.1. Only the two endpoint
    weights vary, even when the two block sizes are different. -/
theorem triangularPrice (F : ArrayValue) (c : Fin m → Bool) (A : Arr (Ends a b m s))
    (h : triangular c A) (ha : Active A) (hd : Active (diagonal c A)) :
    F.val (diagonal c A) ≤ F.val A := by
  let S := Ends a b m s
  have u (i : ℕ) : AtPort (s := S) (t := S) a (twistOut c i) := by
    intro y y' x x' e _
    unfold twistOut
    rw [e.1.1 rfl]
  have v (i : ℕ) : AtPort (s := S) (t := S) b (twistIn c i) := by
    intro y y' x x' e _
    unfold twistIn
    rw [e.1.2 rfl]
  have idF := deltaFactors (s := S) (t := S) S id id (fun _ _ _ e => e) (fun _ _ _ e => e)
  have E : diagonal c A = lowerPath c A 0 := by funext y; simp [diagonal,lowerPath]
  rw [E] at hd ⊢
  apply pathBound F A _ ha hd (D := 1) _ (Factors.cons u (Factors.cons v idF))
  · intro i
    funext y
    simp only [act,id_eq,S,twistIn,twistOut,mul_assoc,gridScale,gridDelta,lowerPath]
    cases l : c y.1.1 <;> cases r : c y.1.2 <;> simp [← mul_assoc,nodeNZ]
    · simp [h y l r]
  · intro y
    unfold lowerPath
    split
    · exact degreeConst _ _
    · exact ⟨_,degreeConst 0 (A y),fun t => by simp⟩

end AT14

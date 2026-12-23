import StripArray

namespace AT14
noncomputable section

abbrev Rail (a b : Site) (d : ℕ) (s : Shape) := Shape.pair (wireShape a b d) s

def respects {u s : Shape} (l : Ix u → Ix s) : Prop :=
  ∀ p x y, agrees p u x y → agrees p s (l x) (l y)

variable {a b c : Site} {s t u : Shape} {d : ℕ}

def seam (l : Ix u → Ix s) (r : Ix u → Ix t) :
    Kernel (.pair (Rail a c d s) (Rail c b d t)) (Rail a b d u) :=
  fun y x => (delta (.leg a d) y.1.1 x.1.1.1 * delta s (l y.2) x.1.2) *
    delta (Rail c b d t) ((x.1.1.2,y.1.2),r y.2) x.2

theorem localSeam (a b c : Site) (d : ℕ) {l : Ix u → Ix s} {r : Ix u → Ix t}
    (L : respects l) (R : respects r) :
    LocalMap (seam (a := a) (b := b) (c := c) (d := d) l r) := by
  let X := Shape.pair (Rail a c d s) (Rail c b d t)
  let Y := Rail a b d u
  have A := deltaFactors (s := X) (t := Y) (.leg a d) (fun y => y.1.1) (fun x => x.1.1.1)
    (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.1.1.1)
  have B := deltaFactors (s := X) (t := Y) (.leg b d) (fun y => y.1.2) (fun x => x.2.1.2)
    (fun _ _ _ h => h.1.2) (fun _ _ _ h => h.2.1.2)
  have S := deltaFactors (s := X) (t := Y) s (fun y => l y.2) (fun x => x.1.2)
    (fun p _ _ h => L p _ _ h.2) (fun _ _ _ h => h.1.2)
  have T := deltaFactors (s := X) (t := Y) t (fun y => r y.2) (fun x => x.2.2)
    (fun p _ _ h => R p _ _ h.2) (fun _ _ _ h => h.2.2)
  have C := localPairing (u := X) (v := Y) (.leg c d) (fun x => x.1.1.2)
    (fun x => x.2.1.1) (fun _ _ _ h => h.1.1.2) (fun _ _ _ h => h.2.1.1)
  exact localMul ⟨_,factorsMul A S⟩ (localMul (localMul C ⟨_,B⟩) ⟨_,T⟩)

theorem seamSum (A : Arr (Rail a c d s)) (B : Arr (Rail c b d t))
    (l : Ix u → Ix s) (r : Ix u → Ix t) (y : Ix (Rail a b d u)) :
    act (seam l r) (outer A B) y =
      fsum d (fun j => A ((y.1.1,j),l y.2) * B ((j,y.1.2),r y.2)) := by
  have aux (x : Ix (Rail a c d s)) :
      grid (Rail c b d t) (fun z => seam l r y (x,z) * outer A B (x,z)) =
        delta (.leg a d) y.1.1 x.1.1 *
          (delta s (l y.2) x.2 * (A x * B ((x.1.2,y.1.2),r y.2))) := by
    let i : Ix (Rail c b d t) := ((x.1.2,y.1.2),r y.2)
    rw [← gridDelta _ i B]
    simp only [← gridScale]
    apply congrArg (grid _)
    funext z
    simp only [seam,i,outer]
    ring
  rw [act,grid]
  simp_rw [aux]
  change grid (.pair (.leg a d) (.leg c d)) (fun x => grid s
    (fun v => delta (.leg a d) y.1.1 x.1 *
      (delta s (l y.2) v * (A (x,v)*B ((x.2,y.1.2),r y.2))))) = _
  rw [grid]
  simp only [gridScale,gridDelta]
  rfl

theorem outerActiveLeft {v w : Shape} {A : Arr v} {B : Arr w} (h : Active (outer A B)) :
    Active A ∧ Active B := by
  obtain ⟨x,n⟩ := h
  exact ⟨⟨x.1,left_ne_zero_of_mul n⟩,⟨x.2,right_ne_zero_of_mul n⟩⟩

theorem seamPrice {F : ArrayValue} (Z : ZeroRule F)
    (A : Arr (Rail a c d s)) (B : Arr (Rail c b d t))
    {l : Ix u → Ix s} {r : Ix u → Ix t} (L : respects l) (R : respects r) :
    F.val (act (seam l r) (outer A B)) ≤ F.val A + F.val B := by
  by_cases h : Active (act (seam l r) (outer A B))
  · have p : Active (outer A B) := by
      by_contra k
      have e : outer A B = fun _ => 0 := funext (fun x => by by_contra n; exact k ⟨x,n⟩)
      obtain ⟨y,hy⟩ := h
      simp [act,e,gridZero] at hy
    obtain ⟨ha,hb⟩ := outerActiveLeft p
    exact (F.restrict _ _ p (localSeam _ _ _ _ L R) h).trans_eq (F.add _ _ ha hb)
  · rw [inactiveValue Z h]
    exact add_nonneg (arrayNonneg Z A) (arrayNonneg Z B)

end
end AT14

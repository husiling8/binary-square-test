import Plane

/-! A cable is a product of identity wires. Their endpoint labels are
    grouped without moving sites. -/
namespace AT14
noncomputable section

theorem allActiveNonneg (F : ArrayValue) {s : Shape} {A : Arr s} (h : Active A) :
    0 ≤ F.val A := by
  obtain ⟨i,nz⟩ := h
  let p : Site := (0,0)
  let B := wire p p 1
  have b : F.val B = 0 := by
    have E := wireProduct F p p (m := 1) (n := 1) (by decide) (by decide)
    change F.val B = F.val B + F.val B at E
    linarith
  let M : Kernel s (wireShape p p 1) := fun _ x => (A i)⁻¹ * delta s i x
  have loc : LocalMap M := localMul
    (localOne (p := p) (M := fun _ _ => (A i)⁻¹) (fun _ _ _ _ _ _ => rfl))
    ⟨_,deltaFactors s (fun _ => i) id
        (fun q _ _ _ => by
          suffices ∀ t (x : Ix t), agrees q t x x from this s i
          intro t
          induction t with
          | leg => exact fun _ _ => rfl
          | pair _ _ L R => exact fun x => ⟨L _,R _⟩)
        (fun _ _ _ e => e)⟩
  have E : act M A = B := by
    funext y
    have w : y.2.val = y.1.val := by have := y.2.isLt; have := y.1.isLt; omega
    simp only [act,M,mul_assoc,gridScale,gridDelta,inv_mul_cancel₀ nz,B,wire,w,if_true]
  rw [← b, ← E]
  exact F.restrict A M ⟨i,nz⟩ loc (E.symm ▸ activeWire p p (by decide))

inductive Route : (s t : Shape) → (Ix t → Ix s) → ℝ → Prop
  | leg (p q : Site) (n : ℕ) (hn : 0 < n) :
    Route (.leg p n) (.leg q n) (fun i => i) (euclid p q * Real.log n)
  | join {s t u v : Shape} {f : Ix t → Ix s} {g : Ix v → Ix u} {c d : ℝ}
      (L : Route s t f c) (R : Route u v g d) :
    Route (.pair s u) (.pair t v) (fun y => (f y.1,g y.2)) (c+d)

variable {s t : Shape} {f : Ix t → Ix s} {c : ℝ} {F : ArrayValue}

def cable {s t : Shape} (f : Ix t → Ix s) : Arr (.pair s t) :=
  fun x => delta s (f x.2) x.1

theorem cableLive (r : Route s t f c) : Active (cable f) := by
  induction r with
  | leg p q n h =>
    exact ⟨(⟨0,h⟩,⟨0,h⟩),by simp [cable,delta]⟩
  | join _ _ i j =>
    obtain ⟨x,hx⟩ := i
    obtain ⟨y,hy⟩ := j
    exact ⟨((x.1,y.1),(x.2,y.2)),mul_ne_zero hx hy⟩

theorem cablePrice (H : BinaryWire F) (r : Route s t f c) : F.val (cable f) ≤ c := by
  induction r with
  | leg p q n h =>
    have e : cable (s := .leg p n) (t := .leg q n) (fun i => i) = wire p q n := by
      funext y
      simp [cable,wire,delta,eq_comm]
    rw [e, linePrice H _ _ h]
  | @join s t u v f g c d L R i j =>
    have l := cableLive L
    have r := cableLive R
    apply le_trans _ (add_le_add i j)
    rw [← F.add _ _ l r]
    apply localRead F (activeOuter l r) (cableLive (.join L R))
      (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
    · intro p x x' e
      exact ⟨⟨e.1.1,e.2.1⟩,⟨e.1.2,e.2.2⟩⟩
    · intro x; rfl

theorem localPairing {u v : Shape} (s : Shape) (i j : Ix u → Ix s)
    (l : ∀ p x x', agrees p u x x' → agrees p s (i x) (i x'))
    (r : ∀ p x x', agrees p u x x' → agrees p s (j x) (j x')) :
    LocalMap (s := u) (t := v) (fun _ x => delta s (i x) (j x)) := by
  induction s with
  | leg p n =>
    apply localOne (p := p)
    intro y y' x x' _ h
    dsimp only
    rw [l p x x' h rfl,r p x x' h rfl]
  | pair s t L R =>
    exact localMul (L (fun x => (i x).1) (fun x => (j x).1)
      (fun p x y e => (l p x y e).1) (fun p x y e => (r p x y e).1))
      (R (fun x => (i x).2) (fun x => (j x).2)
      (fun p x y e => (l p x y e).2) (fun p x y e => (r p x y e).2))

theorem transport (H : BinaryWire F) (r : Route s t f c)
    {A : Arr s} {B : Arr t} (ha : Active A) (hb : Active B)
    (e : ∀ y, A (f y) = B y) : F.val B ≤ F.val A + c := by
  let M : Kernel (.pair s (.pair s t)) t :=
    fun y x => delta s x.1 x.2.1 * delta t y x.2.2
  have L : LocalMap M := by
    let U := Shape.pair s (.pair s t)
    exact localMul
      (localPairing (u := U) (v := t) s (fun x => x.1) (fun x => x.2.1)
          (fun _ _ _ h => h.1) (fun _ _ _ h => h.2.1))
      ⟨_,deltaFactors (s := U) (t := t) t id (fun x => x.2.2)
          (fun _ _ _ h => h) (fun _ _ _ h => h.2.2)⟩
  have E : act M (outer A (cable f)) = B := by
    funext y
    simp only [act,M,outer,cable,grid]
    have z (x i : Ix s) :
        grid t (fun j => delta s x i * delta t y j * (A x * delta s (f j) i)) =
          delta s x i * (A x * delta s (f y) i) := by
      simp only [mul_assoc,gridScale,gridDelta]
    simp only [z,gridDelta]
    simpa only [mul_comm] using (gridDelta s (f y) A).trans (e y)
  apply le_trans _ (add_le_add (le_refl _) (cablePrice H r))
  rw [← F.add A _ ha (cableLive r),← E]
  exact F.restrict _ _ (activeOuter ha (cableLive r)) L (by rw [E]; exact hb)

/-- When all source ports are at a single site, their coefficients can be
    chosen jointly at that site. No extra array needs to be paid for. -/
theorem fromCentre (H : BinaryWire F) (r : Route s t f c)
    (p : Site) (same : ∀ x y, agrees p s x y → x = y)
    (A : Arr s) {B : Arr t} (hb : Active B) (e : ∀ y, A (f y) = B y) :
    F.val B ≤ c := by
  let M : Kernel (.pair s t) t := fun y x => A x.1 * delta t y x.2
  have u : AtPort (s := .pair s t) (t := t) p (fun _ x => A x.1) :=
    fun _ _ _ _ _ h => congrArg A (same _ _ h.1)
  have loc : LocalMap M := localMul (localOne u)
    ⟨_,deltaFactors (s := .pair s t) (t := t) t id (fun x => x.2)
      (fun _ _ _ h => h) (fun _ _ _ h => h.2)⟩
  have E : act M (cable f) = B := by
    funext y
    simp only [act,M,cable,grid,mul_assoc,gridScale,gridDelta]
    simpa only [mul_comm] using (gridDelta s (f y) A).trans (e y)
  rw [← E]
  exact (F.restrict _ _ (cableLive r) loc (by rw [E]; exact hb)).trans (cablePrice H r)

def columnShape (d : ℕ) (h : ℝ) :=
  Shape.pair (wireShape (-1,0) (1,0) d) (wireShape (0,-h) (0,h) 2)

theorem centreBound (H : BinaryWire F) {h : ℝ} (p : 0 < h)
    {d : ℕ} (hd : 0 < d) {B : Arr (columnShape d h)} (b : Active B) :
    F.val B ≤ 2 * Real.log d + 2 * h * Real.log 2 := by
  let o : Site := (0,0)
  have R := Route.join
    (Route.join (.leg o (-1,0) d hd) (.leg o (1,0) d hd))
    (Route.join (.leg o (0,-h) 2 (by decide)) (.leg o (0,h) 2 (by decide)))
  have L := fromCentre H R o
    (fun _ _ e => Prod.ext (Prod.ext (e.1.1 rfl) (e.1.2 rfl))
      (Prod.ext (e.2.1 rfl) (e.2.2 rfl))) (fun x => B x) b (fun _ => rfl)
  norm_num [o,euclid,Real.sqrt_sq p.le] at L
  linarith

end
end AT14

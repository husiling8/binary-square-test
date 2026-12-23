import Tags

namespace AT14
noncomputable section
open scoped Classical

def width (m : ℕ) := 2*m-1

def sendX {m : ℕ} (i u : Fin m) : Fin (width m) := ⟨i.val+u.val,by unfold width; omega⟩
def sendY {m : ℕ} (j v : Fin m) : Fin (width m) := ⟨j.val+(m-1-v.val),by unfold width; omega⟩

def source (a b z : Site) (m : ℕ) (s : Shape) :=
  Shape.pair (wireShape a z (width m)) (.pair (wireShape b z (width m)) (.pair (wireShape a b m) s))

def target (a b z : Site) (m : ℕ) (s : Shape) :=
  Shape.pair (wireShape a b m) (.pair (.leg z m) (.pair (wireShape a b m) s))

variable {a b z : Site} {m : ℕ} {s : Shape}

def copyInput (a b z : Site) (T : Fin m → Arr s) : Arr (source a b z m s) :=
  outer (wire a z (width m)) (outer (wire b z (width m)) (tag a b T))

def extra (a b z : Site) (T : Fin m → Arr s) :
    Arr (.pair (.leg z m) (.pair (wireShape a b m) s)) :=
  fun y => if y.1 = y.2.1.1 then tag a b T y.2 else 0

def eA (i u : Fin m) : ℤ :=
  let x : ℤ := (sendX i u).val
  x^2 + 2*(i.val : ℤ)^2 - 4*i.val*x

def eB (j v : Fin m) : ℤ :=
  let y : ℤ := (sendY j v).val - ((m : ℤ)-1)
  y^2 + 2*(j.val : ℤ)^2 - 4*j.val*y

def eZ (m : ℕ) (x y : Fin (width m)) : ℤ :=
  2 * (x.val : ℤ) * ((y.val : ℤ) - ((m : ℤ)-1))

def accept (k : Fin m) (x y : Fin (width m)) : Prop :=
  x.val + y.val = 2*k.val + (m-1)

instance (k : Fin m) (x y : Fin (width m)) : Decidable (accept k x y) :=
  inferInstanceAs (Decidable (_ = _))

def costExp (u v : Fin m) : ℕ := (u.val-v.val)^2 + (v.val-u.val)^2

theorem exponentIdentity (i u v : Fin m) :
    eA i u + eB i v + eZ m (sendX i u) (sendY i v) = (costExp u v : ℤ) := by
  have e : ((i.val+(m-1-v.val) : ℕ) : ℤ) - ((m : ℤ)-1) = (i.val : ℤ)-v.val := by omega
  unfold eA eB eZ sendX sendY costExp
  dsimp only
  rw [e]
  rcases le_total u.val v.val with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]
    ring

def atA (t : ℚ) : Kernel (source a b z m s) (target a b z m s) :=
  fun y x => if x.1.1 = sendX y.2.2.1.1 y.1.1 ∧ x.2.2.1.1 = y.2.2.1.1 then
    t ^ eA y.2.2.1.1 y.1.1 else 0

def atB (t : ℚ) : Kernel (source a b z m s) (target a b z m s) :=
  fun y x => if x.2.1.1 = sendY y.2.2.1.2 y.1.2 ∧ x.2.2.1.2 = y.2.2.1.2 then
    t ^ eB y.2.2.1.2 y.1.2 else 0

def atZ (t : ℚ) : Kernel (source a b z m s) (target a b z m s) :=
  fun y x => if accept y.2.1 x.1.2 x.2.1.2 then t ^ eZ m x.1.2 x.2.1.2 else 0

def copier (t : ℚ) : Kernel (source a b z m s) (target a b z m s) :=
  fun y x => atA t y x * (atB t y x * (atZ t y x * delta s y.2.2.2 x.2.2.2))

theorem copierLocal (a b z : Site) (m : ℕ) (s : Shape) :
    Factors (s := source a b z m s) (t := target a b z m s)
      (a::b::z::sites s) (fun i => copier (node i)) := by
  have ha (i : ℕ) : AtPort a (atA (a := a) (b := b) (z := z) (m := m) (s := s) (node i)) := by
    intro y y' x x' h g
    unfold atA
    rw [g.1.1 rfl,h.2.2.1.1 rfl,h.1.1 rfl,g.2.2.1.1 rfl]
  have hb (i : ℕ) : AtPort b (atB (a := a) (b := b) (z := z) (m := m) (s := s) (node i)) := by
    intro y y' x x' h g
    unfold atB
    rw [g.2.1.1 rfl,h.2.2.1.2 rfl,h.1.2 rfl,g.2.2.1.2 rfl]
  have hz (i : ℕ) : AtPort z (atZ (a := a) (b := b) (z := z) (m := m) (s := s) (node i)) := by
    intro y y' x x' h g
    unfold atZ
    rw [h.2.1 rfl,g.1.2 rfl,g.2.1.2 rfl]
  exact Factors.cons ha (Factors.cons hb (Factors.cons hz
    (deltaFactors (s := source a b z m s) (t := target a b z m s) s (fun y => y.2.2.2) (fun x => x.2.2.2)
      (fun _ _ _ h => h.2.2.2) (fun _ _ _ h => h.2.2.2))))

def copyPath (a b z : Site) (T : Fin m → Arr s) (t : ℚ) : Arr (target a b z m s) :=
  fun y => if y.2.2.1.1 = y.2.2.1.2 ∧
    accept y.2.1 (sendX y.2.2.1.1 y.1.1) (sendY y.2.2.1.2 y.1.2) then
      T y.2.2.1.1 y.2.2.2 * t ^ costExp y.1.1 y.1.2 else 0

end
end AT14

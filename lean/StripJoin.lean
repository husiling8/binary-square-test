import Gluing
namespace AT14
noncomputable section

/-- Site-by-site translation of a whole array, preserving the order of
    the labels and all dimensions. The map reads old indices from new. -/
inductive Shift (v : Site) : (s t : Shape) → (Ix t → Ix s) → Prop
  | leg (p q : Site) (d : ℕ) (e : q = p+v) :
      Shift v (.leg p d) (.leg q d) (fun x => x)
  | join {s t u w : Shape} {f : Ix t → Ix s} {g : Ix w → Ix u}
      (a : Shift v s t f) (b : Shift v u w g) :
      Shift v (.pair s u) (.pair t w) (fun x => (f x.1,g x.2))

def Translation (F : ArrayValue) : Prop :=
  ∀ (v : Site) (s t : Shape) (f : Ix t → Ix s), Shift v s t f →
    ∀ A : Arr s, F.val (s := t) (fun y => A (f y)) = F.val A

theorem fsumSwap {d : ℕ} (f : Fin d → Fin d → ℚ) :
    fsum d (fun i => fsum d (f i)) = fsum d (fun j => fsum d (fun i => f i j)) := by
  let s := Shape.leg (0,0) d
  let g : ℕ → Ix s → ℚ := fun j i => if h : j < d then f i ⟨j,h⟩ else 0
  change grid s (fun i => total d (fun j => g j i)) = _
  rw [gridTotal]
  apply totalExt
  intro j hj
  simp only [g,dif_pos hj]
  rfl

theorem sumAssoc {d : ℕ} (A : Fin d → ℚ) (B : Fin d → Fin d → ℚ) (C : Fin d → ℚ) :
    fsum d (fun j => fsum d (fun i => A i * B i j) * C j) =
    fsum d (fun i => A i * fsum d (fun j => B i j * C j)) := by
  let s := Shape.leg (0,0) d
  have L (j : Fin d) : fsum d (fun i => A i * B i j) * C j =
      fsum d (fun i => A i * B i j * C j) := (gridRight s _ _).symm
  have R (i : Fin d) : A i * fsum d (fun j => B i j * C j) =
      fsum d (fun j => A i * (B i j * C j)) := (gridScale s _ _).symm
  simp_rw [L,R,mul_assoc]
  exact fsumSwap _

def offset (n : ℕ) : Site := (2*((n : ℝ)+1),0)

def suffix (h : ℝ) (n : ℕ) : ℕ → Shape
  | 0 => side h (n+1)
  | m+1 => .pair (suffix h n m) (side h (n+1+(m+1)))

def unshift (h : ℝ) (n : ℕ) : (m : ℕ) → Ix (suffix h n m) → Ix (ports h m)
  | 0, v => v
  | m+1, v => (unshift h n m v.1,v.2)

theorem shiftPorts (h : ℝ) (n m : ℕ) :
    Shift (offset n) (ports h m) (suffix h n m) (unshift h n m) := by
  have step (i : ℕ) :
      Shift (offset n) (side h i) (side h (n+1+i)) (fun x => x) := by
    exact Shift.join
      (.leg (2*i,-h) (2*((n+1+i : ℕ) : ℝ),-h) 2 (by ext <;> simp [offset]; ring))
      (.leg (2*i,h) (2*((n+1+i : ℕ) : ℝ),h) 2 (by ext <;> simp [offset]; ring))
  induction m with
  | zero => exact step 0
  | succ m ih => exact Shift.join ih (step (m+1))

def prefixIx (h : ℝ) (n : ℕ) : (m : ℕ) → Ix (ports h (n+1+m)) → Ix (ports h n)
  | 0, x => x.1
  | m+1, x => prefixIx h n m x.1

def suffixIx (h : ℝ) (n : ℕ) : (m : ℕ) → Ix (ports h (n+1+m)) → Ix (suffix h n m)
  | 0, x => x.2
  | m+1, x => (suffixIx h n m x.1,x.2)

theorem cutRespects (h : ℝ) (n m : ℕ) :
    respects (prefixIx h n m) ∧ respects (suffixIx h n m) := by
  induction m with
  | zero => exact ⟨fun _ _ _ g => g.1,fun _ _ _ g => g.2⟩
  | succ m ih => exact ⟨fun p _ _ g => ih.1 p _ _ g.1,
      fun p _ _ g => ⟨ih.2 p _ _ g.1,g.2⟩⟩

variable {d : ℕ}

theorem splitEntries (C : Column d) (h : ℝ) (n m : ℕ) (v : Ix (ports h (n+1+m)))
    (i j : Fin d) :
    entries C h (n+1+m) v i j =
    fsum d (fun l => entries C h n (prefixIx h n m v) i l *
      entries C h m (unshift h n m (suffixIx h n m v)) l j) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    change entries C h ((n+1+m)+1) v i j = _
    rw [entries]
    simp only [ih,prefixIx,suffixIx,unshift]
    exact sumAssoc (fun l => entries C h n (prefixIx h n m v.1) i l) (fun k l => entries C h m (unshift h n m (suffixIx h n m v.1)) k l)
      (fun l => C l j v.2.1 v.2.2)

theorem joinExpenses {F : ArrayValue} (Z : ZeroRule F) (V : Translation F)
    (C : Column d) (h : ℝ) (n m : ℕ) :
    expenses F C h (n+1+(m+1)) ≤ expenses F C h (n+1) + expenses F C h (m+1) := by
  let T := Rail (2*n+1,0) (2*((n+1+m : ℕ) : ℝ)+1,0) d (suffix h n m)
  let f : Ix T → Ix (layout d h m) := fun x => ((x.1.1,x.1.2),unshift h n m x.2)
  have t : Shift (offset n) (layout d h m) T f := by
    exact Shift.join (Shift.join
      (.leg (-1,0) (2*n+1,0) d (by ext <;> simp [offset]; ring))
      (.leg (2*m+1,0) (2*((n+1+m : ℕ) : ℝ)+1,0) d (by ext <;> simp [offset]; ring)))
      (shiftPorts h n m)
  let B : Arr T := fun x => strip C h m (f x)
  have e : F.val B = F.val (strip C h m) := V _ _ _ _ t _
  have g := seamPrice Z (strip C h n) B (cutRespects h n m).1 (cutRespects h n m).2
  rw [e] at g
  have S : act (seam (prefixIx h n m) (suffixIx h n m)) (outer (strip C h n) B) =
      strip C h (n+1+m) := by
    funext y
    rw [seamSum]
    exact (splitEntries C h n m y.2 y.1.1 y.1.2).symm
  rw [S] at g
  exact g

theorem lengthSubadditive {F : ArrayValue} (Z : ZeroRule F) (V : Translation F)
    (C : Column d) (h : ℝ) : Subadditive (expenses F C h) := by
  intro n m
  cases n with
  | zero => simp [expenses]
  | succ n =>
    cases m with
    | zero => simp [expenses]
    | succ m => exact joinExpenses Z V C h n m

theorem actualCost {F : ArrayValue} (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (C : Column d) (hd : 0 < d) : FiniteCost (expenses F C) :=
  expensesRegular Z H C hd (fun h _ => lengthSubadditive Z V C h)

end
end AT14

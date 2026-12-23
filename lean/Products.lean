import StackFinish
namespace AT14
noncomputable section

def powShape (s : Shape) : ℕ → Shape
  | 0 => wireShape (0,0) (0,0) 1
  | n+1 => .pair s (powShape s n)

variable {s t : Shape}
def powArr (A : Arr s) : (n : ℕ) → Arr (powShape s n)
  | 0 => wire (0,0) (0,0) 1
  | n+1 => outer A (powArr A n)

def copyAt (s : Shape) : (n : ℕ) → Ix (powShape s n) → Fin n → Ix s
  | 0, _ => Fin.elim0
  | n+1, x => Fin.cases x.1 (copyAt s n x.2)

def tupleIx (s : Shape) : (n : ℕ) → (Fin n → Ix s) → Ix (powShape s n)
  | 0, _ => ((0 : Fin 1),(0 : Fin 1))
  | n+1, f => (f 0,tupleIx s n (fun i => f i.succ))

theorem copyTuple (n : ℕ) (f : Fin n → Ix s) (i : Fin n) :
    copyAt s n (tupleIx s n f) i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih _ i

theorem tupleAgrees (p : Site) (s : Shape) (n : ℕ) (x y : Ix (powShape s n)) :
    agrees p (powShape s n) x y ↔ ∀ i, agrees p s (copyAt s n x i) (copyAt s n y i) := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i, fun _ =>
      ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _,fun _ => Subsingleton.elim (α := Fin 1) _ _⟩⟩
  | succ n ih =>
    constructor
    · intro h i
      cases i using Fin.cases with
      | zero => exact h.1
      | succ i => exact (ih _ _).mp h.2 i
    · intro h
      exact ⟨h 0,(ih _ _).mpr (fun i => h i.succ)⟩

theorem powEntry (A : Arr s) (n : ℕ) (x : Ix (powShape s n)) :
    powArr A n x = ∏ i, A (copyAt s n x i) := by
  induction n with
  | zero =>
    have e : (x.2 : Fin 1) = x.1 := Subsingleton.elim (α := Fin 1) _ _
    simp [powArr,wire,e]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact congrArg (A x.1 * ·) (ih x.2)

theorem powActive {A : Arr s} (h : Active A) (n : ℕ) : Active (powArr A n) := by
  induction n with
  | zero => exact activeWire _ _ (by decide : 0 < 1)
  | succ n ih => exact activeOuter h ih

theorem powPrice {F : ArrayValue} (H : BinaryWire F) {A : Arr s} (h : Active A) (n : ℕ) :
    F.val (powArr A n) = (n : ℝ) * F.val A := by
  induction n with
  | zero => simp [powArr,linePrice H _ _ (by decide : 0 < 1)]
  | succ n ih =>
    rw [powArr,F.add _ _ h (powActive h _),ih]
    push_cast
    ring

theorem gridProduct (A : Arr s) (n : ℕ) (K : Fin n → Arr s) :
    grid (powShape s n) (fun x => (∏ i, K i (copyAt s n x i)) * powArr A n x) =
      ∏ i, grid s (fun x => K i x * A x) := by
  induction n with
  | zero => simp [powShape,powArr,wireShape,grid,fsumUniv,wire]
  | succ n ih =>
    change grid (.pair s (powShape s n)) _ = _
    rw [Fin.prod_univ_succ,grid]
    simp only [Fin.prod_univ_succ (n := n),copyAt,Fin.cases_zero,Fin.cases_succ,powArr,outer]
    simp_rw [mul_mul_mul_comm (K 0 _) _ (A _) _,gridScale,gridRight]
    rw [ih (fun i => K i.succ)]

theorem localProduct {I : Type} (d : Finset I) (K : I → Kernel s t)
    (L : ∀ i, LocalMap (K i)) : LocalMap (fun y x => ∏ i ∈ d, K i y x) := by
  classical
  induction d using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨[],Factors.nil⟩
  | @insert i d h ih =>
    simp only [Finset.prod_insert h]
    exact localMul (L i) ih

end
end AT14

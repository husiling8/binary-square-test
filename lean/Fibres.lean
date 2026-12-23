import StackFinish
namespace AT14
noncomputable section

open scoped Classical

def Leaf : Shape → Type
  | .leg _ _ => Unit
  | .pair s t => Leaf s ⊕ Leaf t

instance leavesFinite : (s : Shape) → Fintype (Leaf s)
  | .leg _ _ => inferInstanceAs (Fintype Unit)
  | .pair s t =>
    letI := leavesFinite s
    letI := leavesFinite t
    inferInstanceAs (Fintype (Leaf s ⊕ Leaf t))

def location : (s : Shape) → Leaf s → Site
  | .leg p _, _ => p
  | .pair s t, i => Sum.elim (location s) (location t) i

def dimAt : (s : Shape) → Leaf s → ℕ
  | .leg _ n, _ => n
  | .pair s t, i => Sum.elim (dimAt s) (dimAt t) i

abbrev Letters (s : Shape) (i : Leaf s) := Fin (dimAt s i)

def coords : (s : Shape) → Ix s → (i : Leaf s) → Letters s i
  | .leg _ _, x, _ => x
  | .pair s _, x, .inl i => coords s x.1 i
  | .pair _ t, x, .inr i => coords t x.2 i

def assemble : (s : Shape) → ((i : Leaf s) → Letters s i) → Ix s
  | .leg _ _, f => f ()
  | .pair s t, f => (assemble s (fun i => f (.inl i)),assemble t (fun i => f (.inr i)))

theorem coordsIso (s : Shape) : Function.Bijective (coords s) := by
  have L (x : Ix s) : assemble s (coords s x) = x := by
    induction s with
    | leg => rfl
    | pair s t l r =>
      change (assemble s (coords s x.1),assemble t (coords t x.2)) = _
      rw [l,r]; rfl
  have R (f : (i : Leaf s) → Letters s i) : coords s (assemble s f) = f := by
    clear L
    induction s with
    | leg => funext i; cases i; rfl
    | pair s t l r =>
      funext i
      cases i with
      | inl i => exact congrFun (l (fun a => f (.inl a))) i
      | inr i => exact congrFun (r (fun a => f (.inr a))) i
  exact ⟨Function.LeftInverse.injective L,Function.RightInverse.surjective R⟩

theorem coordsAgree (s : Shape) (p : Site) (x y : Ix s)
    (e : ∀ i, location s i = p → coords s x i = coords s y i) : agrees p s x y := by
  induction s with
  | leg => exact fun h => e () h.symm
  | pair s t l r => exact ⟨l _ _ (fun i => e (.inl i)),r _ _ (fun i => e (.inr i))⟩

variable {I : Type} {s t : Shape}
abbrev Fibre (s : Shape) (f : Leaf s → I) (i : I) :=
  (u : {u // f u = i}) → Letters s u.val

def bundleIx (s : Shape) (f : Leaf s → I) : Ix s ≃ ((i : I) → Fibre s f i) where
  toFun x _ u := coords s x u.val
  invFun y := (Equiv.ofBijective _ (coordsIso s)).symm (fun u => y (f u) ⟨u,rfl⟩)
  left_inv x := (Equiv.ofBijective _ (coordsIso s)).symm_apply_apply x
  right_inv y := by
    funext i u
    obtain ⟨a,rfl⟩ := u
    exact congrFun ((Equiv.ofBijective _ (coordsIso s)).apply_symm_apply
      (fun u => y (f u) ⟨u,rfl⟩)) a

theorem emptyFibre (f : Leaf s → I) (i : I) (h : ∀ u, f u ≠ i) :
    Nonempty (Unique (Fibre s f i)) := by
  letI : IsEmpty {u // f u = i} := ⟨fun x => h x.val x.property⟩
  exact ⟨inferInstance⟩

def splitFibre (s t : Shape) (f : Leaf s → I) (g : Leaf t → I) (i : I) :
    Fibre (.pair s t) (Sum.elim f g) i ≃ (Fibre s f i × Fibre t g i) where
  toFun x := (fun u => x ⟨.inl u.val,u.property⟩,fun u => x ⟨.inr u.val,u.property⟩)
  invFun y u := by
    obtain ⟨a,h⟩ := u
    cases a with
    | inl a => exact y.1 ⟨a,h⟩
    | inr a => exact y.2 ⟨a,h⟩
  left_inv x := by funext u; obtain ⟨a,h⟩ := u; cases a <;> rfl
  right_inv y := rfl

theorem splitCoords (s t : Shape) (f : Leaf s → I) (g : Leaf t → I)
    (x : Ix (.pair s t)) (i : I) :
    splitFibre s t f g i (bundleIx (.pair s t) (Sum.elim f g) x i) =
    (bundleIx s f x.1 i,bundleIx t g x.2 i) := rfl

end
end AT14

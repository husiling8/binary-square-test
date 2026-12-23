import FourClasses
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

def collectIx (E : I → Type) (f : I → J) : family E ≃ family (pushed E f) where
  toFun x _ u := x u.val
  invFun y i := y (f i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by funext j u; obtain ⟨a,rfl⟩ := u; rfl

def collapsePair (E D : I → Type) (f : I → J) (j : J) :
    pushed (fun i => E i × D i) f j ≃ (pushed E f j × pushed D f j) where
  toFun x := (fun u => (x u).1,fun u => (x u).2)
  invFun y u := (y.1 u,y.2 u)
  left_inv _ := rfl
  right_inv _ := rfl

def collapseTwice {K : Type} (E : I → Type) (f : I → J) (g : J → K) (k : K) :
    pushed (pushed E f) g k ≃ pushed E (g ∘ f) k where
  toFun x u := x ⟨f u.val,u.property⟩ ⟨u.val,rfl⟩
  invFun y v u := y ⟨u.val,by change g (f u.val) = k; rw [u.property,v.property]⟩
  left_inv x := by
    funext v u
    obtain ⟨j,h⟩ := v
    obtain ⟨a,e⟩ := u
    change f a = j at e
    subst j
    rfl
  right_inv _ := rfl

theorem groupSites [Fintype I] (p : I → Site) :
    ∃ (P : Finset Site) (f : I → P), Function.Surjective f ∧
      (Subtype.val : P → Site) ∘ f = p := by
  let P := Finset.univ.image p
  let f : I → P := fun i => ⟨p i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  refine ⟨P,f,?_,rfl⟩
  intro j
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp j.property
  exact ⟨i,Subtype.ext e⟩

variable [Fintype I] [Fintype J] {E D : I → Type}
def collectMatrix (f : I → J) (M : ∀ i, D i → E i → ℚ) :
    ∀ j, pushed D f j → pushed E f j → ℚ :=
  fun _ y x => ∏ u, M u.val (y u) (x u)

theorem collectAction [∀ i, Fintype (E i)] (f : I → J) (M : ∀ i, D i → E i → ℚ)
    (A : family E → ℚ) :
    matrixAction (collectMatrix f M) (pushEntries f A) = pushEntries f (matrixAction M A) := by
  funext y
  unfold pushEntries matrixAction
  rw [← Equiv.sum_comp (collectIx E f)]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (· * A x)
  let a := fun i => M i (y (f i) ⟨i,rfl⟩) (x i)
  rw [← Finset.prod_fiberwise Finset.univ f a]
  apply Finset.prod_congr rfl
  intro j _
  unfold collectMatrix
  apply Finset.prod_bij (fun u _ => u.val)
  · exact fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun i hi => ⟨⟨i,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,rfl⟩
  · intro u _
    obtain ⟨i,rfl⟩ := u
    rfl

theorem collectBinary (f : I → J) (hf : Function.Surjective f) :
    ∃ M : ∀ j, Fin 2 → pushed (fun _ => Fin 2) f j → ℚ,
      matrixAction M (pushEntries f (labelTensor I 2)) = labelTensor J 2 := by
  let M : ∀ j, Fin 2 → pushed (fun _ => Fin 2) f j → ℚ :=
    fun _ i x => if x = (fun _ => i) then 1 else 0
  refine ⟨M,?_⟩
  funext y
  let z : family (pushed (fun _ => Fin 2) f) := fun j _ => y j
  unfold matrixAction
  rw [Finset.sum_eq_single z]
  · have eq : (∀ i k, y (f i) = y (f k)) ↔ (∀ i k, y i = y k) := by
      constructor
      · intro h j l
        obtain ⟨a,rfl⟩ := hf j
        obtain ⟨b,rfl⟩ := hf l
        exact h a b
      · exact fun h _ _ => h _ _
    simp [M,z,pushEntries,labelTensor,eq]
  · intro x _ hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show M i (y i) (x i) = 0 from if_neg hi),
      zero_mul]
  · simp

end
end AT14

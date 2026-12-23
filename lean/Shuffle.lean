import Products
import Words
namespace AT14
noncomputable section

abbrev mixedShape (a b : Site) (s : Shape) (m n k l : ℕ) :=
  Shape.pair (powShape (Rail a b m s) k) (powShape (Rail a b n s) l)
variable {a b : Site} {s : Shape} {m n d k l N M : ℕ}

def leftSlot (y : Ix (mixedShape a b s m n k l)) : Slots k l → Slots m n
  | .inl i => .inl (copyAt (Rail a b m s) k y.1 i).1.1
  | .inr i => .inr (copyAt (Rail a b n s) l y.2 i).1.1

def rightSlot (y : Ix (mixedShape a b s m n k l)) : Slots k l → Slots m n
  | .inl i => .inl (copyAt (Rail a b m s) k y.1 i).1.2
  | .inr i => .inr (copyAt (Rail a b n s) l y.2 i).1.2

def vertSlot (y : Ix (mixedShape a b s m n k l)) : Slots k l → Ix s
  | .inl i => (copyAt (Rail a b m s) k y.1 i).2
  | .inr i => (copyAt (Rail a b n s) l y.2 i).2

theorem slotsLocal (p : Site) (x y : Ix (mixedShape a b s m n k l))
    (h : agrees p (mixedShape a b s m n k l) x y) (u : Slots k l) :
    (p = a → leftSlot x u = leftSlot y u) ∧
    (p = b → rightSlot x u = rightSlot y u) ∧ agrees p s (vertSlot x u) (vertSlot y u) := by
  cases u with
  | inl i =>
    have H := (tupleAgrees p (Rail a b m s) k _ _).mp h.1 i
    exact ⟨fun e => congrArg Sum.inl (H.1.1 e),fun e => congrArg Sum.inl (H.1.2 e),H.2⟩
  | inr i =>
    have H := (tupleAgrees p (Rail a b n s) l _ _).mp h.2 i
    exact ⟨fun e => congrArg Sum.inr (H.1.1 e),fun e => congrArg Sum.inr (H.1.2 e),H.2⟩

theorem offSites (p : Site) (s : Shape) (hp : p ∉ sites s) (x y : Ix s) : agrees p s x y := by
  induction s with
  | leg q n => exact fun e => False.elim (hp (by simp [sites,e]))
  | pair u v L R =>
    simp only [sites,List.mem_append,not_or] at hp
    exact ⟨L hp.1 _ _, R hp.2 _ _⟩

def shuffle (σ : Slots k l → Slots k l) (y : Ix (mixedShape a b s m n k l)) :
    Ix (mixedShape a b s m n k l) :=
  (tupleIx (Rail a b m s) k (fun i =>
    ((copyAt (Rail a b m s) k y.1 i).1, vertSlot y (σ (.inl i)))),
   tupleIx (Rail a b n s) l (fun i =>
    ((copyAt (Rail a b n s) l y.2 i).1, vertSlot y (σ (.inr i)))))

theorem shuffleLocal (P : Fin M → Slots k l → Slots k l)
    (p : Site) (i j : Fin M) (x y : Ix (mixedShape a b s m n k l))
    (e : p ∈ sites s → i = j) (h : agrees p (mixedShape a b s m n k l) x y) :
    agrees p (mixedShape a b s m n k l) (shuffle (P i) x) (shuffle (P j) y) := by
  by_cases hp : p ∈ sites s
  · have ij := e hp
    subst j
    constructor
    · apply (tupleAgrees p (Rail a b m s) k _ _).mpr
      intro u
      simp only [shuffle,copyTuple]
      exact ⟨((tupleAgrees p _ _ _ _).mp h.1 u).1,(slotsLocal p x y h _).2.2⟩
    · apply (tupleAgrees p (Rail a b n s) l _ _).mpr
      intro u
      simp only [shuffle,copyTuple]
      exact ⟨((tupleAgrees p _ _ _ _).mp h.2 u).1,(slotsLocal p x y h _).2.2⟩
  · constructor
    · apply (tupleAgrees p (Rail a b m s) k _ _).mpr
      intro u
      simp only [shuffle,copyTuple]
      exact ⟨((tupleAgrees p _ _ _ _).mp h.1 u).1,offSites p s hp _ _⟩
    · apply (tupleAgrees p (Rail a b n s) l _ _).mpr
      intro u
      simp only [shuffle,copyTuple]
      exact ⟨((tupleAgrees p _ _ _ _).mp h.2 u).1,offSites p s hp _ _⟩

theorem shuffleSlots (σ : Slots k l → Slots k l) (y : Ix (mixedShape a b s m n k l)) :
    leftSlot (shuffle σ y) = leftSlot y ∧ rightSlot (shuffle σ y) = rightSlot y ∧
    vertSlot (shuffle σ y) = fun u => vertSlot y (σ u) := by
  refine ⟨?_,?_,?_⟩ <;> funext u <;> cases u <;>
    simp only [leftSlot,rightSlot,vertSlot,shuffle,copyTuple]

end
end AT14

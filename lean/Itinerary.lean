import ChannelCost
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

structure Segment where
  x : Site
  y : Site
  z : Site
  pos : 0 < euclid x z
  left : euclid x y = euclid x z / 2
  right : euclid y z = euclid x z / 2
def Segment.pt (p : Segment) (j : ℕ) := if j = 0 then p.x else if j = 1 then p.y else p.z

def Walk : List Segment → {X : Type} → (ℕ → Frame X) → Prop
  | [], X, C => ∀ j, SameView (C j) (C 0) (Equiv.refl X)
  | p :: ps, X, C => ∃ (I Y : Type) (_ : Fintype I) (D : ℕ → Frame Y) (e : X ≃ I × Y),
      Walk ps D ∧ ∀ j, SameView (C j) (pin (p.pt j) I ⊠ₐ D j) e

variable {ps qs : List Segment} {C : ℕ → Frame X} {D : ℕ → Frame Y}
theorem walkAlong (h : Walk ps C) (e : Y ≃ X) (g : ∀ j, SameView (D j) (C j) e) :
    Walk ps D := by
  cases ps with
  | nil =>
    rw [Walk] at h ⊢
    intro j p x y
    exact ((g j p x y).trans (h j p _ _)).trans (g 0 p x y).symm
  | cons p ps =>
    rw [Walk] at h ⊢
    obtain ⟨I,Z,f,U,r,k,d⟩ := h
    exact ⟨I,Z,f,U,e.trans r,k,fun j q x y => (g j q x y).trans (d j q _ _)⟩

theorem walkStatic (h : Walk ps C) (S : Frame Y) :
    Walk ps (fun j => S ⊠ₐ C j) := by
  induction ps generalizing X with
  | nil =>
    rw [Walk] at h ⊢
    intro j p x y
    exact and_congr Iff.rfl (h j p _ _)
  | cons p ps ih =>
    rw [Walk] at h ⊢
    obtain ⟨I,Z,f,U,r,k,d⟩ := h
    refine ⟨I,Y × Z,f,_,(Equiv.prodCongr (Equiv.refl Y) r).trans
      ((Equiv.prodAssoc Y I Z).symm.trans
        ((Equiv.prodCongr (Equiv.prodComm Y I) (Equiv.refl Z)).trans (Equiv.prodAssoc I Y Z))),
        ih k,?_⟩
    intro j q x y
    simp [pairMatch,d j q,and_left_comm]

theorem walkFlip (h : Walk ps (fun j => C j ⊠ₐ D j)) :
    Walk ps (fun j => D j ⊠ₐ C j) := by
  apply walkAlong h (Equiv.prodComm Y X)
  intro j q x y
  exact and_comm

theorem walkAppend (h : Walk ps C) (k : Walk qs D) :
    Walk (ps ++ qs) (fun j => C j ⊠ₐ D j) := by
  induction ps generalizing X with
  | nil =>
    rw [Walk] at h
    apply walkAlong (walkStatic k (C 0)) (Equiv.refl _)
    intro j q x y
    exact and_congr (h j q _ _) Iff.rfl
  | cons p ps ih =>
    rw [Walk] at h
    rw [List.cons_append,Walk]
    obtain ⟨I,Z,f,U,r,m,d⟩ := h
    refine ⟨I,Z × Y,f,_,(Equiv.prodCongr r (Equiv.refl Y)).trans (Equiv.prodAssoc I Z Y),ih m,?_⟩
    intro j q x y
    simp [pairMatch,d j q,and_assoc]

theorem walkDouble (h : Walk ps C) : Walk ps (fun j => C j ⊠ₐ C j) := by
  induction ps generalizing X with
  | nil =>
    rw [Walk] at h ⊢
    intro j q x y
    exact and_congr (h j q _ _) (h j q _ _)
  | cons p ps ih =>
    rw [Walk] at h ⊢
    obtain ⟨I,Z,f,U,r,m,d⟩ := h
    refine ⟨I × I,Z × Z,inferInstance,_,(Equiv.prodCongr r r).trans
      (Equiv.prodProdProdComm I Z I Z),ih m,?_⟩
    intro j q x y
    simp [pairMatch,d j q,pinMatch,Prod.mk.injEq]
    tauto

theorem walkSingle (p : Segment) (X : Type) [Fintype X] :
    Walk [p] (fun j => pin (p.pt j) X) := by
  rw [Walk]
  refine ⟨X,Unit,inferInstance,fun _ => pin (0,0) Unit,
    ⟨fun x => (x,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩,?_,?_⟩
  · rw [Walk]; intro j q x y; rfl
  · intro j q x y; simp [pairMatch,pinMatch]


end
end AT14

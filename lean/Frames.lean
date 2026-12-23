import EtoSites
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

structure Frame (X : Type) where
  sh : Shape
  read : Ix sh ≃ X

def Frame.pair (C : Frame X) (D : Frame Y) : Frame (X × Y) :=
  ⟨.pair C.sh D.sh,Equiv.prodCongr C.read D.read⟩
infixr:62 " ⊠ₐ " => Frame.pair

def pin (p : Site) (X : Type) [Fintype X] : Frame X :=
  ⟨.leg p (Fintype.card X),(Fintype.equivFin X).symm⟩

def Frame.array (C : Frame X) (A : X → ℚ) : Arr C.sh := fun i => A (C.read i)
def cost (F : ArrayValue) (C : Frame X) (A : X → ℚ) := F.val (C.array A)
def matchAt (C : Frame X) (p : Site) (x y : X) :=
  agrees p C.sh (C.read.symm x) (C.read.symm y)

theorem pairMatch (C : Frame X) (D : Frame Y) (p : Site) (x y : X × Y) :
    matchAt (C ⊠ₐ D) p x y ↔ matchAt C p x.1 y.1 ∧ matchAt D p x.2 y.2 := Iff.rfl

theorem pinMatch [Fintype X] (q p : Site) (x y : X) :
    matchAt (pin q X) p x y ↔ (p = q → x = y) := by
  change (p = q → Fintype.equivFin X x = Fintype.equivFin X y) ↔ _
  simp

theorem frameLive (C : Frame X) {A : X → ℚ} (h : NonzeroEntries A) : Active (C.array A) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨C.read.symm x,by simpa [Frame.array] using hx⟩

theorem nzCost (O : ZeroRule F) (C : Frame X) (A : X → ℚ) : 0 ≤ cost F C A :=
  arrayNonneg O _

theorem deadCost (O : ZeroRule F) (C : Frame X) {A : X → ℚ} (h : ¬NonzeroEntries A) :
    cost F C A = 0 := by
  apply inactiveValue O
  rintro ⟨x,hx⟩
  exact h ⟨_,hx⟩

theorem pairCost (F : ArrayValue) (C : Frame X) (D : Frame Y) {A : X → ℚ} {B : Y → ℚ}
    (a : NonzeroEntries A) (b : NonzeroEntries B) :
    cost F (C ⊠ₐ D) (fun z => A z.1 * B z.2) = cost F C A + cost F D B :=
  F.add _ _ (frameLive C a) (frameLive D b)

theorem readCost (O : ZeroRule F) (C : Frame X) (D : Frame Y) (A : X → ℚ) (f : Y → X)
    (h : ∀ p x y, matchAt D p x y → matchAt C p (f x) (f y)) :
    cost F D (fun y => A (f y)) ≤ cost F C A := by
  by_cases b : NonzeroEntries (fun y => A (f y))
  · have a : NonzeroEntries A := ⟨f b.choose,b.choose_spec⟩
    apply localRead F (frameLive C a) (frameLive D b) (fun i => C.read.symm (f (D.read i)))
    · intro p i j e
      exact h p _ _ (by simpa [matchAt] using e)
    · intro i
      simp [Frame.array]
  · rw [deadCost O D b]
    exact nzCost O _ _

def SameView (C : Frame X) (D : Frame Y) (e : X ≃ Y) :=
  ∀ p x y, matchAt C p x y ↔ matchAt D p (e x) (e y)

theorem sameCost (O : ZeroRule F) {C : Frame X} {D : Frame Y} {e : X ≃ Y}
    (h : SameView C D e) (A : X → ℚ) :
    cost F C A = cost F D (fun y => A (e.symm y)) := by
  apply le_antisymm _ (readCost O C D A e.symm (by
    intro p x y k; rw [h]; simpa using k))
  simpa using readCost O D C (fun y => A (e.symm y)) e (fun p x y => (h p x y).mp)

def twin (p q : Site) (X : Type) [Fintype X] : Frame (X × X) :=
  pin p X ⊠ₐ pin q X

def unitPair (X : Type) (x : X × X) : ℚ := if x.1 = x.2 then 1 else 0
theorem unitNZ (X : Type) [Nonempty X] : NonzeroEntries (unitPair X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨(x,x),by simp [unitPair]⟩

theorem twinCost (H : BinaryWire F) (p q : Site) (X : Type) [Fintype X] [Nonempty X] :
    cost F (twin p q X) (unitPair X) = euclid p q * Real.log (Fintype.card X) := by
  have e : (twin p q X).array (unitPair X) = wire p q (Fintype.card X) := by
    funext i
    change (if (Fintype.equivFin X).symm i.1 = (Fintype.equivFin X).symm i.2 then (1:ℚ) else 0) = _
    obtain ⟨i,j⟩ := i
    rw [wireEq]
    simp
  unfold cost
  rw [e,linePrice H p q Fintype.card_pos]

end
end AT14

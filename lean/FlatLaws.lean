import SquareTest
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

def labelTensor (I : Type) (n : ℕ) (x : I → Fin n) : ℚ :=
  if ∀ i j, x i = x j then 1 else 0

abbrev family (E : I → Type) := (i : I) → E i
abbrev pushed (E : I → Type) (f : I → J) (j : J) :=
  (i : {i // f i = j}) → E i.val
def pushEntries {E : I → Type} (f : I → J) (A : family E → ℚ)
    (x : family (pushed E f)) := A (fun i => x (f i) ⟨i,rfl⟩)

def posConstant (p : I → Site) := ∀ i j, p i = p j

/-- Coordinate rules on nonzero entries. Empty bases are harmless as no
    tensor with such a leg has a nonzero entry. -/
structure NZRules (Q : BasisValue) : Prop where
  mono : ∀ {I : Type} [Fintype I] (p : I → Site) {E D : I → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)] (M : ∀ i, D i → E i → ℚ)
    (A : family E → ℚ), NonzeroEntries A → NonzeroEntries (matrixAction M A) →
    Q p D (matrixAction M A) ≤ Q p E A
  mul : ∀ {I : Type} [Fintype I] (p : I → Site) {E D : I → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)] (A : family E → ℚ) (B : family D → ℚ),
    NonzeroEntries A → NonzeroEntries B →
    Q p (fun i => E i × D i) (legProduct A B) = Q p E A + Q p D B
  push : ∀ {I J : Type} [Fintype I] [Fintype J] (p : J → Site) (f : I → J)
    {E : I → Type} [∀ i, Fintype (E i)] (A : family E → ℚ), NonzeroEntries A →
    Q p (pushed E f) (pushEntries f A) = Q (p ∘ f) E A

def SumLaw (Q : BasisValue) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Site) {E : I → Type} [∀ i, Fintype (E i)]
    (A B : family E → ℚ), NonzeroEntries A → NonzeroEntries B → NonzeroEntries (A+B) →
    Q p E (A+B) ≤ max (Q p E A) (Q p E B) + Q p (fun _ => Fin 2) (labelTensor I 2)

def ConstLaw (Q : BasisValue) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Site), posConstant p →
    ∀ {E : I → Type} [∀ i, Fintype (E i)] (A : family E → ℚ), NonzeroEntries A → Q p E A = 0

def WireLaw (Q : BasisValue) : Prop :=
  ∀ p q, plain Q (wire p q 2) = euclid p q * Real.log 2

def AllZero (Q : BasisValue) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Site) (E : I → Type) [∀ i, Fintype (E i)],
    Q p E (fun _ => 0) = 0

def HomogeneousPrice (Q : BasisValue) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Site) {E : I → Type} [∀ i, Fintype (E i)]
    (A : family E → ℚ), NonzeroEntries A → ∀ r : ℝ, 0 < r →
      Q (fun i => (r*(p i).1,r*(p i).2)) E A = r * Q p E A

/-- Eto 3.1 on rational coefficient arrays, with the wire normalization
    multiplied through by log 2. At constant placements zero is covered separately. -/
structure EtoFlat (Q : BasisValue)  : Prop extends NZRules Q where
  zero : AllZero Q
  add : SumLaw Q
  constant : ConstLaw Q
  wirePrice : WireLaw Q

def GAlp (Q : BasisValue) : Prop := EtoFlat Q ∧ HomogeneousPrice Q

theorem groupFormula {I : Type} (f : Leaf s → I) (A : Arr s) :
    pushEntries f (rebase A (Equiv.ofBijective _ (coordsIso s))) =
      rebase A (bundleIx s f) := by
  funext x
  rfl

theorem etoRules (P : EtoFlat Q) : PreflatRules Q where
  zero := fun s => P.zero (location s) (Letters s)
  wireLaw := P.wirePrice
  mono := P.mono
  product := P.mul
  group := by
    intro s I _ p f e A
    have L : p ∘ f = location s := funext e
    by_cases h : Active A
    · have H := P.push p f _ (rebaseNZ h (Equiv.ofBijective _ (coordsIso s)))
      rw [L,groupFormula] at H
      exact H
    · have E : A = fun _ => 0 := funext fun x => by by_contra k; exact h ⟨x,k⟩
      subst A
      exact (P.zero p (Fibre s f)).trans (P.zero (location s) (Letters s)).symm

end
end AT14

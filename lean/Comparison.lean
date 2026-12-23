import Orbit
import Symmetry
import Window

/-! AT14, §6. Explicit analytic interface. The strip laws below
    are explicit hypotheses throughout. -/
namespace AT14

def invertibleRow (R : Row) : Prop := ∃ B, B*R = 1 ∧ R*B = 1

structure Prices where
  row : Row → ℝ
  sym : (j : ℕ) → (Coeff j → Coeff j) → ℝ
  total : (j : ℕ) → (Legs j → Legs j) → ℝ

def piled (r : ℕ → Row) (j : ℕ) := stackRow (r j) (symAct r j)

/-- Only the specializations needed in §6. All operators below are
    constructed from actual blocks, not arbitrary nonlinear bijections. -/
structure StripLaws (p : Prices) : Prop where
  base : p.sym 0 id = 1
  cap : ∀ R, invertibleRow R → p.row R ≤ 2
  nonneg : ∀ r j, Function.Bijective (symAct r j) → 0 ≤ p.sym j (symAct r j)
  subquot : ∀ r j,
    Function.Injective (@emb (j+1)) → Function.Surjective (@kappa j) →
    (∀ z : Legs (j+1), kappa z = 0 ↔ ∃ x, emb x = z) →
    Function.Bijective (symAct r (j+2)) → Function.Bijective (symAct r j) →
    Function.Bijective (piled r (j+1)) →
    Restricts r (j+1) →
    (∀ z, kappa (piled r (j+1) z) = symAct r j (kappa z)) →
    p.sym (j+2) (symAct r (j+2)) + p.sym j (symAct r j) ≤ p.total (j+1) (piled r (j+1))
  stack : ∀ r j, invertibleRow (r j) → Function.Bijective (symAct r j) →
    p.total j (piled r j) ≤ p.row (r j) * p.sym j (symAct r j)

theorem makeWindow {p : Prices} (S : StripLaws p) (m n : ℕ) (r : ℕ → Row)
    (hr : ∀ i ≤ m+n, invertibleRow (r i))
    (hc : ∀ i < m+n, contract (r (i+1)) (r i) = formJ) :
    Window m n (p.row (r m)) (fun j => p.sym j (symAct r j))
      (fun j => p.row (r j)) (fun j => p.total j (piled r j)) := by
  have bij (j : ℕ) (hj : j ≤ m+n+1) : Function.Bijective (symAct r j) :=
    symBijective r j (fun i hi => hr i (by omega)) (fun i hi => hc i (by omega))
  refine ⟨S.base, fun j hj => S.nonneg r j (bij j hj), rfl, ?_, ?_, ?_⟩
  · intro j hj hj'
    obtain ⟨a,rfl⟩ : ∃ a, j = a+1 := ⟨j-1,by omega⟩
    exact S.subquot r a (embInjective _) (kappaOnto _) exactAtLegs
      (bij _ (by omega)) (bij _ (by omega))
      (stackBijective (hr _ hj') (bij _ (by omega)))
      (restrictionAction r _ (fun i hi => hc i (by omega)))
      (quotientAction (restrictionAction r a (fun i hi => hc i (by omega))) (hc a (by omega)))
  · intro j _ hj
    exact S.stack r j (hr _ hj) (bij _ (by omega))
  · intro j _ hj
    exact S.cap _ (hr _ hj)

/-- Finite interval, indexed from the left endpoint. No congruence needed. -/
theorem finiteStrip {p : Prices} (S : StripLaws p) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r : ℕ → Row) (hr : ∀ i ≤ m+n, invertibleRow (r i))
    (hd : ∀ i < m+n, ∃ B, B*r i = 1 ∧ r (i+1) = tau B) :
    2 - 1/(m : ℝ) - 1/((n : ℝ)+1) ≤ p.row (r m) := by
  apply le_of_lt
  apply finiteWindow hm hn (makeWindow S m n r hr ?_)
  intro i hi
  obtain ⟨B,L,e⟩ := hd i hi
  rw [e]
  exact orderedCancel L

/-- Conditional on the three strip comparisons of §§4–5, plus normalization
    and positivity. The centre row is always read from the same tensor. -/
theorem binaryStrip {p : Prices} (S : StripLaws p) {U : Tensor} (h : liftModTwo U) :
    p.row (readRow U) = 2 := by
  obtain ⟨R,E,H⟩ := binaryOrbit h
  apply allWindows
  intro N _
  let r : ℕ → Row := fun j => R ((j : ℤ) - (N : ℤ))
  have hr (i : ℕ) (_ : i ≤ N+N) : invertibleRow (r i) := by
    obtain ⟨B,_,L,T,_⟩ := (H ((i : ℤ)-N)).2
    exact ⟨B,L,T⟩
  have hc (i : ℕ) (_ : i < N+N) : contract (r (i+1)) (r i) = formJ := by
    obtain ⟨_,_,_,_,_,C⟩ := (H ((i : ℤ)-N)).2
    unfold r
    rw [show ((i+1 : ℕ) : ℤ) - N = (i : ℤ) - N + 1 by omega]
    exact C
  have mid : r N = readRow U := by simp [r,E]
  rw [← mid]
  exact ⟨_, _, _, makeWindow S N N r hr hc⟩

end AT14

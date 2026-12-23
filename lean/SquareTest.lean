import FromPreflat
import TypeFinish
namespace AT14
noncomputable section

variable {Q : BasisValue}

theorem preflatSquare (P : PreflatRules Q) (V : ShiftLaw Q)
    {U : Tensor} (h : liftModTwo U) :
    plain Q (onSquare U) = 4 * Real.log 2 :=
  binarySquare (F := model Q P) P.zero P.wireLaw V h

def bitIso : Fin 2 ≃ Bool where
  toFun := bit
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

abbrev four := columnShape 2 1
variable {α : Type}

def fourIso (e : Bool ≃ α) : (i : Leaf four) → Letters four i ≃ α
  | .inl (.inl _) => bitIso.trans e
  | .inl (.inr _) => bitIso.trans e
  | .inr (.inl _) => bitIso.trans e
  | .inr (.inr _) => bitIso.trans e

def squareEntries (U : α → α → α → α → ℤ) (x : Leaf four → α) : ℚ :=
  U (x (.inl (.inl ()))) (x (.inl (.inr ()))) (x (.inr (.inl ()))) (x (.inr (.inr ())))

theorem squareLetters (e : Bool ≃ α) (U : α → α → α → α → ℤ)
    (x : (i : Leaf four) → Letters four i) :
    rebase (onSquare (fun i j v w => U (e i) (e j) (e v) (e w)))
      (Equiv.ofBijective _ (coordsIso four)) x =
    squareEntries U (fun i => fourIso e i (x i)) := by
  obtain ⟨z,rfl⟩ := (Equiv.ofBijective _ (coordsIso four)).surjective x
  rw [rebase,Equiv.symm_apply_apply]
  rfl

/-- Theorem 1.1, main equality, for every two-element alphabet.
    The assumptions on the value are the coordinate rules in Section 2. -/
theorem squareTest [Fintype α] [DecidableEq α] (P : PreflatRules Q) (V : ShiftLaw Q)
    (size : Fintype.card α = 2) (U : α → α → α → α → ℤ)
    (h : ∀ i j v w, ∃ k : ℤ, U i j v w = (if i = j ∧ v = w then 1 else 0) + 2*k) :
    Q (location four) (fun _ => α) (squareEntries U) = 4 * Real.log 2 := by
  let e : Bool ≃ α := Fintype.equivOfCardEq (by simp [size])
  let T : Tensor := fun i j v w => U (e i) (e j) (e v) (e w)
  have ht : liftModTwo T := by
    intro i j v w
    simpa [T,wires] using h (e i) (e j) (e v) (e w)
  have a := rebaseNZ (squareNonzero ht) (Equiv.ofBijective _ (coordsIso four))
  have b : NonzeroEntries (squareEntries U) := by
    obtain ⟨x,hx⟩ := a
    exact ⟨fun i => fourIso e i (x i),by rw [← squareLetters e U x]; exact hx⟩
  exact (permuteEq P (location four) a b (fourIso e) (squareLetters e U)).symm.trans
    (preflatSquare P V ht)

end
end AT14

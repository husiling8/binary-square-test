import Dyadic

namespace AT14

abbrev Tensor := Bool → Bool → Bool → Bool → ℤ

def wires (i i' j j' : Bool) : ℤ := if i = i' ∧ j = j' then 1 else 0

def liftModTwo (U : Tensor) : Prop :=
  ∀ i i' j j', ∃ k : ℤ, U i i' j j' = wires i i' j j' + 2*k

/-- Blocks are indexed by (output i', input i), entries by (output j', input j). -/
def vertical (U : Tensor) (i i' : Bool) : Mat ℚ :=
  ⟨U i i' false false, U i i' true false, U i i' false true, U i i' true true⟩

def readRow (U : Tensor) : Row :=
  ⟨vertical U false false, vertical U true false, vertical U false true, vertical U true true⟩

theorem goodInput {U : Tensor} (h : liftModTwo U) : good (readRow U) := by
  have e (i i' j j' : Bool) :
      evenLocal ((U i i' j j' : ℚ) - (wires i i' j j' : ℚ)) := by
    obtain ⟨k,hk⟩ := h i i' j j'
    exact ⟨k,0,by rw [hk]; push_cast; ring⟩
  have z (i i' j j' : Bool) (hne : ¬(i = i' ∧ j = j')) :
      evenLocal (U i i' j j') := by simpa [wires,hne] using e i i' j j'
  have d (i : Bool) : small evenLocal (vertical U i i - 1) := by
    apply nearMat.mpr
    exact ⟨by simpa [vertical,wires] using e i i false false,
      z _ _ _ _ (fun eq => by cases eq.2), z _ _ _ _ (fun eq => by cases eq.2),
      by simpa [vertical,wires] using e i i true true⟩
  have o (i i' : Bool) (hne : i ≠ i') : small evenLocal (vertical U i i') :=
    ⟨z _ _ _ _ (fun eq => hne eq.1), z _ _ _ _ (fun eq => hne eq.1),
      z _ _ _ _ (fun eq => hne eq.1), z _ _ _ _ (fun eq => hne eq.1)⟩
  exact nearMat.mpr ⟨d false, o true false (by decide), o false true (by decide), d true⟩

abbrev UnitRow := {X : Row // good X}

noncomputable def backInv (X : UnitRow) : UnitRow :=
  ⟨(goodInv _ X.property).choose, (goodInv _ X.property).choose_spec.1⟩

theorem twoSided (X : UnitRow) :
    (backInv X).val * X.val = 1 ∧ X.val * (backInv X).val = 1 :=
  (goodInv _ X.property).choose_spec.2

theorem invTwice (X : UnitRow) : backInv (backInv X) = X := by
  apply Subtype.ext
  calc
    _ = (backInv (backInv X)).val * ((backInv X).val * X.val) := by
      rw [(twoSided X).1, mul_one]
    _ = X.val := by rw [← mul_assoc, (twoSided (backInv X)).1, one_mul]

def twist (X : UnitRow) : UnitRow := ⟨tau X.val, goodTau X.property⟩

noncomputable def nextRow (X : UnitRow) := twist (backInv X)
noncomputable def prevRow (X : UnitRow) := backInv (twist X)

theorem nextPrev (X : UnitRow) : nextRow (prevRow X) = X := by
  unfold nextRow prevRow
  rw [invTwice]
  exact Subtype.ext (tauTwice X.val)

theorem prevNext (X : UnitRow) : prevRow (nextRow X) = X := by
  have t : twist (twist (backInv X)) = backInv X := Subtype.ext (tauTwice _)
  unfold prevRow nextRow
  rw [t, invTwice]

noncomputable def orbit (X : UnitRow) : ℤ → UnitRow
  | .ofNat k => nextRow^[k] X
  | .negSucc k => prevRow^[k+1] X

theorem orbitStep (X : UnitRow) (i : ℤ) : orbit X (i+1) = nextRow (orbit X i) := by
  cases i with
  | ofNat n =>
    change nextRow^[n+1] X = nextRow (nextRow^[n] X)
    rw [Function.iterate_succ_apply']
  | negSucc n =>
    cases n with
    | zero => exact (nextPrev X).symm
    | succ n =>
      rw [show Int.negSucc n.succ + 1 = Int.negSucc n by omega]
      change prevRow^[n+1] X = nextRow (prevRow^[n+1+1] X)
      rw [Function.iterate_succ_apply' prevRow (n+1), nextPrev]

/-- Lemma 6.1. One sequence for all signed indices. The same B supplies
    both inverses and the next row. The products in contract are ordered. -/
theorem binaryOrbit {U : Tensor} (h : liftModTwo U) :
    ∃ R : ℤ → Row, R 0 = readRow U ∧ ∀ i : ℤ, good (R i) ∧
      ∃ B, good B ∧ B * R i = 1 ∧ R i * B = 1 ∧
        R (i+1) = tau B ∧ contract (R (i+1)) (R i) = formJ := by
  let X : UnitRow := ⟨readRow U, goodInput h⟩
  refine ⟨fun i => (orbit X i).val, rfl, ?_⟩
  intro i
  have t := twoSided (orbit X i)
  refine ⟨(orbit X i).property, (backInv (orbit X i)).val, (backInv _).property,
    t.1, t.2, ?_, ?_⟩
  · dsimp only; rw [orbitStep]; rfl
  · dsimp only; rw [orbitStep]; exact orderedCancel t.1

def horizontalTranspose {K : Type} (X : Mat K) : Mat K := ⟨X.a, X.c, X.b, X.d⟩

theorem tauFormula {K : Type} [Ring K] (X : Mat K) :
    formJ * (-formJ : Mat K) = 1 ∧ (-formJ : Mat K) * formJ = 1 ∧
    tau X = formJ * horizontalTranspose X * (-formJ) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [formJ, horizontalTranspose, tau]

end AT14

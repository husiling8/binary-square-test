import Translation
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

def edgeSum : Tensor := fun i j v w =>
  (if i=v ∧ j=w then 1 else 0) + (if i=w ∧ j=v then 1 else 0)
def modifiedW : Tensor := fun i j v w =>
  wires i j v w + 2 * (if i=v ∧ j=w ∧ i≠j then 1 else 0)
theorem exampleMod : liftModTwo modifiedW := fun _ _ _ _ => ⟨_,rfl⟩
theorem exchangeW (i j v w : Bool) : edgeSum i (!j) v (!w) = modifiedW i j v w := by
  cases i <;> cases j <;> cases v <;> cases w <;> decide
def switchLetter : Bool ≃ Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
def switchTwo : Leaf four → Bool ≃ Bool
  | .inl (.inl _) | .inr (.inl _) => Equiv.refl _
  | .inl (.inr _) | .inr (.inr _) => switchLetter
theorem examplePrice (P : PreflatRules Q) (V : ShiftLaw Q) :
    Q (location four) (fun _ => Bool) (squareEntries edgeSum) = 4 * Real.log 2 := by
  have h : NonzeroEntries (squareEntries edgeSum) := ⟨fun _ => false,by decide⟩
  have a := originalLive (by simp : Fintype.card Bool = 2) modifiedW exampleMod
  have e := permuteEq P (location four) a h switchTwo
    (fun x => congrArg (fun k : ℤ => (k : ℚ)) (exchangeW (x (.inl (.inl ())))
      (x (.inl (.inr ()))) (x (.inr (.inl ()))) (x (.inr (.inr ())))).symm)
  exact e.symm.trans (squareTest P V (by simp) modifiedW exampleMod)

def exampleR : Row := ⟨1,⟨0,2,0,0⟩,⟨0,0,2,0⟩,1⟩
def exampleP : Row := ⟨⟨1,0,0,-1/3⟩,⟨0,-2/3,0,0⟩,⟨0,0,-2/3,0⟩,⟨-1/3,0,0,1⟩⟩
theorem exampleRow : readRow modifiedW = exampleR := by
  ext <;> norm_num [readRow,vertical,modifiedW,wires,exampleR]
theorem exampleInverse :
    tau exampleP * exampleR = 1 ∧ exampleR * tau exampleP = 1 := by
  constructor <;> ext <;> norm_num [exampleP,exampleR,tau]
theorem orderExample :
    exampleP.d * exampleR.a - exampleP.b * exampleR.c = 1 ∧
    exampleR.a * exampleP.d - exampleR.c * exampleP.b = ⟨-1/3,0,0,7/3⟩ := by
  constructor <;> ext <;> norm_num [exampleP,exampleR,sub_eq_add_neg]


end
end AT14

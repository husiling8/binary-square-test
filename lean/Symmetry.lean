import Blocks
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Abel

/-! Binary symmetric coordinates. Entry k is the common coefficient
    at words of weight k. No factorial or binomial rescaling. -/
namespace AT14

abbrev Vect := ℚ × ℚ
abbrev Block := Mat ℚ
abbrev Coeff (j : ℕ) := Fin (j+1) → Vect
abbrev Legs (j : ℕ) := Coeff j × Coeff j

def mv (A : Block) (v : Vect) : Vect :=
  (A.a*v.1 + A.b*v.2, A.c*v.1 + A.d*v.2)

theorem mv_sub (A : Block) (x y : Vect) : mv A (x-y) = mv A x - mv A y := by
  ext <;> simp [mv] <;> ring

theorem mv_diff (A B : Block) (x : Vect) : mv (A-B) x = mv A x - mv B x := by
  ext <;> simp [mv, sub_eq_add_neg] <;> ring

theorem mv_mul (A B : Block) (x : Vect) : mv (A*B) x = mv A (mv B x) := by
  ext <;> simp [mv] <;> ring

theorem mv_add (A : Block) (x y : Vect) : mv A (x+y) = mv A x + mv A y := by
  ext <;> simp [mv] <;> ring

def emb {j : ℕ} (x : Coeff (j+1)) : Legs j :=
  (fun i => x i.castSucc, fun i => x i.succ)

def joinLegs {j : ℕ} (z : Legs j) : Coeff (j+1) :=
  Fin.cases (z.1 0) z.2

def kappa {j : ℕ} (z : Legs (j+1)) : Coeff j := (emb z.2).1 - (emb z.1).2

theorem joinEmb {j : ℕ} (x : Coeff (j+1)) : joinLegs (emb x) = x := by
  funext i
  cases i using Fin.cases <;> simp [joinLegs, emb]

theorem embInjective (j : ℕ) : Function.Injective (@emb j) :=
  fun x y h => by rw [← joinEmb x, ← joinEmb y, h]

theorem kappaOnto (j : ℕ) : Function.Surjective (@kappa j) := by
  intro x
  refine ⟨(0, fun i => if h : i.val < j+1 then x ⟨i.val,h⟩ else 0), ?_⟩
  funext i
  simp [kappa, emb]

theorem kappaEmb {j : ℕ} (x : Coeff (j+2)) : kappa (emb x) = 0 := by
  funext i
  change x i.castSucc.succ - x i.succ.castSucc = 0
  exact sub_self _

theorem embJoin {j : ℕ} {z : Legs (j+1)} (h : kappa z = 0) :
    emb (joinLegs z) = z := by
  apply Prod.ext
  · funext i
    cases i using Fin.cases with
    | zero => simp [emb, joinLegs]
    | succ k =>
      have e := sub_eq_zero.mp (show z.2 k.castSucc - z.1 k.succ = 0 from congrFun h k)
      change joinLegs z k.castSucc.succ = z.1 k.succ
      simp [joinLegs,e]
  · funext i
    simp [emb,joinLegs]

theorem exactAtLegs {j : ℕ} (z : Legs (j+1)) :
    kappa z = 0 ↔ ∃ x : Coeff (j+2), emb x = z := by
  constructor
  · exact fun h => ⟨_, embJoin h⟩
  · rintro ⟨x,rfl⟩
    exact kappaEmb x

theorem cancelVector {P R : Mat Block} (h : contract P R = formJ)
    (x y u v : Vect) :
    (mv P.c (mv R.a x + mv R.b y) + mv P.d (mv R.a u + mv R.b v)) -
    (mv P.a (mv R.c x + mv R.d y) + mv P.b (mv R.c u + mv R.d v)) = u-y := by
  have e : mv (contract P R).a x + mv (contract P R).b u +
      mv (contract P R).c y + mv (contract P R).d v = u-y := by
    rw [h]
    ext <;> simp [mv, formJ, sub_eq_add_neg, add_comm]
  rw [← e]
  simp only [contract, mv_diff, mv_mul, mv_add]
  abel

def stackRow {j : ℕ} (R : Mat Block) (C : Coeff j → Coeff j) (z : Legs j) : Legs j :=
  (fun i => mv R.a (C z.1 i) + mv R.b (C z.2 i),
   fun i => mv R.c (C z.1 i) + mv R.d (C z.2 i))

def symAct (r : ℕ → Mat Block) : (j : ℕ) → Coeff j → Coeff j
  | 0, x => x
  | j+1, x => joinLegs (stackRow (r j) (symAct r j) (emb x))

theorem symSub (r : ℕ → Mat Block) (j : ℕ) (x y : Coeff j) :
    symAct r j (x-y) = symAct r j x - symAct r j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : emb (x-y) = emb x - emb y := rfl
    funext i
    cases i using Fin.cases <;>
      simp only [symAct, e, joinLegs, stackRow, Prod.fst_sub, Prod.snd_sub,
        Fin.cases_zero, Fin.cases_succ, Pi.sub_apply, ih, mv_sub] <;> abel

def Restricts (r : ℕ → Mat Block) (j : ℕ) : Prop :=
  ∀ x, emb (symAct r (j+1) x) = stackRow (r j) (symAct r j) (emb x)

theorem quotientAction {r : ℕ → Mat Block} {j : ℕ} (H : Restricts r j)
    (hc : contract (r (j+1)) (r j) = formJ) (z : Legs (j+1)) :
    kappa (stackRow (r (j+1)) (symAct r (j+1)) z) = symAct r j (kappa z) := by
  funext i
  have L (x : Coeff (j+1)) := congrFun (congrArg Prod.fst (H x)) i
  have R (x : Coeff (j+1)) := congrFun (congrArg Prod.snd (H x)) i
  simp only [emb, stackRow] at L R
  simp only [kappa, symSub, Pi.sub_apply, emb, stackRow, L, R]
  exact cancelVector hc _ _ _ _

theorem restrictionAction (r : ℕ → Mat Block) (j : ℕ)
    (hc : ∀ i < j, contract (r (i+1)) (r i) = formJ) : Restricts r j := by
  induction j with
  | zero =>
    intro x
    have base (z : Legs 0) : emb (joinLegs z) = z := by
      apply Prod.ext <;> funext i
      · have h : i = 0 := Fin.ext (by omega)
        rw [h]; rfl
      · rfl
    exact base _
  | succ j ih =>
    intro x
    apply embJoin
    rw [quotientAction (ih (fun i hi => hc i (by omega))) (hc j (by omega)), kappaEmb]
    have e := symSub r j 0 0
    simpa using e

theorem mv_sum (A B : Block) (x : Vect) : mv (A+B) x = mv A x + mv B x := by
  ext <;> simp [mv] <;> ring

theorem undoMix {j : ℕ} {B R : Mat Block} (h : B*R = 1) (z : Legs j) :
    stackRow B id (stackRow R id z) = z := by
  have e : stackRow B id (stackRow R id z) = stackRow (B*R) id z := by
    apply Prod.ext <;> funext i <;> simp [stackRow, mv_sum, mv_mul, mv_add] <;> abel
  rw [e,h]
  apply Prod.ext <;> funext i <;> ext <;> simp [stackRow, mv]

theorem stackBijective {j : ℕ} {R : Mat Block} {C : Coeff j → Coeff j}
    (hr : ∃ B, B*R = 1 ∧ R*B = 1) (hc : Function.Bijective C) :
    Function.Bijective (stackRow R C) := by
  obtain ⟨B,L,T⟩ := hr
  have mix : Function.Bijective (@stackRow j R id) :=
    ⟨Function.LeftInverse.injective (undoMix L), fun y => ⟨_, undoMix T y⟩⟩
  have both : Function.Bijective (fun z : Legs j => (C z.1,C z.2)) := by
    constructor
    · intro x y h
      exact Prod.ext (hc.1 (congrArg Prod.fst h)) (hc.1 (congrArg Prod.snd h))
    · intro y
      obtain ⟨a,ha⟩ := hc.2 y.1
      obtain ⟨b,hb⟩ := hc.2 y.2
      exact ⟨(a,b), Prod.ext ha hb⟩
  exact mix.comp both

theorem symZero (r : ℕ → Mat Block) (j : ℕ) : symAct r j 0 = 0 := by
  simpa using symSub r j 0 0

/-- Surjectivity follows by lifting a vector through the whole stack.
    The quotient action is injective, so its preimage lies in the kernel. -/
theorem symBijective (r : ℕ → Mat Block) (j : ℕ)
    (hr : ∀ i < j, ∃ B, B*r i = 1 ∧ r i*B = 1)
    (hc : ∀ i, i+1 < j → contract (r (i+1)) (r i) = formJ) :
    Function.Bijective (symAct r j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact Function.bijective_id
    | succ j =>
      have prev := ih j (by omega) (fun i hi => hr i (by omega)) (fun i hi => hc i (by omega))
      have whole := stackBijective (hr j (by omega)) prev
      have f := restrictionAction r j (fun i hi => hc i (by omega))
      constructor
      · intro x y hxy
        apply embInjective j
        apply whole.1
        rw [← f x, ← f y,hxy]
      · intro y
        obtain ⟨z,hz⟩ := whole.2 (emb y)
        suffices e : emb (joinLegs z) = z by
          refine ⟨joinLegs z, embInjective j ?_⟩
          rw [f, e, hz]
        cases j with
        | zero =>
          apply Prod.ext <;> funext i
          · have h : i = 0 := Fin.ext (by omega)
            rw [h]; rfl
          · rfl
        | succ k =>
          apply embJoin
          have sub := ih k (by omega) (fun i hi => hr i (by omega)) (fun i hi => hc i (by omega))
          apply sub.1
          rw [← quotientAction (restrictionAction r k (fun i hi => hc i (by omega)))
            (hc k (by omega)), hz, kappaEmb, symZero]

end AT14

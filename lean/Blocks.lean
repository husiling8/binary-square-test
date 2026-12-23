import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Two-by-two block matrices. The coefficient ring need not commute. -/
namespace AT14

@[ext] structure Mat (K : Type) where
  a : K
  b : K
  c : K
  d : K

variable {K : Type} [Ring K]

instance : Zero (Mat K) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Mat K) := ⟨⟨1, 0, 0, 1⟩⟩
instance : Neg (Mat K) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Add (Mat K) := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩⟩
instance : Mul (Mat K) := ⟨fun x y =>
  ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d, x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩⟩

@[simp] lemma zero_a : (0 : Mat K).a = 0 := rfl
@[simp] lemma one_a : (1 : Mat K).a = 1 := rfl
@[simp] lemma neg_a (x : Mat K) : (-x).a = -x.a := rfl
@[simp] lemma add_a (x y : Mat K) : (x+y).a = x.a+y.a := rfl
@[simp] lemma mul_a (x y : Mat K) : (x*y).a = x.a*y.a + x.b*y.c := rfl
@[simp] lemma zero_b : (0 : Mat K).b = 0 := rfl
@[simp] lemma one_b : (1 : Mat K).b = 0 := rfl
@[simp] lemma neg_b (x : Mat K) : (-x).b = -x.b := rfl
@[simp] lemma add_b (x y : Mat K) : (x+y).b = x.b+y.b := rfl
@[simp] lemma mul_b (x y : Mat K) : (x*y).b = x.a*y.b + x.b*y.d := rfl
@[simp] lemma zero_c : (0 : Mat K).c = 0 := rfl
@[simp] lemma one_c : (1 : Mat K).c = 0 := rfl
@[simp] lemma neg_c (x : Mat K) : (-x).c = -x.c := rfl
@[simp] lemma add_c (x y : Mat K) : (x+y).c = x.c+y.c := rfl
@[simp] lemma mul_c (x y : Mat K) : (x*y).c = x.c*y.a + x.d*y.c := rfl
@[simp] lemma zero_d : (0 : Mat K).d = 0 := rfl
@[simp] lemma one_d : (1 : Mat K).d = 1 := rfl
@[simp] lemma neg_d (x : Mat K) : (-x).d = -x.d := rfl
@[simp] lemma add_d (x y : Mat K) : (x+y).d = x.d+y.d := rfl
@[simp] lemma mul_d (x y : Mat K) : (x*y).d = x.c*y.b + x.d*y.d := rfl

instance : Ring (Mat K) where
  add_assoc := by intros; ext <;> simp [add_assoc]
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  add_comm := by intros; ext <;> simp [add_comm]
  neg_add_cancel := by intros; ext <;> simp
  mul_assoc := by
    intros; ext <;> simp [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm]
  mul_one := by intros; ext <;> simp
  one_mul := by intros; ext <;> simp
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp
  left_distrib := by intros; ext <;> simp [mul_add, add_assoc, add_left_comm]
  right_distrib := by intros; ext <;> simp [add_mul, add_assoc, add_left_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

def tau (X : Mat K) : Mat K := ⟨X.d, -X.b, -X.c, X.a⟩

theorem tauTwice (X : Mat K) : tau (tau X) = X := by simp [tau]

/-- Four entries of the J-contraction in input order 00,01,10,11. -/
def contract (P R : Mat K) : Mat K :=
  ⟨P.c*R.a - P.a*R.c, P.d*R.a - P.b*R.c,
   P.c*R.b - P.a*R.d, P.d*R.b - P.b*R.d⟩

def formJ : Mat K := ⟨0, 1, -1, 0⟩

theorem orderedCancel {B R : Mat K} (h : B*R = 1) :
    contract (tau B) R = formJ := by
  have A := congrArg Mat.a h
  have C := congrArg Mat.c h
  have D := congrArg Mat.d h
  have E := congrArg Mat.b h
  simp only [mul_a, mul_b, mul_c, mul_d, one_a, one_b, one_c, one_d] at A C D E
  ext <;> simp [contract, tau, formJ, sub_eq_add_neg, ← neg_add, A, E, C, D]

end AT14

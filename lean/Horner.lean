import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational polynomial paths, with a degree bound and a common interpolation
    formula independent of the coordinate and of the path. -/
namespace AT14

def Degree : ℕ → (ℚ → ℚ) → Prop
  | 0, f => ∀ t, f t = f 0
  | d+1, f => ∃ g, Degree d g ∧ ∀ t, f t = f 0 + t * g t

theorem degreeConst (d : ℕ) (c : ℚ) : Degree d (fun _ => c) := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    clear ih
    have z : Degree d (fun _ => 0) := by
      induction d with
      | zero => exact fun _ => rfl
      | succ k hk => exact ⟨_, hk, by simp⟩
    exact ⟨_, z, by simp⟩

theorem degreeAdd {d : ℕ} {f g : ℚ → ℚ} (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun t => f t + g t) := by
  induction d generalizing f g with
  | zero => exact fun t => by dsimp only; rw [hf t, hg t]
  | succ d ih =>
    obtain ⟨p,hp,A⟩ := hf
    obtain ⟨q,hq,B⟩ := hg
    exact ⟨_,ih hp hq,fun t => by dsimp only; rw [A t,B t]; ring⟩

theorem degreeScale {d : ℕ} {f : ℚ → ℚ} (hf : Degree d f) (a : ℚ) :
    Degree d (fun t => a * f t) := by
  induction d generalizing f with
  | zero => exact fun t => by dsimp only; rw [hf t]
  | succ d ih =>
    obtain ⟨p,hp,A⟩ := hf
    exact ⟨_,ih hp,fun t => by dsimp only; rw [A t]; ring⟩

theorem degreeRaise {d : ℕ} {f : ℚ → ℚ} (hf : Degree d f) : Degree (d+1) f := by
  induction d generalizing f with
  | zero => exact ⟨_,degreeConst 0 0,fun t => by simp [hf t]⟩
  | succ d ih =>
    obtain ⟨g,hg,A⟩ := hf
    exact ⟨g,ih hg,A⟩

theorem degreeWeaken {d e : ℕ} {f : ℚ → ℚ} (hf : Degree d f) (h : d ≤ e) :
    Degree e f := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact degreeRaise ih

theorem degreeMul {d e : ℕ} {f g : ℚ → ℚ} (hf : Degree d f) (hg : Degree e g) :
    Degree (d+e) (fun t => f t * g t) := by
  induction d generalizing f with
  | zero =>
    rw [Nat.zero_add]
    have E : f = fun _ => f 0 := funext hf
    rw [E]
    exact degreeScale hg _
  | succ d ih =>
    obtain ⟨p,hp,A⟩ := hf
    rw [Nat.succ_add]
    have u := degreeWeaken (degreeScale hg (f 0)) (show e ≤ d+e+1 by omega)
    have v : Degree (d+e+1) (fun t => t*(p t*g t)) :=
      ⟨_,ih hp,fun t => by simp⟩
    convert degreeAdd u v using 1
    funext t
    rw [A t]; ring

theorem degreeDiff {d : ℕ} {f : ℚ → ℚ} (hf : Degree (d+1) f) (a : ℚ) :
    ∃ q, Degree d q ∧ ∀ t, f t = f a + (t-a)*q t := by
  induction d generalizing f with
  | zero =>
    obtain ⟨g,hg,A⟩ := hf
    exact ⟨g,hg,fun t => by rw [A t,A a,hg t,hg a]; ring⟩
  | succ d ih =>
    obtain ⟨g,hg,A⟩ := hf
    obtain ⟨q,hq,B⟩ := ih hg
    refine ⟨_,degreeAdd hg (degreeRaise (degreeScale hq a)),?_⟩
    intro t
    rw [A t,A a,B t]; ring

/-- A recursive finite sum over the first n natural numbers. -/
def total : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem totalExt {n : ℕ} {f g : ℕ → ℚ} (h : ∀ i < n, f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem totalAdd (n : ℕ) (f g : ℕ → ℚ) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; ring

theorem totalScale (n : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; ring

def node (i : ℕ) : ℚ := (i : ℚ)+1

theorem nodeNZ (i : ℕ) : node i ≠ 0 := by unfold node; positivity

/-- The weights depend only on d. Each evaluation point is nonzero. -/
theorem interpolate (d : ℕ) : ∃ w : ℕ → ℚ, ∀ f, Degree d f →
    f 0 = total (d+1) (fun i => w i * f (node i)) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 1, fun f hf => ?_⟩
    simpa [total] using (hf (node 0)).symm
  | succ d ih =>
    obtain ⟨v,V⟩ := ih
    let a := node (d+1)
    let b := fun i => -a * v i / (node i - a)
    let w := fun i => if i = d+1 then 1 - total (d+1) b else b i
    refine ⟨w,fun f hf => ?_⟩
    obtain ⟨q,hq,E⟩ := degreeDiff hf a
    have e : total (d+1) (fun i => w i * f (node i)) =
        f a * total (d+1) b + -a * total (d+1) (fun i => v i*q (node i)) := by
      rw [← totalScale, ← totalScale, ← totalAdd]
      apply totalExt
      intro i hi
      have ne : node i - a ≠ 0 := by
        have t : (i : ℚ) < ((d+1 : ℕ) : ℚ) := by exact_mod_cast hi
        unfold a node
        linarith
      have D : b i * (node i - a) = -a * v i := div_mul_cancel₀ _ ne
      simp only [w, if_neg hi.ne,E (node i)]
      rw [mul_add, ← mul_assoc, D]
      ring
    rw [total, e, ← V q hq, E 0]
    change _ = _ + w (d+1) * f a
    simp only [w, if_true]
    ring

end AT14

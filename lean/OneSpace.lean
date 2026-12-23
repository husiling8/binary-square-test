import SquareTest
namespace AT14
noncomputable section

def smallColumn (C : Column 1) (h : ℝ) (n : ℕ) : Arr (side h n) :=
  fun y => C 0 0 y.1 y.2

def topAction (h : ℝ) (n : ℕ) (R : Fin 2 → Fin 2 → ℚ) :
    Kernel (side h n) (side h n) :=
  fun y x => delta (.leg (2*n,-h) 2) y.1 x.1 * R x.2 y.2

theorem topLocal (h : ℝ) (n : ℕ) (R : Fin 2 → Fin 2 → ℚ) :
    LocalMap (topAction h n R) := by
  unfold topAction
  apply localMul
  · apply localOne (p := (2*n,-h))
    intro y z x w e d
    dsimp only
    rw [e.1 rfl,d.1 rfl]
  · apply localOne (p := (2*n,h))
    intro y z x w e d
    dsimp only
    rw [e.2 rfl,d.2 rfl]

theorem topRead (h : ℝ) (n : ℕ) (C : Column 1) (R : Fin 2 → Fin 2 → ℚ)
    (y : Ix (side h n)) :
    act (topAction h n R) (smallColumn C h n) y =
    ∑ j, C 0 0 y.1 j * R j y.2 := by
  unfold act topAction smallColumn
  unfold side wireShape
  rw [grid]
  simp only [mul_assoc,gridScale,gridDelta]
  rw [grid,fsumUniv]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem oneFactor (C : Column 1) (h : ℝ) (n : ℕ) (v : Ix (ports h n)) (i j : Fin 1) :
    entries C h n v i j = entries C h n v 0 0 := by
  rw [Subsingleton.elim i (0 : Fin 1),Subsingleton.elim j (0 : Fin 1)]

def shortBundle (C : Column 1) (h : ℝ) : (n : ℕ) → Arr (ports h n)
  | 0 => smallColumn C h 0
  | n+1 => outer (shortBundle C h n) (smallColumn C h (n+1))

theorem shortEntry (C : Column 1) (h : ℝ) (n : ℕ) (v : Ix (ports h n)) (i j : Fin 1) :
    entries C h n v i j = shortBundle C h n v := by
  rw [oneFactor C h n v i j]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [entries,fsumUniv,Fin.sum_univ_one,ih]
    rfl

theorem shortFactor (C : Column 1) (h : ℝ) (n : ℕ) :
    strip C h n = outer (wire (-1,0) (2*n+1,0) 1) (shortBundle C h n) := by
  funext y
  have e : y.1.2.val = y.1.1.val := by
    have a := y.1.2.isLt
    have b := y.1.1.isLt
    omega
  simp only [strip,shortEntry,outer,wire,e,if_true,one_mul]

/-- Right inverse in the input-first convention. -/
def InvertibleOne (C : Column 1) : Prop :=
  ∃ R : Fin 2 → Fin 2 → ℚ, ∀ i k : Fin 2,
    (∑ j, C 0 0 i j * R j k) = if k.val = i.val then 1 else 0

theorem oneSitePrice (F : ArrayValue) {C : Column 1} (H : InvertibleOne C)
    (h : ℝ) (n : ℕ) :
    Active (smallColumn C h n) ∧ F.val (smallColumn C h n) = F.val (upright h n) := by
  obtain ⟨R,e⟩ := H
  have W : Active (upright h n) := activeWire _ _ (by decide)
  have A : act (topAction h n R) (smallColumn C h n) = upright h n := by
    funext y
    rw [topRead,e]
    rfl
  have B : act (topAction h n (C 0 0)) (upright h n) = smallColumn C h n := by
    funext y
    change act _ (smallColumn unitColumn h n) y = _
    rw [topRead]
    simp [unitColumn,ite_mul,← Fin.ext_iff,smallColumn]
  have hC : Active (smallColumn C h n) := by
    by_contra hn
    obtain ⟨x,hx⟩ := W
    have z : smallColumn C h n = fun _ => 0 :=
      funext fun y => by by_contra k; exact hn ⟨y,k⟩
    rw [← A,z] at hx
    simp [act,gridZero] at hx
  have L := F.restrict _ _ hC (topLocal h n R) (by rw [A]; exact W)
  have U := F.restrict _ _ W (topLocal h n (C 0 0)) (by rw [B]; exact hC)
  rw [A] at L
  rw [B] at U
  exact ⟨hC,le_antisymm U L⟩

theorem oneBundlePrice (F : ArrayValue) {C : Column 1} (H : InvertibleOne C)
    (h : ℝ) (n : ℕ) :
    Active (shortBundle C h n) ∧ F.val (shortBundle C h n) = F.val (bundle h n) := by
  induction n with
  | zero => exact oneSitePrice F H h 0
  | succ n ih =>
    obtain ⟨b,e⟩ := oneSitePrice F H h (n+1)
    refine ⟨activeOuter ih.1 b,?_⟩
    rw [shortBundle,bundle,F.add _ _ ih.1 b,
      F.add _ (upright h (n+1)) (bundleActive h n) (activeWire _ _ (by decide : 0 < 2)),e,ih.2]

theorem oneDimensional (F : ArrayValue) (Z : ZeroRule F) (H : BinaryWire F)
    (V : Translation F) {C : Column 1} (h : InvertibleOne C) :
    stripValue (expenses F C) = 1 := by
  have L : expenses F C = expenses F unitColumn := by
    funext k g
    cases g with
    | zero => rfl
    | succ g =>
      obtain ⟨b,e⟩ := oneBundlePrice F h k g
      rw [expenses,expenses,shortFactor,unitFactor,
        F.add _ _ (activeWire _ _ (by decide : 0 < 1)) b,
        F.add _ _ (activeWire _ _ (by decide : 0 < 1)) (bundleActive k g),e]
  rw [L,unitPrice Z H V]

end
end AT14

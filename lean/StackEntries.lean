import ReadColumns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

namespace AT14
noncomputable section

theorem totalRange (n : ℕ) (f : ℕ → ℚ) : total n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Finset.sum_range_succ]

theorem fsumUniv {n : ℕ} (f : Fin n → ℚ) : fsum n f = ∑ i, f i := by
  unfold fsum
  rw [totalRange,← Fin.sum_univ_eq_sum_range]
  simp

theorem unpackSum {m n : ℕ} (f : Fin (m*n) → ℚ) :
    ∑ i, f i = ∑ i : Fin m, ∑ j : Fin n, f (packIx i j) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

variable {m n : ℕ}

/-- First act on the lower register; the upper one reads its output. -/
def star (C : Column m) (P : Column n) : Column (m*n) :=
  fun i j v w => ∑ k, C i.divNat j.divNat v k * P i.modNat j.modNat k w

theorem pileLetter (r : ℕ → Row) (j : ℕ) :
    pileColumn j (piled r j) = star (symColumn j (symAct r j)) (rowColumn (r j)) := by
  funext i l v w
  simp only [pileColumn,piled,stackRow,basisLegs,star,Fin.sum_univ_two,
    symColumn,rowColumn,blockEntry,projectV]
  cases bit i.modNat <;> cases bit l.modNat <;> cases bit w <;>
    simp [bit,mv,symZero] <;> ring

/-- One independent intermediate bit per column. -/
def Middle : ℕ → Type
  | 0 => Fin 2
  | g+1 => Middle g × Fin 2

instance middleFinite : (g : ℕ) → Fintype (Middle g)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | g+1 => by
    letI := middleFinite g
    exact inferInstanceAs (Fintype (Middle g × Fin 2))

def below (h k : ℝ) : (g : ℕ) → Ix (ports (h+k) g) → Middle g → Ix (ports h g)
  | 0, v, z => (v.1,z)
  | g+1, v, z => (below h k g v.1 z.1,v.2.1,z.2)

def above (h k : ℝ) : (g : ℕ) → Ix (ports (h+k) g) → Middle g → Ix (ports k g)
  | 0, v, z => (z,v.2)
  | g+1, v, z => (above h k g v.1 z.1,z.2,v.2.2)

theorem middleSplit (g : ℕ) (f : Middle (g+1) → ℚ) :
    (∑ i, f i) = ∑ i : Middle g, ∑ j : Fin 2, f (i,j) :=
  Fintype.sum_prod_type f

/-- Regroup the sums over two horizontal states, a prefix of the middle
    word and the last middle bit. -/
theorem commuteSums {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : I → K → ℚ) (B : J → K → ℚ) (C : I → L → ℚ) (D : J → L → ℚ) :
    (∑ i, ∑ j, (∑ x, A i x * B j x) * (∑ y, C i y * D j y)) =
    ∑ x, ∑ y, (∑ i, A i x * C i y) * (∑ j, B j x * D j y) := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := K))]
  rw [Finset.sum_comm (s := Finset.univ (α := J)) (t := Finset.univ (α := K))]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := L))]
  rw [Finset.sum_comm (s := Finset.univ (α := J)) (t := Finset.univ (α := L))]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Ordered stacking, coefficient by coefficient for every length.
    No assertion of commutativity of the two rows at a single column. -/
theorem stackedEntries (C : Column m) (P : Column n) (h k : ℝ) (g : ℕ)
    (v : Ix (ports (h+k) g)) (i j : Fin (m*n)) :
    entries (star C P) (h+k) g v i j =
      ∑ z : Middle g, entries C h g (below h k g v z) i.divNat j.divNat *
        entries P k g (above h k g v z) i.modNat j.modNat := by
  induction g generalizing j with
  | zero => rfl
  | succ g ih =>
    rw [entries,fsumUniv,unpackSum,middleSplit]
    simp only [ih,star,packDiv,packMod,below,above,entries,fsumUniv]
    exact commuteSums
      (fun a z => entries C h g (below h k g v.1 z) i.divNat a)
      (fun b z => entries P k g (above h k g v.1 z) i.modNat b)
      (fun a l => C a j.divNat v.2.1 l)
      (fun b l => P b j.modNat l v.2.2)

end
end AT14

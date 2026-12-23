import Frames
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

variable {q k : ℕ}
abbrev Layer (q k : ℕ) := ↥((Finset.univ : Finset (Fin q)).powersetCard k)
theorem layerSize (q k : ℕ) : Fintype.card (Layer q k) = q.choose k := by
  simp [Layer]
theorem layerCard (a : Layer q k) : a.val.card = k :=
  (Finset.mem_powersetCard.mp a.property).2

def orient (i : Fin q) (a : Finset (Fin q)) : ℚ := (-1)^((a.filter (· < i)).card)
theorem orientSq (i : Fin q) (a : Finset (Fin q)) : orient i a * orient i a = 1 := by
  unfold orient
  rw [← mul_pow]; norm_num
theorem orientInsert {i j : Fin q} {a : Finset (Fin q)} (h : j ∉ a) :
    orient i (insert j a) = (if j < i then -1 else 1) * orient i a := by
  unfold orient
  rw [Finset.filter_insert]; split
  · rw [Finset.card_insert_of_notMem (by simp [h]),pow_succ,mul_comm]
  · simp

def raiseEntry (i : Fin q) (a : Layer q k) (c : Layer q (k+1)) : ℚ :=
  if i ∉ a.val ∧ insert i a.val = c.val then orient i a.val else 0
def dropEntry (i : Fin q) (a : Layer q k) (c : Layer q (k-1)) : ℚ :=
  if i ∈ a.val ∧ a.val.erase i = c.val then orient i a.val else 0
theorem singleDot (s t : Finset (Fin q)) (P Q : Prop) [Decidable P] [Decidable Q] (x y : ℚ)
    (h : P → s.card = k) :
    (∑ c : Layer q k, (if P ∧ s = c.val then x else 0) *
      (if Q ∧ t = c.val then y else 0)) =
      if P ∧ Q ∧ s = t then x*y else 0 := by
  by_cases u : P
  · let c : Layer q k := ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h u⟩⟩
    rw [Finset.sum_eq_single c]
    · simp [c,u,eq_comm]
    · intro b _ hb
      have w : s ≠ b.val := fun e => hb (Subtype.ext e.symm)
      simp [w]
    · simp
  · simp [u]

theorem wedgeCancel (i j : Fin q) (a b : Finset (Fin q)) :
    (if i ∉ a ∧ j ∉ b ∧ insert i a = insert j b then orient i a * orient j b else 0) +
    (if i ∈ b ∧ j ∈ a ∧ b.erase i = a.erase j then orient i b * orient j a else 0) =
    (if i = j ∧ a = b then 1 else 0) := by
  by_cases d : i = j
  · subst j
    by_cases e : a = b
    · subst b; by_cases u : i ∈ a <;> simp [u,orientSq]
    · have h : ¬(i ∉ a ∧ i ∉ b ∧ insert i a = insert i b) := by
        rintro ⟨u,v,w⟩
        apply e; simpa [Finset.erase_insert u,Finset.erase_insert v] using
          congrArg (fun s : Finset (Fin q) => s.erase i) w
      have g : ¬(i ∈ b ∧ i ∈ a ∧ b.erase i = a.erase i) := by
        rintro ⟨u,v,w⟩
        apply e; simpa [Finset.insert_erase u,Finset.insert_erase v] using
          congrArg (fun s : Finset (Fin q) => insert i s) w.symm
      rw [if_neg h,if_neg g,if_neg (by simp [e]),add_zero]
  by_cases u : i ∈ b ∧ j ∈ a ∧ b.erase i = a.erase j
  · obtain ⟨m,n,r⟩ := u
    let s := a.erase j
    have M : i ∉ s := by simp [s,← r]
    have N : j ∉ s := by simp [s]
    have A : a = insert j s := (Finset.insert_erase n).symm
    have B : b = insert i s := by rw [← Finset.insert_erase m,r]
    rw [A,B,if_pos ⟨by simp [M,d],by simp [N,Ne.symm d],Finset.insert_comm ..⟩,
      if_pos ⟨by simp,by simp,by simp [Finset.erase_insert M,Finset.erase_insert N]⟩,
      if_neg (by simp [d])]
    simp only [orientInsert M,orientInsert N,lt_self_iff_false,if_false]
    rcases lt_or_gt_of_ne d with h|h <;> simp [h,not_lt.mpr h.le]
  · have v : ¬(i ∉ a ∧ j ∉ b ∧ insert i a = insert j b) := by
      rintro ⟨m,n,r⟩
      have e (x : Fin q) : x = i ∨ x ∈ a ↔ x = j ∨ x ∈ b := by
        simp only [← Finset.mem_insert,r]
      apply u
      refine ⟨by specialize e i; tauto,by specialize e j; grind,?_⟩
      ext x
      simp only [Finset.mem_erase]
      specialize e x
      grind
    rw [if_neg u,if_neg v,if_neg (by simp [d]),add_zero]

theorem wedgeIdentity (i j : Fin q) (a b : Layer q k) :
    (∑ c, raiseEntry i a c * raiseEntry j b c) +
    (∑ c, dropEntry i b c * dropEntry j a c) = if i = j ∧ a = b then 1 else 0 := by
  unfold raiseEntry dropEntry
  rw [singleDot (k := k+1) (insert i a.val) (insert j b.val) (i ∉ a.val) (j ∉ b.val) _ _ (fun h => by rw [Finset.card_insert_of_notMem h,layerCard]),
      singleDot (k := k-1) (b.val.erase i) (a.val.erase j) (i ∈ b.val) (j ∈ a.val) _ _ (fun h => by rw [Finset.card_erase_of_mem h,layerCard])]
  simpa only [Subtype.val_inj] using wedgeCancel i j a.val b.val


end
end AT14

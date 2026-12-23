import StackFinish
import Mathlib.Data.Finset.Powerset
namespace AT14
noncomputable section

abbrev Slots (k l : ℕ) := Fin k ⊕ Fin l

theorem slotOrdering (k l : ℕ) (S : Finset (Fin (k+l))) (h : S.card = k) :
    ∃ e : Fin (k+l) ≃ Slots k l, ∀ x, (e x).isLeft = true ↔ x ∈ S := by
  let u : {x // x ∈ S} ≃ Fin k :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,h,Fintype.card_fin])
  let v : {x // x ∉ S} ≃ Fin l :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun x => x ∈ S), Fintype.card_coe, h,
        Fintype.card_fin, Fintype.card_fin]
      omega)
  let w := Equiv.sumCompl (fun x => x ∈ S)
  refine ⟨w.symm.trans (Equiv.sumCongr u v), ?_⟩
  intro x
  obtain ⟨a,rfl⟩ := w.surjective x
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  cases a with
  | inl a => exact iff_of_true rfl a.property
  | inr a => exact iff_of_false (by simp) a.property

/-- One directed mismatch suffices, even with a nonzero lower block. -/
theorem allWords (k l : ℕ) :
    ∃ E : Fin ((k+l).choose k) → Fin (k+l) ≃ Slots k l,
      ∀ i j, i ≠ j → ∃ r u v, E i r = .inl u ∧ E j r = .inr v := by
  let S := Finset.powersetCard k (Finset.univ : Finset (Fin (k+l)))
  let f : Fin ((k+l).choose k) ≃ {x // x ∈ S} :=
    Fintype.equivOfCardEq (by simp [S])
  have h (i) := (Finset.mem_powersetCard.mp (f i).property).2
  choose E P using fun i => slotOrdering k l (f i).val (h i)
  refine ⟨E,fun i j ne => ?_⟩
  have ex : ∃ x, x ∈ (f i).val ∧ x ∉ (f j).val := by
    by_contra! hn
    exact ne (f.injective (Subtype.ext (Finset.eq_of_subset_of_card_le
      (fun _ hx => hn _ hx) (by rw [h,h]))))
  obtain ⟨x,hx,hy⟩ := ex
  have a := (P i x).mpr hx
  have b := mt (P j x).mp hy
  cases e : E i x with
  | inr u => simp [e] at a
  | inl u =>
    cases d : E j x with
    | inl v => simp [d] at b
    | inr v => exact ⟨x,u,v,e,d⟩

end
end AT14

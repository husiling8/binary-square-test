import Packing

/-! Lemma 3.1 without a logarithmic limit: an excess above the detour
    price is superadditive under packing but bounded by two binary wires. -/
namespace AT14
variable {m n : ℕ} {s t : Shape}

noncomputable def excess (F : ArrayValue) (a b z : Site) (T : Fin m → Arr s) : ℝ :=
  F.val (extra a b z T) + F.val (wire a b m) - F.val (tag a b T) -
    F.val (wire a z m) - F.val (wire b z m)

theorem livePos {T : Fin m → Arr s} (h : live T) : 0 < m := by
  obtain ⟨i,_⟩ := h
  exact lt_of_le_of_lt (Nat.zero_le _) i.isLt

theorem boundedExcess (F : ArrayValue) (a b z : Site) {T : Fin m → Arr s} (h : live T) :
    excess F a b z T ≤ F.val (wire a z 2) + F.val (wire b z 2) := by
  have hm := livePos h
  have W (p : Site) : F.val (wire p z (2*m-1)) ≤
      F.val (wire p z m) + F.val (wire p z 2) :=
    (wireSmall F p z (by omega) (show 2*m-1 ≤ m*2 by omega)).trans (wireDouble F p z hm)
  unfold excess
  linarith [copyPrice F a b z T h, W a, W b]

theorem packExcess (F : ArrayValue) (a b z : Site) {T : Fin m → Arr s} {U : Fin n → Arr t}
    (h : live T) (k : live U) : excess F a b z T + excess F a b z U ≤
      excess F a b z (packData T U) := by
  unfold excess
  simp only [wireProduct F _ _ (livePos h) (livePos k)]
  linarith [tagPack F a b h k,extraPack F a b z h k]

theorem amplifyExcess (F : ArrayValue) (a b z : Site) {T : Fin m → Arr s}
    (h : live T) (k : ℕ) :
    ∃ n : ℕ, ∃ t : Shape, ∃ U : Fin n → Arr t, live U ∧
      ((k : ℝ)+1) * excess F a b z T ≤ excess F a b z U := by
  induction k with
  | zero => exact ⟨_,_,T,h,by simp⟩
  | succ k ih =>
    obtain ⟨n,t,U,hU,L⟩ := ih
    refine ⟨_,_,packData T U,packLive h hU,?_⟩
    push_cast
    linarith [packExcess F a b z h hU]

/-- The exact cost inequality for arbitrary labels, arbitrary remaining data,
    and arbitrary positions. No assumptions of injectivity or distinct sites. -/
theorem copyDetour (F : ArrayValue) (a b z : Site) {T : Fin m → Arr s} (h : live T) :
    F.val (extra a b z T) ≤ F.val (tag a b T) +
      (F.val (wire a z m) + F.val (wire b z m) - F.val (wire a b m)) := by
  suffices excess F a b z T ≤ 0 by unfold excess at this; linarith
  by_contra! pos
  obtain ⟨k,K⟩ := exists_nat_gt ((F.val (wire a z 2) + F.val (wire b z 2)) / excess F a b z T)
  obtain ⟨_,_,U,hU,L⟩ := amplifyExcess F a b z h k
  linarith [(div_lt_iff₀ pos).1 K,boundedExcess F a b z hU]

end AT14

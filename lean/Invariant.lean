import ColumnGL
namespace AT14
noncomputable section
variable {m n d : ℕ} {X : Column m} {Y : Column n} {Z : Column d}

/-- E embeds the invariant part and L reads the quotient. Exactness in
    the middle is unnecessary. The two induced columns may be unrelated. -/
theorem readInvariant (E : State m →ₗ[ℚ] State d) (L : State d →ₗ[ℚ] State n)
    (e : Function.Injective E) (l : Function.Surjective L)
    (z : ∀ x, L (E x) = 0) (ex : Intertwines X Z E) (ly : Intertwines Z Y L)
    (h : ℝ) (g : ℕ) :
    Nonempty (Triangular (a := (-1,0)) (b := (2*g+1,0)) (s := ports h g)
      (m := m) (n := n) (d := d) (strip X h g) (strip Y h g) (strip Z h g)) := by
  obtain ⟨D,hD⟩ := LinearMap.exists_leftInverse_of_injective E (LinearMap.ker_eq_bot.mpr e)
  have de (x : State m) : D (E x) = x := LinearMap.congr_fun hD x
  choose T hT using fun i : Fin n => l (singleState i)
  let A : Slots m n → State d := Sum.elim (fun i => E (singleState i)) T
  let B : Slots m n → State d := Sum.elim (fun i t => D (singleState t) i)
    (fun i t => L (singleState t) i)
  refine ⟨⟨A,B,?_,?_,?_⟩⟩
  · intro i j w
    rw [stripCorner]
    simp only [A,B,Sum.elim_inl,stateRead]
    rw [← evolveCommutes X Z E ex,de,evolveSingle]
    rfl
  · intro i j w
    rw [stripCorner]
    simp only [A,B,Sum.elim_inr,stateRead]
    rw [evolveCommutes Z Y L ly,hT,evolveSingle]
    rfl
  · intro i j w
    rw [stripCorner]
    simp only [A,B,Sum.elim_inl,Sum.elim_inr,stateRead]
    rw [← evolveCommutes X Z E ex,z]
    rfl

theorem invariantComparison {F : ArrayValue} (O : ZeroRule F) (H : BinaryWire F)
    (V : Translation F) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (G : Function.Bijective (columnOp Z))
    (E : State m →ₗ[ℚ] State d) (L : State d →ₗ[ℚ] State n)
    (e : Function.Injective E) (l : Function.Surjective L)
    (z : ∀ x, L (E x) = 0) (ex : Intertwines X Z E) (ly : Intertwines Z Y L) :
    stripValue (expenses F X) + stripValue (expenses F Y) ≤ stripValue (expenses F Z) := by
  apply stripSubquot (actualCost O H V X hm) (actualCost O H V Y hn) (actualCost O H V Z hd)
  intro h _
  refine ⟨deltaCost h,detourLimit h,?_⟩
  intro g hg N _ k hk
  cases g with
  | zero => omega
  | succ g =>
    obtain ⟨D⟩ := readInvariant E L e l z ex ly h g
    exact stripTriangular H X Y Z h g (columnLive X hm (invariantInjective ex e G.1) h g)
      (surjectiveLive Y hn (quotientSurjective ly l G.2) h g) D N k hk

end
end AT14

import BlockRead
namespace AT14
noncomputable section


theorem movedExcess (h : ℝ) (n i : ℕ) :
    euclid (-1,0) (2*i,h) + euclid (2*n+1,0) (2*i,h) - euclid (-1,0) (2*n+1,0)
      = vertexExcess h (n+1) i := by
  simp only [vertexExcess,euclid,Nat.cast_add,Nat.cast_one]
  ring_nf

theorem pricePorts (h : ℝ) (n g : ℕ) :
    detours (-1,0) (2*n+1,0) (sites (ports h g)) =
      ∑ i ∈ Finset.range (g+1), (vertexExcess h (n+1) i + vertexExcess (-h) (n+1) i) := by
  induction g with
  | zero =>
    simp only [ports,side,wireShape,sites,detours,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,movedExcess,
      Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    ring
  | succ g ih =>
    rw [Finset.sum_range_succ,← ih]
    simp only [ports,side,wireShape,sites,detours,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,movedExcess]
    ring

theorem stripTriangular {F : ArrayValue} (H : BinaryWire F) {m n d : ℕ}
    (X : Column m) (Y : Column n) (Z : Column d) (h : ℝ) (g : ℕ)
    (hx : Active (strip X h g)) (hy : Active (strip Y h g))
    (D : Triangular (a := (-1,0)) (b := (2*g+1,0)) (s := ports h g)
      (m := m) (n := n) (d := d) (strip X h g) (strip Y h g) (strip Z h g))
    (N k : ℕ) (hk : k ≤ N) :
    (k : ℝ)*expenses F X h (g+1) + ((N-k : ℕ) : ℝ)*expenses F Y h (g+1) +
      (2*((g+1 : ℕ) : ℝ) - deltaCost h (g+1))*Real.log (N.choose k : ℝ) ≤
      (N : ℝ)*expenses F Z h (g+1) := by
  have dist : euclid (-1,0) (2*g+1,0) = 2*((g+1 : ℕ) : ℝ) := by
    simp only [euclid,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,sub_neg_eq_add]
    rw [Real.sqrt_sq (by positivity)]
    push_cast
    ring
  have U := fixedTypePrice H hx hy D k (N-k)
  rw [dist,pricePorts,exactDetour,Nat.add_sub_of_le hk] at U
  exact U

end
end AT14

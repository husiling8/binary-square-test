import Invariant
import OneSpace
import WideStack
namespace AT14
noncomputable section

def verticalVector (i : Fin 2) : Fin 2 → State 1 :=
  fun j _ => if j = i then 1 else 0

theorem verticalImage (C : Column 1) (i : Fin 2) :
    columnOp C (verticalVector i) =
      ∑ j, C 0 0 i j • verticalVector j := by
  funext j k
  change (∑ v, step C v j (verticalVector i v)) k = _
  rw [Subsingleton.elim k (0 : Fin 1)]
  simp only [Finset.sum_apply,step,Fin.sum_univ_one,verticalVector,Pi.smul_apply,
    smul_eq_mul,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq',
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem inverseOne {C : Column 1} (h : Function.Injective (columnOp C)) : InvertibleOne C := by
  obtain ⟨D,e⟩ := LinearMap.exists_leftInverse_of_injective (columnOp C)
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨fun j k => D (verticalVector j) k 0,?_⟩
  intro i k
  have g : D (columnOp C (verticalVector i)) = verticalVector i := LinearMap.congr_fun e _
  rw [verticalImage,map_sum] at g
  have a := congrFun (congrFun g k) 0
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,verticalVector,
    Fin.ext_iff] using a

variable {F : ArrayValue}
theorem oneColumnGL (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (C : Column 1) (h : Function.Bijective (columnOp C)) :
    stripValue (expenses F C) = 1 :=
  oneDimensional F Z H V (inverseOne h.1)

theorem heightAndColumn {d : ℕ} (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    (C : Column d) (hd : 0 < d) (h : ℝ) (hp : 0 < h) :
    0 < atHeight (expenses F C) h ∧ atHeight (expenses F C) h ≤ d ∧
    0 ≤ stripValue (expenses F C) ∧ stripValue (expenses F C) ≤ d ∧
    stripValue (expenses F C) ≤ atHeight (expenses F C) 1 ∧
    atHeight (expenses F C) 1 ≤ Real.exp (F.val (oneColumn C 1) / 2 - Real.log 2) := by
  have X := actualCost Z H V C hd
  refine ⟨atHeightPos _ _,dimensionCap X (by positivity) hp (columnBound Z H C hd hp),
    valueNonnegative _,realColumnCap Z H V C hd,valueLe _ zero_lt_one,?_⟩
  have u := columnPrice X zero_lt_one
  rwa [firstExpense,one_mul] at u

theorem actualFiniteStrip (Z : ZeroRule F) (H : BinaryWire F) (V : Translation F)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r : ℕ → Row) (hr : ∀ i ≤ m+n, invertibleRow (r i))
    (hd : ∀ i < m+n, ∃ B, B*r i = 1 ∧ r (i+1) = tau B) :
    2 - 1/(m : ℝ) - 1/((n : ℝ)+1) ≤ stripValue (expenses F (rowColumn (r m))) :=
  finiteStrip (lawsFromFinite Z H V (typesFromGeometry H) (stackFromGeometry Z H V))
    hm hn r hr hd

end
end AT14

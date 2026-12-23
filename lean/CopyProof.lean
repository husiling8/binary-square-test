import CopyMap

namespace AT14
open scoped Classical
variable {m : ℕ} {s : Shape}

theorem copyDegree (a b z : Site) (T : Fin m → Arr s) (y : Ix (target a b z m s)) :
    Degree (m^2+m^2) (fun t => copyPath a b z T t y) := by
  unfold copyPath
  split
  · apply degreeScale
    apply degreeWeaken (degreePower _)
    unfold costExp
    exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  · exact degreeConst _ _

theorem copyConstant (a b z : Site) (T : Fin m → Arr s) :
    copyPath a b z T 0 = outer (wire a b m) (extra a b z T) := by
  funext y
  obtain ⟨⟨u,v⟩,k,⟨i,j⟩,d⟩ := y
  change Fin m at u v k i j
  simp only [copyPath,outer,wire,extra,tag]
  by_cases h : u = v
  · subst v
    have e : accept k (sendX i u) (sendY i u) ↔ k = i := by
      unfold accept sendX sendY
      dsimp only
      rw [Fin.ext_iff]
      omega
    by_cases l : i = j
    · subst j; simp [costExp,e]
    · have hji : j.val ≠ i.val := fun h => l (Fin.ext h.symm)
      simp [l,hji]
  · have pos : costExp u v ≠ 0 := by
      unfold costExp
      rcases lt_or_gt_of_ne h with l|l
      · have h1 : 0 < (v.val-u.val)^2 := Nat.pow_pos (by omega)
        omega
      · have h1 : 0 < (u.val-v.val)^2 := Nat.pow_pos (by omega)
        omega
    have hvu : v.val ≠ u.val := fun g => h (Fin.ext g.symm)
    simp [zero_pow pos,hvu]

theorem copyEvaluation (a b z : Site) (T : Fin m → Arr s) (t : ℚ) (ht : t ≠ 0) :
    act (copier t) (copyInput a b z T) = copyPath a b z T t := by
  funext y
  obtain ⟨⟨u,v⟩,k,⟨i,j⟩,d⟩ := y
  change Fin m at u v k i j
  unfold act copyInput source
  rw [wireGrid]
  simp_rw [wireGrid,tagGrid]
  rw [fsumPick (sendX i u)]
  · rw [fsumPick (sendY j v)]
    · rw [fsumPick i]
      · simp only [copier,atA,atB,atZ,copyPath, mul_assoc, gridScale, gridDelta,
          and_self, true_and, if_true]
        by_cases eq : i = j
        · subst j
          by_cases pass : accept k (sendX i u) (sendY i v)
          · simp only [pass,if_true,and_self]
            rw [← mul_assoc,← mul_assoc,← zpow_add₀ ht,← zpow_add₀ ht,exponentIdentity,
              zpow_natCast,mul_comm]
          · simp [pass]
        · simp [eq]
      · intro l h
        simp [copier,atA,h,gridZero]
    · intro y h
      simp [copier,atB,h,gridZero,fsumZero]
  · intro x h
    simp [copier,atA,h,gridZero,fsumZero]

/-- Finite form of §3 before packing powers: the recovered wire is
    on the left, and both auxiliary wires have exactly 2m-1 letters. -/
theorem copyPrice (F : ArrayValue) (a b z : Site) (T : Fin m → Arr s)
    (h : ∃ i, Active (T i)) :
    F.val (extra a b z T) + F.val (wire a b m) ≤ F.val (tag a b T) +
      F.val (wire a z (2*m-1)) + F.val (wire b z (2*m-1)) := by
  obtain ⟨i,d,hd⟩ := h
  have hm : 0 < m := by have := i.isLt; omega
  have hn : 0 < width m := by unfold width; omega
  have A : Active (tag a b T) := ⟨((i,i),d),by simp [tag,wire,hd]⟩
  have B : Active (extra a b z T) := ⟨(i,(i,i),d),by simp [extra,tag,wire,hd]⟩
  have C := activeOuter (activeWire b z hn) A
  have D : Active (copyInput a b z T) := activeOuter (activeWire a z hn) C
  have E : Active (copyPath a b z T 0) := by
    rw [copyConstant]
    exact activeOuter (activeWire a b hm) B
  have I := pathBound F _ _ D E (copyDegree a b z T) (copierLocal a b z m s)
    (fun l => copyEvaluation a b z T _ (nodeNZ l))
  rw [copyConstant, F.add _ _ (activeWire a b hm) B,copyInput,
      F.add _ _ (activeWire a z hn) C,F.add _ _ (activeWire b z hn) A] at I
  unfold width at I
  linarith

end AT14

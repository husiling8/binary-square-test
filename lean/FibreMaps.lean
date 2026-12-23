import Fibres
namespace AT14
noncomputable section

open scoped Classical

variable {s t : Shape} {I : Type}

def legMap (f : Leaf s → I) (g : Leaf t → I) [Fintype I]
    (B : ∀ i, Fibre t g i → Fibre s f i → ℚ) : Kernel s t :=
  fun y x => ∏ i, B i (bundleIx t g y i) (bundleIx s f x i)

theorem portBound {P : Finset Site} (f : Leaf s → P)
    (h : ∀ a, (f a).val = location s a) (i : P) (x y : Ix s)
    (e : bundleIx s f x i = bundleIx s f y i) : agrees i.val s x y := by
  apply coordsAgree
  intro a ha
  exact congrFun e ⟨a,Subtype.ext ((h a).trans ha)⟩

theorem oneFibre {P : Finset Site} {f : Leaf s → P} {g : Leaf t → P}
    (hf : ∀ a, (f a).val = location s a) (hg : ∀ a, (g a).val = location t a)
    (i : P) {K : Kernel s t} (L : AtPort i.val K) :
    ∃ B : Fibre t g i → Fibre s f i → ℚ, ∀ y x, B (bundleIx t g y i) (bundleIx s f x i) = K y x := by
  let W := fun u v => {z : Ix t × Ix s //
    bundleIx t g z.1 i = u ∧ bundleIx s f z.2 i = v}
  let B := fun u v => if e : Nonempty (W u v) then
      K (Classical.choice e).val.1 (Classical.choice e).val.2 else 0
  refine ⟨B, fun y x => ?_⟩
  have h : Nonempty (W (bundleIx t g y i) (bundleIx s f x i)) := ⟨⟨(y,x),rfl,rfl⟩⟩
  unfold B
  rw [dif_pos h]
  exact L _ _ _ _ (portBound g hg i _ _ (Classical.choice h).property.1)
    (portBound f hf i _ _ (Classical.choice h).property.2)

theorem allFibres {P : Finset Site} {f : Leaf s → P} {g : Leaf t → P}
    (hf : ∀ a, (f a).val = location s a) (hg : ∀ a, (g a).val = location t a)
    {ps : List Site} {K : ℕ → Kernel s t} (H : Factors ps K) (hp : ∀ p ∈ ps, p ∈ P) :
    ∃ B, legMap f g B = K 0 := by
  induction H with
  | nil =>
    refine ⟨fun _ _ _ => 1,?_⟩
    funext y x
    simp [legMap]
  | @cons p ps A D L _ ih =>
    let i : P := ⟨p,hp _ (by simp)⟩
    obtain ⟨B,hB⟩ := ih (fun q h => hp q (by simp [h]))
    obtain ⟨C,hC⟩ := oneFibre hf hg i (L 0)
    let M : ∀ j, Fibre t g j → Fibre s f j → ℚ :=
      fun j => if e : j = i then e.symm ▸ C else fun _ _ => 1
    refine ⟨fun j u v => M j u v * B j u v,?_⟩
    funext y x
    unfold legMap
    rw [Finset.prod_mul_distrib,Finset.prod_eq_single i]
    · have a := congrFun (congrFun hB y) x
      rw [show M i = C by simp [M],hC]
      exact congrArg (A 0 y x * ·) a
    · intro j _ e
      simp [M,e]
    · simp

theorem commonSites (s t : Shape) (ps : List Site) :
    ∃ (P : Finset Site) (f : Leaf s → P) (g : Leaf t → P),
    (∀ a, (f a).val = location s a) ∧ (∀ a, (g a).val = location t a) ∧
      ∀ p ∈ ps, p ∈ P := by
  let P := (Finset.univ.image (location s) ∪ Finset.univ.image (location t)) ∪ ps.toFinset
  have L (i) : location s i ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have R (i) : location t i ∈ P := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨P,fun i => ⟨_,L i⟩,fun i => ⟨_,R i⟩,fun _ => rfl,fun _ => rfl,
    fun p hp => Finset.mem_union_right _ (List.mem_toFinset.mpr hp)⟩

end
end AT14

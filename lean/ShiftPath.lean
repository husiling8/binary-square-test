import Itinerary
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

variable {v : Site} {s t u : Shape} {f : Ix t → Ix s} {g : Ix u → Ix t}

theorem moveDist (p v : Site) : euclid p (p+v) = Real.sqrt (v.1^2+v.2^2) := by
  simp [euclid]
theorem moveDouble (p v : Site) : euclid p (p+v+v) = 2 * Real.sqrt (v.1^2+v.2^2) := by
  rw [add_assoc,moveDist]
  change Real.sqrt ((v.1+v.1)^2+(v.2+v.2)^2) = _
  rw [show (v.1+v.1)^2+(v.2+v.2)^2 = (2:ℝ)^2*(v.1^2+v.2^2) by ring,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]

def translationLeg (p : Site) (h : v ≠ 0) : Segment where
  x := p
  y := p+v
  z := p+v+v
  pos := by
    rw [moveDouble]
    apply mul_pos (by norm_num)
    apply Real.sqrt_pos.mpr
    by_contra! m
    exact h (Prod.ext (show v.1 = 0 by nlinarith [sq_nonneg v.2])
      (show v.2 = 0 by nlinarith [sq_nonneg v.1]))
  left := by rw [moveDouble,moveDist]; ring
  right := by rw [moveDouble,moveDist]; ring

theorem walkShape (h : v ≠ 0) (s : Shape) :
    ∃ (ps : List Segment) (C : ℕ → Frame (Ix s)), Walk ps C ∧
    (∀ p i j, matchAt (C 0) p i j ↔ agrees p s i j) ∧
    (∀ p i j, matchAt (C 1) p i j ↔ agrees (p-v) s i j) ∧
    (∀ p i j, matchAt (C 2) p i j ↔ agrees (p-v-v) s i j) := by
  induction s with
  | leg a n =>
    refine ⟨_,_,walkSingle (translationLeg a h) (Fin n),?_,?_,?_⟩
    all_goals
      intro p i j
      erw [pinMatch (X := Fin n)]
      simp [Segment.pt,translationLeg,agrees,sub_eq_iff_eq_add]
  | pair s t l r =>
    obtain ⟨ps,C,w,a,b,c⟩ := l
    obtain ⟨qs,D,k,d,e,g⟩ := r
    exact ⟨_,_,walkAppend w k,fun p i j => and_congr (a p _ _) (d p _ _),
      fun p i j => and_congr (b p _ _) (e p _ _),fun p i j => and_congr (c p _ _) (g p _ _)⟩

theorem shiftRead (h : Shift v s t f) :
    Function.Bijective f ∧ ∀ p i j, agrees p t i j ↔ agrees (p-v) s (f i) (f j) := by
  induction h with
  | leg a b n e =>
    refine ⟨Function.bijective_id,?_⟩
    intro p i j
    simp [agrees,sub_eq_iff_eq_add,e]
  | join _ _ l r =>
    refine ⟨⟨fun x y d => Prod.ext (l.1.1 (congrArg Prod.fst d))
      (r.1.1 (congrArg Prod.snd d)),?_⟩,fun p i j => and_congr (l.2 p _ _) (r.2 p _ _)⟩
    intro i
    obtain ⟨x,a⟩ := l.1.2 i.1
    obtain ⟨y,b⟩ := r.1.2 i.2
    exact ⟨(x,y),Prod.ext a b⟩

theorem pathCost (P : PreflatRules Q) (C : Frame X) (A : X → ℚ) (r : Ix s → X)
    (b : Function.Bijective r) (e : ∀ p i j, matchAt C p (r i) (r j) ↔ agrees p s i j) :
    cost (model Q P) C A = plain Q (s := s) (fun i => A (r i)) := by
  apply sameCost (F := model Q P) (D := ⟨s,Equiv.refl _⟩) (e := (Equiv.ofBijective r b).symm) P.zero
  intro p i j
  obtain ⟨x,rfl⟩ := b.2 i
  obtain ⟨y,rfl⟩ := b.2 j
  simpa [matchAt] using e p x y


end
end AT14

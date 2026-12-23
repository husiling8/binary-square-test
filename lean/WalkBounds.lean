import Itinerary
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

def covered (P : Finset Site) (C : Frame X) := ∀ i, location C.sh i ∈ P
theorem pairCover {P : Finset Site} {C : Frame X} {D : Frame Y}
    (h : covered P C) (k : covered P D) : covered P (C ⊠ₐ D) := by
  intro i; cases i with
  | inl a => exact h a
  | inr b => exact k b

def toll (Q : BasisValue) (P : Finset Site) :=
  max (Q (fun i : P => i.val) (fun _ => Fin 2) (labelTensor P 2)) 0

theorem costSum (H : EtoFlat Q) {P : Finset Site} {C : Frame X} (c : covered P C)
    (A B : X → ℚ) : cost (model Q (etoRules H)) C (A+B) ≤
      max (cost (model Q (etoRules H)) C A) (cost (model Q (etoRules H)) C B) + toll Q P := by
  have t : 0 ≤ toll Q P := le_max_right _ _
  have O : ZeroRule (model Q (etoRules H)) := (etoRules H).zero
  by_cases a : NonzeroEntries A
  · by_cases b : NonzeroEntries B
    · by_cases d : NonzeroEntries (A+B)
      · exact (addRead H C (fun i => (⟨_,c i⟩ : P)) Subtype.val (fun _ => rfl) A B a b d).trans
          (add_le_add le_rfl (le_max_left _ _))
      · rw [deadCost O C d]
        exact add_nonneg ((nzCost O C A).trans (le_max_left _ _)) t
    · have e : B = 0 := by funext x; exact by_contra fun n => b ⟨x,n⟩
      rw [e,add_zero]
      exact (le_max_left _ _).trans (le_add_of_nonneg_right t)
  · have e : A = 0 := by funext x; exact by_contra fun n => a ⟨x,n⟩
    rw [e,zero_add]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right t)

variable {I : Type} [Fintype I]
def score (F : ArrayValue) (C : ℕ → Frame Y) (A : I × Y → ℚ) (x : Site) (j : ℕ) :=
  cost F (pin x I ⊠ₐ C j) A
def blend (t a b c d : ℝ) := (1/2-t)*(a+d)+t*(b+c)
def gap (F : ArrayValue) (p : Segment) (t : ℝ) (C : ℕ → Frame Y) (A : I × Y → ℚ) :=
  score F C A p.y 1 - blend t (score F C A p.x 0) (score F C A p.x 2)
    (score F C A p.z 0) (score F C A p.z 2)
def Mix (F : ArrayValue) (p : Segment) (ps : List Segment) (t : ℝ) :=
  ∀ {I Y : Type} [Fintype I] {C : ℕ → Frame Y}, Walk ps C → ∀ A : I × Y → ℚ,
    gap F p t C A ≤ 0

def twice (A : I × Y → ℚ) (z : (I × I) × Y × Y) := A (z.1.1,z.2.1) * A (z.1.2,z.2.2)
theorem scoreTwice (O : ZeroRule F) (C : ℕ → Frame Y) (A : I × Y → ℚ)
    (h : NonzeroEntries A) (x : Site) (j : ℕ) :
    score F (fun i => C i ⊠ₐ C i) (twice A) x j = score F C A x j + score F C A x j := by
  unfold score
  rw [← pairCost F _ _ h h]
  apply sameCost (e := Equiv.prodProdProdComm I I Y Y) O
  rintro q ⟨⟨a,b⟩,c,d⟩ ⟨⟨u,v⟩,y,z⟩
  simp [pairMatch,pinMatch,Prod.mk.injEq]
  tauto

theorem eraseError (O : ZeroRule F) (p : Segment) (ps : List Segment) (t : ℝ)
    (K : Finset Site → ℝ)
    (bound : ∀ {I Y : Type} [Fintype I] {C : ℕ → Frame Y}, Walk ps C → ∀ A : I × Y → ℚ,
      NonzeroEntries A → ∀ P : Finset Site, p.x ∈ P → p.y ∈ P → p.z ∈ P →
        covered P (C 1) → gap F p t C A ≤ K P) : Mix F p ps t := by
  intro I Y f C h A
  by_cases a : NonzeroEntries A
  · obtain ⟨P,r,_,hr,_,m⟩ := commonSites (C 1).sh (C 1).sh [p.x,p.y,p.z]
    have H (n : ℕ) : ∀ {I Y : Type} [Fintype I] {C : ℕ → Frame Y}, Walk ps C →
        ∀ A : I × Y → ℚ, NonzeroEntries A → covered P (C 1) → 2^n * gap F p t C A ≤ K P := by
      induction n with
      | zero =>
        intro J Z u D w B b e
        simpa only [pow_zero,one_mul] using
          bound w B b P (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) e
      | succ n ih =>
        intro J Z u D w B b e
        obtain ⟨⟨i,z⟩,v⟩ := b
        have l := ih (walkDouble w) (twice B)
          ⟨((i,i),z,z),mul_ne_zero v v⟩ (pairCover e e)
        have j : NonzeroEntries B := ⟨(i,z),v⟩
        simp only [gap,scoreTwice O D B j,blend] at l
        unfold gap blend
        rw [pow_succ]
        linarith
    by_contra! d
    obtain ⟨n,g⟩ := pow_unbounded_of_one_lt (K P / gap F p t C A) (by norm_num : (1:ℝ)<2)
    exact (not_lt.mpr (H n h A a (fun i => by rw [← hr]; exact (r i).property)))
      ((div_lt_iff₀ d).mp g)
  · simp only [gap,score,deadCost O _ a,blend]; simp


end
end AT14

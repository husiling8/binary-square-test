import Gather
namespace AT14
noncomputable section
open scoped Classical
variable {Q : BasisValue} {I J : Type} {s t : Shape}

/-- G1, or the grouped presentation with unused slots. Only the target
    has one leg per site. -/
def GatherLaw (Q : BasisValue) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : J → Site), Function.Injective p →
    ∀ (f : I → J) {E : I → Type} [∀ i, Fintype (E i)] (A : family E → ℚ),
    NonzeroEntries A → Q p (pushed E f) (pushEntries f A) = Q (p ∘ f) E A

structure SiteRules (Q : BasisValue) : Prop where
  gather : GatherLaw Q
  restrict : ∀ {I : Type} [Fintype I] (p : I → Site), Function.Injective p →
    ∀ {E D : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
      (M : ∀ i, D i → E i → ℚ) (A : family E → ℚ),
      NonzeroEntries A → NonzeroEntries (matrixAction M A) →
      Q p D (matrixAction M A) ≤ Q p E A
  multiply : ∀ {I : Type} [Fintype I] (p : I → Site), Function.Injective p →
    ∀ {E D : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
      (A : family E → ℚ) (B : family D → ℚ), NonzeroEntries A → NonzeroEntries B →
      Q p (fun i => E i × D i) (legProduct A B) = Q p E A + Q p D B
  same : ConstLaw Q
  wire : WireLaw Q
  sum : ∀ {I : Type} [Fintype I] (p : I → Site), Function.Injective p →
    ∀ {E : I → Type} [∀ i, Fintype (E i)] (A B : family E → ℚ),
      NonzeroEntries A → NonzeroEntries B → NonzeroEntries (A+B) →
      Q p E (A+B) ≤ max (Q p E A) (Q p E B) + Q p (fun _ => Fin 2) (labelTensor I 2)

theorem sitePermuteLe (H : SiteRules Q) [Fintype I] (p : I → Site) (inj : Function.Injective p) {E D : I → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    {A : ((i : I) → E i) → ℚ} {B : ((i : I) → D i) → ℚ}
    (a : NonzeroEntries A) (b : NonzeroEntries B)
    (e : ∀ i, E i ≃ D i) (h : ∀ x, A x = B (fun i => e i (x i))) :
    Q p D B ≤ Q p E A := by
  let M : ∀ i, D i → E i → ℚ := fun i y x => if e i x = y then 1 else 0
  have L : matrixAction M A = B := by
    funext y
    let u := fun i => (e i).symm (y i)
    unfold matrixAction
    rw [Finset.sum_eq_single u]
    · simp [M,u,h]
    · intro x _ hx
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      have ne : e i (x i) ≠ y i := fun H => hi ((e i).eq_symm_apply.mpr H)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M,ne]),zero_mul]
    · simp
  have R := H.restrict p inj M A a (L.symm ▸ b)
  rwa [L] at R

theorem sitePermuteEq (H : SiteRules Q) [Fintype I] (p : I → Site) (inj : Function.Injective p) {E D : I → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    {A : ((i : I) → E i) → ℚ} {B : ((i : I) → D i) → ℚ}
    (a : NonzeroEntries A) (b : NonzeroEntries B)
    (e : ∀ i, E i ≃ D i) (h : ∀ x, A x = B (fun i => e i (x i))) :
    Q p E A = Q p D B := by
  apply le_antisymm _ (sitePermuteLe H p inj a b e h)
  apply sitePermuteLe H p inj b a (fun i => (e i).symm)
  intro y
  rw [h]
  simp


variable [Fintype I] [Fintype J] {E D : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]

theorem pullMono (H : SiteRules Q) (u : J → Site) (i : Function.Injective u) (f : I → J)
    (M : ∀ i, D i → E i → ℚ) (A : family E → ℚ) (a : NonzeroEntries A)
    (b : NonzeroEntries (matrixAction M A)) :
    Q (u ∘ f) D (matrixAction M A) ≤ Q (u ∘ f) E A := by
  have eq := collectAction f M A
  have L := H.restrict u i (collectMatrix f M) _ (pushNZ f a)
    (by rw [eq]; exact pushNZ f b)
  rw [eq] at L
  exact (H.gather u i f _ b).symm.le.trans (L.trans (H.gather u i f A a).le)

theorem pullMul (H : SiteRules Q) (u : J → Site) (i : Function.Injective u) (f : I → J)
    (A : family E → ℚ) (B : family D → ℚ) (a : NonzeroEntries A) (b : NonzeroEntries B) :
    Q (u ∘ f) (fun i => E i × D i) (legProduct A B) = Q (u ∘ f) E A + Q (u ∘ f) D B := by
  refine (H.gather u i f _ (tensorNZ a b)).symm.trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (H.gather u i f A a) (H.gather u i f B b))
  refine Eq.trans ?_ (H.multiply u i _ _ (pushNZ f a) (pushNZ f b))
  exact sitePermuteEq H u i (pushNZ f (tensorNZ a b)) (tensorNZ (pushNZ f a) (pushNZ f b))
    (collapsePair E D f) (fun _ => rfl)

theorem pullAdd (H : SiteRules Q) (u : J → Site) (i : Function.Injective u) (f : I → J)
    (hf : Function.Surjective f) (A B : family E → ℚ)
    (a : NonzeroEntries A) (b : NonzeroEntries B) (c : NonzeroEntries (A+B)) :
    Q (u ∘ f) E (A+B) ≤ max (Q (u ∘ f) E A) (Q (u ∘ f) E B) +
      Q (u ∘ f) (fun _ => Fin 2) (labelTensor I 2) := by
  have z := labelNZ I 2 (by decide)
  have d := H.sum u i _ _ (pushNZ f a) (pushNZ f b) (pushNZ f c)
  obtain ⟨M,eq⟩ := collectBinary f hf
  have L := H.restrict u i M _ (pushNZ f z) (by rw [eq]; exact labelNZ J 2 (by decide))
  rw [eq] at L
  exact (H.gather u i f _ c).symm.le.trans (d.trans (add_le_add
    (max_le_max (H.gather u i f A a).le (H.gather u i f B b).le)
    (L.trans (H.gather u i f _ z).le)))

theorem pullPush {K : Type} [Fintype K] (H : SiteRules Q)
    (u : K → Site) (i : Function.Injective u) (f : I → J) (g : J → K)
    (A : family E → ℚ) (h : NonzeroEntries A) :
    Q (u ∘ g) (pushed E f) (pushEntries f A) = Q ((u ∘ g) ∘ f) E A := by
    refine (H.gather u i g _ (pushNZ f h)).symm.trans ?_
    refine Eq.trans ?_ (H.gather u i (g ∘ f) A h)
    exact sitePermuteEq H u i (pushNZ g (pushNZ f h)) (pushNZ (g ∘ f) h)
      (collapseTwice E f g) (fun _ => rfl)

theorem siteNZ (H : SiteRules Q) : NZRules Q where
  mono := by
    intro I _ p E D _ _ M A a b
    obtain ⟨P,f,_,rfl⟩ := groupSites p
    exact pullMono H _ Subtype.val_injective f M A a b
  mul := by
    intro I _ p E D _ _ A B a b
    obtain ⟨P,f,_,rfl⟩ := groupSites p
    exact pullMul H _ Subtype.val_injective f A B a b
  push := by
    intro I J _ _ p f E _ A h
    obtain ⟨P,g,_,rfl⟩ := groupSites p
    let u : P → Site := Subtype.val
    have i : Function.Injective u := Subtype.val_injective
    exact pullPush H u i f g A h

theorem siteSum (H : SiteRules Q) : SumLaw Q := by
  intro I _ p E _ A B a b c
  obtain ⟨P,f,hf,rfl⟩ := groupSites p
  exact pullAdd H _ Subtype.val_injective f hf A B a b c

theorem sitesFlat (H : SiteRules Q) : EtoFlat (atZero Q) :=
  normalizeFlat (siteNZ H) H.wire H.same (siteSum H)

end
end AT14

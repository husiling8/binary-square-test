import Preflat
namespace AT14
noncomputable section

open scoped Classical
variable {s t : Shape} {I : Type} {Q : BasisValue}

theorem permuteLe (H : PreflatRules Q) [Fintype I] (p : I → Site) {E D : I → Type}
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
  have R := H.mono p M A a (L.symm ▸ b)
  rwa [L] at R

theorem permuteEq (H : PreflatRules Q) [Fintype I] (p : I → Site) {E D : I → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (D i)]
    {A : ((i : I) → E i) → ℚ} {B : ((i : I) → D i) → ℚ}
    (a : NonzeroEntries A) (b : NonzeroEntries B)
    (e : ∀ i, E i ≃ D i) (h : ∀ x, A x = B (fun i => e i (x i))) :
    Q p E A = Q p D B := by
  apply le_antisymm _ (permuteLe H p a b e h)
  apply permuteLe H p b a (fun i => (e i).symm)
  intro y
  rw [h]
  simp

theorem groupedMono (H : PreflatRules Q) [Fintype I] (p : I → Site)
    (f : Leaf s → I) (g : Leaf t → I) (M : ∀ i, Fibre t g i → Fibre s f i → ℚ)
    (A : Arr s) (ha : Active A) (hb : Active (act (legMap f g M) A)) :
    grouped Q p g (act (legMap f g M) A) ≤ grouped Q p f A := by
  have eq := actionGrid f g M A
  have R := H.mono p M _ (rebaseNZ ha (bundleIx s f))
    (by rw [eq]; exact rebaseNZ hb _)
  rw [eq] at R
  exact R

theorem groupedProduct (H : PreflatRules Q) [Fintype I] (p : I → Site)
    (f : Leaf s → I) (g : Leaf t → I) (A : Arr s) (B : Arr t)
    (ha : Active A) (hb : Active B) :
    grouped Q p (s := .pair s t) (Sum.elim f g) (outer A B) = grouped Q p f A + grouped Q p g B := by
  unfold grouped
  have a := rebaseNZ ha (bundleIx s f)
  have b := rebaseNZ hb (bundleIx t g)
  refine Eq.trans ?_ (H.product p _ _ a b)
  apply permuteEq H p (rebaseNZ (activeOuter ha hb) _) _ (splitFibre s t f g)
  · intro z
    obtain ⟨x,rfl⟩ := (bundleIx (.pair s t) (Sum.elim f g)).surjective z
    simp only [legProduct,rebase,splitCoords,Equiv.symm_apply_apply,outer]
  · obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    exact ⟨fun i => (x i,y i),mul_ne_zero hx hy⟩

theorem fromLegMaps (H : PreflatRules Q) (A : Arr s) (K : Kernel s t)
    (ha : Active A) (L : LocalMap K) (hb : Active (act K A)) :
    plain Q (act K A) ≤ plain Q A := by
  obtain ⟨ps,h⟩ := L
  obtain ⟨P,f,g,hf,hg,hp⟩ := commonSites s t ps
  obtain ⟨M,e⟩ := allFibres hf hg h hp
  change legMap f g M = K at e
  subst K
  rw [← H.group (fun i : P => i.val) g hg,← H.group (fun i : P => i.val) f hf]
  exact groupedMono H _ _ _ _ _ ha hb

theorem fromLegProduct (H : PreflatRules Q) (A : Arr s) (B : Arr t)
    (ha : Active A) (hb : Active B) : plain Q (outer A B) = plain Q A + plain Q B := by
  obtain ⟨P,f,g,hf,hg,_⟩ := commonSites s t []
  let p : P → Site := Subtype.val
  have hu : ∀ i, p (Sum.elim f g i) = location (.pair s t) i := by
    intro i
    cases i with
    | inl i => exact hf i
    | inr i => exact hg i
  rw [← H.group (s := .pair s t) p (Sum.elim f g) hu,← H.group p f hf,← H.group p g hg]
  exact groupedProduct H p f g A B ha hb

def model (Q : BasisValue) (H : PreflatRules Q) : ArrayValue where
  val := plain Q
  restrict := fromLegMaps H
  add := fromLegProduct H

end
end AT14

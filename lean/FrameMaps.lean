import Frames
namespace AT14
noncomputable section
open scoped Classical
variable {X Y Z W : Type} {Q : BasisValue} {F : ArrayValue}

def link (C : Frame X) (D : Frame Y) (K : Y → X → ℚ) :=
  LocalMap (s := C.sh) (t := D.sh) (fun y x => K (D.read y) (C.read x))

theorem atLink {C : Frame X} {D : Frame Y} (p : Site) {K : Y → X → ℚ}
    (h : ∀ y w x z, matchAt D p y w → matchAt C p x z → K y x = K w z) :
    link C D K := by
  apply localOne (p := p)
  intro y w x z a b
  exact h _ _ _ _ (by simpa [matchAt] using a) (by simpa [matchAt] using b)

theorem linkMul {C : Frame X} {D : Frame Y} {K L : Y → X → ℚ} (h : link C D K)
    (k : link C D L) : link C D (fun y x => K y x * L y x) := localMul h k

theorem gridFrame [Fintype X] (C : Frame X) (A : X → ℚ) :
    grid C.sh (fun i => A (C.read i)) = ∑ x, A x := by
  letI := ixFinite C.sh
  exact (sumGrid C.sh _).symm.trans (C.read.sum_comp A)

theorem firstFactors {s t : Shape} {ps : List Site} {M : ℕ → Kernel s t}
    (h : Factors ps M) (u : Shape) :
    Factors (s := .pair s u) (t := .pair t u) ps (fun i y x => M i y.1 x.1) := by
  induction h with
  | nil => exact Factors.nil
  | cons l _ ih =>
    exact Factors.cons (fun i y w x z a b => l i y.1 w.1 x.1 z.1 a.1 b.1) ih

theorem linkAux [Fintype X] (O : ZeroRule F) {C : Frame X} {D : Frame Y}
    {K : Y → X → ℚ} (h : link C D K) (U : Frame Z) (A : X × Z → ℚ) (B : Y × Z → ℚ)
    (e : ∀ y z, (∑ x, K y x * A (x,z)) = B (y,z)) :
    cost F (D ⊠ₐ U) B ≤ cost F (C ⊠ₐ U) A := by
  let M : Kernel C.sh D.sh := fun y x => K (D.read y) (C.read x)
  let N : Kernel U.sh U.sh := delta U.sh
  have L : LocalMap (parallel M N) := by
    have m : LocalMap M := h
    exact localMul ⟨_,firstFactors m.choose_spec U.sh⟩
      ⟨_,deltaFactors (s := .pair C.sh U.sh) (t := .pair D.sh U.sh) U.sh Prod.snd Prod.snd (fun _ _ _ t => t.2) (fun _ _ _ t => t.2)⟩
  have E : act (parallel M N) ((C ⊠ₐ U).array A) = (D ⊠ₐ U).array B := by
    funext y
    change grid (.pair C.sh U.sh) (fun x => M y.1 x.1 * delta U.sh y.2 x.2 *
      A (C.read x.1,U.read x.2)) = B (D.read y.1,U.read y.2)
    rw [grid]
    simp only [mul_assoc,gridScale,gridDelta]
    exact (gridFrame C (fun x => K (D.read y.1) x * A (x,U.read y.2))).trans (e _ _)
  by_cases b : NonzeroEntries B
  · have a : NonzeroEntries A := by
      by_contra t
      unfold NonzeroEntries at t
      push Not at t
      obtain ⟨⟨y,z⟩,d⟩ := b
      apply d
      rw [← e]
      simp [t]
    have R := F.restrict ((C ⊠ₐ U).array A) (parallel M N) (frameLive (C ⊠ₐ U) a) L (by rw [E]; exact frameLive _ b)
    rw [E] at R
    exact R
  · rw [deadCost O _ b]
    exact nzCost O _ _

theorem productNZ {A : X → ℚ} {B : Y → ℚ} (a : NonzeroEntries A) (b : NonzeroEntries B) :
    NonzeroEntries (fun z : X × Y => A z.1 * B z.2) :=
  ⟨(a.choose,b.choose),mul_ne_zero a.choose_spec b.choose_spec⟩

theorem addRead {I : Type} (P : EtoFlat Q) (C : Frame X) (f : Leaf C.sh → I) [Fintype I]
    (p : I → Site) (hf : ∀ i, p (f i) = location C.sh i) (A B : X → ℚ)
    (a : NonzeroEntries A) (b : NonzeroEntries B) (c : NonzeroEntries (A+B)) :
    cost (model Q (etoRules P)) C (A+B) ≤
      max (cost (model Q (etoRules P)) C A) (cost (model Q (etoRules P)) C B)
        + Q p (fun _ => Fin 2) (labelTensor I 2) := by
  let G (T : X → ℚ) := rebase (C.array T) (bundleIx C.sh f)
  have E (T : X → ℚ) : Q p (Fibre C.sh f) (G T) = cost (model Q (etoRules P)) C T :=
    (etoRules P).group p f hf _
  rw [← E,← E,← E]
  exact P.add p (G A) (G B) (rebaseNZ (frameLive _ a) _) (rebaseNZ (frameLive _ b) _)
    (rebaseNZ (frameLive _ c) _)

end
end AT14

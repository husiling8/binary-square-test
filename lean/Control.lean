import Labels
namespace AT14
noncomputable section


variable {m : ℕ} {s t : Shape}

def selectIx (l : Site → Fin m) : (s : Shape) → (Fin m → Ix s) → Ix s
  | .leg p _, f => f (l p)
  | .pair u v, f => (selectIx l u (fun i => (f i).1), selectIx l v (fun i => (f i).2))

theorem selectConst (i : Fin m) (s : Shape) (f : Fin m → Ix s) :
    selectIx (fun _ => i) s f = f i := by
  induction s with
  | leg => rfl
  | pair u v L R => rw [selectIx,L,R]; rfl

theorem selectLocal (p : Site) (l r : Site → Fin m) (s : Shape) (f g : Fin m → Ix s)
    (h : agrees p s (f (l p)) (g (r p))) :
    agrees p s (selectIx l s f) (selectIx r s g) := by
  induction s with
  | leg q n =>
    intro e
    subst q
    exact h rfl
  | pair u v L R =>
    exact ⟨L (fun i => (f i).1) (fun i => (g i).1) h.1,
      R (fun i => (f i).2) (fun i => (g i).2) h.2⟩

theorem bothDelta (v : Shape) (f : Ix t → Ix s → Ix v) (g : Ix s → Ix v)
    (hf : ∀ p y y' x x', agrees p t y y' → agrees p s x x' → agrees p v (f y x) (f y' x'))
    (hg : respects g) :
    LocalMap (s := s) (t := t) (fun y x => delta v (f y x) (g x)) := by
  induction v with
  | leg p n =>
    apply localOne (p := p)
    intro y y' x x' a b
    dsimp only
    rw [hf p _ _ _ _ a b rfl,hg p _ _ b rfl]
  | pair u v L R =>
    exact localMul (L (fun y x => (f y x).1) (fun x => (g x).1)
      (fun p _ _ _ _ h k => (hf p _ _ _ _ h k).1) (fun p _ _ h => (hg p _ _ h).1))
      (R (fun y x => (f y x).2) (fun x => (g x).2)
      (fun p _ _ _ _ h k => (hf p _ _ _ _ h k).2) (fun p _ _ h => (hg p _ _ h).2))

def byLabel (a b : Site) (ps : List Site) (f : Fin m → Ix t → Ix s) :
    Kernel (.pair (wireShape a b m) (labelled s m ps)) (.pair (wireShape a b m) t) :=
  fun y w => delta (wireShape a b m) y.1 w.1 *
    delta s (selectIx (fun p => labelAt s p y.1.1 ps w.2) s (fun i => f i y.2))
      (eraseLabels s m ps w.2)

theorem byLabelLocal (a b : Site) (ps : List Site) (f : Fin m → Ix t → Ix s)
    (hf : ∀ p i j x y, (p ∈ ps → i = j) → agrees p t x y → agrees p s (f i x) (f j y)) :
    LocalMap (byLabel a b ps f) := by
  unfold byLabel
  apply localMul
  · exact ⟨_,deltaFactors (wireShape a b m) _ _ (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)⟩
  · apply bothDelta
    · intro p y y' x x' h k
      apply selectLocal
      exact hf p _ _ _ _ (fun hp => labelLocal s p _ _ ps _ _ k.2 hp) h.2
    · exact fun p _ _ h => eraseLocal s m ps p _ _ h.2

theorem byLabelAct (a b : Site) (ps : List Site) (f : Fin m → Ix t → Ix s)
    (T : Fin m → Arr s) :
    act (byLabel a b ps f) (tag a b (attachLabels T ps)) =
    tag a b (fun i y => T i (f i y)) := by
  funext y
  unfold act
  rw [grid]
  simp only [byLabel,tag,mul_assoc,gridScale]
  rw [gridDelta]
  simp_rw [← mul_assoc _ (wire a b m _) _,mul_comm _ (wire a b m _),mul_assoc]
  rw [gridScale,gridLabels]
  simp only [labelPut,erasePut,selectConst,gridDelta]

theorem labelRestriction {F : ArrayValue} (H : BinaryWire F) (a b : Site)
    (ps : List Site) (f : Fin m → Ix t → Ix s)
    (hf : ∀ p i j x y, (p ∈ ps → i = j) → agrees p t x y → agrees p s (f i x) (f j y))
    (T : Fin m → Arr s) (B : Arr t) (hb : Active B) (hm : 0 < m)
    (e : ∀ i y, T i (f i y) = B y) :
    F.val B + (euclid a b - detours a b ps) * Real.log m ≤ F.val (tag a b T) := by
  have h : live T := by
    obtain ⟨x,hx⟩ := hb
    exact ⟨⟨0,hm⟩,f ⟨0,hm⟩ x,by rw [e]; exact hx⟩
  have E := byLabelAct a b ps f T
  simp_rw [e] at E
  change _ = outer (wire a b m) B at E
  have L := F.restrict _ _ (tagActive a b (labelsLive h ps)) (byLabelLocal a b ps f hf)
    (by rw [E]; exact activeOuter (activeWire _ _ hm) hb)
  rw [E,F.add _ _ (activeWire _ _ hm) hb,linePrice H a b hm] at L
  linarith [labelsPrice H a b h ps]

end
end AT14

import StackFinish
namespace AT14
noncomputable section

variable {m : ℕ} {s t : Shape}
def labelled (s : Shape) (m : ℕ) : List Site → Shape
  | [] => s
  | p::ps => .pair (.leg p m) (labelled s m ps)

open scoped Classical in
def attachLabels (T : Fin m → Arr s) : (ps : List Site) → Fin m → Arr (labelled s m ps)
  | [], i => T i
  | _::ps, i => fun x => if x.1 = i then attachLabels T ps i x.2 else 0

def putLabels (s : Shape) (i : Fin m) (x : Ix s) : (ps : List Site) → Ix (labelled s m ps)
  | [] => x
  | _::ps => (i,putLabels s i x ps)

def eraseLabels (s : Shape) (m : ℕ) : (ps : List Site) → Ix (labelled s m ps) → Ix s
  | [], x => x
  | _::ps, x => eraseLabels s m ps x.2

open scoped Classical in
def labelAt (s : Shape) (p : Site) (i : Fin m) :
    (ps : List Site) → Ix (labelled s m ps) → Fin m
  | [], _ => i
  | q::ps, x => if p = q then x.1 else labelAt s p i ps x.2

theorem erasePut (i : Fin m) (x : Ix s) (ps : List Site) :
    eraseLabels s m ps (putLabels s i x ps) = x := by
  induction ps <;> simp_all [eraseLabels,putLabels]

theorem labelPut (p : Site) (i : Fin m) (x : Ix s) (ps : List Site) :
    labelAt s p i ps (putLabels s i x ps) = i := by
  induction ps <;> simp_all [labelAt,putLabels]

theorem eraseLocal (s : Shape) (m : ℕ) (ps : List Site) :
    respects (s := s) (u := labelled s m ps) (eraseLabels s m ps) := by
  induction ps with
  | nil => exact fun _ _ _ h => h
  | cons _ _ ih => exact fun p _ _ h => ih p _ _ h.2

theorem labelLocal (s : Shape) (p : Site) (i j : Fin m) (ps : List Site)
    (x y : Ix (labelled s m ps)) (h : agrees p (labelled s m ps) x y) (hp : p ∈ ps) :
    labelAt s p i ps x = labelAt s p j ps y := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    by_cases e : p = q
    · simpa [labelAt,e] using h.1 e
    · simp only [labelAt,if_neg e]
      exact ih _ _ h.2 ((List.mem_cons.mp hp).resolve_left e)

theorem gridLabels (T : Fin m → Arr s) (i : Fin m) (ps : List Site)
    (f : Arr (labelled s m ps)) :
    grid _ (fun w => f w * attachLabels T ps i w) =
    grid s (fun x => f (putLabels s i x ps) * T i x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change grid (.pair (.leg p m) (labelled s m ps)) _ = _
    rw [grid,grid,fsumPick i]
    · simpa [attachLabels,putLabels] using ih (fun x => f (i,x))
    · intro j hj
      simp [attachLabels,hj,gridZero]

theorem labelsLive {T : Fin m → Arr s} (h : live T) (ps : List Site) :
    live (attachLabels T ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨i,x,hx⟩ := ih
    exact ⟨i,(i,x),by simpa [attachLabels] using hx⟩

def detours (a b : Site) (ps : List Site) :=
  (ps.map (fun z => euclid a z + euclid b z - euclid a b)).sum

theorem labelsPrice {F : ArrayValue} (H : BinaryWire F) (a b : Site)
    {T : Fin m → Arr s} (h : live T) (ps : List Site) :
    F.val (tag a b (attachLabels T ps)) ≤
    F.val (tag a b T) + detours a b ps * Real.log m := by
  induction ps with
  | nil =>
    change F.val (tag a b T) ≤ _
    simp [detours]
  | cons p ps ih =>
    have R : F.val (tag a b (attachLabels T (p::ps))) ≤
        F.val (extra a b p (attachLabels T ps)) := by
      apply localRead F (extraActive a b p (labelsLive h ps))
        (tagActive a b (labelsLive h (p::ps))) (fun y => (y.2.1,y.1,y.2.2))
      · exact fun _ _ _ e => ⟨e.2.1,e.1,e.2.2⟩
      · intro y
        simp [extra,tag,attachLabels,mul_ite]
    apply R.trans
    have E := euclidCopy H a b p (labelsLive h ps)
    simp only [detours,List.map_cons,List.sum_cons] at ih ⊢
    linarith

end
end AT14

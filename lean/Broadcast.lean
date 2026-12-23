import Arrays

namespace AT14

def wire (p q : Site) (n : ℕ) : Arr (.pair (.leg p n) (.leg q n)) :=
  fun x => if x.2.val = x.1.val then 1 else 0

def network (s : Shape) (o : Site) (n : ℕ) : List Site → Shape
  | [] => s
  | p::ps => .pair (.pair (.leg o n) (.leg p n)) (network s o n ps)

def supply {s : Shape} (A : Arr s) (o : Site) (n : ℕ) :
    (ps : List Site) → Arr (network s o n ps)
  | [] => A
  | p::ps => outer (wire o p n) (supply A o n ps)

def dataIx {s : Shape} {o : Site} {n : ℕ} :
    (ps : List Site) → Ix (network s o n ps) → Ix s
  | [], x => x
  | _::ps, x => dataIx ps x.2

theorem dataAgrees {s : Shape} {o p : Site} {n : ℕ} {ps : List Site}
    {x x' : Ix (network s o n ps)} (h : agrees p _ x x') :
    agrees p s (dataIx ps x) (dataIx ps x') := by
  induction ps with
  | nil => exact h
  | cons q qs ih => exact ih h.2

theorem pickWire {o p : Site} {n i : ℕ} (hi : i < n)
    (f : Fin n → ℚ) :
    grid (.pair (.leg o n) (.leg p n))
      (fun x => (if x.1.val = i then f x.2 else 0) * wire o p n x) = f ⟨i,hi⟩ := by
  simp only [grid,wire]
  have e (a : Fin n) :
      fsum n (fun b => (if a.val = i then f b else 0) *
        (if b.val = a.val then 1 else 0)) = if a.val = i then f a else 0 := by
    simpa only [mul_ite,mul_one,mul_zero] using
      fsumDelta n a.val a.isLt (fun b => if a.val = i then f b else 0)
  change fsum n (fun a => fsum n (fun b => (if a.val = i then f b else 0) * (if b.val = a.val then 1 else 0))) = _
  simp_rw [e]
  exact fsumDelta n i hi f

theorem supplyScale {s : Shape} (A B : Arr s) (o : Site) (n : ℕ) (ps : List Site)
    (x : Ix (network s o n ps)) :
    supply (fun a => B a * A a) o n ps x = B (dataIx ps x) * supply A o n ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [supply,outer,dataIx,ih]; ring

/-- Fixing just one common index at the hub selects each prescribed product.
    G is local and does not depend on the selected index. -/
theorem selector {s t : Shape} {ps : List Site} {F : ℕ → Kernel s t}
    (H : Factors ps F) (o : Site) (n : ℕ) :
    ∃ G : Kernel (network s o n ps) t, LocalMap G ∧
    ∃ pin : ℕ → Ix (network s o n ps) → ℚ,
      (∀ i x x', agrees o _ x x' → pin i x = pin i x') ∧
      ∀ (A : Arr s), ∀ i < n, act (fun y x => pin i x * G y x) (supply A o n ps) = act (F i) A := by
  induction H with
  | nil =>
    refine ⟨fun _ _ => 1,⟨[],Factors.nil⟩,fun _ _ => 1,fun _ _ _ _ => rfl,?_⟩
    intro A i _
    simp [supply]; rfl
  | @cons p ps L R hp _ ih =>
    obtain ⟨G,hG,pin,hpin,E⟩ := ih
    let top : Kernel (network s o n (p::ps)) t :=
      fun y x => L x.1.2.val y (dataIx ps x.2)
    let rest : Kernel (network s o n (p::ps)) t := fun y x => G y x.2
    have T : AtPort p top := by
      intro y y' x x' a b
      unfold top
      rw [b.1.2 rfl]
      exact hp _ _ _ _ _ a (dataAgrees b.2)
    have W : LocalMap rest := by
      obtain ⟨qs,B⟩ := hG
      suffices ∀ J : ℕ → Kernel (network s o n ps) t, Factors qs J →
          Factors (s := network s o n (p::ps)) qs (fun i y x => J i y x.2) from ⟨qs,this _ B⟩
      clear B
      intro J k
      induction k with
      | nil => exact Factors.nil
      | cons l _ ih' => exact Factors.cons (fun i y y' x x' a b => l i y y' _ _ a b.2) ih'
    refine ⟨_,localMul (localOne T) W,
      fun i x => if x.1.1.val = i then pin i x.2 else 0,?_,?_⟩
    · intro i x x' h
      dsimp only
      rw [h.1.1 rfl,hpin i _ _ h.2]
    · intro A i hi
      funext y
      let f (b : Fin n) := grid (network s o n ps) (fun z =>
        pin i z * (L b.val y (dataIx ps z) * G y z) * supply A o n ps z)
      have eq : act (s := network s o n (p::ps)) (t := t) (fun y x => (if x.1.1.val = i then pin i x.2 else 0) *
            (top y x * rest y x)) (supply A o n (p::ps)) y = f ⟨i,hi⟩ := by
        rw [← pickWire (o := o) (p := p) hi f]
        rw [act, supply]
        change grid (.pair (.leg o n) (.leg p n)) (fun u =>
          grid (network s o n ps) (fun z => (if u.1.val = i then pin i z else 0) *
            (L u.2.val y (dataIx ps z) * G y z) * (wire o p n u * supply A o n ps z))) = _
        apply congrArg (grid _)
        funext u
        by_cases h : u.1.val = i
        · simp only [if_pos h,f,← gridRight]
          apply congrArg (grid _)
          funext z
          ring
        · simp [h,gridZero]
      rw [eq]
      unfold f
      -- The new site factor depends on the original input data.
      -- Apply the selector statement to the weighted input.
      have e := congrFun (E (fun x => L i y x * A x) i hi) y
      simp only [act,supplyScale] at e
      simp only [act]
      convert e using 1
      · apply congrArg (grid _); funext z; ring
      · apply congrArg (grid _); funext z; ring

theorem broadcast {s t : Shape} {ps : List Site} {F : ℕ → Kernel s t}
    (H : Factors ps F) (A : Arr s) (o : Site) (n : ℕ) (w : ℕ → ℚ) :
    ∃ M : Kernel (network s o n ps) t, LocalMap M ∧
      act M (supply A o n ps) = fun y => total n (fun i => w i * act (F i) A y) := by
  obtain ⟨G,hG,pin,hpin,E⟩ := selector H o n
  let B : Kernel (network s o n ps) t := fun _ x => total n (fun i => w i * pin i x)
  have b : AtPort o B := by
    intro y y' x x' _ h
    exact totalExt (fun i _ => by rw [hpin i _ _ h])
  refine ⟨_,localMul (localOne b) hG,?_⟩
  funext y
  let V := supply A o n ps
  calc
    _ = grid _ (fun x => total n (fun i => w i * (pin i x * G y x * V x))) := by
      apply congrArg (grid _)
      funext x
      change total n (fun i => w i * pin i x) * G y x * V x = _
      rw [mul_comm _ (V x),mul_comm _ (G y x),← totalScale,← totalScale]
      exact totalExt (fun _ _ => by ring)
    _ = _ := by
      rw [gridTotal]
      apply totalExt
      intro i hi
      dsimp only
      rw [gridScale, ← E A i hi]
      rfl

end AT14

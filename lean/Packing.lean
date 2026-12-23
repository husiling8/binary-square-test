import CopyProof
import Mathlib.Data.Fin.Basic

namespace AT14
open scoped Classical

theorem localRead (F : ArrayValue) {s t : Shape} {A : Arr s} {B : Arr t}
    (ha : Active A) (hb : Active B) (f : Ix t → Ix s)
    (h : ∀ p y y', agrees p t y y' → agrees p s (f y) (f y'))
    (e : ∀ y, A (f y) = B y) : F.val B ≤ F.val A := by
  have E := (evaluate (t := t) A f).trans (funext e)
  rw [← E]
  apply F.restrict _ _ ha
  · exact ⟨_,deltaFactors s f id h (fun _ _ _ q => q)⟩
  · rw [E]; exact hb

variable {m n : ℕ} {s t : Shape}

/-- Mixed-radix indexing as in Mathlib.Logic.Equiv.Fin.Basic, finProdFinEquiv.
    Only the Fin primitives are needed in this project. -/
def packIx (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨j.val + n*i.val, by
    rw [Nat.add_comm,Nat.mul_comm n]
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h⟩

theorem packDiv (i : Fin m) (j : Fin n) : (packIx i j).divNat = i := by
  apply Fin.ext
  change (j.val+n*i.val)/n = i.val
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt j.isLt,Nat.zero_add]

theorem packMod (i : Fin m) (j : Fin n) : (packIx i j).modNat = j := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt j.isLt)

theorem packBoth (i : Fin (m*n)) : packIx i.divNat i.modNat = i :=
  Fin.ext (Nat.mod_add_div _ _)

theorem packEqual {i i' : Fin m} {j j' : Fin n} :
    packIx i j = packIx i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro E
    exact ⟨by simpa only [packDiv] using congrArg Fin.divNat E,
      by simpa only [packMod] using congrArg Fin.modNat E⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem splitEqual {i j : Fin (m*n)} :
    i.divNat = j.divNat ∧ i.modNat = j.modNat ↔ i = j := by
  rw [← packEqual,packBoth,packBoth]

theorem wireEq (a b : Site) (i j : Fin m) :
    wire a b m (i,j) = if i = j then 1 else 0 := by
  simp [wire,Fin.ext_iff,eq_comm]

theorem wireSmall (F : ArrayValue) (a b : Site) (hm : 0 < m) (h : m ≤ n) :
    F.val (wire a b m) ≤ F.val (wire a b n) := by
  apply localRead F (activeWire a b (lt_of_lt_of_le hm h)) (activeWire a b hm)
    (fun x => (Fin.castLE h x.1, Fin.castLE h x.2))
  · intro p y y' g
    exact ⟨fun e => congrArg (Fin.castLE h) (g.1 e),fun e => congrArg (Fin.castLE h) (g.2 e)⟩
  · intro y; rfl

theorem wireProduct (F : ArrayValue) (a b : Site) (hm : 0 < m) (hn : 0 < n) :
    F.val (wire a b (m*n)) = F.val (wire a b m) + F.val (wire a b n) := by
  have M := activeWire a b hm
  have N := activeWire a b hn
  have V := activeWire a b (Nat.mul_pos hm hn)
  rw [← F.add _ _ M N]
  apply le_antisymm
  · apply localRead F (activeOuter M N) V
      (fun x => ((x.1.divNat,x.2.divNat),(x.1.modNat,x.2.modNat)))
    · intro p y y' g
      exact ⟨⟨fun e => congrArg Fin.divNat (g.1 e),fun e => congrArg Fin.divNat (g.2 e)⟩,
        ⟨fun e => congrArg Fin.modNat (g.1 e),fun e => congrArg Fin.modNat (g.2 e)⟩⟩
    · rintro ⟨i,j⟩
      simp only [outer,wireEq,← splitEqual (i := i) (j := j)]
      split_ifs <;> simp_all
  · apply localRead F V (activeOuter M N)
      (fun x => (packIx x.1.1 x.2.1,packIx x.1.2 x.2.2))
    · intro p y y' g
      exact ⟨fun e => congrArg₂ packIx (g.1.1 e) (g.2.1 e),
        fun e => congrArg₂ packIx (g.1.2 e) (g.2.2 e)⟩
    · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩
      simp only [outer,wireEq,packEqual]
      split_ifs <;> simp_all

def packData (T : Fin m → Arr s) (U : Fin n → Arr t) (i : Fin (m*n)) :
    Arr (.pair s t) := outer (T i.divNat) (U i.modNat)

def live (T : Fin m → Arr s) := ∃ i, Active (T i)

theorem packLive {T : Fin m → Arr s} {U : Fin n → Arr t} (h : live T) (k : live U) :
    live (packData T U) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨packIx i j, ?_⟩
  unfold packData
  rw [packDiv,packMod]
  exact activeOuter hi hj

theorem tagActive (a b : Site) {T : Fin m → Arr s} (h : live T) :
    Active (tag a b T) := by
  obtain ⟨i,d,hd⟩ := h
  exact ⟨((i,i),d),by simp [tag,wire,hd]⟩

theorem extraActive (a b z : Site) {T : Fin m → Arr s} (h : live T) :
    Active (extra a b z T) := by
  obtain ⟨i,d,hd⟩ := h
  exact ⟨(i,(i,i),d),by simp [extra,tag,wire,hd]⟩

theorem splitWire (a b : Site) (i j : Fin (m*n)) :
    wire a b (m*n) (i,j) =
      wire a b m (i.divNat,j.divNat) * wire a b n (i.modNat,j.modNat) := by
  simp only [wireEq,← splitEqual (i := i) (j := j)]
  split_ifs <;> simp_all

theorem tagPack (F : ArrayValue) (a b : Site) {T : Fin m → Arr s} {U : Fin n → Arr t}
    (h : live T) (k : live U) : F.val (tag a b (packData T U)) ≤
      F.val (tag a b T) + F.val (tag a b U) := by
  have X := tagActive a b h
  have Y := tagActive a b k
  rw [← F.add _ _ X Y]
  apply localRead F (activeOuter X Y) (tagActive a b (packLive h k))
    (fun x => (((x.1.1.divNat,x.1.2.divNat),x.2.1),((x.1.1.modNat,x.1.2.modNat),x.2.2)))
  · intro p y y' g
    exact ⟨⟨⟨fun e => congrArg Fin.divNat (g.1.1 e),fun e => congrArg Fin.divNat (g.1.2 e)⟩,
        g.2.1⟩,⟨⟨fun e => congrArg Fin.modNat (g.1.1 e),fun e => congrArg Fin.modNat (g.1.2 e)⟩,g.2.2⟩⟩
  · rintro ⟨⟨i,j⟩,x,y⟩
    simp only [outer,tag,packData]
    rw [splitWire a b i j]
    ring

theorem extraPack (F : ArrayValue) (a b z : Site) {T : Fin m → Arr s} {U : Fin n → Arr t}
    (h : live T) (k : live U) : F.val (extra a b z T) + F.val (extra a b z U) ≤
      F.val (extra a b z (packData T U)) := by
  have X := extraActive a b z h
  have Y := extraActive a b z k
  rw [← F.add _ _ X Y]
  apply localRead F (extraActive a b z (packLive h k)) (activeOuter X Y)
    (fun x => (packIx x.1.1 x.2.1,(packIx x.1.2.1.1 x.2.2.1.1,
      packIx x.1.2.1.2 x.2.2.1.2),x.1.2.2,x.2.2.2))
  · intro p y y' g
    exact ⟨fun e => congrArg₂ packIx (g.1.1 e) (g.2.1 e),
      ⟨fun e => congrArg₂ packIx (g.1.2.1.1 e) (g.2.2.1.1 e),
       fun e => congrArg₂ packIx (g.1.2.1.2 e) (g.2.2.1.2 e)⟩,
      g.1.2.2,g.2.2.2⟩
  · rintro ⟨⟨l,⟨i,j⟩,x⟩,r,⟨u,v⟩,y⟩
    have E : (show Ix (.leg z (m*n)) from packIx l r) = packIx i u ↔ l = i ∧ r = u := packEqual
    simp only [extra,outer,tag,packData,E,packDiv,packMod]
    rw [splitWire a b (packIx i u) (packIx j v),packDiv,packDiv,packMod,packMod]
    by_cases e : l = i <;> by_cases f : r = u <;> simp [e,f]
    ring

end AT14

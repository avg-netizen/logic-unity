import LogicUnity.CrossRepo.JointPinsFullLimitReplace

/-!
Exact comparison of two placements of a single name

When one placement is below another, change the first differing
position and repeat. Pointwise minima handle the general case.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}

def switchAt (l : ∀ x, e x ≤ d x) (a : X) : X ↪o Y :=
  OrderEmbedding.ofStrictMono (fun x => if x ≤ a then e x else d x) (by
    intro x y h
    dsimp only
    by_cases u : y ≤ a
    · rw [if_pos u,if_pos (h.le.trans u)]
      exact e.strictMono h
    rw [if_neg u]
    split
    · exact (e.strictMono h).trans_le (l y)
    exact d.strictMono h)

theorem relocate_le (x : State X) (e d : X ↪o Y) (l : ∀ b, e b ≤ d b)
    (u : ∀ b ∈ active z x, e b = d b) : Twin z (map e x) (map d x) := by
  let T (q : X ↪o Y) := x.1.filter (fun a => e a ≠ q a)
  suffices ∀ k : ℕ, ∀ q : X ↪o Y, (T q).card = k → (∀ b, e b ≤ q b) →
      (∀ b ∈ active z x, e b = q b) → Twin z (map e x) (map q x) from
    this _ d rfl l u
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q t le eq
    by_cases w : (T q).Nonempty
    · let a := (T q).min' w
      have am : a ∈ T q := Finset.min'_mem _ _
      obtain ⟨m,ne⟩ := Finset.mem_filter.mp am
      let r := switchAt le a
      have E (b) : r b = if b ≤ a then e b else q b := rfl
      have mem : ∀ b ∈ T r, b ∈ T q := by
        intro b z'
        obtain ⟨p,s'⟩ := Finset.mem_filter.mp z'
        rw [E] at s'
        split at s'
        · exact False.elim (s' rfl)
        exact Finset.mem_filter.mpr ⟨p,s'⟩
      have na : a ∉ T r := fun y => (Finset.mem_filter.mp y).2
        (by rw [E,if_pos le_rfl])
      have lt : (T r).card < k := by
        rw [←t]
        exact Finset.card_lt_card ⟨mem,fun z' => na (z' am)⟩
      refine (ih _ lt r rfl ?_ ?_).trans ?_
      · intro b
        rw [E]
        split
        · exact le_rfl
        exact le b
      · intro b p
        rw [E]
        split
        · rfl
        exact eq b p
      have o : r a < q a := by rw [E,if_pos le_rfl];exact (le a).lt_of_ne ne
      apply replace_one z m o
      · intro b p b'
        rw [E]
        split
        next cb =>
          by_contra n'
          have : a ≤ b := Finset.min'_le _ _ (show b ∈ T q from Finset.mem_filter.mpr ⟨p,n'⟩)
          exact b' (cb.antisymm this)
        rfl
      exact fun care => ne (eq a ((mem_active z).mpr ⟨m,care⟩))
    have h : x.1.map e.toEmbedding = x.1.map q.toEmbedding :=
      image_eq fun a ha => by_contra fun ne => w ⟨a,Finset.mem_filter.mpr ⟨ha,ne⟩⟩
    rw [map,map,h]
    exact twin_self _ _

def low (e d : X ↪o Y) : X ↪o Y :=
  OrderEmbedding.ofStrictMono (fun b => min (e b) (d b)) (by
    intro a b l
    exact lt_min ((min_le_left _ _).trans_lt (e.strictMono l))
      ((min_le_right _ _).trans_lt (d.strictMono l)))

theorem relocate (l : ∀ a ∈ active z x, e a = d a) :
    Twin z (map e x) (map d x) := by
  have h (a) (ha : a ∈ active z x) : low e d a = e a := min_eq_left (l a ha).le
  exact (relocate_le z x (low e d) e (fun _ => min_le_left _ _) h).symm.trans
    (relocate_le z x (low e d) d (fun _ => min_le_right _ _) fun a m => (h a m).trans (l a m))

theorem exact_support (e d : X ↪o Y) (x : State X) :
    Twin z (map e x) (map d x) ↔ ∀ a ∈ active z x, e a = d a :=
  ⟨Twin.agree,relocate z⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.relocate_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.relocate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.exact_support

import LogicUnity.CrossRepo.JointPinsFullLimitWidth

/-!
The orbit gives exact cuts in the raw comparison

These cuts need no zero assumption on the first critical point.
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


theorem bounded_by_essential (v : n < ax m) :
    n < ax i ↔ ∀ j < m, Care z n j → j < i := by
  refine ⟨fun l j _ c => lt_of_not_ge (fun r =>
    care_above z (l.trans_le ((kappa_strictMono _ _).monotone r)) c),?_⟩
  intro h
  by_contra! l
  have w : ∃ k, n < ax k := ⟨m,v⟩
  let k := Nat.find w
  have u : n < ax k := Nat.find_spec w
  have q : k ≤ m := Nat.find_min' w v
  have ik : i < k := (kappa_strictMono D z).lt_iff_lt.mp (l.trans_lt u)
  have t : ax (k-1) ≤ n := le_of_not_gt (Nat.find_min w (show k-1 < k by omega))
  have g : n < ax (k-1+1) := by rwa [Nat.sub_add_cancel (by omega)]
  have j := h (k-1) (by omega) (care_last z t g)
  omega

theorem pos_iff (m : a ∈ F) (b : X) : pos F a < pos F b ↔ a < b :=
  ⟨fun h => lt_of_not_ge (fun l => h.not_ge (pos_mono _ l)),pos_less m⟩

theorem below_pos (v : Bounded z x) (a : X) :
    x.2 < ax (pos x.1 a) ↔ ∀ b ∈ active z x, b < a := by
  rw [bounded_by_essential z v]
  constructor
  · intro h b t
    obtain ⟨w,l⟩ := (mem_active z).mp t
    exact (pos_iff w _).mp (h _ (pos_lt w) l)
  intro h j r t
  obtain ⟨b,w,rfl⟩ := exists_pos r
  exact pos_less w (h b ((mem_active z).mpr ⟨w,t⟩))

def single (z : D.A) (a : X) : State X := ({a},kappa D z 0)

theorem grow_single (a : X) (F : Finset X) :
    grow z F (single z a) = (insert a F,ax (pos (insert a F) a)) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [empty,pos_left le_rfl]
    simp [pos,single]
  | insert b F h ih =>
    rw [insert_any,ih]
    by_cases p : b = a
    · subst b
      rw [present z (Finset.mem_insert_self _ _),Finset.insert_idem]
    have l : b ∉ insert a F := by simp [p,h]
    rw [fresh z l,base,Finset.insert_comm a b,new_pos l (Finset.mem_insert_self _ _)]

theorem cut (a : X) (v : Bounded z x) :
    Less z x (single z a) ↔ ∀ b ∈ active z x, b < a := by
  have l : (grow z (insert a x.1) x).1 = insert a x.1 := by
    rw [support,Finset.union_eq_left.mpr (Finset.subset_insert _ _)]
  have h := below_pos z ((bounded_grow z (insert a x.1) x).mpr v) a
  rw [active_grow,l] at h
  have p : (single z a).1 ⊆ insert a x.1 :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  rw [common z (Finset.subset_insert a _) p,grow_single,Finset.insert_idem]
  exact h

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.bounded_by_essential
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pos_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.below_pos
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.grow_single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.cut

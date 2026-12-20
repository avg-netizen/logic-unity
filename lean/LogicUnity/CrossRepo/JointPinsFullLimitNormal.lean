import LogicUnity.CrossRepo.JointPinsFullLimitAxis
import LogicUnity.CrossRepo.JointPinsFullLimitUniversal

/-!
Normality of the canonical predilator

Each original orbit point is the one-coordinate name at that position.
These names characterize the cuts determined by support on every order.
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
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
variable {z} {o : Obj z X} {v₀ : State (Room X)}
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)
variable {k l : ℕ}
variable {E : Predilator} {g : ℕ → E.obj ℕ}

theorem one_bounded (z : D.A) (a : X) : Bounded z (single z a) := by
  change kappa D z 0 < kappa D z ({a} : Finset X).card
  rw [Finset.card_singleton]
  exact kappa_strictMono _ _ Nat.zero_lt_one

def axis (z : D.A) (a : X) := direct (one_bounded z a)

theorem single_map (z : D.A) (e : X ↪o Y) (a : X) :
    map e (single z a) = single z (e a) := by
  change (({a} : Finset X).map e.toEmbedding,kappa D z 0) = _
  rw [Finset.map_singleton]
  rfl

theorem axis_map (z : D.A) (e : X ↪o Y) (a : X) :
    relabel z e (axis z a) = axis z (e a) := by
  rw [axis,axis,direct_map,direct_eq,single_map]
  exact twin_self _ _

theorem axis_supp (z : D.A) (a : X) : supp (axis z a) = {a} := by
  rw [axis,direct_supp]
  refine Finset.Subset.antisymm (active_sub z _) (Finset.singleton_subset_iff.mpr ?_)
  rw [mem_active]
  have l : pos ({a} : Finset X) a = 0 := by simp [pos]
  exact ⟨Finset.mem_singleton_self _,by
    change Care z (kappa D z 0) (pos ({a} : Finset X) a)
    rw [l]
    exact care_last z le_rfl (kappa_strictMono _ _ Nat.zero_lt_one)⟩

theorem normal (o : Obj z X) (a : X) :
    o < axis z a ↔ ∀ b ∈ supp o, b < a := by
  conv_lhs => lhs;rw [←name_rep o]
  rw [axis,direct,name_lt]
  change Less z (rep o).val (map (pinAt X) (single z a)) ↔ _
  rw [single_map,cut z _ (rep o).property.1,←pinned]
  constructor
  · intro h b t
    exact (pinAt X).lt_iff_lt.mp (h (pinAt X b) (Finset.mem_map.mpr ⟨_,t,rfl⟩))
  intro h b t
  obtain ⟨c,u,rfl⟩ := Finset.mem_map.mp t
  exact (pinAt X).strictMono (h c u)

theorem axis_strict (z : D.A) : StrictMono (axis (X:=X) z) := by
  intro a b l
  rw [normal,axis_supp]
  exact fun x h => (Finset.mem_singleton.mp h).trans_lt l

variable (z) in
theorem anchor_axis (i : ℕ) : anchor z (ax i) = axis z i := by
  have v : ax i < ax (i+1) := kappa_strictMono D z (Nat.lt_succ_self _)
  rw [anchor_at v,axis,direct_eq]
  have q := twin_grow z (Finset.range (i+1)) (single z i)
  have h := Nat.lt_succ_self i
  rw [grow_single,Finset.insert_eq_of_mem (Finset.mem_range.mpr h),
    Faces.range_pos _ _ h] at q
  exact q

theorem initial_segment (e : X ↪o Y) (a : Y)
    (v : ∀ y, y ∈ Set.range e ↔ y < a) (o : Obj z Y) :
    o ∈ Set.range (relabel z e) ↔ o < axis z a := by
  rw [relabel_range,normal]
  simp only [v]

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.axis_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.axis_supp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.normal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.axis_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.anchor_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.initial_segment

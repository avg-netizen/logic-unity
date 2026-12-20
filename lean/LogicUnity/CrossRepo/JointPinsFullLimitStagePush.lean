import LogicUnity.CrossRepo.JointPinsFullLimitStageTransport
import LogicUnity.CrossRepo.JointPinsFullLimitMap

/-!
Changing the indexing order preserves the colimit construction.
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
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}
namespace Insertion
variable (s : Insertion P) {t : Finset X × P}
theorem send_map (e : X ↪o Y) (F G : Finset X) (p : P) :
    (s.diagram Y).send (F.map e.toEmbedding) (G.map e.toEmbedding) p =
      (s.diagram X).send F G p := by
  induction G using Finset.induction_on with
  | empty => simp [diagram]
  | insert a G _ ih =>
    rw [Finset.map_insert,s.action_eq,s.action_eq,ih,←Finset.map_union]
    change (if e a ∈ (G ∪ F).map e.toEmbedding then _ else s.jump (pos _ (e a)) _) = _
    have r : e a ∈ (G ∪ F).map e.toEmbedding ↔ a ∈ G ∪ F := by simp [Finset.mem_map]
    simp only [pos_map,r]

theorem push_ok (e : X ↪o Y) : (s.diagram X).Unary
    (fun F p => (s.diagram Y).put (F.map e.toEmbedding) p) := by
  intro F G l p
  dsimp only
  rw [←s.send_map e]
  exact (s.diagram Y).move (Finset.map_subset_map.mpr l) _

noncomputable def push (e : X ↪o Y) : (s.diagram X).Total → (s.diagram Y).Total :=
  (s.push_ok e).desc

theorem push_put (e : X ↪o Y) (F : Finset X) (p : P) :
    s.push e ((s.diagram X).put F p) = (s.diagram Y).put (F.map e.toEmbedding) p :=
  (s.push_ok e).put _ _

theorem push_inj (e : X ↪o Y) (h : (s.diagram Y).Cancel) : Function.Injective (s.push e) := by
  intro x y u
  obtain ⟨F,p,q,rfl,rfl⟩ := (s.diagram X).together (s.diagram X) x y
  rw [push_put,push_put] at u
  exact congrArg ((s.diagram X).put F) ((s.diagram Y).injective h _ u)

theorem push_id (x : (s.diagram X).Total) : s.push (idEmb X) x = x := by
  obtain ⟨F,p,rfl⟩ := (s.diagram X).full x
  rw [push_put]
  exact congrArg (fun G => (s.diagram X).put G p) (by ext i; simp [idEmb])

theorem push_comp (e : X ↪o Y) (d : Y ↪o Z) (x : (s.diagram X).Total) :
    s.push d (s.push e x) = s.push (compEmb d e) x := by
  obtain ⟨F,p,rfl⟩ := (s.diagram X).full x
  rw [push_put,push_put,push_put,Finset.map_map]
  rfl

end Insertion

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.send_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.push_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.push_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.push_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Insertion.push_comp

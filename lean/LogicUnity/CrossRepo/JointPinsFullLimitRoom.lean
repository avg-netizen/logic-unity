import LogicUnity.CrossRepo.JointPinsFullLimitRelocate
import LogicUnity.CrossRepo.RnDilatorIteratedCollapse

/-!
Finite space for inessential positions

Use the end of each block as its real coordinate. The earlier points
allow any finite number of extra positions, including when the base
order is discrete. A terminal block handles trailing unused positions.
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
variable {Z : Type*} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)

abbrev Room (X : Type v) := WithTop X ×ₗ WithTop ℕ

def fence (x : WithTop X) : Room X := toLex (x,⊤)

def pinAt (X : Type v) [LinearOrder X] : X ↪o Room X :=
  OrderEmbedding.ofStrictMono (fun x => fence ↑x) (fun _ _ l =>
    Prod.Lex.lt_iff.mpr (.inl (WithTop.coe_lt_coe.mpr l)))

def widen (e : X ↪o Y) : Room X ↪o Room Y :=
  OrderEmbedding.ofStrictMono
    (fun v => toLex (e.withTopMap (ofLex v).1,(ofLex v).2)) (by
      intro a b h
      rcases Prod.Lex.lt_iff.mp h with t|⟨u,v⟩
      · exact Prod.Lex.lt_iff.mpr (.inl (e.withTopMap.strictMono t))
      exact Prod.Lex.lt_iff.mpr (.inr ⟨congrArg e.withTopMap u,v⟩))

theorem widen_fence (e : X ↪o Y) (x : WithTop X) :
    widen e (fence x) = fence (e.withTopMap x) := rfl

theorem widen_pin (e : X ↪o Y) (x : X) : widen e (pinAt X x) = pinAt Y (e x) := rfl

theorem top_fence (a : Room X) : a ≤ fence ⊤ := by
  rcases (show (ofLex a).1 ≤ ⊤ from le_top).eq_or_lt with h|h
  · exact Prod.Lex.le_iff.mpr (.inr ⟨h,le_top⟩)
  exact Prod.Lex.le_iff.mpr (.inl h)

theorem fence_le {p q : WithTop X} : fence p ≤ fence q ↔ p ≤ q := by
  rw [Prod.Lex.le_iff]
  exact ⟨fun t => t.elim le_of_lt (fun l => l.1.le),
    fun t => t.lt_or_eq.imp_right (fun u => ⟨u,le_rfl⟩)⟩

theorem widen_id (X : Type) [LinearOrder X] : widen (idEmb X) = idEmb (Room X) := by
  ext v
  let p := (ofLex v).1
  have h : (idEmb X).withTopMap p = p := by cases p <;> rfl
  exact congrArg (fun x => toLex (x,(ofLex v).2)) h

theorem widen_comp {A B C : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]
    (g : B ↪o C) (f : A ↪o B) :
    widen (compEmb g f) = compEmb (widen g) (widen f) := by
  apply DFunLike.ext
  intro v
  let p := (ofLex v).1
  have h : (compEmb g f).withTopMap p = g.withTopMap (f.withTopMap p) := by
    cases p <;> rfl
  exact congrArg (fun x => toLex (x,(ofLex v).2)) h

theorem wf_room [WellFoundedLT X] : WellFoundedLT (Room X) := by infer_instance

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.widen_pin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.top_fence
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.fence_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.widen_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.widen_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.wf_room

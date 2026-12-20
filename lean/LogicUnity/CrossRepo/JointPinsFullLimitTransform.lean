import LogicUnity.CrossRepo.JointPinsFullLimitNoExtra

/-!
Maps of pointed actions induce natural embeddings

Only the actions of the u-words must be intertwined. Identity and
composition follow by uniqueness on the distinguished points.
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
universe w'
variable {D' : EmbeddingAlgebra.{0,w'} ℕ} {z' : D'.A} {r₀ : ℕ → ℕ}

structure Intertwines (z : D.A) (z' : D'.A) (r : ℕ → ℕ) : Prop where
  mono : StrictMono r
  eqn (i n : ℕ) : r (step z i n) = step z' i (r n)

namespace Intertwines
variable (v : Intertwines z z' r₀)
include v

theorem face : Faces z (pred z') (anchor z' ∘ r₀) := by
  refine ⟨(anchor_mono z').comp v.mono,fun i n => ?_⟩
  change relabel z' (skipEmb i) (anchor z' (r₀ n)) = anchor z' (r₀ (step z i n))
  rw [anchor_step,v.eqn]

noncomputable def induce (v : Intertwines z z' r₀) (X : Type) [LinearOrder X] :
    Obj z X ↪o Obj z' X := OrderEmbedding.ofStrictMono _ v.face.pull_strict

theorem at_anchor (n : ℕ) :
    v.induce ℕ (anchor z n) = anchor z' (r₀ n) := v.face.on_anchor n

theorem natural (e : X ↪o Y) (x : Obj z X) :
    v.induce Y (relabel z e x) = relabel z' e (v.induce X x) :=
  v.face.natural e x

theorem supports (x : Obj z X) : supp (v.induce X x) = supp x := v.face.pull_supp x

theorem transfers (h : CountableTest z') : CountableTest z := by
  apply (countable_iff _).mpr
  exact v.face.forced fun X _ _ => preserves h

omit v in
theorem identity (z : D.A) : Intertwines z z id := ⟨strictMono_id,fun _ _ => rfl⟩

omit v in
theorem id_apply (x : Obj z X) : (identity z).induce X x = x :=
  congrFun (congrFun (congrFun (rigid (identity z).face.extends_lift) X) _) x

universe w''
variable {D'' : EmbeddingAlgebra.{0,w''} ℕ} {z'' : D''.A} {r₁ : ℕ → ℕ}

theorem then_map (v' : Intertwines z' z'' r₁) : Intertwines z z'' (r₁ ∘ r₀) :=
  ⟨v'.mono.comp v.mono,fun i n => by simp only [Function.comp_apply,v.eqn,v'.eqn]⟩

theorem comp_apply (v' : Intertwines z' z'' r₁) (x : Obj z X) :
    (v.then_map v').induce X x = v'.induce X (v.induce X x) := by
  let u : Family z (pred z'') := fun Y _ o => v'.induce Y (v.induce Y o)
  have h : Extends z (pred z'') (anchor z'' ∘ (r₁ ∘ r₀)) u := by
    constructor
    · intro i
      dsimp [u]
      rw [v.at_anchor,v'.at_anchor]
    intro Y Z _ _ e o
    dsimp [u]
    rw [v.natural,v'.natural]
    rfl
  exact congrFun (congrFun (congrFun ((v.then_map v').face.unique h).symm X) _) x
end Intertwines

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Intertwines.face
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Intertwines.at_anchor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Intertwines.natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Intertwines.supports
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Intertwines.transfers
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Intertwines.id_apply
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Intertwines.comp_apply

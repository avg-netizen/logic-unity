import LogicUnity.CrossRepo.CodexRecoverRoot
import LogicUnity.CrossRepo.JointPinsWellorderExtensionTests

/-!
# Reflecting every mixed application at the same smaller point

If a moves x, then for one t<x the whole order profile at x on words
a·b, together with the input itself, is the order profile at t on the
corresponding b. There are no restrictions on the number of words.
-/

namespace LogicUnity.CrossRepo.CodexRecoverSample

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile CodexRecoverDivision CodexRecoverRoot
open DotRecoverFullActualOrbitIff
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows (Value)
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'

def push (a : Code) : Option Code → Option Code := Option.map (.app a)

noncomputable abbrev output (z : Self ho) (b : Option Code) := (actualCore z).act b

theorem push_some (z : Self ho) (a b : Code) (x : O) :
    output z (push a (some b)) x = atPoint z (.app a b) x := rfl

theorem some_act (z : Self ho) (b : Code) (x : O) :
    output z (some b) x = atPoint z b x := rfl

theorem push_act (z : Self ho) (a : Code) (b : Option Code) (x : O) :
    output z (push a b) (atPoint z a x) = atPoint z a (output z b x) := by
  cases b with
  | none => rfl
  | some b => exact CodexRecoverProfile.braid z _ _ _

theorem push_value (z : Self ho) (a : Code) (x : O) (b : Option Code) :
    Value (word z a) x (output z b) (output z (push a b) x) := by
  cases b with
  | none => exact Value.refl (word z a) x
  | some b =>
    obtain ⟨d,l,h⟩ := (data z).both x (atPoint z (.app a b) x)
    let cap := gamma Alg z d
    let g := word z a
    let p : Set.Iio (Horizon.index g.val cap) :=
      ⟨x,l.trans_le (Horizon.index_strict g.val).le_apply⟩
    let q : Set.Iio (Horizon.index g.val cap) :=
      ⟨atPoint z (.app a b) x,h.trans_le (Horizon.index_strict g.val).le_apply⟩
    letI : Nonempty (Set.Iio cap) := ⟨x,l⟩
    exact ⟨cap,inferInstance,p,q,rfl,rfl,OrdinalTest.large g (word z b) p q rfl⟩

def Sample (z : Self ho) (a : Code) (x t : O) : Prop :=
  ∀ b c : Option Code, output z (push a b) x < output z (push a c) x ↔ output z b t < output z c t

theorem Sample.eq {z : Self ho} {a : Code} {x t : Set.Iio o} (s : Sample z a x t)
    (b c : Option Code) :
    output z (push a b) x = output z (push a c) x ↔ output z b t = output z c t := by
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,s b c,s c b]
  simp

theorem sampled (z : Self ho) (a : Code) (x : O) :
    Seed (word z a) x (Sample z a x) := by
  letI : _root_.Countable Code := words_countable
  apply (Seed.all_iff _ (fun b t => ∀ c, output z (push a b) x < output z (push a c) x ↔
    output z b t < output z c t)).mpr
  intro b
  apply (Seed.all_iff _ (fun c t => output z (push a b) x < output z (push a c) x ↔
    output z b t < output z c t)).mpr
  intro c
  have h := (push_value z a x b).lt (word z a) (push_value z a x c)
  by_cases l : output z (push a b) x < output z (push a c) x
  · exact (h.mp l).mono _ fun _ r => iff_of_true l r
  · exact ((Seed.not_iff _).mpr (mt h.mpr l)).mono _ fun _ r => iff_of_false l r

theorem sample_below (z : Self ho) (a : Code) {x d : O} (l : x < atPoint z a d) :
    ∃ t < d, Sample z a x t :=
  ((seed_below (word z a) l).both _ (sampled z a x)).witness _

#print axioms sampled
#print axioms sample_below
end LogicUnity.CrossRepo.CodexRecoverSample

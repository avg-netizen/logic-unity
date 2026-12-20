import LogicUnity.CrossRepo.JointPinsWellorderDilatorPair

/-!
# The sampled well-founded part is closed under dilators

No well-foundedness of the full extender or of an uncountable
system of samples is assumed. In fact the projected comparison
preserves every adjacent inequality of the original chain.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open RnDilatorIteratedCollapse (Predilator Dilator Trace normalForm_exists_unique compEmb)
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]
variable {σ τ : Type} [LinearOrder σ] [LinearOrder τ]
variable {p q : Set.Iio o}

theorem Preserves.dilator (h : Preserves z X) (P : Dilator) [Countable (RnDilatorIteratedCollapse.Trace P.toPredilator)] :
    Preserves z (P.obj X) := by
  intro f x m
  choose t w u using fun i => trace_seed z P.toPredilator (x i) (f i)
  let S := fun i => Fin (t i).val.1
  obtain ⟨Z,jZ,wZ,_,v,b⟩ := h.profiles z x S (fun i a => w i a)
  have l (i) : StrictMono (v i) := by
    obtain ⟨a,_,e⟩ := (b i i).witness z
    exact e.first.strict (w i a).strictMono
  let d := fun i => OrderEmbedding.ofStrictMono (v i) (l i)
  let y := fun i => P.map (d i) (t i).val.2
  have r (i) : y (i+1) < y i := by
    have k := Terms.pair_and z (b (i+1) i) (Pair.reverse z (m i))
    obtain ⟨a,c,⟨ea,e,l⟩,ec⟩ := ((k.first z (u (i+1))).last z (u i)).witness z
    exact (e.dilator (r:=d (i+1)) (s:=d i) P.toPredilator _ _).mp
      (ea.trans_lt (l.trans_eq ec.symm))
  exact (wellFounded_iff_isEmpty_descending_chain.mp (P.preserves_wf wZ.wf)).false ⟨y,r⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Preserves.dilator

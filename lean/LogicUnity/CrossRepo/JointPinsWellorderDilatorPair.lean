import LogicUnity.CrossRepo.JointPinsWellorderFactorProfiles

/-!
# Predilator comparisons at sampled supports

Countability of the trace lets the shape at each seed be chosen
before any adjacent pair of supports is compared.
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

theorem SameOrder.dilator {f : σ ↪o X} {g : τ ↪o X} {r : σ ↪o Y} {s : τ ↪o Y}
    (h : SameOrder (Sum.elim f g) (Sum.elim r s))
    (P : Predilator) (u : P.obj σ) (v : P.obj τ) :
    P.map f u < P.map g v ↔ P.map r u < P.map s v := by
  obtain ⟨Z,w,a,b,e,d,af,bg,ar,bs⟩ := h.factor
  rw [←af,←bg,←ar,←bs]
  change P.map (compEmb e a) u < P.map (compEmb e b) v ↔
    P.map (compEmb d a) u < P.map (compEmb d b) v
  rw [P.map_comp,P.map_comp,P.map_comp,P.map_comp,
    (P.map e).lt_iff_lt,(P.map d).lt_iff_lt]

theorem trace_seed (P : Predilator) [Countable (RnDilatorIteratedCollapse.Trace P)] (p : O) (f : O → P.obj X) :
    ∃ (t : RnDilatorIteratedCollapse.Trace P) (v : O → Fin t.val.1 ↪o X),
      Seed z p (fun a => P.map (v a) t.val.2 = f a) := by
  classical
  let T := fun (t : RnDilatorIteratedCollapse.Trace P) a => ∃ e : Fin t.val.1 ↪o X, P.map e t.val.2 = f a
  have m : Seed z p (fun a => ∃ t, T t a) := by
    apply Terms.SeedAll z
    intro a
    obtain ⟨⟨t,e⟩,u,_⟩ := normalForm_exists_unique P (f a)
    exact ⟨t,e,u⟩
  obtain ⟨t,r⟩ := Seed.pick z T m
  obtain ⟨_,v,_⟩ := r.witness z
  let w (a : O) := if h : T t a then h.choose else v
  refine ⟨t,w,r.mono z ?_⟩
  intro a l
  rw [show w a = _ from dif_pos l]
  exact l.choose_spec

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.SameOrder.dilator
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.trace_seed

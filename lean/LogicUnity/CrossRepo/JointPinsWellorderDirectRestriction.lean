import LogicUnity.CrossRepo.JointPinsWellorderDirectApplication
import LogicUnity.CrossRepo.JointPinsWellorderDirectSetModel

/-!
# The internal restriction objects contain precisely the pairs of the mover
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z

def PairsOnly (r : M) := ∀ p, Mem p r → ∃ x y, PairCode p x y

theorem map_pairs (e : M ↪ₑ[membership] N) (r : M) :
    PairsOnly r ↔ PairsOnly (e r) := by
  have h : Shared (fun p : Unit → M => PairsOnly (p ()))
      (fun p : Unit → N => PairsOnly (p ())) := by
    unfold PairsOnly
    apply Shared.all
    apply Shared.imp (Shared.member _ _)
    apply Shared.ex
    apply Shared.ex
    exact Shared.pairCode _ _ _
  exact h.transfer e (fun _ => r)

theorem graph_pairs (a : Ar) (d : O) : PairsOnly (graphAt a d) := by
  intro p m
  obtain ⟨x,h⟩ := ZFSet.mem_range.mp
    (show p.val ∈ (graphAt a d).val from m)
  refine ⟨x.val,a.val x.val,?_⟩
  have t := (ordered_iff p x.val (a.val x.val)).mp h.symm
  simp only [two_iff] at t
  exact t

def Restriction (u : Move z X) (i : Height z X) (r : Stage z X) :=
  PairsOnly r ∧ Represents z i r u

theorem has_restriction (u : Move z X) (i : Height z X) : ∃ r, Restriction z u i r := by
  obtain ⟨F,d,a,rfl,rfl⟩ := (ordinals z X).together (B X) i u
  exact ⟨_,(map_pairs (place z F) _).mp (graph_pairs a.val d),
    (represents_iff z _ _ _ _).mpr (codes_graph a d)⟩

theorem restrict_app (u v : Move z X) {i : Height z X} {r : Stage z X}
    (h : Restriction z v i r) :
    Restriction z (application z u v) (onLevels z u i) (action z u r) :=
  ⟨(map_pairs (elementary z u) _).mp h.1,graph_application z u v h.2⟩

theorem collapse_pair (P : Model.{u,v} ho) {p x y : P.obj} (t : PairSet p x y) :
    collapse P p = {collapse P x,collapse P y} := by
  apply ZFSet.ext
  intro s
  rw [mem_collapse,ZFSet.mem_pair]
  constructor
  · rintro ⟨a,m,rfl⟩
    exact ((t _).mp m).imp (congrArg _) (congrArg _)
  rintro (rfl|rfl)
  · exact ⟨_,(t x).mpr (.inl rfl),rfl⟩
  exact ⟨_,(t y).mpr (.inr rfl),rfl⟩

theorem collapse_ordered (P : Model.{u,v} ho) {p x y : P.obj} (t : PairCode p x y) :
    collapse P p = ZFSet.pair (collapse P x) (collapse P y) := by
  obtain ⟨a,b,i,k,l⟩ := t
  rw [collapse_pair P l,collapse_pair P i,collapse_pair P k]
  simp [ZFSet.pair]

variable {z}
theorem literal (s : Sound z X) {u : Move z X} {i : Height z X} {r : Stage z X}
    (h : Restriction z u i r) (p : ZFSet.{u+1}) :
    p ∈ collapse s.model r ↔ ∃ x : Stage z X, height z x < i ∧
      p = ZFSet.pair (collapse s.model x) (collapse s.model (action z u x)) := by
  rw [mem_collapse]
  constructor
  · rintro ⟨a,m,rfl⟩
    obtain ⟨x,y,t⟩ := h.1 a m
    obtain ⟨v,rfl⟩ := (h.2 x y).mp ⟨a,t,m⟩
    exact ⟨x,(rank_lt_level z x i).mpr v,collapse_ordered s.model t⟩
  rintro ⟨x,l,rfl⟩
  obtain ⟨p,t,m⟩ := (h.2 x _).mpr ⟨(rank_lt_level z x i).mp l,rfl⟩
  exact ⟨p,m,collapse_ordered s.model t⟩

#print axioms map_pairs
#print axioms graph_pairs
#print axioms has_restriction
#print axioms restrict_app
#print axioms collapse_pair
#print axioms collapse_ordered
#print axioms literal

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

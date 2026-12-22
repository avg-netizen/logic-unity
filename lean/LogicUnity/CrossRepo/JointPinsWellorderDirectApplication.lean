import LogicUnity.CrossRepo.JointPinsWellorderDirectRead

/-!
# Application is exactly the union of images of bounded graphs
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

theorem common {P : Type u} {Q : Type v} {U : Type w} {W : Type t}
    (p : Diagram X P) (q : Diagram X Q) (r : Diagram X U) (s : Diagram X W)
    (x : p.Total) (y : q.Total) (z : r.Total) (a : s.Total) :
    ∃ F b c d e, p.put F b = x ∧ q.put F c = y ∧ r.put F d = z ∧ s.put F e = a := by
  obtain ⟨F,b,c,d,rfl,rfl,rfl⟩ := p.three q r x y z
  obtain ⟨G,e,rfl⟩ := s.full a
  exact ⟨F ∪ G,_,_,_,_,p.move Finset.subset_union_left b,q.move Finset.subset_union_left c,
    r.move Finset.subset_union_left d,s.move Finset.subset_union_right e⟩

theorem codes_application {d : Set.Iio o} {r : Space o} {v : Self ho}
    (h : Codes d r v) (u : R) :
    Codes ((A).act u d) (u.val.val r) ((A).app u v) := by
  have p := (map_valid ho (asEmbedding ho u) _ _).mp (codes_valid h)
  change Valid ho (u.val.val (V d)) (u.val.val r) at p
  rw [← (show V ((A).act u d) = u.val.val (V d) from point_index u.val d)] at p
  intro x y
  rw [p x y,raw_space]
  exact and_congr_right fun t => by
    rw [show read (u.val.val r) x = ((A).app u v).val.val x from
      represented u.val v.val d r (codes_read h) x t]

theorem graph_application (u v : Move z X) {i : Height z X} {r : Stage z X}
    (h : Represents z i r v) :
    Represents z (onLevels z u i) (action z u r) (application z u v) := by
  obtain ⟨F,a,b,d,c,rfl,rfl,rfl,rfl⟩ :=
    common (B X) (B X) (ordinals z X) (system z X) u v i r
  rw [← place_eq,represents_iff] at h
  rw [← place_eq,action_place,onLevels_put,application_put,represents_iff]
  exact codes_application h a

theorem onLevels_monotone (u : Move z X) : StrictMono (onLevels z u) := by
  intro i j
  obtain ⟨F,a,d,e,rfl,rfl,rfl⟩ := (B X).three (ordinals z X) (ordinals z X) u i j
  rw [onLevels_put,onLevels_put,put_lt,put_lt]
  exact fun h => (A).act_strictMono a h

theorem weakly_above (u : Move z X) (i : Height z X) : i ≤ onLevels z u i := by
  obtain ⟨F,a,d,rfl,rfl⟩ := (B X).together (ordinals z X) u i
  rw [onLevels_put]
  apply le_of_not_gt
  rw [put_lt]
  exact not_lt_of_ge ((A).act_strictMono a).le_apply

/-- The product is calculated using the actual images of codes in the
membership model. No well-foundedness assumption is needed here. -/
theorem union_graph (u v : Move z X) (x y : Stage z X) :
    action z (application z u v) x = y ↔
      ∃ i r, Represents z i r v ∧ Edge (action z u r) x y := by
  constructor
  · intro e
    obtain ⟨d,m⟩ := cofinal z x
    let i := (ordinals z X).put ∅ d
    have l : height z x < i := (rank_lt_level z _ _).mpr (by rw [point_put]; exact m)
    obtain ⟨r,t⟩ := has_graph z i v
    exact ⟨i,r,t,(graph_application z u v t x y).mpr
      ⟨(rank_lt_level z _ _).mp (l.trans_le (weakly_above z u i)),e⟩⟩
  rintro ⟨_,_,t,w⟩
  exact ((graph_application z u v t x y).mp w).2

#print axioms common
#print axioms codes_application
#print axioms graph_application
#print axioms onLevels_monotone
#print axioms weakly_above
#print axioms union_graph

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

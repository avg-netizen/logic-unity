import LogicUnity.CrossRepo.JointPinsWellorderDemandBands
import LogicUnity.CrossRepo.JointPinsFullLimitNormal

/-!
# Reading the critical predilator in the order of all internal levels
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
open AppDyadicCritical
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb)
variable (L : Leveled)
local notation "γ" => RealizeAbstractTables.gamma A z
local notation "LS" => RealizeQiUniversality.initial L
local notation "gen₀" => RealizeQiUniversality.root L
local notation "raw" => Limit.RawName («D»:=LS) gen₀
local notation "obj" => Limit.Obj («D»:=LS) gen₀
local notation "lt₀" => @Limit.Less X _ LS gen₀
local notation "rename₀" => Limit.relabel («D»:=LS) gen₀
local notation "cp" => @Limit.pred LS gen₀

noncomputable def read (s : State X) : Height z X := (R).put s.1 ((γ) s.2)

theorem read_lt (s t : State X) : read z s < read z t ↔ lt₀ s t := by
  obtain ⟨F,i⟩ := s
  obtain ⟨G,j⟩ := t
  obtain ⟨v,r⟩ := insertions_exist (show F ⊆ F ∪ G from Finset.subset_union_left)
  obtain ⟨w,u⟩ := insertions_exist (show G ⊆ F ∪ G from Finset.subset_union_right)
  change (R).put F ((γ) i) < (R).put G ((γ) j) ↔ _
  rw [← put_word z r,← put_word z u,put_lt,← gamma_pass z L,← gamma_pass z L,
    (RealizeAbstractTables.strict A z).lt_iff_lt,Limit.common _ r.sub u.sub,
    r.grow,u.grow]

theorem read_eq (s t : State X) : read z s = read z t ↔
    @Limit.Twin X _ LS gen₀ s t := by
  rw [Limit.Twin,← read_lt z L,← read_lt z L]
  exact ⟨fun e => ⟨e.not_lt,e.symm.not_lt⟩,fun h =>
    (le_of_not_gt h.2).antisymm (le_of_not_gt h.1)⟩

theorem read_map (e : X ↪o Y) (s : State X) :
    read z (Limit.map e s) = (heights z).push e (read z s) := by
  rw [read,read,Insertion.push_put]
  rfl

noncomputable def point (a : obj X) : Height z (Room X) := read z (Limit.rep a).val

theorem point_name (a : raw X) : point z L (Limit.name a) = read z a.val :=
  (read_eq z L _ _).mpr (Limit.rep_name a)

theorem point_strict : StrictMono (point z L (X:=X)) :=
  fun _ _ l => (read_lt z L _ _).mpr l

theorem point_map (e : X ↪o Y) (a : obj X) :
    point z L (rename₀ e a) = (heights z).push (Limit.widen e) (point z L a) :=
  (point_name z L (Limit.actRaw e (Limit.rep a))).trans (read_map z _ _)

#print axioms read_lt
#print axioms read_eq
#print axioms read_map
#print axioms point_name
#print axioms point_strict
#print axioms point_map

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

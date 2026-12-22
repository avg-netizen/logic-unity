import LogicUnity.CrossRepo.JointPinsWellorderPieceMover

/-!
# Reindexing the entire algebra and recognizing application images in any iteration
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
local notation "pin" => Limit.axis («D»:=LS) gen₀
local notation "NatOrd" => ordinals z ℕ
local notation "rootName" => Limit.anchor («D»:=LS) gen₀
variable {m : ℕ}
variable {r r' a₀ y₀ : Space o} {j : ℕ}
local notation "Self₁" => Self ho
local notation "J" => fun i => Subtype.val (Subtype.val (D i))
local notation "M₀" => Direct.system z X
open CardinalGap.Ground.Segment.Rank
open scoped Classical
variable {σ τ : ℕ → ℕ}
local notation "embedBy" => fun {f : ℕ → ℕ} (h : StrictMono f) => OrderEmbedding.ofStrictMono f h
local notation "seq₀" => Direct.place z
local notation "mem₀" => Stage z ℕ
variable {F₀ : Finset ℕ}
variable {I : Type}
local notation "test₀" => membership.BoundedFormula Empty
local notation "pt" => Direct.point z
variable {W₀ : Type} [LinearOrder W₀]
local notation "Ω₀" => FirstUncountable
local notation "B" => movers z
local notation "mv" => motions («B»:=universeAlgebra ho) z
local notation "C" => universeComp ho
local notation "ap" => EmbeddingAlgebra.app (universeAlgebra ho)
local notation "ac" => EmbeddingAlgebra.act (universeAlgebra ho)
local notation "ev" => fun a : Self ho => Subtype.val (Subtype.val a)
variable {g v u' : Self ho}

theorem natural_application (p : X ↪o Y) (u : Move z X) (v : Move z X) :
    sendMove z p (application z u v) = application z (sendMove z p u) (sendMove z p v) := by
  obtain ⟨F,x,y,rfl,rfl⟩ := (B X).together (B X) u v
  rw [application_put,sendMove_put,sendMove_put,sendMove_put,application_put]

theorem natural_composition (p : X ↪o Y) (u : Move z X) (v : Move z X) :
    sendMove z p (compose z u v) = compose z (sendMove z p u) (sendMove z p v) := by
  obtain ⟨F,x,y,rfl,rfl⟩ := (B X).together (B X) u v
  rw [compose_put,sendMove_put,sendMove_put,sendMove_put,compose_put]

theorem natural_action (p : X ↪o Y) (u : Move z X) (v : Stage z X) :
    push z p (action z u v) = action z (sendMove z p u) (push z p v) := by
  obtain ⟨F,x,y,rfl,rfl⟩ := (B X).together (M₀) u v
  rw [← place_eq]
  rw [action_place,push_place,sendMove_put,push_place,action_place]

theorem natural_levels (p : X ↪o Y) (u : Move z X) (v : Height z X) :
    (heights z).push p (onLevels z u v) = onLevels z (sendMove z p u) ((heights z).push p v) := by
  obtain ⟨F,x,y,rfl,rfl⟩ := (B X).together (R) u v
  rw [onLevels_put,Insertion.push_put,sendMove_put,Insertion.push_put,onLevels_put]

theorem natural_critical (p : X ↪o Y) (u : Move z X) :
    (heights z).push p (critical z u) = critical z (sendMove z p u) := by
  obtain ⟨F,x,rfl⟩ := (B X).full u
  rw [critical_put,Insertion.push_put,sendMove_put,critical_put]

theorem sendMove_comp (p : X ↪o Y) (q : Y ↪o Z) (u : Move z X) :
    sendMove z q (sendMove z p u) = sendMove z (p.trans q) u := by
  obtain ⟨F,x,rfl⟩ := (B X).full u
  rw [sendMove_put,sendMove_put,sendMove_put,Finset.map_map]
  rfl

theorem move_diagonal (u v : Move z X) :
    application z u v = application z (application z u u) v ↔
      ∃! w, application z u w = v := by
  have k (a : Move z X) : Function.Injective (application z a) := by
    intro w t g
    obtain ⟨F,x,y,c,rfl,rfl,rfl⟩ := (B X).three (B X) (B X) a w t
    rw [application_put,application_put] at g
    exact congrArg _ (left_cancel x ((B X).injective (rank_cancel z) F g))
  constructor
  · intro h
    obtain ⟨F,x,y,rfl,rfl⟩ := (B X).together (B X) u v
    rw [application_put,application_put,application_put] at h
    obtain ⟨a,b,_⟩ := (divides_iff x y).mp ((B X).injective (rank_cancel z) F h)
    have p : application z ((B X).put F x) ((B X).put F a) = (B X).put F y := by
      rw [application_put,b]
    exact ⟨_,p,fun _ t => k _ (t.trans p.symm)⟩
  rintro ⟨w,rfl,_⟩
  obtain ⟨F,x,y,rfl,rfl⟩ := (B X).together (B X) u w
  rw [application_put,application_put,application_put,application_put,(A).ld]

#print axioms natural_application
#print axioms natural_composition
#print axioms natural_action
#print axioms natural_levels
#print axioms natural_critical
#print axioms sendMove_comp
#print axioms move_diagonal

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

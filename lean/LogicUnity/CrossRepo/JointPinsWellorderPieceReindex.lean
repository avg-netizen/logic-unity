import LogicUnity.CrossRepo.JointPinsWellorderPieceEvaluate

/-!
# Arbitrary increasing reindexings and the precise range test on represented levels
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
open RealizeClosedShifts RealizeAbstractTables RealizeDyadicSlots
open CardinalGap.Ground.Segment.Rank
local notation "Sys" => RealizeClosedShifts.system L
local notation "Gen" => RealizeClosedShifts.gen L
local notation "P" => position (Subtype.val z) (Subtype.prop z)
local notation "arr" => Completion.arrow z
local notation "CAct" => RealizeClosedShifts.Active L
open RealizeLaverLists
local notation "st" => RealizeDyadicSlots.start
local notation "SC" => RealizeClosedShifts.compositions L
local notation "om" => Limit.step («D»:=LS) gen₀
local notation "routed" => fun w => Limit.relabel («D»:=LS) gen₀ (routing w)

variable {σ τ : ℕ → ℕ}
local notation "embedBy" => fun {f : ℕ → ℕ} (h : StrictMono f) => OrderEmbedding.ofStrictMono f h

theorem decode_reindex (h : StrictMono σ) (x : obj ℕ) :
    decode z L (rename₀ ((embedBy) h) x) = liftIndex z h (decode z L x) := by
  obtain ⟨m,r⟩ := Limit.covers_range 0 (Limit.supp x)
  obtain ⟨n,t⟩ := orbit_cofinal z (decode z L x)
  obtain ⟨w,e⟩ := Reindex.approximate h (max m n)
  have q : (routed) w x = rename₀ ((embedBy) h) x := by
    apply (Limit.map_essential cp x _ _).mpr
    exact fun i l => e i ((Finset.mem_range.mp (r l)).le.trans (le_max_left _ _))
  rw [← q,decode_word,← lift_ground]
  exact lift_agree z _ _ (fun i u => e i (u.le.trans (le_max_right _ _))) t

theorem saturated_reindex (h : StrictMono σ) (a : O) :
    Saturated z (liftIndex z h a) ↔ Saturated z a := by
  obtain ⟨w,t,r⟩ := lift_pair_word z h a a
  rw [t]
  clear t r
  induction w with
  | nil => rfl
  | cons i w g => exact (saturated_skip z _ i).trans g

theorem decoded_range_iff (h : StrictMono σ) (x : obj ℕ) :
    decode z L x ∈ Set.range (liftIndex z h) ↔ ∀ i ∈ Limit.supp x, i ∈ Set.range σ := by
  have p := Limit.relabel_range ((embedBy) h) x
  refine Iff.trans ?_ p
  constructor
  · rintro ⟨a,v⟩
    have q := (saturated_reindex z h a).mp (v.symm ▸ decoded_closed z L x)
    obtain ⟨y,rfl⟩ := (decode_range z L a).mpr q
    exact ⟨y,(decode_strict z L).injective ((decode_reindex z L h y).trans v)⟩
  rintro ⟨y,rfl⟩
  exact ⟨_,(decode_reindex z L h y).symm⟩

theorem decoded_agreement (h : StrictMono σ) (q : StrictMono τ) (x : obj ℕ) :
    liftIndex z h (decode z L x) = liftIndex z q (decode z L x) ↔
      ∀ i ∈ Limit.supp x, σ i = τ i := by
  rw [← decode_reindex,← decode_reindex,(decode_strict z L).injective.eq_iff]
  exact Limit.map_essential cp x _ _

theorem saturated_range (h : StrictMono σ) (t : Saturated z a) :
    a ∈ Set.range (liftIndex z h) ↔ ∀ i, i ∉ Set.range σ → demand z a i = origin := by
  let L₀ := leveled_of_F (Strong.total (a:=z.val) z.prop)
  obtain ⟨x,rfl⟩ := (decode_range z L₀ a).mpr t
  rw [decoded_range_iff]
  constructor
  · intro r i e
    rw [decode_weight]
    exact by_contra fun d => e (r i ((weight_active z L₀ x i).mp d))
  intro r i l
  exact by_contra fun e => (weight_active z L₀ x i).mpr l ((decode_weight z L₀ x i).symm.trans (r i e))

#print axioms decode_reindex
#print axioms saturated_reindex
#print axioms decoded_range_iff
#print axioms decoded_agreement
#print axioms saturated_range

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

import LogicUnity.CrossRepo.JointPinsCardinalRelabelObserves

/-!
# Two endpoint omissions force their entire literal window
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
variable {B : EmbeddingAlgebra.{v,w} X} {z : B.A}
variable {e : X → IterUlt M} {S : Set ℕ}
variable {d : Covers B z} {h : StrictMono f}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)

theorem Good.interval {a b c : ℕ} (u : Good e d (skipAt_mono a))
    (v : Good e d (skipAt_mono c)) (l : a ≤ b) (r : b ≤ c) :
    Good e d (skipAt_mono b) := by
  induction c,r using Nat.le_induction with
  | base => exact v
  | succ c y ih =>
    apply ih
    intro x
    apply (PairSlots.omit_strict M a).injective
    change shift M _ (skipAt_mono a) _ = _
    rw [←u,walk_omit,walk_omit]
    have p := u x
    rw [walk_omit] at p
    have q := v (B.act (uWord B z a) x)
    rw [walk_omit] at q
    have w := congrFun (commute B z (l.trans y)) x
    simp only [Function.comp_apply] at w
    exact ((congrArg e w).trans q).trans ((congrArg (omitSlot M (c+1)) p).trans
      (PairSlots.omits a c (l.trans y) _))

theorem good_iff (t : Full.Tracks ∅ B z e) :
    Full.Tracks S B z e ↔ ∀ i ∈ S, Good e (cofinal_axis t) (skipAt_mono i) := by
  constructor
  · exact fun a i p => good a _ (single i p)
  intro b
  refine ⟨t.mono,t.axis,fun i p x => ?_⟩
  have u := b i p x
  rw [walk_omit] at u
  exact u

theorem base (t : Full.Tracks S B z e) : Full.Tracks ∅ B z e :=
  ⟨t.mono,t.axis,fun _ b => False.elim b⟩

theorem interval (t : Full.Tracks S B z e) (p : i ∈ S) (q : n ∈ S) :
    Full.Tracks (Set.Icc i n) B z e := by
  rw [good_iff (base t)]
  exact fun j m => (good t _ (single i p)).interval (good t _ (single n q)) m.1 m.2

theorem rays (t : Full.Tracks S B z e) (p : i ∈ S) (q : S.Infinite) :
    Full.Tracks (Set.Ici i) B z e := by
  refine ⟨t.mono,t.axis,fun j m => ?_⟩
  obtain ⟨n,b,l⟩ := Segment.cofinal q j
  exact (interval t p b).keeps j ⟨m,l⟩

theorem interval_good (t : Full.Tracks S B z e) (p : i ∈ S) (q : n ∈ S)
    (h : StrictMono f) (a : ∀ j < i, f j = j) (b : Reindex.Tail f n) :
    Good e (cofinal_axis t) h := good (interval t p q) h ((window h).mpr ⟨a,b⟩)

theorem ray_good (t : Full.Tracks S B z e) (p : i ∈ S) (q : S.Infinite)
    (h : StrictMono f) (a : ∀ j < i, f j = j) :
    Good e (cofinal_axis t) h := good (rays t p q) h ((upper h).mpr a)

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.Good.interval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.good_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.interval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rays
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.interval_good
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.ray_good

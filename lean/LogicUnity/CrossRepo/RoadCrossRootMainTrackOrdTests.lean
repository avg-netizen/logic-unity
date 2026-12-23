import LogicUnity.CrossRepo.RoadCrossRootMainTrackOrdForms
import LogicUnity.CrossRepo.JointPinsWellorderPieceAll
import LogicUnity.CrossRepo.JointPinsWellorderPieceMorphism
import LogicUnity.CrossRepo.JointPinsWellorderPieceOmega

/-!
# Track A over all linear orders: tests

Too strong: words that commute with the relabellings as they stand (`plain_words_fail`), and arrows on the
names over a finite order (`no_arrow_over_point`). Under I3 there are arrows over every order, natural in it
(`natural_levels`), but they act on a larger order of levels and lead out of the names (`arrow_leaves_names`).
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Limit (skipEmb)

universe u

variable {H : Leveled}

theorem kappa_zero : kappa (initial H) (root H) 0 = 0 := by
  change (initial H).crit (build H .gen) = 0
  rw [crit_build]
  exact index_numeral H 0

theorem slot_kappa (i j : ℕ) : slot H i (kappa (initial H) (root H) j) =
    kappa (initial H) (root H) (JointPinsRoom.skipAt i j) := Limit.base (D := initial H) (root H) i j

theorem gen_zero : point H .gen 0 = kappa (initial H) (root H) 1 := by
  have h := slot_kappa (H := H) 0 0
  rw [kappa_zero] at h
  exact (slot_eq_point H 0 0).symm.trans h

/-- The arrows of words do not commute with the relabellings: the omission has to be applied to the word as
well. So a word is not an arrow that is natural in the order. -/
theorem plain_words_fail {G : OrdFamily.{u}} (T : OrdLaws H G) :
    ¬ ∀ i c (x : G.Name ℕ), G.same (G.map (skipEmb i) (G.act c x)) (G.act c (G.map (skipEmb i) x)) := by
  intro h
  have E := T.equiv ℕ
  have l := E.trans (T.map_same (skipEmb 1) (T.mark_act .gen 0)) (T.mark_skip 1 _)
  have r := E.trans (T.act_same .gen (T.mark_skip 1 0)) (T.mark_act .gen _)
  have q := (T.mark_iff _ _).mp (E.trans (E.symm l) (E.trans (h 1 .gen (G.mark 0)) r))
  have z : slot H 1 0 = 0 := by
    have h := slot_kappa (H := H) 1 0
    rw [kappa_zero] at h
    exact h.trans kappa_zero
  rw [z,gen_zero,slot_kappa] at q
  exact absurd ((kappa_strictMono (initial H) (root H)).injective q) (by decide)

/-- Over one point there is no room for the generator: no name over the point becomes its value at the first
mark. -/
theorem no_arrow_over_point {G : OrdFamily.{u}} (T : OrdLaws H G) (p : Unit ↪o ℕ) (h : p () = 0)
    (x : G.Name Unit) : ¬ G.same (G.map p x) (G.act .gen (G.mark 0)) := by
  intro e
  have s := T.supp_same ((T.equiv ℕ).trans e (T.mark_act .gen 0))
  rw [T.supp_map,T.supp_mark_eq,gen_zero] at s
  have b := (Limit.own (D := initial H) (root H)).base 1
  have m : 1 ∈ (G.supp x).image p := by
    rw [s]
    exact (Finset.ext_iff.mp b 1).mpr (Finset.mem_singleton_self 1)
  obtain ⟨a,-,q⟩ := Finset.mem_image.mp m
  rw [show a = () from rfl,h] at q
  exact absurd q (by decide)

/-! ### Under I3 -/

section
open JointPinsRoom.Full.Limit.Stages.Hierarchy
  JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
  JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces Order

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : (universeAlgebra ho).A)

/-- Under I3: over every nonempty order there is an arrow, of the kind that is natural in the order, that sends
the level of a name to a level that belongs to no name. -/
theorem arrow_leaves_names (L : Leveled) {X : Type} [LinearOrder X] (x : X) :
    ∃ (u : Move z X) (y : Limit.Obj (D := initial L) (root L) X),
      onLevels z u (level z L y) ∉ Set.range (level z L (X := X)) := by
  have s : Saturated z (kappa (universeAlgebra ho) z 0) := ⟨[],0,rfl⟩
  obtain ⟨y,e⟩ := (put_iff z L ({x} : Finset X) (kappa (universeAlgebra ho) z 0)).mpr
    ⟨kappa_strictMono _ _ (by simp),s⟩
  refine ⟨(movers z X).put {x} z,y,?_⟩
  rw [e,onLevels_put,put_iff]
  rintro ⟨l,-⟩
  rw [Finset.card_singleton] at l
  exact l.ne (((universeAlgebra ho).crit_app z z).symm.trans (crit_uWord _ z 1))

include z in
/-- Under I3 the names over ℕ are well-founded, for every family with the laws. -/
theorem nat_wf (L : Leveled) {G : OrdFamily.{0}} (T : OrdLaws L G) : WellFounded (G.below (X := ℕ)) := by
  haveI := natural_wf z L
  have w : WellFounded ((ordCritical L).below (X := ℕ)) := wellFounded_lt (α := Limit.Obj (root L) ℕ)
  exact Subrelation.wf (fun {x y} l => (T.into_map.below x y).mpr l) (InvImage.wf (T.into ℕ) w)

end

/-- Over all well-orders it is enough to look at the first uncountable one. -/
theorem OrdLaws.wf_omega {G : OrdFamily.{u}} (T : OrdLaws H G) :
    (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], WellFounded (G.below (X := X))) ↔
      WellFoundedLT (Limit.Obj (D := initial H) (root H) Limit.Stages.FirstUncountable) :=
  T.wf_iff.trans (JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces.full_omega H)

end LogicUnity.CrossRepo.MainTrack

#print axioms LogicUnity.CrossRepo.MainTrack.plain_words_fail
#print axioms LogicUnity.CrossRepo.MainTrack.no_arrow_over_point
#print axioms LogicUnity.CrossRepo.MainTrack.arrow_leaves_names
#print axioms LogicUnity.CrossRepo.MainTrack.nat_wf
#print axioms LogicUnity.CrossRepo.MainTrack.OrdLaws.wf_omega

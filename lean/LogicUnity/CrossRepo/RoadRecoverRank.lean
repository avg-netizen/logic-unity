import LogicUnity.CrossRepo.JointPinsRankVariation
import LogicUnity.CrossRepo.RoadRecoverPattern

/-!
# RECOVER at limit ranks: movers of two different ranks

`Hierarchy.observations` (A-R1867 line, `JointPinsRankMarked`) compares two movers of one
limit rank. Here the two movers may live at different limit ranks, in different universes.

* `cross_rank`: equations between programs, the order of their critical points, the action
  on critical names, the image facts on named lists and the joint rows on named sequences
  are the same for every two movers.
* `rank_named`: the same for unlabelled patterns on critical names (`RoadRecoverPattern`).
* `rank_initial`: every mover shows a full pattern that the initial model does not, while
  their named patterns agree.
* `literal_separates`: a mover `w` of the same rank with all these observations in common
  with `z` and a different action on the ordinals taken as literal labels. Here `w` is a
  program in `z`.
-/

namespace LogicUnity.CrossRepo.RoadRecover

open LogicUnity.TrackA ZFSet Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon AppRibbonCopy RealizeLaverLists
open LaverFBridge AppDyadicCritical RealizeQiSource RealizeAbstractTables
open SubtleOmega (Fact)

universe u v

variable {o : Ordinal.{u}} {o' : Ordinal.{v}}
variable {ho : IsSuccPrelimit o} {ho' : IsSuccPrelimit o'}

/-- The observations of `Hierarchy.Observations`, for movers of two limit ranks. -/
structure SameObservations (z : (universeAlgebra ho).A) (z' : (universeAlgebra ho').A) :
    Prop where
  same : ∀ a b : Code,
    RealizeQiSource.eval (universeComp ho) z a = RealizeQiSource.eval (universeComp ho) z b ↔
      RealizeQiSource.eval (universeComp ho') z' a =
        RealizeQiSource.eval (universeComp ho') z' b
  order : ∀ a b : Code,
    (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a) <
        (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z b) ↔
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a) <
        (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' b)
  act : ∀ (a : Code) (i k : ℕ),
    (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
        (RealizeAbstractTables.gamma (universeAlgebra ho) z i) =
        RealizeAbstractTables.gamma (universeAlgebra ho) z k ↔
      (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
        (RealizeAbstractTables.gamma (universeAlgebra ho') z' i) =
        RealizeAbstractTables.gamma (universeAlgebra ho') z' k
  image : ∀ (xs : List ℕ) (l : ℕ),
    Fact (xs.map (RealizeAbstractTables.gamma (universeAlgebra ho) z)) l ↔
      Fact (xs.map (RealizeAbstractTables.gamma (universeAlgebra ho') z')) l
  rows : ∀ (n : ℕ) (x y : ℕ → ℕ),
    JointPins.E n (RealizeAbstractTables.gamma (universeAlgebra ho) z ∘ x)
        (RealizeAbstractTables.gamma (universeAlgebra ho) z ∘ y) ↔
      JointPins.E n (RealizeAbstractTables.gamma (universeAlgebra ho') z' ∘ x)
        (RealizeAbstractTables.gamma (universeAlgebra ho') z' ∘ y)

/-- **Every two movers, at any two limit ranks, have the same named observations.** -/
theorem cross_rank (z : (universeAlgebra ho).A) (z' : (universeAlgebra ho').A) :
    SameObservations z z' := by
  have l := levelled z
  have p := programs_invariant l z (universeLaws ho) z' (universeLaws ho')
  refine ⟨fun a b => (p a b).1, fun a b => (p a b).2, ?_,
    fun xs k => (chart_image z xs k).trans (chart_image z' xs k).symm,
    fun n x y => (chart_rows z n x y).trans (chart_rows z' n x y).symm⟩
  intro a i k
  rw [RealizeQiUniversality.action l z (universeLaws ho),
    RealizeQiUniversality.action l z' (universeLaws ho'),
    (RealizeAbstractTables.strict (universeAlgebra ho) z).injective.eq_iff,
    (RealizeAbstractTables.strict (universeAlgebra ho') z').injective.eq_iff]

/-- The unlabelled patterns on critical names are the same for every two movers. -/
theorem rank_named (z : (universeAlgebra ho).A) (z' : (universeAlgebra ho').A)
    {ι : Type*} (W : Set Code) (P : Pattern ι) :
    ObservesNamed (universeComp ho) z W P ↔ ObservesNamed (universeComp ho') z' W P :=
  named_invariant (levelled z) z (universeLaws ho) z' (universeLaws ho') W P

/-- A mover fixes a point: its critical point is above `ω`. -/
theorem rank_fixed (z : (universeAlgebra ho).A) :
    Observes (universeComp ho) z {Code.gen} fixedPoint := by
  have h : ω < ((universeAlgebra ho).crit z).val := Strong.above_omega (a := z.val) z.prop
  have b : (0 : Ordinal.{u}) < o :=
    (omega0_pos.trans h).trans (Set.mem_Iio.mp ((universeAlgebra ho).crit z).prop)
  have c : (⟨0, b⟩ : Set.Iio o) < (universeAlgebra ho).crit z :=
    Subtype.coe_lt_coe.mp (omega0_pos.trans h)
  exact below_crit_observes (universeComp ho) z c

/-- **The full class separates every mover from the initial model**, with all named patterns
in common. -/
theorem rank_initial (z : (universeAlgebra ho).A) :
    (∀ (ι : Type) (W : Set Code) (P : Pattern ι),
      ObservesNamed (RealizeQiUniversality.ops (levelled z))
          (RealizeQiUniversality.root (levelled z)) W P ↔
        ObservesNamed (universeComp ho) z W P) ∧
    Observes (universeComp ho) z {Code.gen} fixedPoint ∧
    ¬ Observes (RealizeQiUniversality.ops (levelled z))
      (RealizeQiUniversality.root (levelled z)) {Code.gen} fixedPoint :=
  ⟨fun _ W P => named_invariant (levelled z) _ (initial_laws (levelled z)) z (universeLaws ho) W P,
    rank_fixed z, root_not_observes (levelled z)⟩

/-- Application by any mover of the same rank keeps every full pattern. -/
theorem rank_app (a v : (universeAlgebra ho).A) {ι : Type*} {W : Set Code} {P : Pattern ι}
    (h : Observes (universeComp ho) v W P) :
    Observes (universeComp ho) ((universeAlgebra ho).app a v) W P :=
  observes_app (universeComp ho) (universeLaws ho) a v h

/-- **Literal labels separate.** There is a mover `w` of the same rank with the named
observations of `z` and a different action on the ordinals below the rank. -/
theorem literal_separates (z : (universeAlgebra ho).A) :
    ∃ w : (universeAlgebra ho).A, SameObservations z w ∧
      (universeAlgebra ho).act z ≠ (universeAlgebra ho).act w := by
  obtain ⟨w, _, _, _, i, _, l⟩ := finite_variation z [] ((universeAlgebra ho).crit z)
  exact ⟨w, cross_rank z w, fun e => l.ne (congrFun e i)⟩

end LogicUnity.CrossRepo.RoadRecover

#print axioms LogicUnity.CrossRepo.RoadRecover.cross_rank
#print axioms LogicUnity.CrossRepo.RoadRecover.rank_named
#print axioms LogicUnity.CrossRepo.RoadRecover.rank_fixed
#print axioms LogicUnity.CrossRepo.RoadRecover.rank_initial
#print axioms LogicUnity.CrossRepo.RoadRecover.rank_app
#print axioms LogicUnity.CrossRepo.RoadRecover.literal_separates

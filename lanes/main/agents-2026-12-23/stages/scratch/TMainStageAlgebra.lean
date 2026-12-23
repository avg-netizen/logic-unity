import LogicUnity.CrossRepo.RealizeQiUniversality
import LogicUnity.CrossRepo.RealizeObserverIdem
import LogicUnity.CrossRepo.RealizePairRepresentation
import LogicUnity.CrossRepo.RealizeObserverRaw
import LogicUnity.CrossRepo.RealizeObserverStrength
import LogicUnity.CrossRepo.RealizeObserverSolver
import LogicUnity.CrossRepo.RealizeProductSpectrum
import LogicUnity.CrossRepo.RealizeProductTransfer
import LogicUnity.CrossRepo.JointPinsWellorderPieceDilator
import LogicUnity.CrossRepo.JointPinsWellorderPieceNormal
import LogicUnity.CrossRepo.JointPinsWellorderPieceArity
import LogicUnity.CrossRepo.JointPinsWellorderPieceRank
import LogicUnity.CrossRepo.JointPinsWellorderPieceTest

/-!
# Track A, universal algebra and maps between models: the entries of the column "Has"

`Leveled` says that Laver's F is total. A normal measure occurs as `U : NormalMeasure Ω` through a
representation `D : Representation U Y`. A moving map of a rank occurs as `z : (universeAlgebra ho).A`.
-/

namespace LogicUnity.CrossRepo.TMainStageAlgebra

set_option autoImplicit false

set_option linter.all false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! ### Under total F, an initial model with composition (A-R1629) -/

section
open LogicUnity.CrossRepo.RealizeQiUniversality LogicUnity.TrackA AppDyadicCritical AppRibbonCopy
  RealizeLaverLists
variable (H : Leveled) {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C)
include L

/-- Under total F: exactly one map from the model on ℕ into any pointed algebra with Laver's laws on a
well-order. -/
theorem initial_model :
    ∃! f : (initial H).A → E.A, f (root H) = j ∧
      (∀ a b, f ((initial H).app a b) = E.app (f a) (f b)) ∧
      (∀ a b, f ((ops H).comp a b) = C.comp (f a) (f b)) :=
  by apply LogicUnity.CrossRepo.RealizeQiUniversality.initiality <;> first | assumption | infer_instance

end

section
open LogicUnity.CrossRepo.RealizeQiUniversality LogicUnity.TrackA AppDyadicCritical AppRibbonCopy
  RealizeLaverLists
variable (H : Leveled) {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C)

/-- The map is injective. -/
theorem initial_injective : Function.Injective (realize H j L) :=
  LogicUnity.CrossRepo.RealizeQiUniversality.injective _ _ _

end

section
open LogicUnity.TrackA AppDyadicCritical AppRibbonCopy RealizeQiSource RealizeLaverLists
  RealizeQiComparison
variable (H : Leveled) {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C)
include L H

/-- Equality of two expressions is agreement of all their table entries. -/
theorem word_problem (a b : Code) :
    eval C j a = eval C j b ↔ ∀ n, residue n a = residue n b :=
  by apply LogicUnity.CrossRepo.RealizeQiUniversality.equality <;> first | assumption | infer_instance

end

/-! ### Ordered-list idempotents and tables over a normal measure (A-R1671) -/

section
open LogicUnity.CrossRepo.RealizeObservers LogicUnity.TrackA AppRibbonCopy RealizeQiSource
  RealizeLaverLists RealizePair SubtleOmega
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω} {Y : Type v}
  [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y) {E : EmbeddingAlgebra.{0,w} ℕ}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C)
include L

/-- The comparisons on sets of points are the comparisons by idempotent ultrafilters on lists. The
representation of the seed dilator, given by a normal measure, is a datum of the statement. -/
theorem cuts_are_idempotents {R : Code → Code → Prop} :
    (∃ V, ∀ a b, R a b ↔ Tests D V C j a b) ↔
      (∃ P, FreeIdem P ∧ ∀ a b, R a b ↔ Experiments D C j P a b) :=
  by apply LogicUnity.CrossRepo.RealizeObservers.exact_cut <;> first | assumption | infer_instance

end

section
open LogicUnity.CrossRepo.RealizePair SubtleOmega TriplesMeasureSeeds
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every normal measure on a well-order has a representation as it is used here: its iterated ultrapower. -/
noncomputable def seed_representation (U : NormalMeasure Ω) : Representation U (IterUlt U) :=
  by first | (exact LogicUnity.CrossRepo.RealizePair.iterate U; trace "W seed_representation LogicUnity.CrossRepo.RealizePair.iterate U") | (exact LogicUnity.CrossRepo.RealizePair.iterate _ U; trace "W seed_representation LogicUnity.CrossRepo.RealizePair.iterate _ U") | (exact LogicUnity.CrossRepo.RealizePair.iterate _ _ U; trace "W seed_representation LogicUnity.CrossRepo.RealizePair.iterate _ _ U") | (exact LogicUnity.CrossRepo.RealizePair.iterate _ _ _ U; trace "W seed_representation LogicUnity.CrossRepo.RealizePair.iterate _ _ _ U") | (exact LogicUnity.CrossRepo.RealizePair.iterate _ _ _ _ U; trace "W seed_representation LogicUnity.CrossRepo.RealizePair.iterate _ _ _ _ U") | (exact LogicUnity.CrossRepo.RealizePair.iterate _ _ _ _ _ U; trace "W seed_representation LogicUnity.CrossRepo.RealizePair.iterate _ _ _ _ _ U") | (apply LogicUnity.CrossRepo.RealizePair.iterate <;> (first | assumption | infer_instance); trace "W seed_representation by apply LogicUnity.CrossRepo.RealizePair.iterate <;> first | assumption | infer_instance")

end

/-! ### The equivalences without a hypothesis (A-R1672) -/

section
open LogicUnity.CrossRepo.RealizeObservers LogicUnity.TrackA.Raw
open RealizeTapeRecognition (Admitted read)

/-- A tape with its rows is realized by names (idempotent ultrafilters on lists) iff it has an admitted
finite chart. No measure and no totality. -/
theorem names_realized (G : Pat) : (∃ π, Holds G π) ↔ ∃ xs, Admitted G xs :=
  LogicUnity.CrossRepo.RealizeObservers.realization G

end

section
open LogicUnity.CrossRepo.RealizeObservers LogicUnity.TrackA.Raw
open RealizeOrbitTapes (OrbitTape)

/-- The same with one more actor that visits all positions, against charts on the critical orbit. -/
theorem orbit_realized (G : Pat) : (∃ π, Traversed G π) ↔ ∃ xs, OrbitTape G xs :=
  LogicUnity.CrossRepo.RealizeObservers.orbit_realization G

end

section
open LogicUnity.CrossRepo.RealizeObservers RawBLPWellFormed
open RealizeTapeSupply (Supply)

/-- All valid tapes are realized by names iff there are finite charts at every positive input. -/
theorem all_names_iff_supply : (∀ G, Valid G → ∃ π, Holds G π) ↔ Supply :=
  LogicUnity.CrossRepo.RealizeObservers.names_supply

end

section
open LogicUnity.CrossRepo.RealizeObservers RawBLPWellFormed LaverDoughertyJech

/-- All valid tapes are realized with the extra actor iff Laver's F is total. The theorem is an
equivalence; it does not say that either side holds. -/
theorem all_orbits_iff_total : (∀ G, Valid G → ∃ π, Traversed G π) ↔ FTotal :=
  LogicUnity.CrossRepo.RealizeObservers.names_F

end

section
open LogicUnity.CrossRepo.RealizeObservers LaverDoughertyJech

/-- The generator carries every proper name to a proper name iff Laver's F is total. -/
theorem generator_iff_total :
    (∀ P, RealizeObservers.Finite P → RealizeObservers.Finite (liftList .gen P)) ↔ FTotal :=
  LogicUnity.CrossRepo.RealizeObservers.generator_iff

end

section
open LogicUnity.CrossRepo.RealizeObservers RealizeLaverLimit
open RealizeRowSolver (Test)
variable {θ : ℕ → Ultrafilter Stack}

/-- For finitely many row conditions with signs a program decides whether one expression meets them all. -/
theorem finite_solver (u : ∀ i, AtMark (θ i) i) (T : List Test) :
    (RealizeRowSolver.solve T).isSome = true ↔ ∃ c, Signed θ c T :=
  LogicUnity.CrossRepo.RealizeObservers.solve u T

end

/-! ### Product tails, over a normal measure and under total F (A-R1673) -/

section
open LogicUnity.CrossRepo.RealizeProducts AppDyadicCritical RealizeQiSource RealizeQiComparison
  RealizeLaverLimit
variable (H : Leveled)

/-- Assume total F. An idempotent that contains all products of all tails can have the finite profile k
iff the critical index k occurs arbitrarily late. The measure is not used here. -/
theorem tail_spectrum (f : ℕ → Code) (k : ℕ) :
    Admits (packets f) (edge k) ↔ ∀ n, ∃ i ≥ n, index H (f i) = k :=
  LogicUnity.CrossRepo.RealizeProducts.finite_spectrum _ f k

end

section
open LogicUnity.CrossRepo.RealizeProducts LogicUnity.TrackA AppRibbonCopy AppDyadicCritical
  RealizeQiSource RealizeLaverLists RealizeQiComparison RealizePair SubtleOmega
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω} {Y : Type v}
  [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y) {E : EmbeddingAlgebra.{0,w} ℕ}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C) (H : Leveled)
local notation "W" => eval C j
open RealizeObservers
variable {f : ℕ → Code}
include L

/-- Assume a representation of the seed dilator of a normal measure, total F, and strictly growing
critical indices. One idempotent, supported on every tail, compares expressions as their values in the
given model on ℕ, and so do all its images. The images differ from it. -/
theorem tail_transfer (l : StrictMono (index H ∘ f)) :
    ∃ P, FreeIdem P ∧ Tails (packets f) P ∧
      (∀ a b, Experiments D C j P a b ↔ W a = W b) ∧
      ∀ c, FreeIdem (liftList c P) ∧ Tails ((packets f).map (actList c)) (liftList c P) ∧
        liftList c P ≠ P ∧ ∀ a b, Experiments D C j (liftList c P) a b ↔ W a = W b :=
  by apply LogicUnity.CrossRepo.RealizeProducts.transfer <;> first | assumption | infer_instance

end

section
open LogicUnity.CrossRepo.RealizeProducts LogicUnity.TrackA LogicUnity.TrackA.Raw AppRibbonCopy
  AppDyadicCritical RealizeQiSource RealizeQiTrace RealizeLaverLists RealizePair SubtleOmega
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω} {Y : Type v}
  [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y) {E : EmbeddingAlgebra.{0,w} ℕ}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C) (H : Leveled)
local notation "W" => eval C j
open RealizeObservers
include L H
open RealizeBranches (AtLimit pointCode)

/-- The same for a branch at a limit of tapes, with the hypothesis `AtLimit`. -/
theorem branch_transfer {G : Pat} {T : Deck} (h : AtLimit C j G T) :
    ∃ P, FreeIdem P ∧ Tails (packets (pointCode G T)) P ∧
      (∀ a b, Experiments D C j P a b ↔ W a = W b) ∧
      ∀ c, FreeIdem (liftList c P) ∧
        Tails ((packets (pointCode G T)).map (actList c)) (liftList c P) ∧
        liftList c P ≠ P ∧ ∀ a b, Experiments D C j (liftList c P) a b ↔ W a = W b :=
  by apply LogicUnity.CrossRepo.RealizeProducts.limit_transfer <;> first | assumption | infer_instance

end

/-! ### Under I3, predilator fragments (A-R2349 to 2351) -/

section
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
  Order
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {X : Type} [LinearOrder X]
  (z : (universeAlgebra ho).A)
local notation "O" => Set.Iio o
open AppDyadicCritical
variable (L : Leveled)

/-- `z` is a moving elementary map of the rank (I3); total F enters as the presentation `L`. The part of
the critical predilator with at most k weights above d preserves well-orders. -/
theorem fragment_wellordered [WellFoundedLT X] (d : O) (k : ℕ) : WellFoundedLT (Part z L d k X) :=
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces.well_ordered _ _ d k

end

section
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
  Order LaverFBridge
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {X : Type} [LinearOrder X] {d : Set.Iio o} {k : ℕ}
  (z : (universeAlgebra ho).A)
open AppDyadicCritical
variable (L : Leveled) (v : kappa (universeAlgebra ho) z 0 ≤ d ∨ 0 < k)

/-- The part is normal if d is at least the critical point or k is positive. -/
theorem fragment_normal (a : Part z L d k X) (x : X) :
    a < axis z L v x ↔ ∀ c ∈ (pred z L d k).supp a, c < x :=
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces.normal _ _ _ a x

end

section
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
  Order LaverFBridge
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {X : Type} [LinearOrder X] {k : ℕ}
  (z : (universeAlgebra ho).A)
local notation "κ" => kappa (universeAlgebra ho) z
open AppDyadicCritical
variable (L : Leveled)

/-- On finite orders of size at most m+k the part with cap κₘ is the whole predilator. -/
theorem fragment_agrees [Fintype X] {m : ℕ} (h : Fintype.card X ≤ m+k) :
    Function.Bijective (forget z L (κ m) k X) :=
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces.full_finite _ _ h

end

section
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
  Order LaverFBridge
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {d : Set.Iio o} {k : ℕ}
  (z : (universeAlgebra ho).A)
local notation "κ" => kappa (universeAlgebra ho) z
open AppDyadicCritical
variable (L : Leveled)
local notation "Ω₀" => FirstUncountable

/-- On ω₁ the part has order type ω₁, under the same condition on d and k. -/
theorem fragment_type (v : κ 0 ≤ d ∨ 0 < k) : Nonempty (Part z L d k Ω₀ ≃o Ω₀) :=
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces.part_type _ _ v

end

section
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
  Order
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : (universeAlgebra ho).A)

/-- The whole predilator passes the countable test iff, for some presentation, the parts have upper maps
that fit together. Whether they do is open. -/
theorem fragments_test (k : ℕ) : Critical ↔ ∃ L, Inequalities z L k :=
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces.critical_iff _ k

end

end LogicUnity.CrossRepo.TMainStageAlgebra

import LogicUnity.CrossRepo.RawValidCallOrder
import LogicUnity.CrossRepo.JointPinsRankMeasure
import LogicUnity.CrossRepo.SubtleOmegaMeasurable
import LogicUnity.CrossRepo.BOPathSuccessorComparison
import LogicUnity.CrossRepo.BOPathSuccessorCanonical
import LogicUnity.CrossRepo.RoadCrossRootBasesUnstCone
import LogicUnity.CrossRepo.RoadCrossRootBasesTame
import LogicUnity.CrossRepo.RoadCrossRootBasesExact
import LogicUnity.CrossRepo.RoadCrossRootBasesExactNew
import LogicUnity.CrossRepo.RoadCrossRootBasesExactFive
import LogicUnity.CrossRepo.RoadCrossRootBasesUnst
import LogicUnity.CrossRepo.RoadCrossRootBasesTameFive
import LogicUnity.CrossRepo.RoadCrossRootWqoFive
import LogicUnity.CrossRepo.RoadCrossRootWqoFiveRank
import LogicUnity.CrossRepo.RealizeTapeFront
import LogicUnity.CrossRepo.RoadCrossRootComposite
import LogicUnity.CrossRepo.RoadCrossRootCompositeCanonical

/-!
# Stage 2c, all valid tapes: the entries of the column "Has"

Hypotheses that occur: a moving elementary map of a limit rank (`RankEmbedding`, `MovesObject`),
a normal measure, Laver's F total (`Leveled`), or a rank for the one root (`HasRankRaw`, `Ranked`).
-/

namespace LogicUnity.CrossRepo.TMainStage2c

set_option autoImplicit false

set_option linter.all false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! ### Validity decidable -/

section
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.TrackA.Raw OmegaLinedSeeds

/-- Validity of a tape is given by a program. -/
theorem validity {P : Pat} : Valid P ↔ patternSyntax P=true :=
  LogicUnity.CrossRepo.RawBLPWellFormed.valid_iff_syntax

end

/-! ### Ranks for every valid tape -/

section
open Order
universe u
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (e : RankEmbedding o) (h : MovesObject e)
include ho h

/-- From a moving elementary map of a limit rank (A-R1839). -/
theorem ranks_from_map (P : LogicUnity.TrackA.Raw.Pat) (v : RawBLPWellFormed.Valid P) :
    RawMacroLeaves.Ranked P :=
  by apply LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_all <;> first | assumption | infer_instance

end

section
open LogicUnity.CrossRepo.SubtleOmega
universe u
variable {Ω : Type u} [LinearOrder Ω]
open LogicUnity.TrackA.Raw RawBLPWellFormed RawMacroLeaves

/-- From a normal measure on a well-order. -/
theorem ranks_from_measure [WellFoundedLT Ω] (M : NormalMeasure Ω) :
    ∀ P : Pat, Valid P → Ranked P :=
  LogicUnity.CrossRepo.SubtleOmega.ranked_of_normalMeasure M

end

/-! ### Comparison of names of one root: stable roots (A-R2022)
`Ready P` means: P is valid, stable and has a rank. -/

section
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Successor LogicUnity.TrackA.Raw
  LogicUnity.Lanes.AstraA
variable {P : Pat} {a b : O} {xs ys : List ℕ}

/-- The scan compares names below a valid stable ranked root as their ranks. -/
theorem stable_compare (p : Ready P) (r : Names P xs a) (t : Names P ys b) :
    earlier P xs ys = true ↔ a < b :=
  LogicUnity.CrossRepo.BOPath.Successor.earlier_iff p r t

end

section
open LogicUnity.CrossRepo.BOPath.Successor LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
variable {P : Pat} {a b : O}

/-- Exactly one accepted number for each ordinal below the rank, and for no other ordinal. -/
theorem stable_names (h : Ready P) (r : HasRankRaw P a) :
    (∃! n,good P n=true ∧ names P n b) ↔ b<a :=
  LogicUnity.CrossRepo.BOPath.Successor.Ready.exact h r

end

/-! ### Comparison of names of one root: finitely many unstable tapes in the cone -/

section
open LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst

/-- With enough fuel the test decides whether the condition `Tame` holds. -/
theorem tame_test : ∀ n {P : Pat}, Valid P → P.length ≤ n+2 → (tameB n P = true ↔ Tame P) :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.tameB_spec

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst

/-- The test is primitive recursive. -/
theorem tame_primitive : Primrec tameP :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.tameP_pr

end

section
open LogicUnity.TrackA.Raw RawBLPWellFormed
open RawMacroLeaves (Ranked)
open BOPath.Successor
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
variable {P : Pat} {a b : O} {xs ys : List ℕ}

/-- For a valid ranked root that passes the test the scan compares names as their ranks. -/
theorem tame_compare (v : Valid P) (r : Ranked P) (t : tameB P.length P = true) (n : Names P xs a) (m : Names P ys b) : BOPath.earlier P xs ys = true ↔ a < b :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.tame_compare v r t n m

end

section
open LogicUnity.TrackA.Raw BOPath.Successor
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
variable {P : Pat} {a b : O}

/-- The canonical names for such roots. -/
theorem tame_names (h : Tried P) (r : HasRankRaw P a) : (∃! n, good P n = true ∧ names P n b) ↔ b < a :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.Tried.exact h r

end

section
open LogicUnity.TrackA.Raw RawRankCutCertificates LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
variable {P : Pat} {a : O}

/-- The accepted names in the order of the scan are the ordinals below the rank. -/
noncomputable def tame_iso (h : Tried P) (r : HasRankRaw P a) : BOPath.Successor.precedes P ≃r ((· < ·) : Set.Iio a → _ → Prop) :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.Tried.iso h r

end

/-! ### The exact condition, and a second comparison -/

section
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.Lanes.AstraA2
  RawCallOrder RawLiteralReach
open RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
variable {P : Pat}

/-- For a valid ranked root the scan is right iff it is right between any two children of each unstable
limit tape that is reached. No decision procedure is given for this condition. -/
theorem exact_condition (v : Valid P) (r : Ranked P) : Fit P ↔ ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i j A B, rawStep Q i = some A → rawStep Q j = some B → i < j → Cross A B :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.fit_iff v r

end

section
open LogicUnity.TrackA.Raw RawBLPWellFormed
open RawMacroLeaves (Ranked)
open BOPath.Successor
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst

/-- Any answer of the second comparison is right, at every valid ranked root. -/
theorem second_compare : ∀ (k : ℕ) {P : Pat} {xs ys : List ℕ} {a b : O} {t : Bool}, Valid P → Ranked P → Names P xs a → Names P ys b → ncmp k P xs ys = some t → (t = true ↔ a < b) :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.ncmp_sound

end

section
open RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath.Successor LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst

/-- At one root with five rows it gives no answer for some names. The rank of the root is a hypothesis. -/
theorem second_silent (r : Ranked (rootF 4)) : ¬ Law (rootF 4) ∧ ¬ Answers (rootF 4) ∧ ∃ xs ys, ∃ a b : O, Names (rootF 4) (0::xs) a ∧ Names (rootF 4) (1::ys) b ∧ ∀ k, ncmp k (rootF 4) (0::xs) (1::ys) = none :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.four_no_answer r

end

/-! ### Where the scan is wrong -/

section
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.Lanes.AstraA BOPath.Successor

/-- A root with six rows and rank ω where the scan is wrong; no hypothesis. -/
theorem wrong_six : ∃ P, Valid P ∧ HasRankRaw P ω ∧ P.length = 6 ∧
    (∃ xs ys, ∃ a b : O, Names P xs a ∧ Names P ys b ∧ a < b ∧ BOPath.earlier P xs ys = false) ∧ ∃ xs ys, ∃ a : O, Names P xs a ∧ Names P ys a ∧ BOPath.earlier P xs ys = true :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.stable_needed

end

section
open LogicUnity.TrackA.Raw RawBLPWellFormed
open RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
variable {P : Pat}

/-- With at most five rows the scan fails exactly at two roots. Their ranks are hypotheses. -/
theorem wrong_five (v : Valid P) (r : Ranked P) (l : P.length ≤ 5) : Fit P ↔ P ≠ rootF 3 ∧ P ≠ rootF 4 :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.five_iff v r l

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst

/-- Under a normal measure five is the least number of rows of a failing root. -/
theorem wrong_five_measure {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (M : SubtleOmega.NormalMeasure Ω) : IsLeast failRows 5 :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.least_five_measure M

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
  LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages Hierarchy
universe u

/-- The same under a moving elementary map of a limit rank. -/
theorem wrong_five_map {o : Ordinal.{u}} (ho : Order.IsSuccPrelimit o) (e : RankEmbedding o) (h : MovesObject e) : IsLeast failRows 5 :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst.least_five_rank ho e h

end

/-! ### All pointwise-minimal charts, under total F -/

section
open LogicUnity.CrossRepo.RoadmapFront LogicUnity.TrackA.Raw
open AppDyadicCritical (Leveled)
variable (H : Leveled) (P : Pat) {xs : List ℕ}

/-- A finite list contains exactly the pointwise-minimal charts of a valid tape. Total F is needed. -/
theorem minimal_charts : xs ∈ front H P ↔ MinimalChart P xs :=
  LogicUnity.CrossRepo.RoadmapFront.exact_front _

end

/-! ### Names with comparison on the class `CompositeInput` (A-R2419, 2420) -/

section
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.TrackA.Raw
variable {P : Pat}

/-- The translation answers, with some fuel, exactly on the class. -/
theorem composite_domain :
    (∃ fuel ij, transComposite fuel P=some ij) ↔ CompositeInput P :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.transComposite_domain

end

section
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc Ordinal
  LogicUnity.TrackA.Raw RawBLPWellFormed BOPath.Above.Product PointerCover.Stack
variable {P : Pat} {fuel : ℕ} {ij : ℕ × ℕ}

/-- What it returns denotes the rank of the tape. The base is the epsilon base. -/
theorem composite_right (h : transComposite fuel P=some ij) :
    accepts epsStep ij=true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotes epsStep ij x ∧
      x<height (fun a=>ε_ a) :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.transComposite_sound h

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
  BOPath.Above.Product
variable {P : Pat} {x : O} {ij : ℕ × ℕ}

/-- The normal form is the first name of the rank. -/
theorem composite_first (h : CompositeInput P) (r : HasRankRaw P x) :
    (∃ n, transFirst n P=some ij) ↔ FirstName epsStep ij x :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_spec h r

end

section
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc
  LogicUnity.TrackA.Raw BOPath.Above.Product
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
variable {P : Pat} {x y : O} {fuel fuel' : ℕ} {ij kl : ℕ × ℕ} {Q : Pat}

/-- Two results are compared as the ranks. -/
theorem composite_compare (t : transFirst fuel P=some ij) (u : transFirst fuel' Q=some kl)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) :
    (ij=kl ↔ x=y) ∧ (cmpName epsStep ij kl).Compares x y :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_compare t u r s

end

end LogicUnity.CrossRepo.TMainStage2c

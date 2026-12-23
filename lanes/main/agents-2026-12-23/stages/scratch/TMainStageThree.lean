import LogicUnity.CrossRepo.LineagesComparison
import LogicUnity.CrossRepo.LineagesUnion
import LogicUnity.CrossRepo.LineagesScale
import LogicUnity.CrossRepo.LineagesRunIndex
import LogicUnity.CrossRepo.LineagesBaseCore
import LogicUnity.CrossRepo.LineagesLimitBlocks
import LogicUnity.CrossRepo.LineagesRepetition
import LogicUnity.CrossRepo.LineagesRestriction
import LogicUnity.CrossRepo.LineagesClassification
import LogicUnity.CrossRepo.LineagesUniform
import LogicUnity.CrossRepo.LineagesLastRow

/-!
# Stage 0+, order three below (b+1)·ω^ω: the entries of the column "Has"

`a` and `b` are the first pair with the third relation; `openBound b` is (b+1)·ω^ω.
-/

namespace LogicUnity.CrossRepo.TMainStageThree

set_option autoImplicit false

set_option linter.all false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! ### Comparison when either value is below (b+1)·ω^ω (A-R2245 to 2251) -/

section
open LogicUnity.CrossRepo.Lineages Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

/-- A first pair exists in the canonical presentation with three relations, and with it the first
comparison, for values below (b+1)·ω. -/
theorem first_pair_exists :
    ∃ a b, FirstStrictPair (canon (· ≤ 3) false) 3 a b ∧
      Primrec restartDirectBool ∧ Computable compare3 ∧
      (∀ c, pattern 3 c → (restartDirectBool c = true ↔ canonicalValue 3 c < restartLimit b)) ∧
      (∀ c d, pattern 3 c → pattern 3 d → (restartDirectBool c = true ∨ restartDirectBool d = true) →
        (compare3 (c,d) = true ↔ canonicalValue 3 c ≤ canonicalValue 3 d)) ∧
      Nonempty ((canonicalRange 3 ∩ Set.Iio (restartLimit b) : Set Ord) ≃o
        Set.Iio (Order.succ DotBuchholzReference.O * ω)) :=
  LogicUnity.CrossRepo.Lineages.first_full_range

end

section
open LogicUnity.CrossRepo.Lineages OriginalProblems.Patterns Proofs.N61
variable {a b : Ord} {R : Rows}

/-- The test and the comparison are computable. The comparison is right whenever one of the two values
is below (b+1)·ω^ω. Above that bound nothing is said. -/
theorem comparison_below (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Computable openTest ∧ Computable openCompare ∧
      (∀ c, pattern 3 c → (openTest c = true ↔ canonicalValue 3 c < openBound b)) ∧
      (∀ c i, pattern 3 c → pattern 3 i → (openTest c = true ∨ openTest i = true) →
        (openCompare (c,i) = true ↔ canonicalValue 3 c ≤ canonicalValue 3 i)) :=
  LogicUnity.CrossRepo.Lineages.union_comparison H A

end

section
open LogicUnity.CrossRepo.Lineages Ordinal OriginalProblems.Patterns Proofs.N61

/-- The bound written out. -/
theorem bound_is_power (b : Ord) : openBound b = restartWidth b * ω ^ ω :=
  LogicUnity.CrossRepo.Lineages.openBound_eq b

end

section
open Ordinal OriginalProblems.Patterns Proofs.N61
variable {a b : Ord} {R : Rows}

/-- The canonical values below the bound have order type (O+1)·ω^ω, with O the Buchholz ordinal. -/
theorem order_type_below (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Nonempty ((canonicalRange 3 ∩ Set.Iio (restartWidth b * ω ^ ω) : Set Ord) ≃o
      Set.Iio (Order.succ DotBuchholzReference.O * ω ^ ω)) :=
  LogicUnity.CrossRepo.Lineages.calibrated_run H A

end

/-! ### Signed positions (A-R2233 to 2238) -/

section
open LogicUnity.CrossRepo.Lineages Proofs.N61
open Alexander313.Carlson (coreBound)

/-- With two relations and their marks, the core is the segment below C. -/
theorem signed_core_two : sourceCore 2 false Q = Set.Iio coreBound :=
  LogicUnity.CrossRepo.Lineages.signed_two

end

section
open LogicUnity.CrossRepo.Lineages OriginalProblems.Patterns Proofs.N61
open Alexander313.Carlson (coreBound)
variable {a b : Ord} {R : Rows}

/-- With three relations, the part of the core up to b is the segment below C and the anchored part. -/
theorem signed_core_three (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    sourceCore 3 false R ∩ Set.Iic b = Set.Iio coreBound ∪ AnchoredCore₂ Q a b :=
  LogicUnity.CrossRepo.Lineages.three_relative H A

end

section
open LogicUnity.CrossRepo.Lineages Proofs.N61

/-- In the canonical presentation the signed core for three relations contains every ordinal below its
first horizon. -/
theorem signed_core_interval :
    canonicalCore 3 false ∩ Set.Iio horizon = Set.Iio horizon :=
  LogicUnity.CrossRepo.Lineages.ii7_signed_interval

end

section
open LogicUnity.CrossRepo.Lineages OriginalProblems.Patterns Proofs.N61
open Alexander313.Carlson (coreBound)
variable {x a b : Ord} {R : Rows} {n : ℕ}

/-- Below (b+1)·ω the core consists of copies of its first part, for three or more relations. -/
theorem signed_core_repeats (H : presents (· ≤ n) false R) (p : 3 ≤ n)
    (A : FirstStrictPair S₃ 3 a b) :
    (x ∈ sourceCore n false R ∧ x < restartLimit b) ↔
      ∃ (k : ℕ) (y : Ord), y ≤ b ∧ (y < coreBound ∨ y ∈ AnchoredCore₂ Q a b) ∧
        x = restartWidth b * (k : Ord) + y :=
  LogicUnity.CrossRepo.Lineages.restart_core_iff H p A

end

section
open Ordinal Proofs.N61
variable {n : ℕ}

/-- For three or more relations the order type of the unmarked values exceeds (O+1)·ω. -/
theorem unmarked_type_beyond (p : 3 ≤ n) :
    Order.succ DotBuchholzReference.O * ω < canonicalAnswer n :=
  LogicUnity.CrossRepo.Lineages.beyond_unmarked p

end

section
open LogicUnity.CrossRepo.Lineages Ordinal Proofs.N61
variable {n : ℕ}

/-- The order type of the signed core exceeds the horizon times ω. -/
theorem signed_type_beyond (p : 3 ≤ n) : horizon * ω < canonicalCoreType n false :=
  LogicUnity.CrossRepo.Lineages.beyond_signed p

end

section
open OriginalProblems.Patterns Proofs.N27 Proofs.N61
variable {R : Rows} {n : ℕ}
open RnGeneralCoreHierarchy
variable {r m : ℕ}

/-- Below the core bound for m relations the marks for m relations are the same in every presentation
with more of them. -/
theorem signed_restriction (p : 1 ≤ m) (H : presents (· ≤ n) false R) (s : m ≤ n)
    {f g : Fin r → Ord} (F : StrictMono f) (G : StrictMono g)
    (b : ∀ i, f i < coreBoundN m) (l : g ≤ f) :
    signedDiagram R n false g = signedDiagram R n false f ↔
      signedDiagram (canon (· ≤ m) false) m false g =
        signedDiagram (canon (· ≤ m) false) m false f :=
  LogicUnity.CrossRepo.Lineages.signed_agree p H s F G b l

end

/-! ### Well-quasi-order criteria on height ideals (A-R2229 to 2231) -/

section
open LogicUnity.CrossRepo.Lineages OriginalProblems.Patterns RnPatternWQODichotomy
variable {n : ℕ} {A : ℕ → Prop}

/-- For a class of codes closed under smaller heights: exact embedding is a well-quasi-order iff the
heights are bounded. -/
theorem embedding_wqo_iff (u : 2 ≤ n) (H : HeightIdeal n A) :
    ii4 n A (CodeEmbN n) ↔ BoundedOn A n :=
  LogicUnity.CrossRepo.Lineages.exact_iff u H

end

section
open LogicUnity.CrossRepo.Lineages OriginalProblems.Patterns RnPatternWQODichotomy
variable {n : ℕ} {A : ℕ → Prop}

/-- The same for covering, with a bound only for the codes in which the last relation is active. -/
theorem covering_wqo_iff (u : 2 ≤ n) (H : HeightIdeal n A) :
    ii4 n A (CodeCoversN n) ↔ BoundedOn (fun c => A c ∧ Active n c) n :=
  LogicUnity.CrossRepo.Lineages.covering_iff u H

end

section
open LogicUnity.CrossRepo.Lineages RnPatternWQODichotomy
variable {D : ℕ → ℕ → Prop}

/-- Codes with different numbers of relations, covering: a uniform bound suffices. -/
theorem mixed_covering (B : Uniform D) : Mixed D CodeCoversN :=
  LogicUnity.CrossRepo.Lineages.mixed_bounded B

end

section
open LogicUnity.CrossRepo.Lineages RnPatternWQODichotomy
variable {D : ℕ → ℕ → Prop}

/-- Codes with different numbers of relations, exact embedding: a uniform bound and a bound on the
number of relations are necessary and sufficient. -/
theorem mixed_embedding_iff (H : Ideals D) :
    Mixed D CodeEmbN ↔ Uniform D ∧ RowBound D :=
  LogicUnity.CrossRepo.Lineages.mixed_exact_iff H

end

end LogicUnity.CrossRepo.TMainStageThree

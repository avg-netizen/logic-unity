import Alexander313.Carlson.Patterns
import Alexander313.Carlson.LeastCopyCompleteness
import Alexander313.Carlson.CoreIsominimal
import Alexander313.Carlson.Core
import Alexander313.Carlson.ExactLeastCopyAgreement
import Alexander313.Carlson.UnconditionalRealization
import Alexander313.Carlson.ComputablePointedComparison
import Alexander313.Carlson.ComputablePointedPresentation
import LogicUnity.CrossRepo.RnCarlson313
import LogicUnity.CrossRepo.RnSignedCore313
import LogicUnity.CrossRepo.RnCategoricity
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.LineagesComparison
import LogicUnity.CrossRepo.BOPathPrimitiveOrder
import LogicUnity.CrossRepo.BOPathPrimitiveSelect
import LogicUnity.CrossRepo.BOPathPrimitiveIndex
import LogicUnity.CrossRepo.BOPathPrimitiveCalculus
import LogicUnity.CrossRepo.BOPathReversal

/-!
# Stage 0, pure R₂: the entries of the column "Has"

Every theorem below is restated with all its hypotheses and proved by the cited theorem.
No theorem of stage 0 has a hypothesis beyond the ones written in it. The language of all four
benchmark results is pure: the order and the two reflection relations, without zero and sum.
-/

namespace LogicUnity.CrossRepo.TMainStage0

set_option autoImplicit false

set_option linter.all false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! ### Benchmark 1: which finite patterns occur -/

section
open Alexander313.Carlson.Str

/-- Every finite set of ordinals, with the order, R₁ and R₂, is a pattern (six finite conditions). -/
theorem finite_sets_are_patterns (U : Finset Ordinal.{0}) : (ofOrdinals U).IsPattern :=
  Alexander313.Carlson.Str.ofOrdinals_isPattern U

end

section
open Alexander313.Carlson

/-- Every pattern on finitely many rationals occurs among the ordinals. The copy is exact, lies
pointwise below every covering, is isominimal, correct at each level and generates its closures. -/
theorem patterns_occur (P : Str ℚ) (hP : P.IsPattern) :
    ∃ h : ℚ → Ordinal.{0},
      Str.IsIso P (Str.ofOrdinals (P.U.image h)) h ∧
      (∀ g : ℚ → Ordinal.{0}, P.CoveringR g → ∀ x ∈ P.U, h x ≤ g x) ∧
      IsominimalOrdinalSet (P.U.image h) ∧
      (∀ (T : Finset Ordinal.{0}) (k : Lvl),
        Str.KCorrect (Str.ofOrdinals (P.U.image h)) (Str.ofOrdinals T) k) ∧
      (∀ V : Finset Ordinal.{0}, P.U.image h ⊆ V →
        (∀ z ∈ V, ∃ p ∈ P.U.image h, z ≤ p) →
        Str.Generates (Str.ofOrdinals (P.U.image h)) (Str.ofOrdinals V)) :=
  Alexander313.Carlson.exists_complete_minimal_ordinal_copy P hP

end

section
open Alexander313.Carlson

/-- The ordinals that lie in some isominimal finite set are exactly those below C (`coreBound`). -/
theorem core_is_segment (a : Ordinal.{0}) :
    (∃ U : Finset Ordinal.{0}, a ∈ U ∧ IsominimalOrdinalSet U) ↔ a < coreBound :=
  Alexander313.Carlson.isominimal_core_iff_lt a

end

section
open Alexander313.Carlson Ordinal

/-- C is countable. -/
theorem core_countable : coreBound < ω₁ :=
  Alexander313.Carlson.coreBound_lt_omega_one

end

/-! ### Benchmark 2: unique pointwise-least copies -/

section
open Alexander313.Carlson

/-- The pointwise-least copy of a pattern lies below C. -/
theorem least_copy_in_core (P : Str ℚ) (hP : P.IsPattern) :
    ∃ h : ℚ → Ordinal.{0},
      Str.IsIso P (Str.ofOrdinals (P.U.image h)) h ∧
      (∀ x ∈ P.U, h x < coreBound) ∧
      ∀ g : ℚ → Ordinal.{0}, P.CoveringR g → ∀ x ∈ P.U, h x ≤ g x :=
  Alexander313.Carlson.exists_minimal_copy_in_core P hP

end

section
open Alexander313.Carlson Alexander313.Carlson.Str

/-- An exact part of a pattern keeps its least ordinals in the larger pattern. -/
theorem least_copies_agree {P Q : Str ℚ} (d : Exact P Q)
    (A : PatternRealization P) (B : PatternRealization Q) :
    ∀ x ∈ P.U, B.label x = A.label x :=
  Alexander313.Carlson.Str.Exact.least_copy_agrees d A B

end

section
open Alexander313.Carlson
variable {P : Str ℚ} (A : PatternRealization P)

/-- The labels of any realization of the pattern are pointwise below every covering. -/
theorem least_against_coverings {g : ℚ → Ordinal.{0}} (hg : P.CoveringR g)
    {x : ℚ} (hx : x ∈ P.U) : A.label x ≤ g x :=
  Alexander313.Carlson.PatternRealization.seed_minimal _ hg hx

end

/-! ### Benchmark 3: a computable comparison of names -/

section
open Alexander313.Carlson Alexander313.Carlson.PointedPattern

/-- A name is a pattern with a marked point. The program answers equality, order, R₁ and R₂ rightly. -/
theorem pointed_compare (p q : PointedPattern) :
    ((compare p q).eq = true ↔ p.iota = q.iota) ∧
    ((compare p q).le = true ↔ p.iota ≤ q.iota) ∧
    ((compare p q).lt = true ↔ p.iota < q.iota) ∧
    ((compare p q).one = true ↔ R1 p.iota q.iota) ∧
    ((compare p q).two = true ↔ R2 p.iota q.iota) :=
  Alexander313.Carlson.PointedPattern.compare_correct p q

end

section
open Alexander313.Carlson Alexander313.Carlson.ComputablePointedPresentation

/-- On natural numbers: every ordinal below C is the value `label n` of some number n. -/
theorem every_point_named (a : Ordinal.{0}) (ha : a < coreBound) :
    ∃ n, label n = a :=
  by first | (exact Alexander313.Carlson.ComputablePointedPresentation.label_surjective a ha; trace "W every_point_named Alexander313.Carlson.ComputablePointedPresentation.label_surjective a ha") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ a ha; trace "W every_point_named Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ a ha") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ _ a ha; trace "W every_point_named Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ _ a ha") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ _ _ a ha; trace "W every_point_named Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ _ _ a ha") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ _ _ _ a ha; trace "W every_point_named Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ _ _ _ a ha") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ _ _ _ _ a ha; trace "W every_point_named Alexander313.Carlson.ComputablePointedPresentation.label_surjective _ _ _ _ _ a ha") | (apply Alexander313.Carlson.ComputablePointedPresentation.label_surjective <;> (first | assumption | infer_instance); trace "W every_point_named by apply Alexander313.Carlson.ComputablePointedPresentation.label_surjective <;> first | assumption | infer_instance")

end

section
open Alexander313.Carlson Alexander313.Carlson.ComputablePointedPresentation

/-- Every number names an ordinal below C. -/
theorem names_in_core (n : ℕ) : label n < coreBound :=
  by first | (exact Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound n; trace "W names_in_core Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound n") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ n; trace "W names_in_core Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ n") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ _ n; trace "W names_in_core Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ _ n") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ _ _ n; trace "W names_in_core Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ _ _ n") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ _ _ _ n; trace "W names_in_core Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ _ _ _ n") | (exact Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ _ _ _ _ n; trace "W names_in_core Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound _ _ _ _ _ n") | (apply Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound <;> (first | assumption | infer_instance); trace "W names_in_core by apply Alexander313.Carlson.ComputablePointedPresentation.label_lt_coreBound <;> first | assumption | infer_instance")

end

section
open Alexander313.Carlson.ComputablePointedPresentation

/-- The comparison of two numbers is computable, with five answers. (Not stated: primitive recursive.) -/
theorem numbers_computable : Computable₂ comparison :=
  by first | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_computable; trace "W numbers_computable Alexander313.Carlson.ComputablePointedPresentation.comparison_computable") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _; trace "W numbers_computable Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _ _; trace "W numbers_computable Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _ _") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _ _ _; trace "W numbers_computable Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _ _ _") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _ _ _ _; trace "W numbers_computable Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _ _ _ _") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _ _ _ _ _; trace "W numbers_computable Alexander313.Carlson.ComputablePointedPresentation.comparison_computable _ _ _ _ _") | (apply Alexander313.Carlson.ComputablePointedPresentation.comparison_computable <;> (first | assumption | infer_instance); trace "W numbers_computable by apply Alexander313.Carlson.ComputablePointedPresentation.comparison_computable <;> first | assumption | infer_instance")

end

section
open Alexander313.Carlson Alexander313.Carlson.ComputablePointedPresentation

/-- The answers are equality, the two orders, R₁ and R₂ of the values. Several numbers can have one value. -/
theorem numbers_compare (m n : ℕ) :
    ((comparison m n).1 = true ↔ label m = label n) ∧
    ((comparison m n).2.1 = true ↔ label m ≤ label n) ∧
    ((comparison m n).2.2.1 = true ↔ label m < label n) ∧
    ((comparison m n).2.2.2.1 = true ↔ R1 (label m) (label n)) ∧
    ((comparison m n).2.2.2.2 = true ↔ R2 (label m) (label n)) :=
  by first | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_correct m n; trace "W numbers_compare Alexander313.Carlson.ComputablePointedPresentation.comparison_correct m n") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ m n; trace "W numbers_compare Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ m n") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ _ m n; trace "W numbers_compare Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ _ m n") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ _ _ m n; trace "W numbers_compare Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ _ _ m n") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ _ _ _ m n; trace "W numbers_compare Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ _ _ _ m n") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ _ _ _ _ m n; trace "W numbers_compare Alexander313.Carlson.ComputablePointedPresentation.comparison_correct _ _ _ _ _ m n") | (apply Alexander313.Carlson.ComputablePointedPresentation.comparison_correct <;> (first | assumption | infer_instance); trace "W numbers_compare by apply Alexander313.Carlson.ComputablePointedPresentation.comparison_correct <;> first | assumption | infer_instance")

end

section
open Alexander313.Carlson.ComputablePointedPresentation

/-- One machine gives these answers and halts on every pair. -/
theorem numbers_program : ∃ machine : Nat.Partrec.Code, ∀ m n : ℕ,
    machine.eval (Nat.pair m n) = Part.some (Encodable.encode (comparison m n)) :=
  by first | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_program; trace "W numbers_program Alexander313.Carlson.ComputablePointedPresentation.comparison_program") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_program _; trace "W numbers_program Alexander313.Carlson.ComputablePointedPresentation.comparison_program _") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_program _ _; trace "W numbers_program Alexander313.Carlson.ComputablePointedPresentation.comparison_program _ _") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_program _ _ _; trace "W numbers_program Alexander313.Carlson.ComputablePointedPresentation.comparison_program _ _ _") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_program _ _ _ _; trace "W numbers_program Alexander313.Carlson.ComputablePointedPresentation.comparison_program _ _ _ _") | (exact Alexander313.Carlson.ComputablePointedPresentation.comparison_program _ _ _ _ _; trace "W numbers_program Alexander313.Carlson.ComputablePointedPresentation.comparison_program _ _ _ _ _") | (apply Alexander313.Carlson.ComputablePointedPresentation.comparison_program <;> (first | assumption | infer_instance); trace "W numbers_program by apply Alexander313.Carlson.ComputablePointedPresentation.comparison_program <;> first | assumption | infer_instance")

end

section
open LogicUnity.CrossRepo.RnCarlson313 OriginalProblems.Patterns
variable {c : ℕ}

/-- A natural number is a code for two relations iff it is non-empty and its rational tape is a pattern. -/
theorem codes_are_patterns : pattern 2 c ↔ 0 < size c ∧ (seed c).toStr.IsPattern :=
  LogicUnity.CrossRepo.RnCarlson313.pattern_iff

end

section
open LogicUnity.CrossRepo.RnCarlson313

/-- The comparison of codes is a total computable function. (Not stated: primitive recursive.) -/
theorem test_is_computable : Computable test :=
  LogicUnity.CrossRepo.RnCarlson313.test_computable

end

section
open LogicUnity.CrossRepo.RnCarlson313

/-- It compares the values. The value of a code is the greatest ordinal of its least copy. -/
theorem test_is_right (a b : ℕ) : test (a,b) = true ↔ value a ≤ value b :=
  LogicUnity.CrossRepo.RnCarlson313.test_correct a b

end

section
open LogicUnity.CrossRepo.RnCarlson313 OriginalProblems.Patterns Alexander313.Carlson
variable {c : ℕ}

/-- Inside one least copy the relations R₁ and R₂ are those written in the code. -/
theorem relations_read_off (hc : pattern 2 c) (i j : Fin (size c)) :
    (rel c 1 i j ↔ R1 (coord c i) (coord c j)) ∧
    (rel c 2 i j ↔ R2 (coord c i) (coord c j)) :=
  LogicUnity.CrossRepo.RnCarlson313.exact_rows hc i j

end

section
open LogicUnity.CrossRepo.RnCarlson313 OriginalProblems.Patterns
variable {c : ℕ}

/-- The copy of a code is pointwise below every covering. -/
theorem least_copy_of_code (hc : pattern 2 c) {f} (hf : covers rows 2 c f) (i : Fin (size c)) :
    coord c i ≤ f i :=
  LogicUnity.CrossRepo.RnCarlson313.coord_le hc hf i

end

section
open LogicUnity.CrossRepo.RnCarlson313 Alexander313.Carlson

/-- Every value lies below C. -/
theorem value_in_core (c : ℕ) : value c < coreBound :=
  LogicUnity.CrossRepo.RnCarlson313.value_lt_coreBound c

end

section
open OriginalProblems.Patterns (Rows presents pattern valueIs)

/-- The same computable test compares the values in every presentation of the two relations. -/
theorem same_test_everywhere {R : Rows} (hp : presents (· ≤ 2) false R) :
    (∀ c, pattern 2 c → valueIs R 2 c (RnCarlson313.value c)) ∧
    Computable RnCarlson313.test ∧ ∀ c d, RnCarlson313.test (c,d) = true ↔
      RnCarlson313.value c ≤ RnCarlson313.value d :=
  LogicUnity.CrossRepo.RnCoreConverse313.signed_comparison hp

end

/-! ### Benchmark 4: agreement between hierarchies on the patterns they share -/

section
open LogicUnity.CrossRepo.RnCategoricity Alexander313.Carlson
variable {β : Type*} [LinearOrder β]

/-- Let B be a well-order with two relations that satisfy the one-way reflection laws (the structure
`SoundHierarchy`). The core of B with both relations is an initial segment of the core of R₂. -/
theorem cores_agree (B : SoundHierarchy β) :
    ∃ (e : {x : β // CorePointB B x} ≃o Set.Iio (coreHeight B)),
      coreHeight B ≤ coreBound ∧
      (∀ x y, B.r₁ x.val y.val ↔ R1 (e x).val (e y).val) ∧
      (∀ x y, B.r₂ x.val y.val ↔ R2 (e x).val (e y).val) :=
  LogicUnity.CrossRepo.RnCategoricity.categoricity_orderTwo B

end

section
open LogicUnity.CrossRepo.RnCategoricity Alexander313.Carlson
variable {β : Type*} [LinearOrder β]

/-- If B covers every seed, the two cores are isomorphic. The covering is a hypothesis. -/
theorem cores_equal (B : SoundHierarchy β)
    (hall : ∀ P : CoreSeed, BCovered B P.1.toStr) :
    coreHeight B = coreBound ∧
    ∃ (e : {x : β // CorePointB B x} ≃o Set.Iio coreBound),
      (∀ x y, B.r₁ x.val y.val ↔ R1 (e x).val (e y).val) ∧
      (∀ x y, B.r₂ x.val y.val ↔ R2 (e x).val (e y).val) :=
  LogicUnity.CrossRepo.RnCategoricity.categoricity_full_of_all_covered B hall

end

section
open LogicUnity.CrossRepo.RnCategoricity OriginalProblems.Patterns
variable {β : Type*} [LinearOrder β]

/-- For patterns covered by B the order of their values in B is given by one computable test. -/
theorem values_agree (B : SoundHierarchy β)
    (c d : ℕ) (hc : pattern 2 c) (hd : pattern 2 d)
    (hcovc : BCovered B (RnCarlson313.seed c).toStr)
    (hcovd : BCovered B (RnCarlson313.seed d).toStr) :
    bValue B c hc hcovc ≤ bValue B d hd hcovd ↔ RnCarlson313.test (c, d) = true :=
  LogicUnity.CrossRepo.RnCategoricity.bValue_le_iff_test B c d hc hd hcovc hcovd

end

section
open LogicUnity.CrossRepo.RnCategoricity OriginalProblems.Patterns Alexander313.Carlson

/-- A presentation of the first two reflection relations covers every seed, so its core is the full core. -/
theorem two_rows_cover_all {R : Rows} (hp : presents (· ≤ 2) false R) :
    ∃ e : Subtype (CorePointB (signedHierarchy_of_presentsTwo hp)) ≃o Set.Iio coreBound,
      ∀ x y, (R 1 x.1 y.1 ↔ R1 (e x).1 (e y).1) ∧ (R 2 x.1 y.1 ↔ R2 (e x).1 (e y).1) :=
  LogicUnity.CrossRepo.RnCategoricity.signedHierarchy_of_presentsTwo_full hp

end

section
open LogicUnity.CrossRepo.RnCategoricity OriginalProblems.Patterns Alexander313.Carlson

/-- The same for the first two relations of a presentation with more relations. -/
theorem more_rows_cover_all {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) :
    ∃ e : Subtype (CorePointB (allRowHierarchy_on_core hR h1 h2)) ≃o Set.Iio coreBound,
      ∀ x y, (R 1 x.1.1 y.1.1 ↔ R1 (e x).1 (e y).1) ∧
             (R 2 x.1.1 y.1.1 ↔ R2 (e x).1 (e y).1) :=
  LogicUnity.CrossRepo.RnCategoricity.allRowHierarchy_on_core_full hR h1 h2

end

/-! ### The height C identified independently -/

section
open Alexander313.Carlson (coreBound)

/-- C is the Buchholz ordinal of the reference module. -/
theorem height_is_buchholz : coreBound = DotBuchholzReference.O :=
  LogicUnity.CrossRepo.HeightWilkenTrace.C_eq_O

end

section
open Alexander313.Carlson (coreBound)
open Wilken2021 (oneInf stdΩ Ladder)

/-- C is Wilken's value. -/
theorem height_is_wilken : coreBound = oneInf stdΩ :=
  LogicUnity.CrossRepo.HeightWilkenTrace.C_eq_W

end

section
open Alexander313.Carlson (coreBound)
open LogicUnity.TrackA.Raw

/-- C is the rank of the tape BO in the raw calculus. -/
theorem height_is_tape_rank :
    HasRankRaw LogicUnity.Lanes.AstraA.Named.bo coreBound :=
  LogicUnity.CrossRepo.HeightWilkenTrace.rank_coreBound

end

section
open Alexander313.Carlson (coreBound)

/-- C is the order type of the canonical values of the unmarked patterns. -/
theorem height_is_answer : DotAnswerCoreWall.A = coreBound :=
  LogicUnity.CrossRepo.HeightWilkenTrace.A_eq_C

end

section
open Proofs.N61

/-- The two sets of values with this order type are different: one is a proper part of the other. -/
theorem images_differ : canonicalRange 2 ⊂ canonicalCore 2 false :=
  LogicUnity.CrossRepo.Lineages.image_proper

end

/-! ### A primitive recursive well-order of type C (A-R1923) -/

section
open LogicUnity.CrossRepo.BOPath.Primitive

/-- The order on the natural numbers is primitive recursive. -/
theorem order_primitive : PrimrecRel precedes :=
  LogicUnity.CrossRepo.BOPath.Primitive.precedes_pr

end

section
open LogicUnity.CrossRepo.BOPath.Primitive

/-- It is a well-order. -/
theorem order_well : IsWellOrder ℕ precedes :=
  LogicUnity.CrossRepo.BOPath.Primitive.standard

end

section
open LogicUnity.CrossRepo.BOPath.Primitive
open Alexander313.Carlson (coreBound)

/-- Its order type is C. -/
theorem order_type : Ordinal.type precedes = coreBound :=
  LogicUnity.CrossRepo.BOPath.Primitive.type_eq

end

section
open LogicUnity.CrossRepo.BOPath.Primitive

/-- The position of the number i is the value of its code. -/
theorem order_position (i : ℕ) : Ordinal.typein precedes i = (code i).val :=
  LogicUnity.CrossRepo.BOPath.Primitive.measure i

end

section
open LogicUnity.CrossRepo.BOPath.Primitive

/-- The translation from the natural numbers to codes of BO addresses is primitive recursive. -/
theorem address_primitive : Primrec address :=
  LogicUnity.CrossRepo.BOPath.Primitive.address_pr

end

section
open LogicUnity.CrossRepo.BOPath.Primitive

/-- So is the way back. -/
theorem index_primitive : Primrec index :=
  LogicUnity.CrossRepo.BOPath.Primitive.index_pr

end

section
open LogicUnity.CrossRepo.BOPath.Primitive

/-- The way back is a left inverse. -/
theorem index_of_address (n : ℕ) : index (address n) = n :=
  LogicUnity.CrossRepo.BOPath.Primitive.index_address n

end

section
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Primitive Notation

/-- On valid codes it is a right inverse as well. -/
theorem address_of_index {k : ℕ} (v : valid k = true) : address (index k) = k :=
  by apply LogicUnity.CrossRepo.BOPath.Primitive.address_index <;> first | assumption | infer_instance

end

/-! ### Cut-elimination heights and the consistency reversal (A-R1912, 1924) -/

section
open LogicUnity.CrossRepo.BOPath.Primitive

/-- The height after cut elimination is a primitive recursive function of the two heights. -/
theorem height_primitive : Primrec₂ height :=
  LogicUnity.CrossRepo.BOPath.Primitive.height_pr

end

section
open LogicUnity.CrossRepo.BOPath.Primitive CarlsonRankedBetaCalculus

/-- A derivation of height i with cuts of rank below j becomes one without cuts, of the computed height.
The rules are infinitary; this is a statement about derivability, not a program on derivations. -/
theorem cuts_removed {Γ : Sequent} {i j : ℕ}
    (h : (Γ,i) ∈ PseudoderivableSet (numeric (CInf (SigmaAt (Ordinal.typein precedes j))))) :
    Derivable (numeric (CInf ∅)) (Γ,height i j) :=
  LogicUnity.CrossRepo.BOPath.Primitive.normalize h

end

section
open LogicUnity.CrossRepo.BOPath.Primitive CarlsonRankedBetaCalculus

/-- The empty sequent has no derivation with heights in this order, whatever cuts are allowed. -/
theorem no_empty_sequent (cuts : Set IFormula) (i : ℕ) :
    (∅,i) ∉ PseudoderivableSet (numeric (CInf cuts)) :=
  LogicUnity.CrossRepo.BOPath.Primitive.consistent cuts i

end

section
open CarlsonRankedBetaCalculus
variable {W : Type*}

/-- For any relation used as heights: it is well-founded iff the empty sequent has no pseudo-derivation. -/
theorem consistency_is_wellfoundedness (r : W → W → Prop) (cuts : Set IFormula) :
    WellFounded r ↔ ∀ w, (∅,w) ∉ PseudoderivableSet (RankedProd (CInf cuts) r) :=
  LogicUnity.CrossRepo.BOPath.Notation.Semantics.wf_iff r cuts

end

section
open CarlsonRankedBetaCalculus
variable {W : Type*}

/-- The same below one height: no pseudo-derivation of the empty sequent there iff it is accessible. -/
theorem consistency_locally (r : W → W → Prop) (w : W) (cuts : Set IFormula) :
    (∅,w) ∉ PseudoderivableSet (RankedProd (CInf cuts) r) ↔ Acc r w :=
  LogicUnity.CrossRepo.BOPath.Notation.Semantics.local_iff r w cuts

end

end LogicUnity.CrossRepo.TMainStage0

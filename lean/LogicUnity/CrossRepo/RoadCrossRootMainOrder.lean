import LogicUnity.CrossRepo.RoadCrossRootMain
import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftGap
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftAnti
import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeMain
import LogicUnity.CrossRepo.RoadCrossRootOpsCountFive
import LogicUnity.CrossRepo.RoadCrossRootOpsCountMap
import LogicUnity.CrossRepo.RoadCrossRootWqoZlow
import LogicUnity.CrossRepo.RoadCrossRootBasesTame
import LogicUnity.CrossRepo.RoadCrossRootBasesExactNew
/-!
# CROSS-ROOT: orders on tapes, closure of the classes, one common root, and the known cases of the main question

A continuation of `RoadCrossRootMain`, where the words are explained; it stands on `RoadCrossRootMainComp` and is not imported by `RoadCrossRootMain`. Nothing new is proved: the proofs only apply the theorems named in them. The open points are in `RoadCrossRootMainOpen`.

`C` is `coreBound`, the rank of the seed. `InCh P`: the tape `P` is reached by calls from a tape of the chain. `CNam` is the type of the canonical names, `u.ord` the ordinal of `u`.
`numU θ k` is the number of names below `θ` whose least tape in the chain cones has `k` rows. `Cla` lists the seven classes, `c.In` is membership in the class `c`.
"The scan" is the comparison of two names of one root by numbers of rows (A-R2022): `earlier P xs ys`. The five rules are numbered as in `lanes/main/cross-root/EXPOSITION.md`, section 1.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Main
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open LogicUnity.Lanes.AstraA2 (Stable)
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Calc.Gen
open Alexander313.Carlson (coreBound)
open scoped Ordinal
set_option autoImplicit false
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## 10. Orders that are read from the rows, for tapes reached from the chain -/

section
variable {P Q : Pat} {x y θ : O} {u v w : CNam}

/-- **The number of names with `k` rows has an exponential bound exactly below `C`**; otherwise it is at least `k^(k/2604)` for all large `k`, and always at most `k^(2k)`. -/
theorem growth_below_C (θ : O) : ((∃ a, ∀ k, numU θ k ≤ a^k) ↔ θ < coreBound) ∧
    ((∃ a, ∀ k, numU θ k ≤ a^k) ∨ ∀ k, 217*868^2 ≤ k → k^k ≤ (numU θ k)^2604) ∧ ∀ k, numU θ k ≤ k^(2*k) := ⟨growth_iff,growth_gap θ⟩

/-- **An embedding of rows that respects the ranks below `C`.** `NestEmb P Q` is decidable and does not speak of ranks: an increasing map of the rows that keeps kind and level, with a gap condition. Only the rank of `P` has to be below `C`. -/
theorem embedding_rank (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) (l : x < coreBound) (h : Shape.NestEmb P Q) : x ≤ y := nest_rank hP hQ r s l h

/-- **Below each `θ < C` it is a well-quasi-order**, and below `C` as a whole it is not: there are infinitely many tapes with ranks below `C` of which none embeds in another. -/
theorem embedding_wqo : (∀ θ < coreBound, ∀ P : ℕ → Pat, (∀ i, InCh (P i)) → (∀ i, ∃ x < θ, HasRankRaw (P i) x) → ∃ i j, i < j ∧ Shape.NestEmb (P i) (P j)) ∧
    ∃ P : ℕ → Pat, (∀ k, InCh (P k) ∧ ∃ x < coreBound, HasRankRaw (P k) x) ∧ ∀ i j, i ≠ j → ¬ Shape.NestEmb (P i) (P j) :=
  ⟨fun _ l => nest_wqo l,let ⟨P,h,_,n⟩ := nest_antichain; ⟨P,h,n⟩⟩

/-- **The wider embedding**, in which kind and level may grow, is a partial order on the names below `C`, and the order of the ordinals extends it. `liftC u v` is `LiftEmb` for the least tapes of `u` and `v`. -/
theorem wider_embedding : (∀ u v : CNam, u.ord < coreBound → v.ord < coreBound → liftC u v → u.ord ≤ v.ord) ∧ (∀ u : CNam, u.ord < coreBound → liftC u u) ∧
    (∀ u v : CNam, u.ord < coreBound → v.ord < coreBound → liftC u v → liftC v u → u = v) ∧
    ∀ u v w : CNam, u.ord < coreBound → v.ord < coreBound → w.ord < coreBound → liftC u v → liftC v w → liftC u w :=
  ⟨fun _ _ a b => liftC_ord a b,fun _ a => liftC_refl a,fun _ _ a b => liftC_antisymm a b,fun _ _ _ a b c => liftC_trans a b c⟩

/-- **A conditional statement**: the wider embedding is a well-quasi-order on the names below `C` if `Nest.GapLaw` holds, a statement on finite ordered trees with labelled edges. `GapLaw` is proved in a module that is not imported here: `gap_law_holds` in `RoadCrossRootWqoGapMap`. -/
theorem wider_embedding_wqo (H : Nest.GapLaw) : WellQuasiOrdered fun u v : {u : CNam // u.ord < coreBound} => liftC u.1 v.1 := lift_names H
end

/-! ## 11. The classes -/

section
open Calc.Gen.Count
variable {P : Pat}

/-- **One covering for the class `OrdP`**: it contains the coverings `covP` and `covW`, is reflexive and transitive, a well-quasi-order, and respects the ranks; both ways it holds exactly for equal ranks. -/
theorem one_covering : (∀ (P Q : Pat) (p : OrdP P) (q : OrdP Q), covP P Q p q = true → covOne P Q p q = true) ∧
    (∀ (P Q : Pat) (p : OrdP P) (q : OrdP Q), Wide.covW P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = true → covOne P Q p q = true) ∧
    (∀ (P : Pat) (p : OrdP P), covOne P P p p = true) ∧
    (∀ (P Q R : Pat) (p : OrdP P) (q : OrdP Q) (r : OrdP R), covOne P Q p q = true → covOne Q R q r = true → covOne P R p r = true) ∧
    (∀ (f : ℕ → Pat) (h : ∀ n, OrdP (f n)), ∃ i j, i < j ∧ covOne (f i) (f j) (h i) (h j) = true) ∧
    (∀ (P Q : Pat) (p : OrdP P) (q : OrdP Q) (v w : O), covOne P Q p q = true → HasRankRaw P v → HasRankRaw Q w → v ≤ w) ∧
    ∀ (P Q : Pat) (p : OrdP P) (q : OrdP Q) (v w : O), HasRankRaw P v → HasRankRaw Q w → (covOne P Q p q = true ∧ covOne Q P q p = true ↔ v = w) := covL_joins

/-- **Which class contains which**: the table `Cla.sub`, for all 49 pairs. -/
theorem classes_map (a b : Cla) : (∀ P, a.In P → b.In P) ↔ a.sub b = true := class_map a b

/-- **Under what the classes are closed**: the table `ans5` of the seven classes against eight operations, with 54 of 56 answers. The two that are open are the calls by rule 4 for `OrdK` and for `OrdC`. -/
theorem classes_closed : (∀ (c : Cla) (o : Count.Op) (b : Bool), ans5 c o = some b → (o.Closed c.In ↔ b = true)) ∧
    ∀ (c : Cla) (o : Count.Op), ans5 c o = none ↔ o = .limit ∧ (c = .ordK ∨ c = .ordC) := ⟨class_closed5,ans5_open⟩

/-- **Down to the first tape under rule 4 no tape leaves its class** (`Calc.Unary`: a call by rule 2, 3 or 5). -/
theorem read_down {c : Cla} (h : c.In P) : ∃ Q, Relation.ReflTransGen Calc.Unary P Q ∧ c.In Q ∧ (Raw.case Q = .limit ∨ Raw.case Q = .zero) := first_limit h
end

/-! ## 12. Two names of one root -/

section
open Calc.Gen.Unst BOPath.Successor
variable {P : Pat} {a b : O} {xs ys : List ℕ}

/-- **The scan is right at every valid ranked root that passes a test**, and the test is primitive recursive. It says that no unstable tape under rule 4 is reached (`Tame`). -/
theorem one_root_compare : (∀ (P : Pat) (xs ys : List ℕ) (a b : O), Valid P → Ranked P → tameP P = true → Names P xs a → Names P ys b → (earlier P xs ys = true ↔ a < b)) ∧
    Primrec tameP ∧ ∀ P, Valid P → (tameP P = true ↔ Tame P) :=
  ⟨fun P _ _ _ _ v r t n m => tame_compare v r (tameP_eq v ▸ t) n m,tameP_pr,fun P v => by rw [tameP_eq v]; exact tameB_spec _ v (by omega)⟩

/-- **One accepted name for each ordinal below the rank of such a root** (`good`: the program accepts the number; `names P n b`: the address with number `n` denotes `b`). -/
theorem one_root_names (v : Valid P) (r : HasRankRaw P a) (t : tameP P = true) : (∃! n, good P n = true ∧ names P n b) ↔ b < a :=
  Tried.exact ⟨v,⟨_,r⟩,tameP_eq v ▸ t⟩ r

/-- **When the scan is right at any valid ranked root** (`Fit P`): exactly if it is right between the names of any two calls of each unstable tape under rule 4 that is reached (`Cross A B`). This is a reduction, not a test. -/
theorem one_root_exact (v : Valid P) (r : Ranked P) : Fit P ↔ ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i j A B, rawStep Q i = some A → rawStep Q j = some B → i < j → Cross A B :=
  Unst.fit_iff v r

/-- **A comparison that is never wrong at a valid ranked root**, stable or not. It can fail to answer (`Unst.four_no_answer`, for a root with five rows, if this has a rank). -/
theorem one_root_other {k : ℕ} {t : Bool} (v : Valid P) (r : Ranked P) (n : Names P xs a) (m : Names P ys b) (h : ncmp k P xs ys = some t) : t = true ↔ a < b := ncmp_sound k v r n m h
end

/-! ## 13. Known cases of the main question -/

/-- **One partial recursive function names the ranks on `NamedC tabS`**, so on `OrdK`: it halts on every valid tape of the class with a rank below H, with a name of the rank. For all valid tapes with a rank below H this is the open `Open.MainQuestion`. -/
theorem main_question_known : Open.Names (NamedC tabS) ∧ Open.Names OrdK := ⟨Comp.names_named,Comp.names_ordK⟩

/-- **Membership in `OrdK` and in `OrdC`** has a partial recursive test that halts on every valid tape with a rank; each answer is right, on every tape. -/
theorem membership_test : (∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ OrdK P) ∧
    ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ OrdC P := ⟨Comp.ordK_test,Comp.ordC_test⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Main

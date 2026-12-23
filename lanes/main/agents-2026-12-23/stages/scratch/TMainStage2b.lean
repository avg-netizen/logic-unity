import LogicUnity.CrossRepo.PointerCoverParseTape
import LogicUnity.CrossRepo.PointerCoverParseCompare
import LogicUnity.CrossRepo.PointerCoverParseWqo
import LogicUnity.CrossRepo.PointerCoverNormalTape
import LogicUnity.CrossRepo.PointerCoverNormalOptimal
import LogicUnity.CrossRepo.PointerCoverNormalIso
import LogicUnity.CrossRepo.PointerCoverTypeExact
import LogicUnity.CrossRepo.BOPathArityDerivative
import LogicUnity.CrossRepo.PointerCoverBetaCalculus
import LogicUnity.CrossRepo.RoadCrossRootTotal
import LogicUnity.CrossRepo.RoadCrossRootCanonical
import LogicUnity.CrossRepo.RoadCrossRootEmbedding
import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
import LogicUnity.CrossRepo.RoadCrossRootWalkNormal
import LogicUnity.CrossRepo.RoadCrossRootWalkExec
import LogicUnity.CrossRepo.RoadCrossRootWalkNormalRun
import LogicUnity.CrossRepo.RoadStem256

/-!
# Stage 2b, Mixed tapes: the entries of the column "Has"

`Jumps T F` says that T is a family of base steps whose blocks compute the function F.
It is a condition on the presentation; the last theorem gives the member with F = ε.
-/

namespace LogicUnity.CrossRepo.TMainStage2b

set_option autoImplicit false

set_option linter.all false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! ### Recognition from the raw tape -/

section
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse LogicUnity.TrackA.Raw BOPath.Above
variable {T : ℕ → Pat}

/-- The parser accepts a raw tape iff it is the tape of a legal Mixed term. -/
theorem tape_recognized (g : Product.Segment T) (U : Pat) :
    (decode (T 5) U).isSome = true ↔ InLanguage T U :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.decode_spec g U

end

/-! ### Exact comparison -/

section
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse LogicUnity.TrackA.Raw BOPath.Above
variable {T : ℕ → Pat} {U V : Pat} {S : ℕ → Pat}

/-- The comparison of raw tapes answers exactly on the two languages. -/
theorem compare_answers (g : Product.Segment T) (k : Product.Segment S) :
    (compareTapes (T 5) (S 5) U V).isSome = true ↔ InLanguage T U ∧ InLanguage S V :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.compare_domain g k

end

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
  LogicUnity.TrackA.Raw RawBLPWellFormed BOPath.Above.Product
variable {T : ℕ → Pat} {F : K → K} {U V : Pat} {S : ℕ → Pat} {r : Ordering}

/-- Its answer is the comparison of the two ranks. -/
theorem compare_right (g : Jumps T F) (k : Jumps S F)
    (h : compareTapes (T 5) (S 5) U V = some r) :
    Valid U ∧ Valid V ∧ ∃ x y : K, HasRankRaw U x ∧ HasRankRaw V y ∧ r.Compares x y :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.compare_correct g k h

end

/-! ### Structural well-quasi-order -/

section
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse LogicUnity.TrackA.Raw

/-- The structural covering relation on the tapes is a well-quasi-order. -/
theorem tapes_wqo (b f : ℕ → Pat) (u : ∀ i, (decode (b i) (f i)).isSome = true) :
    ∃ i j, i < j ∧ covers (b i) (b j) (f i) (f j) = true :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.covers_wqo b f u

end

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
  LogicUnity.TrackA.Raw BOPath.Above.Product
variable {T : ℕ → Pat} {F : K → K} {U V : Pat} {S : ℕ → Pat} {G : K → K} {x y : K}

/-- It respects ranks. -/
theorem tapes_wqo_monotone (g : Jumps T F) (k : Jumps S G) (l : F ≤ G)
    (h : covers (T 5) (S 5) U V = true)
    (a : HasRankRaw U x) (b : HasRankRaw V y) : x ≤ y :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.covers_mono g k l h a b

end

/-! ### A canonical representative of least depth -/

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal LogicUnity.TrackA.Raw RawBLPWellFormed
  BOPath.Above.Product
variable {T : ℕ → Pat} {F : K → K} {U : Pat} {x : K}

/-- Every tape of the language has a canonical one of the same rank. -/
theorem canonical_exists (g : Jumps T F) (l : Parse.InLanguage T U) (a : HasRankRaw U x) :
    ∃ V, rewriteTape (T 5) (T 5) U = some V ∧ standard (T 5) V ∧ Valid V ∧ HasRankRaw V x :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.standard_exists g l a

end

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
  LogicUnity.TrackA.Raw BOPath.Above.Product
variable {T : ℕ → Pat} {F : K → K} {U V : Pat} {x : K}

/-- Two canonical tapes of the same rank are equal. -/
theorem canonical_unique (g : Jumps T F) (l : standard (T 5) U) (r : standard (T 5) V)
    (a : HasRankRaw U x) (b : HasRankRaw V x) : U = V :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.standard_unique g l r a b

end

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal LogicUnity.TrackA.Raw
  BOPath.Above.Product
variable {T : ℕ → Pat} {F : K → K} {p q : Mixed}
open Parse (Efficient Bounded)

/-- A term whose rank is at least as large needs at least the depth of the canonical term. -/
theorem canonical_least_depth (h : Jumps T F) (l : p.legal) (v : p.rank F ≤ q.rank F) :
    Bounded q.depth (canonical p) :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.canonical_minimum h l v

end

/-! ### Literal base change -/

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
  LogicUnity.TrackA.Raw BOPath.Above.Product
variable {T : ℕ → Pat} {F : K → K} {S : ℕ → Pat} {G : K → K}

/-- Changing the base steps is an order isomorphism of the canonical tapes. -/
noncomputable def base_change (g : Jumps T F) (k : Jumps S G) :
    before (B := T 5) ≃r before (B := S 5) :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.changeBase g k

end

/-! ### The exact order type of positions -/

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
  Ordinal BOPath.Above.Product

/-- The canonical codes over the epsilon steps, in the order of their ranks, have as order type the
first fixed point of the function φ(1,0,0,x). This counts ranks without repetition. -/
theorem positions_type :
    Ordinal.type (before (B := epsStep 5)) = Ordinal.deriv
      (FiniteArityVeblen.V (fun x : K => (ω:K)^x) [1,0,0]) 0 :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.qi_type

end

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
  Ordinal LogicUnity.TrackA.Raw BOPath.Above.Product
variable {T : ℕ → Pat} {F : K → K}

/-- The same type for every family of base steps that computes some function F. -/
theorem positions_type_all (g : Jumps T F) :
    @Ordinal.type (Code (T 5)) before (wellOrder g) =
      Ordinal.deriv (FiniteArityVeblen.V (fun x : K => (ω:K)^x) [1,0,0]) 0 :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.supported_type g

end

section
open LogicUnity.CrossRepo.BOPath.Above.Product Ordinal

/-- The member that all statements with `Jumps T F` can be used with: the epsilon steps. -/
theorem epsilon_member : Jumps epsStep (fun x=>ε_ x) :=
  LogicUnity.CrossRepo.BOPath.Above.Product.epsilon_jump

end

/-! ### The ranked β-calculus (A-R2313) -/

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration LogicUnity.TrackA.Raw
  BOPath.Above.Product CarlsonRankedBetaCalculus
variable {T : ℕ → Pat} {F : K → K}

/-- Derivations ranked by canonical tapes are the derivations ranked by the ordinals of those tapes. -/
theorem beta_ranks (g : Jumps T F) {S : Type*} (C : RuleSystem S)
    (s : S) (u : Code (T 5)) :
    Derivable (movingRanked (T 5) C) (s, u) ↔
      Derivable (RankedProd C ((· < ·) : K → K → Prop)) (s, idxOf g u) :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.moving_derivable_iff g C s u

end

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration LogicUnity.TrackA.Raw
  BOPath.Above.Product CarlsonRankedBetaCalculus
variable {T : ℕ → Pat} {F : K → K}

/-- Cuts are removed, and one computed tape bounds the new derivation. Derivability, not a program. -/
theorem beta_cut_free (g : Jumps T F) {Γ : Sequent} (u v : Code (T 5))
    (d : (Γ, u) ∈ PseudoderivableSet (movingRanked (T 5) (CInf (SigmaAt (idxOf g v))))) :
    Derivable (movingRanked (T 5) (CInf ∅)) (Γ, movingReserve g u v) :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.moving_cut_free g u v d

end

section
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration LogicUnity.TrackA.Raw
  BOPath.Above.Product CarlsonRankedBetaCalculus
variable {T : ℕ → Pat} {F : K → K}

/-- The empty sequent has no pseudo-derivation with these ranks. -/
theorem beta_consistent (g : Jumps T F) (u : Code (T 5)) (cuts : Set IFormula) :
    (∅, u) ∉ PseudoderivableSet (movingRanked (T 5) (CInf cuts)) :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.moving_consistent g u cuts

end

section
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal CarlsonRankedBetaCalculus

/-- An order on the canonical codes is well-founded iff it gives no pseudo-derivation of the empty sequent. -/
theorem beta_reversal (r : QiCode → QiCode → Prop) (cuts : Set IFormula) :
    WellFounded r ↔ ∀ u : QiCode, (∅, u) ∉ PseudoderivableSet (RankedProd (CInf cuts) r) :=
  LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.qi_wf_iff_consistent r cuts

end

/-! ### A chain name for the exact rank (A-R2404 to A-R2410) -/

section
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
  BOPath.Above.Product
variable {T : ℕ → Pat} {F : O → O} {P : Pat}

/-- A name is returned exactly on the recognized tapes. -/
theorem chain_name_domain (g : Jumps T F) :
    (mixedName g P).isSome=true ↔ recognized T P=true :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_domain g

end

section
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc
  LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.Lanes.AstraA BOPath.Above.Product
  PointerCover.Stack
variable {T : ℕ → Pat} {F : O → O} {P : Pat} {ij : ℕ×ℕ}

/-- The name denotes the exact rank, is in the least root with a name for it, and is compared rightly. -/
theorem chain_name_exact (g : Jumps T F) (e : mixedName g P=some ij) :
    Valid P ∧ accepts T ij=true ∧ ∃ x, HasRankRaw P x ∧ denotes T ij x ∧ x<height F ∧
      (∀ n, (∃ c, denotes T (n,c) x) ↔ ij.1≤n) ∧
      ∀ kl y, denotes T kl y → (cmpName T kl ij).Compares y x :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_spec g e

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
  BOPath.Above.Product
variable {T : ℕ → Pat} {F : O → O} {P X : Pat} {x y : O} {ij kl : ℕ×ℕ}

/-- Equal names mean equal ranks. -/
theorem chain_name_equal (g : Jumps T F) (e : mixedName g P=some ij) (f : mixedName g X=some kl)
    (r : HasRankRaw P x) (s : HasRankRaw X y) : ij=kl ↔ x=y :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_eq g e f r s

end

section
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc
  LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.Lanes.AstraA BOPath.Above.Product
  PointerCover.Stack
variable {T : ℕ → Pat} {F : O → O} {P : Pat} {ij : ℕ×ℕ}

/-- The canonical name is the first name of the rank. -/
theorem chain_name_first (g : Jumps T F) (e : canonicalName g P=some ij) :
    Valid P ∧ accepts T ij=true ∧ ∃ x, HasRankRaw P x ∧ FirstName T ij x ∧ x<height F :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.canonicalName_spec g e

end

section
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc
  LogicUnity.TrackA.Raw BOPath.Above.Product PointerCover.Stack
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O}

/-- On canonical codes the names are ordered as the codes. -/
theorem chain_name_order (g : Jumps T F) (p q : Mixed.Normal.Code (T 5)) :
    ltName T (codeName g p) (codeName g q)=true ↔ Mixed.Normal.before p q :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.codeName_before g p q

end

section
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc
  LogicUnity.TrackA.Raw BOPath.Above.Product PointerCover.Stack
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O}

/-- Above every accepted name there is the name of a Mixed code in the same root. -/
theorem chain_name_cofinal (g : Jumps T F) {ij : ℕ×ℕ} (h : accepts T ij=true) :
    ∃ p : Mixed.Normal.Code (T 5), (codeName g p).1=ij.1 ∧ ltName T ij (codeName g p)=true :=
  LogicUnity.CrossRepo.RoadCrossRoot.Calc.exact_root_cofinal g h

end

/-! ### A translator that runs -/

section
open LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.TrackA.Raw RawBLPWellFormed
  LogicUnity.Lanes.AstraA BOPath.Above.Product PointerCover.Stack
variable {T : ℕ → Pat} {F : O → O} {P : Pat} {fuel : ℕ}

/-- What the translator returns, at any fuel, is an accepted walk and denotes the rank of the tape. -/
theorem runs_right (g : Jumps T F) {i : CutAddr} (k : transMixedR T fuel P = some i) :
    acceptsC T i = true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesC T i x ∧ x < height F :=
  LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_sound g k

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.TrackA.Raw BOPath.Above.Product
  PointerCover.Stack LogicUnity.CrossRepo.RoadCrossRoot.Calc
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {p : Mixed}
open Mixed.Normal

/-- On the tape of a legal term it returns a walk from some fuel on. The fuel has no stated bound. -/
theorem runs_total (g : Jumps T F) (v : p.legal) :
    ∃ fuel ms, transMixedR T fuel (p.tape T) = some (lastStage (form p),ms) ∧
      denotesC T (lastStage (form p),ms) (p.rank F) :=
  LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_total g v

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.TrackA.Raw BOPath.Above.Product
  PointerCover.Stack
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {P : Pat}

/-- It answers with some fuel exactly on the recognized tapes. -/
theorem runs_domain (g : Jumps T F) :
    (∃ fuel i, transMixedR T fuel P = some i) ↔
      (Mixed.Normal.describe (T 5) P).isSome = true :=
  LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_domain g

end

section
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk
  LogicUnity.TrackA.Raw BOPath.Above.Product
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {a : O} {fuel : ℕ} {i k : CutAddr}

/-- The normal form denotes the same ordinal in the least possible root. -/
theorem normal_right (g : Jumps T F) (p : denotesC T i a)
    (h : qiNormalizeC T fuel i = some k) :
    denotesC T k a ∧ ∀ n, (∃ c, denotes T (n,c) a) ↔ k.1 ≤ n :=
  LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_sound g p h

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.TrackA.Raw BOPath.Above.Product
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {a : O} {i : CutAddr}

/-- It is returned from some fuel on. -/
theorem normal_total (g : Jumps T F) (p : denotesC T i a) :
    ∃ f, ∀ fuel, f ≤ fuel → ∃ k, qiNormalizeC T fuel i = some k :=
  LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_halts g p

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.TrackA.Raw BOPath.Above.Product
set_option quotPrecheck false in
local notation "O" => Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {a b : O} {fuel fuel' : ℕ} {i j : CutAddr}

/-- Two normal forms are equal iff the ordinals are. -/
theorem normal_compares (g : Jumps T F) (p : denotesC T i a) (q : denotesC T j b)
    {k k' : CutAddr} (h : qiNormalizeC T fuel i = some k)
    (h' : qiNormalizeC T fuel' j = some k') : k = k' ↔ a = b :=
  LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_iff g p q h h'

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Walk BOPath.Above.Product
  LogicUnity.CrossRepo.RoadCrossRoot.Calc

/-- An executed translation, checked by the kernel. -/
theorem run_example : transMixedR epsStep 27 (first.tape epsStep) = some (0,moveWalk) :=
  LogicUnity.CrossRepo.RoadCrossRoot.Walk.first_exec

end

section
open LogicUnity.CrossRepo.RoadCrossRoot.Walk BOPath.Above.Product
  LogicUnity.CrossRepo.RoadCrossRoot.Calc

/-- An executed translation followed by the normal form. -/
theorem run_normal_example :
    (transMixedR epsStep 27 (first.tape epsStep)).bind (qiNormalizeC epsStep 27) =
      some (0,moveWalk) :=
  LogicUnity.CrossRepo.RoadCrossRoot.Walk.translate_normal

end

/-! ### The least chart of the stem -/

section


/-- No hypothesis: the stem has the pointwise-least chart [0,1,2,4,256]. This is one tape; least charts
of Mixed tapes in general are not claimed. -/
theorem stem_chart : RealizeTapePointwise.Least BOPath.Above.Product.stem [0,1,2,4,256] :=
  LogicUnity.CrossRepo.RoadStem256.stem_least

end

end LogicUnity.CrossRepo.TMainStage2b

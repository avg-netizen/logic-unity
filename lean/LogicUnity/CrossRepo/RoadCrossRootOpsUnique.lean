import LogicUnity.CrossRepo.RoadCrossRootOpsCone

/-!
# CROSS-ROOT: canonical names, and canonical tapes for the whole class `OrdK`

A name is a walk from a chain root; many walks name one ordinal. `canN i`: the name computed from the cut of the ordinal in the names.
* **`canN_spec`, `canN_iff`**: it names the same ordinal, and two names have equal values exactly for equal ordinals.
* **`canonK P p`, for `p : OrdK P`**: the tape of the canonical name, another choice than `canonZ`. **`canonK_in`, `canonK_rank`, `canonK_iff`, `canonK_idem`**.
* `canon_all`: every ordinal below the height has exactly one canonical name.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (named_iff)
variable {P Q : Pat} {x y : O} {i j : CutAddr}

/-! ## The cut of a name -/

/-- The walk exists. -/
def isName (i : CutAddr) : Bool := (cwalk (family epsStep i.1) i.2).isSome

theorem isName_iff : isName i = true ↔ ∃ x, denotesE epsStep i x := by
  unfold isName
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨Q,w⟩
    obtain ⟨x,r⟩ := ((rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 w)).ranked
    exact ⟨x,Q,w,r⟩
  · rintro ⟨x,Q,w,_⟩
    exact ⟨Q,w⟩

/-- The names above the ordinal of `i`. -/
def cutNm (i : CutAddr) (j : CutAddr) : Bool := isName j && ltE epsStep i j

theorem cutNm_iff (d : denotesE epsStep i x) : cutNm i j = true ↔ ∃ c, denotesE epsStep j c ∧ x < c := by
  unfold cutNm
  rw [Bool.and_eq_true,isName_iff]
  constructor
  · rintro ⟨⟨c,e⟩,l⟩; exact ⟨c,e,(comparisonE epsilon_jump d e).mp l⟩
  · rintro ⟨c,e,l⟩; exact ⟨⟨c,e⟩,(comparisonE epsilon_jump d e).mpr l⟩

theorem cutNm_cut (d : denotesE epsStep i x) : Cut epsStep x (cutNm i) := fun j c e => by
  rw [cutNm_iff d]
  exact ⟨fun ⟨c',e',l⟩ => denotesE_unique e' e ▸ l,fun l => ⟨c,e,l⟩⟩

/-- **The cut depends on the ordinal only.** -/
theorem cutNm_eq (d : denotesE epsStep i x) (e : denotesE epsStep j x) : cutNm i = cutNm j := by
  funext k
  rw [Bool.eq_iff_iff,cutNm_iff d,cutNm_iff e]

/-! ## The canonical name -/

theorem cutNm_halts (h : isName i = true) : ∃ f, (nameOfCut epsStep (cutNm i) f).isSome = true := by
  obtain ⟨x,d⟩ := isName_iff.mp h
  obtain ⟨k,⟨N,s⟩,_⟩ := nameOfCut_settles epsilon_jump (cutNm_cut d) ((named_iff epsilon_jump).mp ⟨i,d⟩)
  exact ⟨N,by rw [s N le_rfl]; rfl⟩

/-- **The canonical name.** -/
def canN (i : CutAddr) (h : isName i = true) : CutAddr :=
  (nameOfCut epsStep (cutNm i) (Nat.find (cutNm_halts h))).get (Nat.find_spec (cutNm_halts h))

theorem canN_spec (h : isName i = true) (d : denotesE epsStep i x) : denotesE epsStep (canN i h) x :=
  nameOfCut_sound epsilon_jump (cutNm_cut d) (Option.some_get _).symm

theorem canN_eq (h : isName i = true) (k : isName j = true) (d : denotesE epsStep i x) (e : denotesE epsStep j x) : canN i h = canN j k := by
  have q := cutNm_eq d e
  unfold canN
  congr 1
  simp only [q]

/-- **Equal canonical names exactly for equal ordinals.** -/
theorem canN_iff (h : isName i = true) (k : isName j = true) (d : denotesE epsStep i x) (e : denotesE epsStep j y) :
    x = y ↔ canN i h = canN j k := by
  constructor
  · rintro rfl; exact canN_eq h k d e
  · intro q
    have a := canN_spec h d
    rw [q] at a
    exact denotesE_unique a (canN_spec k e)

/-- **Every ordinal below the height has exactly one canonical name.** -/
theorem canon_all (l : x < height εF) : ∃! j, denotesE epsStep j x ∧ ∃ i h, j = canN i h := by
  obtain ⟨i,d⟩ := (named_iff epsilon_jump).mpr l
  have h := isName_iff.mpr ⟨x,d⟩
  refine ⟨canN i h,⟨canN_spec h d,i,h,rfl⟩,?_⟩
  rintro _ ⟨e,i',h',rfl⟩
  obtain ⟨y,d'⟩ := isName_iff.mp h'
  have := denotesE_unique (canN_spec h' d') e
  exact canN_eq h' h (this ▸ d') d

/-! ## The canonical tape -/

/-- The tape at the end of a walk. -/
def tapeN (i : CutAddr) : Pat := (cwalk (family epsStep i.1) i.2).getD []

theorem tapeN_spec (d : denotesE epsStep i x) : OrdK (tapeN i) ∧ HasRankRaw (tapeN i) x := by
  obtain ⟨Q,w,h,r⟩ := name_tape d
  unfold tapeN
  rw [w]; exact ⟨h,r⟩

theorem nameOf_is (p : OrdK P) : isName (nameOf P p) = true := isName_iff.mpr ((nameOf_spec p).imp fun _ h => h.2)

/-- The canonical name of the rank of a tape of `OrdK`. -/
def canM (P : Pat) (p : OrdK P) : CutAddr := canN (nameOf P p) (nameOf_is p)

theorem canM_spec (p : OrdK P) (r : HasRankRaw P x) : denotesE epsStep (canM P p) x := by
  obtain ⟨y,s,d⟩ := nameOf_spec p
  exact canN_spec _ (hasRankRaw_unique s r ▸ d)

/-- **The canonical tape of a tape of `OrdK`.** -/
def canonK (P : Pat) (p : OrdK P) : Pat := tapeN (canM P p)

theorem OrdK.rank (p : OrdK P) : ∃ x, HasRankRaw P x := p.low.imp fun _ h => h.1

theorem canonK_in (p : OrdK P) : OrdK (canonK P p) := by
  obtain ⟨x,r⟩ := p.rank
  exact (tapeN_spec (canM_spec p r)).1

theorem canonK_rank (p : OrdK P) : HasRankRaw P x ↔ HasRankRaw (canonK P p) x := by
  obtain ⟨y,r⟩ := p.rank
  have s := (tapeN_spec (canM_spec p r)).2
  exact ⟨fun h => hasRankRaw_unique r h ▸ s,fun h => hasRankRaw_unique s h ▸ r⟩

theorem canM_eq (p : OrdK P) (q : OrdK Q) (r : HasRankRaw P x) (s : HasRankRaw Q x) : canM P p = canM Q q := by
  obtain ⟨a,ra,da⟩ := nameOf_spec p
  obtain ⟨b,rb,db⟩ := nameOf_spec q
  exact canN_eq _ _ (hasRankRaw_unique ra r ▸ da) (hasRankRaw_unique rb s ▸ db)

/-- **Equal canonical tapes exactly for equal ranks.** -/
theorem canonK_iff (p : OrdK P) (q : OrdK Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) : x = y ↔ canonK P p = canonK Q q := by
  constructor
  · rintro rfl; rw [canonK,canonK,canM_eq p q r s]
  · intro e
    have h := (canonK_rank p).mp r
    rw [e] at h
    exact hasRankRaw_unique h ((canonK_rank q).mp s)

/-- **The canonical tape is its own canonical tape.** -/
theorem canonK_idem (p : OrdK P) (q : OrdK (canonK P p)) : canonK (canonK P p) q = canonK P p := by
  obtain ⟨x,r⟩ := p.rank
  exact ((canonK_iff q p ((canonK_rank p).mp r) r).mp rfl)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canon_all

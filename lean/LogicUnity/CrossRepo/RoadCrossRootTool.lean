import LogicUnity.CrossRepo.RoadCrossRootUniqTotal
import LogicUnity.CrossRepo.RoadCrossRootWqoTape
import LogicUnity.CrossRepo.RoadCrossRootLeafJoin
import LogicUnity.CrossRepo.RoadCrossRootLeafSame
import LogicUnity.CrossRepo.RoadCrossRootFastRead
import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
import LogicUnity.CrossRepo.RoadCrossRootWqoTrb
import LogicUnity.CrossRepo.RoadCrossRootFastAll
import LogicUnity.CrossRepo.RoadCrossRootToolTerm

/-!
# CROSS-ROOT: questions about a tape and proved answers

The programs behind the command-line tool `lanes/main/agents-2026-12-23/tape-tool/`. `answer` maps a
`Request` to a `Reply`; `Reply.Means` is the statement behind a reply, and **`answer_means`** proves it for every
request. Nothing new is computed: `answer` calls `patternSyntax`, `noteFor`, a reader equal to `descT`, the writers `tapeS`, `tapeW`
and `tapeZ`, the texts of the searches `askF`, `askB leafK` and `nameJ` over that reader, `valP`, the comparisons
`Te.cmp`, `cmpE`, `Tr.le`, and the arithmetic of the terms `Te`.

* `reader`: **the one place where the exact reader is chosen.** Any program with a proof that it equals `descT`
  can be put there; no other line of this file or of the tool changes. Now it is `rdB`: the test on the
  normal form with tables.
* `look`: valid or not, rank below `ε₀`, in the recursive class or not. `wide`: the class `OrdZ`, with a term for the rank.
  `inK`: the class `OrdK`; `name`: a name of the rank there.
* `inP`: the class `OrdP`, closed under products and powers of blocks, with a term for the rank; this search can take long.
* `Found`: the terms that the tool reads from a tape. `order_lt`, `order_eq`, `order_gt`: what a comparison of terms says.
  `Named`: the names that it finds. `names_lt`, `names_eq`, `names_gt`: the same for names.
* `canon_spec`: the canonical tape of a tape of `OrdZ` or `OrdP`. `Op.spec`: sum, product and power of two tapes. `write_spec`: a tape for a typed term.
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

open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_sound clearName clearName_sound)
open LogicUnity.CrossRepo.DotCrossRootGapTerm (termNameG)
open LogicUnity.CrossRepo.DotCrossRootGapTermParse (expoG)
open Joint (SoundOn low_closed nameJ nameJ_sound)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)

namespace Tool
variable {P Q S U V : Pat} {D E : Desc} {s t : Ot} {x y : O} {n : NONote} {k : ℕ}

/-! ## The reader, replaceable -/

/-- A program for the exact reader. -/
structure Reader where
  run : Pat → Option Desc
  eq : ∀ U, run U = descT U

/-- The test on the normal form with its tables, `rdB` of `WqoTrb`. The bounds on its calls are `tbsOf_calls` and `litAll_calls`; there is none on
its time. -/
def fastD (U : Pat) : Option Desc := rdB U

theorem fastD_eq (U : Pat) : fastD U = descT U := (rdB_eq U).trans (readD_eq U)

/-- **The reader that the tool uses.** To use another one, change this line only. -/
def reader : Reader := ⟨fastD,fastD_eq⟩

/-- `leafF` over a reader. -/
def leafR (r : Reader) (P : Pat) : Option Ot :=
  ((noteFor P).map fun m => .ofTm (Compose.Tm.ofNote m.1)).orElse fun _ =>
    if P = stem ++ P.drop 3 then
      ((r.run (P.drop 3)).map fun D => .ep D .z).orElse fun _ =>
        (expoP (rowsFuel (P.drop 3).length) (P.drop 3)).1.map fun A => .pw (.ofTm A) .z
    else none

theorem leafR_eq (r : Reader) (P : Pat) : leafR r P = leafF P := by
  unfold leafR leafF
  rw [r.eq,expoP_eq]

/-- `askF` over a reader. -/
def askR (r : Reader) : ℕ → Pat → Ans
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      match leafR r P with
      | some t => some (some t)
      | none => (omegaA (askR r k) P).or fun _ => (firstA (sumA (askR r k) P) P.length).or
          fun _ => backA (askR r k) P
    else some none

theorem askR_eq (r : Reader) : ∀ k, askR r k = askF k
  | 0 => by funext P; rw [askR,askF]
  | k+1 => by funext P; rw [askR,askF,askR_eq r k,leafR_eq]; rfl

/-- `lowTm` over a reader. -/
def lowR (r : Reader) (U : Pat) : Option Compose.Tm :=
  match r.run U with
  | some (.low f) => some (.ep f .z)
  | _ => none

theorem lowR_eq (r : Reader) : lowR r = lowTm := by
  funext U
  unfold lowR lowTm
  rw [r.eq]
  rfl

/-- `gapT` over a reader. -/
def gapR (r : Reader) (U : Pat) : Option Compose.Tm := expoG (lowR r) (U.length+1) U

theorem gapR_eq (r : Reader) (U : Pat) : gapR r U = gapT U := by rw [gapR,gapT,lowR_eq]

/-- `leafK` over a reader, with the quick test for the chain cones first. -/
def leafKR (r : Reader) (P : Pat) : Bool :=
  (endF (tapeFuel P.length) P).isSome || (leafR r P).isSome ||
    (decide (P = stem ++ P.drop 3) && (gapR r (P.drop 3)).isSome)

theorem leafKR_eq (r : Reader) : leafKR r = leafK := by
  funext P
  rw [leafKR,leafK,gapR_eq,leafR_eq,endF_eq,Bool.or_comm (endpointQ _ _).isSome]

/-- `gapN` over a reader. -/
def gapNR (r : Reader) (f : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then (gapR r (P.drop 3)).bind fun A => termNameG epsStep f (Compose.Tm.pow A)
  else none

theorem gapNR_eq (r : Reader) (f : ℕ) (P : Pat) : gapNR r f P = gapN f P := by rw [gapNR,gapN,gapR_eq]

/-- The text of `clauseK` with the exact reader in place of `treeG`. -/
def clauseT (r : Reader) : Joint.Clause := fun f P =>
  ((if P = stem ++ P.drop 3 then (r.run (P.drop 3)).bind (nameC f) else none).orElse
    fun _ => clearName f P).orElse fun _ => gapNR r f P

theorem clauseT_sound (r : Reader) : SoundOn Joint.Low (clauseT r) := by
  intro P f i _ h
  rcases Compose.Tm.orElse_cases h with h|h
  · rcases Compose.Tm.orElse_cases h with h|h
    · split at h
      next c =>
        obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
        rw [r.eq] at hD
        have rd := descT_sound hD
        exact ⟨D.rank,by rw [c]; exact rd.block.rank,nameC_sound rd.ok h⟩
      next => cases h
    · exact (clearName_sound h).2
  · rw [gapNR_eq] at h
    exact gapN_sound h

/-! ## The class `OrdP` over a reader -/

def descIR (r : Reader) (U : Pat) : Option (Te Ix) := (r.run U).bind fun D => (mkIx D).map fun I => .ep I .z

theorem descIR_eq (r : Reader) (U : Pat) : descIR r U = descI U := by
  unfold descIR descI
  rw [r.eq]
  split
  next e => rw [e]; rfl
  next D e =>
    have q : mkIx D = some ⟨D,(descT_sound e).ok⟩ := by rw [mkIx,dif_pos ((okD_iff D).mpr (descT_sound e).ok)]
    exact Option.bind_eq_some_iff.mpr ⟨D,e,by rw [q]; rfl⟩

def asmIR (U : Pat) : Option (Te Ix) := (expoP (rowsFuel U.length) U).1.map ofTmZ
theorem asmIR_eq (U : Pat) : asmIR U = asmI U := by rw [asmIR,asmI,expoP_eq]

/-- `expP` over a reader. -/
def expPR (r : Reader) : ℕ → Pat → Option (Te Ix)
  | 0, _ => none
  | k+1, U => (((asmIR U).orElse fun _ => descIR r U).orElse fun _ => selfP (expPR r k) U).orElse
      fun _ => firstSome (cutMul (expPR r k) U) U.length

theorem expPR_eq (r : Reader) : ∀ k, expPR r k = expP k
  | 0 => by funext U; rw [expPR,expP]
  | k+1 => by funext U; rw [expPR,expP,expPR_eq r k,asmIR_eq,descIR_eq]

/-- `leafP` over a reader. -/
def leafPR (r : Reader) (P : Pat) : Option (Te Ix) :=
  ((noteFor P).map fun m => ofTmZ (Compose.Tm.ofNote m.1)).orElse fun _ =>
    if P = stem ++ P.drop 3 then (expPR r ((P.drop 3).length+1) (P.drop 3)).map Te.pow else none

theorem leafPR_eq (r : Reader) : leafPR r = leafP := by
  funext P; unfold leafPR leafP expQ; rw [expPR_eq]

/-- `valP` over a reader. -/
def valPR (r : Reader) : ℕ → Pat → Option (Te Ix)
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      (((leafPR r P).orElse fun _ => omegaV (valPR r k) P).orElse fun _ => firstSome (sumV (valPR r k) P) P.length).orElse
        fun _ => backV (valPR r k) P
    else none

theorem valPR_eq (r : Reader) : ∀ k, valPR r k = valP k
  | 0 => by funext P; rw [valPR,valP]
  | k+1 => by funext P; rw [valPR,valP,valPR_eq r k,leafPR_eq]

/-! ## One tape -/

inductive Look
  /-- not a valid tape -/
  | invalid
  /-- a valid tape of rank `n < ε₀`; it is not in the recursive class -/
  | small (n : NONote)
  /-- a tape of the recursive class, with its description, the shortest tape `canonS`, and the canonical tape `canonF` -/
  | base (D : Desc) (S Q : Pat)
  /-- a valid tape that is not in the recursive class -/
  | outside

def look (P : Pat) : Look :=
  if OmegaLinedSeeds.patternSyntax P = true then
    match noteFor P with
    | some n => .small n
    | none => if P = stem ++ P.drop 3 then
        match reader.run (P.drop 3) with
        | some D => .base D (stem ++ tapeS D) (stem ++ tapeW D)
        | none => .outside
      else .outside
  else .invalid

/-- The search for `OrdZ`, to depth `k`. -/
def wide (k : ℕ) (P : Pat) : Ans := askR reader k P

theorem note_lt (n : NONote) : n.repr < (ε₀:O) := by
  have pw : (ω:O)^(ε₀:O) = ε₀ := omega0_opow_epsilon 0
  have hadd := isPrincipal_add_omega0_opow (ε₀:O)
  rw [pw] at hadd
  have hmul := isPrincipal_mul_omega0_opow_opow (ε₀:O)
  rw [pw,pw] at hmul
  obtain ⟨o,_⟩ := n
  change o.repr < _
  induction o with
  | zero => exact epsilon_pos 0
  | oadd e m t ihe iht =>
    have h := ‹ONote.NF (.oadd e m t)›
    change (ω:O)^e.repr * (m.val:O) + t.repr < ε₀
    have he : (ω:O)^e.repr < ε₀ :=
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (ihe h.fst)).trans_eq pw
    exact hadd (hmul he (natCast_lt_epsilon _ _)) (iht h.snd)

theorem base_ge (D : Desc) : (ε₀:O) ≤ D.rank := epsilon_zero_le_of_omega0_opow_le D.rank_eps.le

theorem drop_stem : (stem ++ U).drop 3 = U := rfl

theorem in_iff : TreeIn P ↔ P = stem ++ P.drop 3 ∧ (reader.run (P.drop 3)).isSome = true := by
  rw [reader.eq,descT_class]
  constructor
  · rintro ⟨U,rfl,h⟩; exact ⟨rfl,h⟩
  · rintro ⟨e,h⟩; exact ⟨_,e,h⟩

/-- **"valid" / "not valid".** -/
theorem look_invalid : look P = .invalid ↔ ¬ Valid P := by
  rw [valid_iff_syntax]
  unfold look
  split
  next h => simp only [h,not_true_eq_false,iff_false]; repeat' split
            all_goals exact fun h => by cases h
  next h => simp [h]

/-- **"the rank is `n`, below `ε₀`; not in the recursive class".** -/
theorem look_small (h : look P = .small n) :
    Valid P ∧ HasRankRaw P n.repr ∧ n.repr < (ε₀:O) ∧ ¬ TreeIn P := by
  have e : noteFor P = some n := by
    unfold look at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    next e => cases h; exact e
  obtain ⟨v,_,r⟩ := noteFor_sound e
  refine ⟨v,r,note_lt n,?_⟩
  rintro ⟨U,rfl,i⟩
  obtain ⟨D,d⟩ := Option.isSome_iff_exists.mp ((descT_class U).mpr i)
  have l := note_lt n
  rw [hasRankRaw_unique r (descT_sound d).block.rank] at l
  exact absurd l (not_lt.mpr (base_ge D))

/-- **"in the recursive class", the description, and the canonical tape.** -/
theorem look_base (h : look P = .base D S Q) :
    Valid P ∧ TreeIn P ∧ descT (P.drop 3) = some D ∧ D.Ok ∧ HasRankRaw P D.rank ∧
      canonF P = some Q ∧ TreeIn Q ∧ Valid Q ∧ HasRankRaw Q D.rank := by
  unfold look at h
  split at h
  swap
  · cases h
  split at h
  · cases h
  split at h
  swap
  · cases h
  next c =>
  split at h
  swap
  · cases h
  next D' d =>
  cases h
  rw [reader.eq] at d
  have r := descT_sound d
  have q : HasRankRaw P D.rank := by rw [c]; exact r.block.rank
  have f : canonF P = some (stem ++ tapeW D) := by rw [canonF,if_pos c,d]; rfl
  obtain ⟨i,v,_⟩ := canonF_sound f
  exact ⟨by rw [c]; exact r.block.root.valid,(canonF_class P).mp (by rw [f]; rfl),d,r.ok,q,f,i,v,
    (canonF_rank f).mp q⟩

/-- **The shortest tape**: it is valid, in the class, has the same rank, and no tape of the class of this rank has fewer rows. -/
theorem look_short (h : look P = .base D S Q) :
    canonS P = some S ∧ TreeIn S ∧ Valid S ∧ HasRankRaw S D.rank ∧
      ∀ P', TreeIn P' → HasRankRaw P' D.rank → S.length ≤ P'.length := by
  obtain ⟨_,_,d,_,q,_⟩ := look_base h
  have e : P = stem ++ P.drop 3 ∧ S = stem ++ tapeS D := by
    unfold look at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    next c _ _ _ => cases h; exact ⟨c,rfl⟩
  have f : canonS P = some S := by rw [canonS,if_pos e.1,d,e.2]; rfl
  obtain ⟨i,x,a,b⟩ := canonS_sound f
  refine ⟨f,i,?_,hasRankRaw_unique q a ▸ b,fun P' i' b' => canonS_shortest f i' q b'⟩
  obtain ⟨U,rfl,u⟩ := i
  exact (OrdZ.base u).toL.valid

/-- **"not in the recursive class".** -/
theorem look_outside (h : look P = .outside) : Valid P ∧ ¬ TreeIn P := by
  refine ⟨not_not.mp fun v => (by rw [look_invalid.mpr v] at h; cases h),?_⟩
  rw [in_iff]
  rintro ⟨c,i⟩
  obtain ⟨D,d⟩ := Option.isSome_iff_exists.mp i
  unfold look at h
  rw [if_pos c,d] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  next e => cases e

/-- **"in `OrdZ`", and the term is the rank.** -/
theorem wide_yes (h : wide k P = some (some t)) : OrdZ P ∧ Ranks P t := by
  rw [wide,askR_eq] at h
  exact ⟨ordL_iff.mp (askF_in _ h),askF_sound _ h⟩

/-- **"not in `OrdZ`".** -/
theorem wide_no (h : wide k P = some none) : ¬ OrdZ P := by
  rw [wide,askR_eq] at h
  exact fun l => askF_ordL l.toL k h

/-- On a valid tape with a rank every large depth is enough. -/
theorem wide_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (wide k P).isSome = true := by
  simp only [wide,askR_eq]
  exact (askF_halts v r).up

/-- The search for the class `OrdK`, to depth `k`. -/
def inK (k : ℕ) (P : Pat) : Ans3 := askB (leafKR reader) k P

/-- **"in `OrdK`".** -/
theorem inK_yes (h : inK k P = some true) : OrdK P := by
  rw [inK,leafKR_eq] at h
  exact cls_iff.mp (askB_in _ h)

/-- **"not in `OrdK`".** -/
theorem inK_no (h : inK k P = some false) : ¬ OrdK P := by
  rw [inK,leafKR_eq] at h
  exact fun c => askB_cls (cls_iff.mpr c) k h

/-- On a valid tape with a rank every large depth is enough. -/
theorem inK_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (inK k P).isSome = true := by
  simp only [inK,leafKR_eq]
  exact (askB_halts v r).up

/-- The search for the class `OrdP`, to depth `k`: a term for the rank, or no. -/
def inP (k : ℕ) (P : Pat) : Option (Option NT) :=
  match askB (fun P => (leafPR reader P).isSome) k P with
  | some true => match h : valPR reader k P with
    | some t => some (some ⟨t,(valP_sound k (by rw [← valPR_eq reader]; exact h)).nf⟩)
    | none => none
  | some false => some none
  | none => none

theorem leafPR_B : (fun P => (leafPR reader P).isSome) = leafPB := by funext P; rw [leafPR_eq]; rfl

/-- **"in `OrdP`", and the term is the rank.** -/
theorem inP_yes {s : NT} (h : inP k P = some (some s)) : OrdP P ∧ Valid P ∧ HasRankRaw P s.val := by
  unfold inP at h
  rw [leafPR_B] at h
  split at h
  next a =>
    split at h
    next t e =>
      cases h
      have r := valP_sound k (by rw [← valPR_eq reader]; exact e)
      exact ⟨clsP_iff.mp (askB_in _ a),r.valid,r.rank⟩
    next => cases h
  next => cases h
  next => cases h

/-- **"not in `OrdP`".** -/
theorem inP_no (h : inP k P = some none) : ¬ OrdP P := by
  unfold inP at h
  rw [leafPR_B] at h
  split at h
  next => split at h <;> cases h
  next a => exact fun c => askB_cls (clsP_iff.mpr c) k a
  next => cases h

/-- On a valid tape with a rank every large depth is enough. -/
theorem inP_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (inP k P).isSome = true := by
  obtain ⟨N,h⟩ := (askB_halts (lf:=leafPB) v r).up
  by_cases c : OrdP P
  · obtain ⟨M,m⟩ := c.found
    refine ⟨max N M,fun k l => ?_⟩
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp (h k (le_trans (le_max_left _ _) l))
    obtain ⟨t,q⟩ := Option.isSome_iff_exists.mp (m k (le_trans (le_max_right _ _) l))
    cases b with
    | false => exact absurd e (askB_cls (clsP_iff.mpr c) k)
    | true =>
      unfold inP
      rw [leafPR_B]
      split
      next =>
        split
        next => rfl
        next n => rw [valPR_eq,q] at n; cases n
      next a => rw [e] at a; cases a
      next a => rw [e] at a; cases a
  · refine ⟨N,fun k l => ?_⟩
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp (h k l)
    cases b with
    | true => exact absurd (clsP_iff.mp (askB_in _ e)) c
    | false =>
      unfold inP
      rw [leafPR_B]
      split
      next a => rw [e] at a; cases a
      next => rfl
      next a => rw [e] at a; cases a

/-- A name of the rank, with the budget `f`. -/
def name (f : ℕ) (P : Pat) : Option CutAddr := nameJ (clauseT reader) f P

/-- **A name found for a tape of `OrdK` is a name of its rank.** -/
theorem name_sound {f : ℕ} {i : CutAddr} (c : OrdK P) (h : name f P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := (nameJ_sound low_closed (clauseT_sound reader) c.low h).2

/-! ## Two tapes -/

/-- The term of a finished first question. -/
def Look.term : Look → Option Ot
  | .small n => some (.ofTm (Compose.Tm.ofNote n.1))
  | .base D _ _ => some (.ep D .z)
  | _ => none

/-- `t` was read from `P` by one of the two questions. -/
def Found (P : Pat) (t : Ot) : Prop := (look P).term = some t ∨ ∃ k, wide k P = some (some t)

/-- **A term that was read is the rank of the tape.** -/
theorem Found.ranks (h : Found P t) : Ranks P t := by
  rcases h with h|⟨k,h⟩
  swap
  · exact (wide_yes h).2
  cases e : look P with
  | invalid => rw [e] at h; cases h
  | outside => rw [e] at h; cases h
  | small n =>
    rw [e] at h; cases h
    obtain ⟨v,r,_⟩ := look_small e
    obtain ⟨p,q⟩ := Compose.Tm.ofNote_spec n.2
    obtain ⟨p',q'⟩ := Ot.ofTm_spec p
    exact ⟨v,p',by rw [q',q]; exact r⟩
  | base D S Q =>
    rw [e] at h; cases h
    obtain ⟨v,_,_,ok,r,_⟩ := look_base e
    exact ⟨v,Ot.ep_nf ok,by rw [Ot.ep_val]; exact r⟩

/-- In the recursive class: equal ranks exactly for equal canonical tapes. -/
theorem same_canon {P' S' Q' : Pat} (h : look P = .base D S Q) (h' : look P' = .base E S' Q')
    (a : HasRankRaw P x) (b : HasRankRaw P' y) : x = y ↔ Q = Q' :=
  canonF_iff (look_base h).2.2.2.2.2.1 (look_base h').2.2.2.2.2.1 a b

/-- The same for the shortest tapes. -/
theorem same_short {P' S' Q' : Pat} (h : look P = .base D S Q) (h' : look P' = .base E S' Q')
    (a : HasRankRaw P x) (b : HasRankRaw P' y) : x = y ↔ S = S' :=
  canonS_iff (look_short h).1 (look_short h').1 a b

/-- A tape with a term is in `OrdZ`. -/
theorem Found.ordZ (h : Found P t) : OrdZ P := by
  rcases h with h|⟨k,h⟩
  swap
  · exact (wide_yes h).1
  cases e : look P with
  | invalid => rw [e] at h; cases h
  | outside => rw [e] at h; cases h
  | small n =>
    unfold look at e
    repeat' split at e
    all_goals first | (cases e; done) | skip
    next q => obtain ⟨v,c,_⟩ := noteFor_sound q; exact OrdZ.clear v c
  | base D S Q =>
    obtain ⟨U,rfl,u⟩ := (look_base e).2.1
    exact OrdZ.base u

theorem Found.ordK (h : Found P t) : OrdK P := h.ordZ.toK

/-- `i` was found as a name of `P`, after the tool has seen that `P` is in `OrdK`. -/
def Named (P : Pat) (i : CutAddr) : Prop :=
  ((∃ t, Found P t) ∨ ∃ k, inK k P = some true) ∧ ∃ f, name f P = some i

theorem Named.sound {i : CutAddr} (h : Named P i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨⟨_,c⟩|⟨_,c⟩,_,h⟩ := h
  · exact name_sound c.ordK h
  · exact name_sound (inK_yes c) h

theorem names_spec {i j : CutAddr} (h : Named P i) (h' : Named Q j) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpE epsStep i j).Compares x y := by
  obtain ⟨x,a,d⟩ := h.sound
  obtain ⟨y,b,e⟩ := h'.sound
  exact ⟨x,y,a,b,cmpE_spec epsilon_jump d e⟩

/-- **"less", from names.** -/
theorem names_lt {i j : CutAddr} (h : Named P i) (h' : Named Q j) (c : cmpE epsStep i j = .lt) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ x < y := by
  have := names_spec h h'; rwa [c] at this

/-- **"equal", from names.** -/
theorem names_eq {i j : CutAddr} (h : Named P i) (h' : Named Q j) (c : cmpE epsStep i j = .eq) :
    ∃ x, HasRankRaw P x ∧ HasRankRaw Q x := by
  obtain ⟨x,y,a,b,e⟩ := names_spec h h'
  rw [c] at e
  obtain rfl : x = y := e
  exact ⟨x,a,b⟩

/-- **"greater", from names.** -/
theorem names_gt {i j : CutAddr} (h : Named P i) (h' : Named Q j) (c : cmpE epsStep i j = .gt) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ y < x := by
  have := names_spec h h'; rwa [c] at this

/-- `cov`, on descriptions that are known already. -/
def covD (D E : Desc) : Bool := (treeW D).le (treeW E)

/-! ## Comparison, canonical tapes, arithmetic, and typed terms -/

/-- The normal term `s` was read from `P`: from the term of a finished question, or by the search for `OrdP`. -/
def Read (P : Pat) (s : NT) : Prop := (∃ t, Found P t ∧ ntOf t = some s) ∨ ∃ k, inP k P = some (some s)

/-- Every term of a finished question gives a normal term. -/
theorem Found.nt (h : Found P t) : ∃ s, ntOf t = some s := ntOf_some h.ranks.nf

/-- **The rank of the tape is the value of the term.** -/
theorem Read.rank {s : NT} (h : Read P s) : HasRankRaw P s.val := by
  rcases h with ⟨t,h,e⟩|⟨k,h⟩
  · rw [ntOf_val e]; exact h.ranks.rank
  · exact (inP_yes h).2.2

theorem Read.ordP {s : NT} (h : Read P s) : OrdP P := by
  rcases h with ⟨t,h,_⟩|⟨k,h⟩
  · exact h.ordZ.toP
  · exact (inP_yes h).1

theorem order_spec {s t : NT} (h : Read P s) (h' : Read Q t) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (s.cmp t).Compares x y := ⟨_,_,h.rank,h'.rank,s.cmp_spec t⟩

/-- **"less".** -/
theorem order_lt {s t : NT} (h : Read P s) (h' : Read Q t) (c : s.cmp t = .lt) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ x < y := by
  have := order_spec h h'; rwa [c] at this

/-- **"equal".** -/
theorem order_eq {s t : NT} (h : Read P s) (h' : Read Q t) (c : s.cmp t = .eq) :
    ∃ x, HasRankRaw P x ∧ HasRankRaw Q x := by
  obtain ⟨x,y,a,b,e⟩ := order_spec h h'
  rw [c] at e
  obtain rfl : x = y := e
  exact ⟨x,a,b⟩

/-- **"greater".** -/
theorem order_gt {s t : NT} (h : Read P s) (h' : Read Q t) (c : s.cmp t = .gt) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ y < x := by
  have := order_spec h h'; rwa [c] at this

/-- **The canonical tape**, from the term: `canonP`, and `canonZ` on `OrdZ`. -/
theorem canon_spec {s : NT} (h : Read P s) : Made s s.tape s.inZ s.inP s.val ∧ OrdP s.tape ∧
    (∀ p : OrdZ P, canonZ P p = s.tape) ∧ ∀ p : OrdP P, canonP P p = s.tape := by
  have m := s.made
  exact ⟨m,m.2.2.2.2.1.mp (m.2.2.2.2.2.mpr ⟨P,h.ordP,h.rank⟩),s.tape_canon h.rank⟩

/-- On the recursive class it is the value of `canonF`. -/
theorem canon_base (h : look P = .base D S Q) (p : OrdZ P) : canonZ P p = Q := by
  obtain ⟨_,_,_,ok,r,f,_⟩ := look_base h
  rw [canonZ,termZ_unique p (atom_nz ⟨D,ok⟩) (by rw [vl_atom]; exact r),tapeZ_atom]
  unfold look at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  cases h; rfl

inductive Op
  | sum
  | product
  | power

def Op.run : Op → NT → NT → NT
  | .sum => NT.add
  | .product => NT.mul
  | .power => NT.pow

noncomputable def Op.val : Op → O → O → O
  | .sum, x, y => x+y
  | .product, x, y => x*y
  | .power, x, y => x^y

theorem Op.run_val (o : Op) (s u : NT) : (o.run s u).val = o.val s.val u.val := by
  cases o
  · exact s.add_val u
  · exact s.mul_val u
  · exact s.pow_val u

/-- **Sum, product, power of two tapes.** -/
theorem Op.spec (o : Op) {u v : NT} (h : Read P u) (h' : Read Q v) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ Made (o.run u v) (o.run u v).tape (o.run u v).inZ (o.run u v).inP (o.val x y) := by
  refine ⟨u.val,v.val,h.rank,h'.rank,?_⟩
  rw [← o.run_val]
  exact (o.run u v).made

/-- **A tape for a typed term.** -/
theorem write_spec (e : Tx) : Made e.nt e.nt.tape e.nt.inZ e.nt.inP e.val := by
  rw [← e.nt_val]; exact e.nt.made

/-! ## Requests and replies -/

inductive Request
  | valid (P : Pat)
  | look (P : Pat)
  | wide (k : ℕ) (P : Pat)
  | inK (k : ℕ) (P : Pat)
  | name (f : ℕ) (P : Pat)
  | inP (k : ℕ) (P : Pat)
  | order (s t : NT)
  | names (i j : CutAddr)
  | cover (D E : Desc)
  | canon (s : NT)
  | op (o : Op) (s t : NT)
  | write (e : Tx)

inductive Reply
  | valid (b : Bool)
  | look (l : Look)
  | wide (t : Ot)
  | inK
  | name (i : CutAddr)
  | no
  | more
  | order (o : Ordering)
  | cover (b : Bool)
  | inP (s : NT)
  | made (r : NT) (Q : Pat) (b c : Bool)

/-- The reply for a term that was computed. -/
def made (s : NT) : Reply := .made s s.tape s.inZ s.inP

/-- **The tool as a function.** -/
def answer : Request → Reply
  | .valid P => .valid (OmegaLinedSeeds.patternSyntax P)
  | .look P => .look (Tool.look P)
  | .wide k P => match Tool.wide k P with
    | some (some t) => .wide t
    | some none => .no
    | none => .more
  | .inK k P => match Tool.inK k P with
    | some true => .inK
    | some false => .no
    | none => .more
  | .name f P => match Tool.name f P with
    | some i => .name i
    | none => .more
  | .order s t => .order (s.cmp t)
  | .names i j => .order (cmpE epsStep i j)
  | .cover D E => .cover (covD D E)
  | .inP k P => match Tool.inP k P with
    | some (some s) => .inP s
    | some none => .no
    | none => .more
  | .canon s => made s
  | .op o s t => made (o.run s t)
  | .write e => made e.nt

/-- What is true of a tape when the first question gives `l`. That `D` is the value of `descT` is what the reply to `cover` asks for. -/
def Look.Means (P : Pat) : Look → Prop
  | .invalid => ¬ Valid P
  | .small n => Valid P ∧ HasRankRaw P n.repr ∧ n.repr < (ε₀:O) ∧ ¬ TreeIn P
  | .base D S Q => Valid P ∧ TreeIn P ∧ descT (P.drop 3) = some D ∧ HasRankRaw P D.rank ∧ (canonF P = some Q ∧ HasRankRaw Q D.rank) ∧
      TreeIn S ∧ Valid S ∧ HasRankRaw S D.rank ∧ ∀ P', TreeIn P' → HasRankRaw P' D.rank → S.length ≤ P'.length
  | .outside => Valid P ∧ ¬ TreeIn P

/-- The statement behind a reply. `more` (a larger depth or budget is needed) states nothing about the tape. The tool asks for a
name only after it has seen that the tape is in `OrdK`. -/
def Reply.Means : Request → Reply → Prop
  | .valid P, .valid b => b = true ↔ Valid P
  | .look P, .look l => l.Means P
  | .wide _ P, .wide t => OrdZ P ∧ Valid P ∧ HasRankRaw P t.val
  | .wide _ P, .no => ¬ OrdZ P
  | .inK _ P, .inK => OrdK P
  | .inK _ P, .no => ¬ OrdK P
  | .name _ P, .name i => OrdK P → ∃ x, HasRankRaw P x ∧ denotesE epsStep i x
  | _, .more => True
  | .order s t, .order o => ∀ P Q, Read P s → Read Q t →
      ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y
  | .names i j, .order o => ∀ P Q, Named P i → Named Q j →
      ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y
  | .cover D E, .cover b => ∀ U V, descT U = some D → descT V = some E → cov U V = b
  | .inP _ P, .inP s => OrdP P ∧ Valid P ∧ HasRankRaw P s.val
  | .inP _ P, .no => ¬ OrdP P
  | .canon s, .made r C b c => r = s ∧ Made r C b c s.val ∧ ∀ P, Read P s → HasRankRaw P s.val ∧ OrdP C ∧
      (∀ p : OrdZ P, canonZ P p = C) ∧ ∀ p : OrdP P, canonP P p = C
  | .op o s t, .made r C b c => ∀ P Q, Read P s → Read Q t →
      ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ Made r C b c (o.val x y)
  | .write e, .made r C b c => Made r C b c e.val
  | _, _ => False

/-- **Every reply is true.** -/
theorem answer_means (q : Request) : (answer q).Means q := by
  cases q with
  | valid P => exact valid_iff_syntax.symm
  | look P =>
    change (look P).Means P
    cases h : look P with
    | invalid => exact look_invalid.mp h
    | small n => exact look_small h
    | base D S Q =>
      obtain ⟨a,b,f,_,c,d,_,_,e⟩ := look_base h
      exact ⟨a,b,f,c,⟨d,e⟩,(look_short h).2⟩
    | outside => exact look_outside h
  | wide k P =>
    unfold answer
    dsimp only
    split
    next t h => exact ⟨(wide_yes h).1,(wide_yes h).2.valid,(wide_yes h).2.rank⟩
    next h => exact wide_no h
    next => trivial
  | inK k P =>
    unfold answer
    dsimp only
    split
    next h => exact inK_yes h
    next h => exact inK_no h
    next => trivial
  | name f P =>
    unfold answer
    dsimp only
    split
    next i h => exact fun c => name_sound c h
    next => trivial
  | order s t => exact fun P Q a b => order_spec a b
  | names i j => exact fun P Q a b => names_spec a b
  | cover D E => exact fun U V a b => cov_eq a b
  | inP k P =>
    unfold answer
    dsimp only
    split
    next h => exact inP_yes h
    next h => exact inP_no h
    next => trivial
  | canon s => exact ⟨rfl,s.made,fun P h => ⟨h.rank,(canon_spec h).2⟩⟩
  | op o s t => exact fun P Q h h' => o.spec h h'
  | write e => exact write_spec e

end Tool
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

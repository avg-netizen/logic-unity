-- The tape tool as committed in c93b0c8 (Tool and ToolMain in one file), for the examples of EXPOSITION.md
import LogicUnity.CrossRepo.RoadCrossRootUniqTotal
import LogicUnity.CrossRepo.RoadCrossRootWqoTape
import LogicUnity.CrossRepo.RoadCrossRootLeafJoin
import LogicUnity.CrossRepo.RoadCrossRootLeafSame
import LogicUnity.CrossRepo.RoadCrossRootFastRead
import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
import LogicUnity.CrossRepo.RoadCrossRootWqoClass

/-!
# CROSS-ROOT: questions about a tape and proved answers

The programs behind the command-line tool `lanes/main/agents-2026-12-23/tape-tool/`. `answer` maps a
`Request` to a `Reply`; `Reply.Means` is the statement behind a reply, and **`answer_means`** proves it for every
request. Nothing new is computed: `answer` calls `patternSyntax`, `noteFor`, a reader equal to `descT`, the writers `tapeS` and
`tapeW`, the texts of the searches `askF`, `askB leafK` and `nameJ` over that reader, and the comparisons `Ot.cmp`, `cmpE`, `Tr.le`.

* `reader`: **the one place where the exact reader is chosen.** Any program with a proof that it equals `descT`
  can be put there; no other line of this file or of the tool changes. Now it is `fastD`: the test `clQ 60` on the normal form,
  which is quick for "yes", and then the reader with a memory `readD`, which is quick for "no".
* `look`: valid or not, rank below `ε₀`, in the recursive class or not. `wide`: the class `OrdZ`, with a term for the rank.
  `inK`: the class `OrdK`; `name`: a name of the rank there.
* `Found`: the terms that the tool reads from a tape. `order_lt`, `order_eq`, `order_gt`: what a comparison of terms says.
  `Named`: the names that it finds. `names_lt`, `names_eq`, `names_gt`: the same for names.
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

namespace Tool
variable {P Q S U V : Pat} {D E : Desc} {s t : Ot} {x y : O} {n : NONote} {k : ℕ}

/-! ## The reader, replaceable -/

/-- A program for the exact reader. -/
structure Reader where
  run : Pat → Option Desc
  eq : ∀ U, run U = descT U

/-- First a test that is right when it says yes, then the exact reader with a memory. -/
def fastD (U : Pat) : Option Desc := (clQ 60 U).orElse fun _ => readD U

theorem fastD_eq (U : Pat) : fastD U = descT U := by
  unfold fastD
  cases h : clQ 60 U with
  | none => exact readD_eq U
  | some D => exact ((descT_iff U D).mpr (clQ_tree h)).symm

/-- **The reader that the tool uses.** To use another one, change this line only. -/
def reader : Reader := ⟨fastD,fastD_eq⟩

/-- `leafF` over a reader. -/
def leafR (r : Reader) (P : Pat) : Option Ot :=
  ((noteFor P).map fun m => .ofTm (Compose.Tm.ofNote m.1)).orElse fun _ =>
    if P = stem ++ P.drop 3 then
      ((r.run (P.drop 3)).map fun D => .ep D .z).orElse fun _ =>
        (Compose.Tm.expo (pathQ (rowsFuel (P.drop 3).length)) ((P.drop 3).length+1) (P.drop 3)).map
          fun A => .pw (.ofTm A) .z
    else none

theorem leafR_eq (r : Reader) (P : Pat) : leafR r P = leafF P := by
  unfold leafR leafF
  rw [r.eq]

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
  (endpointQ (tapeFuel P.length) P).isSome || (leafR r P).isSome ||
    (decide (P = stem ++ P.drop 3) && (gapR r (P.drop 3)).isSome)

theorem leafKR_eq (r : Reader) : leafKR r = leafK := by
  funext P
  rw [leafKR,leafK,gapR_eq,leafR_eq,Bool.or_comm (endpointQ _ _).isSome]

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

theorem order_spec (h : Found P s) (h' : Found Q t) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (s.cmp t).Compares x y :=
  ⟨_,_,h.ranks.rank,h'.ranks.rank,Ot.cmp_spec h.ranks.nf h'.ranks.nf⟩

/-- **"less".** -/
theorem order_lt (h : Found P s) (h' : Found Q t) (c : s.cmp t = .lt) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ x < y := by
  have := order_spec h h'; rwa [c] at this

/-- **"equal".** -/
theorem order_eq (h : Found P s) (h' : Found Q t) (c : s.cmp t = .eq) :
    ∃ x, HasRankRaw P x ∧ HasRankRaw Q x := by
  obtain ⟨x,y,a,b,e⟩ := order_spec h h'
  rw [c] at e
  obtain rfl : x = y := e
  exact ⟨x,a,b⟩

/-- **"greater".** -/
theorem order_gt (h : Found P s) (h' : Found Q t) (c : s.cmp t = .gt) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ y < x := by
  have := order_spec h h'; rwa [c] at this

/-- In the recursive class: equal ranks exactly for equal canonical tapes. -/
theorem same_canon {P' S' Q' : Pat} (h : look P = .base D S Q) (h' : look P' = .base E S' Q')
    (a : HasRankRaw P x) (b : HasRankRaw P' y) : x = y ↔ Q = Q' :=
  canonF_iff (look_base h).2.2.2.2.2.1 (look_base h').2.2.2.2.2.1 a b

/-- The same for the shortest tapes. -/
theorem same_short {P' S' Q' : Pat} (h : look P = .base D S Q) (h' : look P' = .base E S' Q')
    (a : HasRankRaw P x) (b : HasRankRaw P' y) : x = y ↔ S = S' :=
  canonS_iff (look_short h).1 (look_short h').1 a b

/-- A tape with a term is in `OrdK`. -/
theorem Found.ordK (h : Found P t) : OrdK P := by
  rcases h with h|⟨k,h⟩
  swap
  · exact (wide_yes h).1.toK
  cases e : look P with
  | invalid => rw [e] at h; cases h
  | outside => rw [e] at h; cases h
  | small n =>
    unfold look at e
    repeat' split at e
    all_goals first | (cases e; done) | skip
    next q => obtain ⟨v,c,_⟩ := noteFor_sound q; exact (OrdZ.clear v c).toK
  | base D S Q =>
    obtain ⟨U,rfl,u⟩ := (look_base e).2.1
    exact (OrdZ.base u).toK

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

/-! ## Requests and replies -/

inductive Request
  | valid (P : Pat)
  | look (P : Pat)
  | wide (k : ℕ) (P : Pat)
  | inK (k : ℕ) (P : Pat)
  | name (f : ℕ) (P : Pat)
  | order (s t : Ot)
  | names (i j : CutAddr)
  | cover (D E : Desc)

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

/-- What is true of a tape when the first question gives `l`. -/
def Look.Means (P : Pat) : Look → Prop
  | .invalid => ¬ Valid P
  | .small n => Valid P ∧ HasRankRaw P n.repr ∧ n.repr < (ε₀:O) ∧ ¬ TreeIn P
  | .base D S Q => Valid P ∧ TreeIn P ∧ HasRankRaw P D.rank ∧ (canonF P = some Q ∧ HasRankRaw Q D.rank) ∧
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
  | .order s t, .order o => ∀ P Q, Found P s → Found Q t →
      ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y
  | .names i j, .order o => ∀ P Q, Named P i → Named Q j →
      ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y
  | .cover D E, .cover b => ∀ U V, descT U = some D → descT V = some E → cov U V = b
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
      obtain ⟨a,b,_,_,c,d,_,_,e⟩ := look_base h
      exact ⟨a,b,c,⟨d,e⟩,(look_short h).2⟩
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

end Tool
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen


/-!
# The command-line front end of `RoadCrossRootTool`

Reading of the input, printing, and the clock are here, with no theorems; every answer comes from `Tool.answer`
(`answer_means`). Started by `lanes/main/agents-2026-12-23/tape-tool/tape.sh`; usage in the `README.md` there. It is a module of the
library only because a compiled module loads faster than a script.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack

/-! ## Reading and writing tapes -/

/-- The step of a row, where the length of the row fixes it; `patternSyntax` allows no other value there. -/
def forced (r : List Nat) : Option Nat :=
  if r.length % 2 = 1 then some ((r.length-1)/2) else if r.length = 4 then some 1 else none

def readNat (cs : List Char) : Option (Nat × List Char) :=
  let d := cs.takeWhile Char.isDigit
  if d.isEmpty then none else some ((String.ofList d).toNat!,cs.drop d.length)

partial def readRow (cs : List Char) (acc : List Nat) : Except String (List Nat × List Char) :=
  match readNat cs with
  | some (n,',' :: r) => readRow r (n::acc)
  | some (n,')' :: r) => .ok ((n::acc).reverse,r)
  | _ => .error s!"expected a number followed by a comma or a closing bracket at '{String.ofList (cs.take 12)}'"

partial def readTape (cs : List Char) (acc : Pat) : Except String Pat := do
  match cs with
  | [] => return acc.reverse
  | '(' :: r =>
    let (row,r) ← readRow r []
    match r with
    | '/' :: r =>
      match readNat r with
      | some (k,r) => readTape r ((row,k)::acc)
      | none => throw s!"row {acc.length+1}: a number must follow the slash"
    | _ => match forced row with
      | some k => readTape r ((row,k)::acc)
      | none => throw s!"row {acc.length+1} has {row.length} entries, so its step is not fixed by its length; write /{row.length/2} or /{row.length/2-1} after it"
  | _ => throw s!"expected an opening bracket at '{String.ofList (cs.take 12)}'"

def parse (s : String) : Except String Pat := do
  let P ← readTape (s.toList.filter fun c => !c.isWhitespace) []
  if P.isEmpty then throw "no rows" else return P

def showTape (P : Pat) : String := String.join (P.map fun r =>
  "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++ if forced r.1 = some r.2 then "" else s!"/{r.2}")

/-! ## Writing ordinals. `w` is omega, `e_x` the epsilon number with index `x`, `C` the constant `coreBound`. -/

/-- A sum; equal neighbours are written once with their number. -/
def sumS (l : List String) : String :=
  let g := l.foldl (fun (a : List (String × Nat)) s => match a with
    | (t,n)::r => if s = t then (t,n+1)::r else (s,1)::a
    | [] => [(s,1)]) []
  if g.isEmpty then "0" else
    " + ".intercalate (g.reverse.map fun (s,n) => if n = 1 then s else if s = "1" then toString n else s!"{s}*{n}")

def par (s : String) : String := if s.any (fun c => c = ' ' || c = '*' || c = '^') then s!"({s})" else s

def powS (e : String) : String := if e = "0" then "1" else if e = "1" then "w" else s!"w^{par e}"

def noteS : ONote → String
  | .zero => "0"
  | .oadd e n a =>
    let p := powS (noteS e)
    let h := if n.1 = 1 then p else if p = "1" then toString n.1 else s!"{p}*{n.1}"
    match a with
    | .zero => h
    | _ => s!"{h} + {noteS a}"

/-- `S_n(p, q, c)` is the value of `.move n p q c`: `sectionAfter (stage F n) p q c`. -/
partial def exprS : Expr → String
  | .seed => "C"
  | .move n p q c =>
    let digit := fun (d : Option Expr × NONote) => match d with
      | (none,e) => powS (noteS e.1)
      | (some u,e) => if e.1 = 0 then exprS u else powS s!"{exprS u} + {noteS e.1}"
    s!"S_{n}({exprS p}, {exprS q}, {sumS (c.map digit)})"

def cnfS (c : Cnf) : String := sumS (c.map fun
  | (none,e) => powS (noteS e.1)
  | (some u,e) => if e.1 = 0 then exprS u else powS s!"{exprS u} + {noteS e.1}")

/-- The rank of a description; a single expression is its own epsilon number (`pureD_rank`). -/
def descS (D : Desc) : String := match asExpr D with
  | some w => exprS w
  | none => match D with
    | .low f => s!"e_{par (noteS f.1)}"
    | .idx c => s!"e_({cnfS c})"

/-- A name: the number of the chain, and the way from its root. -/
def nameS (i : Walk.CutAddr) : String :=
  s!"chain {i.1}" ++ String.join (i.2.map fun
    | .call n => s!", call {n}"
    | .cut n => s!", cut {n}")

partial def termS (t : Ot) : String :=
  let rec go : Ot → List String
    | .z => []
    | .ep D r => descS D :: go r
    | .pw e r => powS (termS e) :: go r
  sumS (go t)

/-! ## The clock -/

/-- Runs one question with a limit in ms. `none`: no answer within the limit. The run is not stopped, it ends with
the program. -/
def ask (q : Request) (limit : Nat) : IO (Option Reply × Nat) := do
  let start ← IO.monoMsNow
  let t := Task.spawn (prio := .dedicated) fun _ => answer q
  let mut wait : UInt32 := 1
  while !(← IO.hasFinished t) && (← IO.monoMsNow) - start < limit do
    IO.sleep wait
    wait := min 50 (wait*2)
  let ms := (← IO.monoMsNow) - start
  if ← IO.hasFinished t then return (some t.get,ms) else return (none,ms)

structure Opts where
  limit : Nat := 60000
  times : Bool := false
  cover : Bool := false
  both : Bool := false

def say (o : Opts) (label text : String) (ms : Option Nat := none) : IO Unit := do
  let t := match ms with | some m => if o.times then s!"   [{m} ms]" else "" | none => ""
  IO.println s!"{label}: {text}{t}"
  (← IO.getStdout).flush

/-- What is known of a tape after its questions. -/
inductive Known
  | bad                 -- not valid
  | term (t : Ot)       -- the rank, as a term: in `OrdZ`
  | desc (D : Desc)     -- the rank, by a description: in the recursive class
  | inK                 -- in `OrdK`; the rank has a name only
  | no                  -- outside all classes
  | late                -- not all questions answered, and no rank

def Known.term? : Known → Option Ot
  | .term t => some t
  | .desc D => some (.ep D .z)
  | _ => none

/-- The same question at the depths or budgets `k`, `step*k`, … until an answer or the end of the time (`wide_halts`, `inK_halts`).
A finished answer of the two searches stays the same at every larger depth (`askF_mono`, `askB_mono`). Each run starts again, so the
first depth is not small. -/
partial def deepen (q : Nat → Request) (step k : Nat) (o : Opts) (spent : Nat := 0) : IO (Option Reply × Nat) := do
  let (r,ms) ← ask (q k) (o.limit - spent)
  match r with
  | none => return (none,spent+ms)
  | some .more => if spent+ms ≥ o.limit then return (none,spent+ms) else deepen q step (step*k) o (spent+ms)
  | some r => return (some r,spent+ms)

def late (o : Opts) : String := s!"not decided within the limit of {o.limit/1000} s"

/-- The larger classes, for a valid tape that was not found in the recursive class. -/
def larger (P : Pat) (o : Opts) : IO Known := do
  let (r,ms) ← deepen (.wide · P) 8 64 o
  match r with
  | some (.wide t) =>
    say o "class OrdZ" "yes" ms
    say o "rank" (termS t)
    return .term t
  | some .no => say o "class OrdZ" "no" ms
  | _ => say o "class OrdZ" (late o) ms
  let (r',ms) ← deepen (.inK · P) 8 64 o
  match r' with
  | some .inK => say o "class OrdK" "yes" ms; return .inK
  | some .no => say o "class OrdK" "no" ms; return .no
  | _ => say o "class OrdK" (late o) ms; return .late

def one (P : Pat) (o : Opts) : IO Known := do
  say o "tape" s!"{showTape P}   ({P.length} rows)"
  let (r,ms) ← ask (.valid P) o.limit
  match r with
  | some (.valid true) => say o "valid" "yes"
  | some (.valid false) => say o "valid" "no"; return .bad
  | _ => say o "valid" (late o) ms; return .late
  let (r,ms) ← ask (.look P) o.limit
  match r with
  | some (.look .invalid) => say o "valid" "no" ms; return .bad
  | some (.look (.small n)) =>
    say o "recursive class" "no" ms
    say o "rank" s!"{noteS n.1}   (below e_0)"
    return .term (.ofTm (LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.ofNote n.1))
  | some (.look (.base D S Q)) =>
    say o "recursive class" "yes" ms
    say o "rank" (descS D)
    if S = P then say o "shortest tape" "the tape itself"
    else say o "shortest tape" s!"{showTape S}   ({S.length} rows)"
    if o.both then say o "tape of canonF" s!"{showTape Q}   ({Q.length} rows)"
    return .desc D
  | some (.look .outside) => say o "recursive class" "no" ms; larger P o
  | _ => say o "recursive class" (late o) ms; larger P o

/-- Asked only for tapes with a term or in `OrdK`. -/
def theName (label : String) (P : Pat) (o : Opts) : IO (Option Walk.CutAddr) := do
  let (r,ms) ← deepen (.name · P) 2 24 o
  match r with
  | some (.name i) => say o label (nameS i) ms; return some i
  | _ => say o label (late o) ms; return none

def order (r : Option Reply) (ms : Nat) (o : Opts) : IO UInt32 := do
  match r with
  | some (.order .lt) => say o "comparison" "less: the rank of the first is smaller" ms; return 0
  | some (.order .eq) => say o "comparison" "equal: the two tapes have the same rank" ms; return 0
  | some (.order .gt) => say o "comparison" "greater: the rank of the first is larger" ms; return 0
  | _ => say o "comparison" (late o) ms; return 3

def covering (a b : Known) (o : Opts) : IO UInt32 := do
  match a,b with
  | .desc D,.desc E =>
    let mut c : UInt32 := 0
    for (l,q) in [("first covered by second",Request.cover D E),("second covered by first",Request.cover E D)] do
      let (r,ms) ← ask q o.limit
      match r with
      | some (.cover b) => say o l (if b then "yes" else "no") ms
      | _ => say o l (late o) ms; c := 3
    return c
  | _,_ => say o "covering" "answered for two tapes of the recursive class only (outside it `cov` is false)"; return 0

def two (P Q : Pat) (o : Opts) : IO UInt32 := do
  IO.println "first"
  let a ← one P o
  IO.println "second"
  let b ← one Q o
  let fits := fun (k : Known) => k.term?.isSome || k matches .inK
  match a.term?,b.term? with
  | some s,some t =>
    let (r,ms) ← ask (.order s t) o.limit
    let c ← order r ms o
    let d ← if o.cover then covering a b o else pure 0
    return max c d
  | _,_ =>
    if fits a && fits b then
      let i ← theName "name of the first rank" P o
      let j ← theName "name of the second rank" Q o
      match i,j with
      | some i,some j =>
        let (r,ms) ← ask (.names i j) o.limit
        return ← order r ms o
      | _,_ => say o "comparison" "not decided: a name is missing"; return 3
    say o "comparison" "not decided: at least one of the two ranks was not read"
    return match a,b with
      | .bad,_ => 1
      | _,.bad => 1
      | .no,_ => 2
      | _,.no => 2
      | _,_ => 3

def usage : String := "usage: tape.sh [--limit SECONDS] [--times] [--cover] [--both] TAPE [TAPE]
       tape.sh --batch FILE      one question in each line, with its options
A tape: (0,1,2)(0,1,2,3)(0,1,2,3,4,5)/3 ... The step after the slash is needed for rows with 6, 8, ... entries only.
A tape can also be @FILE. Exit codes: 0 all questions asked were answered, with a rank, a name or a comparison; 1 a tape is not valid
or not readable; 2 a tape is outside all classes (the other one may be undecided); 3 something was not decided within the limit."

partial def opts : List String → Opts → Except String (Opts × List String)
  | "--limit" :: n :: r, o => match n.toNat? with
    | some n => if n = 0 then throw "the limit must be at least 1 second" else opts r {o with limit := n*1000}
    | none => throw "the limit is a whole number of seconds"
  | "--times" :: r, o => opts r {o with times := true}
  | "--both" :: r, o => opts r {o with both := true}
  | "--cover" :: r, o => opts r {o with cover := true}
  | a :: r, o => if a.startsWith "--" then throw s!"unknown option {a}" else do
      let (o,l) ← opts r o
      return (o,a::l)
  | [], o => return (o,[])

def load (s : String) : IO (Except String Pat) := do
  let s ← if s.startsWith "@" then IO.FS.readFile ⟨(s.drop 1).toString⟩ else pure s
  return parse s

def run (args : List String) : IO UInt32 := do
  match opts args {} with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 1
  | .ok (o,l) =>
    let mut ps : List Pat := []
    for s in l do
      match ← load s with
      | .ok P => ps := ps ++ [P]
      | .error e => IO.eprintln s!"cannot read the tape: {e}"; return 1
    match ps with
    | [P] => match ← one P o with
      | .bad => return 1
      | .no => return 2
      | .late => return 3
      | .inK => return if (← theName "name of the rank" P o).isSome then 0 else 3
      | _ => return 0
    | [P,Q] => two P Q o
    | _ => IO.eprintln usage; return 1

/-- One question in each line; empty lines and lines that begin with `#` are left out. The program is loaded once. Returns the
largest exit code. -/
def batch (file : String) : IO UInt32 := do
  let mut worst : UInt32 := 0
  for l in (← IO.FS.readFile ⟨file⟩).splitOn "\n" do
    let ws := (l.splitOn " ").filter (· ≠ "")
    if ws.isEmpty || l.startsWith "#" then continue
    IO.println s!"== {l}"
    worst := max worst (← run ws)
  return worst

/-- `IO.Process.exit` also ends a question that is still running. -/
def main (args : List String) : IO Unit := do
  let c ← match args with
    | ["--batch",f] => batch f
    | _ => run args
  (← IO.getStdout).flush
  IO.Process.exit c.toUInt8

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli

-- NearRead: reads the output of near.cpp (settled tapes) with the search `askF`, the search for OrdZ
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli
def tapeOf (s : String) : LogicUnity.TrackA.Raw.Pat := match readTape s.toList [] with | .ok P => P | .error _ => []
open LogicUnity.CrossRepo.RoadCrossRoot in
/-- The leaf reader of `askF` on the last part: the program of the recursive class, then the reader of the assembled blocks. The reader of clear tapes is
left out (its ranks are below e_0). -/
def readPart (k : LogicUnity.TrackA.Raw.Pat) : String :=
  match readD (k.drop 3) with
  | some D => descS D
  | none => match (Compose.Tm.expo (pathQ (rowsFuel (k.drop 3).length)) ((k.drop 3).length+1) (k.drop 3)) with
    | some A => "w^(" ++ termS (.ofTm A) ++ ")"
    | none => "no leaf"
/-- NearPart FILE FROM SECONDS: reads the last parts from line FROM on; a part that takes longer is left as "slow"; after 6 of them the program ends. -/
def main (args : List String) : IO Unit := do
  let ls := ((← IO.FS.readFile args.head!).splitOn "\n").toArray
  let sec := (args.getD 2 "20").toNat!
  let mut slow := 0
  for i in [(args.getD 1 "0").toNat!:ls.size] do
    match ls[i]!.splitOn " " with
    | k :: c :: q :: s :: _ => do
      let P := tapeOf k
      let t := Task.spawn (prio := .dedicated) fun _ => readPart P
      let mut n := 0
      while n < sec*50 ∧ !(← IO.hasFinished t) do
        IO.sleep 20; n := n+1
      if ← IO.hasFinished t then IO.println s!"{i} | {t.get} | {c} | {s} | {k} | {q}"
      else
        IO.println s!"{i} | slow | {c} | {s} | {k} | {q}"; slow := slow+1
      (← IO.getStdout).flush
      if slow ≥ 6 then IO.Process.exit 3
    | _ => pure ()
  IO.Process.exit 0

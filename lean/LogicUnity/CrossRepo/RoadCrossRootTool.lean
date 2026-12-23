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

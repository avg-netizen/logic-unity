import LogicUnity.CrossRepo.RoadCrossRootUniqTotal
import LogicUnity.CrossRepo.RoadCrossRootWqoTape
import LogicUnity.CrossRepo.RoadCrossRootLeafHalt

/-!
# CROSS-ROOT: questions about a tape and proved answers

The programs behind the command-line tool `lanes/main/agents-2026-12-23/tape-tool/`. `answer` maps a
`Request` to a `Reply`; `Reply.Means` is the statement behind a reply, and **`answer_means`** proves it for every
request. Nothing new is computed: `answer` calls `patternSyntax`, `noteFor`, the reader `descT`, the writer `tapeW`,
the search `askF`, and the comparisons `Ot.cmp` and `Tr.le`.

* `reader`: **the one place where the exact reader is chosen.** Any program with a proof that it equals `descT`
  can be put there; no other line of this file or of the tool changes.
* `look`: valid or not, rank below `ε₀`, in the recursive class or not. `wide`: the search `askF` over `reader`.
* `Found`: the terms that the tool reads from a tape. `order_lt`, `order_eq`, `order_gt`: what a comparison says.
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

open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_sound)

namespace Tool
variable {P Q U V : Pat} {D E : Desc} {s t : Ot} {x y : O} {n : NONote} {k : ℕ}

/-! ## The reader, replaceable -/

/-- A program for the exact reader. -/
structure Reader where
  run : Pat → Option Desc
  eq : ∀ U, run U = descT U

/-- **The reader that the tool uses.** To use another one, change this line only. -/
def reader : Reader := ⟨descT,fun _ => rfl⟩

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

/-! ## One tape -/

inductive Look
  /-- not a valid tape -/
  | invalid
  /-- a valid tape of rank `n < ε₀`; it is not in the recursive class -/
  | small (n : NONote)
  /-- a tape of the recursive class, with its description and its canonical tape -/
  | base (D : Desc) (Q : Pat)
  /-- a valid tape that is not in the recursive class -/
  | outside

def look (P : Pat) : Look :=
  if OmegaLinedSeeds.patternSyntax P = true then
    match noteFor P with
    | some n => .small n
    | none => if P = stem ++ P.drop 3 then
        match reader.run (P.drop 3) with
        | some D => .base D (stem ++ tapeW D)
        | none => .outside
      else .outside
  else .invalid

/-- The search for the larger class, to depth `k`. -/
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
theorem look_base (h : look P = .base D Q) :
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

/-- **"in the larger class", and the term is the rank.** -/
theorem wide_yes (h : wide k P = some (some t)) : OrdL P ∧ Ranks P t := by
  rw [wide,askR_eq] at h
  exact ⟨askF_in _ h,askF_sound _ h⟩

/-- **"not in the larger class".** -/
theorem wide_no (h : wide k P = some none) : ¬ OrdL P ∧ ¬ OrdZ P := by
  rw [wide,askR_eq] at h
  exact ⟨fun l => askF_ordL l k h,fun l => askF_ordL l.toL k h⟩

/-- On a valid tape with a rank every large depth is enough. -/
theorem wide_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (wide k P).isSome = true := by
  simp only [wide,askR_eq]
  exact (askF_halts v r).up

/-! ## Two tapes -/

/-- The term of a finished first question. -/
def Look.term : Look → Option Ot
  | .small n => some (.ofTm (Compose.Tm.ofNote n.1))
  | .base D _ => some (.ep D .z)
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
  | base D Q =>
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
theorem same_canon {P' Q' : Pat} (h : look P = .base D Q) (h' : look P' = .base E Q')
    (a : HasRankRaw P x) (b : HasRankRaw P' y) : x = y ↔ Q = Q' :=
  canonF_iff (look_base h).2.2.2.2.2.1 (look_base h').2.2.2.2.2.1 a b

/-- `cov`, on descriptions that are known already. -/
def covD (D E : Desc) : Bool := (treeW D).le (treeW E)

/-! ## Requests and replies -/

inductive Request
  | look (P : Pat)
  | wide (k : ℕ) (P : Pat)
  | order (s t : Ot)
  | cover (D E : Desc)

inductive Reply
  | look (l : Look)
  | wide (t : Ot)
  | notWide
  | moreDepth
  | order (o : Ordering)
  | cover (b : Bool)

/-- **The tool as a function.** -/
def answer : Request → Reply
  | .look P => .look (Tool.look P)
  | .wide k P => match Tool.wide k P with
    | some (some t) => .wide t
    | some none => .notWide
    | none => .moreDepth
  | .order s t => .order (s.cmp t)
  | .cover D E => .cover (covD D E)

/-- What is true of a tape when the first question gives `l`. -/
def Look.Means (P : Pat) : Look → Prop
  | .invalid => ¬ Valid P
  | .small n => Valid P ∧ HasRankRaw P n.repr ∧ n.repr < (ε₀:O) ∧ ¬ TreeIn P
  | .base D Q => Valid P ∧ TreeIn P ∧ HasRankRaw P D.rank ∧ canonF P = some Q ∧ HasRankRaw Q D.rank
  | .outside => Valid P ∧ ¬ TreeIn P

/-- The statement behind a reply. `moreDepth` states nothing about the tape. -/
def Reply.Means : Request → Reply → Prop
  | .look P, .look l => l.Means P
  | .wide _ P, .wide t => OrdL P ∧ Valid P ∧ HasRankRaw P t.val
  | .wide _ P, .notWide => ¬ OrdL P ∧ ¬ OrdZ P
  | .wide k P, .moreDepth => askF k P = none
  | .order s t, .order o => ∀ P Q, Found P s → Found Q t →
      ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y
  | .cover D E, .cover b => ∀ U V, descT U = some D → descT V = some E → cov U V = b
  | _, _ => False

/-- **Every reply is true.** -/
theorem answer_means (q : Request) : (answer q).Means q := by
  cases q with
  | look P =>
    change (look P).Means P
    cases h : look P with
    | invalid => exact look_invalid.mp h
    | small n => exact look_small h
    | base D Q =>
      obtain ⟨a,b,_,_,c,d,_,_,e⟩ := look_base h
      exact ⟨a,b,c,d,e⟩
    | outside => exact look_outside h
  | wide k P =>
    unfold answer
    dsimp only
    split
    next t h => exact ⟨(wide_yes h).1,(wide_yes h).2.valid,(wide_yes h).2.rank⟩
    next h => exact wide_no h
    next h => rw [wide,askR_eq] at h; exact h
  | order s t => exact fun P Q a b => order_spec a b
  | cover D E => exact fun U V a b => cov_eq a b

end Tool
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootToolRun
import LogicUnity.CrossRepo.RoadCrossRootToolWide

/-!
# CROSS-ROOT: all questions of the tape tool, with their proved answers

`RoadCrossRootTool` has the first questions (`Tool.answer`, `Tool.answer_means`). Here are all of them: **`More.answer`**, with `More.Reply.Means`, the statement behind a reply, and
**`More.answer_means`: every reply is true.** The questions that are new:

* `inW`, `inA`: the classes `OrdW` (with a term for the rank) and `OrdA` (yes or no only; yes includes that the tape has a rank below the height).
* `canonW`, `opW`, `orderW`, `writeW`: canonical tape, sum, product and power, comparison, and a typed term, over the terms of `OrdW`. `joint`: the comparison `cmpJ` with a budget.
* `call`: the rule that applies to a tape, and one call. `chain`: is the tape in the cone of a chain root? `member`: one entry of the sequence `seqT`. `run`: the number of steps of the run.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te AtomsOk)
open Wide (OrdW OrdA RankW cmpJ cmpJ_spec)
open Wide.Ask (WT Ty MadeW ReadW)
namespace Tool.More
variable {P Q : Pat} {x y : O} {k f i : ℕ}

inductive Request
  /-- a question of `RoadCrossRootTool` -/
  | old (q : Tool.Request)
  | inW (k : ℕ) (P : Pat)
  | inA (k : ℕ) (P : Pat)
  | canonW (s : WT)
  | opW (o : Tool.Op) (s t : WT)
  | orderW (s t : WT)
  | joint (f : ℕ) (P Q : Pat)
  | writeW (s : WT)
  | call (i : ℕ) (P : Pat)
  | chain (P : Pat)
  | member (k i : ℕ) (P : Pat)
  | run (L k : ℕ) (P : Pat)

inductive Reply
  | old (r : Tool.Reply)
  | inW (s : WT)
  | inA
  | no
  | more
  | madeW (s : WT) (q : Option Pat)
  | order (o : Ordering)
  | call (c : Raw.Case) (q : Option Pat)
  | chain (b : Bool)
  | member (c : Raw.Case) (Q : Pat)
  /-- the run has this number of steps -/
  | steps (j : ℕ)
  /-- the run is longer than the limit -/
  | longer

/-- **The tool as a function.** -/
def answer : Request → Reply
  | .old q => .old (Tool.answer q)
  | .inW k P => match Wide.Ask.inW k P with
    | some (some s) => .inW s
    | some none => .no
    | none => .more
  | .inA k P => match Wide.Ask.inA k P with
    | some true => .inA
    | some false => .no
    | none => .more
  | .canonW s => .madeW s s.tape
  | .opW o s t => let r := Wide.Ask.runO o s t
    .madeW r r.tape
  | .orderW s t => .order (s.cmp t)
  | .joint f P Q => match cmpJ tabS f P Q with
    | some o => .order o
    | none => .more
  | .writeW s => .madeW s s.tape
  | .call i P => .call (Raw.case P) (rawStep P i)
  | .chain P => .chain (inChain P)
  | .member k i P => match memberF k i P with
    | some (c,Q) => .member c Q
    | none => .more
  | .run L k P => match runL L P k with
    | some j => .steps j
    | none => .longer

/-- The statement behind a reply. `more` (a larger depth or budget is needed) states nothing about the tape. -/
def Reply.Means : Request → Reply → Prop
  | .old q, .old r => r.Means q
  | .inW _ P, .inW s => OrdW P ∧ Valid P ∧ HasRankRaw P s.val
  | .inW _ P, .no => ¬ OrdW P
  | .inA _ P, .inA => OrdA P ∧ Joint.Low P
  | .inA _ P, .no => ¬ OrdA P
  | _, .more => True
  | .canonW s, .madeW r q => r = s ∧ MadeW r q s.val ∧ ∀ P, ReadW P s → HasRankRaw P s.val ∧ ∃ C, q = some C ∧ ∀ p : OrdW P, Wide.canonW P p = C
  | .opW o s t, .madeW r q => MadeW r q (o.val s.val t.val) ∧ ∀ P Q, ReadW P s → ReadW Q t →
      ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ ∃ C, q = some C ∧ MadeW r (some C) (o.val x y)
  | .orderW s t, .order o => o.Compares s.val t.val ∧ ∀ P Q, ReadW P s → ReadW Q t → ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y
  | .joint _ P Q, .order o => ∀ x y, HasRankRaw P x → HasRankRaw Q y → o.Compares x y
  | .writeW s, .madeW r q => MadeW r q s.val ∧ ∀ e : Ty, e.nt = some s → MadeW r q e.val
  | .call i P, .call c q => Raw.case P = c ∧ rawStep P i = q ∧ (∀ Q x y, q = some Q → HasRankRaw P x → HasRankRaw Q y →
      (c = .del ∨ c = .M → y = x) ∧ (c = .successor → x = y+1) ∧ (c = .limit → y ≤ x)) ∧ ∀ x, HasRankRaw P x → CallsOf P x
  | .chain P, .chain b => b = true ↔ ∃ n, Reaches (family epsStep n) P
  | .member _ i P, .member c Q => Member i P c Q
  | .run L k P, .steps j => j ≤ L ∧ Stops P k j ∧ ((rstep 1 1)^[j] (P,k)).2 = k+j ∧ ∀ r : Ranked P, stepsK 1 1 P r k = j ∧ runK 1 1 P r k = k+j
  | .run L k P, .longer => (∀ i ≤ L, Raw.case ((rstep 1 1)^[i] (P,k)).1 ≠ .zero) ∧ ∀ r : Ranked P, L < stepsK 1 1 P r k
  | _, _ => False

/-- **Every reply is true.** -/
theorem answer_means (q : Request) : (answer q).Means q := by
  cases q with
  | old q => exact Tool.answer_means q
  | inW k P =>
    unfold answer
    dsimp only
    split
    next h => exact Wide.Ask.inW_yes h
    next h => exact Wide.Ask.inW_no h
    next => trivial
  | inA k P =>
    unfold answer
    dsimp only
    split
    next h => exact ⟨Wide.Ask.inA_yes h,(Wide.Ask.inA_yes h).low⟩
    next h => exact Wide.Ask.inA_no h
    next => trivial
  | canonW s => exact ⟨rfl,s.made,fun P h => by
      obtain ⟨C,e,_,c⟩ := Wide.Ask.canonW_made h
      exact ⟨h.rank,C,e,c⟩⟩
  | opW o s t =>
    refine ⟨?_,fun P Q h h' => Wide.Ask.opW_made o h h'⟩
    have m := (Wide.Ask.runO o s t).made
    rwa [Wide.Ask.runO_val] at m
  | orderW s t => exact ⟨s.cmp_spec t,fun P Q h h' => Wide.Ask.orderW_spec h h'⟩
  | joint f P Q =>
    unfold answer
    dsimp only
    split
    next h => exact fun x y a b => cmpJ_spec tabS_ok h a b
    next => trivial
  | writeW s => exact ⟨s.made,fun e h => by rw [← e.nt_val h]; exact s.made⟩
  | call i P => exact ⟨rfl,rfl,fun Q x y e r s => call_rank r e s,fun x r => calls_of_rank r⟩
  | chain P => exact inChain_iff
  | member k i P =>
    unfold answer
    dsimp only
    split
    next h => exact memberF_spec h
    next => trivial
  | run L k P =>
    unfold answer
    dsimp only
    split
    next h => exact ⟨(runL_some h).1,(runL_some h).2,(runL_some h).2.counter,runL_steps h⟩
    next h => exact ⟨runL_none h,runL_more h⟩

end Tool.More
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

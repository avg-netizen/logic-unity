import LogicUnity.CrossRepo.RoadMixedRecogMain
open Lean LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.TrackA.Raw (Pat Row)
open FF

/-! 1. Statements and axioms -/
#check @dv_read
#check @ph_read
#check @readS_tp
#check @fr_rows
#check @rs_not_less
#check @rscov_wqo
#check @rscovB_iff
#print axioms rs_not_less
#print axioms rscov_wqo
#print axioms rscovB_iff
#print axioms readS_tp

/-! 2. Which theorems use the well-foundedness of the order of values -/
partial def uses (env : Environment) (t : Name) (todo : List Name) (seen : NameSet) : Bool :=
  match todo with
  | [] => false
  | n :: r =>
    if n == t then true else if seen.contains n then uses env t r seen else
    match env.find? n with
    | none => uses env t r (seen.insert n)
    | some c => uses env t ((c.getUsedConstantsAsSet.toList) ++ r) (seen.insert n)
run_cmd do
  let env ← getEnv
  let wf := (env.constants.fold (fun a n _ => if (match n with | .str _ s => s | _ => "") == "exactLt_wf" then n :: a else a) ([] : List Name)).headD `none
  logInfo m!"{wf}"
  logInfo m!"wf known: {env.contains wf}"
  for n in [``rs_not_less, ``rscov_wqo, ``rscovB_iff, ``readS_tp, ``fr_rows, ``W_rs, ``dv_read, ``iv_le, ``Vl.sums] do
    logInfo m!"{n}: {uses env wf [n] {}}"

/-! 3. The reader on lists of rows: it depends on the rows after the stem, and of each row on the first four entries and the class of the length only -/
example (U V : Pat) (h : U.drop 3 = V.drop 3) : readS U = readS V := by unfold readS; rw [h]

/-! 4. Direct consequences -/
/-- The tape of the seed goes into every recognized tape. -/
theorem seed_min {V : Pat} (h : Rec V) : RSCov (tp .seed) V := by
  have l : Mixed.seed.legal := trivial
  rw [RSCov, readS_eq h, readS_tp l]
  refine maps_iff.mpr ?_
  exact .mat (fun _ => rfl) nofun (by rw [show ct .seed 0 = fp from rfl, ct]; exact (Inc.refl fp).right _) (.nil _ _)
/-- The order on recognized tapes is total up to equal values, ⊑* is not: it is a proper part of "not after". -/
theorem proper : ∃ U V : Pat, Rec U ∧ Rec V ∧ ¬ Less V U ∧ ¬ RSCov U V := by
  refine ⟨_, _, rec_tp (W_legal (j := 0) (by omega)), rec_tp (W_legal (j := 1) (by omega)), fun h => ?_, W_rs.2.1⟩
  rw [less_tp (W_legal (by omega)) (W_legal (by omega))] at h
  exact absurd h (by decide +kernel)

/-! 5. The terms of the note, written from its text (no `dr`), against `Tm`, on all words -/
namespace Note
inductive P | nil | ev (k p : ℕ) | sq (s t : P) | ex (s a : P) deriving Repr, DecidableEq
def P.em : P → Bool | .nil => true | .ev _ _ => false | .sq s t => s.em && t.em | .ex s _ => s.em
/-- s|i -/
def P.at (i : ℕ) : P → P | .nil => .nil | .ev k p => if p = i then .ev k p else .nil | .sq s t => .sq (s.at i) (t.at i) | .ex s a => .ex (s.at i) a
/-- s∖i -/
def P.wo (i : ℕ) : P → P | .nil => .nil | .ev k p => if p = i then .nil else .ev k p | .sq s t => .sq (s.wo i) (t.wo i) | .ex s a => if (s.at i).em then .ex s a else s.wo i
/-- i[x, t] -/
def P.jn (i : ℕ) (x : P) : P → P
  | .nil => x
  | .ev k p => if p = i then .ex x (.ev k p) else .sq x (.ev k p)
  | .sq s t => P.jn i (P.jn i x s) t
  | .ex s a => if (s.at i).em then .sq x (.ex s a) else .ex (.sq x (s.wo i)) (.ex (s.at i) a)
def P.tm (d : ℕ) : ℕ → List ℕ → P | _, [] => .nil | k, p :: w => .jn (d+k) (.ev k p) (P.tm d (k+1) w)
def P.fo (N : ℕ → FF) : P → FF | .nil => .nil | .ev k _ => N k | .sq s t => s.fo N ++ t.fo N | .ex s a => put (s.fo N) (a.fo N)
/-- All words of length m with d kids: the event t names a kid or an earlier event. -/
def words (d : ℕ) : ℕ → List (List ℕ) | 0 => [[]] | m+1 => (words d m).flatMap fun w => (List.range (d+m)).map fun p => w ++ [p]
/-- The event k as a tree that shows k by the number of its first items. -/
def nd (k : ℕ) : FF := .cons .n false ((List.range k).foldl (fun F _ => .cons .b false .nil F) .nil) .nil
def test (d m : ℕ) : ℕ × ℕ := let W := words d m; (W.length, W.countP fun w => fe' nd (.tm d 0 w) = (P.tm d 0 w).fo nd)
end Note
#eval (List.range 8).map (Note.test 1)
#eval (List.range 7).map (Note.test 2)

/-! 6. No loop with a dropped exponent is ever met by `jn`: the clause `dr` of `Tm.jn` is not used -/
def Tp0 : Tm → Prop | .nil | .ev _ _ | .ex _ _ => True | .sq s t => Tp0 s ∧ Tp0 t | .dr _ _ => False
theorem top_jn {i : ℕ} : ∀ {t x : Tm}, Tp0 x → Tp0 t → Tp0 (.jn i x t)
  | .nil, _, h, _ => h
  | .ev _ _, _, h, _ => by rw [Tm.jn]; split_ifs; exacts [trivial, ⟨h, trivial⟩]
  | .sq s t, x, h, k => show Tp0 (.jn i (.jn i x s) t) from top_jn (top_jn h k.1) k.2
  | .ex _ _, _, h, _ => by rw [Tm.jn]; split_ifs; exacts [trivial, ⟨h, trivial⟩]
theorem top_tm (d : ℕ) : ∀ (w : List ℕ) (k : ℕ), Tp0 (.tm d k w) | [], _ => trivial | _ :: w, k => top_jn trivial (top_tm d w (k+1))

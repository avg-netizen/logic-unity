import LogicUnity.CrossRepo.RealizeFiniteOrbits
import LogicUnity.CrossRepo.RealizeTapePointwiseReturns
import Proofs.III25.FunctionalPrefix
import Lean

/-!
# Rows on critical names below 8, by kernel reduction

A table for the Laver table A₈ is prepared by the elaborator, as in `RealizeTableNine`; the facts used follow by kernel
reduction and the soundness of the checker. `row8`: whether some word acts as a given row on names below 8 is computed by `tst`.
-/

namespace LogicUnity.CrossRepo.MainBench.Dse
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open AppDyadicCritical (dyadic dyadic_eval shiftWord shiftWord_eval)

set_option autoImplicit false

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let size := 256
  let mut t : Array (Array Nat) := Array.replicate size #[]
  for i in [1:size] do
    let x := size-i
    let mut y := x+1
    let mut r := #[y]
    for _ in [1:size] do
      if y == size then break
      let p := t[y]!
      y := p[x % p.size]!
      r := r.push y
    t := t.set! x r
  let table := t
  let arg := mkIdent `a
  let rec branch (lo : Nat) : Nat → CommandElabM Term
    | 0 => do
      let vals : Array Term := table[lo]!.map fun x => quote x
      `(some #[$[$vals],*])
    | d+1 => do
      let mid := lo + 2^d
      let l ← branch lo d
      let r ← branch mid d
      `(if $arg < $(quote mid) then $l else $r)
  let expr ← branch 0 8
  elabCommand (← `(def $(mkIdent `cand) ($arg : ℕ) : Option (Array ℕ) := $expr))
  let v2 (x : Nat) : Nat := Id.run do
    let mut n := 0
    for j in [1:9] do if x % 2^j == 0 then n := j
    return n
  let mut ms : Array (Array Nat) := #[]
  for a in [1:size+1] do
    let mut row := #[v2 a]
    for k in [0:8] do
      let b := 2^k
      let x := if a == size then b else let p := table[a]!; p[(b-1) % p.size]!
      row := row.push (v2 x)
    unless ms.contains row do ms := ms.push row
  let rows : Array Term ← ms.mapM fun r => do
    let vals : Array Term := r.map fun x => quote x
    `([$[$vals],*])
  elabCommand (← `(def $(mkIdent `maps) : List (List ℕ) := [$[$rows],*]))

/-- The table; it gives no row for the top value. -/
def cnd (a : ℕ) : Option (Array ℕ) := if a < 256 then cand a else none

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
theorem cnd_ok : fPrefixesCheck 256 cnd = true := by decide +kernel

/-- The exponent of 2 in x, at most 8. -/
def two (x : ℕ) : ℕ := Nat.findGreatest (fun n => 2^n ∣ x) 8

/-- The critical name of the word with value v in A₈, then the names to which it sends 0, …, 7. -/
def data (v : ℕ) : List ℕ := two v :: (List.range 8).map fun k => two ((fReadTable 256 cnd v (2^k)).getD 0)

set_option maxRecDepth 20000 in
theorem reads : ((List.range 256).all fun v => (List.range 8).all fun k => (fReadTable 256 cnd (v+1) (2^k)).isSome) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem maps_ok : ((List.range 256).all fun v => maps.contains (data (v+1))) = true ∧
    (maps.all fun m => (List.range 256).any fun v => data (v+1) == m) = true := by decide +kernel

theorem sig_two (w : LTerm) : sigN 8 w = two (evalL 8 w) := by
  have b : sigN 8 w ≤ 8 := sigN_le _ _
  refine (Nat.findGreatest_eq_iff.mpr ⟨b, fun _ => (sigN_at_table w b).mp le_rfl, fun {n} l h d => ?_⟩).symm
  have := (sigN_at_table w h).mpr d
  omega

theorem act_two (w : LTerm) {k : ℕ} (hk : k < 8) :
    actN 8 w k = two ((fReadTable 256 cnd (evalL 8 w) (2^k)).getD 0) := by
  obtain ⟨p, l⟩ := evalL_range 8 w
  have r := List.all_eq_true.mp (List.all_eq_true.mp reads (evalL 8 w - 1) (List.mem_range.mpr (by omega))) k (List.mem_range.mpr hk)
  rw [Nat.sub_add_cancel p] at r
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp r
  have pk : 2^k ≤ 2^8 := Nat.pow_le_pow_right (by decide) hk.le
  have s := fReadTable_sound_given_rows (value_source 256) p l (Nat.two_pow_pos k) pk (fun xs q => by
    by_cases n : evalL 8 w = 256
    · rw [n] at q
      exact absurd q (by simp [cnd])
    · exact fPrefix_sound (value_source 256) cnd_ok p (lt_of_le_of_ne l n) q) e
  rw [e, Option.getD_some, actN, sig_two]
  change two (value (2^8) (evalL 8 w) (evalL 8 (dyadic k))) = _
  rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos _) pk]
  exact congrArg two s

/-- The test: some map of the list acts as the row xs with step l. -/
def tst (xs : List ℕ) (l : ℕ) : Bool :=
  decide (0 < xs.length) && maps.any fun m => m.getD 0 9 == xs.getD 0 0 &&
    (List.range (xs.length - l)).all fun i => m.getD (xs.getD i 0 + 1) 9 == xs.getD (i+l) 0

theorem data_sig (w : LTerm) : (data (evalL 8 w)).getD 0 9 = sigN 8 w := by rw [sig_two]; rfl

theorem data_act (w : LTerm) {k : ℕ} (hk : k < 8) : (data (evalL 8 w)).getD (k+1) 9 = actN 8 w k := by
  rw [act_two w hk, data, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- **Rows on names below 8 are computed by `tst`.** -/
theorem row8 {xs : List ℕ} (h : ∀ i ∈ xs, i < 8) (l : ℕ) : (witness xs l).isSome = tst xs l := by
  rw [Bool.eq_iff_iff, witness_at (N := 8) h l]
  have key : ∀ w, Row 8 w xs l ↔ 0 < xs.length ∧ (data (evalL 8 w)).getD 0 9 = xs.getD 0 0 ∧
      ∀ i < xs.length - l, (data (evalL 8 w)).getD (xs.getD i 0 + 1) 9 = xs.getD (i+l) 0 := by
    intro w
    constructor
    · rintro ⟨⟨p, c⟩, r⟩
      refine ⟨p, by rw [data_sig, c, List.getD_eq_getElem _ _ p], fun i hi => ?_⟩
      have a : i < xs.length := by omega
      have b : i + l < xs.length := by omega
      rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, data_act w (h _ (List.getElem_mem a))]
      exact r i b
    · rintro ⟨p, c, r⟩
      refine ⟨⟨p, by rw [← data_sig, c, List.getD_eq_getElem _ _ p]⟩, fun i b => ?_⟩
      have a : i < xs.length := by omega
      have := r i (by omega)
      rwa [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, data_act w (h _ (List.getElem_mem a))] at this
  simp only [tst, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, c, r⟩ := (key w).mp hw
    obtain ⟨q, l⟩ := evalL_range 8 w
    have m := List.all_eq_true.mp maps_ok.1 (evalL 8 w - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel q] at m
    exact ⟨p, _, by simpa using m, c, r⟩
  · rintro ⟨p, m, hm, c, r⟩
    obtain ⟨v, hv, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp maps_ok.2 m hm)
    have e := beq_iff_eq.mp e
    have ev : evalL 8 (shiftWord v) = v + 1 := by
      rw [shiftWord_eval, positiveResidue_identity (Nat.succ_pos v) (by have := List.mem_range.mp hv; omega)]
    exact ⟨shiftWord v, (key _).mpr ⟨p, by rw [ev, e]; exact c, by rw [ev, e]; exact r⟩⟩

end LogicUnity.CrossRepo.MainBench.Dse

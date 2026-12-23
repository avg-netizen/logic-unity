import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RealizeTapeFront

/-!
# Laver tables and the test of a dyadic chart are computable

* `value_computable`: the entry of the Laver table of size N, for all N, a, b at once.
* `hits_computable`, `witness_isSome`: whether some word acts on a row of a chart as required. Words are replaced by the
  numbers below 2^N (`shiftWord_eval`), so no encoding of words is used.
* `check_computable`, `local_computable`: the test of a full chart and of a partial chart.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge Proofs.III25
open AppDyadicCritical AppFiniteCriticalAction RealizeTapeRecognition RealizeTapePointwise OmegaLinedSeeds
open RoadCrossRoot.Comp

set_option autoImplicit false

/-! ### The table -/

/-- The recursion of the table, with a bound k on its depth. -/
def tabF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k+1, N, a, b =>
    if a = N then b else if b = 1 then a + 1 else
      if tabF k N a (b-1) = N then a + 1 else tabF k N (tabF k N a (b-1)) (a+1)

theorem tabF_cell (N : ℕ) : ∀ (k a b : ℕ) (ha : 0 < a) (hA : a ≤ N) (hb : 0 < b) (hB : b ≤ N), (N - a) * (N + 1) + b ≤ k →
    tabF k N a b = (cell N a b ha hA hb hB).val
  | 0, _, _, _, _, hb, _, h => by omega
  | k+1, a, b, ha, hA, hb, hB, h => by
    rw [tabF, cell]
    by_cases e : a = N
    · rw [if_pos e, dif_pos e]
    rw [if_neg e, dif_neg e]
    by_cases be : b = 1
    · rw [if_pos be, dif_pos be]
    rw [if_neg be, dif_neg be]
    rw [tabF_cell N k a (b-1) ha hA (by omega) (by omega) (by omega)]
    have q := (cell N a (b-1) ha hA (by omega) (by omega)).property
    dsimp only
    by_cases s : (cell N a (b-1) ha hA (by omega) (by omega)).val = N
    · rw [if_pos s, dif_pos s]
    rw [if_neg s, dif_neg s]
    refine tabF_cell N k _ (a+1) _ _ _ _ ?_
    have up := q.2.2 (by omega)
    have m : (N - (cell N a (b-1) ha hA (by omega) (by omega)).val + 1) * (N + 1) ≤ (N - a) * (N + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at m
    omega

/-- The table without dependent types. -/
def tab (N a b : ℕ) : ℕ := if 0 < a ∧ a ≤ N ∧ 0 < b ∧ b ≤ N then tabF ((N - a) * (N + 1) + b) N a b else 0

theorem tab_eq (N a b : ℕ) : value N a b = tab N a b := by
  unfold tab
  split_ifs with h
  · rw [value_eq_cell h.1 h.2.1 h.2.2.1 h.2.2.2, tabF_cell N _ a b h.1 h.2.1 h.2.2.1 h.2.2.2 le_rfl]
  · rw [value, dif_neg h]

@[rcomp] theorem c_tabF : Computable fun p : ℕ × ℕ × ℕ × ℕ => tabF p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_tab : Computable fun p : ℕ × ℕ × ℕ => tab p.1 p.2.1 p.2.2 := by comp

/-- **The Laver tables are computable**, uniformly in the size. -/
theorem value_computable : Computable fun p : ℕ × ℕ × ℕ => value p.1 p.2.1 p.2.2 := c_tab.of_eq fun p => (tab_eq ..).symm

/-! ### Rows -/

/-- 2^n by addition. -/
def two : ℕ → ℕ
  | 0 => 1
  | n+1 => two n + two n

theorem two_eq : ∀ n, 2^n = two n
  | 0 => rfl
  | n+1 => by rw [pow_succ, two_eq n, two]; omega

@[rcomp] theorem c_two : Computable fun n : ℕ => two n := by comp_rec fun n => n

/-- The value of the word number m in the table of size 2^n. -/
def res (n m : ℕ) : ℕ := m % two n + 1

theorem res_eq (n m : ℕ) : evalL n (shiftWord m) = res n m := by
  rw [shiftWord_eval, PositiveResidue, Nat.add_sub_cancel, two_eq, res]

/-- `sigN` of the word number m. -/
def sg : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => if res (n+1) m = two (n+1) then n+1 else sg n m

/-- `actN` of the word number m. -/
def ac : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, m, k => if tab (two (n+1)) (res (n+1) m) (res (n+1) (two k - 1)) = two (n+1) then n+1 else ac n m k

theorem sg_eq (m : ℕ) : ∀ N, sigN N (shiftWord m) = sg N m
  | 0 => rfl
  | n+1 => by
    have h := sg_eq m n
    rw [sigN] at h
    rw [sigN, Nat.findGreatest_succ, sg, h]
    simp only [res_eq, two_eq]

theorem ac_eq (m k : ℕ) : ∀ N, actN N (shiftWord m) k = ac N m k
  | 0 => rfl
  | n+1 => by
    have h := ac_eq m k n
    rw [actN, sigN] at h
    rw [actN, sigN, Nat.findGreatest_succ, ac, h]
    simp only [evalL, dyadic, res_eq, two_eq, tab_eq]

@[rcomp] theorem c_res : Computable fun p : ℕ × ℕ => res p.1 p.2 := by comp
@[rcomp] theorem c_sg : Computable fun p : ℕ × ℕ => sg p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_ac : Computable fun p : ℕ × ℕ × ℕ => ac p.1 p.2.1 p.2.2 := by comp_rec fun p => p.1

/-- The entry at place i, or 0. -/
def at0 (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

theorem at0_eq (xs : List ℕ) (i : ℕ) : xs.getD i 0 = at0 xs i := List.getD_eq_getElem?_getD ..

/-- The bound of a row. -/
def top (xs : List ℕ) : ℕ := xs.foldr max 0 + 1

/-- Some word below 2^N acts on the row xs with step k. -/
def hits (xs : List ℕ) (k : ℕ) : Bool :=
  (List.range (two (top xs))).any fun m => decide (0 < xs.length) && decide (sg (top xs) m = at0 xs 0) &&
    (List.range (xs.length - k)).all fun i => decide (ac (top xs) m (at0 xs i) = at0 xs (i+k))

theorem witness_isSome (xs : List ℕ) (k : ℕ) : (RealizeRowSolver.witness xs k).isSome = hits xs k := by
  rw [Bool.eq_iff_iff, RealizeRowSolver.witness, RealizeRowSolver.solve, List.find?_isSome, hits, List.any_eq_true]
  have c : RealizeRowSolver.cut [⟨xs, k, true⟩] = top xs := by simp [RealizeRowSolver.cut, top]
  simp only [c, RealizeRowSolver.choices, List.mem_map, exists_exists_and_eq_and, RealizeRowSolver.passes, List.all_cons,
    List.all_nil, Bool.and_true, beq_true, RealizeRowSolver.check, sg_eq, ac_eq, at0_eq, two_eq]

@[rcomp] theorem c_at0 : Computable fun p : List ℕ × ℕ => at0 p.1 p.2 := by comp
@[rcomp] theorem c_top : Computable fun xs : List ℕ => top xs := by comp
@[rcomp] theorem c_hits : Computable fun p : List ℕ × ℕ => hits p.1 p.2 := by comp

/-! ### Charts -/

/-- `check` in this form. -/
def chk (P : Pat) (xs : List ℕ) : Bool :=
  patternSyntax P && decide (xs.length = P.length + 2) && decide (xs.Pairwise (· < ·)) &&
    P.all fun r => hits (r.1.map (at0 xs)) r.2

theorem chk_eq (P : Pat) (xs : List ℕ) : check P xs = chk P xs := by
  have e : read xs = at0 xs := funext (at0_eq xs)
  simp only [check, chk, test, witness_isSome, e]

/-- `localCheck` in this form. -/
def loc (P : Pat) (xs : List ℕ) : Bool :=
  patternSyntax P && decide (xs.length ≤ P.length + 2) && decide (xs.Pairwise (· < ·)) &&
    P.all fun r => decide ((r.1.filter fun i => decide (i < xs.length)).map (at0 xs) = []) ||
      hits ((r.1.filter fun i => decide (i < xs.length)).map (at0 xs)) r.2

theorem loc_eq (P : Pat) (xs : List ℕ) : localCheck P xs = loc P xs := by
  have e : read xs = at0 xs := funext (at0_eq xs)
  simp only [localCheck, loc, pins, witness_isSome, e]

@[rcomp] theorem c_chk : Computable fun p : Pat × List ℕ => chk p.1 p.2 := by comp
@[rcomp] theorem c_loc : Computable fun p : Pat × List ℕ => loc p.1 p.2 := by comp

/-- **The test of a full chart is computable.** -/
theorem check_computable : Computable fun p : Pat × List ℕ => check p.1 p.2 := c_chk.of_eq fun _ => (chk_eq ..).symm

/-- The test of a partial chart is computable. -/
theorem local_computable : Computable fun p : Pat × List ℕ => localCheck p.1 p.2 := c_loc.of_eq fun _ => (loc_eq ..).symm

/-- **The admitted charts are a decidable relation**, with no hypothesis. -/
theorem admitted_computable : ComputablePred fun p : Pat × List ℕ => Admitted p.1 p.2 :=
  pred_of check_computable fun _ => check_iff ..

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.value_computable
#print axioms LogicUnity.CrossRepo.MainBench.admitted_computable
#print axioms LogicUnity.CrossRepo.MainBench.local_computable

import LogicUnity.CrossRepo.RoadCrossRootSameRank

/-!
# CROSS-ROOT: lists of rows are ordered lexicographically by their counts

`cvN n r` lists the number of rows to the cut, then of the rows to the first start after the last of these, and
so on outwards, with the rows to the outermost start at the end. `rowOrd_lt_iff`: the exponents, and with
`rows_lt_iff` the ranks, are ordered lexicographically by these counts.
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
/-- The counts without the rows to the outermost start at the end. -/
def cvE : ℕ → List ℕ → List ℕ
  | 0, l => [(splitR l).1]
  | n+1, l => (splitR l).1::cvE n (splitR l).2
def cvN (n : ℕ) (r : List ℕ) : List ℕ := cvE n (outS n r).1 ++ [(outS n r).2]

/-- Lexicographic order of two lists of one length. -/
def lexB : List ℕ → List ℕ → Bool
  | a::l, b::l' => decide (a < b) || (decide (a = b) && lexB l l')
  | _, _ => false

/-- The value for a list of counts, the last one added at the end. -/
noncomputable def cvO : List ℕ → O → O
  | [], y => y
  | [u], y => y+(u:O)
  | [k,u], y => y*(ω:O)^((k:ℕ):O)+(u:O)
  | k::k'::u::l, y => cvO (k'::u::l) ((ω:O)^(y*(ω:O)^((k:ℕ):O)))

theorem cvO_cons (k : ℕ) (y : O) : ∀ l : List ℕ, 2 ≤ l.length →
    cvO (k::l) y = cvO l ((ω:O)^(y*(ω:O)^((k:ℕ):O)))
  | _::_::_, _ => rfl
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)

theorem cvE_len : ∀ (n : ℕ) (l : List ℕ), (cvE n l).length = n+1
  | 0, _ => rfl
  | n+1, l => by rw [cvE,List.length_cons,cvE_len n]

theorem cvE_val : ∀ (n : ℕ) (l : List ℕ) (y : NONote) (u : ℕ),
    (exN n l y).repr+(u:O) = cvO (cvE n l ++ [u]) y.repr
  | 0, l, y, u => by rw [exN,mulN_repr,powN_repr,natN_repr]; rfl
  | n+1, l, y, u => by
    rw [exN,cvE_val n,powN_repr,mulN_repr,powN_repr,natN_repr,cvE,List.cons_append,
      cvO_cons _ _ _ (by rw [List.length_append,cvE_len,List.length_singleton]; omega)]

section
variable {y y' : O}

theorem pow_nat_le (h : 0 < y) (k : ℕ) : y ≤ y*(ω:O)^((k:ℕ):O) :=
  le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos))
theorem pow_nat_add (h : 0 < y) (k m : ℕ) : y*(ω:O)^((k:ℕ):O)+(m:O) < y*(ω:O)^((k+1 : ℕ):O) := by
  have p : 0 < y*(ω:O)^((k:ℕ):O) := mul_pos h (opow_pos _ omega0_pos)
  have a : y*(ω:O)^((k:ℕ):O)+(m:O) < y*(ω:O)^((k:ℕ):O)*((m+1+1 : ℕ):O) := by
    rw [Nat.cast_succ,mul_add_one]
    have b : (m:O) < y*(ω:O)^((k:ℕ):O)*((m+1 : ℕ):O) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.mpr p))
    refine lt_of_lt_of_le ((add_lt_add_iff_left _).mpr b) ?_
    rw [← mul_one_add,← mul_add_one]
    refine mul_le_mul_right (le_of_eq ?_) _
    exact_mod_cast Nat.add_comm 1 (m+1)
  refine a.trans_le ?_
  rw [Nat.cast_succ k,opow_add,opow_one,← mul_assoc]
  exact mul_le_mul_right (natCast_lt_omega0 _).le _

/-- Far apart: the first stays below under finitely many factors `ω`. -/
def Far (y y' : O) : Prop := 0 < y ∧ ∀ k : ℕ, y*(ω:O)^((k:ℕ):O) < y'

theorem Far.next (h : Far y y') (k k' : ℕ) :
    Far ((ω:O)^(y*(ω:O)^((k:ℕ):O))) ((ω:O)^(y'*(ω:O)^((k':ℕ):O))) := by
  refine ⟨opow_pos _ omega0_pos,fun m => ?_⟩
  rw [← opow_add]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr ((pow_nat_add h.1 k m).trans ((h.2 (k+1)).trans_le
    (pow_nat_le (h.1.trans_le ((pow_nat_le h.1 0).trans (h.2 0).le)) k')))

theorem Far.start (h : 0 < y) {k k' : ℕ} (l : k < k') :
    Far ((ω:O)^(y*(ω:O)^((k:ℕ):O))) ((ω:O)^(y*(ω:O)^((k':ℕ):O))) := by
  refine ⟨opow_pos _ omega0_pos,fun m => ?_⟩
  rw [← opow_add]
  refine (opow_lt_opow_iff_right one_lt_omega0).mpr ((pow_nat_add h k m).trans_le ?_)
  exact mul_le_mul_right (opow_le_opow_right omega0_pos (by exact_mod_cast l)) _

theorem Far.val : ∀ {l l' : List ℕ} {y y' : O}, l.length = l'.length → 1 < l.length → Far y y' → cvO l y < cvO l' y'
  | [k,u], [k',u'], y, y', _, _, h => by
    rw [cvO,cvO]
    exact (pow_nat_add h.1 k u).trans (((h.2 (k+1)).trans_le (pow_nat_le (h.1.trans_le
      ((pow_nat_le h.1 0).trans (h.2 0).le)) k')).trans_le le_self_add)
  | k::a::b::l, k'::a'::b'::l', y, y', e, _, h => by
    rw [cvO,cvO]
    exact Far.val (by simpa using e) (by simp) (h.next k k')
  | [], _, _, _, _, q, _ => absurd q (by simp)
  | [_], _, _, _, _, q, _ => absurd q (by simp)
  | [_,_], [], _, _, e, _, _ => absurd e (by simp)
  | [_,_], [_], _, _, e, _, _ => absurd e (by simp)
  | [_,_], _::_::_::_, _, _, e, _, _ => absurd e (by simp)
  | _::_::_::_, [], _, _, e, _, _ => absurd e (by simp)
  | _::_::_::_, [_], _, _, e, _, _ => absurd e (by simp)
  | _::_::_::_, [_,_], _, _, e, _, _ => absurd e (by simp)

/-- A smaller list of counts has a smaller value. -/
theorem cvO_lt : ∀ {l l' : List ℕ} {y : O}, l.length = l'.length → 1 < l.length → 0 < y → lexB l l' = true →
    cvO l y < cvO l' y
  | [k,u], [k',u'], y, _, _, h, x => by
    rw [cvO,cvO]
    simp only [lexB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_false,Bool.and_false] at x
    rcases x with x|⟨rfl,x⟩
    · refine ((pow_nat_add h k u).trans_le ?_).trans_le le_self_add
      exact mul_le_mul_right (opow_le_opow_right omega0_pos (by exact_mod_cast x)) _
    · exact (add_lt_add_iff_left _).mpr (by exact_mod_cast x)
  | k::a::b::l, k'::a'::b'::l', y, e, _, h, x => by
    rw [cvO,cvO]
    rw [lexB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at x
    rcases x with x|⟨rfl,x⟩
    · exact Far.val (by simpa using e) (by simp) (Far.start h x)
    · exact cvO_lt (by simpa using e) (by simp) (opow_pos _ omega0_pos) x
  | [], _, _, _, q, _, _ => absurd q (by simp)
  | [_], _, _, _, q, _, _ => absurd q (by simp)
  | [_,_], [], _, e, _, _, _ => absurd e (by simp)
  | [_,_], [_], _, e, _, _, _ => absurd e (by simp)
  | [_,_], _::_::_::_, _, e, _, _, _ => absurd e (by simp)
  | _::_::_::_, [], _, e, _, _, _ => absurd e (by simp)
  | _::_::_::_, [_], _, e, _, _, _ => absurd e (by simp)
  | _::_::_::_, [_,_], _, e, _, _, _ => absurd e (by simp)
end

theorem lexB_total : ∀ {l l' : List ℕ}, l.length = l'.length → lexB l l' = false → l = l' ∨ lexB l' l = true
  | [], [], _, _ => .inl rfl
  | a::l, b::l', e, h => by
    rw [lexB,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,decide_eq_false_iff_not] at h
    obtain ⟨h1,h2⟩ := h
    rcases Nat.lt_trichotomy a b with q|rfl|q
    · exact absurd q h1
    · rcases lexB_total (by simpa using e) (h2.resolve_left (fun n => n rfl)) with rfl|q
      · exact .inl rfl
      · exact .inr (by simp [lexB,q])
    · exact .inr (by simp [lexB,q])
  | [], _::_, e, _ => absurd e (by simp)
  | _::_, [], e, _ => absurd e (by simp)

/-- **The order of two lists of rows** is the lexicographic order of their counts. -/
theorem rowOrd_lt_iff (n z : ℕ) (r r' : List ℕ) :
    NONote.cmp (rowOrd n z r) (rowOrd n z r') = .lt ↔ lexB (cvN n r) (cvN n r') = true := by
  have v : ∀ r, (rowOrd n z r).repr = cvO (cvN n r) (powN (natN (z+1))).repr := fun r => by
    rw [rowOrd,addN_repr,natN_repr,cvE_val]; rfl
  have len : ∀ r, (cvN n r).length = n+2 := fun r => by rw [cvN,List.length_append,cvE_len]; rfl
  have y0 : 0 < (powN (natN (z+1))).repr := by rw [powN_repr]; exact opow_pos _ omega0_pos
  have lt : ∀ {r r'}, lexB (cvN n r) (cvN n r') = true → (rowOrd n z r).repr < (rowOrd n z r').repr := fun {r r'} h => by
    rw [v,v]; exact cvO_lt (by rw [len,len]) (by rw [len]; omega) y0 h
  have q := NONote.cmp_compares (rowOrd n z r) (rowOrd n z r')
  constructor
  · intro h
    rw [h] at q
    have q : (rowOrd n z r).repr < (rowOrd n z r').repr := q
    cases e : lexB (cvN n r) (cvN n r') with
    | true => rfl
    | false =>
      rcases lexB_total (by rw [len,len]) e with e|e
      · rw [v,v,e] at q; exact absurd q (lt_irrefl _)
      · exact absurd (q.trans (lt e)) (lt_irrefl _)
  · intro h
    have l := lt h
    cases e : NONote.cmp (rowOrd n z r) (rowOrd n z r') with
    | lt => rfl
    | eq => rw [e] at q; have q : rowOrd n z r = rowOrd n z r' := q; rw [q] at l; exact absurd l (lt_irrefl _)
    | gt =>
      rw [e] at q
      have q : (rowOrd n z r').repr < (rowOrd n z r).repr := q
      exact absurd (l.trans q) (lt_irrefl _)

/-- The rows to an outer start before a row further in do not count. -/
theorem cvN_ex : cvN 2 [1,2,0,2,1,2,3] = [1,1,1,1] ∧ cvN 2 [1,1,3] = [0,2,0,1] ∧ cvN 2 [] = [0,0,0,0] := by decide

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

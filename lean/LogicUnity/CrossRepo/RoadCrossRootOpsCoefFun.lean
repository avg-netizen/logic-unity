import LogicUnity.CrossRepo.RoadCrossRootOpsLogRun

/-!
# CROSS-ROOT: from which argument on the functions below ε₀ are ordered

`hardy_lt`, `fast_lt`, `slow_lt`, `run_lt` say that a larger rank gives a function that is larger from some argument on. Below ε₀ the argument is computed here.
* **`down_coef`**: for `v ≤ u < ε₀` the descent from `u` with index `k` passes through `v` if `k` is at least the largest coefficient of `v`.
* **`hardy_lt_coef`, `fast_lt_coef`, `slow_lt_coef`**: for `v < u < ε₀` the function of `u` is larger at every `n ≥ mc v` (for `fast` also `n ≥ 1`).
* **`run_lt_rows`**: `P`, `Q` in chain cones, rank `P` < rank `Q` < ε₀: at every `n ≥ |P| - 2` the runs in which rule 3 counts, `fastT` (`n ≥ 1`) and `slowT` are larger for `Q`.
* **`tower_rows`**: the functions of a tape of a chain cone with rank below ε₀ are at most those of the tower of height `|P| - 1`, for `n ≥ |P| - 2`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
variable {x y : O} {i j k m n : ℕ} {P Q : Pat}

namespace CNam
variable {u v w t : CNam}

theorem fs_coef (hy : w.ord < ε₀) (l : v < w) (c : w.kindC = .limit) (hk : mcO v.ord ≤ k) : v < fs w k := by
  have lw := (w.kindC_spec _).mp c
  rw [lt_ord,show (fs w k).ord = T0 w.ord k from fs_mathlib hy c k]
  exact (coef_entryO hy lw (lt_ord.mp l) hk).trans_le (T0_ge hy lw k)

/-- **The descent with index `k` passes through every smaller name with coefficients at most `k`.** -/
theorem down_coef (h : u.ord < ε₀) (l : v ≤ u) (hk : mcO v.ord ≤ k) : Down k u v := by
  refine down_of (fun y a b => ?_) l
  cases c : y.kindC with
  | zero => obtain rfl := zero_iff.mp c; exact absurd a (not_lt.mpr (zero_le' _))
  | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [fs_succ]; exact lt_succ.mp a
  | limit => exact (fs_coef ((le_ord.mp b).trans_lt h) a c hk).le

theorem next_le (l : v < w) : v+1 ≤ w := by
  rw [le_ord,ord_add,ord_one]; exact Order.add_one_le_of_lt (lt_ord.mp l)

/-- The same for the next name, with the same index. -/
theorem down_next (h : u.ord < ε₀) (l : v < u) (hk : mcO v.ord ≤ k) : Down k u (v+1) := by
  refine down_of (fun y a b => ?_) (next_le l)
  cases c : y.kindC with
  | zero => obtain rfl := zero_iff.mp c; exact absurd a (not_lt.mpr (zero_le' _))
  | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [fs_succ]; exact lt_succ.mp a
  | limit => exact next_le (fs_coef ((le_ord.mp b).trans_lt h) ((lt_succ.mpr le_rfl).trans a) c hk)

theorem slow_down (d : Down n u v) : slow v n ≤ slow u n := by
  induction d with
  | refl => exact le_rfl
  | @tail b c _ s ih =>
    refine le_trans ?_ ih
    obtain ⟨z,rfl⟩ := s
    cases k : b.kindC with
    | zero => exact absurd (zero_iff.mp k) z
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp k; rw [fs_succ,slow_succ]; exact Nat.le_succ _
    | limit => rw [slow_limit k]

/-- **Hardy functions**: larger from the largest coefficient of the smaller name on. -/
theorem hardy_lt_coef (h : u.ord < ε₀) (l : v < u) (hn : mcO v.ord ≤ n) : hardy v n < hardy u n := by
  refine lt_of_lt_of_le ?_ (hardy_down (down_next h l hn))
  rw [hardy_succ]; exact hardy_strict v (Nat.lt_succ_self n)
/-- **Fast-growing functions.** -/
theorem fast_lt_coef (h : u.ord < ε₀) (l : v < u) (hn : mcO v.ord ≤ n) (one : 1 ≤ n) : fast v n < fast u n := by
  refine lt_of_lt_of_le ?_ (fast_down (down_next h l hn))
  rw [fast_succ,iterate_succ_apply]
  have := iter_ge (lt_fast v) n (fast v n)
  omega
/-- **Slow-growing functions.** -/
theorem slow_lt_coef (h : u.ord < ε₀) (l : v < u) (hn : mcO v.ord ≤ n) : slow v n < slow u n := by
  refine lt_of_lt_of_le ?_ (slow_down (down_next h l hn))
  rw [slow_succ]; exact Nat.lt_succ_self _

/-! ## Tapes -/

/-- **From the number of rows of the smaller tape on, the functions of tapes are ordered as the ranks.** -/
theorem run_lt_rows (wp : Reaches (family epsStep i) P) (wq : Reaches (family epsStep j) Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) (l : x < y)
    (h : y < ε₀) (hn : P.length ≤ n+2) :
    runK 0 0 P ⟨_,r⟩ n < runK 0 0 Q ⟨_,s⟩ n ∧ (1 ≤ n → fastT ⟨P,_,r⟩ n < fastT ⟨Q,_,s⟩ n) ∧ slowT ⟨P,_,r⟩ n < slowT ⟨Q,_,s⟩ n := by
  obtain ⟨v,rfl⟩ : ∃ v : CNam, v.ord = x := ⟨ofTape P (.path wp),ord_ofTape _ r⟩
  obtain ⟨u,rfl⟩ : ∃ u : CNam, u.ord = y := ⟨ofTape Q (.path wq),ord_ofTape _ s⟩
  have c := (coef_ord wp r (l.trans h)).1
  have hc : mcO v.ord ≤ n := by omega
  rw [run_name ⟨_,wp⟩ r,run_name ⟨_,wq⟩ s,fastT_name ⟨_,wp⟩ r,fastT_name ⟨_,wq⟩ s,slowT_name ⟨_,wp⟩ r,slowT_name ⟨_,wq⟩ s]
  exact ⟨hardy_lt_coef h l hc,fast_lt_coef h l hc,slow_lt_coef h l hc⟩

/-- **A bound by the rows alone**: the tower of height `|P| - 1`. -/
theorem tower_rows (w : Reaches (family epsStep i) P) (r : HasRankRaw P x) (h : x < ε₀) (ht : t.ord = tt (P.length-1)) (hn : P.length ≤ n+2) :
    runK 0 0 P ⟨_,r⟩ n ≤ hardy t n ∧ fastT ⟨P,_,r⟩ n ≤ fast t n ∧ slowT ⟨P,_,r⟩ n ≤ slow t n := by
  obtain ⟨u,rfl⟩ : ∃ u : CNam, u.ord = x := ⟨ofTape P (.path w),ord_ofTape _ r⟩
  have c := coef_rows epsilon_jump (nt u.ord).2 w (by rw [nt_repr h]; exact r)
  have lt : u.ord < tt (P.length-1) := by
    have a := (hgt_le (nt u.ord).2 (P.length-2)).mp (by omega)
    rw [nt_repr h,show P.length-2+1 = P.length-1 by omega] at a; exact a
  have d := down_coef (k:=n) (u:=t) (v:=u) (by rw [ht]; exact tt_lt _) (by rw [le_ord,ht]; exact lt.le) (by have := c.1; unfold mcO; omega)
  rw [run_name ⟨_,w⟩ r,fastT_name ⟨_,w⟩ r,slowT_name ⟨_,w⟩ r]
  exact ⟨hardy_down d,fast_down d,slow_down d⟩
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_lt_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.tower_rows

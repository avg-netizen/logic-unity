import LogicUnity.CrossRepo.RoadCrossRootOpsNormLaw

/-!
# CROSS-ROOT: from which argument on the functions of the names are ordered

For names `v < u` at all ranks below the height, `rowsC v` the least number of rows of a tape of rank `v`:
* **`lt_norm`**: if `rowsC v ≤ 2^(n+1)+1`, then `H_v(n) < H_u(n)`, `G_v(n) < G_u(n)`, and `F_v(n) < F_u(n)` for `n ≥ 1`. So from `n = log₂ (rowsC v)` on: **`lt_log`**. The bound does not depend on `u`.
* **`hardy_sharp`, `slow_sharp`, `fast_sharp`**: for every `n` the number `2^(n+1)+1` is the largest one that does this for all `v < u`; the example is `u = ω`, `v = 2^(n+1)`.
* `fast_at_zero`: `F_u(0) = 1` for all `u`, so the fast functions are never ordered at 0. `no_start`: no start is good for all `v`.
* `run_lt_norm`: the same for the runs of the tapes of the chain cones, with the number of rows of the smaller tape. `longest_norm`: the longest run for `L` rows is `H_M(k)` when `L ≤ 2^(k+1)+2`.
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
variable {a b w x y ρ : O} {i j k m n L : ℕ} {A N P Q W X : Pat}

namespace CNam
variable {u v p M : CNam}

theorem lt_down (d : Down n u (v+1)) : hardy v n < hardy u n ∧ slow v n < slow u n ∧ (1 ≤ n → fast v n < fast u n) := by
  refine ⟨lt_of_lt_of_le ?_ (hardy_down d),lt_of_lt_of_le ?_ (slow_down d),fun one => lt_of_lt_of_le ?_ (fast_down d)⟩
  · rw [hardy_succ]; exact hardy_strict v (Nat.lt_succ_self n)
  · rw [slow_succ]; exact Nat.lt_succ_self _
  · rw [fast_succ,iterate_succ_apply]
    have := iter_ge (lt_fast v) n (fast v n)
    omega

/-- **An explicit argument for the comparison**, at all ranks. -/
theorem lt_norm (l : v < u) (k : rowsC v ≤ 2^(n+1)+1) : hardy v n < hardy u n ∧ slow v n < slow u n ∧ (1 ≤ n → fast v n < fast u n) :=
  lt_down (down_norm_next l k)

/-- **From `log₂ (rowsC v)` on** all three are ordered as the names. -/
theorem lt_log (l : v < u) (h : Nat.log 2 (rowsC v) ≤ n) : hardy v n < hardy u n ∧ slow v n < slow u n ∧ fast v n < fast u n := by
  have two := rowsC_two v
  have a : rowsC v < 2^(n+1) := Nat.lt_pow_of_log_lt (by omega) (by omega)
  have one : 1 ≤ n := le_trans (Nat.log_pos (by omega) two) h
  obtain ⟨p,q,r⟩ := lt_norm l (n:=n) (by omega)
  exact ⟨p,q,r one⟩
/-- The weaker form with `rowsC v - 2`. -/
theorem lt_rows (l : v < u) (h : rowsC v ≤ n+2) : hardy v n < hardy u n ∧ slow v n < slow u n ∧ (1 ≤ n → fast v n < fast u n) :=
  lt_norm l (by have := Nat.lt_two_pow_self (n:=n+1); omega)

/-- **At 0 all fast functions have the value 1.** -/
theorem fast_at_zero (u : CNam) : fast u 0 = 1 := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [fast_zero]
    | succ => obtain ⟨v,rfl⟩ := succ_iff.mp k; rw [fast_succ]; exact ih v (lt_succ.mpr le_rfl)
    | limit => rw [fast_limit k]; exact ih _ (fs_lt (limit_iff.mp k).1 0)

/-! ## The bound cannot be improved -/

theorem nat_lt_omega (k : ℕ) : k • (1:CNam) < (1:CNam).mulW := lt_mulW.mpr ⟨k+1,by rw [lt_ord,ord_nsmul,ord_nsmul,ord_one,one_mul,one_mul,Nat.cast_lt]; omega⟩
theorem at_omega (n : ℕ) : hardy (1:CNam).mulW n = hardy (2^(n+1) • 1) n ∧ slow (1:CNam).mulW n = slow (2^(n+1) • 1) n ∧ fast (1:CNam).mulW n = fast (2^(n+1) • 1) n := by
  have k := kind_mulW indec_one.1
  exact ⟨by rw [hardy_limit k,fs_omega],by rw [slow_limit k,fs_omega],by rw [fast_limit k,fs_omega]⟩

theorem hardy_sharp (n b : ℕ) : (∀ u v : CNam, v < u → rowsC v ≤ b → hardy v n < hardy u n) ↔ b ≤ 2^(n+1)+1 := by
  refine ⟨fun H => ?_,fun h u v l k => (lt_norm l (k.trans h)).1⟩
  by_contra! c
  have := H _ _ (nat_lt_omega (2^(n+1))) (by rw [rowsC_nat]; omega)
  rw [(at_omega n).1] at this; exact lt_irrefl _ this
theorem slow_sharp (n b : ℕ) : (∀ u v : CNam, v < u → rowsC v ≤ b → slow v n < slow u n) ↔ b ≤ 2^(n+1)+1 := by
  refine ⟨fun H => ?_,fun h u v l k => (lt_norm l (k.trans h)).2.1⟩
  by_contra! c
  have := H _ _ (nat_lt_omega (2^(n+1))) (by rw [rowsC_nat]; omega)
  rw [(at_omega n).2.1] at this; exact lt_irrefl _ this
theorem fast_sharp (one : 1 ≤ n) (b : ℕ) : (∀ u v : CNam, v < u → rowsC v ≤ b → fast v n < fast u n) ↔ b ≤ 2^(n+1)+1 := by
  refine ⟨fun H => ?_,fun h u v l k => (lt_norm l (k.trans h)).2.2 one⟩
  by_contra! c
  have := H _ _ (nat_lt_omega (2^(n+1))) (by rw [rowsC_nat]; omega)
  rw [(at_omega n).2.2] at this; exact lt_irrefl _ this

/-- **No start is good for all smaller names**: at every `n` there is `v < ω` where all three are the other way round or equal; strictly the other way for `H` and `G`. -/
theorem no_start (n : ℕ) : ∃ v : CNam, v < (1:CNam).mulW ∧ hardy (1:CNam).mulW n < hardy v n ∧ slow (1:CNam).mulW n < slow v n ∧ fast (1:CNam).mulW n ≤ fast v n := by
  refine ⟨(2^(n+1)+1) • 1,nat_lt_omega _,?_,?_,?_⟩
  · rw [hardy_omega,hardy_nat]; omega
  · rw [slow_omega,slow_nat]; omega
  · rw [(at_omega n).2.2]
    refine fast_down (down_norm ?_ (by rw [rowsC_nat]))
    rw [le_ord,ord_nsmul,ord_nsmul,ord_one,one_mul,one_mul,Nat.cast_le]; omega

/-! ## Tapes -/

/-- **The tapes of the chain cones**: if the smaller tape has at most `2^(n+1)+1` rows, the functions are ordered as the ranks at `n`. -/
theorem run_lt_norm (wp : Reaches (family epsStep i) P) (wq : Reaches (family epsStep j) Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) (l : x < y)
    (hn : P.length ≤ 2^(n+1)+1) :
    runK 0 0 P ⟨_,r⟩ n < runK 0 0 Q ⟨_,s⟩ n ∧ (1 ≤ n → fastT ⟨P,_,r⟩ n < fastT ⟨Q,_,s⟩ n) ∧ slowT ⟨P,_,r⟩ n < slowT ⟨Q,_,s⟩ n := by
  obtain ⟨v,rfl⟩ : ∃ v : CNam, v.ord = x := ⟨ofTape P (.path wp),ord_ofTape _ r⟩
  obtain ⟨u,rfl⟩ : ∃ u : CNam, u.ord = y := ⟨ofTape Q (.path wq),ord_ofTape _ s⟩
  obtain ⟨a,b,c⟩ := lt_norm (lt_ord.mpr l) ((rowsC_least wp r).trans hn)
  rw [run_name ⟨_,wp⟩ r,run_name ⟨_,wq⟩ s,fastT_name ⟨_,wp⟩ r,fastT_name ⟨_,wq⟩ s,slowT_name ⟨_,wp⟩ r,slowT_name ⟨_,wq⟩ s]
  exact ⟨a,c,b⟩

/-- **The longest run for `L` rows is `H_M`, and the largest `fastT` is `F_M`, for all `k` with `L ≤ 2^(k+1)+2`** (`longest_name`, `longest_fast` have `L ≤ k+2`). -/
theorem longest_norm (T : TopRows ρ L M) (hL : 2 ≤ L) (hk : L ≤ 2^(k+1)+2) :
    longest 0 0 ρ L k = hardy M k ∧ ∀ P x (h : InRows ρ L P x), fastT ⟨P,x,h.2.1⟩ k ≤ fast M k := by
  obtain ⟨⟨A,hA⟩,H⟩ := T
  have d : ∀ {P x}, InRows ρ L P x → ∀ {u : CNam}, u.ord = x → Down k M u := fun {P x} h {u} e => by
    subst e
    obtain ⟨⟨i,w⟩,r,_,len⟩ := id h
    exact down_norm (le_ord.mpr (H P _ h)) ((rowsC_least w r).trans (len.trans hk))
  refine ⟨?_,fun P x h => ?_⟩
  · obtain ⟨⟨P,x,h,e⟩,up⟩ := longest_max (zero_le.trans_lt hA.2.2.1) hL 0 0 k
    refine le_antisymm ?_ (by have := up A _ hA; rwa [run_name hA.1 hA.2.1] at this)
    obtain ⟨⟨i,w⟩,r,_⟩ := id h
    obtain ⟨u,rfl⟩ := name_of w r
    rw [e,run_name ⟨i,w⟩ r]
    exact hardy_down (d h rfl)
  · obtain ⟨⟨i,w⟩,r,_⟩ := id h
    obtain ⟨u,rfl⟩ := name_of w r
    rw [fastT_name ⟨i,w⟩ r]
    exact fast_down (d h rfl)
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.lt_log
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fast_sharp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.no_start
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_lt_norm

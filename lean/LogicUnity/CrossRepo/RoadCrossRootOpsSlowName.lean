import LogicUnity.CrossRepo.RoadCrossRootOpsSlow

/-!
# CROSS-ROOT: slow-growing functions on names

`slow u n` on canonical names, along `fs`: a total program.

* `slow_strict` (for `u ≥ ω`), `slow_mono`, **`slow_lt`**, `slow_inj`, `slow_hardy`.
* **`slow_add`**: `G_(u+v) = G_u + G_v` if nothing of `u` is absorbed; `slow_add_all`: all sums; **`slow_parts`**: the sum over the parts of `u`; `slow_nsmul`.
* **`slow_mulW`**: `G_(p·ω) n = 2^(n+1) G_p n` for indecomposable `p`; `slow_mulW_all`: `G_(u·ω) n = 2^(n+1) G_p n` with the first part `p` of `u`. `slow_powW`: `G_(ω^k) n = 2^((n+1)k)`; `slow_omW`: `G_(ω^ω) n = 2^((n+1) 2^(n+1))`.
* **`slowT_name`**: on tapes of the chain cones `slowT` is `slow` of the name of the rank.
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
open Order (IsSuccLimit)
variable {P Q : Pat} {x y : O} {k m n : ℕ} {p u v : CNam} {l : List CNam}
namespace CNam

/-- **The slow-growing function**: `G_0 n = 0`, `G_(x+1) n = G_x n + 1`, `G_x n = G_(x[n]) n` for limits. -/
def slow (u : CNam) (n : ℕ) : ℕ :=
  if h : u = 0 then 0 else if u.kindC = .limit then slow (fs u n) n else slow (fs u n) n + 1
termination_by u
decreasing_by all_goals exact fs_lt h n

theorem slow_zero (n : ℕ) : slow 0 n = 0 := by rw [slow,dif_pos rfl]
theorem slow_succ (u : CNam) (n : ℕ) : slow (u+1) n = slow u n + 1 := by
  rw [slow,dif_neg (succ_ne u),if_neg (by rw [kind_add_one]; decide),fs_succ]
theorem slow_limit (h : u.kindC = .limit) (n : ℕ) : slow u n = slow (fs u n) n := by
  rw [slow,dif_neg (limit_iff.mp h).1,if_pos h]

/-- In the cone of a chain root whose rank is at least `u`. -/
theorem slow_gO (m : ℕ) (l : u.ord ≤ ceilingAt (stage εF m)) (n : ℕ) : slow u n = gO (coneSeq (family epsStep m)) u.ord n := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [slow_zero,ord_zero,gO_zero]
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp k
      have a : w < w+1 := lt_succ.mpr le_rfl
      rw [slow_succ,ord_add,ord_one,gO_succ,ih w a ((le_ord.mp a.le).trans l)]
    | limit =>
      have a := fs_lt (limit_iff.mp k).1 n
      have e := coneSeq_fs m l k n
      rw [slow_limit k,gO_limit ((u.kindC_spec _).mp k) (by rw [e]; exact lt_ord.mp a),e]
      exact ih _ a ((le_ord.mp a.le).trans l)

/-- **On tapes of the chain cones the program on tapes gives the same number.** -/
theorem slowT_name (w : ∃ m, Reaches (family epsStep m) P) (r : HasRankRaw P u.ord) (n : ℕ) : slowT ⟨P,_,r⟩ n = slow u n := by
  obtain ⟨m,w⟩ := w
  rw [slowT_eq (rootAt epsilon_jump m).1 w r,slow_gO m (chain_le w r)]
theorem slow_tapeC (u : CNam) (n : ℕ) : slowT ⟨tapeC u,_,tapeC_rank u⟩ n = slow u n := slowT_name (tapeC_cone u) (tapeC_rank u) n

theorem slow_mono (u : CNam) : Monotone (slow u) := by
  have := slowT_mono ((tapeC_cone u).elim fun m w => (rootAt epsilon_jump m).1.reached w) ⟨_,tapeC_rank u⟩
  rwa [show slowT ⟨tapeC u,_,tapeC_rank u⟩ = slow u from funext (slow_tapeC u)] at this
/-- **Strictly increasing in the argument for `u ≥ ω`.** -/
theorem slow_strict (inf : (1:CNam).mulW ≤ u) : StrictMono (slow u) := by
  have l : ω ≤ u.ord := by have := le_ord.mp inf; rwa [ord_mulW,ord_one,one_mul] at this
  have := slowT_strict ((tapeC_cone u).elim fun m w => (rootAt epsilon_jump m).1.reached w) (tapeC_rank u) l
  rwa [show slowT ⟨tapeC u,_,tapeC_rank u⟩ = slow u from funext (slow_tapeC u)] at this
/-- **A larger name gives a function that is larger from some argument on.** -/
theorem slow_lt (h : v < u) : ∃ N, ∀ n, N ≤ n → slow v n < slow u n := by
  obtain ⟨m,hm⟩ : ∃ m, u.ord < ceilingAt (stage εF m) := ⟨_,below_root epsilon_jump u.ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨hR,rR⟩ := rootAt epsilon_jump m
  obtain ⟨N,H⟩ := gO_lt (cone_system hR rR) (x:=u.ord) hm.le (lt_ord.mp h)
  exact ⟨N,fun n g => by rw [slow_gO m ((lt_ord.mp h).le.trans hm.le),slow_gO m hm.le]; exact H n g⟩
/-- Different names have different functions. -/
theorem slow_inj : slow u = slow v ↔ u = v := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  rcases lt_trichotomy u v with l|l|l
  · obtain ⟨N,H⟩ := slow_lt l; exact absurd (H N le_rfl) (by rw [h]; exact lt_irrefl _)
  · exact l
  · obtain ⟨N,H⟩ := slow_lt l; exact absurd (H N le_rfl) (by rw [h]; exact lt_irrefl _)
/-- Below the Hardy function. -/
theorem slow_hardy (u : CNam) (n : ℕ) : slow u n + n ≤ hardy u n := by
  have := slowT_run ((tapeC_cone u).elim fun m w => (rootAt epsilon_jump m).1.reached w) ⟨_,tapeC_rank u⟩ n
  rwa [slow_tapeC,run_name (tapeC_cone u) (tapeC_rank u)] at this

theorem slow_add_mulW (h : ∀ p ∈ u.parts, v < p.mulW) (n : ℕ) : slow (u+v) n = slow u n + slow v n := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    cases k : v.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [add_zero,slow_zero,Nat.add_zero]
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp k
      have l : w < w+1 := lt_succ.mpr le_rfl
      rw [← add_assoc,slow_succ,slow_succ,ih w l fun p m => l.trans (h p m),Nat.add_assoc]
    | limit =>
      have z := (limit_iff.mp k).1
      rw [slow_limit ((kind_add u z).trans k),slow_limit k,fs_add_mulW k h,ih _ (fs_lt z n) fun p m => (fs_lt z n).trans (h p m)]

/-- **`G_(u+v) = G_u + G_v`**, if no part of `u` is smaller than the first part of `v`. -/
theorem slow_add (h : ∀ p ∈ u.parts, v.leadP ≤ p) (n : ℕ) : slow (u+v) n = slow u n + slow v n :=
  slow_add_mulW (fun p m => lead_mulW_mono ((parts_is u).2 p m) (h p m)) n
/-- All sums: `keepC u v` is what `v` leaves of `u`. -/
theorem slow_add_all (u v : CNam) (n : ℕ) : slow (u+v) n = slow (keepC u v) n + slow v n := by
  rw [← keepC_add]
  refine slow_add (fun p m => ?_) n
  rw [keepC,parts_of_sum ((parts_is u).filter' _)] at m
  simpa using (List.mem_filter.mp m).2
theorem slow_cons (h : IsParts (p::l)) (n : ℕ) : slow (p::l).sum n = slow p n + slow l.sum n := by
  have hp := h.2 p List.mem_cons_self
  rw [List.sum_cons]
  refine slow_add_mulW (fun q m => ?_) n
  rw [parts_indec hp,List.mem_singleton] at m
  subst m
  refine lead_mulW_mono hp ?_
  rcases l with _|⟨q,l'⟩
  · rw [List.sum_nil,headP_zero]; exact zero_le' _
  · rw [head_sum h.tail]; exact (List.pairwise_cons.mp h.1).1 q List.mem_cons_self
/-- **The value is the sum of the values of the parts**, the terms `ω^a` of the normal form. -/
theorem slow_parts (u : CNam) (n : ℕ) : slow u n = (u.parts.map fun p => slow p n).sum := by
  have key : ∀ {l : List CNam}, IsParts l → slow l.sum n = (l.map fun p => slow p n).sum := by
    intro l hl
    induction l with
    | nil => exact slow_zero n
    | cons p l ih => rw [slow_cons hl,List.map_cons,List.sum_cons,ih hl.tail]
  have := key (parts_is u)
  rwa [parts_sum] at this
/-- For all sums `G_(u+v) ≤ G_u + G_v`. -/
theorem slow_add_le (u v : CNam) (n : ℕ) : slow (u+v) n ≤ slow u n + slow v n := by
  rw [slow_add_all]
  refine Nat.add_le_add_right ?_ _
  rw [slow_parts u,slow_parts (keepC u v),keepC,parts_of_sum ((parts_is u).filter' _)]
  exact List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist) fun _ _ => Nat.zero_le _

theorem slow_nsmul (h : Indec p) (k n : ℕ) : slow (k • p) n = k * slow p n := by
  induction k with
  | zero => rw [zero_nsmul,slow_zero,Nat.zero_mul]
  | succ k ih =>
    rw [succ_nsmul',slow_add_mulW,ih,Nat.succ_mul,Nat.add_comm]
    intro q m
    rw [parts_indec h,List.mem_singleton] at m
    subst m
    exact CNam.lt_mulW.mpr ⟨k+1,(nsmul_lt h.pos).mpr (Nat.lt_succ_self k)⟩

/-- **`G_(p·ω) n = 2^(n+1) · G_p n`** for indecomposable `p`. -/
theorem slow_mulW (h : Indec p) (n : ℕ) : slow p.mulW n = 2^(n+1) * slow p n := by
  rw [slow_limit (kind_mulW h.1),fs_mulW_indec h,slow_nsmul h]
/-- For every `u` only the first part counts. -/
theorem slow_mulW_all (h : u ≠ 0) (n : ℕ) : slow u.mulW n = 2^(n+1) * slow u.leadP n := by
  rw [mulW_lead h,slow_mulW (headP_indec h)]
theorem slow_one (n : ℕ) : slow 1 n = 1 := by rw [← zero_add (1:CNam),slow_succ,slow_zero]
theorem slow_nat (k n : ℕ) : slow (k • 1) n = k := by rw [slow_nsmul indec_one,slow_one,Nat.mul_one]
theorem slow_omega (n : ℕ) : slow (1:CNam).mulW n = 2^(n+1) := by rw [slow_mulW indec_one,slow_one,Nat.mul_one]
/-- **`G_(ω^k) n = (2^(n+1))^k`.** -/
theorem slow_powW : ∀ k n, slow (powW k) n = (2^(n+1))^k
  | 0, n => slow_one n
  | k+1, n => by rw [powW,slow_mulW (indec_powW k),slow_powW k n,pow_succ (2^(n+1)) k,Nat.mul_comm]
/-- **`G_(ω^ω) n = (2^(n+1))^(2^(n+1))`.** -/
theorem slow_omW (n : ℕ) : slow omW n = (2^(n+1))^(2^(n+1)) := by
  have k : omW.kindC = .limit := by
    rw [kindC_spec,ord_omW]; exact isSuccLimit_opow_left isSuccLimit_omega0 omega0_pos.ne'
  rw [slow_limit k,fs_omW,slow_powW]
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.slow_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.slow_add_le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.slow_omW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.slowT_name

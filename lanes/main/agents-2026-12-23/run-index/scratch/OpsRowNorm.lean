import LogicUnity.CrossRepo.RoadCrossRootOpsCoefFun

/-!
# CROSS-ROOT: in the chain cones the number of rows of a tape bounds the argument from which its rank is passed

No bound on the rank here: the statements hold for all tapes of the chain cones.
* **`prefix_max`**: `A` a prefix of a tape `W` of a cone: among the tapes of the cone with at most `|A|` rows and rank below that of `W`, `A` has the largest rank.
* **`call_rows_ge`**: call `k` of a limit tape of a chain cone has at least `k+3` rows. **`rows_entry`**: a tape of a chain cone with at most `k+2` rows and rank below a limit `w` has rank below `w[k]`.
* **`CNam.down_rows`**: the descent with index `k` passes through the rank of every tape with at most `k+2` rows. **`run_lt_all`**: so `run_lt_rows` holds for all ranks.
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
variable {a b w x y : O} {i j k m n : ℕ} {A N P Q W X : Pat}

/-- **A prefix has the largest rank for its number of rows**, among the tapes of the cone below the longer tape. -/
theorem prefix_max (h : Root N) (wW : Reaches N W) (rW : HasRankRaw W w) (pre : A <+: W) (ra : HasRankRaw A a)
    (wQ : Reaches N Q) (rQ : HasRankRaw Q x) (l : x < w) (len : Q.length ≤ A.length) : x ≤ a := by
  by_contra! c
  obtain ⟨z,rz⟩ := h.ranked
  have t := cone_chain (raw_calls_accessible rz) h wQ wW rQ rW l
  have p := keep (h.reached wW) t pre ra rQ c
  obtain rfl := p.eq_of_length (le_antisymm p.length_le len)
  exact c.ne (hasRankRaw_unique ra rQ)

theorem stem_in (i : ℕ) : stem <+: family epsStep i := List.prefix_append ..

/-- A limit tape of a chain cone has at least four rows. -/
theorem limit_four (w : Reaches (family epsStep i) W) (c : Raw.case W = .limit) : 4 ≤ W.length := by
  obtain ⟨h,rR⟩ := rootAt epsilon_jump i
  obtain ⟨x,r⟩ := (h.reached w).ranked
  have lx := limit_rank (h.reached w) c r
  have one : (1:O) < x := (by exact_mod_cast natCast_lt_omega0 1 : (1:O) < ω).trans_le (omega0_le_of_isSuccLimit lx)
  have p := keep h w (stem_in i) stem_rank r one
  have ne : stem.length ≠ W.length := fun g => by
    obtain rfl := p.eq_of_length g
    exact one.ne (hasRankRaw_unique stem_rank r)
  have := p.length_le
  have e : stem.length = 3 := rfl
  omega

/-- **Call `k` has at least `k+3` rows.** -/
theorem call_rows_ge (w : Reaches (family epsStep i) W) (c : Raw.case W = .limit) (e : rawStep W k = some Q) : k+3 ≤ Q.length := by
  obtain ⟨h,rR⟩ := rootAt epsilon_jump i
  have hW := h.reached w
  have four := limit_four w c
  induction k generalizing Q with
  | zero =>
    have := (RawStablePrefixAccess.stable_step_prefix hW.valid hW.stable ⟨_,e⟩).length_le
    rw [List.length_dropLast] at this; omega
  | succ k ih =>
    obtain ⟨x,r⟩ := hW.ranked
    obtain ⟨A,eA⟩ := lim_call c r k
    have p := calls_pre c (Nat.le_succ k) eA e
    obtain ⟨a,ra⟩ := (hW.child eA).ranked
    obtain ⟨b,rb⟩ := (hW.child e).ranked
    have l := calls_strict hW c eA e ra rb
    have ne : A.length ≠ Q.length := fun g => by
      obtain rfl := p.eq_of_length g
      exact l.ne (hasRankRaw_unique ra rb)
    have := ih eA
    have := p.length_le
    omega

/-- **The number of rows as a norm**: a tape with at most `k+2` rows and rank below a limit tape has rank below call `k` of that tape. -/
theorem rows_entry (wW : Reaches (family epsStep i) W) (c : Raw.case W = .limit) (rW : HasRankRaw W w)
    (wP : Reaches (family epsStep i) P) (rP : HasRankRaw P x) (l : x < w) (len : P.length ≤ k+2) (e : rawStep W k = some Q) (rQ : HasRankRaw Q y) : x < y := by
  obtain ⟨h,rR⟩ := rootAt epsilon_jump i
  have hW := h.reached wW
  by_contra! g
  have big := call_rows_ge wW c e
  have t := cone_chain (raw_calls_accessible rR) h wP wW rP rW l
  rcases reach_cases t with q|⟨C,⟨j,ej⟩,s⟩
  · subst q; exact l.ne (hasRankRaw_unique rP rW)
  obtain ⟨z,rz⟩ := (hW.child ej).ranked
  obtain ⟨x',lx,rx⟩ := reach_rank s rz
  obtain rfl := hasRankRaw_unique rP rx
  have two : 2 ≤ Q.length := by omega
  rcases lt_or_ge j k with jk|jk
  · have p := prefix_lt (hW.child e) rQ rz (calls_pre c jk.le ej e) (hW.child ej).valid.starts.length_le
    obtain ⟨B,eB⟩ := lim_call c rW (j+1)
    obtain ⟨b,rb⟩ := (hW.child eB).ranked
    have s1 := calls_strict hW c ej eB rz rb
    have s2 := (prefix_lt (hW.child e) rQ rb (calls_pre c jk eB e) (hW.child eB).valid.starts.length_le).1
    exact absurd (g.trans lx) (not_le.mpr (s1.trans_le s2))
  · have pre := calls_pre c jk e ej
    have : Q.length ≤ P.length := by
      by_cases ne : Q = C
      · subst ne
        obtain rfl := hasRankRaw_unique rQ rz
        obtain rfl := le_antisymm g lx
        exact flat_len s (hW.child ej) rz rP
      · exact prefix_least (hW.child ej) s pre ne two rQ rP g
    omega

namespace CNam
variable {u v z : CNam}

/-- In names: the rank of a tape with at most `k+2` rows is below entry `k` of every limit name above it. -/
theorem fs_rows (wP : Reaches (family epsStep i) P) (rP : HasRankRaw P v.ord) (l : v < z) (c : z.kindC = .limit) (len : P.length ≤ k+2) : v < fs z k := by
  obtain ⟨m,hm⟩ : ∃ m, z.ord < ceilingAt (stage εF m) := ⟨_,below_root epsilon_jump z.ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨N,w,cN,r⟩ := cone_limit (rootAt epsilon_jump m).2 hm.le ((z.kindC_spec _).mp c)
  obtain ⟨M,wM,wN⟩ := cone_two ⟨i,wP⟩ ⟨m,w⟩
  obtain ⟨A,e⟩ := lim_call cN r k
  exact lt_ord.mpr (rows_entry wN cN r wM rP (lt_ord.mp l) len e (fs_any ⟨_,wN⟩ cN r e))

/-- **The descent with index `k` passes through the rank of every tape with at most `k+2` rows**, and through its successor. -/
theorem down_rows (wP : Reaches (family epsStep i) P) (rP : HasRankRaw P v.ord) (l : v ≤ u) (len : P.length ≤ k+2) : Down k u v := by
  refine down_of (fun y a _ => ?_) l
  cases c : y.kindC with
  | zero => obtain rfl := zero_iff.mp c; exact absurd a (not_lt.mpr (zero_le' _))
  | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [fs_succ]; exact lt_succ.mp a
  | limit => exact (fs_rows wP rP a c len).le
theorem down_rows_next (wP : Reaches (family epsStep i) P) (rP : HasRankRaw P v.ord) (l : v < u) (len : P.length ≤ k+2) : Down k u (v+1) := by
  refine down_of (fun y a _ => ?_) (next_le l)
  cases c : y.kindC with
  | zero => obtain rfl := zero_iff.mp c; exact absurd a (not_lt.mpr (zero_le' _))
  | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [fs_succ]; exact lt_succ.mp a
  | limit => exact next_le (fs_rows wP rP ((lt_succ.mpr le_rfl).trans a) c len)

/-- **From the number of rows of the smaller tape on, the functions of the tapes of the chain cones are ordered as the ranks**, for all ranks. -/
theorem run_lt_all (wp : Reaches (family epsStep i) P) (wq : Reaches (family epsStep j) Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) (l : x < y)
    (hn : P.length ≤ n+2) :
    runK 0 0 P ⟨_,r⟩ n < runK 0 0 Q ⟨_,s⟩ n ∧ (1 ≤ n → fastT ⟨P,_,r⟩ n < fastT ⟨Q,_,s⟩ n) ∧ slowT ⟨P,_,r⟩ n < slowT ⟨Q,_,s⟩ n := by
  obtain ⟨v,rfl⟩ : ∃ v : CNam, v.ord = x := ⟨ofTape P (.path wp),ord_ofTape _ r⟩
  obtain ⟨u,rfl⟩ : ∃ u : CNam, u.ord = y := ⟨ofTape Q (.path wq),ord_ofTape _ s⟩
  have d := down_rows_next wp r (lt_ord.mpr l) hn
  rw [run_name ⟨_,wp⟩ r,run_name ⟨_,wq⟩ s,fastT_name ⟨_,wp⟩ r,fastT_name ⟨_,wq⟩ s,slowT_name ⟨_,wp⟩ r,slowT_name ⟨_,wq⟩ s]
  refine ⟨lt_of_lt_of_le ?_ (hardy_down d),fun one => lt_of_lt_of_le ?_ (fast_down d),lt_of_lt_of_le ?_ (slow_down d)⟩
  · rw [hardy_succ]; exact hardy_strict v (Nat.lt_succ_self n)
  · rw [fast_succ,iterate_succ_apply]
    have := iter_ge (lt_fast v) n (fast v n)
    omega
  · rw [slow_succ]; exact Nat.lt_succ_self _
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.prefix_max
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_entry
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.run_lt_all

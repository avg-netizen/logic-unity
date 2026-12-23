import LogicUnity.CrossRepo.RoadCrossRootOpsNorm
import LogicUnity.CrossRepo.RoadCrossRootOpsNormStep

/-!
# CROSS-ROOT: the laws of the least number of rows

`rowsC u` (module `OpsNorm`) is the least number of rows of a tape of rank `u` in the chain cones. All statements hold for all names, that is at all ranks below the height.
* **Sums**: `rowsC_parts`: `rowsC u - 2` is the sum of `rowsC p - 2` over the parts `p` of `u`. `rowsC_add`: without absorption `rowsC (u+v) + 2 = rowsC u + rowsC v`; `rowsC_add_all`
  with absorption; `rowsC_add_le` always `≤`.
* **Times ω**: **`rowsC_mulW`**: `rowsC (u·ω) = rowsC p + 1`, `p` the first part of `u ≠ 0`. `mulW_unique`: a rank `u·ω` has exactly one tape in the chain cones.
* **The sequence**: **`norm_le`**: `v < u` and `rowsC v ≤ 2^(n+1)+2` give `v ≤ u[n]`; `norm_le_add` with `rowsC u + 2^(n+1) - 2` for a limit `u`. **`norm_sharp`**: `2^(n+1)+2` is the largest such number.
  `down_norm`: then the steps `y ↦ y[n]` lead from `u` to `v`.
* **`fs_by_norm`**: `u[n]` is the largest name below `u` with at most `z-1+2^(n+1)·(m-z)` rows, with two numbers `m`, `z` that depend on `u` only. `no_shift`: for `ω` no bound `n+c` does it;
  `not_by_norm`: `ω²` and `ω^ω` have equal `rowsC`, and `ω²[n]`, `ω^ω[n]` have not.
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
open RawFrozenSuffixCopy RawIsolatedProduct
variable {a b w x y : O} {i j k m n z L : ℕ} {A N P Q W X : Pat} {ds : Digits}

/-! ## No detour to a tape that ends with the pointer to row 3 -/

theorem pointer_only (w : Reaches (family epsStep i) P) (t : Reaches P W) (r : HasRankRaw P x) (s : HasRankRaw W x)
    (last : W.getLast? = some ([0,1,2,3,j,k],3)) : P = W := by
  obtain ⟨xs,hx⟩ := reach_walk t
  clear t
  induction xs generalizing P with
  | nil => exact Option.some.inj hx
  | cons l xs ih =>
    obtain ⟨c,e,f⟩ := Option.bind_eq_some_iff.mp hx
    have hP := (rootAt epsilon_jump i).1.reached w
    obtain ⟨y,ry⟩ := (hP.child e).ranked
    obtain ⟨z,lz,rz⟩ := reach_rank (walk_reach f) ry
    obtain rfl := hasRankRaw_unique s rz
    have cM : Raw.case P = .M := by
      by_contra c'
      exact absurd ((hP.strict_iff e r ry).mpr c') (not_lt.mpr lz)
    obtain rfl : y = x := by
      refine le_antisymm (le_of_not_gt fun l => ?_) lz
      obtain ⟨y',l',r'⟩ := reach_rank (.call ⟨_,e⟩) r
      rw [hasRankRaw_unique ry r'] at l
      exact absurd l (not_lt.mpr l')
    obtain rfl := ih (w.trans (.call ⟨_,e⟩)) ry f
    exfalso
    obtain ⟨g,n,rfl,G⟩ := Shape.cone_lawful w
    have two : base.length ≤ (Shape.tape g n).length := hP.valid.starts.length_le
    rw [Shape.tape_length] at two
    have : base.length = 2 := rfl
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have n2 : 2 ≤ n := by
      by_contra q
      obtain rfl : n = 1 := by omega
      unfold Raw.case at cM; rw [if_pos (by rw [Shape.tape_length])] at cM; cases cM
    simp only [rawStep,cM] at e
    split at e
    · exact Shape.copy_last n2 G cM e last
    · cases e

namespace CNam
variable {u v p : CNam} {l : List CNam}

/-! ## Sums -/

/-- The digit tape has the least number of rows. -/
theorem rowsC_fits (d : Fits (ceilingRows epsStep n) ds u.ord) : rowsC u = 2+(sumRows ds).length := by
  obtain ⟨V,r,p,s⟩ := d.room (ceiling_block (support epsilon_jump n))
  have two : 2 ≤ (base++sumRows ds).length := by simp [base]
  rw [rowsC_prefix ⟨two,n,base++V,(stem_root epsStep n).trans r,(List.prefix_append_right_inj _).mpr p,fun e => ?_⟩ d.body.rank,List.length_append]
  · rfl
  · rw [List.append_cancel_left e] at s; exact lt_irrefl _ s

theorem digits_of (u : CNam) : ∃ m, ∀ n, m ≤ n → ∃ ds, Fits (ceilingRows epsStep n) ds u.ord ∧ NonemptyDigits ds := by
  obtain ⟨m,hm⟩ : ∃ m, u.ord < ceilingAt (stage εF m) := ⟨_,below_root epsilon_jump u.ord_spec (Nat.lt_succ_self _)⟩
  exact ⟨m,fun n l => digits_positive (ceiling_block (support epsilon_jump n)) (hm.trans_le ((ceiling_strict epsilon_jump).monotone l))⟩

theorem rowsC_zero : rowsC 0 = 2 := by
  rw [rowsC_fits (n:=0) (ds:=[]) (by rw [ord_zero]; exact .nil _)]; rfl

/-- **The number of rows of a sum** if `v < p·ω` for each part `p` of `u`. -/
theorem rowsC_add_mulW (h : ∀ p ∈ u.parts, v < p.mulW) : rowsC (u+v)+2 = rowsC u+rowsC v := by
  obtain ⟨m1,h1⟩ := digits_of u
  obtain ⟨m2,h2⟩ := digits_of v
  let n := max m1 m2
  obtain ⟨m3,hm⟩ : ∃ m, (u+v).ord < ceilingAt (stage εF m) := ⟨_,below_root epsilon_jump (u+v).ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨ds,f,d⟩ := h2 (max n m3) ((le_max_right m1 m2).trans (le_max_left _ _))
  have pl : ∀ p ∈ u.parts, p.ord < ceilingAt (stage εF (max n m3)) := fun p q =>
    (le_ord.mp (((le_head q).trans (headP_le u)).trans (le_add_right' _ _))).trans_lt (hm.trans_le ((ceiling_strict epsilon_jump).monotone (le_max_right _ _)))
  obtain ⟨S,b,k⟩ := front_ex (parts_is u).2 (parts_is u).1 _ pl
  obtain ⟨es,f',_,q⟩ := k v ds f d h
  obtain ⟨e0,f0,_,q0⟩ := k 0 [] (by rw [ord_zero]; exact .nil _) (by simp [NonemptyDigits]) fun p q => ((parts_is u).2 p q).mulW.pos
  rw [parts_sum] at f' f0
  rw [add_zero] at f0
  rw [rowsC_fits f',rowsC_fits f0,rowsC_fits f,q,q0]
  have : ∀ Y : Pat, (Above.stack S Y).length = S.length+Y.length := fun Y => by simp [Above.stack,RawFrozenSuffixCopy.Lift]
  rw [this,this]; simp only [sumRows,List.length_nil]; omega

/-- **The number of rows of a sum** if no part of `u` is smaller than the first part of `v`. -/
theorem rowsC_add (h : ∀ p ∈ u.parts, v.leadP ≤ p) : rowsC (u+v)+2 = rowsC u+rowsC v :=
  rowsC_add_mulW fun p m => lead_mulW_mono ((parts_is u).2 p m) (h p m)
/-- All sums: `keepC u v` is what `v` leaves of `u`. -/
theorem rowsC_add_all (u v : CNam) : rowsC (u+v)+2 = rowsC (keepC u v)+rowsC v := by
  rw [← keepC_add]
  refine rowsC_add fun p m => ?_
  rw [keepC,parts_of_sum ((parts_is u).filter' _)] at m
  simpa using (List.mem_filter.mp m).2

theorem rowsC_sum (h : IsParts l) : rowsC l.sum = 2+(l.map fun p => rowsC p-2).sum := by
  induction l with
  | nil => rw [List.sum_nil,rowsC_zero]; rfl
  | cons p l ih =>
    have hp := h.head
    have a := rowsC_add_mulW (u:=p) (v:=l.sum) fun q m => by
      rw [parts_indec hp,List.mem_singleton] at m
      subst m
      exact sum_lt hp.mulW fun r m => (h.below r (List.mem_cons_of_mem _ m)).trans_lt hp.lt_mulW
    have := ih h.tail
    have := rowsC_two p
    rw [List.sum_cons,List.map_cons,List.sum_cons]; omega
/-- **The parts add up.** -/
theorem rowsC_parts (u : CNam) : rowsC u = 2+(u.parts.map fun p => rowsC p-2).sum := by
  conv_lhs => rw [← parts_sum u]
  exact rowsC_sum (parts_is u)

theorem rowsC_keep (u v : CNam) : rowsC (keepC u v) ≤ rowsC u := by
  rw [rowsC_parts u,keepC,rowsC_sum ((parts_is u).filter' _)]
  exact Nat.add_le_add_left (List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist) fun _ _ => Nat.zero_le _) _
theorem rowsC_add_le (u v : CNam) : rowsC (u+v)+2 ≤ rowsC u+rowsC v := by
  rw [rowsC_add_all]; exact Nat.add_le_add_right (rowsC_keep u v) _

theorem rowsC_one : rowsC (1:CNam) = 3 := by
  have e : HasRankRaw stem (1:CNam).ord := by
    rw [ord_one,← zero_add (1:O)]
    exact .succ (by decide) (.zero (by decide))
  have a := rowsC_prefix (A:=stem) (u:=1) ?_ e
  · exact a
  · refine ⟨by decide,1,_,.refl _,stem_in 1,fun q => ?_⟩
    have r := (rootAt epsilon_jump 1).2
    rw [← q] at r
    have h0 : (1:O) ≤ ceilingAt (stage εF 0) := by
      have := (rootAt epsilon_jump 0)
      obtain ⟨y,ly,ry⟩ := reach_rank (reach_pre this.1 (stem_in 0) (by decide)) this.2
      rw [ord_one] at e
      rwa [hasRankRaw_unique e ry]
    have l : ceilingAt (stage εF 0) < ceilingAt (stage εF 1) := ceiling_strict epsilon_jump (Nat.zero_lt_one)
    rw [← hasRankRaw_unique e r,ord_one] at l
    exact absurd l (not_lt.mpr h0)
theorem rowsC_succ (u : CNam) : rowsC (u+1) = rowsC u+1 := by
  have := rowsC_add_mulW (u:=u) (v:=1) fun p m => ((zero_add (1:CNam) ▸ next_le (l:=((parts_is u).2 p m).pos)) : (1:CNam) ≤ p).trans_lt ((parts_is u).2 p m).lt_mulW
  rw [rowsC_one] at this; omega
theorem rowsC_nsmul (h : Indec p) (k : ℕ) : rowsC (k • p) = 2+k*(rowsC p-2) := by
  have e : k • p = (List.replicate k p).sum := by rw [List.sum_replicate]
  rw [e,rowsC_sum ⟨List.pairwise_replicate.mpr (.inr le_rfl),fun q m => (List.eq_of_mem_replicate m) ▸ h⟩,List.map_replicate,List.sum_replicate]; rfl
theorem rowsC_nat (k : ℕ) : rowsC (k • 1) = k+2 := by rw [rowsC_nsmul indec_one,rowsC_one]; omega

/-! ## Times ω -/

theorem pointer_tape (hp : Indec p) : ∃ i D, Reaches (family epsStep i) (omegaPointer D) ∧ HasRankRaw (omegaPointer D) p.mulW.ord ∧ (omegaPointer D).length = rowsC p+1 := by
  have g := epsilon_jump
  obtain ⟨m,hm⟩ : ∃ m, p.ord < ceilingAt (stage εF m) := ⟨_,below_root g p.ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨e,ep⟩ := indec_pow.mp hp
  have cb := ceiling_block (support g m)
  obtain ⟨X,hX,dX⟩ := carries cb (ep ▸ hm)
  have re : Reaches (family epsStep m) (stem++initial X) := (stem_root epsStep _).trans (dX.reaches cb)
  rw [initial_omega] at re
  have b := Body.ofBlock hX
  have l : 0 < (Above.leaf++X).length := by simp [Above.leaf]
  refine ⟨m,_,re,by rw [ord_mulW,ep]; exact omega_pointer_rank l b.valid b.stable b.isolated b.rank,?_⟩
  have E : Early (base++(Above.leaf++X)) := ⟨by simp [base],m,_,re,List.prefix_append _ _,fun q => by
    have := congrArg List.length q; simp [omegaPointer] at this⟩
  rw [rowsC_prefix E (ep ▸ b.rank)]; simp [omegaPointer]; omega

/-- **A rank `p·ω`, `p` a power of ω, has exactly one tape in the chain cones.** -/
theorem mulW_unique (hp : Indec p) (wP : Reaches (family epsStep i) P) (rP : HasRankRaw P p.mulW.ord) (wQ : Reaches (family epsStep j) Q) (rQ : HasRankRaw Q p.mulW.ord) : P = Q := by
  obtain ⟨m,D,w,r,_⟩ := pointer_tape hp
  have c : Raw.case (omegaPointer D) = .limit := case_node _ 3 _
  have last : (omegaPointer D).getLast? = some (nodeRow 3 ((base++D).length+1)) := by rw [omegaPointer,List.getLast?_concat]
  have one : ∀ {j Q}, Reaches (family epsStep j) Q → HasRankRaw Q p.mulW.ord → Q = omegaPointer D := fun {j Q} wQ rQ => by
    obtain ⟨c',t,s⟩ := stopT_spec ⟨_,rQ⟩ rQ
    obtain ⟨k,a,b⟩ := cone_two ⟨m,w⟩ ⟨j,wQ.trans t⟩
    have e := stop_unique (rootAt epsilon_jump k).1 a b (by rw [c]; decide) c' r s
    rw [← e] at t
    exact pointer_only wQ t rQ r last
  rw [one wP rP,one wQ rQ]

/-- **`rowsC (u·ω) = rowsC p + 1`**, `p` the first part of `u`. -/
theorem rowsC_mulW (h : u ≠ 0) : rowsC u.mulW = rowsC u.leadP+1 := by
  rw [mulW_lead h]
  have hp := headP_indec h
  obtain ⟨m,D,w,r,l⟩ := pointer_tape hp
  obtain ⟨j,v⟩ := (leastT_early u.leadP.mulW).cone
  rw [← l,← mulW_unique hp v (leastT_rank _) w r]; rfl
theorem rowsC_lead (u : CNam) : rowsC u.leadP ≤ rowsC u := by
  by_cases h : u = 0
  · rw [h,headP_zero]
  · rw [rowsC_parts u,parts_cons h,List.map_cons,List.sum_cons]; omega
theorem rowsC_powW : ∀ k, rowsC (powW k) = k+3
  | 0 => rowsC_one
  | k+1 => by rw [powW,rowsC_mulW (indec_powW k).1,(indec_powW k).2,rowsC_powW k]

/-! ## The sequence and the norm -/

theorem fs_low_add (h : u.kindC = .limit) (n : ℕ) : rowsC u+2^(n+1) ≤ rowsC (fs u n)+2 := by
  obtain ⟨z,a,b,_,d⟩ := rowsC_fs h
  obtain ⟨c,-,-⟩ := fs_high h n
  have := d n
  obtain ⟨e,he⟩ : ∃ e, (limC u h).length = z+(e+1) := ⟨(limC u h).length-z-1,by omega⟩
  rw [he] at this c
  rw [Nat.add_sub_cancel_left,Nat.mul_succ] at this
  have q : 1*e ≤ 2^(n+1)*e := Nat.mul_le_mul_right _ Nat.one_le_two_pow
  omega
/-- **The sequence never has fewer rows than the name.** -/
theorem fs_ge (h : u.kindC = .limit) (n : ℕ) : rowsC u ≤ rowsC (fs u n) := by
  have := fs_low_add h n
  have : 2^1 ≤ 2^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem norm_le_add (h : u.kindC = .limit) (l : v < u) (k : rowsC v+2 ≤ rowsC u+2^(n+1)) : v ≤ fs u n :=
  (rowsC_max h n).2 ⟨l,by have := fs_low_add h n; omega⟩
/-- **The condition on the norm**: `v < u` and `rowsC v ≤ 2^(n+1)+2` give `v ≤ u[n]`. For every `u`. -/
theorem norm_le (l : v < u) (k : rowsC v ≤ 2^(n+1)+2) : v ≤ fs u n := by
  cases c : u.kindC with
  | zero => obtain rfl := zero_iff.mp c; exact absurd l (not_lt.mpr (zero_le' _))
  | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [fs_succ]; exact lt_succ.mp l
  | limit => exact (rowsC_max c n).2 ⟨l,k.trans (fs_low c n)⟩
/-- **No larger number does it for all `u` and `v`**; `u = ω`, `v = 2^(n+1)+1`. -/
theorem norm_sharp (n b : ℕ) : (∀ u v : CNam, v < u → rowsC v ≤ b → v ≤ fs u n) ↔ b ≤ 2^(n+1)+2 := by
  refine ⟨fun H => ?_,fun h u v l k => norm_le l (k.trans h)⟩
  by_contra! c
  have := H (1:CNam).mulW ((2^(n+1)+1) • 1) (lt_mulW.mpr ⟨2^(n+1)+2,?_⟩) (by rw [rowsC_nat]; omega)
  · rw [fs_omega,le_ord,ord_nsmul,ord_nsmul,ord_one,one_mul,one_mul,Nat.cast_le] at this; omega
  · rw [lt_ord,ord_nsmul,ord_nsmul,ord_one,one_mul,one_mul,Nat.cast_lt]; omega

theorem down_norm (l : v ≤ u) (k : rowsC v ≤ 2^(n+1)+2) : Down n u v := down_of (fun _ a _ => norm_le a k) l
theorem down_norm_next (l : v < u) (k : rowsC v ≤ 2^(n+1)+1) : Down n u (v+1) := down_norm (next_le l) (by rw [rowsC_succ]; omega)

/-! ## The largest name with a number of rows -/

/-- **The largest of all names with at most `k` rows**: the rank of the first `k` rows of any chain root with at least `k` rows. -/
theorem rowsC_top (two : 2 ≤ k) (hk : k ≤ (family epsStep i).length) (r : HasRankRaw ((family epsStep i).take k) u.ord) : IsGreatest {v | rowsC v ≤ k} u := by
  have w : Reaches (family epsStep i) ((family epsStep i).take k) := reach_pre (rootAt epsilon_jump i).1 (List.take_prefix _ _) (by rw [List.length_take]; omega)
  refine ⟨(rowsC_least w r).trans (by rw [List.length_take]; omega),fun v h => ?_⟩
  obtain ⟨m,hm⟩ : ∃ m, v.ord < ceilingAt (stage εF m) := ⟨_,below_root epsilon_jump v.ord_spec (Nat.lt_succ_self _)⟩
  refine le_ord.mpr (early_max (v:=v) (.refl (family epsStep (max m i))) (rootAt epsilon_jump _).2 ((List.take_prefix _ _).trans (ordered (le_max_right m i))) r
    (hm.trans_le ((ceiling_strict epsilon_jump).monotone (le_max_left _ _))) ?_)
  rw [List.length_take,Nat.min_eq_left hk]; exact h

/-! ## The sequence by the norm alone -/

/-- **`u[n]` is the largest name below `u` with at most `z-1+2^(n+1)·(m-z)` rows**, for two numbers `3 ≤ z < m` that depend on `u` only; `rowsC u ≤ m`. -/
theorem fs_by_norm (h : u.kindC = .limit) : ∃ z m, 3 ≤ z ∧ z < m ∧ rowsC u ≤ m ∧ ∀ n, IsGreatest {v | v < u ∧ rowsC v+1 ≤ z+2^(n+1)*(m-z)} (fs u n) := by
  obtain ⟨z,a,b,_,d⟩ := rowsC_fs h
  refine ⟨z,_,a,b,(fs_high h 0).1,fun n => ?_⟩
  have := rowsC_max h n
  rw [← d n]
  simpa only [Nat.add_le_add_iff_right] using this
/-- From `u[n]` to `u[n+1]` the number of rows above `z-1` doubles. -/
theorem fs_double (h : u.kindC = .limit) : ∃ z, 3 ≤ z ∧ ∀ n, rowsC (fs u (n+1))+z = 2*rowsC (fs u n)+1 := by
  obtain ⟨z,a,b,_,d⟩ := rowsC_fs h
  refine ⟨z,a,fun n => ?_⟩
  have p := d n
  have q := d (n+1)
  rw [pow_succ 2 (n+1),Nat.mul_comm _ 2,Nat.mul_assoc] at q
  omega

/-- **No shift**: `ω[n]` is not the largest name below `ω` with at most `n+c` rows, whatever `c` is. -/
theorem no_shift (c : ℕ) : ¬ ∀ n, IsGreatest {v : CNam | v < (1:CNam).mulW ∧ rowsC v ≤ n+c} (fs (1:CNam).mulW n) := fun H => by
  have h := (H c).1.2
  rw [fs_omega,rowsC_nat] at h
  have := Nat.lt_two_pow_self (n:=c)
  rw [pow_succ] at h; omega

theorem kind_omW : omW.kindC = .limit := by
  rw [kindC_spec,ord_omW]; exact isSuccLimit_opow_left isSuccLimit_omega0 omega0_pos.ne'
theorem rowsC_omW : rowsC omW = 5 := by
  have le : rowsC omW ≤ 5 := rowsC_least (wwT_reach 0) (by rw [ord_omW]; exact wwT_rank)
  by_contra ne
  -- the first four rows of every root have rank ω
  obtain ⟨m,hm⟩ : ∃ m, omW.ord < ceilingAt (stage εF m) := ⟨_,below_root epsilon_jump omW.ord_spec (Nat.lt_succ_self _)⟩
  have pre : stem++chainN 1 <+: family epsStep m :=
    List.IsPrefix.trans (l₂:=stem++factorRows) (by decide) ⟨largeRows (lifted epsStep m) (slot factorRows),by rw [List.append_assoc]; rfl⟩
  have := early_max (v:=omW) (.refl (family epsStep m)) (rootAt epsilon_jump m).2 pre (chain_rank 1) hm (by
    have : (stem++chainN 1).length = 4 := rfl
    omega)
  rw [ord_omW,Nat.cast_one,opow_one] at this
  exact absurd ((opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0) (not_lt.mpr (by rwa [opow_one]))
/-- **Two tapes with the least number of rows**: for `ω^ω` the tape `leastT`, on which rule 5 applies, and the limit tape `wwT`; both have 5 rows. -/
theorem omW_two : leastT omW = stem++factorRows.take 2 ∧ wwT ≠ leastT omW ∧ wwT.length = rowsC omW ∧ (leastT omW).length = rowsC omW := by
  have pre : stem++factorRows.take 2 <+: family epsStep 0 :=
    List.IsPrefix.trans (l₂:=stem++factorRows) (by decide) ⟨largeRows (lifted epsStep 0) (slot factorRows),by rw [List.append_assoc]; rfl⟩
  have w : Reaches (family epsStep 0) (stem++factorRows.take 2) := reach_pre (rootAt epsilon_jump 0).1 pre (by decide)
  have h := (rootAt epsilon_jump 0).1.reached w
  have e : rawStep (stem++factorRows.take 2) 0 = some wwT := by decide
  obtain ⟨y,r⟩ := h.ranked
  obtain ⟨z,l,s⟩ := reach_rank (.call ⟨_,e⟩) r
  obtain rfl := hasRankRaw_unique s wwT_rank
  have : y = (ω:O)^(ω:O) := le_antisymm (le_of_not_gt fun l => absurd ((h.strict_iff e r s).mp l) (by decide)) l
  subst this
  have E : Early (stem++factorRows.take 2) := ⟨by decide,0,_,.refl _,pre,fun q => by
    have b : (stem++factorRows.take 2).length < (family epsStep 0).length := by
      have p : stem++factorRows <+: family epsStep 0 := ⟨largeRows (lifted epsStep 0) (slot factorRows),by rw [List.append_assoc]; rfl⟩
      exact lt_of_lt_of_le (by decide) p.length_le
    rw [q] at b; exact lt_irrefl _ b⟩
  have u := leastT_unique (u:=omW) E (by rw [ord_omW]; exact r)
  exact ⟨u.symm,by rw [← u]; decide,rowsC_omW.symm,rfl⟩

/-- **The number of rows of `u` does not determine that of `u[n]`**: `ω²` and `ω^ω`, both with 5 rows. -/
theorem not_by_norm (n : ℕ) : rowsC (powW 2) = rowsC omW ∧ rowsC (fs (powW 2) n) = 2^(n+2)+2 ∧ rowsC (fs omW n) = 2^(n+1)+3 ∧ rowsC (fs omW n) < rowsC (fs (powW 2) n) := by
  have a : rowsC (fs (powW 2) n) = 2^(n+2)+2 := by rw [fs_powW 1,rowsC_nsmul (indec_powW 1),rowsC_powW]; rw [pow_succ 2 (n+1)]; omega
  have b : rowsC (fs omW n) = 2^(n+1)+3 := by rw [fs_omW,rowsC_powW]
  have c : 2^1 ≤ 2^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨by rw [rowsC_powW,rowsC_omW],a,b,?_⟩
  rw [a,b,pow_succ 2 (n+1)]; omega
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.rowsC_mulW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.rowsC_parts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.norm_sharp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_by_norm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.not_by_norm

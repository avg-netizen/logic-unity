import LogicUnity.CrossRepo.RoadCrossRootOpsFund

/-!
# CROSS-ROOT: the sequence of sums and of multiples of ω

* **`fs_add`**: `(u+v)[n] = u + v[n]` for a limit `v`, if no part of `u` is smaller than the first part of `v`. `fs_add_mulW`: the same under `v < p·ω` for all parts `p` of `u`.
* **`fs_add_all`**: for every `u`, `(u+v)[n] = keepC u v + v[n]`, where `keepC u v` is the sum of the parts of `u` that `v` does not absorb. `fs_add_le`: always `(u+v)[n] ≤ u + v[n]`.
  `fs_last`: the last part gives the sequence.
* **`fs_mulW`**: `(u·ω)[n] = p·2^(n+1)`, with `p` the first part of `u`. **`fs_mulW_iff`**: this is `u·2^(n+1)` exactly for `u = 0` and the powers of ω.
* `front_ex`: for a list of parts there is one fixed tape that, put before the digit tape of any small enough `y`, gives the digit tape of the sum.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
variable {N A B C D P Q U X Y : Pat} {x y a b : O} {n m i j k : ℕ} {ds : Digits}

theorem sumRows_count (X : Pat) (ds : Digits) : sumRows (countIn X ds) = Above.stack (Above.leaf++X) (sumRows ds) := by
  have one : reps (Above.leaf++X) 1 = Above.leaf++X := by rw [reps_next]; exact stack_nil _
  rcases ds with _|⟨⟨Y,k⟩,t⟩
  · rw [countIn,sumRows_one,one]; exact (stack_empty _).symm
  · rw [countIn]
    split
    · next e =>
      subst e
      rw [sumRows,sumRows,← stack_assoc]
      congr 1
      induction k with
      | zero => rw [one]; exact (stack_empty _).symm
      | succ k ih => rw [reps_next (Above.leaf++X) (k+1),ih,stack_assoc,← reps_next]; exact ih ▸ rfl
    · rw [sumRows,one]

namespace CNam
variable {u v w p : CNam} {l : List CNam}

/-- **A front for sums.** The tape of `l.sum + y`, for all `y` below each part times ω, is one fixed tape followed by the tape of `y`. -/
theorem front_ex (hl : ∀ p ∈ l, Indec p) (hs : l.Pairwise (fun a b => b ≤ a)) (n : ℕ) (hn : ∀ p ∈ l, p.ord < ceilingAt (stage εF n)) :
    ∃ S, Body S l.sum.ord ∧ ∀ (v : CNam) (ds : Digits), Fits (ceilingRows epsStep n) ds v.ord → NonemptyDigits ds → (∀ p ∈ l, v < p.mulW) →
      ∃ es, Fits (ceilingRows epsStep n) es (l.sum+v).ord ∧ NonemptyDigits es ∧ sumRows es = Above.stack S (sumRows ds) := by
  induction l with
  | nil =>
    refine ⟨[],by rw [List.sum_nil,ord_zero]; exact .empty,fun v ds f d _ => ⟨ds,?_,d,(stack_nil _).symm⟩⟩
    rwa [List.sum_nil,zero_add]
  | cons p l ih =>
    obtain ⟨hp,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨S,b,h⟩ := ih (fun q m => hl q (List.mem_cons_of_mem _ m)) hs (fun q m => hn q (List.mem_cons_of_mem _ m))
    have ip := hl p List.mem_cons_self
    obtain ⟨e,ep⟩ := indec_pow.mp ip
    have cb := ceiling_block (support epsilon_jump n)
    obtain ⟨X,hX,dX⟩ := carries cb (ep ▸ hn p List.mem_cons_self)
    refine ⟨Above.stack (Above.leaf++X) S,?_,fun v ds f d k => ?_⟩
    · rw [List.sum_cons,ord_add,ep]; exact (Body.ofBlock hX).sum b
    obtain ⟨es,f',d',q⟩ := h v ds f d fun q m => k q (List.mem_cons_of_mem _ m)
    have lt : l.sum+v < p.mulW := ip.mulW.add_lt (sum_lt ip.mulW fun q m => (hp q m).trans_lt ip.lt_mulW) (k p List.mem_cons_self)
    refine ⟨countIn X es,?_,nonempty_count X d',by rw [sumRows_count,q,stack_assoc]⟩
    rw [List.sum_cons,add_assoc,ord_add,ep]
    exact f'.count d' cb hX dX (by rw [← ep,← ord_mulW]; exact lt)

/-- **The sequence of a sum**: if `v < p·ω` for each part `p` of `u`, then `(u+v)[n] = u + v[n]`. -/
theorem fs_add_mulW (hv : v.kindC = .limit) (h : ∀ p ∈ u.parts, v < p.mulW) (n : ℕ) : fs (u+v) n = u + fs v n := by
  have g := epsilon_jump
  obtain ⟨m,hm⟩ : ∃ m, (u+v).ord < ceilingAt (stage εF m) := ⟨_,below_root g (u+v).ord_spec (Nat.lt_succ_self _)⟩
  have vle : v ≤ u+v := le_add_left' _ _
  obtain ⟨ds,f,d⟩ := digits_positive (ceiling_block (support g m)) ((le_ord.mp vle).trans_lt hm)
  have pl : ∀ p ∈ u.parts, p.ord < ceilingAt (stage εF m) := fun p q =>
    (le_ord.mp (((le_head q).trans (headP_le u)).trans (le_add_right' _ _))).trans_lt hm
  obtain ⟨S,b,k⟩ := front_ex (parts_is u).2 (parts_is u).1 m pl
  obtain ⟨es,f',_,q⟩ := k v ds f d h
  rw [parts_sum] at b f'
  have r1 := Walk.Fits.tape_reach g f'
  rw [q,stack_eq] at r1
  have rv := Walk.Fits.tape_reach g f
  have hv' := (v.kindC_spec _).mp hv
  obtain ⟨i,t⟩ := limAt_tie f.body.rank hv'
  obtain ⟨Z,e,w,vz,iz⟩ := Joint.lift_reach_sum b.valid b.stable t.path f.body.valid f.body.isolated
  rw [e] at t
  have rz : Reaches (family epsStep m) (inflate (base++S) Z) := r1.trans w
  have ne : Z ≠ [] := fun z => by
    have c := t.tag; rw [z] at c; exact absurd c (by decide)
  obtain ⟨A,ea⟩ := lim_call t.tag t.rank n
  obtain ⟨Y,ey,ec,iy⟩ := lift_call b.valid b.stable vz iz ea
  subst ey
  have ra := fs_any ⟨m,rv.trans t.path⟩ t.tag t.rank ea
  have rb := fs_any (u:=u+v) ⟨m,rz⟩ ((same_case_above b.valid vz iz ne).trans t.tag)
    (by rw [ord_add]; exact add_isolated b.valid b.stable vz iz b.rank t.rank) ec
  apply ord_inj
  rw [ord_add]
  exact hasRankRaw_unique rb (add_isolated b.valid b.stable (raw_call_valid vz ea) iy b.rank ra)

/-- Below `leadP · ω`. -/
theorem lt_lead_mulW (v : CNam) (h : v ≠ 0) : v < v.leadP.mulW := by
  rw [lt_ord,ord_mulW,ord_head h,← opow_add_one,← Order.succ_eq_add_one]
  exact lt_opow_succ_log_self one_lt_omega0 _

theorem lead_mulW_mono (hp : Indec p) (h : v.leadP ≤ p) : v < p.mulW := by
  by_cases z : v = 0
  · subst z; exact hp.mulW.pos
  · refine (lt_lead_mulW v z).trans_le ?_
    rw [le_ord,ord_mulW,ord_mulW]; exact mul_le_mul_left (le_ord.mp h) _

/-- **The sequence of a sum**: if no part of `u` is smaller than the first part of `v`, then `(u+v)[n] = u + v[n]`. -/
theorem fs_add (hv : v.kindC = .limit) (h : ∀ p ∈ u.parts, v.leadP ≤ p) (n : ℕ) : fs (u+v) n = u + fs v n :=
  fs_add_mulW hv (fun p m => lead_mulW_mono ((parts_is u).2 p m) (h p m)) n

/-- The part of `u` that is not absorbed by `v`. -/
def keepC (u v : CNam) : CNam := (u.parts.filter fun p => decide (v.leadP ≤ p)).sum

theorem IsParts.filter' (f : CNam → Bool) (h : IsParts l) : IsParts (l.filter f) := ⟨h.1.sublist List.filter_sublist,fun p m => h.2 p (List.mem_of_mem_filter m)⟩

theorem absorb (hp : Indec p) (h : p < v.leadP) : p+v = v := by
  have z : v ≠ 0 := fun e => by rw [e,headP_zero] at h; exact absurd h (not_lt.mpr (zero_le' _))
  have k := add_sub_of_le (headP_le v)
  rw [← k,← add_assoc,(indec_iff.mp (headP_indec z)).2 p h]

theorem keep_sum : ∀ {l : List CNam}, IsParts l → (l.filter fun p => decide (v.leadP ≤ p)).sum+v = l.sum+v
  | [], _ => rfl
  | p::l, h => by
    by_cases c : v.leadP ≤ p
    · rw [List.filter_cons_of_pos (by simpa using c),List.sum_cons,List.sum_cons,add_assoc,add_assoc,keep_sum h.tail]
    · have all : ∀ q ∈ p::l, ¬ v.leadP ≤ q := fun q m k => c (k.trans (h.below q m))
      rw [List.filter_eq_nil_iff.mpr (fun q m => by simpa using all q m),List.sum_nil,zero_add]
      have : ∀ {l : List CNam}, (∀ q ∈ l, Indec q ∧ ¬ v.leadP ≤ q) → l.sum+v = v := by
        intro l
        induction l with
        | nil => intro _; rw [List.sum_nil,zero_add]
        | cons q l ih =>
          intro k
          rw [List.sum_cons,add_assoc,ih fun r m => k r (List.mem_cons_of_mem _ m)]
          exact absorb (k q List.mem_cons_self).1 (not_le.mp (k q List.mem_cons_self).2)
      exact (this fun q m => ⟨h.2 q m,all q m⟩).symm

theorem keepC_add (u v : CNam) : keepC u v+v = u+v := by rw [keepC,keep_sum (parts_is u),parts_sum]

/-- **All sums**: `(u+v)[n] = u' + v[n]`, where `u'` is the part of `u` not absorbed by `v`. -/
theorem fs_add_all (hv : v.kindC = .limit) (n : ℕ) : fs (u+v) n = keepC u v + fs v n := by
  rw [← keepC_add]
  refine fs_add hv (fun p m => ?_) n
  rw [keepC,parts_of_sum ((parts_is u).filter' _)] at m
  simpa using (List.mem_filter.mp m).2

theorem keepC_le (u v : CNam) : ∃ r, u = keepC u v+r := by
  refine ⟨(u.parts.filter fun p => !decide (v.leadP ≤ p)).sum,?_⟩
  have : ∀ {l : List CNam}, IsParts l → l.sum = (l.filter fun p => decide (v.leadP ≤ p)).sum+(l.filter fun p => !decide (v.leadP ≤ p)).sum := by
    intro l
    induction l with
    | nil => intro _; rw [List.filter_nil,List.filter_nil,List.sum_nil,add_zero]
    | cons p l ih =>
      intro h
      by_cases c : v.leadP ≤ p
      · rw [List.filter_cons_of_pos (by simpa using c),List.filter_cons_of_neg (by simpa using c),List.sum_cons,List.sum_cons,add_assoc,← ih h.tail]
      · have all : ∀ q ∈ p::l, ¬ v.leadP ≤ q := fun q m k => c (k.trans (h.below q m))
        rw [List.filter_eq_nil_iff.mpr (fun q m => by simpa using all q m),List.sum_nil,zero_add,
          List.filter_eq_self.mpr (fun q m => by simpa using all q m)]
  exact (parts_sum u).symm.trans (this (parts_is u))

/-- One inequality always holds. -/
theorem fs_add_le (hv : v.kindC = .limit) (n : ℕ) : fs (u+v) n ≤ u + fs v n := by
  obtain ⟨r,e⟩ := keepC_le u v
  rw [fs_add_all hv]
  nth_rw 2 [e]
  rw [add_assoc]
  exact add_le_iff.mpr (le_add_left' _ _)

/-- Every limit: the last part gives the sequence. -/
theorem fs_last (h : IsParts (l++[p])) (hp : p.kindC = .limit) (n : ℕ) : fs (l++[p]).sum n = l.sum + fs p n := by
  have hl : IsParts l := ⟨(List.pairwise_append.mp h.1).1,fun q m => h.2 q (List.mem_append_left _ m)⟩
  rw [List.sum_append,List.sum_singleton]
  refine fs_add hp (fun q m => ?_) n
  rw [parts_of_sum hl] at m
  exact (headP_le p).trans ((List.pairwise_append.mp h.1).2.2 q m p (List.mem_singleton.mpr rfl))

/-! ## Multiples of ω -/

theorem initial_omega (X : Pat) : stem++initial X = omegaPointer (Above.leaf++X) := by
  simp only [initial,omegaPointer,slot,← List.append_assoc]; rfl

/-- **The sequence of `p·ω`** for a power `p` of ω: `(p·ω)[n] = p·2^(n+1)`. -/
theorem fs_mulW_indec (hp : Indec p) (n : ℕ) : fs p.mulW n = 2^(n+1) • p := by
  have g := epsilon_jump
  obtain ⟨m,hm⟩ : ∃ m, p.ord < ceilingAt (stage εF m) := ⟨_,below_root g p.ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨e,ep⟩ := indec_pow.mp hp
  have cb := ceiling_block (support g m)
  obtain ⟨X,hX,dX⟩ := carries cb (ep ▸ hm)
  have re : Reaches (family epsStep m) (stem++initial X) := (stem_root epsStep _).trans (dX.reaches cb)
  rw [initial_omega] at re
  have b := Body.ofBlock hX
  have l : 0 < (Above.leaf++X).length := by simp [Above.leaf]
  have c : Raw.case (omegaPointer (Above.leaf++X)) = .limit := case_node _ 3 _
  have r := omega_pointer_rank l b.valid b.stable b.isolated b.rank
  have ea : rawStep (omegaPointer (Above.leaf++X)) n = some (base++RawTransientClosure.copies 3 (Above.leaf++X) (2^(n+1))) := by
    simp only [rawStep,c]; exact omega_children l b.valid n
  have ra := fs_any (u:=p.mulW) ⟨m,re⟩ c (by rw [ord_mulW,ep]; exact r) ea
  apply ord_inj
  rw [ord_nsmul,ep]
  exact hasRankRaw_unique ra (repeated_isolated b.valid b.stable b.isolated b.rank _).2.2

theorem mulW_lead (h : u ≠ 0) : u.mulW = u.leadP.mulW := by
  refine le_antisymm (le_of_not_gt fun l => ?_) (by rw [le_ord,ord_mulW,ord_mulW]; exact mul_le_mul_left (le_ord.mp (headP_le u)) _)
  obtain ⟨n,k⟩ := CNam.lt_mulW.mp l
  refine absurd k (not_lt.mpr (le_of_lt ?_))
  clear k l
  have ip := (headP_indec h).mulW
  induction n with
  | zero => rw [zero_nsmul]; exact ip.pos
  | succ n ih => rw [succ_nsmul]; exact ip.add_lt ih (lt_lead_mulW u h)

/-- **`(u·ω)[n] = p·2^(n+1)`**, where `p` is the first part of `u`. Also for `u = 0`. -/
theorem fs_mulW (u : CNam) (n : ℕ) : fs u.mulW n = 2^(n+1) • u.leadP := by
  by_cases h : u = 0
  · subst h
    have : (0:CNam).mulW = 0 := ord_inj (by rw [ord_mulW,ord_zero,zero_mul])
    rw [this,fs_zero,headP_zero,nsmul_zero]
  · rw [mulW_lead h,fs_mulW_indec (headP_indec h)]

/-- `(u·ω)[n] = u·2^(n+1)` holds exactly for `u = 0` and the powers of ω. -/
theorem fs_mulW_iff : (fs u.mulW n = 2^(n+1) • u) ↔ u = 0 ∨ Indec u := by
  rw [fs_mulW]
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun z => ⟨z,?_⟩
    by_contra ne
    have lt := lt_of_le_of_ne (headP_le u) ne
    have pw : 0 < 2^(n+1) := Nat.two_pow_pos _
    generalize 2^(n+1) = k at h pw
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pw.ne'
    rw [succ_nsmul,succ_nsmul] at h
    have m : k • u.leadP ≤ k • u := by rw [le_ord,ord_nsmul,ord_nsmul]; exact mul_le_mul_left (le_ord.mp (headP_le u)) _
    exact absurd h (((add_lt_iff.mpr lt).trans_le (add_mono m le_rfl)).ne)
  · rintro (rfl|h)
    · rw [headP_zero]
    · rw [h.2]
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_add_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_mulW_iff

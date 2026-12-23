import LogicUnity.CrossRepo.RoadCrossRootOpsNsum
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLt

/-!
# Hardy functions at natural sums

* **`fs_indec`**: the entries of the sequence of a power `r` of ω are powers of ω, unless `r = q·ω`. `fs_twice`: `r[n] ⊕ r[n] ≤ r[n+1]`.
* **`down_nsum`**: if the descent from a power `p` of ω passes `a` and `b` with index `j`, it passes `a ⊕ b` with index `j+1`.
* `rows_hardy`: `rowsC u + n ≤ H_u(n) + 2`.
* **`step_hardy`**: `H_(a[k] ⊕ b)(k) ≤ H_(a ⊕ b)(k)` for every limit `a`, every `b` and every `k`; equality exactly if the last part of `a` is at most every part of `b`.
* **`left_first`**: `H_(b+a) ≤ H_b ∘ H_a ≤ H_(a ⊕ b)`; at every argument both are equalities if no part of `b` is below the first part of `a`, and both are strict otherwise.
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

variable {u v w a b c p q r x y s : CNam} {i j k m n : ℕ} {l l' : List CNam}
namespace CNam

/-! ## Splitting a name at a part -/

/-- The sum of the parts that are at least `r`. -/
def hiP (r c : CNam) : CNam := (c.parts.filter fun q => decide (r ≤ q)).sum
/-- The sum of the parts below `r`. -/
def loP (r c : CNam) : CNam := (c.parts.filter fun q => decide (q < r)).sum
theorem hiP_parts (r c : CNam) : (hiP r c).parts = c.parts.filter fun q => decide (r ≤ q) := parts_of_sum ((parts_is c).filter' _)
theorem loP_parts (r c : CNam) : (loP r c).parts = c.parts.filter fun q => decide (q < r) := parts_of_sum ((parts_is c).filter' _)
theorem split_list : ∀ {l : List CNam}, IsParts l → (l.filter fun q => decide (r ≤ q))++(l.filter fun q => decide (q < r)) = l := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons p l ih =>
    intro h
    by_cases g : r ≤ p
    · rw [List.filter_cons_of_pos (by simpa using g),List.filter_cons_of_neg (by simpa using g),List.cons_append,ih h.tail]
    · have g := not_le.mp g
      have all : ∀ q ∈ p::l, q < r := fun q m => (h.below q m).trans_lt g
      rw [List.filter_eq_nil_iff.mpr fun q m => by simpa using all q m,List.nil_append,List.filter_eq_self.mpr fun q m => by simpa using all q m]
theorem hi_lo (r c : CNam) : hiP r c+loP r c = c := by rw [hiP,loP,← List.sum_append,split_list (parts_is c),parts_sum]
theorem loP_lt (h : Indec r) (c : CNam) : loP r c < r := sum_lt h fun q m => by simpa using (List.mem_filter.mp m).2
theorem hiP_ge (r c : CNam) : ∀ q ∈ (hiP r c).parts, r ≤ q := fun q m => by rw [hiP_parts] at m; simpa using (List.mem_filter.mp m).2
theorem cnt_hi (r c q : CNam) : (hiP r c).multP q = if r ≤ q then c.multP q else 0 := by
  rw [multP,hiP_parts]
  split_ifs with h
  · exact List.count_filter (by simpa using h)
  · exact List.count_eq_zero.mpr fun m => h (by simpa using (List.mem_filter.mp m).2)
theorem cnt_lo (r c q : CNam) : (loP r c).multP q = if q < r then c.multP q else 0 := by
  rw [multP,loP_parts]
  split_ifs with h
  · exact List.count_filter (by simpa using h)
  · exact List.count_eq_zero.mpr fun m => h (by simpa using (List.mem_filter.mp m).2)
theorem lo_nsum (r a b : CNam) : loP r (nsum a b) = nsum (loP r a) (loP r b) := cnt_ext fun q => by
  rw [cnt_nsum,cnt_lo,cnt_lo,cnt_lo,cnt_nsum]; split_ifs <;> rfl

/-- A sum in which the parts of `v` lie below `r` and those of `u` do not. -/
theorem is_append (hu : ∀ q ∈ u.parts, r ≤ q) (hv : ∀ q ∈ v.parts, q ≤ r) : IsParts (u.parts++v.parts) := by
  refine ⟨List.pairwise_append.mpr ⟨(parts_is u).1,(parts_is v).1,fun x m y k => (hv y k).trans (hu x m)⟩,fun q m => ?_⟩
  rcases List.mem_append.mp m with m|m
  exacts [(parts_is u).2 q m,(parts_is v).2 q m]
theorem parts_add (hu : ∀ q ∈ u.parts, r ≤ q) (hv : ∀ q ∈ v.parts, q ≤ r) : (u+v).parts = u.parts++v.parts := by
  have := parts_of_sum (is_append hu hv)
  rwa [List.sum_append,parts_sum,parts_sum] at this
theorem cnt_add (hu : ∀ q ∈ u.parts, r ≤ q) (hv : ∀ q ∈ v.parts, q ≤ r) (x : CNam) : (u+v).multP x = u.multP x+v.multP x := by
  rw [multP,parts_add hu hv,List.count_append]; rfl
theorem part_le (m : q ∈ a.parts) : q ≤ a := (le_head m).trans (headP_le a)
theorem part_lt (h : a < r) : ∀ q ∈ a.parts, q ≤ r := fun _ m => (part_le m).trans h.le
theorem nsum_lt (h : Indec p) (ha : a < p) (hb : b < p) : nsum a b < p := by
  refine sum_lt h fun q m => ?_
  rcases List.mem_append.mp ((merge_perm _ _).mem_iff.mp m) with m|m
  exacts [(part_le m).trans_lt ha,(part_le m).trans_lt hb]
theorem lead_of_ge (h : ∀ q ∈ u.parts, r ≤ q) (l : v ≤ r) : ∀ q ∈ u.parts, v.leadP ≤ q := fun q m => (headP_le v).trans (l.trans (h q m))

/-! ## The sequence at powers of ω -/

theorem rowsC_three (h : u ≠ 0) : 3 ≤ rowsC u := by
  by_contra g
  have e : rowsC u ≤ 2 := by omega
  obtain ⟨t,ht⟩ := stem_in 0
  have b2 : base.length = 2 := rfl
  have two : 2 ≤ (family epsStep 0).length := by rw [← ht,List.length_append,show stem = base++Above.leaf from rfl,List.length_append]; omega
  have r0 : HasRankRaw ((family epsStep 0).take 2) (0:CNam).ord := by
    rw [← ht,show stem = base++Above.leaf from rfl,List.append_assoc,← b2,List.take_left,ord_zero]
    exact .zero rfl
  exact h (le_antisymm ((rowsC_top le_rfl two r0).2 e) (zero_le' _))

theorem indec_gap (hq : Indec q) (hr : Indec r) (h : q < r) : q.mulW ≤ r := by
  obtain ⟨e,he⟩ := indec_pow.mp hq
  obtain ⟨f,hf⟩ := indec_pow.mp hr
  rw [lt_ord,he,hf] at h
  have := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mp h
  rw [le_ord,ord_mulW,he,hf,← opow_succ]
  exact opow_le_opow_right omega0_pos (Order.succ_le_of_lt this)

theorem fs_ne (h : u.kindC = .limit) (n : ℕ) : fs u n ≠ 0 := by
  intro e
  have := fs_low h n
  rw [e,rowsC_zero] at this
  have : 0 < 2^(n+1) := by positivity
  omega

/-- **The entries of the sequence of a power `r` of ω are powers of ω**, unless `r = q·ω` with a power `q`. -/
theorem fs_indec (hr : Indec r) (c : r.kindC = .limit) (h : ∀ q, Indec q → r ≠ q.mulW) (n : ℕ) : Indec (fs r n) := by
  have ne := fs_ne c n
  have hq := headP_indec ne
  by_contra g
  have w0 : fs r n-(fs r n).leadP ≠ 0 := by
    intro z
    refine g ⟨ne,?_⟩
    rw [← parts_length,parts_cons ne,z,parts_zero] at g
    exact absurd rfl g
  have lt : (fs r n).leadP < r := (headP_le _).trans_lt (fs_lt (limit_iff.mp c).1 n)
  have gap : (fs r n).leadP.mulW < r := (indec_gap hq hr lt).lt_of_ne fun e => h _ hq e.symm
  have rows : rowsC (fs r n).leadP.mulW ≤ rowsC (fs r n) := by
    rw [rowsC_mulW hq.1,hq.2]
    have a := rowsC_parts (fs r n)
    rw [parts_cons ne,List.map_cons,List.sum_cons] at a
    have b := rowsC_parts (fs r n-(fs r n).leadP)
    have := rowsC_three w0
    have := rowsC_two (fs r n).leadP
    omega
  exact absurd ((rowsC_max c n).2 ⟨gap,rows⟩) (not_le.mpr (lt_lead_mulW _ ne))

theorem cnt_nsmul (hq : Indec q) (k : ℕ) (x : CNam) : (k • q).multP x = if x = q then k else 0 := by
  have i : IsParts (List.replicate k q) := ⟨List.pairwise_replicate.mpr (.inr le_rfl),fun x m => by rwa [List.eq_of_mem_replicate m]⟩
  have := parts_of_sum i
  rw [List.sum_replicate] at this
  rw [multP,this,List.count_replicate]
  by_cases h : x = q
  · simp [h]
  · have : ¬ q = x := fun e => h e.symm
    simp [h,this]

/-- **Two copies of an entry are at most the next entry**, at a power of ω. -/
theorem fs_twice (hr : Indec r) (c : r.kindC = .limit) (n : ℕ) : nsum (fs r n) (fs r n) ≤ fs r (n+1) := by
  by_cases h : ∃ q, Indec q ∧ r = q.mulW
  · obtain ⟨q,hq,rfl⟩ := h
    refine le_of_eq (cnt_ext fun x => ?_)
    rw [cnt_nsum,fs_mulW_indec hq,fs_mulW_indec hq,cnt_nsmul hq,cnt_nsmul hq]
    split_ifs
    · rw [pow_succ 2 (n+1)]; omega
    · rfl
  · push Not at h
    have l := fs_strict c (Nat.lt_succ_self n)
    exact (nsum_lt (fs_indec hr c h (n+1)) l l).le

/-! ## The descent and the natural sum -/

/-- The descent with index `k` jumps over nothing that it passes. -/
theorem Down.above (d : Down k u v) (l : v < w) (h : w ≤ u) : v ≤ fs w k := by
  induction d using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (l.trans_le h) (lt_irrefl _)
  | head s t ih =>
    rename_i a c
    obtain ⟨ne,rfl⟩ := s
    by_cases g : w ≤ fs a k
    · exact ih g
    have g := not_le.mp g
    rcases h.eq_or_lt with rfl|h
    · exact Down.le t
    · exact (Down.le t).trans (bachmann g h k)

/-- **Two names that the descent from a power `p` of ω passes with index `j`: with index `j+1` it passes their natural sum.** -/
theorem down_nsum (hp : Indec p) (ha : a < p) (hb : b < p) (da : Down j p a) (db : Down j p b) : Down (j+1) p (nsum a b) := by
  refine down_of (fun y l ly => ?_) (nsum_lt hp ha hb).le
  cases c : y.kindC with
  | zero => rw [zero_iff.mp c] at l; exact absurd l (zero_le' _).not_gt
  | succ => obtain ⟨z,rfl⟩ := succ_iff.mp c; rw [fs_succ]; exact lt_succ.mp l
  | limit =>
    by_contra g
    have g := not_le.mp g
    have ny : y ≠ 0 := (limit_iff.mp c).1
    obtain ⟨m,r,e⟩ : ∃ m r, y.parts = m++[r] := by
      rcases List.eq_nil_or_concat y.parts with e|⟨m,r,e⟩
      · exact absurd (parts_inj.mp (e.trans parts_zero.symm)) ny
      · exact ⟨m,r,by simpa using e⟩
    have ip : IsParts (m++[r]) := e ▸ parts_is y
    have hr : Indec r := ip.2 r (by simp)
    have im : IsParts m := ⟨(List.pairwise_append.mp ip.1).1,fun q h => ip.2 q (List.mem_append_left _ h)⟩
    have gm : ∀ q ∈ m.sum.parts, r ≤ q := fun q h => by
      rw [parts_of_sum im] at h
      exact (List.pairwise_append.mp ip.1).2.2 q h r (by simp)
    have ey : y = m.sum+r := by rw [← parts_sum y,e,List.sum_append,List.sum_singleton]
    have cr : r.kindC = .limit := by rw [ey,kind_add _ hr.1] at c; exact c
    have fy : ∀ n, fs y n = m.sum+fs r n := fun n => by rw [ey]; have := fs_last ip cr n; rwa [List.sum_append,List.sum_singleton] at this
    -- the last piece of the natural sum
    obtain ⟨t,ht⟩ : ∃ t, nsum a b = m.sum+t := ⟨nsum a b-m.sum,(add_sub_of_le ((le_add_right' _ _).trans ((fy (j+1)).symm.le.trans g.le))).symm⟩
    rw [ht,fy,add_lt_iff] at g
    rw [ht,ey,add_lt_iff] at l
    have tt : loP r (nsum a b) = t := cnt_ext fun q => by
      rw [cnt_lo,ht,cnt_add gm (part_lt l)]
      split_ifs with h
      · rw [show m.sum.multP q = 0 from List.count_eq_zero.mpr fun i => absurd h (not_lt.mpr (gm q i)),zero_add]
      · exact (List.count_eq_zero.mpr fun i => h ((part_le i).trans_lt l)).symm
    rw [lo_nsum] at tt
    have big : ∀ {a}, a < p → Down j p a → loP r a ≤ fs r j := by
      intro a ha da
      by_contra g
      have g := not_le.mp g
      have e := hi_lo r a
      have la := loP_lt hr a
      have l1 : a < hiP r a+r := by nth_rw 1 [← e]; exact add_lt_iff.mpr la
      have rp : r ≤ p := (by rw [ey]; exact le_add_left' _ _ : r ≤ y).trans ly
      have l2 : hiP r a+r ≤ p := by
        rcases rp.eq_or_lt with rfl|rp
        · rw [(indec_iff.mp hr).2 _ ((by nth_rw 2 [← e]; exact le_add_right' _ _ : hiP r a ≤ a).trans_lt ha)]
        · exact (hp.add_lt ((by nth_rw 2 [← e]; exact le_add_right' _ _ : hiP r a ≤ a).trans_lt ha) rp).le
      have := da.above l1 l2
      rw [fs_add cr (lead_of_ge (hiP_ge r a) le_rfl)] at this
      nth_rw 1 [← e] at this
      exact absurd (add_lt_iff.mpr g) (not_lt.mpr this)
    have := nsum_mono (big ha da) (big hb db)
    rw [tt] at this
    exact absurd (this.trans (fs_twice hr cr j)) (not_le.mpr g)

/-! ## One step and the Hardy function -/

/-- **The value of a Hardy function is at least the number of rows**: `rowsC u + n ≤ H_u(n) + 2`. -/
theorem rows_hardy (u : CNam) (n : ℕ) : rowsC u+n ≤ hardy u n+2 := by
  induction u using WellFoundedLT.induction generalizing n with
  | ind u ih =>
    cases c : u.kindC with
    | zero => rw [zero_iff.mp c,hardy_zero,rowsC_zero]; omega
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; have := ih w (lt_succ.mpr le_rfl) (n+1); rw [hardy_succ,rowsC_succ]; omega
    | limit => have := ih _ (fs_lt (limit_iff.mp c).1 n) n; have := fs_ge c n; rw [hardy_limit c]; omega

/-- **The descent from `p` with index `H_v(k) - 1` passes `v`**, for all `v ≤ p` and all `k`. -/
theorem down_hardy (l : v ≤ p) (k : ℕ) : Down (hardy v k-1) p v := by
  refine down_norm l ?_
  have a := rows_hardy v k
  have : hardy v k-1+1 < 2^(hardy v k-1+1) := Nat.lt_two_pow_self
  omega

theorem one_part (hp : Indec p) (hv : v < p) (nz : v ≠ 0) (k : ℕ) :
    hardy (nsum (fs p k) v) k < hardy p (hardy v k) := by
  have a := rows_hardy v k
  have b := rowsC_three nz
  have d1 : Down (hardy v k-1) p (fs p k) := step_up hp.1 (by omega)
  have d := down_nsum hp (fs_lt hp.1 k) hv d1 (down_hardy hv.le k)
  rw [show hardy v k-1+1 = hardy v k by omega] at d
  exact (hardy_strict _ (by omega)).trans_le (hardy_down d)

theorem last_part (c : a.kindC = .limit) : ∃ u p, Indec p ∧ p.kindC = .limit ∧ (∀ q ∈ u.parts, p ≤ q) ∧ a = u+p ∧ a.parts = u.parts++[p] ∧ ∀ n, fs a n = u+fs p n := by
  obtain ⟨m,r,e⟩ : ∃ m r, a.parts = m++[r] := by
    rcases List.eq_nil_or_concat a.parts with e|⟨m,r,e⟩
    · exact absurd (parts_inj.mp (e.trans parts_zero.symm)) (limit_iff.mp c).1
    · exact ⟨m,r,by simpa using e⟩
  have ip : IsParts (m++[r]) := e ▸ parts_is a
  have im : IsParts m := ⟨(List.pairwise_append.mp ip.1).1,fun q h => ip.2 q (List.mem_append_left _ h)⟩
  have ey : a = m.sum+r := by rw [← parts_sum a,e,List.sum_append,List.sum_singleton]
  have hr : Indec r := ip.2 r (by simp)
  have cr : r.kindC = .limit := by rw [ey,kind_add _ hr.1] at c; exact c
  refine ⟨m.sum,r,hr,cr,fun q h => ?_,ey,by rw [e,parts_of_sum im],fun n => ?_⟩
  · rw [parts_of_sum im] at h; exact (List.pairwise_append.mp ip.1).2.2 q h r (by simp)
  · nth_rw 1 [ey]; have := fs_last ip cr n; rwa [List.sum_append,List.sum_singleton] at this

/-- **A limit step in one summand never raises the Hardy value of the natural sum**; it keeps it exactly if the last part of `a` is at most every part of `b`. -/
theorem step_hardy (c : a.kindC = .limit) (b : CNam) (k : ℕ) :
    hardy (nsum (fs a k) b) k ≤ hardy (nsum a b) k ∧
    (hardy (nsum (fs a k) b) k = hardy (nsum a b) k ↔ ∀ p ∈ a.parts, (∀ q ∈ a.parts, p ≤ q) → ∀ q ∈ b.parts, p ≤ q) := by
  obtain ⟨u,p,hp,cp,gu,ea,pa,fa⟩ := last_part c
  have g0 : ∀ q ∈ (nsum u (hiP p b)).parts, p ≤ q := fun q m => by
    rcases List.mem_append.mp ((parts_nsum _ _ ▸ merge_perm _ _).mem_iff.mp m) with m|m
    exacts [gu q m,hiP_ge p b q m]
  have hv := loP_lt hp b
  have hs := nsum_lt hp (fs_lt hp.1 k) hv
  have e1 : nsum a b = nsum u (hiP p b)+(p+loP p b) := cnt_ext fun q => by
    have x1 : ∀ q ∈ (p+loP p b).parts, q ≤ p := fun q m => by
      rw [parts_add (r:=p) (fun q m => by rw [parts_indec hp,List.mem_singleton] at m; exact m.symm.le) (part_lt hv)] at m
      rcases List.mem_append.mp m with m|m
      · rw [parts_indec hp,List.mem_singleton] at m; exact m.le
      · exact part_lt hv q m
    rw [cnt_add g0 x1,cnt_add (r:=p) (fun q m => by rw [parts_indec hp,List.mem_singleton] at m; exact m.symm.le) (part_lt hv),cnt_nsum,cnt_nsum,ea,
      cnt_add gu (fun q m => by rw [parts_indec hp,List.mem_singleton] at m; exact m.le),cnt_hi,cnt_lo]
    rcases le_or_gt p q with h|h
    · rw [if_pos h,if_neg (not_lt.mpr h)]; omega
    · rw [if_neg (not_le.mpr h),if_pos h]; omega
  have e2 : nsum (fs a k) b = nsum u (hiP p b)+nsum (fs p k) (loP p b) := cnt_ext fun q => by
    rw [cnt_add g0 (part_lt hs),cnt_nsum,cnt_nsum,cnt_nsum,fa,cnt_add gu (part_lt (fs_lt hp.1 k)),cnt_hi,cnt_lo]
    rcases le_or_gt p q with h|h
    · rw [if_pos h,if_neg (not_lt.mpr h)]; omega
    · rw [if_neg (not_le.mpr h),if_pos h]; omega
  have h1 : hardy (nsum a b) k = hardy (nsum u (hiP p b)) (hardy p (hardy (loP p b) k)) := by
    rw [e1,hardy_add,hardy_add]
    · intro q m; rw [parts_indec hp,List.mem_singleton] at m; rw [m]; exact (headP_le _).trans hv.le
    · intro q m
      have : (p+loP p b).leadP ≤ p := by
        by_cases z : loP p b = 0
        · rw [z,add_zero]; exact headP_le p
        · have ne : p+loP p b ≠ 0 := fun e => hp.1 (le_antisymm (e ▸ le_add_right' _ _) (zero_le' _))
          have := parts_cons ne
          rw [parts_add (r:=p) (fun q m => by rw [parts_indec hp,List.mem_singleton] at m; exact m.symm.le) (part_lt hv),parts_indec hp,List.singleton_append] at this
          exact (List.cons.inj this).1.symm.le
      exact this.trans (g0 q m)
  have h2 : hardy (nsum (fs a k) b) k = hardy (nsum u (hiP p b)) (hardy (nsum (fs p k) (loP p b)) k) := by
    rw [e2,hardy_add (lead_of_ge g0 hs.le)]
  have cond : (∀ p ∈ a.parts, (∀ q ∈ a.parts, p ≤ q) → ∀ q ∈ b.parts, p ≤ q) ↔ loP p b = 0 := by
    have pm : p ∈ a.parts := by rw [pa]; simp
    constructor
    · intro h
      have := h p pm fun q m => by
        rw [pa] at m
        rcases List.mem_append.mp m with m|m
        · exact gu q m
        · rw [List.mem_singleton.mp m]
      refine parts_inj.mp ?_
      rw [parts_zero,loP_parts,List.filter_eq_nil_iff]
      exact fun q m => by simpa using this q m
    · intro z p' m' small q m
      refine (small p pm).trans ?_
      by_contra g
      have : q ∈ (loP p b).parts := by rw [loP_parts]; exact List.mem_filter.mpr ⟨m,by simpa using not_le.mp g⟩
      rw [z,parts_zero] at this; cases this
  rw [h1,h2,cond]
  by_cases z : loP p b = 0
  · rw [z,nsum_zero,hardy_zero,hardy_limit cp]; exact ⟨le_rfl,by simp⟩
  · have := hardy_strict (nsum u (hiP p b)) (one_part hp hv z k)
    exact ⟨this.le,by simp [z,this.ne]⟩

theorem nsum_one (a : CNam) : nsum a 1 = a+1 := by
  refine cnt_ext fun q => ?_
  have h1 : ∀ q ∈ a.parts, (1:CNam) ≤ q := fun q m => by rw [← zero_add 1]; exact next_le (Indec.pos ((parts_is a).2 q m))
  rw [cnt_nsum,cnt_add h1 fun q m => by rw [parts_indec indec_one,List.mem_singleton] at m; exact m.le]
theorem nsum_succ (a b : CNam) : nsum (a+1) b = nsum a b+1 := by rw [← nsum_one,← nsum_one,nsum_assoc,nsum_assoc,nsum_comm 1 b]
end CNam

namespace CNam
/-! ## Left first, on names -/

theorem parts_succ (a : CNam) : (a+1).parts = a.parts++[1] := by
  have := parts_add (r:=1) (u:=a) (v:=1) (fun q m => by rw [← zero_add 1]; exact next_le (Indec.pos ((parts_is a).2 q m)))
    fun q m => by rw [parts_indec indec_one,List.mem_singleton] at m; exact m.le
  rwa [parts_indec indec_one] at this

/-- **`H_b ∘ H_a` is at most the Hardy function of the natural sum**, at every argument. -/
theorem left_le (a b : CNam) (k : ℕ) : hardy b (hardy a k) ≤ hardy (nsum a b) k := by
  induction a using WellFoundedLT.induction generalizing k with
  | ind a ih =>
    cases c : a.kindC with
    | zero => rw [zero_iff.mp c,hardy_zero,zero_nsum]
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp c; rw [hardy_succ,nsum_succ,hardy_succ]; exact ih w (lt_succ.mpr le_rfl) _
    | limit => rw [hardy_limit c]; exact (ih _ (fs_lt (limit_iff.mp c).1 k) k).trans (step_hardy c b k).1

/-- Strictly smaller, if some part of `b` is below some part of `a`. -/
theorem left_lt (r : CNam) (hr : r ∈ a.parts) (hq : q ∈ b.parts) (l : q < r) (k : ℕ) : hardy b (hardy a k) < hardy (nsum a b) k := by
  induction a using WellFoundedLT.induction generalizing k with
  | ind a ih =>
    cases c : a.kindC with
    | zero => rw [zero_iff.mp c,parts_zero] at hr; cases hr
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rw [hardy_succ,nsum_succ,hardy_succ]
      rw [parts_succ] at hr
      rcases List.mem_append.mp hr with h|h
      · exact ih w (lt_succ.mpr le_rfl) h _
      · rw [List.mem_singleton.mp h] at l
        have : (1:CNam) ≤ q := by rw [← zero_add 1]; exact next_le (Indec.pos ((parts_is b).2 q hq))
        exact absurd l (not_lt.mpr this)
    | limit =>
      rw [hardy_limit c]
      obtain ⟨u,p,hp,cp,gu,ea,pa,fa⟩ := last_part c
      have s := step_hardy c b k
      by_cases h : hardy (nsum (fs a k) b) k = hardy (nsum a b) k
      · have pm : p ∈ a.parts := by rw [pa]; simp
        have small : ∀ q ∈ a.parts, p ≤ q := fun q m => by
          rw [pa] at m
          rcases List.mem_append.mp m with m|m
          · exact gu q m
          · rw [List.mem_singleton.mp m]
        have := s.2.mp h p pm small q hq
        rw [← h]
        refine ih _ (fs_lt (limit_iff.mp c).1 k) ?_ k
        rw [fa,parts_add gu (part_lt (fs_lt hp.1 k))]
        rw [pa] at hr
        rcases List.mem_append.mp hr with m|m
        · exact List.mem_append_left _ m
        · rw [List.mem_singleton.mp m] at l; exact absurd l (not_lt.mpr this)
      · exact (left_le (fs a k) b k).trans_lt (s.1.lt_of_ne h)

/-- **Three functions**: the run of the ordinal sum `b+a`, first `a` and then `b`, and the natural sum.
If no part of `b` is below the first part of `a`, all three agree at every argument; otherwise both inequalities are strict at every argument. -/
theorem left_first (a b : CNam) (k : ℕ) :
    ((∀ p ∈ b.parts, a.leadP ≤ p) → hardy (b+a) k = hardy b (hardy a k) ∧ hardy b (hardy a k) = hardy (nsum a b) k) ∧
    (¬ (∀ p ∈ b.parts, a.leadP ≤ p) → hardy (b+a) k < hardy b (hardy a k) ∧ hardy b (hardy a k) < hardy (nsum a b) k) := by
  constructor
  · intro h
    have e := hardy_add h k
    have le := add_le_nsum b a
    refine ⟨e,e.symm.trans ?_⟩
    congr 1
    refine cnt_ext fun q => ?_
    rw [cnt_nsum,cnt_add h fun q m => le_head m]; omega
  · intro h
    push Not at h
    obtain ⟨q,m,l⟩ := h
    have a0 : a ≠ 0 := by rintro rfl; rw [headP_zero] at l; exact absurd l (zero_le' _).not_gt
    refine ⟨?_,left_lt a.leadP (by rw [parts_cons a0]; exact List.mem_cons_self) m l k⟩
    rw [hardy_add_all]
    have e : keepC b a = hiP a.leadP b := rfl
    have z : loP a.leadP b ≠ 0 := fun z => by
      have : q ∈ (loP a.leadP b).parts := by rw [loP_parts]; exact List.mem_filter.mpr ⟨m,by simpa using l⟩
      rw [z,parts_zero] at this; cases this
    nth_rw 2 [← hi_lo a.leadP b]
    rw [e,hardy_add (lead_of_ge (hiP_ge _ b) (loP_lt (headP_indec a0) b).le)]
    refine hardy_strict _ ?_
    have := rows_hardy (loP a.leadP b) (hardy a k)
    have := rowsC_three z
    omega
end CNam

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

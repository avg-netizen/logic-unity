import LogicUnity.CrossRepo.RoadCrossRootUniqTall

/-!
# CROSS-ROOT: below `ε_(ω^ω)` the joint class is shorter at every rank `ε_f` except perhaps two

* **`prefix_save`**: the last digits of `f` are `ω^m` and `ω^n`, `n < m` finite: `d = n+1`.
* **`low_save`**: for every `f < ω^ω` other than `ω` and `ω^2` the joint class has a tape of rank `ε_f` shorter than every tape of the recursive class.
* **`last_save`**, **`last_chain`**: limits, by the end of the last exponent. **`tower_gap`**: no bound, by moved segments alone.
* **`tape8_joint`**, **`tape10_joint`**: the two tapes found by the search.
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
open RawBLPWellFormed RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)


open RawStableCopy (triv_of_predecessor)

variable {f : NONote} {c : List ONote} {g : ONote}

/-- The row that copies the rows `a..b-1`, when only the row `b` stands after them; `s` is not used by them. -/
def oddRow (s a b n : ℕ) : Row × ℕ := ([s,a,b,n+1,n+2],2)

theorem odd_copy {H B : Pat} {r₀ : Row × ℕ} {s : ℕ} (v : Valid (H++B++[r₀])) (hH : 2 ≤ H.length) (pos : 0 < B.length)
    (hs : s ≤ H.length) (o : ∀ r ∈ B, ∀ x ∈ r.1, x < s ∨ H.length+1 ≤ x) :
    copied (H++B++[r₀]++[oddRow s (H.length+1) ((H++B).length+1) (H++B++[r₀]).length]) =
      some (H++B++[r₀]++B.map (mapRow (sh (H.length+1) (B.length+1)))) := by
  refine copy_at hH pos (show 4 ≤ 5 by decide) rfl rfl ?_
  intro r m x hx
  have b := seg_bound v hH r m x hx
  have c := o r m x hx
  simp only [List.length_append] at b ⊢
  simp only [oddRow,apEntry,fromEnd,sh]
  simp only [List.length_cons,List.length_nil,List.getD_cons_succ,List.getD_cons_zero,List.headD_cons,Nat.reduceAdd,Nat.reduceSub]
  rw [if_neg (by omega)]
  by_cases h : x < s
  · rw [if_pos h,if_pos (by omega)]
  rw [if_neg h,if_neg (by omega),if_neg (by omega)]
  exact congrArg some (by omega)

/-- **Moving a segment over one row.** -/
theorem odd_joint {H B : Pat} {r₀ : Row × ℕ} {s : ℕ} {a : O} (hH : 2 ≤ H.length) (pos : 0 < B.length) (h3 : 3 ≤ s)
    (hs : s ≤ H.length) (o : ∀ r ∈ B, ∀ x ∈ r.1, x < s ∨ H.length+1 ≤ x) (stop : fromEnd r₀.1 3 ≤ H.length+1)
    (z : OrdZ (H++B++[r₀]++B.map (mapRow (sh (H.length+1) (B.length+1)))))
    (st : Stable (H++B++[r₀]++B.map (mapRow (sh (H.length+1) (B.length+1)))))
    (q : HasRankRaw (H++B++[r₀]++B.map (mapRow (sh (H.length+1) (B.length+1)))) a) :
    let P := H++B++[r₀]++[oddRow s (H.length+1) ((H++B).length+1) (H++B++[r₀]).length]
    OrdZ P ∧ Stable P ∧ HasRankRaw P a := by
  have v := z.toL.valid
  have w := valid_head v (by simp only [List.length_append]; omega)
  have cp := odd_copy w hH pos hs o
  have at' : RowAt ((H++B++[r₀]).length+1) (oddRow s (H.length+1) ((H++B).length+1) (H++B++[r₀]).length) := by
    refine ⟨?_,show 3 ≤ 5 by decide,rfl,rfl,.inl ⟨show 5 % 2 = 1 by decide,show 2*2+1 = 5 by decide⟩⟩
    simp [oddRow,Increasing,List.pairwise_cons]; omega
  have cs := high_case w (r:=oddRow s (H.length+1) ((H++B).length+1) (H++B++[r₀]).length) h3 (by rw [cp]; exact Option.some_ne_none _)
  have m := stable_M v st cp
  have s0 : Stable (H++B++[r₀]) := stable_prefix v st (List.prefix_append ..)
  refine ⟨.back z (RawBLPWellFormed.valid_snoc w at') (.inr (.inl ⟨cs,m⟩)),?_,.trans cs m q⟩
  intro tail r hr hu
  rcases List.mem_append.mp hr with k|k
  · rw [List.append_assoc]; exact s0 _ _ k hu
  · obtain rfl := List.mem_singleton.mp k
    refine triv_of_predecessor (show H.length+1 < (H++B).length+1 by simp only [List.length_append]; omega) ?_
    change fromEnd ((H++B++[r₀]++[_]++tail).getD ((H++B).length+1-1) ([],0)).1 3 ≤ H.length+1
    have e : (H++B++[r₀]++[oddRow s (H.length+1) ((H++B).length+1) (H++B++[r₀]).length]++tail).getD ((H++B).length+1-1) ([],0) = r₀ := by
      rw [Nat.add_sub_cancel,List.append_assoc,List.append_assoc]
      simp [List.getD_eq_getElem?_getD]
    rw [e]; exact stop

/-! ## Finite exponents -/

/-- The finite exponents as notations. -/
def finE : ℕ → ONote
  | 0 => .zero
  | k+1 => .oadd .zero k.succPNat .zero

/-- `k` limit rows over the same row. -/
def sibs (s a k : ℕ) : Pat := (List.range k).map fun i => limRow s (a+i)

theorem sibs_len (s a k : ℕ) : (sibs s a k).length = k := by simp [sibs]

theorem sibs_add (s a i j : ℕ) : sibs s a (i+j) = sibs s a i++sibs s (a+i) j := by
  simp only [sibs,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply,Nat.add_assoc]

theorem copies_sibs {s a : ℕ} (h : s < a) (ha : 4 ≤ a) : ∀ k, RawTransientClosure.copies a [limRow s a] k = sibs s a k
  | 0 => rfl
  | k+1 => by
    rw [RawTransientClosure.copies,copies_sibs h ha k,sibs_add]
    congr 1
    simp only [List.map_cons,List.map_nil,List.length_singleton,sibs,List.range_one]
    rw [limRow_shift ha]
    simp only [limRow,sh,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
    refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega

theorem fin_rows (n : ℕ) (U : Pat) : rowsD (finE n) (slot U) = BOGainMultiplication.stub (slot U)::sibs (slot U) (slot U+1) (n+1) := by
  cases n with
  | zero =>
    have hg : finE 0 ≠ omegaNote.1 := by intro q; cases q
    have p : slot U ≠ 0 := by rw [slot_eq]; omega
    rw [rowsD,if_neg hg]
    simp [finE,cutW,Product.placed,relabel,epsStep,sibs,BOGainMultiplication.stub,nodeRow,limRow,p]
  | succ k =>
    have h := finite_rows k.succPNat U
    have e : slot (U++[BOGainMultiplication.stub (slot U)]) = slot U+1 := by simp only [slot_eq,List.length_append,List.length_singleton]; omega
    rw [e,copies_sibs (by omega) (by rw [slot_eq]; omega),List.append_assoc] at h
    exact List.append_cancel_left h

theorem finE_cost (n : ℕ) : eC (finE n) = n+2 := by
  have := rowsD_len (finE n) (slot [])
  rw [fin_rows] at this
  simp [sibs_len] at this; omega

/-- **A last digit that begins an earlier digit.** The last two digits are `ω^m` and `ω^n`, `n < m`. -/
theorem prefix_save (h : Att (.low f)) {m n : ℕ} (hmn : n < m) (e : expoL f.1 = c++[finE m,finE n]) : Saves f (n+1) := by
  obtain ⟨U,hU,_,t⟩ := tapeS_cut h e
  obtain ⟨o,b,_,_⟩ := tapeS_good h
  obtain ⟨j,hj⟩ : ∃ j, slot U = j := ⟨_,rfl⟩
  have j7 : 7 ≤ j := by rw [← hj,slot_eq]; omega
  have hH : (stem++U).length+1 = j := by rw [← hj]; rfl
  obtain ⟨B,hB⟩ : ∃ B : Pat, B = rowsD (finE n) j := ⟨_,rfl⟩
  have lB : B.length = n+2 := by rw [hB,rowsD_len,finE_cost]
  have rB : B = BOGainMultiplication.stub j::sibs j (j+1) (n+1) := by rw [hB,← hj,fin_rows]
  have rm : rowsD (finE m) j = B++sibs j (j+1+(n+1)) (m-n) := by
    rw [← hj,fin_rows,hj,rB,show m+1 = (n+1)+(m-n) by omega,sibs_add]; rfl
  have t2 : tapeS (.low f) = U++rowsD (finE m) j++rowsD (finE n) (j+(m+2)) := by
    rw [t,rowsDs,rowsDs,rowsDs,hj]
    congr 2
    rw [slot_eq,List.length_append,rowsD_len,finE_cost]
    rw [slot_eq] at hj; omega
  have ent : ∀ r ∈ B, ∀ x ∈ r.1, x < 5 ∨ j ≤ x := by
    intro r mr x hx
    rw [rB] at mr
    rcases List.mem_cons.mp mr with rfl|mr
    · simp only [BOGainMultiplication.stub,List.mem_cons,List.not_mem_nil,or_false] at hx; omega
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp mr
      simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega
  have r := b.rank
  have st := b.root.stable
  have T : stem++tapeS (.low f) = (stem++U)++B++sibs j (j+1+(n+1)) (m-n)++B.map (mapRow (sh j (m+2))) := by
    rw [t2,rm,rowsD_shift _ (by omega),← hB]; simp only [List.append_assoc]
  have len := congrArg List.length T
  simp only [List.length_append,List.length_map,sibs_len,lB] at len hH
  rw [T] at o r st
  by_cases one : m = n+1
  · subst one
    rw [show n+1-n = 1 by omega] at o r st len
    change OrdZ (stem++U++B++[limRow j (j+1+(n+1)+0)]++_) at o
    change HasRankRaw (stem++U++B++[limRow j (j+1+(n+1)+0)]++_) _ at r
    change Stable (stem++U++B++[limRow j (j+1+(n+1)+0)]++_) at st
    have w : (stem++U).length+1 = j := by rw [List.length_append]; exact hH
    have x : n+1+2 = B.length+1 := by omega
    rw [x,← w] at o r st
    rw [← w] at ent
    obtain ⟨o',s',r'⟩ := odd_joint (H:=stem++U) (B:=B) (r₀:=limRow ((stem++U).length+1) ((stem++U).length+1+1+(n+1)+0)) (s:=5) (by omega) (by omega) (by decide) (by omega) ent
      (le_refl ((stem++U).length+1)) o st r
    refine .of h (by omega) o' s' r' ?_
    simp only [List.length_append,List.length_singleton] at len ⊢
    omega
  · have w : (stem++U).length+1 = j := by rw [List.length_append]; exact hH
    have im : B.map (mapRow (sh j (m+2))) = B.map (mapRow (moveAt 5 ((stem++U).length+1)
        ((stem++U)++B++sibs j (j+1+(n+1)) (m-n)).length (B.length+(sibs j (j+1+(n+1)) (m-n)).length))) := by
      rw [w,lB,sibs_len]
      apply List.map_congr_left
      intro r mr
      simp only [mapRow,Prod.mk.injEq,and_true]
      apply List.map_congr_left
      intro x hx
      have := ent r mr x hx
      unfold sh moveAt
      split_ifs <;> omega
    rw [im] at o r st
    obtain ⟨o',s',r',_⟩ := move_joint (H:=stem++U) (B:=B) (K:=sibs j (j+1+(n+1)) (m-n)) (s:=5) (by omega) (by omega) (by decide)
      (by omega) (by simp only [List.length_append,sibs_len]; omega) le_rfl (fun r mr x hx => by have := ent r mr x hx; omega) o st r
    refine .of h (by omega) o' s' r' ?_
    simp only [List.length_append,List.length_singleton,sibs_len] at len ⊢
    omega

/-! ## All `f < ω^ω` -/

theorem below_mem : ∀ {a : ONote} {b : O}, ONote.NFBelow a b → ∀ x ∈ expoL a, x.NF ∧ x.repr < b
  | .zero, _, _, x, m => by cases m
  | .oadd e n a, b, h, x, m => by
    rcases List.mem_append.mp m with m|m
    · obtain rfl := List.eq_of_mem_replicate m
      exact ⟨h.fst,h.lt⟩
    · obtain ⟨p,q⟩ := below_mem h.snd x m
      exact ⟨p,q.trans h.lt⟩

theorem expoL_sorted : ∀ {a : ONote}, a.NF → (expoL a).Pairwise fun x y => y.repr ≤ x.repr
  | .zero, _ => .nil
  | .oadd e n a, h => by
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),expoL_sorted h.snd,fun x m y k => ?_⟩
    obtain rfl := List.eq_of_mem_replicate m
    exact (below_mem h.snd' y k).2.le

theorem finE_repr : ∀ n, (finE n).repr = (n:O)
  | 0 => by simp [finE]
  | k+1 => by simp [finE,ONote.repr]

theorem fin_of {e : ONote} (h : e.NF) (l : e.repr < ω) : ∃ k, e = finE k := by
  obtain ⟨k,hk⟩ := lt_omega0.mp l
  haveI := h
  haveI : (finE k).NF := by
    cases k with
    | zero => exact .zero
    | succ k => exact @ONote.NF.oadd_zero _ _ .zero
  exact ⟨k,ONote.repr_inj.mp (by rw [hk,finE_repr])⟩

theorem low_mem (l : f.repr < (ω:O)^(ω:O)) : ∀ x ∈ expoL f.1, ∃ k, x = finE k := by
  intro x m
  have b : ONote.NFBelow f.1 ω := ONote.NF.below_of_lt' l f.2
  obtain ⟨p,q⟩ := below_mem b x m
  exact fin_of p q

theorem expoL_one {a e : ONote} (h : expoL a = [e]) : a = .oadd e 1 .zero := by
  cases a with
  | zero => cases h
  | oadd e' n a =>
    obtain ⟨k,hk⟩ : ∃ k, (n:ℕ) = k+1 := ⟨n.natPred,(PNat.natPred_add_one n).symm⟩
    rw [expoL,hk,List.replicate_succ,List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at h
    obtain ⟨rfl,p,q⟩ := h
    have k0 : k = 0 := by simpa using congrArg List.length p
    have n1 : n = 1 := PNat.eq (by rw [hk,k0]; rfl)
    cases a with
    | zero => rw [n1]
    | oadd e'' m a =>
      have := congrArg List.length q
      rw [expoL,List.length_append,List.length_replicate] at this
      have := m.pos; simp at *

theorem one_save (e : f.1 = .oadd .zero 1 .zero) : Saves f 1 := by
  have r : f.repr = ((1:ℕ):O) := by change f.1.repr = _; rw [e]; simp [ONote.repr]
  have h : Att (.low f) := .inl (by rw [r]; exact (natCast_lt_omega0 1).trans_le (left_le_opow _ omega0_pos))
  obtain ⟨⟨P,o,s,q,l,_⟩,_⟩ := eps_joint (n:=1) (m:=1) Nat.one_pos (by decide)
  refine .of h Nat.one_pos o s (by rw [r]; exact q) ?_
  rw [(tapeS_good h).2.2.1,e]
  change P.length+1 = 8; omega

theorem zero_save (e : f.1 = .zero) : Saves f 1 := by
  have r : f.repr = 0 := by change f.1.repr = _; rw [e]; rfl
  have h : Att (.low f) := .inl (by rw [r]; exact opow_pos _ omega0_pos)
  obtain ⟨o,q,l,_,_⟩ := seed_joint
  refine .of h Nat.one_pos o ?_ (by rw [r]; exact q) ?_
  · exact RankWidth.seed_stable
  rw [(tapeS_good h).2.2.1,e,l]; rfl

/-- **Below `ω^ω`**: at every `ε_f`, `f < ω^ω`, other than `ε_ω` and `ε_(ω^2)`, the joint class has a tape shorter than every tape of the recursive class. -/
theorem low_save (l : f.repr < (ω:O)^(ω:O)) (h1 : f.repr ≠ ω) (h2 : f.repr ≠ (ω:O)^(2:O)) : ∃ d, 0 < d ∧ Saves f d := by
  have h : Att (.low f) := .inl l
  have mem := low_mem l
  have so := expoL_sorted f.2
  rcases List.eq_nil_or_concat (expoL f.1) with e|⟨c,x,e⟩
  · have : f.1 = .zero := by
      cases k : f.1 with
      | zero => rfl
      | oadd a n b =>
        rw [k,expoL] at e
        have := congrArg List.length e
        have := n.pos
        simp at *
    exact ⟨1,Nat.one_pos,zero_save this⟩
  rw [List.concat_eq_append] at e
  obtain ⟨n,rfl⟩ := mem x (by rw [e]; simp)
  rcases List.eq_nil_or_concat c with rfl|⟨c,y,rfl⟩
  · have q := expoL_one e
    have r : f.repr = (ω:O)^(n:O) := by
      change f.1.repr = _
      rw [q]; simp [ONote.repr,finE_repr]
    match n with
    | 0 => exact ⟨1,Nat.one_pos,one_save q⟩
    | 1 => exact absurd (by rw [r]; simp) h1
    | 2 => exact absurd (by rw [r]; simp) h2
    | n+3 => exact ⟨1,Nat.one_pos,finite_save h (n:=(n+2).succPNat) (m:=2) le_rfl (by change 4 ≤ n+2+1+1; omega) e⟩
  · rw [List.concat_eq_append,List.append_assoc] at e
    obtain ⟨m,rfl⟩ := mem y (by rw [e]; simp)
    rw [e] at so
    have le : n ≤ m := by
      have := (List.pairwise_append.mp so).2.1
      have := (List.pairwise_cons.mp this).1 (finE n) (by simp)
      rw [finE_repr,finE_repr] at this
      exact_mod_cast this
    rcases le.eq_or_lt with rfl|lt
    · refine ⟨_,?_,digits_save h (k:=2) (m:=1) (g:=finE n) Nat.one_pos le_rfl e⟩
      rw [finE_cost]; omega
    · exact ⟨n+1,by omega,prefix_save h lt e⟩

/-! ## Limits, by the last exponent -/

/-- The last exponent is `ω`, or ends in a tower: one row fewer. -/
theorem last_save (h : Att (.low f)) (e : expoL f.1 = c++[g]) {i : ℕ} (hi : 0 < i) (l : LastTower i g) : Saves f 1 := by
  by_cases q : g = omegaNote.1
  · subst q; exact pair_save h (omega_tape h e)
  · obtain ⟨_,_,k⟩ := chain_tape h e q l
    exact pair_save h (k.two hi)

/-- The last exponent ends in a tower of height `q+k`: `k-1` rows fewer. -/
theorem last_chain (h : Att (.low f)) (e : expoL f.1 = c++[g]) {q k : ℕ} (hk : 2 ≤ k) (hq : k < q) (l : LastTower (q+k) g) : Saves f (k-1) := by
  have n : g ≠ omegaNote.1 := by
    rintro rfl
    obtain ⟨Y,s,_,_,_,x⟩ := l.ends
    have := congrArg List.length x
    rw [nN_cut,List.length_append,List.length_cons,chainRun_len] at this
    have two : nN omegaNote.1 = 2 := by decide
    omega
  obtain ⟨_,_,k'⟩ := chain_tape h e n l
  exact chain_save h hk hq k'

/-- **No bound**, by moved segments: at the towers the difference between the classes is as large as one likes. -/
theorem tower_gap (n : ℕ) : ∃ f d, n ≤ d ∧ Saves f d :=
  ⟨towF (2*n+5+2),n+1,by omega,(tower_joint (i:=2*n+5) (by omega)).2.2 (n+3) (n+2) (by omega) (by omega) (by omega)⟩

/-- The tape with 8 rows. -/
def tape8 : Pat := stem++[limRow 3 4,([3,4,5,6],1),limRow 5 6,([3,4,7,8],1)]++[moveRow 3 4 6 7 7]

/-- The tape with 10 rows. -/
def tape10 : Pat := stem++[limRow 3 4,([3,4,5,6],1),limRow 5 6,([3,4,7,8],1),limRow 7 8,limRow 7 9]++[moveRow 3 4 6 9 9]

/-- **The 8-row tape of the search** has rank `ε_(ω^ω)`; the class needs 9 rows. -/
theorem tape8_joint : OrdZ tape8 ∧ Stable tape8 ∧ HasRankRaw tape8 (ε_ ((ω:O)^(ω:O))) ∧ Valid tape8 ∧ ¬ TreeIn tape8 ∧ tape8.length = 8 ∧
    ∀ Q, TreeIn Q → HasRankRaw Q (ε_ ((ω:O)^(ω:O))) → 9 ≤ Q.length := by
  have e : (towF 3).repr = (ω:O)^(ω:O) := by rw [towF_succ,towF_succ,towF_succ,towF_zero,opow_zero,opow_one]
  obtain ⟨o,b,l,low⟩ := tapeS_good (towF_att 1)
  change ∀ Q, TreeIn Q → HasRankRaw Q (ε_ (towF 3).repr) → 9 ≤ Q.length at low
  have t : stem++tapeS (.low (towF 3)) = stem++[limRow 3 4,([3,4,5,6],1),limRow 5 6,([3,4,7,8],1)]++[limRow 7 8,limRow 8 9] := by decide +kernel
  have r := b.rank
  have st := b.root.stable
  change OrdZ (stem++tapeS (.low (towF 3))) at o
  change HasRankRaw (stem++tapeS (.low (towF 3))) (ε_ (towF 3).repr) at r
  change Stable (stem++tapeS (.low (towF 3))) at st
  rw [t] at o r st
  rw [e] at r low
  obtain ⟨o',s',r',v'⟩ := pair_joint (C:=stem++[limRow 3 4,([3,4,5,6],1),limRow 5 6,([3,4,7,8],1)]) (u:=7) ⟨_,rfl⟩ (by decide) (by decide) o st r
  exact ⟨o',s',r',v',fun k => absurd (low _ k r') (by decide),by decide,low⟩

/-- **The 10-row tape of the search** has rank `ε_(ω^(ω^ω))`; the class needs 11 rows. -/
theorem tape10_joint : OrdZ tape10 ∧ Stable tape10 ∧ HasRankRaw tape10 (ε_ ((ω:O)^((ω:O)^(ω:O)))) ∧ Valid tape10 ∧ ¬ TreeIn tape10 ∧ tape10.length = 10 ∧
    ∀ Q, TreeIn Q → HasRankRaw Q (ε_ ((ω:O)^((ω:O)^(ω:O)))) → 11 ≤ Q.length := by
  have e : (towF 4).repr = (ω:O)^((ω:O)^(ω:O)) := by rw [towF_succ,towF_succ,towF_succ,towF_succ,towF_zero,opow_zero,opow_one]
  obtain ⟨o,b,l,low⟩ := tapeS_good (towF_att 2)
  change ∀ Q, TreeIn Q → HasRankRaw Q (ε_ (towF 4).repr) → 11 ≤ Q.length at low
  have t : stem++tapeS (.low (towF 4)) =
      stem++[limRow 3 4,([3,4,5,6],1),limRow 5 6,([3,4,7,8],1),limRow 7 8,limRow 7 9]++[limRow 9 10,limRow 10 11] := by decide +kernel
  have r := b.rank
  have st := b.root.stable
  change OrdZ (stem++tapeS (.low (towF 4))) at o
  change HasRankRaw (stem++tapeS (.low (towF 4))) (ε_ (towF 4).repr) at r
  change Stable (stem++tapeS (.low (towF 4))) at st
  rw [t] at o r st
  rw [e] at r low
  obtain ⟨o',s',r',v'⟩ := pair_joint (C:=stem++[limRow 3 4,([3,4,5,6],1),limRow 5 6,([3,4,7,8],1),limRow 7 8,limRow 7 9]) (u:=9) ⟨_,rfl⟩
    (by decide) (by decide) o st r
  exact ⟨o',s',r',v',fun k => absurd (low _ k r') (by decide),by decide,low⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.prefix_save
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.low_save
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.last_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tower_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tape8_joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tape10_joint

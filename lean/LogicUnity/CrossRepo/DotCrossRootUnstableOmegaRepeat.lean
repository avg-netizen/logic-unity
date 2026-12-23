import LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawReplicaSweep LogicUnity.Lanes.AstraA6.BlockAmplification
open RoadCrossRoot.Joint RoadCrossRoot.Walk RoadCrossRoot.Calc
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaGain
open scoped Ordinal
private abbrev O := Ordinal.{0}

def rep (D : Pat) (n : ℕ) := base++RawTransientClosure.copies 3 D n

theorem rep_zero (D : Pat) : rep D 0=base := rfl

theorem rep_step (D : Pat) (n : ℕ) : rep D (n+1)=inflate (rep D n) D := by
  have e : (rep D n).length-2=D.length*n := by simp [rep,RawTransientClosure.copies_len,base]
  simp only [rep,RawTransientClosure.copies,inflate,Lift,List.append_assoc] at e ⊢
  rw [e]

theorem rep_one (D : Pat) : rep D 1=base++D := by rw [rep_step,rep_zero,inflate_base]

theorem rep_valid {D : Pat} (v : Valid (base++D)) : ∀ n,Valid (rep D n)
  | 0 => by rw [rep_zero];exact valid_iff_syntax.mpr (by decide)
  | n+1 => rep_step D n ▸ inflate_valid (rep_valid v n) v

theorem canonical_rep {D X : Pat} (v : Valid (base++D)) (iso : Isolated D)
    (eq : canonical (base++D)=base++X) :
    ∀ n,canonical (rep D n)=rep X n
  | 0 => canonical_base
  | n+1 => by
    rw [rep_step D n,rep_step X n]
    obtain ⟨Y,e,i,c⟩ := canonical_inflate (rep_valid v n) v iso
    have r : X=Y := List.append_cancel_left (eq.symm.trans e)
    rw [r,c,canonical_rep v iso eq n,r]

noncomputable def seq (a b : Option O) (c : O) : ℕ→O
  | 0 => 0
  | n+1 => eval (seq a b c n) (c*(n:O)) a b

theorem canonical_rep_rank {D : Pat} (v : Valid (base++D)) (iso : Isolated D)
    {c : O} (h : HasRankRaw (canonical (base++D)) c) (n : ℕ) :
    HasRankRaw (canonical (rep D n)) (c*(n:O)) := by
  obtain ⟨X,eq,ix,p⟩ := canonical_inflate (valid_iff_syntax.mpr (by decide) : Valid base) v iso
  have vX : Valid (base++X) := eq ▸ completes_valid (canonical_path _) v
  have sX : Stable (base++X) := eq ▸ canonical_stable v
  rw [canonical_rep v iso eq n]
  exact (repeated_isolated vX sX ix (eq ▸ h) n).2.2

theorem rep_rank {D : Pat} (v : Valid (base++D)) (iso : Isolated D)
    {a b : Option O} (h : Gain D a b) {c : O}
    (hc : b.isSome=true→HasRankRaw (canonical (base++D)) c) :
    ∀ n,HasRankRaw (rep D n) (seq a b c n)
  | 0 => by rw [rep_zero,seq];exact .zero (by decide)
  | n+1 => by
    rw [rep_step D n,seq]
    exact h.sound (rep_valid v n) v iso (fun _=>rep_rank v iso h hc n)
      (fun p=>canonical_rep_rank v iso (hc p) n)

theorem omega_expand {D : Pat} (v : Valid (base++D)) (pos : 0<D.length) (n : ℕ) :
    E (omegaPointer D) (n+1)=some (rep D (2^(n+1))) := by
  have bd : ∀ r∈D,∀ x∈r.1,x≤3+D.length :=
    valid_suffix_bounds v rfl (show base.length+1=3 by decide)
  simpa only [omegaPointer,rep,RawTransientClosure.layout_copies 3 D pos bd] using
    (E_suffix (U:=base) (B:=D) (h:=3) rfl le_rfl pos bd _ (n+1))

theorem omega_gain_rank {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length)
    {a b : Option O} (h : Gain D a b) {c : O}
    (hc : b.isSome=true→HasRankRaw (canonical (base++D)) c) :
    HasRankRaw (omegaPointer D) (⨆ n,seq a b c (2^(n+1))) :=
  .lim _ _ (case_node D 3 _) (omega_expand v pos) (fun n=>rep_rank v iso h hc _)

theorem two_ranked {D : Pat} (v : Valid (base++D)) (pos : 0<D.length)
    (r : Ranked (omegaPointer D)) : Ranked (inflate (base++D) D) := by
  have e := omega_expand v pos 0
  have eq : rep D (2^(0+1))=inflate (base++D) D := by rw [show 2^(0+1)=1+1 by decide,rep_step,rep_one]
  have one : rawStep (omegaPointer D) 0=some (inflate (base++D) D) := by
    rw [rawStep,show case (omegaPointer D)=.limit from case_node D 3 _,e,eq]
  exact (Reaches.call ⟨0,one⟩).ranked r

/-- The precise rank-existence condition for repeated unstable
isolated bodies. The canonical body rank is required iff there is
a first-M exit; otherwise the old pure repetition law holds. -/
theorem omega_ranked_iff {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length) :
    Ranked (omegaPointer D) ↔
      ∃ a b, Gain D a b ∧ (b.isSome=true→Ranked (canonical (base++D))) := by
  constructor
  · intro r
    have two := two_ranked v pos r
    obtain ⟨x,hx⟩ := erase_ranked_any v v iso two
    obtain ⟨a,b,h⟩ := gain_exists hx rfl v iso
    refine ⟨a,b,h,?_⟩
    intro live
    obtain ⟨E,ie,ve,reach⟩ := h.reset_reach v v iso live
    have q := reach.ranked two
    have uc := completes_valid (canonical_path _) v
    have st := canonical_stable v
    exact (sum_reach uc st ve ie q).ranked q
  · rintro ⟨a,b,h,rc⟩
    by_cases p : b.isSome=true
    · obtain ⟨c,hc⟩ := rc p
      exact ⟨_,omega_gain_rank v iso pos h (fun _=>hc)⟩
    · exact ⟨_,omega_gain_rank (c:=0) v iso pos h (fun q=>(p q).elim)⟩

#print axioms canonical_rep_rank
#print axioms rep_rank
#print axioms omega_gain_rank
#print axioms omega_ranked_iff
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat


namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier
open RawNormalizationReduction RawCompletionConfluence RawCallOrder RawMacroLeaves
open RawIsolatedProduct DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaGain
open scoped Ordinal

theorem mulOmega_power {c : O} (p : 0<c) : ∃ e : O,c*ω=ω^e := by
  let e := Ordinal.log ω c
  have l : (ω:O)^e≤c := opow_log_le_self _ p.ne'
  have h : c<ω^(e+1) := by
    rw [←Order.succ_eq_add_one]
    exact lt_opow_succ_log_self one_lt_omega0 c
  refine ⟨e+1,le_antisymm ?_ ?_⟩
  · rw [←iSup_mul_natCast]
    apply Ordinal.iSup_le
    intro n
    have w : ∀ n : ℕ,c*(n:O)<ω^(e+1) := by
      intro n
      induction n with
      | zero => simpa using (opow_pos (e+1) omega0_pos)
      | succ n ih => rw [Nat.cast_succ,mul_add_one];exact isPrincipal_add_omega0_opow _ ih h
    exact (w n).le
  · rw [opow_add_one]
    exact mul_le_mul_left l _

theorem mulNat_lt_mulOmega {c : O} (p : 0<c) (n : ℕ) :
    c*(n:O)<c*ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 _) p

/-- Prefix multiples either disappear into a larger right tail or
remain below the first omega multiple of the prefix. -/
theorem shift_bound (c d : O) (n : ℕ) : c*(n:O)+d≤max (c*ω) d := by
  by_cases p : c=0
  · simp [p]
  have cp : 0<c := pos_iff_ne_zero.mpr p
  obtain ⟨e,eq⟩ := mulOmega_power cp
  have nl := mulNat_lt_mulOmega cp n
  by_cases l : d<c*ω
  · rw [eq] at nl l
    exact ((isPrincipal_add_omega0_opow e) nl l).le.trans (eq ▸ le_max_left ..)
  · have le := le_of_not_gt l
    have add : c*(n:O)+d=d := by
      obtain ⟨z,zq⟩ : ∃ z,c*ω+z=d := ⟨d-c*ω,Ordinal.add_sub_cancel_of_le le⟩
      rw [←zq,←add_assoc,eq,add_omega0_opow (eq ▸ nl)]
    rw [add]
    exact le_max_right ..

theorem shift_sup (c d : O) : (⨆ n:ℕ,c*(n:O)+d)=max (c*ω) d := by
  apply le_antisymm (Ordinal.iSup_le fun n=>shift_bound c d n)
  apply max_le
  · rw [←iSup_mul_natCast]
    exact Ordinal.iSup_le fun n=>le_self_add.trans (Ordinal.le_iSup _ n)
  · exact le_add_self.trans (Ordinal.le_iSup _ 0)

theorem seq_only_raw (a c : O) : ∀ n,seq (some a) none c n=a*(n:O)
  | 0 => by simp [seq]
  | n+1 => by rw [seq,seq_only_raw,eval,amount,amount,max_eq_left zero_le,Nat.cast_succ,mul_add_one]

theorem seq_only_complete (b c : O) (n : ℕ) :
    seq none (some b) c (n+1)=c*(n:O)+b := by simp [seq,eval,amount]

theorem seq_both (a b c : O) (n : ℕ) :
    seq (some a) (some b) c (n+1)=
      max (seq (some a) (some b) c n+a) (c*(n:O)+b) := by rfl

theorem seq_mono (a b : Option O) (c : O) : Monotone (seq a b c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact zero_le
  | succ n ih =>
    change eval (seq a b c n) (c*(n:O)) a b ≤ eval (seq a b c (n+1)) (c*((n+1:ℕ):O)) a b
    unfold eval
    apply max_le_max
    · cases a <;> simp only [amount]
      · exact le_rfl
      · exact add_le_add_left ih _
    · cases b <;> simp only [amount]
      · exact le_rfl
      · exact add_le_add_left (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) _) _

theorem dyadic_seq (a b : Option O) (c : O) :
    (⨆ n:ℕ,seq a b c (2^(n+1)))=⨆ n:ℕ,seq a b c n := by
  apply le_antisymm (Ordinal.iSup_le fun n=>Ordinal.le_iSup _ (2^(n+1)))
  apply Ordinal.iSup_le
  intro n
  have l : n≤2^(n+1) := (Nat.lt_two_pow_self (n:=n+1)).le.trans' (Nat.le_succ n)
  exact (seq_mono a b c l).trans (Ordinal.le_iSup _ n)

theorem seq_both_form (a b c : O) : ∀ n,
    seq (some a) (some b) c n=a*(n:O) ∨
      ∃ j k : ℕ,seq (some a) (some b) c n=c*(j:O)+b+a*(k:O)
  | 0 => .inl (by simp [seq])
  | n+1 => by
    rw [seq_both]
    rcases le_total (seq (some a) (some b) c n+a) (c*(n:O)+b) with l|l
    · rw [max_eq_right l]
      exact .inr ⟨n,0,by simp⟩
    · rw [max_eq_left l]
      rcases seq_both_form a b c n with e|⟨j,k,e⟩
      · exact .inl (by rw [e,Nat.cast_succ,mul_add_one])
      · exact .inr ⟨j,k+1,by rw [e,Nat.cast_succ,mul_add_one,add_assoc]⟩

theorem seq_both_lower_a (a b c : O) : ∀ n : ℕ,a*(n:O)≤seq (some a) (some b) c n
  | 0 => by simp [seq]
  | n+1 => by
    rw [seq_both,Nat.cast_succ,mul_add_one]
    exact (add_le_add_left (seq_both_lower_a a b c n) a).trans (le_max_left ..)

theorem seq_both_lower_b (a b c : O) (j : ℕ) :
    ∀ k : ℕ,c*(j:O)+b+a*(k:O)≤seq (some a) (some b) c (j+1+k)
  | 0 => by simpa only [Nat.cast_zero,mul_zero,add_zero,Nat.add_zero,seq_both] using
      (le_max_right (seq (some a) (some b) c j+a) (c*(j:O)+b))
  | k+1 => by
    rw [Nat.cast_succ,mul_add_one,←add_assoc,←Nat.add_assoc,seq_both]
    exact (add_le_add_left (seq_both_lower_b a b c j k) a).trans (le_max_left ..)

theorem both_sup (a b c : O) :
    (⨆ n:ℕ,seq (some a) (some b) c n)=max (c*ω) (b+a*ω) := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    rcases seq_both_form a b c n with e|⟨j,k,e⟩
    · rw [e]
      exact (mul_le_mul_right (natCast_lt_omega0 _).le _).trans
        (le_add_self.trans (le_max_right ..))
    · rw [e,add_assoc]
      exact (add_le_add_right (add_le_add_right (mul_le_mul_right (natCast_lt_omega0 _).le _) _) _).trans
        (shift_bound c (b+a*ω) j)
  · apply max_le
    · rw [←iSup_mul_natCast]
      apply Ordinal.iSup_le
      intro j
      have h : c*(j:O)+b≤seq (some a) (some b) c (j+1) := by
        simpa only [Nat.cast_zero,mul_zero,add_zero,Nat.add_zero] using seq_both_lower_b a b c j 0
      exact (le_self_add.trans h).trans (Ordinal.le_iSup _ (j+1))
    · rw [←iSup_mul_natCast,Ordinal.add_iSup]
      apply Ordinal.iSup_le
      intro k
      exact (show b+a*(k:O)≤seq (some a) (some b) c (1+k) from by
        simpa only [Nat.cast_zero,mul_zero,zero_add] using seq_both_lower_b a b c 0 k).trans
        (Ordinal.le_iSup _ (1+k))

theorem complete_sup (b c : O) :
    (⨆ n:ℕ,seq none (some b) c n)=max (c*ω) b := by
  rw [←shift_sup]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    cases n with
    | zero => exact zero_le
    | succ n => rw [seq_only_complete];exact Ordinal.le_iSup _ n
  · exact Ordinal.iSup_le fun n=>by rw [←seq_only_complete b c n];exact Ordinal.le_iSup _ (n+1)

/-- The literal unbounded repetition has these exact ordinal laws.
They need no assumption of stability; each case follows from the
two-channel gain of the actual body. -/
theorem omega_both {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length)
    {a b c : O} (h : Gain D (some a) (some b)) (hc : HasRankRaw (canonical (base++D)) c) :
    HasRankRaw (omegaPointer D) (max (c*ω) (b+a*ω)) := by
  rw [←both_sup,←dyadic_seq]
  exact omega_gain_rank v iso pos h (fun _=>hc)

theorem omega_complete_only {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length)
    {b c : O} (h : Gain D none (some b)) (hc : HasRankRaw (canonical (base++D)) c) :
    HasRankRaw (omegaPointer D) (max (c*ω) b) := by
  rw [←complete_sup,←dyadic_seq]
  exact omega_gain_rank v iso pos h (fun _=>hc)

theorem omega_raw_only {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length)
    {a : O} (h : Gain D (some a) none) :
    HasRankRaw (omegaPointer D) (a*ω) := by
  rw [←iSup_mul_natCast,←show (fun n : ℕ=>seq (some a) none 0 n)=(fun n : ℕ=>a*(n:O)) from
    funext (seq_only_raw a 0),←dyadic_seq]
  exact omega_gain_rank v iso pos h (fun p=>by contradiction)

#print axioms omega_both
#print axioms omega_complete_only
#print axioms omega_raw_only
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat

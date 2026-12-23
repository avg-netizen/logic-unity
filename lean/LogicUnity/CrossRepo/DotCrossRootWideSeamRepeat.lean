import LogicUnity.CrossRepo.DotCrossRootWideSeamRank
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open DotCrossRootUnstableOmegaRepeat DotCrossRootUnstableOmegaMoves DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem canonical_repeat_wide {D X : Pat} (v : Valid (base++D)) (w : WideBody D)
    (eq : canonical (base++D)=base++X) :
    ∀ n,canonical (rep D n)=rep X n
  | 0 => canonical_base
  | n+1 => by
    rw [rep_step D n,rep_step X n]
    obtain ⟨Y,e,i,c⟩ := canonical_inflate_wide (rep_valid v n) v w
    have r : X=Y := List.append_cancel_left (eq.symm.trans e)
    rw [r,c,canonical_repeat_wide v w eq n,r]

theorem repeat_stable {D : Pat} (v : Valid (base++D)) (s : Stable (base++D)) :
    ∀ n,Stable (rep D n)
  | 0 => by rw [rep_zero];exact stable_of_local (by decide)
  | n+1 => by
    rw [rep_step]
    exact stable_after_copy v s (rep_valid v n).starts (repeat_stable v s n)

theorem repeat_stable_rank_wide {D : Pat} (v : Valid (base++D)) (w : WideBody D)
    (s : Stable (base++D)) {r : O} (hr : HasRankRaw (base++D) r) :
    ∀ n,HasRankRaw (rep D n) (r*(n:O))
  | 0 => by rw [rep_zero,Nat.cast_zero,mul_zero];exact .zero (by decide)
  | n+1 => by
    rw [rep_step,Nat.cast_succ,mul_add_one]
    exact rank_context_wide hr rfl v w (rep_valid v n)
      ((prefixFor_stable (repeat_stable v s n) D).symm ▸ repeat_stable_rank_wide v w s hr n)

theorem canonical_repeat_rank_wide {D : Pat} (v : Valid (base++D)) (w : WideBody D)
    {c : O} (hc : HasRankRaw (canonical (base++D)) c) (n : ℕ) :
    HasRankRaw (canonical (rep D n)) (c*(n:O)) := by
  obtain ⟨X,eq,ix,p⟩ := canonical_inflate_wide (valid_iff_syntax.mpr (by decide) : Valid base) v w
  have vx : Valid (base++X) := eq ▸ completes_valid (canonical_path _) v
  have sx := eq ▸ canonical_stable v
  rw [canonical_repeat_wide v w eq n]
  exact repeat_stable_rank_wide vx ix sx (eq ▸ hc) n

theorem repeat_clear_rank_wide {D : Pat} (v : Valid (base++D)) (w : WideBody D) (cl : Clear (base++D))
    {r : O} (hr : HasRankRaw (base++D) r) :
    ∀ n,HasRankRaw (rep D n) (r*(n:O))
  | 0 => by rw [rep_zero,Nat.cast_zero,mul_zero];exact .zero (by decide)
  | n+1 => by
    rw [rep_step,Nat.cast_succ,mul_add_one]
    have e : prefixFor (rep D n) D=rep D n := by simp [prefixFor,(noMOK_iff _ v).mpr cl]
    exact rank_context_wide hr rfl v w (rep_valid v n) (e.symm ▸ repeat_clear_rank_wide v w cl hr n)

theorem repeat_nonclear_rank_wide {D : Pat} (v : Valid (base++D)) (w : WideBody D) (cl : ¬Clear (base++D))
    {r c : O} (hr : HasRankRaw (base++D) r) (hc : HasRankRaw (canonical (base++D)) c) (n : ℕ) :
    HasRankRaw (rep D (n+1)) (c*(n:O)+r) := by
  rw [rep_step]
  have e : prefixFor (rep D n) D=canonical (rep D n) := by
    have p : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
    simp [prefixFor,p]
  exact rank_context_wide hr rfl v w (rep_valid v n) (e.symm ▸ canonical_repeat_rank_wide v w hc n)

theorem dyadic_shift (c r : O) :
    (⨆ n:ℕ,c*((2^(n+1)-1:ℕ):O)+r)=max (c*ω) r := by
  rw [←shift_sup]
  apply le_antisymm (Ordinal.iSup_le fun n=>Ordinal.le_iSup (fun n : ℕ=>c*(n:O)+r) (2^(n+1)-1))
  apply Ordinal.iSup_le
  intro n
  have q : n≤2^(n+1)-1 := by have := Nat.lt_two_pow_self (n:=n+1);omega
  exact (add_le_add_left (mul_le_mul_right (by exact_mod_cast q) c) r).trans (Ordinal.le_iSup _ n)

theorem omega_clear_wide {D : Pat} (v : Valid (base++D)) (w : WideBody D) (pos : 0<D.length)
    (cl : Clear (base++D)) {r : O} (hr : HasRankRaw (base++D) r) :
    HasRankRaw (omegaPointer D) (r*ω) := by
  have eq : (⨆ n:ℕ,r*((2^(n+1):ℕ):O))=r*ω := by
    rw [←iSup_mul_natCast]
    apply le_antisymm (Ordinal.iSup_le fun n=>Ordinal.le_iSup (fun n : ℕ=>r*(n:O)) (2^(n+1)))
    apply Ordinal.iSup_le
    intro n
    have l : n≤2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1);omega
    exact (mul_le_mul_right (by exact_mod_cast l) r).trans (Ordinal.le_iSup _ n)
  rw [←eq]
  exact .lim _ _ (case_node D 3 _) (omega_expand v pos) (fun n=>repeat_clear_rank_wide v w cl hr _)

theorem omega_not_clear_wide {D : Pat} (v : Valid (base++D)) (w : WideBody D) (pos : 0<D.length)
    (cl : ¬Clear (base++D)) {r c : O} (hr : HasRankRaw (base++D) r)
    (hc : HasRankRaw (canonical (base++D)) c) :
    HasRankRaw (omegaPointer D) (max (c*ω) r) := by
  rw [←dyadic_shift]
  refine .lim _ _ (case_node D 3 _) (omega_expand v pos) (fun n=>?_ )
  have e : 2^(n+1)-1+1=2^(n+1) := Nat.sub_add_cancel (Nat.one_le_two_pow)
  exact e ▸ repeat_nonclear_rank_wide v w cl hr hc (2^(n+1)-1)

theorem omega_wide_parts {D : Pat} (v : Valid (base++D)) (w : WideBody D) (pos : 0<D.length)
    (cl : ¬Clear (base++D)) {x : O} (h : HasRankRaw (omegaPointer D) x) :
    ∃ r c,HasRankRaw (base++D) r ∧ HasRankRaw (canonical (base++D)) c ∧ x=max (c*ω) r := by
  have rr := two_ranked v pos ⟨x,h⟩
  obtain ⟨r,hr⟩ := erase_wide v v w rr
  obtain ⟨c,hc⟩ := canonical_prefix_ranked_wide hr rfl v w v cl rr
  exact ⟨r,c,hr,hc,hasRankRaw_unique h (omega_not_clear_wide v w pos cl hr hc)⟩

theorem omega_ranked_wide_iff {D : Pat} (v : Valid (base++D)) (w : WideBody D) (pos : 0<D.length) :
    Ranked (omegaPointer D) ↔ Ranked (base++D) ∧ (¬Clear (base++D)→Ranked (canonical (base++D))) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨erase_wide v v w (two_ranked v pos ⟨x,h⟩),?_⟩
    intro cl
    obtain ⟨r,c,hr,hc,_⟩ := omega_wide_parts v w pos cl h
    exact ⟨c,hc⟩
  · rintro ⟨⟨r,hr⟩,h⟩
    by_cases cl : Clear (base++D)
    · exact ⟨_,omega_clear_wide v w pos cl hr⟩
    · obtain ⟨c,hc⟩ := h cl
      exact ⟨_,omega_not_clear_wide v w pos cl hr hc⟩

#print axioms repeat_stable_rank_wide
#print axioms omega_clear_wide
#print axioms omega_not_clear_wide
#print axioms omega_wide_parts
#print axioms omega_ranked_wide_iff
end LogicUnity.CrossRepo.DotCrossRootWideSeam

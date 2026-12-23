import LogicUnity.CrossRepo.DotCrossRootLowCutRank
import LogicUnity.CrossRepo.DotCrossRootWideSeamRepeat
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowCut
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open DotCrossRootWideSeam DotCrossRootUnstableOmegaRepeat DotCrossRootUnstableOmegaMoves DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem canonical_repeat_any {D X : Pat} (v : Valid (base++D))
    (eq : canonical (base++D)=base++X) :
    ∀ n,canonical (rep D n)=rep X n
  | 0 => canonical_base
  | n+1 => by
    rw [rep_step D n,rep_step X n]
    obtain ⟨Y,e,c⟩ := canonical_inflate_any (rep_valid v n) v
    have r : X=Y := List.append_cancel_left (eq.symm.trans e)
    rw [r,c,canonical_repeat_any v eq n,r]

theorem repeat_stable_rank_internal {D : Pat} (v : Valid (base++D)) (w : InternalTree (base++D))
    (s : Stable (base++D)) {r : O} (hr : HasRankRaw (base++D) r) :
    ∀ n,HasRankRaw (rep D n) (r*(n:O))
  | 0 => by rw [rep_zero,Nat.cast_zero,mul_zero];exact .zero (by decide)
  | n+1 => by
    rw [rep_step,Nat.cast_succ,mul_add_one]
    exact rank_context_internal hr rfl v w (rep_valid v n)
      ((prefixFor_stable (repeat_stable v s n) D).symm ▸ repeat_stable_rank_internal v w s hr n)

theorem canonical_repeat_rank_internal {D : Pat} (v : Valid (base++D))
    (w : InternalTree (canonical (base++D))) {c : O}
    (hc : HasRankRaw (canonical (base++D)) c) (n : ℕ) :
    HasRankRaw (canonical (rep D n)) (c*(n:O)) := by
  obtain ⟨X,eq,p⟩ := canonical_inflate_any (valid_iff_syntax.mpr (by decide) : Valid base) v
  have vx : Valid (base++X) := eq ▸ completes_valid (canonical_path _) v
  have sx := eq ▸ canonical_stable v
  rw [canonical_repeat_any v eq n]
  exact repeat_stable_rank_internal vx (eq ▸ w) sx (eq ▸ hc) n

theorem repeat_clear_rank_internal {D : Pat} (v : Valid (base++D)) (w : InternalTree (base++D)) (cl : Clear (base++D))
    {r : O} (hr : HasRankRaw (base++D) r) :
    ∀ n,HasRankRaw (rep D n) (r*(n:O))
  | 0 => by rw [rep_zero,Nat.cast_zero,mul_zero];exact .zero (by decide)
  | n+1 => by
    rw [rep_step,Nat.cast_succ,mul_add_one]
    have e : prefixFor (rep D n) D=rep D n := by simp [prefixFor,(noMOK_iff _ v).mpr cl]
    exact rank_context_internal hr rfl v w (rep_valid v n) (e.symm ▸ repeat_clear_rank_internal v w cl hr n)

theorem repeat_nonclear_rank_internal {D : Pat} (v : Valid (base++D)) (w : InternalTree (base++D)) (cw : InternalTree (canonical (base++D))) (cl : ¬Clear (base++D))
    {r c : O} (hr : HasRankRaw (base++D) r) (hc : HasRankRaw (canonical (base++D)) c) (n : ℕ) :
    HasRankRaw (rep D (n+1)) (c*(n:O)+r) := by
  rw [rep_step]
  have e : prefixFor (rep D n) D=canonical (rep D n) := by
    have p : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
    simp [prefixFor,p]
  exact rank_context_internal hr rfl v w (rep_valid v n) (e.symm ▸ canonical_repeat_rank_internal v cw hc n)

theorem omega_clear_internal {D : Pat} (v : Valid (base++D)) (w : InternalTree (base++D)) (pos : 0<D.length)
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
  exact .lim _ _ (case_node D 3 _) (omega_expand v pos) (fun n=>repeat_clear_rank_internal v w cl hr _)

theorem omega_not_clear_internal {D : Pat} (v : Valid (base++D)) (w : InternalTree (base++D)) (pos : 0<D.length)
    (cw : InternalTree (canonical (base++D))) (cl : ¬Clear (base++D)) {r c : O} (hr : HasRankRaw (base++D) r)
    (hc : HasRankRaw (canonical (base++D)) c) :
    HasRankRaw (omegaPointer D) (max (c*ω) r) := by
  rw [←dyadic_shift]
  refine .lim _ _ (case_node D 3 _) (omega_expand v pos) (fun n=>?_ )
  have e : 2^(n+1)-1+1=2^(n+1) := Nat.sub_add_cancel (Nat.one_le_two_pow)
  exact e ▸ repeat_nonclear_rank_internal v w cw cl hr hc (2^(n+1)-1)

theorem omega_internal_parts {D : Pat} (v : Valid (base++D)) (w : InternalTree (base++D)) (pos : 0<D.length)
    (cw : InternalTree (canonical (base++D))) (cl : ¬Clear (base++D)) {x : O} (h : HasRankRaw (omegaPointer D) x) :
    ∃ r c,HasRankRaw (base++D) r ∧ HasRankRaw (canonical (base++D)) c ∧ x=max (c*ω) r := by
  have rr := two_ranked v pos ⟨x,h⟩
  obtain ⟨r,hr⟩ := erase_internal v v w rr
  obtain ⟨c,hc⟩ := canonical_prefix_ranked_internal hr rfl v w v cl rr
  exact ⟨r,c,hr,hc,hasRankRaw_unique h (omega_not_clear_internal v w pos cw cl hr hc)⟩

theorem omega_ranked_internal_iff {D : Pat} (v : Valid (base++D)) (w : InternalTree (base++D)) (pos : 0<D.length)
    (cw : InternalTree (canonical (base++D))) :
    Ranked (omegaPointer D) ↔ Ranked (base++D) ∧ (¬Clear (base++D)→Ranked (canonical (base++D))) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨erase_internal v v w (two_ranked v pos ⟨x,h⟩),?_⟩
    intro cl
    obtain ⟨r,c,hr,hc,_⟩ := omega_internal_parts v w pos cw cl h
    exact ⟨c,hc⟩
  · rintro ⟨⟨r,hr⟩,h⟩
    by_cases cl : Clear (base++D)
    · exact ⟨_,omega_clear_internal v w pos cl hr⟩
    · obtain ⟨c,hc⟩ := h cl
      exact ⟨_,omega_not_clear_internal v w pos cw cl hr hc⟩


#print axioms canonical_repeat_any
#print axioms omega_ranked_internal_iff
#print axioms omega_internal_parts
end LogicUnity.CrossRepo.DotCrossRootLowCut

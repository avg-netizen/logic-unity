import LogicUnity.CrossRepo.DotCrossRootInternalComposeReach
import LogicUnity.CrossRepo.DotCrossRootLowCutRepeat
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootInternalCompose
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawPersistentPrefix RawStablePrefixAccess
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal CheckedRawCallOrder
open DotCrossRootLowCut DotCrossRootCrossingCopy DotCrossRootWideSeam DotCrossRootWideSum
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaRepeat DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open RoadCrossRoot RoadCrossRoot.Joint RoadCrossRoot.Calc RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem base_internal : InternalTree base :=
  clear_internal ((noMOK_iff _ (valid_iff_syntax.mpr (by decide))).mp (by decide))

theorem rep_internal_stable {D : Pat} (v : Valid (base++D)) (s : Stable (base++D))
    (t : InternalTree (base++D)) : ∀ n,InternalTree (rep D n)
  | 0=>by rw [rep_zero];exact base_internal
  | n+1=>by
    rw [rep_step]
    apply internal_tree_inflate (rep_valid v n) v t
    rw [prefixFor_stable (repeat_stable v s n)]
    exact rep_internal_stable v s t n

theorem canonical_rep_internal {D : Pat} (v : Valid (base++D))
    (t : InternalTree (canonical (base++D))) (n : ℕ) :
    InternalTree (canonical (rep D n)) := by
  obtain ⟨X,e⟩ := (completes_valid (canonical_path _) v).starts
  have vx : Valid (base++X) := e.symm ▸ completes_valid (canonical_path _) v
  have sx : Stable (base++X) := e.symm ▸ canonical_stable v
  rw [canonical_repeat_any v e.symm n]
  exact rep_internal_stable vx sx (e.symm ▸ t) n

theorem rep_internal {D : Pat} (v : Valid (base++D)) (w : InternalTree (base++D))
    (cw : ¬Clear (base++D) → InternalTree (canonical (base++D))) :
    ∀ n,InternalTree (rep D n)
  | 0=>by rw [rep_zero];exact base_internal
  | n+1=>by
    rw [rep_step]
    apply internal_tree_inflate (rep_valid v n) v w
    by_cases cl : Clear (base++D)
    · rw [show prefixFor (rep D n) D=rep D n by simp [prefixFor,(noMOK_iff _ v).mpr cl]]
      exact rep_internal v w cw n
    · have no : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
      rw [show prefixFor (rep D n) D=canonical (rep D n) by simp [prefixFor,no]]
      exact canonical_rep_internal v (cw cl) n

theorem omega_internalTree {D : Pat} (v : Valid (base++D)) (pos : 0 < D.length)
    (w : InternalTree (base++D)) (cw : ¬Clear (base++D) → InternalTree (canonical (base++D))) :
    InternalTree (omegaPointer D) := by
  intro Q path
  have k : Raw.case (omegaPointer D)=.limit := case_node D 3 _
  cases path with
  | refl => intro cl;rw [k] at cl;contradiction
  | tail path edge =>
    obtain ⟨m,h⟩ := edge
    have e : rawStep (omegaPointer D) m=some (rep D (2^(m+1))) := by simpa [rawStep,k] using omega_expand v pos m
    have same := Option.some.inj (h.symm.trans e)
    exact (rep_internal v w cw _) Q (same ▸ path)

theorem omega_internalTree_iff {D : Pat} (v : Valid (base++D)) (pos : 0 < D.length)
    (r : Ranked (omegaPointer D)) :
    InternalTree (omegaPointer D)↔InternalTree (base++D)∧
      (¬Clear (base++D) → InternalTree (canonical (base++D))) := by
  constructor
  · intro w
    have mv : rawStep (omegaPointer D) 0=some (rep D 2) := by
      simpa [rawStep,show Raw.case (omegaPointer D)=.limit from case_node D 3 _] using omega_expand v pos 0
    have ww := internal_descends w (Reaches.call ⟨0,mv⟩)
    have rr := (Reaches.call ⟨0,mv⟩).ranked r
    have eq : rep D 2=inflate (base++D) D := by rw [show (2:ℕ)=1+1 by decide,rep_step,rep_one]
    obtain ⟨b,p⟩ := (internal_tree_inflate_iff v v (eq ▸ rr)).mp (eq ▸ ww)
    refine ⟨b,fun cl=>?_⟩
    have no : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
    simpa [prefixFor,no] using p
  · rintro ⟨w,cw⟩
    exact omega_internalTree v pos w cw

theorem clear_omega_iff {D : Pat} (v : Valid (base++D)) (pos : 0 < D.length) :
    Clear (omegaPointer D)↔Clear (base++D) := by
  have vv := omega_valid v pos
  rw [clear_iff_prefixNonM vv,clear_iff_prefixNonM v]
  constructor
  · exact prefixNonM_of_prefix (List.prefix_append ..)
  · intro q
    apply prefixNonM_append_last (Q:=base++D)
    · unfold omegaPointer;rw [List.dropLast_concat]
    · exact q
    · rw [show Raw.case (omegaPointer D)=.limit from case_node D 3 _];decide

def omegaBody (D : Pat) : Pat := D++[nodeRow 3 ((base++D).length+1)]
def pointerAt (H D : Pat) : Pat := inflate H D++[nodeRow (H.length+1) ((inflate H D).length+1)]

theorem pointerAt_eq {H D : Pat} (h : Valid H) :
    pointerAt H D=inflate H (omegaBody D) := by
  have len := h.base_len
  have a : 3+(H.length-2)=H.length+1 := by omega
  have j : (base++D).length+1+(H.length-2)=(inflate H D).length+1 := by simp [base,inflate,Lift];omega
  rw [pointerAt,omegaBody,inflate_snoc,node_lift 3 _ _ (by decide) (by simp [base]),a,j]

theorem prefixFor_omegaBody {H D : Pat} (v : Valid (base++D)) (pos : 0 < D.length) :
    prefixFor H (omegaBody D)=prefixFor H D := by
  have vv := omega_valid v pos
  have e : base++omegaBody D=omegaPointer D := by simp [omegaBody,omegaPointer,List.append_assoc]
  unfold prefixFor
  rw [e]
  have no : noMOK (omegaPointer D)=noMOK (base++D) := by
    cases p : noMOK (omegaPointer D) <;> cases q : noMOK (base++D)
    · rfl
    · exact (Bool.false_ne_true (p.symm.trans ((noMOK_iff _ vv).mpr ((clear_omega_iff v pos).mpr ((noMOK_iff _ v).mp q))))).elim
    · exact (Bool.false_ne_true (q.symm.trans ((noMOK_iff _ v).mpr ((clear_omega_iff v pos).mp ((noMOK_iff _ vv).mp p))))).elim
    · rfl
  rw [no]

theorem pointerAt_rank_clear {H D : Pat} {b r : O} (h : Valid H) (v : Valid (base++D))
    (pos : 0 < D.length) (cl : Clear (base++D)) (rh : HasRankRaw H b) (rd : HasRankRaw (base++D) r) :
    HasRankRaw (pointerAt H D) (b+r*ω) := by
  rw [pointerAt_eq h]
  have e : base++omegaBody D=omegaPointer D := by simp [omegaBody,omegaPointer,List.append_assoc]
  have vv : Valid (base++omegaBody D) := e.symm ▸ omega_valid v pos
  have cl' : Clear (base++omegaBody D) := e.symm ▸ (clear_omega_iff v pos).mpr cl
  have r' : HasRankRaw (base++omegaBody D) (r*ω) :=
    e.symm ▸ omega_clear_internal v (clear_internal cl) pos cl rd
  exact clear_context_rank h vv cl' rh r'

theorem pointerAt_rank_reset {H D : Pat} {b r c : O} (h : Valid H) (v : Valid (base++D))
    (pos : 0 < D.length) (w : InternalTree (base++D)) (cw : InternalTree (canonical (base++D)))
    (cl : ¬Clear (base++D)) (rh : HasRankRaw (canonical H) b) (rd : HasRankRaw (base++D) r)
    (rc : HasRankRaw (canonical (base++D)) c) :
    HasRankRaw (pointerAt H D) (b+max (c*ω) r) := by
  rw [pointerAt_eq h]
  have e : base++omegaBody D=omegaPointer D := by simp [omegaBody,omegaPointer,List.append_assoc]
  have vv : Valid (base++omegaBody D) := e.symm ▸ omega_valid v pos
  have w' : InternalTree (base++omegaBody D) := e.symm ▸ omega_internalTree v pos w (fun _=>cw)
  have r' : HasRankRaw (base++omegaBody D) (max (c*ω) r) := e.symm ▸ omega_not_clear_internal v w pos cw cl rd rc
  have not : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
  have p : prefixFor H (omegaBody D)=canonical H := by rw [prefixFor_omegaBody v pos,prefixFor,not];rfl
  exact rank_context_internal r' rfl vv w' h (p.symm ▸ rh)

theorem pointerAt_ranked_iff {H D : Pat} (h : Valid H) (v : Valid (base++D))
    (pos : 0 < D.length) (w : InternalTree (base++D)) (cw : InternalTree (canonical (base++D))) :
    Ranked (pointerAt H D)↔ Ranked (prefixFor H D) ∧ Ranked (base++D) ∧
      (¬Clear (base++D) → Ranked (canonical (base++D))) := by
  rw [pointerAt_eq h]
  have e : base++omegaBody D=omegaPointer D := by simp [omegaBody,omegaPointer,List.append_assoc]
  have vv : Valid (base++omegaBody D) := e.symm ▸ omega_valid v pos
  have w' : InternalTree (base++omegaBody D) := e.symm ▸ omega_internalTree v pos w (fun _=>cw)
  rw [sum_ranked_internal_iff h vv w',prefixFor_omegaBody v pos,e,omega_ranked_internal_iff v w pos cw]

#print axioms internal_tree_inflate_iff
#print axioms omega_internalTree
#print axioms omega_internalTree_iff
#print axioms pointerAt_rank_clear
#print axioms pointerAt_rank_reset
#print axioms pointerAt_ranked_iff
end LogicUnity.CrossRepo.DotCrossRootInternalCompose

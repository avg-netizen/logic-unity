import LogicUnity.Lanes.AstraA7.Transfer
import LogicUnity.CrossRepo.QiEvaluatorTotality

/-! Mark erasure projects the actual numeric computation without
changing its input, result, or successor iteration trace. -/
namespace LogicUnity.CrossRepo.QiEvaluatorMarkedProjection

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA7.Erase
open RawCallOrder RawBLPWellFormed RawStableCopy RawStableFrontier RawStablePrefixAccess
open RawOrderedCopy RawAffineTransient RawTransientClosure QiEvaluator

private theorem snoc_case {P : Pat} (h : Ok P) : ∃ Z t, P=Z++[t] := by
  have := h.v.base_len
  exact (nil_or_last P).resolve_left (by intro e; simp [e] at this)

private theorem ok_drop {P : Pat} (h : Ok P) (c : Raw.case P≠.zero) : Ok P.dropLast := by
  have hl : 2<P.length := by
    have := h.v.base_len
    by_contra bad
    exact c (by rw [Raw.case,if_pos (by omega)])
  refine ⟨h.v.dropLast hl,stable_prefix h.v h.st (List.dropLast_prefix _),?_⟩
  obtain ⟨Z,t,rfl⟩ := snoc_case h
  rw [List.dropLast_concat]
  exact h.s.left

private theorem ok_M {P Q : Pat} (h : Ok P) (m : M P=some Q) : Ok Q := by
  obtain ⟨Z,t,rfl⟩ := snoc_case h
  exact ⟨M_valid h.v m,RawStableSweep.M_stabilizes h.v m,safe_M h.v h.st h.s m⟩

private theorem ok_E {P Q : Pat} (h : Ok P) (c : Raw.case P=.limit)
    {i : ℕ} (e : E P (i+1)=some Q) : Ok Q := by
  have r : rawStep P i=some Q := by simpa [rawStep,c] using e
  exact ⟨raw_call_valid h.v r,raw_stable h.v h.st ⟨i,r⟩,safe_E h.v h.st h.s c e⟩

private theorem proj_snoc (Z : Pat) (t : Row×ℕ) :
    project (Z++[t])=project Z++[shrink t] := by simp [project]

private theorem sync {P : Pat} (h : Ok P) (noM : Raw.case P≠.M) :
    Raw.case (project P)=Raw.case P := by
  obtain ⟨Z,t,rfl⟩ := snoc_case h
  have nt : ¬mark t := fun m=>noM (strip h.v h.st h.s m).1
  rw [proj_snoc,unchanged nt,same_case h.v h.s nt]

theorem computes_project {P : Pat} {m y : ℕ} (c : Computes P m y) :
    Ok P → Computes (project P) m y := by
  induction c with
  | zero c hm =>
    intro h
    exact .zero ((sync h (by rw [c]; decide)).trans c) hm
  | del c _ ih =>
    intro h
    exact .del ((sync h (by rw [c]; decide)).trans c)
      (by simpa only [project,List.map_dropLast] using ih (ok_drop h (by rw [c]; decide)))
  | succ c g start _ finish ih =>
    intro h
    exact .succ ((sync h (by rw [c]; decide)).trans c) g start
      (fun i hi => by
        simpa only [project,List.map_dropLast] using ih i hi (ok_drop h (by rw [c]; decide))) finish
  | @lim P Q m y c call sub ih =>
    intro h
    have p := sub.positive.1
    have ex : m-1+1=m := by omega
    refine .lim ((sync h (by rw [c]; decide)).trans c) ?_
      (ih (ok_E h c (ex.symm ▸ call)))
    obtain ⟨Z,t,rfl⟩ := snoc_case h
    have nt : ¬mark t := fun m => by
      rw [(strip h.v h.st h.s m).1] at c
      contradiction
    rw [proj_snoc,unchanged nt]
    exact project_E call
  | @trans P Q m y c run _ ih =>
    intro h
    have r := ih (ok_M h run)
    obtain ⟨Z,t,rfl⟩ := snoc_case h
    rw [proj_snoc]
    by_cases mt : mark t
    · obtain ⟨_,e,nt⟩ := strip h.v h.st h.s mt
      rw [Option.some.inj (run.symm.trans e),proj_snoc,unchanged nt] at r
      exact r
    rw [unchanged mt]
    exact .trans ((same_case h.v h.s mt).trans c) (project_M h.v mt run) r

#print axioms computes_project
end LogicUnity.CrossRepo.QiEvaluatorMarkedProjection

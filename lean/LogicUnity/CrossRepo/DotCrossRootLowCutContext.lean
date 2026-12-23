import LogicUnity.CrossRepo.DotCrossRootLowCutComplete
import LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawLinearExpansion
open DotCrossRootUnstableOmegaMoves
open scoped Ordinal
theorem normalize_any_suffix {U D X : Pat} (u : Valid U) (v : Valid (base++D))
    (h : Normalizes (base++D) X) :
    ∃ E, X=base++E ∧ Normalizes (inflate U D) (inflate U E) := by
  induction h with
  | refl => exact ⟨D,rfl,.refl⟩
  | @tail P Q track last ih =>
    obtain ⟨E,rfl,norm⟩ := ih
    have vv := completes_valid track v
    cases last with
    | atRow i fit awake =>
      have low := suitable_after_base vv fit awake
      let k := i-2
      have kn : k<E.length := by simp only [List.length_append,show base.length=2 by decide] at fit;omega
      have ix : i=2+k := by dsimp [k];omega
      have ready : suitable E[k].1=true := by
        rw [List.getElem_append_right (show base.length ≤ i from low)] at awake
        exact awake
      obtain ⟨Y,c,d⟩ := completion_any u vv kn ready
      have fit' : U.length+k<(inflate U E).length := by simp only [inflate,Lift,List.length_append,List.length_map];omega
      have aw' : suitable (inflate U E)[U.length+k].1=true := by
        simpa only [inflate,Lift,List.getElem_append_right (Nat.le_add_right ..),
          Nat.add_sub_cancel_left,List.getElem_map,mapRow,suitable,List.length_map] using ready
      have mv : CompleteStep (inflate U E) (inflate U Y) := d ▸ CompleteStep.atRow _ fit' aw'
      exact ⟨Y,by rw [ix,show 2+k+1=k+3 by omega,c],norm.tail mv⟩

/-- Canonical completion is multiplicative for arbitrary affine inflation,
with no stability requirement on either input. -/
theorem canonical_inflate_any {U D : Pat} (u : Valid U) (v : Valid (base++D)) :
    ∃ E, canonical (base++D)=base++E ∧
      canonical (inflate U D)=inflate (canonical U) E := by
  have un := canonical_path U
  have uv := completes_valid un u
  obtain ⟨E,e,path⟩ := normalize_any_suffix uv v (canonical_path (base++D))
  have stE : Stable (base++E) := e ▸ canonical_stable v
  have vE : Valid (base++E) := e ▸ completes_valid (canonical_path _) v
  have st' : Stable (inflate (canonical U) E) := by
    exact stable_after_copy vE stE uv.starts (canonical_stable u)
  have norm := (normalize_prefix u un D).trans path
  exact ⟨E,e,unique_complete (inflate_valid u v) (canonical_path _) norm
    (canonical_stable (inflate_valid u v)) st'⟩


#print axioms normalize_any_suffix
#print axioms canonical_inflate_any
end LogicUnity.CrossRepo.DotCrossRootWideSeam

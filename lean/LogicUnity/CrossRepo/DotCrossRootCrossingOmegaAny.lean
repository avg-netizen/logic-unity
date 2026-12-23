import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaComplete
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaClose
import LogicUnity.CrossRepo.DotCrossRootLowCutContext
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootUnstableOmegaMoves
open scoped Ordinal

def shadowBody (P : Pat) : Pat := [nodeRow 0 3,nodeRow 0 4]++(P.drop 1).map (tr 3)

theorem shadow_inflate {H : Pat} (h : Valid H) (P : Pat) :
    shadow H P=inflate H (shadowBody P) := by
  have l := h.base_len
  have a : 3+(H.length-2)=off H := by unfold off;omega
  unfold shadow shadowBody host leaf inflate Lift
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,List.append_assoc]
  have f : mapRow (sh 3 (H.length-2)) (nodeRow 0 3)=nodeRow 0 (off H) := by
    simp [mapRow,sh,nodeRow,a]
    omega
  have g : mapRow (sh 3 (H.length-2)) (nodeRow 0 4)=nodeRow 0 (off H+1) := by
    simp [mapRow,sh,nodeRow]
    unfold off
    all_goals omega
  have k : (H++[nodeRow 0 (H.length+1)]).length+1=off H+1 := by simp [off]
  rw [f,g,k]
  simp only [List.singleton_append,List.cons_append,List.nil_append,show H.length+1=off H from rfl]
  congr 1
  congr 1
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,tr,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  unfold sh
  simp only [Function.comp_apply]
  rw [if_neg (by omega)]
  omega

theorem shadowBase_eq (P : Pat) : shadow base P=base++shadowBody P := by rfl

theorem shadow_canonical_any {H P : Pat} (h : Valid H) (v : Valid P) :
    canonical (shadow H P)=shadow (canonical H) (canonical P) := by
  have vb : Valid base := valid_iff_syntax.mpr (by decide)
  have sb : Stable base := stable_of_local (by decide)
  have validBody : Valid (base++shadowBody P) := shadowBase_eq P ▸ shadow_valid vb v
  obtain ⟨D,e,f⟩ := canonical_inflate_any h validBody
  have eq : base++D=base++shadowBody (canonical P) := by
    rw [←e,←shadowBase_eq,shadow_canonical vb sb v,shadowBase_eq]
  have r := List.append_cancel_left eq
  rw [shadow_inflate h,f,r,←shadow_inflate (completes_valid (canonical_path H) h)]

theorem leaf_inflate {H : Pat} (h : Valid H) : leaf H=inflate H [nodeRow 0 3] := by
  unfold leaf inflate Lift
  have l := h.base_len
  simp [nodeRow,mapRow,sh]
  omega

theorem leaf_canonical {H : Pat} (h : Valid H) : canonical (leaf H)=leaf (canonical H) := by
  have vb : Valid (base++[nodeRow 0 3]) := valid_iff_syntax.mpr (by decide)
  obtain ⟨D,e,f⟩ := canonical_inflate_any h vb
  have c : canonical (base++[nodeRow 0 3])=base++[nodeRow 0 3] := by decide
  have eq := List.append_cancel_left (e.symm.trans c)
  rw [leaf_inflate h,f,eq,←leaf_inflate (completes_valid (canonical_path H) h)]

theorem host_canonical {H : Pat} (h : Valid H) : canonical (host H)=host (canonical H) := by
  unfold host
  rw [leaf_canonical (leaf_valid h),leaf_canonical h]

/-- With both parts unstable allowed, canonicalization is factored
exactly into two independent canonicalizations. No simulation
of an expensive full completion is needed. -/
theorem shadow_M_any {H P : Pat} {r : Row×ℕ} (h : Valid H) (vp : Valid P)
    (v : Valid (P++[r])) (lo : 2≤cutLo r) :
    M (shadow H (P++[r]))=(M (P++[r])).map (shadow (canonical H)) := by
  change (copied (shadow H (P++[r]))).map canonical=((copied (P++[r])).map canonical).map (shadow (canonical H))
  rw [shadow_copied h vp v lo]
  cases e : copied (P++[r]) with
  | none => rfl
  | some Q => simp only [Option.map_some,shadow_canonical_any h (copied_valid v e)]

theorem shadow_node_M_any {H P : Pat} {p : ℕ} (h : Valid H) (v : Valid P)
    (vr : Valid (P++[nodeRow p (P.length+1)])) :
    Raw.case (shadow H (P++[nodeRow p (P.length+1)]))=.M ∧
      M (shadow H (P++[nodeRow p (P.length+1)]))=some (leaf (shadow (canonical H) (canonical P))) := by
  have c := shadow_node_copy h v vr
  refine ⟨shadow_is_M h v vr c,?_⟩
  change (copied (shadow H (P++[nodeRow p (P.length+1)]))).map canonical=_
  rw [c,Option.map_some,leaf_canonical (shadow_valid h v),shadow_canonical_any h v]

theorem base_shadow_M_any {H : Pat} (h : Valid H) :
    Raw.case (shadow H base)=.M ∧ M (shadow H base)=some (leaf (host (canonical H))) := by
  have cv := base_shadow_copy h
  refine ⟨?_,?_⟩
  · rw [shadow_base_eq] at cv ⊢
    apply copied_nonNative_M (leaf_valid (leaf_valid h)).base_len _ cv
    intro e
    have k := congrArg (fun xs : Row=>xs.headD 0) e
    change off H=0 at k
    unfold off at k;omega
  · change (copied (shadow H base)).map canonical=_
    rw [cv,Option.map_some,leaf_canonical (show Valid (host H) from leaf_valid (leaf_valid h)),host_canonical h]

theorem close_M_any {H : Pat} (h : Valid H) :
    M (close H)=some (shadow (canonical H) (canonical H)) := by
  change (copied (close H)).map canonical=_
  rw [close_copy h,Option.map_some,shadow_canonical_any h h]

#print axioms shadow_canonical_any
#print axioms shadow_M_any
#print axioms shadow_node_M_any
#print axioms close_M_any
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega

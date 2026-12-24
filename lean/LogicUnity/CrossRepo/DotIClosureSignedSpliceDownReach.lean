
import LogicUnity.CrossRepo.DotIClosureSignedSpliceArrays
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeFirstHeads
import LogicUnity.CrossRepo.ImageCoreCofinalLiftSprays

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureEdgeLifetime
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c q : Ω} {xs : List Ω} {l k : ℕ}
variable {U : Ultrafilter (Ω→Ω)}

/-- Native reach from the actual named head to every proper label. -/
theorem fact_head_reach {z : Ω} (T : Fact xs l)
    (len : l+2≤xs.length) (hd : xs.head?=some b) (hz : z∈xs.dropLast) :
    Reach b z := by
  have R := reach_member T len hz
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  rwa [hd] at R

/-- In the downward block, a source with true external proper label
forces the threshold itself to reach the entire stage. This uses
actual signed copies with arbitrary fixed low parameters, not
arbitrary finite positive subdiagrams. -/
theorem down_true_reach (v : SignedLimit b S U) (ab : a<b) (bS : b<S)
    (bc : b<c) (down : ∀ z<c,∀ᶠ f in U.toFilter,f z<b)
    (len : l+2≤xs.length) (hd : xs.head?=some b)
    (external : q∈xs.dropLast) (qS : S≤q) (T : Fact xs l) :
    Reach b S := by
  classical
  apply reaches_stage reg bS.le
  intro z bz zS
  have zs : stepUp reg z<S := (le_of_not_gt ((cov_step reg z).2 zS)).lt_of_ne
    (fun eq=>stageOneI_not_covBy reg (eq ▸ cov_step reg z))
  apply reach_of_heads ab (bz.trans (cov_step reg z).1.le)
  intro t tb
  have A : ∀ᶠ f in U.toFilter, Fact (xs.map f) l :=
    (v xs.toFinset).mono fun f h=>(h.1.2.2 xs l (fun _ j=>List.mem_toFinset.mpr j)).mp T
  obtain ⟨f,C,lo,tf,hf,high⟩:=
    (A.and ((down b bc).and ((v.fix_before reg tb).and
      ((v.preserve_lt reg tb).and (v.external reg zs qS))))).exists
  have tr : t<f b := tf.symm.trans_lt hf
  have hdf : (xs.map f).head?=some (f b) := by simp [List.head?_map,hd]
  have r := fact_head_reach C (by simpa) hdf
    (by rw [←List.map_dropLast];exact List.mem_map_of_mem external)
  exact ⟨f b,tr,lo,r.trim (lo.le.trans (bz.trans (cov_step reg z).1.le)) high.le⟩

/-- In the gained-sign case the reset head is literally b and the
mixed positive row itself has an external proper label arbitrarily
late in S, so it forces the same reach. -/
theorem down_gain_reach (v : SignedLimit b S U) (bS : b<S)
    (bc : b<c) (cq : c≤q) (len : l+2≤xs.length)
    (hd : xs.head?=some b) (external : q∈xs.dropLast) (qS : S≤q)
    (T : ∀ᶠ f in U.toFilter,Fact (xs.map (spliceAt c id f)) l) :
    Reach b S := by
  classical
  apply reaches_stage reg bS.le
  intro z bz zS
  have zs : stepUp reg z<S := (le_of_not_gt ((cov_step reg z).2 zS)).lt_of_ne
    (fun eq=>stageOneI_not_covBy reg (eq ▸ cov_step reg z))
  obtain ⟨f,C,high⟩:=(T.and (v.external reg zs qS)).exists
  have hdf : (xs.map (spliceAt c id f)).head?=some b := by
    simp [List.head?_map,hd,spliceAt,bc]
  have r := fact_head_reach C (by simpa) hdf (z:=spliceAt c id f q)
    (by rw [←List.map_dropLast];exact List.mem_map_of_mem external)
  rw [spliceAt,if_neg (not_lt.mpr cq)] at r
  exact r.trim (bz.trans (cov_step reg z).1.le) high.le

/-- Once b reaches S and has just one pin at or above the cut
boundary, every genuine downward image of b in the signed limit
pins b. No fresh supply of pins is assumed. -/
theorem down_eventually_pinned (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (down : ∀ z<c,∀ᶠ f in U.toFilter,f z<b)
    (R : Reach b S) (P : ∃ p,c≤p ∧ Pin b p) :
    ∀ᶠ f in U.toFilter,Pin (f b) b := by
  obtain ⟨p,cp,w,T⟩:=P
  have A : ∀ᶠ f in U.toFilter,Fact [f b,f p,f w] 1 ∧ f p<S :=
    (v {b,p,w}).mono fun f h=>
      ⟨(h.1.2.2 [b,p,w] 1 (by simp)).mp T,h.2 _ (by simp)⟩
  refine (A.and ((down b u.lt).and (u.high p cp))).mono ?_
  rintro f ⟨⟨T',pS⟩,fb,high⟩
  exact (show Pin (f b) (f p) from ⟨_,T'⟩).ancestor fb
    (R.trim (u.lt.le.trans high) pS.le)

#print axioms fact_head_reach
#print axioms down_true_reach
#print axioms down_gain_reach
#print axioms down_eventually_pinned
end LogicUnity.CrossRepo.DotIClosureSignedSplice

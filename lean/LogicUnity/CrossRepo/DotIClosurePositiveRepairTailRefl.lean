import LogicUnity.CrossRepo.DotIClosurePositiveRepairTailRestore

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {p q r a b x y z d c:Ω}
variable {l n:ℕ} {W:List Ω} {F G H:Finset Ω} {f:Ω→Ω}

/-- Local descent claim at one roof. The witnesses of the cutoff
may use all facts below a strictly LARGER roof Z, including
every actual continuation at the current source roof z. -/
def TailDescends (b z:Ω):Prop :=
  ∀ {c r cap : Ω} {V : List Ω} {n : ℕ}, z < cap → TailCut b c cap →
    b ≤ c → c ≤ r → r ≤ z → (∀ t ∈ V, b ≤ t ∧ t < c) →
    Fact (V ++ [z]) n → Fact (V ++ [r]) n

/-- Restore ALL upper inputs in a reflection at a LOCAL tail
cut. The last proper coordinate, used as an additional fixed
test, is mapped to a strict predecessor by the actual shift
pin. Thus every cut retreat stays beyond all original pins.
The older terminal descent needed to preserve restored FACTS
is at strictly smaller source roofs. -/
theorem tail_restore_refl (ab:a⋖b) (old:OldSafe b)
    (C:TailCut b r z) (rz:r<z)
    (low:∀ t∈W,b≤t∧t<r)
    (pw:W.Pairwise (·<·)) (pos:0<l) (len:l<W.length)
    (R:Refl (BelowR Fact z) W z l)
    (ih:∀ q<z,TailDescends b q) :
    Refl (BelowR Fact r) W r l := by
  classical
  intro F FL
  obtain ⟨G,sub,gLow,track⟩:=tail_track_finset (b:=b) (fun t ht=>(FL _ ht).trans rz)
  have ne:W≠[]:=by intro e;simp [e] at len
  let v:=W.getLast ne
  let H:=insert a (insert v G)
  have va:b≤v:=(low _ (List.getLast_mem ne)).1
  have vr:v<r:=(low _ (List.getLast_mem ne)).2
  have HL:∀ t∈H,t<z:=by
    intro t ht
    simp only [H,Finset.mem_insert] at ht
    rcases ht with e|e|e
    · exact e ▸ (ab.1.trans_le va).trans vr |>.trans rz
    · exact e ▸ vr.trans rz
    exact gLow _ e
  have gs:G⊆H:=(Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have fs:=sub.trans gs
  have aH:a∈H:=by simp [H]
  have vH:v∈H:=by simp [H]
  obtain ⟨g,gb,M,fix,pin,keep⟩:=bounded_refl
    (fun t ht=>(low _ ht).2.trans rz) R HL
  have Q:PosCopy b H g:=
    ⟨M,fun t ht tb=>fix _ ht (fun k hk=>tb.trans_le (low _ hk).1),
      fun _ _ sub T=>keep _ _ T sub⟩
  have ga:g a=a:=Q.2.1 _ aH ab.1
  have high (t) (ht:t∈H) (bt:b≤t):b≤g t:=le_of_not_gt
    (fun L=>ab.2 (ga.symm.trans_lt (M _ aH _ ht (ab.1.trans_le bt))) L)
  have gv:g v<v:=by
    let i:=W.length-1-l
    have iv:i+l=W.length-1:=by dsimp [i];omega
    have vi:i+l<W.length:=by omega
    have il:i<W.length:=by omega
    have e:W[i+l]'vi=v:=by
      dsimp [v]
      rw [List.getLast_eq_getElem ne]
      simp only [iv]
    have Y:W[i+l]?=some v:=by rw [List.getElem?_eq_getElem vi,e]
    have X:W[i]?=some W[i]:=List.getElem?_eq_getElem il
    have eq:g v=W[i]:=pin i _ _ X Y vH
    exact eq.trans_lt (e ▸ (List.pairwise_iff_getElem.mp pw i (i+l) _ _ (by omega)))
  have tracksG:=track g (posCopy_mono_subset Q gs) (fun t ht=>gb _ (gs ht))
    (fun t ht=>high _ (gs ht))
  have tracks:TailTracks b z F H g:=by
    intro t ht bt
    obtain ⟨a,ag,A,L⟩:=tracksG _ ht bt
    exact ⟨a,gs ag,A,L⟩
  obtain ⟨c,vc,cr,K,small,upper⟩:=tracks.pull Q fs vH va gv vr C
    (fun t ht L=>((FL _ ht).not_ge L).elim)
  let h:Ω→Ω:=fun t=>if t<c then g t else t
  have bc:b≤c:=va.trans vc.le
  have Q':PosCopy b F h:=tail_preserve_high old K bc Q fs
    (fun t ht=>(FL _ ht).trans rz) gb small upper high
    (fun y hy cy V n vl T=>ih (g y) (gb _ (fs hy)) (gb _ (fs hy)) K bc cy (upper _ hy cy) vl T)
  have hsmall (t) (ht:t∈F):h t<r:=by
    by_cases tc:t<c
    · exact (if_pos tc).trans_lt ((small _ ht tc).trans_le cr)
    exact (if_neg tc).trans_lt (FL _ ht)
  have maxW:∀ t∈W,t≤v:=by
    intro t ht
    obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp ht
    dsimp [v]
    rw [List.getLast_eq_getElem ne]
    exact low_of_at pw _ (by omega) le_rfl
  refine ⟨h,Q'.1,?_,?_,?_⟩
  · intro t ht L
    have tc:t<c:=(L _ (List.getLast_mem ne)).trans vc
    exact (if_pos tc).trans (fix _ (fs ht) L)
  · intro j x y X Y hy
    have yc:y<c:=(maxW _ (List.mem_of_getElem? Y)).trans_lt vc
    exact (if_pos yc).trans (pin _ _ _ X Y (fs hy))
  · intro V m T onF
    refine ⟨Q'.2.2 _ _ onF T.1,?_⟩
    intro t ht
    obtain ⟨s,sm,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? ht)
    exact hsmall _ (onF _ sm)

#print axioms tail_restore_refl
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
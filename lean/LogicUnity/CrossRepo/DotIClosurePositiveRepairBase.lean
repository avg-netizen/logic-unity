import LogicUnity.CrossRepo.DotIClosureTerminalGameStageCap
import LogicUnity.CrossRepo.GeminiClosureIObstructions

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b c d p q r z:Ω} {F G:Finset Ω} {U:Ultrafilter (Ω→Ω)} {f:Ω→Ω}
variable {W xs:List Ω} {l:ℕ}

/-- Positive rather than signed finite-copy limit. This is the
correct supply at the first POSITIVE failing parameter, which
can be later than the first signed failure. -/
def PositiveLimit (b s:Ω) (U:Ultrafilter (Ω→Ω)) : Prop :=
  ∀ F:Finset Ω,∀ᶠ f in U.toFilter,PosCopy b F f∧∀ z∈F,f z<s

theorem positiveLimit_iff : PosCovers b c ↔ ∃ U,PositiveLimit b c U :=
  ⟨simultaneous _ (fun sub H=>⟨posCopy_mono_subset H.1 sub,fun _ hz=>H.2 _ (sub hz)⟩),
    fun ⟨_,H⟩ F=>(H F).exists⟩

theorem PositiveLimit.high_boundary (v:PositiveLimit b S U)
    (N:¬PosCoreI p) (pb:p≤b) :
    ∀ᶠ f in U.toFilter,reachBound reg p≤f (reachBound reg p) := by
  classical
  let B:=reachBound reg p
  have ⟨pB,stop⟩:=reachBound_global_mem reg N
  have Nlocal:¬Local p p B:=fun K=>stop ⟨pB.le,K⟩
  unfold Local at Nlocal
  push Not at Nlocal
  obtain ⟨G,small,W⟩:=Nlocal
  refine (v (insert B G)).mono ?_
  intro f H
  by_contra! short
  have cp:PosCopy p G f:=posCopy_mono_param pb (posCopy_mono_subset H.1 (Finset.subset_insert _ _))
  have high (x) (hx:x∈G):f x<f B:=
    H.1.1 _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self _ _) (small _ hx)
  by_cases fp:f B≤p
  · obtain ⟨x,hx,L⟩:=W f cp
    exact (high x hx).trans_le fp |>.not_ge L
  have R:Reach p (f B):=(global_reach_iff reg N).mpr ⟨(not_le.mp fp).le,short⟩
  obtain ⟨g,K,L⟩:=R.2 (G.image f) (by
    intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact high x hx)
  have sub (x) (hx:x∈G):f x∈G.image f:=Finset.mem_image_of_mem _ hx
  obtain ⟨x,hx,Q⟩:=W (g∘f) (posCopy_comp le_rfl cp sub K)
  exact (L _ (sub _ hx)).not_ge Q

theorem PositiveLimit.high_side (v:PositiveLimit b S U)
    (N:¬PosCoreI p) (pb:p≤b) (Bq:reachBound reg p≤q) :
    ∀ᶠ f in U.toFilter,reachBound reg p≤f q := by
  rcases Bq.eq_or_lt with e|e
  · exact e ▸ v.high_boundary reg N pb
  refine ((v.high_boundary reg N pb).and (v {reachBound reg p,q})).mono ?_
  intro f ⟨H,M,_⟩
  exact H.trans (M.1 _ (by simp) _ (by simp) e).le

theorem core_of_positive_cover_reach (R:Reach p q) (C:PosCovers p q) : PosCoreI p := by
  intro F
  obtain ⟨f,J,B⟩:=C F
  obtain ⟨g,K,D⟩:=R.2 (F.image f) (by
    intro z hz;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz;exact B _ hy)
  have sub (z) (hz:z∈F):f z∈F.image f:=Finset.mem_image_of_mem _ hz
  exact ⟨g∘f,posCopy_comp le_rfl J sub K,fun _ hz=>D _ (sub _ hz)⟩

theorem component_internal_positive (C:PosCovers b S) (N:¬PosCoreI b) (bs:b<S) :
    ∃ r,RelativeRoot r ∧ Reach r b ∧ b<reachBound reg r ∧ reachBound reg r<S := by
  obtain ⟨R,H⟩:=relativeRoot_spec N
  let r:=relativeRoot b N
  have C':PosCovers r S:=posCovers_mono_left H.1 C
  have no:¬Reach r S:=fun P=>R.1 (core_of_positive_cover_reach P C')
  have le:=reachBound_global_le reg R.1 (H.1.trans bs.le) no
  have lt:reachBound reg r<S:=le.lt_of_ne (fun e=>by
    obtain ⟨m,_,Q⟩:=exists_global_reachMax reg R.1
    exact stageOneI_not_covBy reg (e ▸ Q))
  exact ⟨r,R,H,((global_reach_iff reg R.1).mp H).2,lt⟩

/-- A genuinely positive failure; no assumption of signed
copyability at the parameter below the failed successor. -/
def PositiveDenied (b:Ω) (F:Finset Ω) : Prop :=
  ∀ f,PosCopy (stepUp reg b) F f→(∀ z∈F,f z<S)→False

/-- The one-sided analogue of the mixed-sign failure. Unlike
Changed it requires the source row to be genuinely positive. -/
def PositiveLoss (c:Ω) (xs:List Ω) (l:ℕ) (f:Ω→Ω) : Prop :=
  Fact xs l ∧ ¬Fact (xs.map (spliceAt c id f)) l

theorem PositiveDenied.error (N:PositiveDenied reg b F) (bc:b<c) (cs:c<S)
    (P:PosCopy b F f) (L:∀ z∈F,f z<S) (H:∀ z∈F,c≤z→c≤f z) :
    ∃ xs l,SplitRow F b c xs l∧PositiveLoss c xs l f := by
  classical
  by_contra! K
  let h:=spliceAt c id f
  have mono:∀ x∈F,∀ y∈F,x<y→h x<h y:=by
    intro x hx y hy xy
    by_cases xc:x<c <;> by_cases yc:y<c
    · simpa [h,spliceAt,xc,yc] using xy
    · simp only [h,spliceAt,xc,yc,if_pos,if_false,id_eq]
      exact xc.trans_le (H y hy (le_of_not_gt yc))
    · exact (xc (xy.trans yc)).elim
    · simpa [h,spliceAt,xc,yc] using P.1 _ hx _ hy xy
  apply N h
  · refine ⟨mono,?_,?_⟩
    · intro z hz zB
      have zc:z<c:=zB.trans_le (le_of_not_gt ((cov_step reg b).2 bc))
      exact if_pos zc
    · intro zs n onF T
      by_cases upper:∃ z∈zs,c≤z
      · by_cases low:∃ z∈zs,b≤z∧z<c
        · by_cases len:n+2≤zs.length
          · by_contra no
            exact K zs n ⟨onF,(fact_shape T).1,len,low,upper⟩ ⟨T,no⟩
          have nt:zs.length<n+2:=by omega
          have nt':(zs.map h).length<n+2:=by simpa
          exact (fact_iff_shape_of_len_lt nt').mpr
            ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape T))
        · have eq:zs.map h=zs.map f:=List.map_congr_left (fun z hz=>by
            by_cases zc:z<c
            · exact (if_pos zc).trans (P.2.1 _ (onF _ hz)
                (lt_of_not_ge fun B=>low ⟨z,hz,B,zc⟩)).symm
            · exact if_neg zc)
          rw [eq]
          exact P.2.2 _ _ onF T
      · have eq:zs.map h=zs:=(List.map_congr_left (g:=id) (fun z hz=>if_pos
          (lt_of_not_ge fun cz=>upper ⟨z,hz,cz⟩))).trans (List.map_id _)
        exact eq.symm ▸ T
  · intro z hz
    by_cases zc:z<c
    · simpa [h,spliceAt,zc] using zc.trans cs
    · simpa [h,spliceAt,zc] using L z hz

theorem uniform_positive_error (v:PositiveLimit b S U) (N:PositiveDenied reg b F)
    (bc:b<c) (cs:c<S) (H:∀ z,c≤z→∀ᶠ f in U.toFilter,c≤f z) :
    ∃ xs l,SplitRow F b c xs l ∧ ∀ᶠ f in U.toFilter,PositiveLoss c xs l f := by
  classical
  by_contra! e
  let A:=(F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have t:∀ᶠ f in U.toFilter,∀ i∈A,SplitRow F b c i.1 i.2→¬PositiveLoss c i.1 i.2 f:=by
    refine (eventually_all_finset A).mpr ?_
    intro i hi
    by_cases J:SplitRow F b c i.1 i.2
    · exact (e _ _ J).mono fun _ K _=>K
    exact Eventually.of_forall (fun _ Q=>(J Q).elim)
  have high:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=by
    refine (eventually_all_finset F).mpr ?_
    intro z hz
    by_cases cz:c≤z
    · exact (H z cz).mono (fun _ Q _=>Q)
    exact Eventually.of_forall (fun _ Q=>(cz Q).elim)
  obtain ⟨f,⟨J,B⟩,K,L⟩:=((v F).and (high.and t)).exists
  obtain ⟨xs,l,D,M⟩:=N.error reg bc cs J B K
  exact L _ D.finite D M

#print axioms positiveLimit_iff
#print axioms PositiveLimit.high_boundary
#print axioms PositiveLimit.high_side
#print axioms core_of_positive_cover_reach
#print axioms component_internal_positive
#print axioms PositiveDenied.error
#print axioms uniform_positive_error
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

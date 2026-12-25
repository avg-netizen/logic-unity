import LogicUnity.CrossRepo.DotIClosurePositiveRepairLeast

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
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
variable {xs:List Ω} {l:ℕ}
include reg

/-- KEY GLOBAL STAGE LAW. At ANY least positive parameter stage,
a proper predecessor reaching the stage is necessarily a
positive core strictly below its parameter. This does not
assume the stage itself is a positive core or below the first
positive core. -/
theorem reach_posNext_global (small:(Set.Iio b).Countable)
    (pc:p<posNext b) (R:Reach p (posNext b)) :
    p<b∧PosCoreI p := by
  let C:=posNext b
  have cover:PosCovers b C:=(posNext_spec reg small).2.1
  have pb:p<b:=lt_of_not_ge fun bp=>by
    have K:PosCovers b p:=by
      intro F
      obtain ⟨f,J,L⟩:=cover F
      obtain ⟨g,H,M⟩:=R.2 (F.image f) (by
        intro z hz;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
        exact L _ hw)
      have sub (z) (hz:z∈F):f z∈F.image f:=Finset.mem_image_of_mem _ hz
      exact ⟨g∘f,posCopy_comp le_rfl J sub (posCopy_mono_param bp H),fun _ hz=>M _ (sub _ hz)⟩
    exact pc.not_ge ((posNext_spec reg small).2.2.1 _ K)
  exact ⟨pb,core_of_positive_cover_reach R (posCovers_mono_left pb.le cover)⟩

theorem posNext_relative_root_or_core (small:(Set.Iio b).Countable) :
    PosCoreI (posNext b)∨RelativeRoot (posNext b) := by
  by_cases C:PosCoreI (posNext b)
  · exact .inl C
  exact .inr ⟨C,fun p pc N R=>N (reach_posNext_global reg small pc R).2⟩

/-- Every bounded noncore component finishes strictly below
every positive parameter stage it starts below. Thus a positive
stage cannot sit inside a noncore reach interval or at its
successor wall. -/
theorem reachBound_before_posNext (small:(Set.Iio b).Countable)
    (N:¬PosCoreI p) (pc:p<posNext b) :
    reachBound reg p<posNext b := by
  have no:¬Reach p (posNext b):=fun R=>N (reach_posNext_global reg small pc R).2
  have le:=reachBound_global_le reg N pc.le no
  exact le.lt_of_ne (fun eq=>by
    obtain ⟨m,_,E⟩:=exists_global_reachMax reg N
    exact posNext_not_covBy reg small (eq ▸ E))

/-- In any true mixed row crossing a positive stage in a proper
coordinate, the original head must be an OLD positive core. -/
theorem row_cross_posNext (small:(Set.Iio b).Countable)
    (T:Fact xs l) (len:l+2≤xs.length) (hd:xs.head?=some p)
    (pc:p<posNext b) (Z:z∈xs.dropLast) (cz:posNext b≤z) :
    p<b∧PosCoreI p :=
  reach_posNext_global reg small pc ((fact_head_reach T len hd Z).trim pc.le cz)

/-- A nontrivial positive stage that is not core has a whole
final band with no core points (and no native cuts). Its
relative noncore components all end strictly inside it. -/
theorem noncore_positive_band (small:(Set.Iio b).Countable)
    (N:¬PosCoreI (posNext b)) (bt:b≤t) (tc:t<posNext b) :
    ¬PosCoreI t∧¬Cut t∧reachBound reg t<posNext b := by
  have no:¬PosCoreI t:=fun P=>tc.not_ge ((posNext_spec reg small).2.2.1 _ (posCovers_mono_left bt P))
  have cut:¬Cut t:=fun T=>N (core_after_cut reg small T bt tc)
  exact ⟨no,cut,reachBound_before_posNext reg small no tc⟩

/-- Consequence at every relative-component end in the final
band: an actual crossing proper row is necessarily headed
by a positive core STRICTLY BELOW the parameter. No finite
width bound is imposed. -/
theorem noncore_stage_core_crossings (small:(Set.Iio b).Countable)
    (N:¬PosCoreI (posNext b)) (bt:b≤t) (tc:t<posNext b) :
    ∃ c,t<c∧c<posNext b∧RelativeRoot c ∧
      ∃ p xs l z,p<b∧PosCoreI p∧xs.head?=some p∧
        Fact xs l∧l+2≤xs.length∧z∈xs.dropLast∧c≤z := by
  obtain ⟨T,_,_⟩:=noncore_positive_band reg small N bt tc
  obtain ⟨r,R⟩:=(component_exact reg T).exists
  -- component_exact supplies the exact relative root of t.
  let c:=reachBound reg r
  have tc':t<c:=R.2.2
  have rc:r<posNext b:=R.2.1.trans_lt tc
  have cC:c<posNext b:=reachBound_before_posNext reg small R.1.1 rc
  have cn:¬PosCoreI c:=(noncore_positive_band reg small N
    (bt.trans tc'.le) cC).1
  have CR:RelativeRoot c:=(component_end reg R.1).resolve_left cn
  have nc:¬Cut c:=(noncore_positive_band reg small N
    (bt.trans tc'.le) cC).2.1
  classical
  unfold Cut at nc
  push Not at nc
  obtain ⟨xs,l,T,len,⟨v,hv,vc⟩,z,hz,cz⟩:=nc
  have ne:xs≠[]:=by intro e;simp [e] at len
  let p:=xs.head ne
  have hd:xs.head?=some p:=List.head?_eq_some_head ne
  have pc:p<c:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    have pair:=(fact_shape T).1
    rw [e] at pair hv
    rcases List.mem_cons.mp hv with e|e
    · exact e ▸ vc
    · exact ((List.pairwise_cons.mp pair).1 _ e).trans vc
  have R':Reach p c:=(fact_head_reach T len hd hz).trim pc.le cz
  have P:PosCoreI p:=by
    by_contra no
    exact CR.2 p pc no R'
  have pb:p<b:=lt_of_not_ge fun B=>
    (noncore_positive_band reg small N B (pc.trans cC)).1 P
  exact ⟨c,tc',cC,CR,p,xs,l,z,pb,P,hd,T,len,hz,cz⟩

#print axioms reach_posNext_global
#print axioms posNext_relative_root_or_core
#print axioms reachBound_before_posNext
#print axioms row_cross_posNext
#print axioms noncore_positive_band
#print axioms noncore_stage_core_crossings
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

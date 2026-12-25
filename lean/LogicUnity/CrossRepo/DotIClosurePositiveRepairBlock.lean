import LogicUnity.CrossRepo.DotIClosurePositiveRepairGuards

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

theorem PositiveLimit.fix_before {s:Ω} (v:PositiveLimit b s U) (xb:x<b) :
    SendsTo U x x := (v {x}).mono fun _ J=>J.1.2.1 _ (by simp) xb

theorem positive_step_iff_limit : PosCovers (stepUp reg b) S ↔
    ∃ U,PositiveLimit b S U∧SendsTo U b b := by
  constructor
  · intro C
    obtain ⟨U,v⟩:=positiveLimit_iff.mp C
    exact ⟨U,fun F=>(v F).mono fun _ K=>⟨posCopy_mono_param (cov_step reg b).1.le K.1,K.2⟩,
      v.fix_before (cov_step reg b).1⟩
  rintro ⟨U,v,J⟩ F
  obtain ⟨f,⟨P,L⟩,E⟩:=((v F).and J).exists
  refine ⟨f,⟨P.1,?_,P.2.2⟩,L⟩
  intro z hz Z
  rcases lt_trichotomy z b with l|rfl|l
  · exact P.2.1 _ hz l
  · exact E
  exact ((cov_step reg b).2 l Z).elim

theorem PositiveLimit.root_le (v:PositiveLimit b S U) : b≤pullBound reg U b := by
  by_contra! L
  obtain ⟨f,E,J⟩:=((v.fix_before L).and (v {pullBound reg U b})).exists
  have M:pullBound reg U b<S:=E.symm.trans_lt (J.2 _ (by simp))
  obtain ⟨f,E,B⟩:=((v.fix_before L).and (v.pull_high reg M le_rfl)).exists
  exact L.not_ge (B.trans_eq E)

/-- In the minimal positive semigroup, the predecessor itself is
core iff the inverse threshold of that predecessor is the very
endpoint S. Thus the noncore case has a genuine internal split. -/
theorem MinimalPositive.core_iff_root_endpoint (v:MinimalPositive b S U)
    (small:(Set.Iio b).Countable) (bs:b<S) :
    PosCoreI b ↔ pullBound reg U b=S := by
  constructor
  · intro C
    apply (pullBound_le reg U b).antisymm
    apply le_of_not_gt
    intro H
    have Q:=v.range_lt_posNext reg small (v.proj reg b) H
    have eq:posNext b=b:=(posNext_eq_iff reg small).mpr C
    rw [eq] at Q
    exact Q.not_ge (v.free.1.root_le reg)
  · intro eq
    intro F
    obtain ⟨f,P,L⟩:=(v.free.1 F).exists
    let G:=F.image f
    have gLow:∀ z∈G,z<pullBound reg U b:=by
      intro z hz
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
      exact (L _ hw).trans_eq eq.symm
    have high:∀ᶠ g in U.toFilter,∀ z∈G,g z<b:=
      (eventually_all_finset G).mpr (fun z hz=>pullBound_low reg (gLow _ hz))
    obtain ⟨g,⟨K,_⟩,J⟩:=((v.free.1 G).and high).exists
    have sub (z) (hz:z∈F):f z∈G:=Finset.mem_image_of_mem _ hz
    exact ⟨g∘f,posCopy_comp le_rfl P sub K,fun _ hz=>J _ (sub _ hz)⟩

/-- Noncore first positive step: one actual positive minimal
limit has a bounded upward or downward reset interval. The
downward endpoint is a fixed point of the inverse retraction. -/
theorem MinimalPositive.block (v:MinimalPositive b S U)
    (small:(Set.Iio b).Countable) (bs:b<S) (N:¬PosCoreI b)
    (fail:¬PosCovers (stepUp reg b) S) : ∃ c,b<c∧c<S∧
      (∀ z,c≤z→∀ᶠ f in U.toFilter,c≤f z)∧
      ((c=stepUp reg b∧∀ᶠ f in U.toFilter,b<f b)∨
      (c=pullBound reg U b∧pullBound reg U c=c∧
        ∀ z<c,∀ᶠ f in U.toFilter,f z<b)) := by
  have nf:¬PosRigidOver b b:=fun R=>fail ((positive_step_iff_limit reg).mpr
    ⟨U,v.free.1,v.free.1.rigid R⟩)
  have drift:=v.free.2 b nf b
  rcases U.em (fun f=>f b<b) with down|up
  · let c:=pullBound reg U b
    have bc:b<c:=(v.free.1.pull_test reg bs).mpr down
    have cs:c<S:=(pullBound_le reg U b).lt_of_ne (fun E=>N
      ((v.core_iff_root_endpoint reg small bs).mpr E))
    have fix:pullBound reg U c=c:=v.proj reg b
    refine ⟨c,bc,cs,fun z cz=>v.free.1.pull_high reg (fix.symm ▸ cs) (fix.symm ▸ cz),
      .inr ⟨rfl,fix,fun _ l=>pullBound_low reg l⟩⟩
  have rise:∀ᶠ f in U.toFilter,b<f b:=(up.and drift).mono fun _ J=>
    (le_of_not_gt J.1).lt_of_ne (Ne.symm J.2)
  have cb:stepUp reg b<S:=(le_of_not_gt ((cov_step reg b).2 bs)).lt_of_ne
    (fun E=>stageOneI_not_covBy reg (E ▸ cov_step reg b))
  refine ⟨_,(cov_step reg b).1,cb,?_,.inl ⟨rfl,rise⟩⟩
  intro z cz
  refine (rise.and (v.free.1 {b,z})).mono ?_
  intro f ⟨R,P,_⟩
  exact (le_of_not_gt ((cov_step reg b).2 R)).trans
    (P.1 _ (by simp) _ (by simp) ((cov_step reg b).1.trans_le cz)).le

#print axioms positive_step_iff_limit
#print axioms PositiveLimit.root_le
#print axioms MinimalPositive.core_iff_root_endpoint
#print axioms MinimalPositive.block
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

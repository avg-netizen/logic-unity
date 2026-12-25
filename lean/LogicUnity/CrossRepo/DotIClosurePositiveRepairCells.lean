import LogicUnity.CrossRepo.DotIClosurePositiveRepairRigidLower
import LogicUnity.CrossRepo.ImageCoreCrossingRoofCells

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
local notation "S" => stageOneI reg
variable {p q r a b x y z d:Ω} {U V:Ultrafilter (Ω→Ω)}
variable {l n:ℕ} {W:List Ω}

theorem PositiveLimit.roof_iff (v:PositiveLimit a S U):
    imageRoof reg U x≤q ↔ ∀ᶠ f in U.toFilter,f x<q := by
  refine ⟨fun k=>(v.roof_low reg x).mono fun _ l=>l.trans_le k,?_⟩
  intro e
  exact wellFounded_lt.min_le (s:={q:Ω|S≤q∨∀ᶠ f in U.toFilter,f x<q}) (Or.inr e)

theorem PositiveLimit.adjoint (v:PositiveLimit a S U) (xs:x<S):
    imageRoof reg U x≤q ↔ x<pullBound reg U q :=
  (v.roof_iff reg).trans (v.pull_test reg xs).symm

theorem PositiveLimit.roof_mono (v:PositiveLimit a S U):Monotone (imageRoof reg U) := by
  intro x y t
  rcases t.eq_or_lt with rfl|l
  · exact le_rfl
  exact (v.roof_iff reg).mpr (((v {x,y}).and (v.roof_low reg y)).mono fun _ k=>
    (k.1.1.1 _ (by simp) _ (by simp) l).trans k.2)

theorem PositiveLimit.roof_rigid (v:PositiveLimit a S U) (R:PosRigidOver a x):
    imageRoof reg U x=stepUp reg x := by
  obtain ⟨_,e,k⟩:=((v.rigid R).and (v.roof_low reg x)).exists
  have l:x < imageRoof reg U x:=e.symm.trans_lt k
  exact ((v.roof_iff reg).mpr ((v.rigid R).mono fun _ t=>t.trans_lt (cov_step reg x).1)).antisymm
    (le_of_not_gt fun h=>(cov_step reg x).2 l h)

theorem PositiveLimit.pull_rigid (v:PositiveLimit a S U) (h:PosRigidOver a x):
    pullBound reg U x=x∧pullBound reg U (stepUp reg x)=stepUp reg x := by
  obtain ⟨_,e,_,l⟩:=((v.rigid h).and (v {x})).exists
  have xs:=e.symm.trans_lt (l x (by simp))
  have u:pullBound reg U x≤x:=le_of_not_gt fun k=>
    let ⟨_,j,m⟩:=((v.rigid h).and (pullBound_low reg k)).exists
    m.ne j
  have p:x<pullBound reg U (stepUp reg x):=(v.adjoint reg xs).mp (v.roof_rigid reg h).le
  constructor
  · apply u.eq_of_not_lt
    intro k
    obtain ⟨f,g,i,m,_⟩:=((v.pull_high reg (k.trans xs) le_rfl).and
      ((v.rigid h).and (v {x,pullBound reg U x}))).exists
    exact g.not_gt ((m.1 _ (by simp) _ (by simp) k).trans_eq i)
  apply le_antisymm _ (le_of_not_gt ((cov_step reg _).2 p))
  by_contra! k
  obtain ⟨f,t,i,m,_⟩:=((pullBound_low reg k).and ((v.rigid h).and (v {x,stepUp reg x}))).exists
  exact (cov_step reg x).2 (i.symm.trans_lt (m.1 _ (by simp) _ (by simp) (cov_step reg _).1)) t

theorem FreePositiveLimit.jump_iff (v:FreePositiveLimit a S U):
    pullBound reg U x<pullBound reg U (stepUp reg x) ↔ PosRigidOver a x := by
  refine ⟨fun k=>?_,fun R=>by rw [(v.1.pull_rigid reg R).1,(v.1.pull_rigid reg R).2];exact (cov_step reg _).1⟩
  let y:=pullBound reg U x
  have e:SendsTo U y x:=((v.1.pull_high reg (k.trans_le (pullBound_le reg _ _)) le_rfl).and
    (pullBound_low reg k)).mono fun _ l=>
      (le_of_not_gt (fun m=>(cov_step reg x).2 m l.2)).antisymm l.1
  have h:PosRigidOver a y:=by
    by_contra! t
    obtain ⟨_,j,i⟩:=(e.and (v.2 _ t x)).exists
    exact i j
  obtain ⟨_,j,i⟩:=(e.and (v.1.rigid h)).exists
  exact (i.symm.trans j) ▸ h

theorem FreePositiveLimit.flat_iff (v:FreePositiveLimit a S U):
    pullBound reg U x=pullBound reg U (stepUp reg x) ↔ ¬PosRigidOver a x := by
  rw [←v.jump_iff reg]
  exact ⟨fun e=>e.not_lt,(pullBound_monotone reg U (cov_step reg x).1.le).eq_of_not_lt⟩

theorem FreePositiveLimit.roof_limit (v:FreePositiveLimit a S U) (N:¬PosRigidOver a x) (y:Ω):
    ¬y⋖imageRoof reg U x := by
  intro cov
  obtain ⟨f,h,m,l⟩:=((imageRoof_high reg cov.1).and ((v.1.roof_low reg x).and (v.2 x N y))).exists
  exact cov.2 (h.lt_of_ne (Ne.symm l)) m

theorem FreePositiveLimit.roof_tail (v:FreePositiveLimit a S U) (N:¬PosRigidOver a x)
    (t:imageRoof reg U x>y) : ∀ᶠ f in U.toFilter,y<f x :=
  ((imageRoof_high reg t).and (v.2 x N y)).mono fun _ j=>j.1.lt_of_ne (Ne.symm j.2)

theorem MinimalPositive.next_fixed (v:MinimalPositive a S U) (xs:x<S):
    x<pullBound reg U (imageRoof reg U x)∧imageRoof reg U x≤pullBound reg U (imageRoof reg U x)∧
      ∀ y,x<y→pullBound reg U y=y→pullBound reg U (imageRoof reg U x)≤y := by
  have k:=(v.free.1.adjoint reg xs).mp (le_refl (imageRoof reg U x))
  refine ⟨k,(v.free.1.adjoint reg xs).mpr (k.trans_eq (v.proj reg _).symm),fun y l j=>?_⟩
  exact (pullBound_monotone reg U ((v.free.1.adjoint reg xs).mpr (l.trans_eq j.symm))).trans_eq j

theorem PositiveLimit.same_roof (v:PositiveLimit a S U) (k:x≤y)
    (l:y<pullBound reg U (imageRoof reg U x)) : imageRoof reg U y=imageRoof reg U x :=
  ((v.adjoint reg (l.trans_le (pullBound_le reg _ _))).mpr l).antisymm (v.roof_mono reg k)

/-- At the first positive failing predecessor, the entire first
open inverse cell is a genuine flexible block. Its right
boundary is the least fixed point strictly above b and ALL
points in the block have one common true limit image roof.
This strengthens merely knowing some reset boundary. -/
theorem MinimalPositive.first_failure_cell (v:MinimalPositive b S U)
    (bs:b<S) (N:¬PosCovers (stepUp reg b) S) :
    let D:=imageRoof reg U b
    let C:=pullBound reg U D
    b<C∧D≤C∧pullBound reg U C=C∧
    (∀ y,b<y→pullBound reg U y=y→C≤y)∧
    (∀ y,¬y⋖D)∧
    ∀ y,b≤y→y<C→¬PosRigidOver b y∧imageRoof reg U y=D∧
      (∀ t<D,∀ᶠ f in U.toFilter,t<f y) := by
  let D:=imageRoof reg U b
  let C:=pullBound reg U D
  have nb:¬PosRigidOver b b:=fun J=>N ((positive_step_iff_limit reg).mpr
    ⟨U,v.free.1,v.free.1.rigid J⟩)
  obtain ⟨bc,dc,min⟩:=v.next_fixed reg bs
  have fix:pullBound reg U C=C:=v.proj reg D
  refine ⟨bc,dc,fix,min,v.free.roof_limit reg nb,?_⟩
  intro y by' yc
  have N':¬PosRigidOver b y:=by
    intro R
    by_cases e:y=b
    · exact nb (e ▸ R)
    exact yc.not_ge (min y (by'.lt_of_ne (Ne.symm e)) (v.free.1.pull_rigid reg R).1)
  have eq:imageRoof reg U y=D:=v.free.1.same_roof reg by' yc
  exact ⟨N',eq,fun t td=>v.free.roof_tail reg N' (eq.symm ▸ td)⟩

#print axioms PositiveLimit.roof_iff
#print axioms PositiveLimit.adjoint
#print axioms FreePositiveLimit.flat_iff
#print axioms MinimalPositive.first_failure_cell
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
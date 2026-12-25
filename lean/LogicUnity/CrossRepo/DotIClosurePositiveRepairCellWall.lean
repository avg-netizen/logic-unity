import LogicUnity.CrossRepo.DotIClosurePositiveRepairCells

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

/-- One actual row with fixed noncore head bounds the image
roof of EVERY earlier proper point. The row itself may have
arbitrary width, and b need not be one of its coordinates. -/
theorem PositiveLimit.roof_bounded_by_fixed_head (v:PositiveLimit b S U)
    (N:¬PosCoreI p) (pb:p<b)
    (T:Fact W l) (len:l+2≤W.length) (hd:W.head?=some p)
    (Z:z∈W.dropLast) (bz:b≤z) :
    imageRoof reg U b≤reachBound reg p := by
  classical
  apply (v.roof_iff reg).mpr
  let F:=insert b W.toFinset
  refine (v F).mono ?_
  intro f K
  have P:=K.1
  have sub:∀ x∈W,x∈F:=fun x hx=>Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
  have fp:f p=p:=P.2.1 _ (sub _ (List.mem_of_head? hd)) pb
  have T':Fact (W.map f) l:=P.2.2 _ _ sub T
  have hd':(W.map f).head?=some p:=by simp [List.head?_map,hd,fp]
  have m:f z∈(W.map f).dropLast:=by
    rw [←List.map_dropLast]
    exact List.mem_map_of_mem Z
  have B:=((global_reach_iff reg N).mp (fact_head_reach T' (by simpa using len) hd' m)).2
  rcases bz.eq_or_lt with e|lt
  · exact e.symm ▸ B
  exact (P.1 _ (by simp [F]) _ (sub _ (List.mem_of_mem_dropLast Z)) lt).trans B

/-- Stronger wall constraint on the exact positive minimal
cell: whenever an OLD noncore head has an actual row passing
through b (or a later proper point), the common limit image
roof lies strictly below that head's successor wall, and the
ENTIRE first flexible cell ends no later than the wall. -/
theorem MinimalPositive.cell_inside_fixed_wall (v:MinimalPositive b S U)
    (bs:b<S) (fail:¬PosCovers (stepUp reg b) S)
    (N:¬PosCoreI p) (pb:p<b)
    (T:Fact W l) (len:l+2≤W.length) (hd:W.head?=some p)
    (Z:z∈W.dropLast) (bz:b≤z) :
    imageRoof reg U b<reachBound reg p ∧
    pullBound reg U (imageRoof reg U b)≤reachBound reg p := by
  let D:=imageRoof reg U b
  let C:=pullBound reg U D
  have H:=v.first_failure_cell reg bs fail
  have Dle:D≤reachBound reg p:=v.free.1.roof_bounded_by_fixed_head reg N pb T len hd Z bz
  obtain ⟨m,_,cov⟩:=exists_global_reachMax reg N
  have DB:D<reachBound reg p:=Dle.lt_of_ne fun e=>H.2.2.2.2.1 _ (e.symm ▸ cov)
  have CB:C≤reachBound reg p:=le_of_not_gt fun L=>by
    obtain ⟨f,lo,hi⟩:=((pullBound_low reg L).and (v.free.1.high_boundary reg N pb.le)).exists
    exact hi.not_gt (lo.trans DB)
  exact ⟨DB,CB⟩

/-- Upward drift in such an old bounded component needs a
genuine full omega-band before its wall. No finite-offset
tail of the original native component can support the first
positive failure. This is an arbitrary finite-distance
exclusion, not a finite set of test examples. -/
theorem MinimalPositive.upward_requires_crest (v:MinimalPositive b S U)
    (bs:b<S) (fail:¬PosCovers (stepUp reg b) S)
    (up:∀ᶠ f in U.toFilter,b<f b)
    (N:¬PosCoreI p) (pb:p<b)
    (T:Fact W l) (len:l+2≤W.length) (hd:W.head?=some p)
    (Z:z∈W.dropLast) (bz:b≤z) :
    crest reg b ≤ imageRoof reg U b ∧ crest reg b<reachBound reg p := by
  have D:=v.first_failure_cell reg bs fail
  obtain ⟨f,hi,lo⟩:=(up.and (v.free.1.roof_low reg b)).exists
  have bD:b < imageRoof reg U b:=hi.trans lo
  have crest:crest reg b ≤ imageRoof reg U b:=by
    by_contra! L
    obtain ⟨n,c⟩:=before_crest L
    obtain ⟨i,_,e⟩:=run_index bD c
    exact D.2.2.2.2.1 _ (e ▸ run_cov reg b i)
  exact ⟨crest,crest.trans_lt (v.cell_inside_fixed_wall reg bs fail N pb T len hd Z bz).1⟩

/-- Downward drift actually yields a native Reach from the
failed predecessor to the least fixed cell end, not just
some unspecified positive cover. Its roof is exactly b. -/
theorem MinimalPositive.downward_cell_reach (v:MinimalPositive b S U)
    (bs:b<S) (fail:¬PosCovers (stepUp reg b) S)
    (down:∀ᶠ f in U.toFilter,f b<b) :
    imageRoof reg U b=b∧Reach b (pullBound reg U b) := by
  have le:imageRoof reg U b≤b:=(v.free.1.roof_iff reg).mpr down
  have eq:imageRoof reg U b=b:=le.eq_of_not_lt fun lt=>by
    obtain ⟨f,F,L,M⟩:=((v.free.1 {imageRoof reg U b,b}).and
      ((v.free.1.fix_before lt).and (v.free.1.roof_low reg b))).exists
    have C:=F.1.1 _ (by simp) _ (by simp) lt
    exact M.not_ge (L.symm.trans_lt C).le
  refine ⟨eq,⟨v.free.1.root_le reg,?_⟩⟩
  intro F low
  have E:∀ᶠ f in U.toFilter,∀ z∈F,f z<b:=
    (eventually_all_finset F).mpr fun z hz=>pullBound_low reg (low _ hz)
  obtain ⟨f,K,L⟩:=((v.free.1 F).and E).exists
  exact ⟨f,K.1,L⟩

/-- A successor failed predecessor must drift upward: its
fixed predecessor prevents any downward motion, while the
first positive failure prevents fixation. Thus the omega
wall constraint is unconditional in this case. -/
theorem MinimalPositive.successor_failure_wall (v:MinimalPositive b S U)
    (bs:b<S) (fail:¬PosCovers (stepUp reg b) S)
    {a:Ω} (ab:a⋖b)
    (N:¬PosCoreI p) (pb:p<b)
    (T:Fact W l) (len:l+2≤W.length) (hd:W.head?=some p)
    (Z:z∈W.dropLast) (bz:b≤z) :
    crest reg b<reachBound reg p := by
  have nb:¬PosRigidOver b b:=fun J=>fail ((positive_step_iff_limit reg).mpr
    ⟨U,v.free.1,v.free.1.rigid J⟩)
  have up:∀ᶠ f in U.toFilter,b<f b:=by
    refine (((v.free.1 {a,b}).and (v.free.1.fix_before ab.1)).and (v.free.2 _ nb b)).mono ?_
    intro f J
    have C:a<f b:=J.1.2.symm.trans_lt (J.1.1.1.1 _ (by simp) _ (by simp) ab.1)
    exact (le_of_not_gt (ab.2 C)).lt_of_ne (Ne.symm J.2)
  exact (v.upward_requires_crest reg bs fail up N pb T len hd Z bz).2

#print axioms PositiveLimit.roof_bounded_by_fixed_head
#print axioms MinimalPositive.cell_inside_fixed_wall
#print axioms MinimalPositive.upward_requires_crest
#print axioms MinimalPositive.downward_cell_reach
#print axioms MinimalPositive.successor_failure_wall
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
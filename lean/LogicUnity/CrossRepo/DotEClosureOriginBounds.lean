import LogicUnity.CrossRepo.DotEClosureOriginTree
import LogicUnity.CrossRepo.RoadELeast
import LogicUnity.CrossRepo.JointPinsOpusMovingRow

namespace LogicUnity.CrossRepo.DotEClosureOriginBounds
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure
  JointPinsRoom JointPinsOriginRigidity
open SubtleOmega
open SubtleReflection (HomogFor)
open RoadELeast
open DotEClosurePinOriginLimit
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Finite positive diagrams copy below the first stage for free.
No least-coordinate or least-copy theorem is used. -/
theorem positive_copy_stageOne (hreg:OmegaRegular Ω) (F:Finset Ω) :
    ∃ f,PosMap F f∧∀ z∈F,f z < (iterCore hreg 1).1 := by
  classical
  rcases F.eq_empty_or_nonempty with rfl|hne
  · exact ⟨id,PosMap.id _,by simp⟩
  obtain ⟨k,D,e,he,eF,surj,lift⟩:=exists_diagram F hne
  obtain ⟨t,ht⟩:=exists_leastTop (D:=D) ⟨e,he⟩
  obtain ⟨w,hw,hwt⟩:=ht.1
  obtain ⟨f,P,hf⟩:=lift w hw
  refine ⟨f,P,?_⟩
  intro z hz
  obtain ⟨i,rfl⟩:=surj z hz
  rw [hf i]
  have mem:w i∈Set.Iio (iterCore hreg 1).1:=by
    rw [Iio_iterCore_one_eq_leastTops hreg]
    exact Set.mem_iUnion.mpr ⟨⟨k,D⟩,t,ht,(hw.1.monotone (Fin.le_last i)).trans_eq hwt⟩
  exact mem

/-- On a normal-measure homogeneous chart, any two earlier
points and a later roof give an actual direct pin. -/
theorem chart_direct_pin {G:Set Ω}
    (charts:∀ N (X:ℕ→Ω),(∀ i j,i<j→j≤N→X i<X j)→
      (∀ i≤N,X i∈G)→HomogFor (types (Ω:=Ω)) N X)
    {s v k:Ω} (sG:s∈G) (vG:v∈G) (kG:k∈G) (sv:s<v) (vk:v<k) :
    DirectPin s v k := by
  let X:ℕ→Ω:=fun i=>if i=0 then s else if i=1 then v else k
  have inc:∀ i j,i<j→j≤2→X i<X j:=by
    intro i j ij j2
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩:
      (i=0∧j=1)∨(i=0∧j=2)∨(i=1∧j=2):=by omega
    exacts [by simpa [X] using sv,by simpa [X] using sv.trans vk,by simpa [X] using vk]
  have inG:∀ i≤2,X i∈G:=by
    intro i hi
    obtain rfl|rfl|rfl:i=0∨i=1∨i=2:=by omega
    exacts [by simpa [X] using sG,by simpa [X] using vG,by simpa [X] using kG]
  have Ch:=charts 2 X inc inG
  have E':E 1 (X∘fun i=>if i=0 then 0 else 2) (X∘fun i=>if i=0 then 1 else 2):=
    chart Ch (n:=1) (I:=fun i=>if i=0 then 0 else 2)
      (J:=fun i=>if i=0 then 1 else 2)
      (by intro i j ij jn; simp [show i=0 by omega,show j=1 by omega])
      (by intro i j ij jn; simp [show i=0 by omega,show j=1 by omega])
      (by intro i hi; interval_cases i <;> decide) (by decide)
  refine E'.congr ?_ ?_
  · intro i hi
    interval_cases i <;> simp [X,cons]
  · intro i hi
    interval_cases i <;> simp [X,cons]

/-- Normal measure gives an actually infinite family of pin
origins of a common target, arbitrarily far above any chosen
point. This is a conditional set-theoretic existence theorem
for E, not a fabricated abstract positive-relation model. -/
theorem normal_measure_infinite_origins_above (M:NormalMeasure Ω) (d:Ω) :
    ∃ v,({s:Ω|PinnedFrom d s v}).Infinite := by
  classical
  obtain ⟨G,GU,charts⟩:=chart_set M
  obtain ⟨s0,s0G,ds0⟩:=M.above GU d
  let next (z:Ω):Ω:=(M.above GU z).choose
  have nextG:∀ z,next z∈G:=fun z=>(M.above GU z).choose_spec.1
  have nextgt:∀ z,z<next z:=fun z=>(M.above GU z).choose_spec.2
  let X:ℕ→Ω:=Nat.rec s0 (fun _ s=>next s)
  have sm:StrictMono X:=strictMono_nat_of_lt_succ (fun n=>nextgt (X n))
  have XG:∀ n,X n∈G:=by
    intro n
    cases n with
    | zero=>exact s0G
    | succ n=>exact nextG (X n)
  have dX:∀ n,d<X n:=fun n=>ds0.trans_le (sm.monotone (Nat.zero_le n))
  obtain ⟨c,C⟩:=normalMeasure_omegaRegular M (Set.range X) (Set.countable_range X)
  obtain ⟨v,vG,cv⟩:=M.above GU c
  obtain ⟨k,kG,vk⟩:=M.above GU v
  have Origins:∀ n,PinnedFrom d (X n) v:=by
    intro n
    have xv: X n<v:=(C _ ⟨n,rfl⟩).trans cv
    exact ⟨dX n,xv,k,chart_direct_pin charts (XG n) vG kG xv vk⟩
  exact ⟨v,(Set.infinite_range_of_injective sm.injective).mono (by rintro z ⟨n,rfl⟩; exact Origins n)⟩

/-- There is no uniform finite bound on proper origin counts
below stage one above any pinned parameter, under a normal
measure. The targets may vary with n; this does not assert a
single infinite-origin target below stage one. -/
theorem normal_measure_unbounded_stage_origins (M:NormalMeasure Ω)
    {d:Ω} (PinD:Pin d) : ∀ n:ℕ, ∃ v < (iterCore (normalMeasure_omegaRegular M) 1).1,
      ∃ S:Finset Ω,S.card=n∧OriginSet d v S := by
  classical
  intro n
  obtain ⟨V,dV,PinV⟩:=PinD
  let z:=V.max' ⟨d,dV⟩
  obtain ⟨G,GU,charts⟩:=chart_set M
  obtain ⟨s0,s0G,zs0⟩:=M.above GU z
  let next (z:Ω):Ω:=(M.above GU z).choose
  have nextG:∀ z,next z∈G:=fun z=>(M.above GU z).choose_spec.1
  have nextgt:∀ z,z<next z:=fun z=>(M.above GU z).choose_spec.2
  let X:ℕ→Ω:=Nat.rec s0 (fun _ s=>next s)
  have sm:StrictMono X:=strictMono_nat_of_lt_succ (fun n=>nextgt (X n))
  have XG:∀ n,X n∈G:=by
    intro n
    cases n with
    | zero=>exact s0G
    | succ n=>exact nextG (X n)
  let W:Finset Ω:=(Finset.range n).image X
  let F:=V∪W∪{X n,X (n+1)}
  obtain ⟨f,P,B⟩:=positive_copy_stageOne (normalMeasure_omegaRegular M) F
  have VF:V⊆F:=Finset.subset_union_left.trans Finset.subset_union_left
  have WF:W⊆F:=Finset.subset_union_right.trans Finset.subset_union_left
  have vnF:X n∈F:=by simp [F]
  have kF:X (n+1)∈F:=by simp [F]
  have fd:d≤f d:=PinV f (P.sub VF)
  let S:=W.image f
  have cardW:W.card=n:=by
    rw [Finset.card_image_of_injOn sm.injective.injOn,Finset.card_range]
  have inj:Set.InjOn f (↑W:Set Ω):=by
    intro a ha b hb eq
    exact le_antisymm (le_of_not_gt (fun gt=>(P.mono _ (WF hb) _ (WF ha) gt).ne eq.symm))
      (le_of_not_gt (fun lt=>(P.mono _ (WF ha) _ (WF hb) lt).ne eq))
  have card:S.card=n:=(Finset.card_image_of_injOn inj).trans cardW
  refine ⟨f (X n),B _ vnF,S,card,?_⟩
  intro s hs
  obtain ⟨z',zW,rfl⟩:=Finset.mem_image.mp hs
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp zW
  have iN:i<n:=Finset.mem_range.mp hi
  have iF:X i∈F:=WF (Finset.mem_image_of_mem X hi)
  have di:d<X i:=((V.le_max' _ dV).trans_lt zs0).trans_le (sm.monotone (Nat.zero_le i))
  have Pin':DirectPin (X i) (X n) (X (n+1)):=
    chart_direct_pin charts (XG i) (XG n) (XG (n+1)) (sm iN) (sm (Nat.lt_succ_self n))
  have Q:DirectPin (f (X i)) (f (X n)) (f (X (n+1))):=
    (P.keep 1 _ _ Pin' (by
      intro j hj
      interval_cases j
      · exact ⟨iF,vnF⟩
      · exact ⟨kF,kF⟩)).congr
      (by intro j hj; interval_cases j <;> rfl)
      (by intro j hj; interval_cases j <;> rfl)
  exact ⟨fd.trans_lt (P.mono _ (VF dV) _ iF di),P.mono _ iF _ vnF (sm iN),_,Q⟩

theorem normal_measure_not_boundedOrigins_stageOne (M:NormalMeasure Ω)
    {d:Ω} (PinD:Pin d) :
    ¬BoundedOrigins d (iterCore (normalMeasure_omegaRegular M) 1).1 := by
  rintro ⟨n,B⟩
  obtain ⟨v,vl,S,card,Orig⟩:=normal_measure_unbounded_stage_origins M PinD n
  exact (lt_irrefl n) (card ▸ B v vl.le S Orig)

/-- A single long positive pin diagram below stage one already
forces infinitely many actual origins there. Under a normal
measure we can place that finite diagram above any pinned d
before copying the combined diagram below S. -/
theorem normal_measure_infinite_stage_origins_of_pin (M:NormalMeasure Ω)
    {d:Ω} (PinD:Pin d) :
    ∃ s < (iterCore (normalMeasure_omegaRegular M) 1).1,
      ({v:Ω|PinnedFrom d v s}).Infinite := by
  classical
  obtain ⟨V,dV,PinV⟩:=PinD
  let b:=V.max' ⟨d,dV⟩
  obtain ⟨G,GU,charts⟩:=chart_set M
  obtain ⟨s,sG,bs⟩:=M.above GU b
  obtain ⟨z,zG,sz⟩:=M.above GU s
  obtain ⟨k,kG,zk⟩:=M.above GU z
  obtain ⟨h,hG,kh⟩:=M.above GU k
  let F:=V∪{s,z,k,h}
  obtain ⟨f,P,B⟩:=positive_copy_stageOne (normalMeasure_omegaRegular M) F
  have VF:V⊆F:=Finset.subset_union_left
  have sF:s∈F:=by simp [F]
  have zF:z∈F:=by simp [F]
  have kF:k∈F:=by simp [F]
  have hF:h∈F:=by simp [F]
  have ds:d<s:=(V.le_max' _ dV).trans_lt bs
  have fd:d≤f d:=PinV f (P.sub VF)
  have df:d<f s:=fd.trans_lt (P.mono _ (VF dV) _ sF ds)
  have Q:=chart_direct_pin charts sG zG hG sz (zk.trans kh)
  have Q':DirectPin (f s) (f z) (f h):=
    (P.keep 1 _ _ Q (by
      intro i hi
      interval_cases i
      · exact ⟨sF,zF⟩
      · exact ⟨hF,hF⟩)).congr
      (by intro i hi; interval_cases i <;> rfl)
      (by intro i hi; interval_cases i <;> rfl)
  exact ⟨f s,B _ sF,long_pin_infinite_origins (normalMeasure_omegaRegular M)
    df Q' (P.mono _ sF _ zF sz)
    ⟨f k,P.mono _ zF _ kF zk,P.mono _ kF _ hF kh⟩⟩

/-- Beyond every parameter below the first stage, an actual
infinite-origin source occurs still below the first stage
(conditional on the normal-measure construction). Hence
neither uniform bounded origins nor pointwise finite origins
through S can be a general theorem compatible with that model. -/
theorem normal_measure_cofinal_infinite_stage_origins (M:NormalMeasure Ω) {d:Ω}
    (dl:d < (iterCore (normalMeasure_omegaRegular M) 1).1) :
    ∃ s,d<s∧s < (iterCore (normalMeasure_omegaRegular M) 1).1∧
      ({v:Ω|PinnedFrom d v s}).Infinite := by
  classical
  let reg:=normalMeasure_omegaRegular M
  have mem:d∈Set.Iio (iterCore reg 1).1:=dl
  rw [Iio_iterCore_one_eq_leastTops reg] at mem
  obtain ⟨⟨k,D⟩,p,ht,dp⟩:=Set.mem_iUnion.mp mem
  have PinP:Pin p:=pin_of_leastCoord (i:=Fin.last k) ht
  obtain ⟨s,ss,I⟩:=normal_measure_infinite_stage_origins_of_pin M PinP
  obtain ⟨v,V⟩:=I.nonempty
  exact ⟨s,dp.trans_lt (V.low.trans V.lt),ss,I.mono (fun z Z=>⟨dp.trans_lt Z.low,Z.lt,Z.pin⟩)⟩

#print axioms normal_measure_infinite_stage_origins_of_pin
#print axioms normal_measure_cofinal_infinite_stage_origins

#print axioms positive_copy_stageOne
#print axioms chart_direct_pin
#print axioms normal_measure_infinite_origins_above
#print axioms normal_measure_unbounded_stage_origins
#print axioms normal_measure_not_boundedOrigins_stageOne
end LogicUnity.CrossRepo.DotEClosureOriginBounds

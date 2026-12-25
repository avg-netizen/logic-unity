import LogicUnity.CrossRepo.DotIClosurePositiveRepairCutLadder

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
variable {p q r a b x y z d:Ω} {P Q:List (Ω×Ω)}
variable {l n:ℕ} {W:List Ω}

/-- A true row at its source roof and false at a lower roof,
with Basic still true, forces the SAME adjacent singleton
continuation to be true at the source and false below.
This uses the exact native minimum-request test, not an
arbitrary selection from the losing completion tree. -/
theorem minimum_gain_step (wide:3≤P.length) (v:Ω×Ω)
    (last:P.getLast?=some v) (source:Fact (pairedProper P []++[q]) P.length)
    (lower:Basic (BelowR Fact r) r (pairedProper P []++[r]) P.length)
    (falseRow:¬Fact (pairedProper P []++[r]) P.length)
    (rq:r≤q) (replyBelow:∀ t,Answer (BelowR Fact q) (pairedProper P []++[q]) P.length
      [stepUp reg v.1] [t]→ Fact (pairedProper (P++[(stepUp reg v.1,t)]) []++[q]) (P.length+1)→t<r) :
    Fact (pairedProper (P++[(stepUp reg v.1,stepUp reg v.2)]) []++[q]) (P.length+1)∧
    ¬Fact (pairedProper (P++[(stepUp reg v.1,stepUp reg v.2)]) []++[r]) (P.length+1) := by
  have ne:P≠[]:=by intro e;simp [e] at wide
  have V:v∈P:=List.mem_of_getLast? last
  have eq:v=P.getLast ne:=Option.some.inj (last.symm.trans (List.getLast?_eq_some_getLast ne))
  obtain ⟨a,R,least,no⟩:=least_request_blocked (paired_empty_length (P:=P)) wide lower falseRow
  obtain ⟨L,H,ar⟩:=paired_req_iff.mp R
  have le:stepUp reg v.1≤a:=le_of_not_gt ((cov_step reg v.1).2 (L _ V))
  have pw:(pairedProper P []).Pairwise (·<·):=(List.pairwise_append.mp (fact_shape source).1).1
  have Req:ReqAt (pairedProper P []++[r]) P.length [stepUp reg v.1]:=
    paired_req_iff.mpr ⟨fun z hz=>(paired_last_left_bound ne pw _ hz).trans_lt
      (eq ▸ (cov_step reg v.1).1),fun z hz=>le.trans_lt (H _ hz),le.trans_lt ar⟩
  have e:a=stepUp reg v.1:=le_antisymm (least _ Req) le
  have ReqQ:ReqAt (pairedProper P []++[q]) P.length [stepUp reg v.1]:=
    paired_req_iff.mpr ⟨(paired_req_iff.mp Req).1,(paired_req_iff.mp Req).2.1,
      (paired_req_iff.mp Req).2.2.trans_le rq⟩
  obtain ⟨b,A,T⟩:=fact_steps q _ _ source ⟨by simp [paired_empty_length],by omega⟩ _ ReqQ
  rw [paired_extend] at T
  have bR:=replyBelow b A T
  have A':Answer (BelowR Fact r) (pairedProper P []++[r]) P.length [stepUp reg v.1] [b]:=by
    obtain ⟨H,J,K⟩:=(answer_one_iff (paired_empty_length (P:=P))).mp A
    exact (answer_one_iff (paired_empty_length (P:=P))).mpr ⟨H,bR,K⟩
  have N':¬Fact (pairedProper (P++[(stepUp reg v.1,b)]) []++[r]) (P.length+1):=by
    rw [←paired_extend,←e] at *
    exact no _ A'
  have b':b=stepUp reg v.2:=adjacent_reply_unique reg V T
  exact ⟨b' ▸ T,b' ▸ N'⟩

include reg in
/-- In an actual bounded noncore component the reply bound in
minimum_gain_step is automatic at every exterior roof. -/
theorem minimum_terminal_gain_step (wide:3≤P.length) (h v:Ω×Ω)
    (head:P.head?=some h) (last:P.getLast?=some v)
    (N:¬PosCoreI h.1) (Br:reachBound reg h.1≤r) (rq:r≤q)
    (source:Fact (pairedProper P []++[q]) P.length)
    (lower:Basic (BelowR Fact r) r (pairedProper P []++[r]) P.length)
    (falseRow:¬Fact (pairedProper P []++[r]) P.length) :
    Fact (pairedProper (P++[(stepUp reg v.1,stepUp reg v.2)]) []++[q]) (P.length+1)∧
    ¬Fact (pairedProper (P++[(stepUp reg v.1,stepUp reg v.2)]) []++[r]) (P.length+1) := by
  apply minimum_gain_step reg wide v last source lower falseRow rq
  intro t A T
  let Q:=P++[(stepUp reg v.1,t)]
  have Qh:Q.head?=some h:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp head
    simp [Q,e]
  have hd:(pairedProper Q []).head?=some h.1:=paired_head Qh
  have hd':(pairedProper Q []++[q]).head?=some h.1:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    rw [e];simp
  have tm:t∈(pairedProper Q []++[q]).dropLast:=by
    rw [List.dropLast_concat]
    exact List.mem_append_right _ (List.mem_map_of_mem
      (show (stepUp reg v.1,t)∈Q by simp [Q]))
  exact (((global_reach_iff reg N).mp (fact_head_reach
    (show Fact (pairedProper Q []++[q]) (P.length+1) from T)
    (by simp [paired_empty_length,Q];omega) hd' tm)).2).trans_le Br

/-- This ladder uses the forced adjacent replies, so both
coordinates are the literal finite successors of the original
last pair. It is independent of source roof and choices. -/
noncomputable def minLadder (reg:Reg Ω) (P:List (Ω×Ω)) (v:Ω×Ω) (n:ℕ) :=
  P++((List.range n).map (fun i=>(run reg v.1 (i+1),run reg v.2 (i+1))))

theorem minLadder_succ (v:Ω×Ω) :
    minLadder reg P v (n+1)=minLadder reg P v n++[(run reg v.1 (n+1),run reg v.2 (n+1))] := by
  simp [minLadder,List.range_succ,List.append_assoc]

theorem minLadder_last (v:Ω×Ω) (last:P.getLast?=some v) :
    (minLadder reg P v n).getLast?=some (run reg v.1 n,run reg v.2 n) := by
  cases n with
  | zero=>simpa [minLadder,run] using last
  | succ n=>rw [minLadder_succ];simp

theorem minLadder_head (h v:Ω×Ω) (head:P.head?=some h) :
    (minLadder reg P v n).head?=some h := by
  obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp head
  simp [minLadder,e]

theorem minLadder_len (v:Ω×Ω) : (minLadder reg P v n).length=P.length+n := by
  simp [minLadder]

/-- Every left coordinate along the forced minimum ladder stays
strictly below the FIRST crest, at arbitrary finite depth.
The bound is uniform in the length of the ladder. -/
theorem minLadder_left_crest (v:Ω×Ω) (last:P.getLast?=some v)
    (source:Fact (pairedProper P []++[q]) P.length) :
    ∀ t∈(minLadder reg P v n).map Prod.fst,t<crest reg v.1 := by
  have ne:P≠[]:=by intro e;simp [e] at last
  have eq:v=P.getLast ne:=Option.some.inj (last.symm.trans (List.getLast?_eq_some_getLast ne))
  have pw:(pairedProper P []).Pairwise (·<·):=(List.pairwise_append.mp (fact_shape source).1).1
  intro t ht
  simp only [minLadder,List.map_append,List.map_map] at ht
  rcases List.mem_append.mp ht with old|new
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp old
    exact (paired_last_left_bound ne pw _ hu).trans_lt (eq ▸ lt_crest reg v.1)
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp new
  exact run_lt_crest reg _ _

#print axioms minimum_gain_step
#print axioms minimum_terminal_gain_step
#print axioms minLadder_succ
#print axioms minLadder_last
#print axioms minLadder_head
#print axioms minLadder_len
#print axioms minLadder_left_crest
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
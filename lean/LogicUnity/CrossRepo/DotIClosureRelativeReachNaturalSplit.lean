import LogicUnity.CrossRepo.DotIClosureRelativeReachGuard

namespace LogicUnity.CrossRepo.DotIClosureRelativeReach
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {p q r d z b c a t : Ω} {W xs zs : List Ω} {l k : ℕ}
variable {F : Finset Ω} {U : Ultrafilter (Ω→Ω)}

/-- Heads of completed bounded components below the parameter
are fully protected, not merely their terminal types. On either
true side every proper source label is fixed and the splice
agrees with the original signed copy. -/
theorem finished_component_exact (v:SignedLimit b S U) (N:¬PosCoreI p)
    (Bp:reachBound reg p≤b) (bc:b<c) (cq:c≤q)
    (hd:W.head?=some p) (len:l+2≤(W++[q]).length) :
    ∀ᶠ f in U.toFilter,¬Changed c (W++[q]) l id f := by
  have pb:p<b:=(reachBound_global_mem reg N).1.trans_le Bp
  have pc:p<c:=pb.trans bc
  have high:∀ᶠ f in U.toFilter,∀ z∈W.toFinset,b≤z → reachBound reg p≤f z :=
    (eventually_all_finset W.toFinset).mpr (fun z _=>by
      by_cases bz:b≤z
      · exact (boundary_all_high reg v N pb.le (Bp.trans bz)).mono fun _ Q _=>Q
      exact Eventually.of_forall fun _ J=>(bz J).elim)
  refine ((v (W++[q]).toFinset).and high).mono ?_
  intro f ⟨J,H⟩
  let h:=spliceAt c id f
  have hq:h q=f q:=if_neg (not_lt.mpr cq)
  have hhd:(W.map h).head?=some p:=by simp [h,List.head?_map,hd,spliceAt,pc]
  have on (z) (hz:z∈W):z∈(W++[q]).toFinset:=by simp [hz]
  have eq (lo:∀ z∈W,z<b):(W++[q]).map h=(W++[q]).map f := by
    rw [List.map_append,List.map_append,List.map_singleton,List.map_singleton,hq]
    congr 1
    exact List.map_congr_left fun z hz=>
      (if_pos ((lo z hz).trans bc)).trans (J.1.2.1 _ (on _ hz) (lo _ hz)).symm
  have source (T:Fact (W++[q]) l):∀ z∈W,z<b := by
    intro z hz
    have R:=fact_head_reach (b:=p) T len (by
      obtain ⟨w,e⟩:=List.head?_eq_some_iff.mp hd;rw [e];simp) (z:=z) (by simpa using hz)
    exact ((global_reach_iff reg N).mp R).2.trans_le Bp
  have image (T:Fact ((W++[q]).map h) l):∀ z∈W,z<b := by
    intro z hz
    by_contra! bz
    have R:=fact_head_reach (b:=p) T (by simpa using len)
      (by
        rw [List.map_append,List.map_singleton]
        obtain ⟨w,e⟩:=List.head?_eq_some_iff.mp hhd;rw [e];simp)
      (z:=h z) (by rw [←List.map_dropLast,List.dropLast_concat];exact List.mem_map_of_mem hz)
    have highZ:reachBound reg p≤h z:=by
      unfold h spliceAt
      split
      · exact Bp.trans bz
      · exact H z (List.mem_toFinset.mpr hz) bz
    exact ((global_reach_iff reg N).mp R).2.not_ge highZ
  have signed:= J.1.2.2 (W++[q]) l (fun z hz=>List.mem_toFinset.mpr hz)
  apply not_not.mpr
  change Fact (W++[q]) l ↔ Fact ((W++[q]).map h) l
  exact ⟨fun T=> (eq (source T)).symm ▸ signed.mp T,
    fun T=>signed.mpr ((eq (image T)) ▸ T)⟩

/-- A uniform native discrepancy is available at any boundary
whose high side is eventually preserved. It need not be the
special upward/downward inverse-block split. -/
theorem uniform_at_high_boundary (v:SignedLimit b S U) (N:DeniedStep reg a b F)
    (bc:b<c) (cs:c<S) (H:∀ z,c≤z→∀ᶠ f in U.toFilter,c≤f z) :
    ∃ xs l,SplitRow F b c xs l ∧ ∀ᶠ f in U.toFilter,Changed c xs l id f := by
  classical
  by_contra! e
  let A := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have test:∀ᶠ f in U.toFilter,∀ i∈A,SplitRow F b c i.1 i.2→¬Changed c i.1 i.2 id f := by
    refine (eventually_all_finset A).mpr ?_
    intro i hi
    by_cases J:SplitRow F b c i.1 i.2
    · exact (e _ _ J).mono fun _ K _=>K
    exact Eventually.of_forall fun _ K=>(J K).elim
  have high:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z := by
    refine (eventually_all_finset F).mpr ?_
    intro z _
    by_cases cz:c≤z
    · exact (H z cz).mono fun _ K _=>K
    exact Eventually.of_forall fun _ K=>(cz K).elim
  obtain ⟨f,⟨J,B⟩,K,L⟩:=((v F).and (high.and test)).exists
  obtain ⟨xs,l,D,M⟩:=N.error reg bc cs J B K
  exact L _ D.finite D M

/-- At the canonical end of a noncore component, a noncore mixed
defect must have only one high point, the terminal roof. This
uses no assumption on the original width, positive/negative sign,
or direction of motion. -/
theorem component_terminal_only (v:SignedLimit b S U) (R:RelativeRoot r)
    (rb:r≤b) (bc:b<reachBound reg r) (N:¬PosCoreI p)
    (pc:p<reachBound reg r) (hd:W.head?=some p) (len:l+2≤(W++[q]).length)
    (cq:reachBound reg r≤q)
    (C:∀ᶠ f in U.toFilter,Changed (reachBound reg r) (W++[q]) l id f) :
    r≤p ∧ (∀ z∈W,z<reachBound reg r) ∧
      ∀ᶠ f in U.toFilter,¬(Fact (W++[q]) l ↔ Fact (W++[f q]) l) := by
  classical
  let B:=reachBound reg r
  have bounds:=component_bounds reg R N pc
  have rp:r≤p:=le_of_not_gt fun pr=>by
    obtain ⟨f,L,J⟩:=(C.and
      (finished_component_exact reg v N ((bounds.2 pr).trans rb) bc cq hd len)).exists
    exact J L
  have high:∀ᶠ f in U.toFilter,∀ z∈W.toFinset,B≤z→B≤f z :=
    (eventually_all_finset W.toFinset).mpr (fun z _=>by
      by_cases bz:B≤z
      · exact (boundary_all_high reg v R.1 rb bz).mono fun _ Q _=>Q
      exact Eventually.of_forall fun _ J=>(bz J).elim)
  have low:∀ z∈W,z<B := by
    intro z hz
    by_contra! bz
    obtain ⟨f,J,H⟩:=(C.and high).exists
    have src:¬Fact (W++[q]) l:=fun T=>by
      have RR:=fact_head_reach (b:=p) T len (by
        obtain ⟨w,e⟩:=List.head?_eq_some_iff.mp hd;rw [e];simp) (z:=z) (by simpa using hz)
      exact ((global_reach_iff reg N).mp RR).2.not_ge (bounds.1.trans bz)
    let h:=spliceAt B id f
    have hhd:(W.map h).head?=some p:=by simp [h,List.head?_map,hd,spliceAt,pc,B]
    have image:¬Fact ((W++[q]).map h) l:=fun T=>by
      have RR:=fact_head_reach (b:=p) T (by simpa using len) (by
        rw [List.map_append,List.map_singleton]
        obtain ⟨w,e⟩:=List.head?_eq_some_iff.mp hhd;rw [e];simp)
        (z:=h z) (by rw [←List.map_dropLast,List.dropLast_concat];exact List.mem_map_of_mem hz)
      have Hz:B≤h z:=by simpa [h,spliceAt,not_lt.mpr bz] using H z (List.mem_toFinset.mpr hz) bz
      exact ((global_reach_iff reg N).mp RR).2.not_ge (bounds.1.trans Hz)
    exact J (iff_of_false src image)
  refine ⟨rp,low,C.mono ?_⟩
  intro f J
  unfold Changed at J
  rw [List.map_append,List.map_singleton,show W.map (spliceAt B id f)=W from
    (List.map_congr_left (g:=id) (fun z hz=>if_pos (low z hz))).trans (List.map_id _),
    show spliceAt B id f q=f q from if_neg (not_lt.mpr cq)] at J
  exact J

#print axioms finished_component_exact
#print axioms uniform_at_high_boundary
#print axioms component_terminal_only
end LogicUnity.CrossRepo.DotIClosureRelativeReach

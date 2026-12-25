import LogicUnity.CrossRepo.DotIClosurePositiveRepairMinGainLadder
import LogicUnity.CrossRepo.ImageCoreEscapeDichotomy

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

/-- At a single unstable request, every prescribed FINITE set
of candidate replies is eventually eliminated simultaneously.
The witness roofs still have a genuine completed answer. This
follows directly from actual Recurs, without a cut hypothesis
or a uniform bound on the reply geometry. -/
theorem escaping_avoids_finite_pool (wide:2≤P.length)
    (R:Recurs d (pairedProper P []) P.length)
    (Req:ReqAt (pairedProper P []++[d]) P.length [x])
    (no:∀ y,¬StableOne d (pairedProper P []) P.length x y)
    (G F:Finset Ω) (FL:∀ z∈F,z<d) :
    ∃ q<d,(∀ z∈F,z<q)∧∀ y,
      Answer (BelowR Fact q) (pairedProper P []++[q]) P.length [x] [y]→
      Fact (pairedProper (P++[(x,y)]) []++[q]) (P.length+1)→y∉G := by
  classical
  let Good (y:Ω):Prop:=Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [x] [y]
  have bad (y:G):∃ H:Finset Ω,(∀ z∈H,z<d)∧
      (Good y→∀ q<d,(∀ z∈H,z<q)→¬Fact (pairedProper (P++[(x, (y:Ω))]) []++[q]) (P.length+1)) := by
    by_cases A:Good y
    · have N:¬Recurs d (pairedProper (P++[(x, (y:Ω))]) []) (P.length+1):=by
        intro K
        apply no y
        exact ⟨A,by rwa [paired_extend]⟩
      unfold Recurs at N
      push Not at N
      obtain ⟨H,HL,HN⟩:=N
      exact ⟨H,HL,fun _=>HN⟩
    exact ⟨∅,by simp,fun J=>(A J).elim⟩
  choose tests specs using bad
  let H:=F∪G.attach.biUnion tests
  have Hd:∀ z∈H,z<d:=by
    intro z hz
    rcases Finset.mem_union.mp hz with f|g
    · exact FL _ f
    obtain ⟨y,_,J⟩:=Finset.mem_biUnion.mp g
    exact (specs y).1 _ J
  obtain ⟨q,qd,Hq,T⟩:=R H Hd
  refine ⟨q,qd,fun _ hz=>Hq _ (Finset.mem_union_left _ hz),?_⟩
  intro y A B gy
  let v:G:=⟨y,gy⟩
  have E:=(answer_one_iff (paired_empty_length (P:=P))).mp A
  have good:Good y:=(answer_one_iff (paired_empty_length (P:=P))).mpr ⟨E.1,E.2.1.trans qd,E.2.2⟩
  exact (specs v).2 good q qd
    (fun z hz=>Hq _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_attach _ _,hz⟩))) B

include reg in
/-- Stronger floor in the COFINAL sense: for EACH old right
coordinate, not just the first pivot, escape implies genuine
answers at arbitrarily late roofs with reply beyond EVERY
specified finite successor of that coordinate. -/
theorem escaping_unbounded_finite_offsets (wide:2≤P.length)
    (R:Recurs d (pairedProper P []) P.length)
    (Req:ReqAt (pairedProper P []++[d]) P.length [x])
    (no:∀ y,¬StableOne d (pairedProper P []) P.length x y)
    (v:Ω×Ω) (V:v∈P) (n:ℕ) (F:Finset Ω) (FL:∀ z∈F,z<d) :
    ∃ q<d,(∀ z∈F,z<q)∧∃ y,run reg v.2 n<y∧
      Answer (BelowR Fact q) (pairedProper P []++[q]) P.length [x] [y]∧
      Fact (pairedProper (P++[(x,y)]) []++[q]) (P.length+1) := by
  classical
  let G:Finset Ω:=(Finset.range n).image (fun i=>run reg v.2 (i+1))
  -- Include the countertests for the complete finite pool in F.
  -- The lemma above selects a late roof, but we must also
  -- retain a source Fact at that same roof. A strengthened
  -- version returns it by one identical finite-union argument.
  let Good (y:Ω):Prop:=Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [x] [y]
  have bad (y:G):∃ H:Finset Ω,(∀ z∈H,z<d)∧
      (Good y→∀ q<d,(∀ z∈H,z<q)→¬Fact (pairedProper (P++[(x, (y:Ω))]) []++[q]) (P.length+1)) := by
    by_cases A:Good y
    · have N:¬Recurs d (pairedProper (P++[(x, (y:Ω))]) []) (P.length+1):=by
        intro K
        apply no y
        exact ⟨A,by rwa [paired_extend]⟩
      unfold Recurs at N
      push Not at N
      obtain ⟨H,HL,HN⟩:=N
      exact ⟨H,HL,fun _=>HN⟩
    exact ⟨∅,by simp,fun J=>(A J).elim⟩
  choose tests specs using bad
  let H:=F∪G.attach.biUnion tests
  have Hd:∀ z∈H,z<d:=by
    intro z hz
    rcases Finset.mem_union.mp hz with f|g
    · exact FL _ f
    obtain ⟨y,_,J⟩:=Finset.mem_biUnion.mp g
    exact (specs y).1 _ J
  obtain ⟨q,qd,Hq,T⟩:=R H Hd
  obtain ⟨L,J,K⟩:=paired_req_iff.mp Req
  have xq:x<q:=(J _ V).trans (before_last T _ (by simp [pairedProper,List.mem_map_of_mem V]))
  have Rq:ReqAt (pairedProper P []++[q]) P.length [x]:=paired_req_iff.mpr ⟨L,J,xq⟩
  obtain ⟨y,A,B⟩:=fact_steps q _ _ T ⟨by simp [paired_empty_length],wide⟩ x Rq
  rw [paired_extend] at B
  have E:=(answer_one_iff (paired_empty_length (P:=P))).mp A
  have good:Good y:=(answer_one_iff (paired_empty_length (P:=P))).mpr ⟨E.1,E.2.1.trans qd,E.2.2⟩
  refine ⟨q,qd,fun _ hz=>Hq _ (Finset.mem_union_left _ hz),y,?_,A,B⟩
  by_contra! short
  have vy:v.2<y:=E.1 _ (by simp [pairedProper,List.mem_map_of_mem V])
  obtain ⟨i,hi,eq⟩:=run_index vy short
  have gy:y∈G:=Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,eq⟩
  let v':G:=⟨y,gy⟩
  exact (specs v').2 good q qd
    (fun z hz=>Hq _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v',Finset.mem_attach _ _,hz⟩))) B

/-- Native pointer clause, no rewrite to a surrogate predicate. -/
theorem width_two_pointer {u v:Ω×Ω}
    (A:Answer (BelowR Fact q) (pairedProper [u,v] []++[q]) 2 [x] [y]) :
    Fact [u.2,v.2,y] 1 := by
  exact pointer_of_answer (by simp [pairedProper]) A rfl

include reg in
/-- Actual width-two escape entails a WIDE pointer. A sparse
right head or a pointer of any finite native width cannot
support the escaping request, regardless of the left gap.
Moreover reflection of a completed child transfers the
actual pointer triple to the request itself. -/
theorem width_two_escape_wide_pointer {u v:Ω×Ω}
    (R:Recurs d (pairedProper [u,v] []) 2)
    (Req:ReqAt (pairedProper [u,v] []++[d]) 2 [x])
    (no:∀ y,¬StableOne d (pairedProper [u,v] []) 2 x y) :
    Wide reg u.2 v.2 ∧ Fact [u.1,v.1,x] 1 := by
  have R':Recurs d (pairedProper [u,v] []) ([u,v]:List (Ω×Ω)).length:=R
  have Req':ReqAt (pairedProper [u,v] []++[d]) ([u,v]:List (Ω×Ω)).length [x]:=Req
  have no':∀ y,¬StableOne d (pairedProper [u,v] []) ([u,v]:List (Ω×Ω)).length x y:=no
  constructor
  · intro n
    obtain ⟨q,qd,_,y,lt,A,T⟩:=escaping_unbounded_finite_offsets reg (by simp) R' Req' no' v (by simp) n ∅ (by simp)
    exact ⟨y,lt,width_two_pointer A⟩
  · obtain ⟨q,qd,_,y,lt,A,T⟩:=escaping_unbounded_finite_offsets reg (by simp) R' Req' no' v (by simp) 0 ∅ (by simp)
    have P:=width_two_pointer A
    let Q:List (Ω×Ω):=[u,v,(x,y)]
    have T':Fact (pairedProper Q []++[q]) Q.length:=by simpa [Q] using T
    have pw:(pairedProper Q []).Pairwise (·<·):=(List.pairwise_append.mp (fact_shape T').1).1
    have refl:Refl (BelowR Fact q) (pairedProper Q []) q Q.length:=by
      simpa using (fact_unfold (by simp) T').1.2.1
    have PR:PRefl u.1 q Q:=(prefl_iff (paired_head (P:=Q) (M:=[]) (by simp [Q])) pw).mpr (by simpa using refl)
    have yq:y<q:=before_last T' _ (by simp [pairedProper,Q])
    have py:=triple_shape P
    obtain ⟨f,M,fix,pin,keep⟩:=PR {u.2,v.2,y} (by simp [py.1.trans (py.2.trans yq),py.2.trans yq,yq])
    have U:f u.2=u.1:=pin u (by simp [Q]) (by simp)
    have V:f v.2=v.1:=pin v (by simp [Q]) (by simp)
    have Y:f y=x:=pin (x,y) (by simp [Q]) (by simp)
    have K:=keep [u.2,v.2,y] 1 ⟨P,by simp [yq]⟩ (by simp)
    simpa [U,V,Y] using K.1

#print axioms escaping_avoids_finite_pool
#print axioms escaping_unbounded_finite_offsets
#print axioms width_two_pointer
#print axioms width_two_escape_wide_pointer
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
import LogicUnity.CrossRepo.DotIClosurePositiveRepairPointerWide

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

theorem rigid_below (ha:x<a) : PosRigidOver a x :=
  ⟨{x},by simp,fun _ K=>K.2.1 _ (by simp) ha⟩

/-- Positive copies at a LOWER parameter can keep all actual
left targets if the targets have finite positive rigidity
guards. Guards need not have any uniform size, and no right
receiver, unrelated point in the left interval, or test
input is assumed fixed. -/
theorem prefl_lower_rigid (T:PRefl p q P) (pa:p≤a)
    (rigid:∀ v∈P,PosRigidOver a v.1)
    (C:PosCovers a r) (rq:r≤q) : PRefl p r P := by
  classical
  intro F FL
  obtain ⟨f,M,fix,pin,keep⟩:=T F (fun z hz=>(FL _ hz).trans_le rq)
  choose G Gmem Gfix using rigid
  let T:=P.toFinset.attach.biUnion (fun v=>G v.val (List.mem_toFinset.mp v.prop))
  let H:=F.image f∪T
  obtain ⟨g,K,lo⟩:=C H
  have sub (z) (hz:z∈F):f z∈H:=Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  have R (v:Ω×Ω) (hv:v∈P):g v.1=v.1:=by
    let u:P.toFinset:=⟨v,List.mem_toFinset.mpr hv⟩
    have inc:G v hv⊆H:=fun z hz=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨u,Finset.mem_attach _ _,hz⟩)
    exact Gfix v hv _ (posCopy_mono_subset K inc)
  refine ⟨g∘f,fun x hx y hy xy=>K.1 _ (sub _ hx) _ (sub _ hy) (M _ hx _ hy xy),?_,?_,?_⟩
  · intro z hz zp
    have e:f z=z:=fix _ hz zp
    change g (f z)=z
    rw [e]
    exact K.2.1 _ (e ▸ sub _ hz) (zp.trans_le pa)
  · intro v hv hy
    change g (f v.2)=v.1
    rw [pin _ hv hy]
    exact R _ hv
  · intro zs k T onF
    have B:BelowR Fact q zs k:=⟨T.1,fun _ hz=>(T.2 _ hz).trans_le rq⟩
    have J:=keep _ _ B onF
    have L:=K.2.2 _ _ (by
      intro z hz; obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
      exact sub _ (onF _ hw)) J.1
    refine ⟨by simpa only [List.map_map] using L,?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
    exact lo _ (sub _ (onF _ hw))

/-- Basic for a genuine suitable row lowers through rigid
left targets; no pointer is present in a suitable row. -/
theorem basic_paired_lower_rigid {h:Ω×Ω} (head:P.head?=some h)
    (s:2≤P.length) (T:Fact (pairedProper P []++[q]) P.length)
    (hpa:h.1≤a) (rigid:∀ v∈P,PosRigidOver a v.1)
    (C:PosCovers a r) (rq:r≤q) (low:∀ z∈pairedProper P [],z<r) :
    Basic (BelowR Fact r) r (pairedProper P []++[r]) P.length := by
  have pw:(pairedProper P []).Pairwise (·<·):=(List.pairwise_append.mp (fact_shape T).1).1
  have ref:Refl (BelowR Fact q) (pairedProper P []) q (P.length+([]:List Ω).length):=by
    simpa using (fact_unfold (by simp) T).1.2.1
  have PR: PRefl h.1 q P:=(prefl_iff (paired_head head) pw).mpr ref
  have PR':=prefl_lower_rigid PR hpa rigid C rq
  refine ⟨shape_smaller (fact_shape T) low,?_,?_⟩
  · rw [List.dropLast_concat]
    simpa using (prefl_iff (paired_head head) pw).mp PR'
  · intro e L
    simp [paired_empty_length] at L
    omega

include reg in
/-- The actual terminal completion game lowers using a
parameter only large enough to fix the prefix, the finitely
many original left targets, and the fresh request interval
VIA FINITE RIGIDITY GUARDS. The large gaps among the original
left labels do not need to be rigid. This is in contrast to
covering the entire initial segment below the first pivot. -/
theorem terminal_lower_rigid_gap (wide:2≤P.length) (h v:Ω×Ω)
    (head:P.head?=some h) (last:P.getLast?=some v)
    (N:¬PosCoreI h.1) (Br:reachBound reg h.1≤r) (rq:r≤q)
    (T:Fact (pairedProper P []++[q]) P.length)
    (hpa:h.1≤a)
    (old:∀ w∈P,PosRigidOver a w.1)
    (gap:∀ x,v.1<x→x<h.2→PosRigidOver a x)
    (C:PosCovers a r) : Fact (pairedProper P []++[r]) P.length := by
  let Family:List Ω→ℕ→Prop:=fun W l=>
    ∃ Q:List (Ω×Ω),W=pairedProper Q []∧l=Q.length∧
      Q.head?=some h∧(∃ w∈Q,v.1≤w.1)∧2≤Q.length∧
      (∀ w∈Q,PosRigidOver a w.1)∧Fact (pairedProper Q []++[q]) Q.length
  have bounds (Q:List (Ω×Ω)) (hd:Q.head?=some h) (wide:2≤Q.length)
      (T:Fact (pairedProper Q []++[q]) Q.length):∀ z∈pairedProper Q [],z<r:=by
    intro z hz
    have H:(pairedProper Q []++[q]).head?=some h.1:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp (paired_head (M:=[]) hd)
      rw [e];simp
    have R:=fact_head_reach T (by simp [paired_empty_length];omega) H
      (show z∈(pairedProper Q []++[q]).dropLast by rwa [List.dropLast_concat])
    exact (((global_reach_iff reg N).mp R).2).trans_le Br
  refine single_coinduct (P:=Family) ?_ ?_ ⟨P,rfl,rfl,head,⟨v,List.mem_of_getLast? last,le_rfl⟩,wide,old,T⟩
  · intro W l H s x Req
    obtain ⟨Q,rfl,rfl,hd,⟨w,wm,wl⟩,wide,rigid,T⟩:=H
    have lo:=bounds Q hd wide T
    obtain ⟨L,R,X⟩:=paired_req_iff.mp Req
    have ReqQ:ReqAt (pairedProper Q []++[q]) Q.length [x]:=
      paired_req_iff.mpr ⟨L,R,X.trans_le rq⟩
    obtain ⟨y,A,B⟩:=fact_steps q _ _ T ⟨by simp [paired_empty_length],wide⟩ x ReqQ
    rw [paired_extend] at B
    let Q':=Q++[(x,y)]
    have hd':Q'.head?=some h:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
      simp [Q',e]
    have wide':2≤Q'.length:=by simp [Q'];omega
    have B':Fact (pairedProper Q' []++[q]) Q'.length:=by simpa [Q'] using B
    have yr:y<r:=bounds Q' hd' wide' B' _ (by simp [Q',pairedProper])
    obtain ⟨J,K,E⟩:=(answer_one_iff (paired_empty_length (P:=Q))).mp A
    refine ⟨y,(answer_one_iff (paired_empty_length (P:=Q))).mpr ⟨J,yr,E⟩,?_⟩
    refine ⟨Q',by rw [paired_extend],by simp [Q'],hd',⟨w,List.mem_append_left _ wm,wl⟩,
      wide',?_,B'⟩
    intro z hz
    rcases List.mem_append.mp hz with old|new
    · exact rigid _ old
    obtain rfl:=List.mem_singleton.mp new
    exact gap _ (wl.trans_lt (L _ wm)) (R _ (List.mem_of_head? hd))
  · intro W l H
    obtain ⟨Q,rfl,rfl,hd,_,wide,rigid,T⟩:=H
    exact basic_paired_lower_rigid hd wide T hpa rigid C rq (bounds Q hd wide T)

#print axioms prefl_lower_rigid
#print axioms basic_paired_lower_rigid
#print axioms terminal_lower_rigid_gap
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
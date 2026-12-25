import LogicUnity.CrossRepo.DotIClosurePositiveRepairAdjacentRoof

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
variable {p q r a b x y z d:Ω}
variable {l n:ℕ} {W:List Ω} {F G H:Finset Ω} {f:Ω→Ω}

/-- LOCAL tail cut: only actual rows rooted at or above b
and lying strictly below the given roof z are tested.
The upper roof matters: all crossing witnesses selected here
can be loaded into the original native reflection. -/
def TailCut (b c z:Ω):Prop :=
  ∀ {W:List Ω} {l:ℕ} {p:Ω},Fact W l→l+2≤W.length→
    (∀ t∈W,t<z)→W.head?=some p→b≤p→p<c→∀ t∈W.dropLast,t<c

theorem TailCut.mono_roof (C:TailCut b c z) (qz:q≤z):TailCut b c q :=
  fun T L lo hd bp pc=>C T L (fun t ht=>(lo _ ht).trans_le qz) hd bp pc

theorem TailCut.base (b z:Ω):TailCut b b z:=
  fun _ _ _ _ bp pb=> (pb.not_ge bp).elim

structure TailBase (b z t a:Ω):Prop where
  lower:b≤a
  le:a≤t
  cut:TailCut b a z
  greatest:∀ c,TailCut b c z→c≤t→c≤a
  reach:Reach a t

/-- Finite actual crossing witnesses (not abstract semantic
reach) track the greatest LOCAL tail cut below a point.
They also give a native Reach from that base to the point.
Every witness roof is strictly below z. This is the key
localization missing when one uses global relative roots
without checking that their crossing witnesses fit the roof. -/
theorem tail_track_point (bt:b≤x) (xz:x<z) :
    ∃ (G:Finset Ω) (a:Ω),x∈G∧a∈G∧(∀ t∈G,t<z)∧TailBase b z x a∧
      ∀ f,PosCopy b G f→(∀ t∈G,f t<z)→(∀ t∈G,b≤t→b≤f t)→
        ∀ c,TailCut b c z→f a<c→f x<c := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih=>
    by_cases C:TailCut b x z
    · exact ⟨{x},x,by simp,by simp,by simp [xz],
        ⟨bt,le_rfl,C,fun _ _ h=>h,⟨le_rfl,Local.of_le le_rfl⟩⟩,fun _ _ _ _ _ _ h=>h⟩
    unfold TailCut at C
    push Not at C
    obtain ⟨V,k,p,T,len,lo,head,bp,px,u,um,xu⟩:=C
    obtain ⟨H,a,ph,ah,HL,A,L⟩:=ih p px bp (px.trans xz)
    let G:=insert x (H∪V.toFinset)
    have hs:H⊆G:=fun t ht=>Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)
    have vs:∀ t∈V,t∈G:=fun t ht=>Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (List.mem_toFinset.mpr ht))
    have gLow:∀ t∈G,t<z:=by
      intro t ht
      rcases Finset.mem_insert.mp ht with e|e
      · exact e ▸ xz
      exact (Finset.mem_union.mp e).elim (HL _) (fun ht=>lo _ (List.mem_toFinset.mp ht))
    have R:=fact_head_reach T len head um
    have B:TailBase b z x a:=by
      refine ⟨A.lower,A.le.trans px.le,A.cut,?_,A.reach.trans (R.trim px.le xu)⟩
      intro c K cx
      by_cases cp:c≤p
      · exact A.greatest _ K cp
      exact False.elim ((K T len lo head bp (lt_of_not_ge cp) u um).not_ge (cx.trans xu))
    refine ⟨G,a,by simp [G],hs ah,gLow,B,?_⟩
    intro f Q bound high c K ac
    have pc:f p<c:=L f (posCopy_mono_subset Q hs)
      (fun t ht=>bound _ (hs ht)) (fun t ht=>high _ (hs ht)) c K ac
    have V':Fact (V.map f) k:=Q.2.2 _ _ vs T
    have hd':(V.map f).head?=some (f p):=by simp [List.head?_map,head]
    have highp:b≤f p:=high _ (hs ph) bp
    have lowV:∀ t∈V.map f,t<z:=by
      intro t ht;obtain ⟨s,sm,rfl⟩:=List.mem_map.mp ht
      exact bound _ (vs _ sm)
    have fu:f u<c:=K V' (by simpa using len) lowV hd' highp pc _ (by
      rw [←List.map_dropLast];exact List.mem_map_of_mem um)
    rcases xu.eq_or_lt with e|e
    · exact e.symm ▸ fu
    exact (Q.1 _ (by simp [G]) _ (vs _ (List.mem_of_mem_dropLast um)) e).trans fu

/-- Local base exists without any global-cut assumption. -/
theorem tail_base_exists (bt:b≤x) (xz:x<z):∃ a,TailBase b z x a:=by
  obtain ⟨G,a,_,_,_,K,_⟩:=tail_track_point bt xz
  exact ⟨a,K⟩

def TailTracks (b z:Ω) (F G:Finset Ω) (f:Ω→Ω):Prop :=
  ∀ t∈F,b≤t→∃ a∈G,TailBase b z t a∧∀ c,TailCut b c z→f a<c→f t<c

theorem tail_track_finset (FL:∀ t∈F,t<z):
    ∃ G:Finset Ω,F⊆G∧(∀ t∈G,t<z)∧
      ∀ f,PosCopy b G f→(∀ t∈G,f t<z)→(∀ t∈G,b≤t→b≤f t)→TailTracks b z F G f := by
  classical
  induction F using Finset.induction_on with
  | empty=>exact ⟨∅,by simp,by simp,by simp [TailTracks]⟩
  | @insert t F ht ih=>
    obtain ⟨G,sub,gLow,tracks⟩:=ih (fun s hs=>FL _ (Finset.mem_insert_of_mem hs))
    by_cases bt:b≤t
    · obtain ⟨H,a,th,ah,HL,A,L⟩:=tail_track_point bt (FL _ (by simp))
      let K:=G∪H
      have gs:G⊆K:=Finset.subset_union_left
      have hs:H⊆K:=Finset.subset_union_right
      refine ⟨K,?_,fun _ e=>(Finset.mem_union.mp e).elim (gLow _) (HL _),?_⟩
      · intro s hs'
        rcases Finset.mem_insert.mp hs' with e|e
        · exact e ▸ hs th
        exact gs (sub e)
      intro f Q bound high s sm bs
      rcases Finset.mem_insert.mp sm with e|e
      · subst s
        exact ⟨a,hs ah,A,L f (posCopy_mono_subset Q hs) (fun _ e=>bound _ (hs e)) (fun _ e=>high _ (hs e))⟩
      obtain ⟨a,ha,B,J⟩:=tracks f (posCopy_mono_subset Q gs)
        (fun _ e=>bound _ (gs e)) (fun _ e=>high _ (gs e)) _ e bs
      exact ⟨a,gs ha,B,J⟩
    · let K:=insert t G
      have gs:G⊆K:=Finset.subset_insert _ _
      refine ⟨K,?_,fun s hs=>(Finset.mem_insert.mp hs).elim (fun e=>e ▸ FL _ (by simp)) (gLow _),?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with e|e
        · exact e ▸ Finset.mem_insert_self _ _
        exact gs (sub e)
      intro f Q bound high s sm bs
      have m:s∈F:=(Finset.mem_insert.mp sm).resolve_left (fun e=>bt (e ▸ bs))
      obtain ⟨a,ha,B,J⟩:=tracks f (posCopy_mono_subset Q gs)
        (fun _ e=>bound _ (gs e)) (fun _ e=>high _ (gs e)) _ m bs
      exact ⟨a,gs ha,B,J⟩

/-- Pull a local tail cut backwards until the mapped low side
stays low. The high side is moved only upwards by the
original reflection. A pinned maximal proper point v,
whose image lies strictly below v, keeps every pulled
boundary strictly ABOVE v. Thus all original row pins can
be kept without a separate global confined-component lemma. -/
theorem TailTracks.pull (tracks:TailTracks b z F G f)
    (Q:PosCopy b G f) (sub:F⊆G)
    (vg:v∈G) (bv:b≤v) (fv:f v<v)
    (vx:v<x) (C:TailCut b x z)
    (high:∀ t∈F,x≤t→t≤f t) :
    ∃ c,v<c∧c≤x∧TailCut b c z∧
      (∀ t∈F,t<c→f t<c)∧(∀ t∈F,c≤t→t≤f t) := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih=>
    by_cases L:∀ t∈F,t<x→f t<x
    · exact ⟨x,vx,le_rfl,C,L,high⟩
    push Not at L
    obtain ⟨t,tm,tx,xt⟩:=L
    have bt:b≤t:=le_of_not_gt (fun h=>xt.not_gt ((Q.2.1 _ (sub tm) h).trans_lt tx))
    obtain ⟨a,ag,A,K⟩:=tracks _ tm bt
    have xa:x≤f a:=le_of_not_gt (fun h=>xt.not_gt (K _ C h))
    have va:v<a:=lt_of_not_ge fun av=>by
      have fa:f a≤f v:=av.eq_or_lt.elim (fun e=>(congrArg f e).le)
        (fun e=>(Q.1 _ ag _ vg e).le)
      exact xa.not_gt (fa.trans_lt (fv.trans vx))
    have ax:a<x:=A.le.trans_lt tx
    have hi:∀ t∈F,a≤t→t≤f t:=by
      intro s sm as'
      rcases le_or_gt x s with h|h
      · exact high _ sm h
      have fs:x≤f s:=as'.eq_or_lt.elim (fun e=>e ▸ xa)
        (fun e=>xa.trans (Q.1 _ ag _ (sub sm) e).le)
      exact h.le.trans fs
    obtain ⟨c,vc,ca,K,L,H⟩:=ih a ax va A.cut hi
    exact ⟨c,vc,ca.trans ax.le,K,L,H⟩

#print axioms tail_track_point
#print axioms tail_base_exists
#print axioms tail_track_finset
#print axioms TailTracks.pull
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
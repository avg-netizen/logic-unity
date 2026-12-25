import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteDistance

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

theorem stepUp_mono_native : Monotone (stepUp reg) := by
  intro a b ab
  rcases ab.eq_or_lt with e|e
  · exact e ▸ le_rfl
  exact (le_of_not_gt ((cov_step reg a).2 e)).trans (cov_step reg b).1.le

theorem run_base_mono (n:ℕ) : Monotone (fun a:Ω=>run reg a n) := by
  induction n with
  | zero=>exact fun _ _ h=>h
  | succ n ih=>
    intro a b h
    change run reg a (n+1)≤run reg b (n+1)
    unfold run
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (stepUp_mono_native reg) (ih h)

theorem crest_mono_native : Monotone (crest reg) := by
  intro a b h
  exact crest_le (fun n=>(run_base_mono reg n h).trans_lt (run_lt_crest reg b n))

/-- Any recurrent suitable row whose whole request gap lies
in the finite-successor band (possibly all ω steps) is a true
Fact at the limiting roof. This includes arbitrary widths
and the pointer-active width two. No rank bound on the right
component or on the number of possible requests is assumed. -/
theorem recurrent_omega_gap (wide:2≤P.length) (Rec:Recurs d (pairedProper P []) P.length)
    (h v:Ω×Ω) (head:P.head?=some h) (last:P.getLast?=some v)
    (gap:h.2≤crest reg v.1) : Fact (pairedProper P []++[d]) P.length := by
  let Family : List Ω→ℕ→Prop:=fun W l=>∃ P:List (Ω×Ω), W=pairedProper P []∧
    l=P.length∧2≤P.length∧Recurs d W l∧
    ∃ h v,P.head?=some h∧P.getLast?=some v∧h.2≤crest reg v.1
  apply single_coinduct (P:=Family) ?_ ?_
    ⟨P,rfl,rfl,wide,Rec,h,v,head,last,gap⟩
  · intro W l J suit x Req
    obtain ⟨P,rfl,rfl,L,R,h,v,H,V,G⟩:=J
    have hv:h∈P:=List.mem_of_head? H
    have vv:v∈P:=List.mem_of_getLast? V
    obtain ⟨ReqL,ReqR,xd⟩:=paired_req_iff.mp Req
    have vx:v.1<x:=ReqL _ vv
    have xc:x<crest reg v.1:=(ReqR _ hv).trans_le G
    obtain ⟨n,B⟩:=before_crest xc
    obtain ⟨k,_,eq⟩:=run_index vx B
    have R':ReqAt (pairedProper P []++[d]) P.length [run reg v.1 (k+1)]:=eq.symm ▸ Req
    obtain ⟨y,A,C⟩:=recurrent_finite_request reg L v vv (k+1) R R'
    rw [eq] at A C
    refine ⟨y,A,P++[(x,y)],paired_extend,by simp,by simp;omega,?_,h,(x,y),?_,by simp,?_⟩
    · rwa [paired_extend]
    · obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp H
      simp [E]
    · exact G.trans (crest_mono_native reg vx.le)
  · rintro W l ⟨P,rfl,rfl,L,R,_⟩
    exact R.basic

/-- Quantified version in the ordinary list language. -/
theorem recurrent_omega_gap_list (s:Suitable (W++[d]) l)
    (R:Recurs d W l) {x a:Ω} (left:W[l-1]?=some x)
    (right:W[l]?=some a) (gap:a≤crest reg x) : Fact (W++[d]) l := by
  have len:W.length=2*l:=by simpa using s.1
  obtain ⟨P,plen,E⟩:=paired_representation len
  have wide:2≤P.length:=plen.symm ▸ s.2
  have ne:P≠[]:=by intro e;simp [e] at wide
  let h:=P.head ne
  let v:=P.getLast ne
  have H:P.head?=some h:=List.head?_eq_some_head ne
  have V:P.getLast?=some v:=List.getLast?_eq_some_getLast ne
  have vx:v.1=x:=by
    have pn:P.length-1<P.length:=by omega
    have K:=paired_left_at (P:=P) (M:=[]) pn
    rw [E] at K
    have eq: (P[P.length-1]'pn)=v:=by simp [v,List.getLast_eq_getElem ne]
    rw [eq,plen] at K
    exact Option.some.inj (K.symm.trans left)
  have ha:h.2=a:=by
    have pn:0<P.length:=by omega
    have K:=paired_right_at (P:=P) (M:=[]) pn
    simp only [List.length_nil,Nat.add_zero,Nat.zero_add] at K
    rw [E,plen] at K
    have eq:(P[0]'pn)=h:=by simp [h,List.head_eq_getElem]
    rw [eq] at K
    exact Option.some.inj (K.symm.trans right)
  rw [←E,←plen]
  exact recurrent_omega_gap reg wide (by rwa [E,plen]) h v H V (by rwa [ha,vx])

/-- The exact finite-distance candidate argument gives a
stable answer in original list notation, no crest bound on
the rest of the gap. -/
theorem stable_finite_request (s:Suitable (W++[d]) l) (R:Recurs d W l)
    {v x:Ω} (left:W[l-1]?=some v) (Req:ReqAt (W++[d]) l [x])
    (n:ℕ) (eq:x=run reg v n) :
    ∃ y,StableOne d W l x y := by
  have len:W.length=2*l:=by simpa using s.1
  obtain ⟨P,plen,E⟩:=paired_representation len
  have wide:2≤P.length:=plen.symm ▸ s.2
  have pi:P.length-1<P.length:=by omega
  let w:=P[P.length-1]'pi
  have H:=paired_left_at (P:=P) (M:=[]) pi
  rw [E] at H
  change W[P.length-1]?=some w.1 at H
  rw [plen] at H
  have eqv:w.1=v:=Option.some.inj (H.symm.trans left)
  have R':Recurs d (pairedProper P []) P.length:=by rwa [E,plen]
  have req':ReqAt (pairedProper P []++[d]) P.length [run reg w.1 n]:=by
    rwa [E,plen,eqv,←eq]
  obtain ⟨y,A,B⟩:=recurrent_finite_request reg wide w (List.getElem_mem pi) n R' req'
  rw [←paired_extend,E,plen,eqv,←eq] at B
  rw [E,plen,eqv,←eq] at A
  exact ⟨y,A,B⟩

#print axioms recurrent_omega_gap
#print axioms recurrent_omega_gap_list
#print axioms stable_finite_request
end LogicUnity.CrossRepo.DotIClosurePositiveRepair

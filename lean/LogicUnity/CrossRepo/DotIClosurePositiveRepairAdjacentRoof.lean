import LogicUnity.CrossRepo.DotIClosurePositiveRepairBirthGain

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
variable {l n:ℕ} {W:List Ω}

/-- Lower reflection by one roof successor without ANY
positive-cover hypothesis: load the predecessor roof into
the original bounded finite challenge. An image of a point
below it is strictly below its image, which is at most the
predecessor. This preserves all original prescribed pairs. -/
theorem refl_lower_adjacent (R:Refl (BelowR Fact q) W q l) (rq:r⋖q)
    (lo:∀ z∈W,z<r) : Refl (BelowR Fact r) W r l := by
  classical
  intro F FL
  let G:=insert r F
  have low:∀ z∈G,z<q:=fun z hz=>(Finset.mem_insert.mp hz).elim
    (fun e=>e ▸ rq.1) (fun H=>(FL _ H).trans rq.1)
  obtain ⟨f,B,M,fix,pin,keep⟩:=bounded_refl
    (fun z hz=>(lo _ hz).trans rq.1) R low
  have sub (z) (hz:z∈F):z∈G:=Finset.mem_insert_of_mem hz
  have fr:f r≤r:=le_of_not_gt (fun H=>rq.2 H (B _ (by simp [G])))
  refine ⟨f,fun x hx y hy xy=>M _ (sub _ hx) _ (sub _ hy) xy,
    fun x hx h=>fix _ (sub _ hx) h,fun i x y X Y hy=>pin _ _ _ X Y (sub _ hy),?_⟩
  intro zs k T onF
  have K:=keep _ _ T.1 (fun z hz=>sub _ (onF _ hz))
  refine ⟨K,?_⟩
  intro z hz
  obtain ⟨w,hm,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
  exact (M _ (sub _ (onF _ hm)) _ (by simp [G]) (FL _ (onF _ hm))).trans_le fr

theorem basic_lower_adjacent (T:Basic (BelowR Fact q) q (W++[q]) l)
    (rq:r⋖q) (lo:∀ z∈W,z<r) :
    Basic (BelowR Fact r) r (W++[r]) l := by
  refine ⟨shape_smaller T.1 lo,?_,?_⟩
  · rw [List.dropLast_concat]
    apply refl_lower_adjacent _ rq lo
    simpa using T.2.1
  intro e L
  have len:W.length=5:=by simp at L;omega
  have K:=T.2.2 e (by simp [len])
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat] at K
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat]
  refine ⟨shape_smaller K.1 (fun z hz=>lo _ (List.mem_of_mem_drop hz)),
    refl_lower_adjacent K.2 rq (fun z hz=>lo _ (List.mem_of_mem_drop hz))⟩

include reg in
/-- Full native Fact descends one successor roof whenever the
original head does not reach that successor. This uses the
new inclusive proper-point reach, so even the predecessor
itself cannot occur as a proper point in ANY continuation.
No assumption of signed or positive stage coverage. -/
theorem fact_lower_adjacent_no_reach (T:Fact (W++[q]) l)
    (hd:W.head?=some p) (len:l+1≤W.length)
    (rq:r⋖q) (N:¬Reach p q) : Fact (W++[r]) l := by
  let Family:List Ω→ℕ→Prop:=fun V n=>
    V.head?=some p∧n+1≤V.length∧Fact (V++[q]) n
  have bounds (V:List Ω) (n:ℕ) (H:Family V n):∀ z∈V,z<r:=by
    intro z hz
    have hd':(V++[q]).head?=some p:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp H.1
      rw [e];simp
    have R:=fact_head_reach_step reg H.2.2 (by simp;have :=H.2.1;omega) hd'
      (show z∈(V++[q]).dropLast by rwa [List.dropLast_concat])
    have zq:=before_last H.2.2 _ hz
    have zr:z≤r:=le_of_not_gt (fun L=>rq.2 L zq)
    exact zr.lt_of_ne (fun e=>by
      have eq:stepUp reg z=q:=by
        subst z
        exact (le_of_not_gt (fun H=>(cov_step reg r).2 rq.1 H)).antisymm
          (le_of_not_gt (fun H=>rq.2 (cov_step reg r).1 H))
      exact N (eq ▸ R))
  refine single_coinduct (P:=Family) ?_ ?_ ⟨hd,len,T⟩
  · intro V n H s x Req
    have size:V.length=2*n:=by simpa using s.1
    have rq':r≤q:=rq.1.le
    have Rq:=req_change size (by have :=s.2;omega)
      (fun z hz=>(bounds V n H _ hz).trans rq.1) Req
    obtain ⟨y,A,B⟩:=fact_steps q _ _ H.2.2 ⟨by simpa [Suitable] using s.1,s.2⟩ x Rq
    have len':n+1+1≤(extendPair V n x y).length:=by
      have J:=extendPair_len (a:=x) (b:=y) size
      have :=s.2
      omega
    have head':(extendPair V n x y).head?=some p:=expand_head (by have :=s.2;omega) H.1
    have K:Family (extendPair V n x y) (n+1):=⟨head',len',B⟩
    have yr:y<r:=bounds _ _ K _ (by simp [extendPair,expand])
    obtain ⟨L,M,E⟩:=(answer_one_iff size).mp A
    exact ⟨y,(answer_one_iff size).mpr ⟨L,yr,E⟩,K⟩
  · intro V n H
    exact basic_lower_adjacent (fact_unfold (by simp) H.2.2).1 rq (bounds _ _ H)

/-- In particular there is no first terminal birth at a
successor, even at the actual noncore reach wall itself.
Combined with the singleton-root result this locates every
genuine exterior birth at an INACTIVE LIMIT relative root. -/
theorem first_terminal_birth_limit
    (R:RelativeRoot a) (N:¬PosCoreI p) (ap:Reach a p)
    (hd:W.head?=some p) (lo:∀ z∈W,z<reachBound reg a)
    (len:l+1≤W.length)
    (Br:reachBound reg a≤r) (ry:r<y)
    (T:Fact (W++[y]) l)
    (prior:∀ z,r≤z→z<y→¬Fact (W++[z]) l) :
    RelativeRoot y∧¬Active y∧reachBound reg y=stepUp reg y∧∀ z,¬z⋖y := by
  obtain ⟨root,inact,wall⟩:=first_terminal_birth_singleton reg R N ap hd lo Br ry T prior
  refine ⟨root,inact,wall,?_⟩
  intro z zy
  have rz:r≤z:=le_of_not_gt (fun H=>zy.2 H ry)
  have Bp:reachBound reg p≤reachBound reg a:=global_laminar reg R.1 ap.1
    ((global_reach_iff reg R.1).mp ap).2
  have NR:¬Reach p y:=fun K=>((global_reach_iff reg N).mp K).2.not_ge
    (Bp.trans (Br.trans ry.le))
  exact prior _ rz zy.1 (fact_lower_adjacent_no_reach reg T hd len zy NR)

#print axioms refl_lower_adjacent
#print axioms basic_lower_adjacent
#print axioms fact_lower_adjacent_no_reach
#print axioms first_terminal_birth_limit
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
import LogicUnity.Lanes.AstraA8.HistoryProfileExternalFailure

/-! The demanded-route region has raw accessibility even when the
old archive fails. A bad literal continuation must either exit
through the old cut or query a concrete mismatching completion route. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K B Y X : Pat} {L : ℕ→Prop} {f : ℕ→ℕ}

/-- Include arbitrary virtual prefix pops; other literal internal
calls must pay their own demanded routes, not an entire archive. -/
def DemandedTestStep (H K : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) (Y X : Pat) :=
  (FullInternalStep K Y X ∧ LocalRoutes H K L f X) ∨ ∃ C t, X=K++C++[t] ∧ Y=K++C

def RouteFailure (H K : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) (X : Pat) : Prop :=
  ∃ B r U, X=K++B.map (mapRow f)++[mapRow f r] ∧ Raw.case X=.M ∧
    K.length<cutLo (mapRow f r) ∧ OnRows L (B++[r]) ∧ Valid (H++B++[r]) ∧
    copied (H++B++[r])=some (H++U) ∧ Valid (H++U) ∧
    Valid (K++U.map (mapRow f)) ∧ OnRows L U ∧
    ∃ t∈U, suitable t.1=true ∧
      ((∃ x∈names (H++U) t, ¬L x) ∨
        names (K++U.map (mapRow f)) (mapRow f t)≠(names (H++U) t).map f)

theorem route_failure_of_not_local (bad : ¬LocalRoutes H K L f X) :
    RouteFailure H K L f X := by
  by_contra no
  apply bad
  intro B r form cs inside on v U cp vu wu supported t m awake
  by_contra req
  apply no
  refine ⟨B,r,U,form,cs,inside,on,v,cp,vu,wu,supported,t,m,awake,?_⟩
  rcases not_and_or.mp req with miss|badRoute
  · left
    push Not at miss
    exact miss
  exact .inr badRoute

theorem demanded_test_counterpart (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) (st : DemandedTestStep H K L f Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧
      TransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D := by
  rcases st with ⟨st,routes⟩|⟨C,t,eq,pop⟩
  · exact full_internal_counterpart_by_routes F v w source left right routes on rank st
  rcases nil_or_last B with rfl|⟨V,r,rfl⟩
  · have size := congrArg List.length eq
    simp at size
  have eq' : V.map (mapRow f)++[mapRow f r]=C++[t] := by
    apply List.append_cancel_left (as:=K)
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using eq
  obtain ⟨cEq,tEq⟩ := List.append_inj eq' (by
    have := congrArg List.length eq'
    simp only [List.length_append,List.length_singleton] at this
    omega)
  subst C
  have xLen : 2≤(H++V).length := by rw [List.length_append];have := F.baseLen;omega
  have yLen : 2≤(K++V.map (mapRow f)).length := by
    rw [List.length_append];have := F.baseLen;have := F.le;omega
  have size : (H++V).length<(H++(V++[r])).length := by
    simp only [List.length_append,List.length_singleton];omega
  have lower := RawStablePrefixAccess.complete_proper_prefix_strict v source rank xLen size
  rw [←List.append_assoc,List.take_left,List.append_assoc] at lower
  have leftPre : H++V<+:H++(V++[r]) := by
    rw [←List.append_assoc]
    exact List.prefix_append ..
  have rightPre : K++V.map (mapRow f)<+:K++(V++[r]).map (mapRow f) := by
    rw [List.map_append,←List.append_assoc];exact List.prefix_append ..
  have a := v.prefix (List.prefix_of_prefix_length_le v.starts leftPre (by exact xLen)) leftPre
  have b := w.prefix (List.prefix_of_prefix_length_le w.starts rightPre (by exact yLen)) rightPre
  exact ⟨V,pop,lower,a,RawStableFrontier.stable_prefix v source leftPre,pop.symm ▸ b,
    fun _ m=>on _ (List.mem_append_left _ m)⟩

theorem demanded_test_accessible (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) :
    Acc (DemandedTestStep H K L f) (K++B.map (mapRow f)) := by
  have go : ∀ X, Acc (TransGen (StepR rawStep)) X →
    ∀ D, X=H++D → Valid X → Stable X → Valid (K++D.map (mapRow f)) →
    OnRows L D → Acc (DemandedTestStep H K L f) (K++D.map (mapRow f)) := by
    intro X h
    induction h with
    | intro X ax ih =>
      intro D eq valid source out cover
      subst X
      have ranked := (ranked_iff_acc valid).mpr (acc_transGen_iff.mp (.intro _ ax))
      refine Acc.intro _ ?_
      intro Y st
      obtain ⟨T,rfl,lt,v,s,w,sup⟩ := demanded_test_counterpart F valid out source left right cover ranked st
      exact ih _ lt T rfl v s w sup
  exact go _ (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)) B rfl v source w on

theorem demanded_test_path_counterpart (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B))
    (path : ReflTransGen (DemandedTestStep H K L f) Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧ ReflTransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D ∧ Ranked (H++D) := by
  have aux : ∀ {X Y : Pat}, ReflTransGen (DemandedTestStep H K L f) Y X →
      ∀ B, X=K++B.map (mapRow f) → Valid (H++B) → Valid X → Stable (H++B) → OnRows L B →
        Ranked (H++B) → ∃ D, Y=K++D.map (mapRow f) ∧
          ReflTransGen (StepR rawStep) (H++D) (H++B) ∧ Valid (H++D) ∧ Stable (H++D) ∧
          Valid Y ∧ OnRows L D ∧ Ranked (H++D) := by
    intro X Y path
    induction path with
    | refl =>
      intro B e v w source on rank
      exact ⟨B,e,.refl,v,source,w,on,rank⟩
    | tail p step ih =>
      intro B e v w source on rank
      rw [e] at step w
      obtain ⟨C,eqC,go,vc,sc,wc,sup⟩ := demanded_test_counterpart F v w source left right on rank step
      have ac := (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)).inv go
      have rankC := (ranked_iff_acc vc).mpr (acc_transGen_iff.mp ac)
      obtain ⟨D,eqD,raw,vd,sd,wY,done,rankD⟩ := ih C eqC vc wc sc sup rankC
      exact ⟨D,eqD,raw.trans go.to_reflTransGen,vd,sd,wY,done,rankD⟩
  exact aux path B rfl v w source on rank

theorem demanded_external_failure (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (target : Stable (K++B.map (mapRow f))) (left : Stable H) (right : Stable K) (oldRank : A K)
    (on : OnRows L B) (rank : Ranked (H++B)) (bad : ¬A (K++B.map (mapRow f))) :
    ∃ D t Y V, ReflTransGen (DemandedTestStep H K L f) (K++D++[t]) (K++B.map (mapRow f)) ∧
      K++D++[t]=K++V.map (mapRow f) ∧ ReflTransGen (StepR rawStep) (H++V) (H++B) ∧
      Ranked (H++V) ∧ OnRows L V ∧
      Valid (K++D++[t]) ∧ Stable (K++D++[t]) ∧ A (K++D) ∧ ¬A (K++D++[t]) ∧
      StepR rawStep Y (K++D++[t]) ∧ ¬A Y ∧
      (((Raw.case (K++D++[t])=.M ∧ cutLo t≤K.length) ∨
       (Raw.case (K++D++[t])=.limit ∧ src t≤K.length)) ∨
       RouteFailure H K L f (K++D++[t])) := by
  have kLen : 2≤K.length := by have := F.le;have := F.baseLen;omega
  have stay : ∀ X Y, DemandedTestStep H K L f Y X → Valid X → Stable X →
      Valid Y ∧ Stable Y ∧ ∃ D,Y=K++D := by
    intro X Y h valid st
    rcases h with ⟨step,_⟩|⟨C,t,rfl,rfl⟩
    · obtain ⟨C,t,rfl,raw,_⟩ := step
      have z := RawStablePrefixAccess.stable_step_prefix valid st raw
      rw [List.dropLast_concat] at z
      obtain ⟨U,e⟩ := (List.prefix_append K C).trans z
      exact ⟨raw_call_valid valid raw.choose_spec,RawStableFrontier.raw_stable valid st raw,
        U,e.symm⟩
    have pre : K++C<+:K++C++[t] := List.prefix_append ..
    have root : base<+:K++C := List.prefix_of_prefix_length_le valid.starts pre
      (by change 2≤(K++C).length;rw [List.length_append];omega)
    exact ⟨valid.prefix root pre,RawStableFrontier.stable_prefix valid st pre,C,rfl⟩
  have minimal : ∀ X, Acc (DemandedTestStep H K L f) X → Valid X → Stable X →
      (∃ D,X=K++D) → ¬A X → ∃ T, ReflTransGen (DemandedTestStep H K L f) T X ∧ ¬A T ∧
        Valid T ∧ Stable T ∧ (∃ D,T=K++D) ∧ ∀ U, DemandedTestStep H K L f U T → A U := by
    intro X acc
    induction acc with
    | intro X _ ih =>
      intro valid stable framed badX
      by_cases stop : ∀ U, DemandedTestStep H K L f U X → A U
      · exact ⟨X,.refl,badX,valid,stable,framed,stop⟩
      push Not at stop
      obtain ⟨U,edge,off⟩ := stop
      obtain ⟨a,b,c⟩ := stay X U edge valid stable
      obtain ⟨T,p,no,tv,ts,frame,done⟩ := ih _ edge a b c off
      exact ⟨T,p.trans (ReflTransGen.single edge),no,tv,ts,frame,done⟩
  obtain ⟨T,path,fail,tv,ts,⟨V,rfl⟩,stop⟩ :=
    minimal _ (demanded_test_accessible F v w source left right on rank) w target ⟨_,rfl⟩ bad
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · simp only [List.append_nil] at fail
    exact (fail oldRank).elim
  rw [←List.append_assoc] at path fail tv ts stop
  have oldA : A (K++D) := stop _ (.inr ⟨D,t,rfl,rfl⟩)
  have noChildren : ¬∀ Z,StepR rawStep Z (K++D++[t]) → A Z :=
    fun all=>fail (.intro _ all)
  push Not at noChildren
  obtain ⟨Y,edge,no⟩ := noChildren
  obtain ⟨V,same,native,_,_,_,cover,rankV⟩ :=
    demanded_test_path_counterpart F v w source left right on rank path
  refine ⟨D,t,Y,V,path,same,native,rankV,cover,tv,ts,oldA,fail,edge,no,?_⟩
  by_cases inner : FullInternalStep K Y (K++D++[t])
  · right
    exact route_failure_of_not_local (fun ok=>no (stop _ (.inl ⟨inner,ok⟩)))
  exact .inl (outside_reads_old kLen edge inner)

#print axioms route_failure_of_not_local
#print axioms demanded_test_accessible
#print axioms demanded_external_failure
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

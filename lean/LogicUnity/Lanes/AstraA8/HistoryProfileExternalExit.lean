import LogicUnity.Lanes.AstraA8.HistoryProfileFullInternal

/-! Both raw calls that may read a region (M and limit E) are now
covered internally. A first failure of a ranked archived test is
therefore an actual read through the older boundary. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure
variable {H K B Y : Pat} {L : ℕ→Prop} {f : ℕ→ℕ}

theorem outside_reads_old {D : Pat} {t : R} (kLen : 2≤K.length)
    (go : StepR rawStep Y (K++D++[t])) (outside : ¬FullInternalStep K Y (K++D++[t])) :
    (Raw.case (K++D++[t])=.M ∧ cutLo t≤K.length) ∨
      (Raw.case (K++D++[t])=.limit ∧ src t≤K.length) := by
  have choose (pop : Y=K++D) : False := outside ⟨D,t,rfl,go,.inl pop⟩
  obtain ⟨j,jh⟩ := go
  cases cs : Raw.case (K++D++[t]) with
  | zero => exact (step_zero cs jh).elim
  | del => exact (choose (by simpa only [List.dropLast_concat] using step_del cs jh)).elim
  | successor => exact (choose (by simpa only [List.dropLast_concat] using step_succ cs jh)).elim
  | M =>
    refine .inl ⟨rfl,?_⟩
    by_contra! inner
    exact outside ⟨D,t,rfl,⟨j,jh⟩,.inr (.inl ⟨inner,cs⟩)⟩
  | limit =>
    refine .inr ⟨rfl,?_⟩
    by_contra! inner
    exact outside (limit_in_full_region kLen cs inner ⟨j,jh⟩)

theorem full_internal_path_counterpart (F : Ren H.length K.length L f)
    (old : ArchiveMap H K f L) (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B))
    (path : ReflTransGen (FullInternalStep K) Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧ ReflTransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D ∧ Ranked (H++D) := by
  have aux : ∀ {X Y : Pat}, ReflTransGen (FullInternalStep K) Y X →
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
      obtain ⟨C,eqC,go,vc,sc,wc,sup⟩ := full_internal_counterpart F old v w source left right on rank step
      have ac := (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)).inv go
      have rankC := (ranked_iff_acc vc).mpr (acc_transGen_iff.mp ac)
      obtain ⟨D,eqD,raw,vd,sd,wY,done,rankD⟩ := ih C eqC vc wc sc sup rankC
      exact ⟨D,eqD,raw.trans go.to_reflTransGen,vd,sd,wY,done,rankD⟩
  exact aux path B rfl v w source on rank

theorem first_full_boundary_exit (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) (bad : ¬A (K++B.map (mapRow f))) :
    ∃ D Y, ReflTransGen (FullInternalStep K) (K++D.map (mapRow f)) (K++B.map (mapRow f)) ∧
      ReflTransGen (StepR rawStep) (H++D) (H++B) ∧
      Ranked (H++D) ∧ OnRows L D ∧
      StepR rawStep Y (K++D.map (mapRow f)) ∧ ¬A Y ∧
      ¬FullInternalStep K Y (K++D.map (mapRow f)) := by
  have minimal : ∀ X, Acc (FullInternalStep K) X → ¬A X →
      ∃ T, ReflTransGen (FullInternalStep K) T X ∧ ¬A T ∧
        ∀ U, FullInternalStep K U T → A U := by
    intro X acc
    induction acc with
    | intro X _ ih =>
      intro badX
      by_cases stop : ∀ U, FullInternalStep K U X → A U
      · exact ⟨X,.refl,badX,stop⟩
      push Not at stop
      obtain ⟨U,edge,off⟩ := stop
      obtain ⟨T,p,no,f⟩ := ih _ edge off
      exact ⟨T,p.trans (ReflTransGen.single edge),no,f⟩
  obtain ⟨T,path,fail,stop⟩ := minimal _ (full_internal_accessible F old v w source left right on rank) bad
  obtain ⟨D,rfl,raw,_,_,_,s,rankD⟩ := full_internal_path_counterpart F old v w source left right on rank path
  have missing : ¬∀ Y,StepR rawStep Y (K++D.map (mapRow f)) → A Y :=
    fun h=>fail (.intro _ h)
  push Not at missing
  obtain ⟨Y,edge,no⟩ := missing
  exact ⟨D,Y,path,raw,rankD,s,edge,no,fun yes=>no (stop _ yes)⟩

theorem first_external_read (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K) (oldRank : A K)
    (on : OnRows L B) (rank : Ranked (H++B)) (bad : ¬A (K++B.map (mapRow f))) :
    ∃ D t Y, ReflTransGen (FullInternalStep K) (K++D++[t]) (K++B.map (mapRow f)) ∧
      StepR rawStep Y (K++D++[t]) ∧ ¬A Y ∧
      ((Raw.case (K++D++[t])=.M ∧ cutLo t≤K.length) ∨
       (Raw.case (K++D++[t])=.limit ∧ src t≤K.length)) := by
  obtain ⟨U,Y,path,_,_,_,edge,no,outside⟩ :=
    first_full_boundary_exit F old v w source left right on rank bad
  rcases RawTransientClosure.nil_or_last U with rfl|⟨D,t,rfl⟩
  · simp only [List.map_nil,List.append_nil] at edge
    exact (no (oldRank.inv edge)).elim
  simp only [List.map_append,List.map_singleton,←List.append_assoc] at path edge outside
  have len : 2≤K.length := by have := F.le;have := F.baseLen;omega
  exact ⟨_,_,_,path,edge,no,outside_reads_old len edge outside⟩

#print axioms outside_reads_old
#print axioms full_internal_path_counterpart
#print axioms first_full_boundary_exit
#print axioms first_external_read
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

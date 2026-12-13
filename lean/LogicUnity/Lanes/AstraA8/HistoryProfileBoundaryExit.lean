import LogicUnity.Lanes.AstraA8.HistoryProfileInternalAccess

/-! A bad archived test cannot fail forever through internal transport.
There is a first outstanding boundary call, while the native donor
still has accessibility. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {H K B Y : Pat} {L : ℕ→Prop} {f : ℕ→ℕ}

theorem internal_path_counterpart (F : Ren H.length K.length L f)
    (old : ArchiveMap H K f L) (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B))
    (path : ReflTransGen (InternalStep K) Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧ ReflTransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D ∧ Ranked (H++D) := by
  have aux : ∀ {X Y : Pat}, ReflTransGen (InternalStep K) Y X →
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
      obtain ⟨C,eqC,go,vc,sc,wc,sup⟩ := internal_counterpart F old v w source left right on rank step
      have ac := (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)).inv go
      have rankC := (ranked_iff_acc vc).mpr (acc_transGen_iff.mp ac)
      obtain ⟨D,eqD,raw,vd,sd,wY,done,rankD⟩ := ih C eqC vc wc sc sup rankC
      exact ⟨D,eqD,raw.trans go.to_reflTransGen,vd,sd,wY,done,rankD⟩
  exact aux path B rfl v w source on rank

theorem first_boundary_exit (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) (bad : ¬A (K++B.map (mapRow f))) :
    ∃ D Y, ReflTransGen (InternalStep K) (K++D.map (mapRow f)) (K++B.map (mapRow f)) ∧
      ReflTransGen (StepR rawStep) (H++D) (H++B) ∧
      Ranked (H++D) ∧ OnRows L D ∧
      StepR rawStep Y (K++D.map (mapRow f)) ∧ ¬A Y ∧
      ¬InternalStep K Y (K++D.map (mapRow f)) := by
  have minimal : ∀ X, Acc (InternalStep K) X → ¬A X →
      ∃ T, ReflTransGen (InternalStep K) T X ∧ ¬A T ∧
        ∀ U, InternalStep K U T → A U := by
    intro X acc
    induction acc with
    | intro X _ ih =>
      intro badX
      by_cases stop : ∀ U, InternalStep K U X → A U
      · exact ⟨X,.refl,badX,stop⟩
      push Not at stop
      obtain ⟨U,edge,off⟩ := stop
      obtain ⟨T,p,no,f⟩ := ih _ edge off
      exact ⟨T,p.trans (ReflTransGen.single edge),no,f⟩
  obtain ⟨T,path,fail,stop⟩ := minimal _ (internal_accessible F old v w source left right on rank) bad
  obtain ⟨D,rfl,raw,_,_,_,s,rankD⟩ := internal_path_counterpart F old v w source left right on rank path
  have missing : ¬∀ Y,StepR rawStep Y (K++D.map (mapRow f)) → A Y :=
    fun h=>fail (.intro _ h)
  push Not at missing
  obtain ⟨Y,edge,no⟩ := missing
  exact ⟨D,Y,path,raw,rankD,s,edge,no,fun yes=>no (stop _ yes)⟩

#print axioms internal_path_counterpart
#print axioms first_boundary_exit
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

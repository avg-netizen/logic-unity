import LogicUnity.Lanes.AstraA8.HistoryProfileExternalExit

/-! Permit virtual truncation of a tested append. It has a strict
native justification because the stable native donor is ranked.
A minimal bad trial now has an actual ranked prefix. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure
variable {H K B Y : Pat} {L : ℕ→Prop} {f : ℕ→ℕ}

def TestStep (K Y X : Pat) :=
  FullInternalStep K Y X ∨ ∃ C t, X=K++C++[t] ∧ Y=K++C

theorem test_counterpart (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) (st : TestStep K Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧
      TransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D := by
  rcases st with st|⟨C,t,eq,pop⟩
  · exact full_internal_counterpart F old v w source left right on rank st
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

theorem test_accessible (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) :
    Acc (TestStep K) (K++B.map (mapRow f)) := by
  have go : ∀ X, Acc (TransGen (StepR rawStep)) X →
    ∀ D, X=H++D → Valid X → Stable X → Valid (K++D.map (mapRow f)) →
    OnRows L D → Acc (TestStep K) (K++D.map (mapRow f)) := by
    intro X h
    induction h with
    | intro X ax ih =>
      intro D eq valid source out cover
      subst X
      have ranked := (ranked_iff_acc valid).mpr (acc_transGen_iff.mp (.intro _ ax))
      refine Acc.intro _ ?_
      intro Y st
      obtain ⟨T,rfl,lt,v,s,w,sup⟩ := test_counterpart F old valid out source left right cover ranked st
      exact ih _ lt T rfl v s w sup
  exact go _ (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)) B rfl v source w on

/-- Independently of the reason the internal test is accessible,
a remaining bad child must be a literal external read. -/
theorem external_failure_of_test_acc {X : Pat} (kLen : 2≤K.length)
    (v : Valid X) (stable : Stable X) (framed : ∃ D,X=K++D)
    (acc : Acc (TestStep K) X) (oldRank : A K) (bad : ¬A X) :
    ∃ D t Y, ReflTransGen (TestStep K) (K++D++[t]) X ∧
      Valid (K++D++[t]) ∧ Stable (K++D++[t]) ∧ A (K++D) ∧ ¬A (K++D++[t]) ∧
      StepR rawStep Y (K++D++[t]) ∧ ¬A Y ∧
      ((Raw.case (K++D++[t])=.M ∧ cutLo t≤K.length) ∨
       (Raw.case (K++D++[t])=.limit ∧ src t≤K.length)) := by
  have stay : ∀ X Y, TestStep K Y X → Valid X → Stable X →
      Valid Y ∧ Stable Y ∧ ∃ D,Y=K++D := by
    intro X Y h valid st
    rcases h with step|⟨C,t,rfl,rfl⟩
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
  have minimal : ∀ X, Acc (TestStep K) X → Valid X → Stable X →
      (∃ D,X=K++D) → ¬A X → ∃ T, ReflTransGen (TestStep K) T X ∧ ¬A T ∧
        Valid T ∧ Stable T ∧ (∃ D,T=K++D) ∧ ∀ U, TestStep K U T → A U := by
    intro X acc
    induction acc with
    | intro X _ ih =>
      intro valid stable framed badX
      by_cases stop : ∀ U, TestStep K U X → A U
      · exact ⟨X,.refl,badX,valid,stable,framed,stop⟩
      push Not at stop
      obtain ⟨U,edge,off⟩ := stop
      obtain ⟨a,b,c⟩ := stay X U edge valid stable
      obtain ⟨T,p,no,tv,ts,frame,done⟩ := ih _ edge a b c off
      exact ⟨T,p.trans (ReflTransGen.single edge),no,tv,ts,frame,done⟩
  obtain ⟨T,path,fail,tv,ts,⟨V,rfl⟩,stop⟩ :=
    minimal _ acc v stable framed bad
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · simp only [List.append_nil] at fail
    exact (fail oldRank).elim
  rw [←List.append_assoc] at path fail tv ts stop
  have oldA : A (K++D) := stop _ (.inr ⟨D,t,rfl,rfl⟩)
  have noChildren : ¬∀ Z,StepR rawStep Z (K++D++[t]) → A Z :=
    fun all=>fail (.intro _ all)
  push Not at noChildren
  obtain ⟨Y,edge,no⟩ := noChildren
  have ext := outside_reads_old kLen edge (fun inside=>no (stop _ (.inl inside)))
  exact ⟨D,t,Y,path,tv,ts,oldA,fail,edge,no,ext⟩

theorem external_failure (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K) (oldRank : A K)
    (on : OnRows L B) (rank : Ranked (H++B)) (bad : ¬A (K++B.map (mapRow f))) :
    ∃ D t Y, ReflTransGen (TestStep K) (K++D++[t]) (K++B.map (mapRow f)) ∧
      Valid (K++D++[t]) ∧ Stable (K++D++[t]) ∧ A (K++D) ∧ ¬A (K++D++[t]) ∧
      StepR rawStep Y (K++D++[t]) ∧ ¬A Y ∧
      ((Raw.case (K++D++[t])=.M ∧ cutLo t≤K.length) ∨
       (Raw.case (K++D++[t])=.limit ∧ src t≤K.length)) := by
  have kLen : 2≤K.length := by have := F.le;have := F.baseLen;omega
  have eq := (archive_completed_append old F v w left right on).1
  rw [Wide.finish_stable v source,List.drop_left] at eq
  have sW : Stable (K++B.map (mapRow f)) := eq ▸ (finish_complete w).2
  exact external_failure_of_test_acc kLen w sW ⟨_,rfl⟩
    (test_accessible F old v w source left right on rank) oldRank bad

#print axioms external_failure_of_test_acc
#print axioms test_accessible
#print axioms external_failure
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

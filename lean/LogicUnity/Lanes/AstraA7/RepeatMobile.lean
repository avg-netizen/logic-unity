import LogicUnity.Lanes.AstraA7.RepeatGap
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem Enclosed.safe (z : Enclosed h b D) (_hh : 3<h) (hb : h<b)
    (v : Valid (U++D)) (a : At h b f) : Safe (f h) (f b) (tr f D) := by
  intro q hq
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp hq
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rcases z.zone _ m _ hx with lo|rfl|hi
    · rw [a.low _ (by omega)];omega
    · exact .inr (.inl rfl)
    rw [a.up _ hi];omega
  intro su
  have s : suitable r.1=true := by simpa [suitable,mapRow] using su
  obtain ⟨i,u⟩ := row_mem v (List.mem_append_right _ m)
  obtain ⟨B,rfl,k⟩ := z
  rcases List.mem_append.mp m with m|m
  · obtain rfl := List.mem_singleton.mp m;simp [pt,suitable] at s
  rcases k _ m with t|⟨_,_,_,_,_,_,rfl⟩
  · have g := (t.bounds u hb).2.2.2 s
    have := (gap_bounds u s).1
    rw [show gapHi (mapRow f r)=f (gapHi r) from mapped (i:=r.2) r.1 f (by have := u.step_fits;omega)]
    rw [a.up (gapHi r) (by omega)];omega
  simp [suitable] at s

theorem Enclosed.spread (z : Enclosed h b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (bp : b<p) (k) :
    Enclosed h b (D.take (p-1-U.length)++copies p ((U++D).drop (p-1)) k) := by
  obtain ⟨B,rfl,w⟩ := z
  have e : ([pt h b]++B).take (p-1-U.length)=[pt h b]++B.take (p-1-U.length-1) := by
    rw [List.take_append,List.take_of_length_le (by simp;omega)];rfl
  rw [e]
  apply Enclosed.add ⟨_,rfl,fun r hr=>w _ (List.mem_of_mem_take hr)⟩
  intro r hr
  induction k with
  | zero => simp [RawTransientClosure.copies] at hr
  | succ k ih =>
    rw [RawTransientClosure.copies,List.mem_append] at hr
    rcases hr with m|m
    · exact ih m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    rw [←List.append_assoc] at mq
    exact (w q (tail_drop (H:=U++[pt h b]) (p:=p) (by simp;omega) _ mq)).move
      (by intro x l;unfold sh;split <;> omega) (.inl (by unfold sh;split <;> omega))
      (by intro x l;unfold sh;split <;> omega)

theorem Enclosed.map (z : Enclosed h b D) (a : At h b f) :
    Enclosed (f h) (f b) (tr f D) := by
  have up (x) (u : b≤x) : f b≤f x := by rw [a.up x u];omega
  obtain ⟨B,rfl,w⟩ := z
  rw [tr_add,show tr f [pt h b]=[pt (f h) (f b)] by simp [tr,pt,mapRow,a.low,a.add]]
  refine ⟨_,rfl,?_⟩
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rcases w _ hq with y|⟨p,i,j,m,n,l,rfl⟩
  · left
    refine ⟨by simpa [mapRow] using y.1,fun x hx=>?_⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    rcases y.2 _ hu with rfl|k
    · exact .inl rfl
    exact .inr (up _ k)
  exact .inr ⟨_,_,_,up _ m,up _ n,up _ l,by simp [mapRow,a.low]⟩

def Bound (R : Test) : Test := fun h b D=>Enclosed h b D ∧ R h b D

theorem enclosed_ind (R : Test) (done : ∀ h b,R h b [pt h b])
    (step : ∀ h b D,Next (Bound R) h b D → R h b D)
    (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (z : Enclosed h b D) (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked (U++D)) :
    Mobile (Bound R) h b D := by
  have ac := acc_transGen_iff.mpr ((ranked_iff_acc v).mp r)
  suffices ∀ X,Acc (Relation.TransGen (StepR rawStep)) X → ∀ D,X=U++D → Enclosed h b D →
      Valid X → Stable X → Ranked X → Mobile (Bound R) h b D from this _ ac D rfl z v s r
  intro X ax
  induction ax with
  | intro X _ ih =>
    rintro D rfl z v s r
    refine ⟨by obtain ⟨B,rfl,_⟩ := z;simp,fun f a=>⟨z.safe hh hb v a,z.map a,?_⟩⟩
    obtain ⟨B,rfl,w⟩ := z
    rcases nil_or_last B with rfl|⟨T,t,rfl⟩
    · simpa [tr,pt,mapRow,a.low,a.add] using done (f h) (f b)
    let E := [pt h b]++T
    have g : Enclosed h b E := ⟨T,rfl,fun _ m=>w _ (List.mem_append_left _ m)⟩
    have last := w t (by simp)
    rw [←List.append_assoc [pt h b],←List.append_assoc] at v s r ih
    change Valid (U++E++[t]) at v
    have pre := List.prefix_append (U++E) [t]
    have vu := v.prefix (List.prefix_of_prefix_length_le v.starts pre
      (by change 2≤_;rw [List.length_append];omega)) pre
    have sub := strict v s vu r
    have se := stable_prefix v s pre
    have ge := ih _ sub E rfl g vu se (under_rank v s r (.pre .self pre vu.starts)).2.2
    rw [←List.append_assoc [pt h b],tr_add]
    change R _ _ (tr f E++[mapRow f t])
    apply step
    intro V eq q l
    rw [←List.append_assoc] at q l ⊢
    have F := At.renameZone a hh hb ad eq
    rcases last with tall|⟨p,i,j,lo,_,_,rfl⟩
    · by_cases cp : copied (V++tr f E++[mapRow f t])=none
      · have ca : Raw.case (V++tr f E++[mapRow f t])=.del := by
          rw [Raw.case,if_neg (by simp;have := F.le;omega),if_pos cp]
        have br : Branch (V++tr f E++[mapRow f t]) (fun _=>V++tr f E) := by
          refine ⟨fun _=>.single ⟨0,by rw [rawStep,ca];simp⟩,?_⟩
          simp only [forall_const]
          constructor
          · exact fun rk=>RawLiteralReach.Reaches.ranked (.single ⟨0,by rw [rawStep,ca];simp⟩) rk
          rintro ⟨α,rk⟩
          exact ⟨α,.del ca (by simpa using rk)⟩
        exact ⟨_,br,fun _=>⟨_,0,by rw [copies_one],ge.map a⟩⟩
      obtain ⟨A,y,e,br⟩ := zone_call a hh hb ad eq g tall v se q
        (stable_prefix q l (List.prefix_append ..)) cp
      obtain ⟨va,sa,ra⟩ := under_rank v s r (.step .self e)
      exact ⟨_,br,fun _=>⟨_,0,by rw [copies_one],(ih _ (.single e) A rfl y va sa ra).map a⟩⟩
    have m : mapRow f ([0,1,2,p,i,j],3)=([0,1,2,f p,f i,f j],3) := by simp [mapRow,F.fix]
    rw [m] at q ⊢
    have big : 3≤f p := by rw [a.up _ lo];omega
    have br := limit_branch (fun n=>(node_run big q n).2)
    refine ⟨_,br,fun n=>?_⟩
    rcases lo.eq_or_lt with rfl|bp
    · refine ⟨_,count n,?_,ge.map a⟩
      rw [count_eq,show f b-1=V.length by omega,List.take_left,List.drop_left]
    let A := E.take (p-1-U.length)++copies p ((U++E).drop (p-1)) (2^(n+1))
    have ne : StepR rawStep (U++A) (U++E++[([0,1,2,p,i,j],3)]) := by
      have u := (node_run (by omega : 3≤p) v n).2
      rw [lay (by omega : U.length<p)] at u
      exact ⟨n,u⟩
    obtain ⟨va,sa,ra⟩ := under_rank v s r (.step .self ne)
    refine ⟨_,0,?_,(ih _ (.single ne) A rfl (g.spread hh hb ad bp _) va sa ra).map a⟩
    rw [copies_one]
    exact F.lay g.zone (by omega : U.length<p) _

/-- Rank suffices for mobility, including changes of the external name. -/
theorem enclosed_good (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (z : Enclosed h b D) (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked (U++D)) :
    Good h b D := by
  have y := enclosed_ind Live Live.done
    (fun _ _ _ g=>Live.step (g.mono fun _ _ _ l=>l.2)) hh hb ad z v s r
  exact ⟨y.1,fun _ a=>⟨(y.2 _ a).1,(y.2 _ a).2.2⟩⟩

#print axioms Enclosed.safe
#print axioms Enclosed.spread
#print axioms Enclosed.map
#print axioms enclosed_ind
#print axioms enclosed_good
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

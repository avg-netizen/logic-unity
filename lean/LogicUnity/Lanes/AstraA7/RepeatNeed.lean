import LogicUnity.Lanes.AstraA7.RepeatPointer
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem Need.single (n : Need P V h b Z p) (e : P=[([0,1,2],1)]) : Z=V ∧ p=h := by
  cases n with
  | start => exact ⟨rfl,rfl⟩
  | lead a => simp [e] at a
  | @call U _ _ _ t _ _ _ lo _ _ _ =>
    have a : U=[] := by simpa using congrArg List.length e
    simp [a] at e
    rw [e] at lo
    contradiction
  | pop v _ | read v _ _ =>
    have l := congrArg List.length e
    simp only [List.length_append,List.length_singleton] at l
    have := v.base_len;omega

/-- Every generated interior address is reached by a single low read
after an old route. The earlier context has not changed at all. -/
theorem Need.source (n : Need Q V h b Z p) (u : Under Floor.F P) (q : Route P Q)
    (hb : h<b) (hi : b<p) :
    ∃ U t y,Valid U ∧ Route P (U++[t]) ∧ ReadAt (U.length+1) t 2 y ∧
      Z=placed U V h b ∧ p=rename h b (b+1) y := by
  induction n with
  | start | lead => omega
  | pop v _ ih => exact ih (.pop q v) hb hi
  | call lo ca ma _ ih => exact ih (.call q lo ca ma) hb hi
  | @read U V Z t h b p x y v a r _ =>
    obtain rfl := no_long_read (sub u q.under) v a
    have e : U.take (2-1)=[([0,1,2],1)] := by
      obtain ⟨D,d⟩ := v.starts
      rw [←d];rfl
    exact ⟨U,t,y,v,q,a,r.single e⟩

/-- The repetition in floor_suffix at every address strictly above b+1
is literally the image of a strict predecessor, for every finite count. -/
theorem Need.inner (n : Need P V h b Z p) (u : Under Floor.F P) (r : Ranked P)
    (hb : h<b) (ad : V.length+1=b) (hi : b+1<p) (k) :
    ∃ Q,Relation.TransGen (StepR rawStep) Q P ∧ Under P Q ∧
      spreadAt Z p k=placed Q V h b := by
  obtain ⟨U,t,y,vu,q,a,rfl,rfl⟩ := n.source u .here hb (by omega)
  rcases a with ⟨_,_,rfl⟩|⟨_,lo,up,rfl⟩
  · simp [rename] at hi
  have g := AstraA9.under_floor _ u
  obtain ⟨v,s,rt'⟩ := under_rank g.valid g.stable r q.under
  exact ⟨spreadAt U y k,q.descend g.valid g.stable r (spread_strict lo v s rt' k),
    sub q.under (spread_under lo v k),placed_spread hb ad (by omega) (by omega) k⟩

theorem need_head (u : Under Floor.F P) (hb : h<b) :
    Need P V h b Z (b+1) ↔
      ∃ U,Valid U ∧ Route P (U++[rt (U.length+1)]) ∧ Z=placed U V h b := by
  constructor
  · intro n
    obtain ⟨U,t,y,v,q,a,rfl,e⟩ := n.source u .here hb (by omega)
    rcases a with ⟨rfl,_⟩|⟨_,lo,_,_⟩
    · exact ⟨U,v,q,rfl⟩
    simp [rename,show y≠0 by omega,show y≠1 by omega] at e
    omega
  rintro ⟨U,v,q,rfl⟩
  apply q.need
  rw [show b+1=rename h b (b+1) 2 by simp [rename]]
  exact .read v (.inl ⟨rfl,rfl,rfl⟩) .start

theorem Need.all_counts (n : Need P V h b Z p) (u : Under Floor.F P) (r : Ranked P)
    (l : LongTail P) (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (w : Valid (placed P V h b)) (s : Stable (placed P V h b))
    (start : Ranked (placed base V h b)) (roots : Roots P V h b) (k) :
    Ranked (spreadAt Z p k) := by
  have g := AstraA9.under_floor _ u
  have y := (repeat_iff g.valid g.stable r l hh hb ad w s start).mpr ⟨roots,no_replays u⟩
  have a := n.actual hh hb ad (.inl ⟨g.valid,g.stable⟩) w s
  obtain ⟨v,t,x⟩ := under_rank w s y a
  have lo : 3≤p := by have := n.location hb;omega
  exact (ask_all lo v t).mp x k

#print axioms Need.single
#print axioms Need.source
#print axioms Need.inner
#print axioms need_head
#print axioms Need.all_counts
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

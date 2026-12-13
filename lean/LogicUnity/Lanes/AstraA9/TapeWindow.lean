import LogicUnity.Lanes.AstraA9.TapeNames

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier
open RawAffineTransient RawRelativeClosure RawUnderExact RawMacroLeaves LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA8 (hd)
variable {P Q H Z : Pat} {r : R} {c : Clause} {x y z i j k a h b : ℕ}

def Singles := ∀ c, c=.entry ∨ c=.root ∨ c=.node → LocalTest c

theorem Singles.entry (s : Singles) (p : Book P) (e : P.length+1=k)
    (l : Live P (.link h b)) (u : Under post (P++[w4 h b k])) (a : Ranked P) :
    Ranked (P++[w4 h b k]) := by
  have t := Rule.entry p e l
  obtain ⟨v,_,_⟩ := under_two _ (under_trans at_post u)
  have vv := v.prefix p.starts (List.prefix_append ..)
  have hh := (l.edgeOrd p).1
  apply Two.pair_rank v vv a
  intro m
  exact (t.rank (under_trans at_post u) m).mpr
    (s _ (.inl rfl) _ _ _ t u (.inl (show h≠0 by omega)) m a)

/-- The fixed b of the window is occupied by a node. No small
translated call with that lower cut can be a completing pair. -/
theorem Singles.small (s : Singles) (p : Book P) (l : Live P (.link h b))
    (sm : Two.Small h b r) (pre : P <+: Z) : Two.Check (Under post) Z r := by
  intro u _ _ m a
  obtain ⟨c,Y,t,Q,e,w⟩ := (post_under _ u).rule m
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
  have hh := (l.edgeOrd p).1
  have hb := (l.edgeOrd p).2
  have ne : hd r≠0 := by unfold Two.Small at sm;omega
  apply (w.rank (under_trans at_post u) m).mpr
  suffices co : c=.entry ∨ c=.root ∨ c=.node from
    s _ co _ _ _ w u (.inl ne) m a
  cases w with
  | entry | root | node => simp
  | cap | faceRow => simp [Two.Small,seven,face] at sm
  | @pair Y x y z i q d t =>
    rcases sm with ⟨bad,_⟩|⟨_,eq,_⟩
    · simp [w4] at bad
    change i=b at eq
    subst b
    obtain ⟨f,g,j,r⟩ := l.points
    have bad := (q.snoc (.root d t)).unique (pre.sublist.subset r)
      (show w5 x y z i ∈ Y++[w5 x y z i] by simp) rfl
    simp [w5,w6] at bad

theorem Singles.base_face (s : Singles) (p : Book P) (e : P.length+1=k)
    (lo : 2<a) (ah : a<h) (l : Live P (.link h b))
    (u : Under post (P++[face 0 1 2 a h b k])) (r : Ranked P) :
    Ranked (P++[face 0 1 2 a h b k]) := by
  obtain ⟨v,st,_⟩ := under_two _ (under_trans at_post u)
  have hb := (l.edgeOrd p).2
  have bk : b≤P.length := l.le
  let U := P.take (a-1)
  have ad : U.length+1=a := by simp [U];omega
  have pre : U <+: P := List.take_prefix ..
  have shape : (face 0 1 2 a h b k=largeCap h b ∧ a=h ∧ k=b+1) ∨ face 0 1 2 a h b k=largeFace a h b k :=
    .inr rfl
  obtain ⟨ca,ma⟩ := big_copy ad pre e v st shape
  have call : Under post (Two.image P (rename h b k) U) :=
    .step u ⟨0,by erw [RawCallOrder.rawStep,ca];exact ma⟩
  apply (Two.cap_face ad pre e v st r shape).mpr
  constructor
  · have t : base <+: U := List.prefix_of_prefix_length_le p.starts pre
      (by change 2≤_;omega)
    have pref : P++[w4 h b k] <+: Two.image P (rename h b k) U := by
      obtain ⟨D,d⟩ := t
      rw [←d,Two.image_add (U:=base) (by decide),Two.image_base]
      exact List.prefix_append ..
    exact s.entry p e l (.pre call pref (p.starts.trans (List.prefix_append ..))) r
  intro X t _ _ vx _ _ low path w sw m a
  exact s.small p l (Two.small (rowAt_last vx) low) (List.prefix_append ..)
    (under_trans call path) w sw m a

end LogicUnity.Lanes.AstraA9.Tape

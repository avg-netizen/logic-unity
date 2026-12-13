import LogicUnity.Lanes.AstraA9.TapeSplit
namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier
open RawCallOrder (StepR rawStep)
open RawAffineTransient RawRelativeClosure RawUnderExact RawMacroLeaves LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA8 (hd)
variable {P Q H : Pat} {r : R} {c : Clause} {x y z i j k : ℕ}

def Rest := ∀ c, c≠.pair → LocalTest c

theorem Rest.pay (all : Rest) (t : Rule c P r Q) (np : c≠.pair) (ne : hd r≠0)
    (lo : 2≤cutLo r) (u : Under post (P++[r])) (a : Ranked P) :
    Ranked (P++[r]) := by
  have y := under_trans at_post u
  obtain ⟨v,s,_⟩ := under_two _ y
  have sz := v.base_len
  have big : 2<(P++[r]).length := by
    by_contra! bad
    have h := v.starts.eq_of_length (show base.length=(P++[r]).length from (le_antisymm bad sz).symm)
    have eq := (List.append_singleton_inj.mp
      (show [([0,1,2],1)]++[w4 0 1 2]=P++[r] from h)).2
    exact ne (eq ▸ rfl)
  have vv : Valid P := by simpa using v.dropLast big
  by_cases cp : copied (P++[r])=none
  · obtain ⟨α,b⟩ := a
    exact ⟨α,.del (by rw [Raw.case,if_neg big.ne',if_pos cp]) (by simpa using b)⟩
  have m := Two.can_move (rowAt_last v) lo vv cp
  exact (t.rank y m).mpr (all c np _ _ _ t u (.inl ne) m a)

/-- In the base pair's cap window every small read is a non-pair.
Its second name is at most the retained node's address. If this were
the preceding root's address the node would itself be a root. -/
theorem Rest.window (all : Rest) (V : Pat) (x y z i j : ℕ) (t : R)
    (head : hd t=0) (lo : cutLo t=2) :
    Two.Check (Under post) (V++[w6 x y z i j]) t := by
  apply Two.reduce _ (under_closed post) head lo
  intro Z r h b hh hb le sm pre u _ _ m a
  obtain ⟨c,P,r',Q,e,w⟩ := (post_under _ u).rule m
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
  have ne : hd r≠0 := by unfold Two.Small at sm;omega
  have np : c≠.pair := by
    rintro rfl
    cases w with
    | @pair Y l n d k q ad _ =>
      have kb : k=b := by
        rcases sm with ⟨bad,_⟩|⟨_,eq,_⟩
        · simp [w4] at bad
        exact eq
      have eq := pre.eq_of_length_le (by
        simp only [List.length_append,List.length_singleton] at le ⊢;omega)
      have bad := (List.append_singleton_inj.mp eq).2
      simp [w5,w6] at bad
  exact (w.rank (under_trans at_post u) m).mpr (all _ np _ _ _ w u (.inl ne) m a)

theorem Rest.pair (all : Rest) : LocalTest .pair := by
  intro U r Q t u _ m a
  cases t with
  | @pair P x y z i p e l =>
    obtain ⟨v,s,_⟩ := under_two _ (under_trans at_post u)
    have st := stable_prefix v s (List.prefix_append ..)
    have ma := M_pair st p l e
    have child : Under post (frame P x y z i++[w7 x y z i]) :=
      .step u ⟨0,by erw [rawStep,m];exact ma⟩
    obtain ⟨w,sw,_⟩ := under_two _ (under_trans at_post child)
    let F := frame P x y z i
    have pre : F <+: F++[w7 x y z i] := List.prefix_append ..
    have q := frame_book p l e
    have yF := child.pre pre q.starts
    have zi : z< i := by have : z≤P.length := l.le;omega
    have lv : Live F (.level x y z) := (l.add (r:=w5 x y z i) zi).add zi
    have link : Live F (.link i (i+1)) := .fresh (by simp [Key.endAt,e]) .edge
    rcases l.levelInfo p with ⟨rfl,rfl,rfl⟩|⟨H,B,g,_,_,_,qH,tH,_⟩
    · by_cases hi : 3< i
      · have prev := (List.prefix_append P [rt i]).trans (List.prefix_append _ [pt i (i+1)])
        have pref := (List.prefix_append (P++[rt i]) [pt i (i+1)]).trans pre
        have old : Ranked P := (under_ranked
          (w.prefix (p.starts.trans (List.prefix_append ..)) pref)
          (stable_prefix w sw pref) a _ (.pre .self (List.prefix_append ..) p.starts)).2.2
        have vf := w.prefix q.starts pre
        have sf := stable_prefix w sw pre
        have rf : Ranked F := by
          unfold F frame at vf sf ⊢
          rw [List.append_assoc] at vf sf ⊢
          exact ((strong_root hi).child (pointer _ _) hi rfl).apply e vf sf old
        apply all.window _ _ _ _ _ _ _ rfl rfl child w sw _ rf
        obtain ⟨c,_⟩ := big_copy (U:=P) (h:=i) (b:=i+1) (c:=i+2) e prev
          (show F.length+1=i+2 by simp [F,frame,e]) w sw (.inl ⟨rfl,rfl,rfl⟩)
        exact c
      have eq := p.starts.eq_of_length (show base.length=P.length by
        change 2=P.length;omega)
      subst P
      have h : i=3 := e.symm
      subst i
      exact (ranked_iff_child v m ma).mp (ranked_under floor_ranked
        (.pre .self (show four <+: Floor.F from ⟨[w6 0 1 2 3 5],rfl⟩) four_book.starts))
    · have xy := tH.edgeOrd qH
      have lv' := l.add (r:=w5 x y z i) zi
      have rn : Ranked F := all.pay
        (.node (p.snoc (.root e l)) (by simp [e]) lv' zi (.fresh e .root))
        (by decide) (show x≠0 by omega) (show 2≤y by omega) yF a
      exact all.pay (.cap q (by simp [frame,e]) lv zi link) (by decide)
        (show x≠0 by omega) (show 2≤z by have := l.ord p;omega) child rn

theorem reduced : Ranked (Stages.startTape 2) ↔ Rest :=
  local_iff.trans ⟨fun h c _=>h c,fun a c=>by
    by_cases h : c=.pair
    · subst c; exact a.pair
    exact a c h⟩

#print axioms reduced
end LogicUnity.Lanes.AstraA9.Tape

import LogicUnity.Lanes.AstraA7.UniformHistory
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


/-- A local comparison. Each transported branch is matched in the
original context up to a prefix of a strict descendant. -/
def Replay (U : Pat) (h b : ℕ) (K : Pat → Prop) :=
  ∀ D : Pat,K D → 0<D.length ∧ ∀ f,At h b f → Safe (f h) (f b) (tr f D) ∧
    (D=[pt h b] ∨ ∀ V : Pat,V.length+1=f b →
      Valid (V++tr f D) → Stable (V++tr f D) →
      ∃ q,Branch (V++tr f D) q ∧ ∀ m,∃ E n Q,K E ∧
        Relation.TransGen (StepR rawStep) Q (U++D) ∧ U++E <+: Q ∧
        q m=V++copies (f b) (tr f E) (n+1))

variable {K : Pat → Prop}

theorem replay_good (z : Replay U h b K) (d : K D) (baseU : base <+: U)
    (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked (U++D)) : Good h b D := by
  have a := acc_transGen_iff.mpr ((ranked_iff_acc v).mp r)
  clear r
  suffices ∀ P,Acc (Relation.TransGen (StepR rawStep)) P → Valid P → Stable P →
      ∀ D,K D → P=U++D → Good h b D from this _ a v s D d rfl
  intro P ax
  induction ax with
  | intro P below ih =>
    rintro v s D d rfl
    refine ⟨(z D d).1,fun f k=>?_⟩
    obtain ⟨safe,t⟩ := (z D d).2 f k
    refine ⟨safe,?_⟩
    rcases t with rfl|t
    · exact ((pointer h b).2 _ k).2
    apply Live.step
    intro V ad w l
    obtain ⟨q,o,g⟩ := t V ad w l
    refine ⟨q,o,fun m=>?_⟩
    obtain ⟨E,n,Q,e,path,pre,eq⟩ := g m
    have validPath : ∀ A,Relation.TransGen (StepR rawStep) A (U++D) → Valid A ∧ Stable A := by
      intro A u
      induction u using Relation.TransGen.head_induction_on with
      | single p => exact ⟨raw_call_valid v p.choose_spec,raw_stable v s p⟩
      | head p _ j => exact ⟨raw_call_valid j.1 p.choose_spec,raw_stable j.1 j.2 p⟩
    obtain ⟨vq,sq⟩ := validPath Q path
    have rq := (ranked_iff_acc vq).mpr (acc_transGen_iff.mp (below _ path))
    have ve := vq.prefix (baseU.trans (List.prefix_append ..)) pre
    have sub := RawStablePrefixAccess.complete_prefix_reached vq sq rq ve.base_len pre.length_le
    rw [←List.prefix_iff_eq_take.mp pre] at sub
    have strict : Relation.TransGen (StepR rawStep) (U++E) (U++D) := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp sub with rfl|a
      · exact path
      exact a.trans path
    exact ⟨tr f E,n,eq,(ih _ strict ve (stable_prefix vq sq pre) E e rfl).map k⟩

theorem accessible_interval (ad : U.length+1=b) (hh : 3<h) (hb : h<b) (hc : 7≤c)
    (cut : b+D.length=c) (z : Replay U h b K) (d : K D)
    (x : Archive h b c (U++D++[face h b c]) V) (a : History c V W)
    (v : Valid (showAt W c (W.length+1) [])) (s : Stable (showAt W c (W.length+1) []))
    (r : Ranked (U++D)) :
    Ranked (showAt W c (W.length+1) []) ↔ BaseRead (showAt W c (W.length+1) []) U h := by
  have pre : U++D <+: showAt W c (W.length+1) [] :=
    (List.prefix_append ..).trans (x.pre.trans (a.pre.trans (List.prefix_append ..)))
  have u := List.prefix_of_prefix_length_le v.starts ((List.prefix_append U D).trans pre)
    (by change 2≤U.length;omega)
  have g := replay_good z d u (v.prefix (u.trans (List.prefix_append ..)) pre) (stable_prefix v s pre) r
  exact terminal_iff ad hh hb hc cut g x a v s r

#print axioms replay_good
#print axioms accessible_interval

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation

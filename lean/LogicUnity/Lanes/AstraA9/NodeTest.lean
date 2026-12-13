import LogicUnity.Lanes.AstraA9.Replica
import LogicUnity.Lanes.AstraA9.StackTail

/-! Old-book induction. All strict old descendants, including every
finite number of unmodified suffix copies, can be assumed acting. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open Uniform
variable {P Q H B U V D S T E : Pat} {r : R} {x y z i j k h n b c p : ℕ}
namespace Receive
open Two (body)
open Two.Param (World Level Persistent Acts Block push_persistent)
variable {w : World} {l : Level w}

open CopyStep (stored start)

open RawStableFrontier

def Minimal (Y : Pat) (p : ℕ) :=
  let Z := Y++[pt p (Y.length+1)]
  Under Floor.F Z ∧ Book Y ∧ Live Y (.aim p) ∧ ¬ Ready Y p ∧
    ¬ Two.ActsOn Z ∧ Two.ActsOn Y ∧ (∀ k, Two.ActsOn (Two.spreadAt Y p k)) ∧
    ∀ Q, Relation.TransGen (StepR rawStep) Q Z → Two.ActsOn Q

theorem minimize (a : Under Floor.F P) (bad : ¬ Two.ActsOn P) :
    ∃ Y p, Under P (Y++[pt p (Y.length+1)]) ∧ Minimal Y p := by
  have acc := acc_transGen_iff.mpr ((ranked_iff_acc (under_floor _ a).valid).mp
    (ranked_under floor_ranked a))
  induction acc with
  | intro P _ ih =>
    by_cases all : ∀ Q, Relation.TransGen (StepR rawStep) Q P → Two.ActsOn Q
    · have g := under_floor _ a
      have rank := ranked_under floor_ranked a
      rcases Two.base_or_more g.valid with rfl|⟨Y,r,rfl,v⟩
      · exact (bad Two.base_acts).elim
      have pre := all Y (Two.strict g.valid g.stable v rank)
      by_cases lo : 2≤cutLo r
      · exact (bad (Two.internal v g.valid g.stable lo pre fun Q ca ma=>
          all Q (.single ⟨0,by erw [rawStep,ca];exact ma⟩))).elim
      obtain ⟨b,z⟩ := g.low v (by omega)
      rcases z with rfl|⟨p,l,_,t,rfl⟩
      · exact (bad (Two.root_acts pre v)).elim
      exact ⟨Y,p,.self,a,b,t,fun x=>bad (x.node v g.valid),bad,pre,
        fun k=>all _ (Two.spread_strict l g.valid g.stable rank k),all⟩
    push Not at all
    obtain ⟨Q,e,n⟩ := all
    have d := Two.under_call e
    obtain ⟨Y,p,u,z⟩ := ih Q e (under_trans a d) n
    exact ⟨Y,p,under_trans d u,z⟩

theorem break_minimal (a : Under Floor.F U) (t : BreakAtNode U) :
    ∃ Y p, Under U (Y++[pt p (Y.length+1)]) ∧ Minimal Y p := by
  obtain ⟨_,_,_,_,q,_,_,bad⟩ := t
  obtain ⟨Y,p,u,z⟩ := minimize (under_trans a q.under) bad
  exact ⟨Y,p,under_trans q.under u,z⟩

theorem Minimal.no_chart (t : Minimal P p) (v : Valid H) (x : Two.ActsOn H)
    (e : P++[pt p (P.length+1)]=H++B) :
    ¬ StackAction.Chart (H.length+1) (H.length+1) B := by
  intro y
  apply t.2.2.2.2.1
  rw [e]
  exact StackAction.chart_acts v x y

theorem Minimal.no_replica (t : Minimal (many P h U k) (start h U j))
    (hh : 3<h) (ad : P.length+1=h) (pa : universal P) (u : universal U) : k≤j := by
  by_contra! lt
  have v := t.2.1.valid
  rw [CopyStep.many_stored] at v
  have vr := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
    (by change 2≤_;simp;omega)) (List.prefix_append ..)
  have vp := vr.prefix (List.prefix_of_prefix_length_le vr.starts (List.prefix_append ..)
    (by change 2≤_;omega)) (List.prefix_append ..)
  exact t.2.2.2.1 (replica_ready hh vp ad pa u vr lt)

theorem bare_replica (n m : ℕ) (ad : (Floor.bare n).length+1=h)
    (hh : 3<h) (lt : j<k) (v : Valid
      (many (Floor.bare n) h (Floor.bare m) k++[pt (start h (Floor.bare m) j)
        ((many (Floor.bare n) h (Floor.bare m) k).length+1)])) :
    Two.ActsOn (many (Floor.bare n) h (Floor.bare m) k++[pt (start h (Floor.bare m) j)
        ((many (Floor.bare n) h (Floor.bare m) k).length+1)]) := by
  have d := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
    (by change 2≤_;simp [many,frame];omega)) (List.prefix_append ..)
  have vr : Valid (Floor.bare n++[rt h]) := by
    rw [CopyStep.many_stored] at d
    exact d.prefix ((Two.bare_under n).2.1.starts.trans (List.prefix_append ..)) (List.prefix_append ..)
  exact (replica_ready hh (Two.bare_under n).2.1 ad (Two.Param.bare_acts n)
    (Two.Param.bare_acts m) vr lt).node d v

theorem firstEntry_occurs : Under Floor.F firstEntry := by
  have q : StepR rawStep (frame base 0 1 2 3++[w7 0 1 2 3]) (Floor.bare 1) := ⟨0,by decide⟩
  exact .step (.step (Two.bare_under 1).1 q) ⟨0,by decide⟩

#print axioms minimize
#print axioms break_minimal
#print axioms Minimal.no_chart
#print axioms Minimal.no_replica
#print axioms bare_replica
#print axioms firstEntry_occurs
end Receive
end LogicUnity.Lanes.AstraA9

import LogicUnity.Lanes.AstraA8.LongFrame
import LogicUnity.Lanes.AstraA7.RepeatNeed

/-! Identify the exact W6 and insertion at the last root. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableFrontier RawCallOrder
open RawMacroLeaves RawTransientClosure RawRelativeClosure RawUnderExact
open LogicUnity.Lanes.AstraA (Named.bo)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation (root_copy)
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame)
variable {h b c d e i j k n m : ℕ} {P U V W D S T E X Z : Pat} {f g : ℕ → ℕ}

def oldRoot (j : ℕ) := Floor.bare (j+1)++[rt (5+2*j)]

theorem old_pointer (lt : j<n) :
    Under (Floor.bare (n+1)) (oldRoot j++[pt (5+2*j) ((oldRoot j).length+1)]) := by
  have pre : Floor.bare (j+1+1)<+:Floor.bare (n+1) := by
    induction n,lt using Nat.le_induction with
    | base => simp
    | succ n _ ih => rw [bare_step n];exact ih.trans (List.prefix_append ..)
  have a := Under.pre (.self (P:=Floor.bare (n+1))) pre (bare_under _).2.1.starts
  have v := (bare_under (j+1+1)).2.1
  have ad := (bare_call j).1
  have m := (bare_call j).2
  have e : Floor.bare (j+1+1)=oldRoot j++[AstraA7.Stages.pair 2 (5+2*j) (5+2*j+1)] := by
    rw [bare_step,oldRoot,List.append_assoc];rfl
  rw [e] at v m a
  have w : Valid (oldRoot j) := by simpa using v.dropLast (by simp [oldRoot];omega)
  have ca := can_move (RawAffineTransient.rowAt_last v) (show 2≤5+2*j by omega) w
    (by intro z;rw [M,z] at m;contradiction)
  have q := Under.step a (show StepR rawStep _ _ from ⟨0,by erw [rawStep,ca];exact m⟩)
  rw [show (oldRoot j).length=5+2*j by simp [oldRoot,ad]]
  exact .pre q (List.prefix_append ..) (w.starts.trans (List.prefix_append ..))

theorem PairStage.ready (s : PairStage (Floor.bare (n+1)) (5+2*n) j D c) (lt : j<n) :
    ReadyAt (Floor.bare (n+1)) (5+2*n) (oldRoot j) (5+2*j) := by
  have a := old_pointer lt
  obtain ⟨_,v,t⟩ := bare_under (n+1)
  obtain ⟨w,_,r⟩ := under_rank v t s.start a
  have ad := (bare_call j).1
  have e : (oldRoot j).length=5+2*j := by simp [oldRoot,ad]
  have all := carries_roots s.high (V:=host _ _) (by simp [host,s.address])
    (bare_under _).2.1 (long_bare _) (s.earlier j le_rfl)
  rw [ad] at all
  have one := all 1
  rw [copies_one] at one
  refine ⟨a,one.1,one.2.1,by omega,by omega,r,fun k=>?_⟩
  rw [spreadAt,oldRoot,show 5+2*j-1=(Floor.bare (j+1)).length by omega,List.take_left,List.drop_left]
  exact (all k).2.2

theorem PairStage.insertion_iff (s : PairStage P h j D c) :
    let i := c+(3+2*j)
    let Z := pairHead P h D c j++[w5 h (h+1) c i]
    Ranked (readFrame P h D c j) ↔ Mixed (readFrame P h D c j) Z i := by
  intro i Z
  have u := s.read_under
  have g := AstraA9.under_floor _ u
  constructor
  · intro r G _ _ _ q
    exact (under_rank g.valid g.stable r q).2.2
  intro mix
  have hh := s.high
  have l := pairHead_size (j:=j) s.address s.size
  have ad := s.address
  have sz : Z.length=i := by simp [Z,l,i]
  have gd := AstraA9.under_floor _ (floor_pre u
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..))
    (by simp [host];omega : 2≤(host P h++D).length))
  apply mixed_action hh (by omega : h<h+1) (by simp [host];omega)
    s.inside gd.valid gd.stable s.receiver (show Ranked Z from s.root)
    (by have := s.bounds.1;unfold i;omega) sz.ge (j:=i) (i:=i+1)
    (by omega) rfl g.valid g.stable mix
  intro k q
  have y := (s.earlier j le_rfl).localize hh (by omega) s.bounds.1 (bare_under _).2.1 (long_bare _)
  have a := (root_layer (V:=host P h) (h:=h) (b:=h+1) (by simp [host,ad]) c i).repeat
    hh (by omega) s.bounds.1 y (by rw [run_length];unfold i;omega) k
  have path := sub u q
  unfold Z at path ⊢
  rw [spreadAt,show i-1=(pairHead P h D c j).length by unfold i;omega,List.take_left,
    List.drop_left,pairHead,image,List.append_assoc] at path ⊢
  exact (a.get s.size s.inside s.receiver path).2

theorem PairStage.insertions (s : PairStage P h j D c) :
    let i := c+(3+2*j)
    let H := pairHead P h D c j
    let B := [w5 h (h+1) c i]
    ∀ G : Pat, Under (readFrame P h D c j) (H++G++tr (sh i G.length) B) →
      Ranked (H++G++tr (sh i G.length) B) := by
  have g := AstraA9.under_floor _ s.read_under
  exact fun _ q=>(under_rank g.valid g.stable s.read_rank q).2.2

theorem over_frame_insertions : OverFrame ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n) :=
  bo_over_frame.symm.trans floor_insertions

#print axioms old_pointer
#print axioms PairStage.ready
#print axioms PairStage.insertion_iff
#print axioms PairStage.insertions
#print axioms over_frame_insertions
end LogicUnity.Lanes.AstraA8.Transform

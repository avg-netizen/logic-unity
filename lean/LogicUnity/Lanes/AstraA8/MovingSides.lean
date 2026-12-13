import LogicUnity.Lanes.AstraA8.MovingTest

/-! Separate the two ways a nondecreasing moving distance is possible.
The two tests are independent even if successive witnesses alternate. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

inductive Side where
  | early
  | split

def OnSide (side : Side) (n p : ℕ) (s : R) :=
  match side with
  | .early => src s<p
  | .split => n<src s

def MovingSide (side : Side) (i : ℕ) (y x : Checked) :=
  MovingTest i y x ∧
  let p := x.op.f i
  ∃ q T r k W s V t, WideCaller i y q ∧ Donors x i q ∧ Below (y.op.K++[q]) y.output ∧
    SavedRead x y i q T r k ∧ ¬Light p T ∧ T<+:W ∧ W<+:y.op.K ∧
    Below (Repeated p T k) (W++[s]) ∧ StepR rawStep V (W++[s]) ∧ Below V (y.op.K++[q]) ∧
    ShortTail T.length p (x.distance i) q (W++[s]) ∧ t∈V.drop T.length ∧
    LongRow p (x.distance i) q t ∧ Crossing T.length p q s t W ∧ OnSide side T.length p s

theorem MovingTest.choose (e : MovingTest i y x) :
    MovingSide .early i y x ∨ MovingSide .split i y x := by
  obtain ⟨q,T,r,k,w,don,after,saved,light,W,s,V,t,pre,sub,len,l,g,b,old,m,a,c⟩ :=
    e.2.2.2.2
  have wk : W<+:y.op.K := List.prefix_of_prefix_length_le sub (List.prefix_append ..)
    (by simp at len;omega)
  have choose (side) (h : OnSide side T.length (x.op.f i) s) : MovingSide side i y x :=
    ⟨e,q,T,r,k,W,s,V,t,w,don,after,saved,light,pre,wk,l,g,b,old,m,a,c,h⟩
  exact c.elim (fun u=>.inl (choose .early u.1)) (fun u=>.inr (choose .split u.1))

theorem two_sides {α : Type} {L R : α → α → Prop} (a : WellFounded L)
    (b : WellFounded R) (v : ℕ → α)
    (all : ∀ j k, j<k → L (v k) (v j) ∨ R (v k) (v j)) : False := by
  let blue := fun j=>∀ k, j<k → R (v k) (v j)
  have next (j : ℕ) : ∃ k, j≤k ∧ blue k := by
    induction j using (InvImage.wf v a).induction with
    | h j ih =>
      by_cases z : blue j
      · exact ⟨j,le_rfl,z⟩
      unfold blue at z
      push Not at z
      obtain ⟨k,l,n⟩ := z
      obtain ⟨i,t,g⟩ := ih k ((all _ _ l).resolve_right n)
      exact ⟨i,l.le.trans t,g⟩
  have no (j : ℕ) : ¬blue j := by
    induction j using (InvImage.wf v b).induction with
    | h j ih =>
      intro z
      obtain ⟨k,l,g⟩ := next (j+1)
      exact ih k (z k l) g
  obtain ⟨j,_,l⟩ := next 0
  exact no j l

theorem moving_sides (D : Checked → Prop) (i : ℕ) :
    WellFounded (InRegion D (MovingName i)) ↔
      WellFounded (InRegion D (MovingSide .early i)) ∧
      WellFounded (InRegion D (MovingSide .split i)) := by
  rw [moving_region]
  refine ⟨fun w=>⟨w.mono fun _ _ e=>⟨e.1.1,e.2⟩,w.mono fun _ _ e=>⟨e.1.1,e.2⟩⟩,?_⟩
  rintro ⟨a,b⟩
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨v,h⟩
  have bad (j : ℕ) : ¬A (v j).output := by
    apply Checked.bad_output
    exact not_acc_iff_exists_descending_chain.mpr
      ⟨fun k=>v (j+k),rfl,fun k=>(h (j+k)).1.1.1.1.1⟩
  apply two_sides a b v
  intro j k lt
  have path : TransGen (MovingName i) (v k) (v j) ∧ (v j).distance i≤(v k).distance i := by
    induction k,lt using Nat.le_induction with
    | base => exact ⟨.single (h j).1.1,(h j).1.2.1⟩
    | succ n _ ih => exact ⟨.head (h n).1.1 ih.1,ih.2.trans (h n).1.2.1⟩
  have test := (MovingName.chain path.1 (bad k)).test (bad k) path.2
  exact test.choose.imp (fun d=>⟨d,(h j).2.1,(h k).2.1⟩)
    (fun d=>⟨d,(h j).2.1,(h k).2.1⟩)

theorem split_moving (i : ℕ) : WellFounded (MovingName i) ↔
    WellFounded (MovingSide .early i) ∧ WellFounded (MovingSide .split i) := by
  have eq (R : Checked → Checked → Prop) : InRegion (fun _=>True) R=R := by
    funext a b
    simp [InRegion]
  simpa only [eq] using moving_sides (fun _=>True) i

theorem split_ninth : LateClosure Six ↔
    (∀ i, WellFounded (MovingSide .early i) ∧ WellFounded (MovingSide .split i)) ∧
    WellFounded Remote := by
  simp only [after_stationary,split_moving]

theorem split_relative : LateClosure Six ↔
    ∀ X, Six X → Raw.case X=.M → Ranked X.dropLast →
      (∀ i, WellFounded (LocalCut X (MovingSide .early i)) ∧
        WellFounded (LocalCut X (MovingSide .split i))) ∧ WellFounded (LocalCut X Remote) := by
  have m (X : Pat) (i : ℕ) : WellFounded (LocalCut X (MovingTest i)) ↔
      WellFounded (LocalCut X (MovingSide .early i)) ∧
        WellFounded (LocalCut X (MovingSide .split i)) :=
    (moving_region (Past X) i).symm.trans (moving_sides (Past X) i)
  simp only [ninth_relative,m]

#print axioms MovingTest.choose
#print axioms two_sides
#print axioms moving_sides
#print axioms split_moving
#print axioms split_ninth
#print axioms split_relative
end LogicUnity.Lanes.AstraA8.Transform

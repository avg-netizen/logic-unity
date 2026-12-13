import LogicUnity.Lanes.AstraA8.MovingLoss

/-! Sample the moving distance nondecreasing. Every sampled return
then factors through a repeat and a second retained call. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

variable {T : Pat} {d : ℕ}

def Repeated (p : ℕ) (T : Pat) (k : ℕ) :=
  T.take (p-1)++RawTransientClosure.copies p (T.drop (p-1)) (2^(k+1))

def MovingTest (i : ℕ) (y x : Checked) :=
  MovingName i y x ∧ x.distance i≤y.distance i ∧ Uses x i ∧ x.op.f i≤x.op.K.length ∧
  ∃ q T r k, WideCaller i y q ∧ Donors x i q ∧ Below (y.op.K++[q]) y.output ∧
    SavedRead x y i q T r k ∧ ¬Light (x.op.f i) T ∧
    NewLong T (Repeated (x.op.f i) T k) (y.op.K++[q]) (x.op.f i) (x.distance i) q

theorem NewLong.ranked (h : NewLong T P (K++[q]) p d q)
    (s : Six P) (f : Failure K q) :
    ∃ W t V r, T<+:W ∧ W<+:K ∧ Failure W t ∧
      Below P (W++[t]) ∧ StepR rawStep V (W++[t]) ∧ Below V (K++[q]) ∧
      LongRow p d q r ∧ Crossing T.length p q t r W := by
  obtain ⟨W,t,V,r,tw,sub,len,l,g,b,_,_,a,c⟩ := h
  have wk : W<+:K := List.prefix_of_prefix_length_le sub (List.prefix_append ..)
    (by simp at len;omega)
  have u := Below.six s l
  have vw : Valid W := by
    have size : 2<(W++[t]).length := by
      have := u.1.base_len
      obtain ⟨_,g⟩ := g
      by_contra! small
      exact step_zero (by simp [Raw.case,show (W++[t]).length=2 by omega]) g
    simpa using u.1.dropLast size
  have aw := acc_pre f.pre (clean_pre f.six.2.1 (List.prefix_append ..)) f.start vw.starts wk
  have no : ¬A (W++[t]) := fun ok=>f.fail
    (below_rank u.1 u.2.1 ok (Below.chain (.step .self g) b)).2.2.1
  exact ⟨W,t,V,r,tw,wk,⟨vw,u,aw,no⟩,l,g,b,a,c⟩

theorem MovingName.test (e : MovingName i y x) (bad : ¬A y.output)
    (grow : x.distance i≤y.distance i) : MovingTest i y x := by
  obtain ⟨q,w,f,after,read,donors⟩ := e.wide bad
  obtain ⟨use,le⟩ := e.used bad
  obtain ⟨⟨T,r,k,saved⟩,_⟩ := e.retain bad w f read after
  refine ⟨e,grow,use,le,q,T,r,k,w,donors,after,saved,?_⟩
  obtain ⟨kt,ty,far,se,kind,reach,g,b,old,_,_⟩ := saved
  have st := Below.six x.six reach
  have baseT := x.test.right.trans kt
  have sk := six_closed.pre y.six (List.prefix_append ..) y.test.right
  have a := acc_pre sk.1 sk.2.1 y.test.start baseT ty
  have sf : Failure T r :=
    ⟨sk.1.prefix baseT ty,st,a,fun good=>f.fail (below_rank
      st.1 st.2.1 good (Below.chain (.step .self g) b)).2.2.1⟩
  have lo : 3≤x.op.f i := by have := x.test.ren.baseLen;have := e.2.2.1;omega
  have pt := le.trans kt.length_le
  refine ⟨fun light=>(light.flex (six_closed.pre sk ty baseT) a lo pt).simple
    lo se kind.symm sf,?_⟩
  let V := Repeated (x.op.f i) T k
  have h : ShortTail T.length (x.op.f i) (x.distance i) q V :=
    fun _ m=>no_long_repeat kt sf.pre lo le rfl (old.pre (List.prefix_append ..)) m
  have bar := repeated_barrier lo pt (2^(k+1)-1)
  rw [Nat.sub_add_cancel (Nat.one_le_two_pow (n:=k+1))] at bar
  have sub := stable_step_prefix st.1 (clean_stable st.1 st.2.1) g
  rw [List.dropLast_concat] at sub
  apply h.loss (six_step st g) sub a lo pt bar b f.fail
  intro short
  have li := e.2.1
  have late := e.2.2.1
  rw [e.1.1.2.2.2.1] at li late
  have third := w.third li (by omega)
  have m : q∈(y.op.K++[q]).drop T.length := by
    rw [List.drop_append_of_le_length ty.length_le];simp
  apply short q m
  refine ⟨w.2.2.1,Lower.irrefl,by omega,?_⟩
  rw [(rowAt_last f.six.1).own,←third]
  exact grow

theorem moving_growth (path : TransGen (MovingName i) y x) : Growth y x := by
  induction path with
  | single d => exact d.1.1.1
  | tail _ d ih => exact ih.trans d.1.1.1

theorem MovingName.chain (path : TransGen (MovingName i) y x) (bad : ¬A y.output) :
    MovingName i y x := by
  induction path with
  | single d => exact d
  | @tail b c _ d ih =>
    have e := ih
    have n : ¬A c.output := fun ok=>bad
      (below_rank c.test.target c.test.pure ok (e.1.1.1.trans d.1.1.1).below).2.2.1
    have fixed := e.1.1.trans d.1.1
    have eq := d.1.1.2.2.2.1
    have lt := d.1.2.2.1
    have mid := b.out_len
    have outside : ¬RawRelativeClosure.Under y.op.K c.output := by
      intro reach
      have sy := six_closed.pre y.six (List.prefix_append ..) y.test.right
      exact n (below_rank sy.1 sy.2.1 y.test.start (below_under.mpr reach)).2.2.1
    refine ⟨⟨fixed,d.1.2.1.trans e.1.2.1,by have := e.1.2.2.1;omega,outside⟩,
      d.2.1,d.2.2.1,by have := e.2.2.2.1;omega,?_⟩
    intro j le ne
    exact (d.2.2.2.2 j le ne).trans (e.2.2.2.2 j (by rwa [←eq]) ne)

def InRegion (D : Checked → Prop) (R : Checked → Checked → Prop) (y x : Checked) :=
  R y x ∧ D x ∧ D y

theorem moving_region (D : Checked → Prop) (i : ℕ) :
    WellFounded (InRegion D (MovingName i)) ↔ WellFounded (InRegion D (MovingTest i)) := by
  refine ⟨fun w=>w.mono fun _ _ e=>⟨e.1.1,e.2⟩,?_⟩
  intro w
  apply rising_wf (Checked.distance i)
  let R := Rising (InRegion D (MovingName i)) (Checked.distance i)
  have path {a b : Checked} (e : R b a) : TransGen (MovingName i) b a ∧ D a ∧ D b := by
    obtain ⟨p,-⟩ := e
    induction p with
    | single d => exact ⟨.single d.1,d.2⟩
    | tail _ d ih => exact ⟨.tail ih.1 d.1,d.2.1,ih.2.2⟩
  have paid (x : Checked) (a : A x.output) : Acc R x := by
    have ac := acc_transGen_iff.mpr (Checked.switch_iff.mpr a)
    clear a
    induction ac with
    | intro x _ ih =>
      exact .intro _ fun y e=>ih y (moving_growth (path e).1).1
  constructor
  intro x
  induction x using w.induction with
  | h x ih =>
    by_cases a : A x.output
    · exact paid _ a
    refine .intro _ ?_
    intro y e
    by_cases b : A y.output
    · exact paid _ b
    exact ih _ ⟨(MovingName.chain (path e).1 b).test b e.2,(path e).2⟩

theorem moving_iff (i : ℕ) : WellFounded (MovingName i) ↔ WellFounded (MovingTest i) := by
  have eq (R : Checked → Checked → Prop) : InRegion (fun _=>True) R=R := by
    funext a b
    simp [InRegion]
  simpa only [eq] using moving_region (fun _=>True) i

theorem ninth_iff : LateClosure Six ↔
    (∀ i, WellFounded (MovingTest i)) ∧ WellFounded Remote := by
  simp only [after_stationary,moving_iff]

theorem ninth_relative : LateClosure Six ↔
    ∀ X, Six X → Raw.case X=.M → Ranked X.dropLast →
      (∀ i, WellFounded (LocalCut X (MovingTest i))) ∧ WellFounded (LocalCut X Remote) := by
  rw [relative_cuts_iff]
  have a (X : Pat) : WellFounded (LocalCut X Stationary) :=
    stationary_wf.mono fun _ _ e=>e.1
  have m (X : Pat) (i : ℕ) : WellFounded (LocalCut X (MovingName i)) ↔
      WellFounded (LocalCut X (MovingTest i)) := moving_region (Past X) i
  simp only [CutTests,m,a,true_and]

#print axioms NewLong.ranked
#print axioms MovingName.test
#print axioms moving_growth
#print axioms MovingName.chain
#print axioms moving_region
#print axioms moving_iff
#print axioms ninth_iff
#print axioms ninth_relative
end LogicUnity.Lanes.AstraA8.Transform

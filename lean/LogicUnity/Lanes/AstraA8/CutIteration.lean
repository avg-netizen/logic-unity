import LogicUnity.Lanes.AstraA8.ContextCut

/-! Split each actual copy or repeat at the previous context boundary.
Compress the steps with strict input descent. Every remaining step uses
the preceding target context, cropped to the exact source prefix. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}


structure Checked where
  op : Op
  arg : Pat
  test : Test op arg
  six : Six (op.out arg)

namespace Checked
def input (x : Checked) := x.op.H++x.arg
def output (x : Checked) := x.op.out x.arg
end Checked

variable {x y : Checked}

/-- A switch keeps precisely the old-context contribution. -/
def FromContext (x y : Checked) (a : Op) (D : Pat) :=
  y.op.H=a.H ∧ y.op.K=a.K ∧ y.op.f=a.f ∧
  y.arg=D.take (x.op.K.length-a.H.length) ∧
  y.input=x.op.K.take (a.H.length+D.length) ∧
  y.output=a.out (D.take (x.op.K.length-a.H.length))

def CutEdge (y x : Checked) :=
  ∃ t W q a D Z, Link x.op x.arg t W q ∧ Part W q a ∧ Test a D ∧
    StepR rawStep Z (W++[q]) ∧ a.out D<+:Z ∧ y.output<+:a.out D ∧
    x.op.K<+:y.op.K ∧
    ((TransGen (StepR rawStep) y.input x.input ∧ y.output=a.out D) ∨
      FromContext x y a D)

theorem Part.interval (part : Part W q a) (test : Test a B) (f : Failure W q)
    (le : src q≤K.length) : a.H.length≤K.length ∧ a.H++B<+:W := by
  cases part with
  | copy hi =>
    rw [show B=spanRows W q from test.allowed]
    rw [src,if_neg (by omega)] at le
    change (W.take _).length≤_ ∧ W.take _++_<+:_
    refine ⟨by rw [List.length_take];omega,?_⟩
    rw [spanRows,←List.take_add]
    exact List.take_prefix ..
  | rep lo eq =>
    subst q
    rename_i p _ _ _ _
    change p≤K.length at le
    rw [show B=W.drop (p-1) from test.allowed]
    change (W.take _).length≤_ ∧ W.take _++_<+:_
    rw [List.length_take,List.take_append_drop]
    exact ⟨by omega,List.prefix_refl _⟩

theorem cut_split (h : a.H++B<+:K++V) (le : a.H.length≤K.length) :
    a.H++B.take (K.length-a.H.length)=K.take (a.H.length+B.length) ∧
    B.drop (K.length-a.H.length)<+:V := by
  obtain ⟨D,eq⟩ := h
  constructor
  · have t := congrArg (List.take K.length) eq
    rw [List.take_left, List.append_assoc,List.take_append,List.take_of_length_le le,
      List.take_append] at t
    conv_rhs => rw [←t,List.take_append,List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left]
    congr 1
    by_cases sm : B.length≤K.length-a.H.length
    · rw [List.take_of_length_le sm,List.take_left]
    simp [show K.length-a.H.length-B.length=0 by omega]
  have t := congrArg (List.drop K.length) eq
  rw [List.drop_left,List.append_assoc,List.drop_append,List.drop_eq_nil_of_le le,
    List.nil_append,List.drop_append] at t
  exact ⟨_,t⟩

theorem cut_trial (test : Test a B) (six : Six (a.out B)) (K : Pat) :
    ∃ y : Checked, y.op.H=a.H ∧ y.op.K=a.K ∧ y.op.f=a.f ∧
      y.arg=B.take (K.length-a.H.length) ∧
      y.output=a.out (B.take (K.length-a.H.length)) ∧ y.output<+:a.out B := by
  let k := K.length-a.H.length
  let b : Op := {a with accept:=fun V=>V=B.take k}
  have p : a.H++B.take k <+: a.H++B :=
    ⟨B.drop k,by rw [List.append_assoc,List.take_append_drop]⟩
  have t : a.out (B.take k) <+: a.out B :=
    ⟨(B.drop k).map (mapRow a.f),by rw [Op.out,List.append_assoc,←List.map_append,List.take_append_drop];rfl⟩
  have left := test.left.trans (List.prefix_append a.H (B.take k))
  have right := test.right.trans (List.prefix_append a.K ((B.take k).map (mapRow a.f)))
  have s := six_closed.pre six t right
  have u : Test b (B.take k) :=
    ⟨test.ren,test.left,test.right,test.start,rfl,fun _ m=>test.supported _ (List.mem_of_mem_take m),
      test.valid.prefix left p,clean_pre test.clean p,acc_pre test.valid test.clean test.ranked left p,
      s.1,s.2.1⟩
  exact ⟨⟨b,_,u,s⟩,rfl,rfl,rfl,rfl,rfl,t⟩

theorem piece_remainder (piece : Piece X K.length V) (test : Test a B)
    (le : a.H.length≤K.length) (h : B.drop (K.length-a.H.length)<+:V)
    (big : K.length≤a.H.length+B.length) :
    Piece X (a.out (B.take (K.length-a.H.length))).length
      ((B.drop (K.length-a.H.length)).map (mapRow a.f)) := by
  let k := K.length-a.H.length
  have pc : Piece X K.length (B.drop k) := by
    obtain ⟨D,rfl⟩ := h
    simpa only [k,List.take_left] using piece.take (B.drop k).length
  have F := test.ren
  have l := F.le
  have b := F.baseLen
  apply pc.map (S:=a.S) _ (fun _ m=>test.supported _ (List.mem_of_mem_drop m))
  rw [Op.out,List.length_append,List.length_map,List.length_take]
  exact ⟨by omega,by omega,F.small,F.fix,fun _ u=>F.high _ (by omega),
    fun _ u=>by rw [F.shift _ (by omega)];omega,F.lt⟩

theorem Part.extends_context (part : Part W q a) (test : Test a B)
    (no : ¬A (a.out B)) : W<+:a.K := by
  cases part with
  | copy => exact List.prefix_refl _
  | @rep p i j k S lo eq =>
    cases k with
    | zero =>
      have e : B=W.drop (p-1) := test.allowed
      subst B
      rw [rep_out,rep_first,List.take_append_drop] at no
      have a := test.ranked
      change A (W.take _++W.drop _) at a
      rw [List.take_append_drop] at a
      contradiction
    | succ k => exact repeat_pre (c:=0) (p:=p) (k:=k+1) (by omega)

theorem Checked.descend (bad : ¬A x.output) : ∃ y, CutEdge y x ∧ ¬A y.output := by
  obtain ⟨t,W,q,l,f⟩ := failed_link x.test x.six bad
  obtain ⟨a,⟨_,_,Z,_,_,part,go,pre⟩,n,out⟩ := f.edge x.test l
  unfold Red at n
  push Not at n
  obtain ⟨B,test,no⟩ := n
  have sy := out _ test
  have keep := l.data.1.trans (part.extends_context test no)
  obtain ⟨le,sub⟩ := part.interval test f (l.source_bound x.test)
  obtain ⟨V,e,pc⟩ := l.piece x.test
  rw [e] at sub
  obtain ⟨srcEq,tail⟩ := cut_split sub le
  obtain ⟨z,h,k,funEq,arg,eq,small⟩ := cut_trial test sy x.op.K
  by_cases ok : A z.output
  · have big : x.op.K.length≤a.H.length+B.length := by
      by_contra! short
      rw [eq,List.take_of_length_le (by omega)] at ok
      contradiction
    have rem := piece_remainder pc test le tail big
    let D := (B.drop (x.op.K.length-a.H.length)).map (mapRow a.f)
    have sum : z.output++D=a.out B := by
      rw [eq,Op.out,List.append_assoc,←List.map_append,List.take_append_drop];rfl
    rw [←eq] at rem
    obtain ⟨b,C,v,ctx,target,down,_⟩ := rem.trial (by rw [sum];exact sy) ok
    rw [sum] at target
    have full : Six (b.out C) := by rwa [target]
    exact ⟨⟨b,C,v,full⟩,⟨t,W,q,a,B,Z,l,part,test,go,pre B test,by
      change b.out C<+:_;rw [target],by
      change x.op.K<+:b.K;rw [ctx,eq];exact keep.trans (List.prefix_append ..),.inl ⟨down,target⟩⟩,
      by change ¬A (b.out C);rwa [target]⟩
  exact ⟨z,⟨t,W,q,a,B,Z,l,part,test,go,pre B test,small,by rwa [k],.inr
    ⟨h,k,funEq,arg,by rw [Checked.input,h,arg,srcEq],eq⟩⟩,ok⟩

theorem join_literal (a : TransGen (StepR rawStep) P U)
    (b : ReflTransGen (StepR rawStep) U W) : TransGen (StepR rawStep) P W := by
  rcases reflTransGen_iff_eq_or_transGen.mp b with rfl|d
  · exact a
  exact a.trans d

theorem literal_acc (b : ReflTransGen (StepR rawStep) U W) (a : A W) : A U := by
  rcases reflTransGen_iff_eq_or_transGen.mp b with rfl|d
  · exact a
  exact acc_transGen_iff.mp ((acc_transGen_iff.mpr a).inv d)

theorem CutEdge.bound (r : CutEdge y x) (ok : A x.output) :
    TransGen (StepR rawStep) y.output x.output := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,below,_⟩,_,_,go,pre,l,_⟩ := r
  obtain ⟨w,c,aw,path⟩ := below_rank x.test.target x.test.pure ok below
  have vx := raw_call_valid w go.choose_spec
  have cx := clean_step w c go
  have more := (below_rank vx cx (aw.inv go)
    (.pre .self (l.trans pre) y.test.target.starts)).2.2.2
  rcases reflTransGen_iff_eq_or_transGen.mp more with e|lt
  · exact join_literal (.single (e ▸ go)) path
  exact lt.trans (join_literal (.single go) path)

/-- One switch after any finite stretch of strictly smaller tested inputs. -/
def Switch (y x : Checked) :=
  ∃ z, ReflTransGen (fun u v : Checked=>CutEdge u v ∧
    TransGen (StepR rawStep) u.input v.input) z x ∧
    CutEdge y z ∧ ¬TransGen (StepR rawStep) y.input z.input

theorem Switch.source (r : Switch y x) :
    ∃ z, ReflTransGen CutEdge z x ∧
      ReflTransGen (StepR rawStep) z.input x.input ∧
      y.input<+:z.op.K ∧ ¬TransGen (StepR rawStep) y.input z.input := by
  obtain ⟨z,s,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,d⟩,no⟩ := r
  have eq := (d.resolve_left (fun p=>no p.1)).2.2.2.2.1
  refine ⟨z,?_,?_,by rw [eq];exact List.take_prefix ..,no⟩
  · induction s with
    | refl => exact .refl
    | tail _ a ih => exact .tail ih a.1
  induction s with
  | refl => exact .refl
  | tail _ a ih => exact ih.trans a.2.to_reflTransGen

theorem Checked.switch_iff : Acc Switch x ↔ A x.output := by
  constructor
  · intro a
    induction a with
    | intro x _ ih =>
      let rel := fun u v : Checked=>CutEdge u v ∧ TransGen (StepR rawStep) u.input v.input
      suffices ∀ X, Acc (TransGen (StepR rawStep)) X → ∀ z : Checked, z.input=X →
          ReflTransGen rel z x → A z.output from
        this _ (acc_transGen_iff.mpr x.test.ranked) x rfl .refl
      intro X h
      induction h with
      | intro X _ sub =>
        rintro z rfl path
        by_contra no
        obtain ⟨y,r,n⟩ := z.descend no
        by_cases down : TransGen (StepR rawStep) y.input z.input
        · exact n (sub _ down y rfl (.head ⟨r,down⟩ path))
        exact n (ih _ ⟨z,path,r,down⟩)
  intro a
  suffices ∀ Y, Acc (TransGen (StepR rawStep)) Y → ∀ y : Checked, y.output=Y → Acc Switch y from
    this _ (acc_transGen_iff.mpr a) x rfl
  intro Y h
  induction h with
  | intro Y acc ih =>
    rintro z rfl
    have ok : A z.output := acc_transGen_iff.mp (.intro _ acc)
    refine .intro _ ?_
    rintro y ⟨w,path,r,neg⟩
    have reach : ReflTransGen (StepR rawStep) w.output z.output := by
      clear r neg
      induction path using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | head d _ i => exact (d.1.bound (literal_acc i ok)).to_reflTransGen.trans i
    exact ih _ (join_literal (r.bound (literal_acc reach ok)) reach) y rfl

theorem switches_iff : LateClosure Six ↔ WellFounded Switch := by
  constructor
  · intro h
    refine ⟨fun x=>Checked.switch_iff.mpr ?_⟩
    exact (ranked_iff_acc x.test.target).mp ((clean_iff_lateClosure six_closed).mpr h _
      x.test.target x.test.pure x.six)
  intro wf W q pre valid _ six hi _ _ rank
  apply (ranked_iff_acc valid).mpr
  by_contra no
  have f : Failure W q := ⟨pre,six,(ranked_iff_acc pre).mp rank,no⟩
  obtain ⟨v,s,n⟩ := f.copy hi
  exact n (Checked.switch_iff.mp (wf.apply ⟨_,_,v,s⟩))

#print axioms Part.interval
#print axioms Part.extends_context
#print axioms cut_split
#print axioms cut_trial
#print axioms piece_remainder
#print axioms Checked.descend
#print axioms join_literal
#print axioms literal_acc
#print axioms CutEdge.bound
#print axioms Switch.source
#print axioms Checked.switch_iff
#print axioms switches_iff
end LogicUnity.Lanes.AstraA8.Transform

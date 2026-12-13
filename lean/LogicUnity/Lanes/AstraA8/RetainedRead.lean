import LogicUnity.Lanes.AstraA8.MovingCaller

/-! A last loss is retained inside the ranked history. Beyond its
prefix, the entire interval read by the repeat becomes unavailable
as a set of literal names. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem Failure.simple_child (f : Failure W r) (lo : 3≤p) (eq : src r=p)
    (kind : hd r<3 ∨ hd r=p) (go : StepR rawStep Q (W++[r])) :
    ∃ k, Q=W.take (p-1)++RawTransientClosure.copies p (W.drop (p-1)) (2^(k+1)) := by
  obtain ⟨k,g⟩ := go
  rcases f.nice with ⟨a,b,rfl⟩|⟨c,a,b,h,rfl⟩|⟨hi,_⟩
  · change 2=p at eq;omega
  · change c=p at eq;subst c
    rw [(node_run h f.six.1 k).2] at g
    exact ⟨k,(Option.some.inj g).symm⟩
  have fit := bad_fit f.six.1 f.pre f.start f.fail hi
  have call : Q=(copyOp W r).out (spanRows W r) :=
    step_M (high_case f.six.1 hi fit)
      (m_run f.six.1 (clean_pre f.six.2.1 (List.prefix_append ..)) hi fit) g
  rw [src,if_neg (by omega)] at eq
  have b := cuts (rowAt_last f.six.1)
  have l : (W.take (p-1)).length+1=p := by rw [List.length_take];omega
  refine ⟨0,?_⟩
  rw [call,triple_output (c:=0) f.six.1 hi (by omega),eq,repeatAt,rep_out,Blocks,l]
  rfl

theorem repeated_barrier (lo : 3≤p) (le : p≤W.length) (n : ℕ) :
    BoundedTail W.length ([p],0)
      (W.take (p-1)++RawTransientClosure.copies p (W.drop (p-1)) (n+1)) := by
  induction n with
  | zero =>
    rw [RawTransientClosure.copies_one,List.take_append_drop]
    simp [BoundedTail,BoundedFrom]
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    apply BoundedFrom.append ih
    · rw [List.length_append,List.length_take,RawTransientClosure.copies_len,
        List.length_drop,Nat.mul_succ]
      omega
    intro r mr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp mr
    have low (a : ℕ) (m : a∈(mapRow (sh p ((W.drop (p-1)).length*(n+1))) t).1)
        (e : a≤W.length) : a<p := by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      rw [sh,List.length_drop,Nat.mul_succ] at e ⊢
      split_ifs at e ⊢ <;> omega
    exact ⟨p,by simp,le,fun m=>(low _ m le).false,
      fun a ma d e=>((low _ ma e).asymm d).elim⟩

theorem Lower.singleton (h : Lower n r ([p],0)) (m : k∈r.1) (b : p≤k) : n<k := by
  obtain ⟨a,v,l,no,h⟩ := h
  have eq : a=p := List.mem_singleton.mp v
  subst a
  by_contra! small
  rcases b.eq_or_lt with rfl|lt
  · contradiction
  exact lt.ne (List.mem_singleton.mp (h _ m lt small)).symm

def SavedRead (x y : Checked) (i : ℕ) (q : R) (T : Pat) (r : R) (k : ℕ) :=
  let p := x.op.f i
  x.op.K<+:T ∧ T<+:y.op.K ∧ T.length<y.op.f i ∧
    src r=p ∧ (hd r<3 ∨ hd r=p) ∧
    Below x.output (T++[r]) ∧
    let V := T.take (p-1)++RawTransientClosure.copies p (T.drop (p-1)) (2^(k+1))
    StepR rawStep V (T++[r]) ∧ Below V (y.op.K++[q]) ∧
    BoundedFrom x.op.K.length (p-1) q (T++[r]) ∧
    ¬BoundedFrom x.op.K.length (p-1) q V ∧
    BoundedTail T.length ([p],0) (y.op.K++[q]) ∧
    BoundedTail T.length ([p],0) y.output

def Retained (x y : Checked) (i : ℕ) (q : R) := ∃ T r k, SavedRead x y i q T r k

theorem MovingName.retain (e : MovingName i y x) (bad : ¬A y.output)
    (w : WideCaller i y q) (f : Failure y.op.K q)
    (read : SimpleRead x.output (y.op.K++[q]) x.op.K (x.op.f i) q)
    (after : Below (y.op.K++[q]) y.output) :
    Retained x y i q ∧ ∃ T r, x.op.K<+:T ∧ T<+:y.op.K ∧ T.length<y.op.f i ∧
      Failure T r ∧ src r=x.op.f i ∧ (hd r<3 ∨ hd r=x.op.f i) ∧
      ¬Flex (x.op.f i) T ∧ ¬Light (x.op.f i) T := by
  obtain ⟨T,r,V,d,g,b,kt,srcEq,kind,ok,lost,pre,len⟩ := read
  have ty : T<+:y.op.K := List.prefix_of_prefix_length_le pre (List.prefix_append ..)
    (by simp at len;omega)
  have st := Below.six x.six d
  have baseT := x.test.right.trans kt
  have sk := six_closed.pre y.six (List.prefix_append ..) y.test.right
  have a := acc_pre sk.1 sk.2.1 y.test.start baseT ty
  have sf : Failure T r :=
    ⟨sk.1.prefix baseT ty,st,a,fun good=>f.fail (below_rank
      st.1 st.2.1 good (Below.chain (.step .self g) b)).2.2.1⟩
  have le := (e.used bad).2.trans kt.length_le
  have lo : 3≤x.op.f i := by have := x.test.ren.baseLen;have := e.2.2.1;omega
  obtain ⟨k,rfl⟩ := sf.simple_child lo srcEq kind g
  have barrier := repeated_barrier lo le (2^(k+1)-1)
  rw [Nat.sub_add_cancel (Nat.one_le_two_pow (n:=k+1))] at barrier
  have sv := six_step st g
  have sub := stable_step_prefix st.1 (clean_stable st.1 st.2.1) g
  rw [List.dropLast_concat] at sub
  have bound := barrier.below sv sub a b f.fail
  have late := e.2.2.2.1
  have lp := (e.used bad).2
  have higher : x.op.f i<y.op.f i := by rw [x.out_len] at late;omega
  obtain ⟨_,hi,_,_,funEq,cut,_⟩ := w
  have img : y.op.f i∈q.1 := by
    have low := hd_src (rowAt_last f.six.1)
    rw [src,if_neg (by omega)] at low
    have same := e.1.1.2.2.2.1
    have li := e.2.1
    rw [same] at li
    have jump := e.2.2.1
    rw [same,cut] at jump
    rw [funEq] at higher ⊢
    exact (act_old (rowAt_last f.six.1) (by omega) (by omega) (by omega)).2
  have far := (bound.last ty.length_le).singleton img higher.le
  have nf : ¬Flex (x.op.f i) T := fun flex=>flex.simple lo srcEq kind.symm sf
  refine ⟨⟨T,r,k,kt,ty,far,srcEq,kind,d,g,b,ok,lost,bound,
    barrier.below sv sub a (Below.chain b after) bad⟩,
    T,r,kt,ty,far,sf,srcEq,kind,nf,?_⟩
  exact fun light=>nf (light.flex (six_closed.pre sk ty baseT) a lo le)

#print axioms Failure.simple_child
#print axioms repeated_barrier
#print axioms Lower.singleton
#print axioms MovingName.retain
end LogicUnity.Lanes.AstraA8.Transform

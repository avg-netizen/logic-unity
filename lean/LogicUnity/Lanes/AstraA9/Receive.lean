import LogicUnity.Lanes.AstraA9.CopyRead

/-! An active aim accepts a sequence of mobile blocks over the
saved level, with the entire translated prefix retained. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action row)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open Uniform
variable {P Q H B U V D S T E : Pat} {r : R} {x y z i j k h n b c p : ℕ}
namespace Receive
open Two (body)
open Two.Param (World Level Persistent Acts Block push_persistent)
variable {w : World} {l : Level w}

def universal (P : Pat) := ∀ w, Persistent w → Acts w P

def names (l : Level w) := rename l.h l.b l.c

theorem offset (l : Level w) (lo : 2≤ i) (n : ℕ) :
    names l (i+n)=names l i+n := by
  simp [names,rename,show i≠0 by omega,show i≠1 by omega,show i+n≠1 by omega];omega

/-- Blocks need not agree with one another or have the same size. -/
inductive Series (w : World) (l : Level w) (p i : ℕ) : Pat → Prop
  | nil : Series w l p i []
  | add {T E : Pat} : Series w l p i T → Block w.push l p (i+T.length) E →
      Series w l p i (T++E)

def Ready (P : Pat) (p : ℕ) :=
  ∀ w, Persistent w → ∀ (l : Level w) E,
    Series w l (names l p) (names l (P.length+1)) E →
    Two.Param.Stem w l.prev l.h l.b l.c (body l.h l.b l.c P++E)

theorem Ready.acts (q : Ready P p) (v : Valid P) : Two.ActsOn P := by
  intro h b c
  have := v.base_len
  refine ⟨by have := Two.body_len v h b c;omega,fun f a D eq z=>?_⟩
  rw [Two.body_map _ a]
  let l : Level Two.Param.ground := ⟨(),f h,f b,f c,a.pos,a.lt,a.bc⟩
  have t := q _ Two.Param.ground_persistent l [] .nil
  rw [List.append_nil] at t
  have k := t.get (Two.Param.ground_block z) eq
  exact ⟨Two.Param.ground_safe k a.pos a.lt,Two.Param.ground_live (k.get a.pos a.lt).2⟩

theorem root_ready (v : Valid P) (q : universal P) (ad : P.length+1=p) :
    Ready (P++[rt p]) p := by
  intro w per l E series
  have := v.base_len
  have len : l.c+(body l.h l.b l.c P).length=names l p := by
    have := Two.body_len v l.h l.b l.c
    simp [names,rename,show p≠0 by omega,show p≠1 by omega];omega
  have e : tr (names l) [rt p]=[translated l.h l.b l.c (names l p)] := by
    simp [tr,rt,mapRow,translated,row,offset l (show 2≤p by omega),
      show names l 0=l.h by rfl,show names l 1=l.b by rfl,show names l 2=l.c by simp [names,rename]]
  have t : Two.Param.Layer w l (names l p) ([translated l.h l.b l.c (names l p)]++E) := by
    induction series with
    | nil => simpa using Two.Param.root per l (names l p)
    | @add T E _ k ih =>
      rw [←List.append_assoc]
      exact ih.child k (by rw [List.length_append,List.length_singleton,
        show (P++[rt p]).length+1=p+1 by simp [ad],offset l (by omega)];omega)
  rw [Two.body_add v,List.append_assoc]
  change Two.Param.Stem _ _ _ _ _ (_++(tr (names l) [rt p]++E))
  rw [e]
  exact t.get (q w per _ _ _ _) len

theorem attached (x : Block w.push l p i D) (s : Series w l i (i+D.length) E) :
    Block w.push l p i (D++E) := by
  induction s with
  | nil => simpa using x
  | add _ y ih =>
    rw [←List.append_assoc]
    exact Two.Param.child (push_persistent w) ih y (by simp [Nat.add_assoc])

theorem extend (x : Two.Param.Stem w.push l h b i S) (s : Series w l i (i+S.length) E) :
    Two.Param.Stem w.push l h b i (S++E) := by
  induction s with
  | nil => simpa using x
  | add _ y ih =>
    rw [←List.append_assoc]
    exact ih.child (push_persistent w) y (by simp [Nat.add_assoc])

def Patch (p i : ℕ) (D : Pat) :=
  ∀ w, Persistent w → ∀ l : Level w,
    Block w.push l (names l p) (names l i) (tr (names l) D)

theorem point (lo : 3≤ i) (p) : Patch p i [pt p i] := by
  intro w per l
  simpa [tr,pt,mapRow,pointRow,offset l (show 2≤ i by omega),
    show names l 0=l.h by rfl,show names l 1=l.b by rfl,show names l 2=l.c by simp [names,rename]]
    using Two.Param.node per l (names l p) (names l i)

theorem Ready.attach (x : Ready P p) (v : Valid P) (ad : P.length+1=i)
    (t : Patch p i D) : Ready (P++D) i := by
  intro w per l E s
  have := v.base_len
  rw [List.length_append,show P.length+D.length+1=i+D.length by omega,
    offset l (by omega),←tr_len (names l) D] at s
  rw [Two.body_add v,List.append_assoc]
  apply x w per
  simpa [ad,names] using Series.add (Series.nil (w:=w) (l:=l) (p:=names l p)
    (i:=names l i)) (by simpa using attached (t w per l) s :
      Block w.push l (names l p) (names l i+([] : Pat).length) (tr (names l) D++E))

theorem Ready.node (x : Ready P p) (v : Valid P)
    (w : Valid (P++[pt p (P.length+1)])) :
    Two.ActsOn (P++[pt p (P.length+1)]) := by
  have := v.base_len
  have a := x.attach v rfl (point (i:=P.length+1) (by omega) p)
  exact a.acts w

#print axioms offset
#print axioms Ready.acts
#print axioms root_ready
#print axioms attached
#print axioms extend
#print axioms point
#print axioms Ready.attach
#print axioms Ready.node
end Receive
end LogicUnity.Lanes.AstraA9

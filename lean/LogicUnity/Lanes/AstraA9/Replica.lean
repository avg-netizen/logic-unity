import LogicUnity.Lanes.AstraA9.Receive

/-! Intervening blocks and replicas may separate a selected entry
from the final read. The selected entry is still a receiver. -/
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

theorem stem_join {x : w.Ctx} (t : Two.Param.Stem w x h b c S)
    (u : Two.Param.Stem w x h b i T) (ad : c+S.length=i) :
    Two.Param.Stem w x h b c (S++T) := by
  have := t.1
  refine ⟨by simp;omega,fun y f a D eq z=>?_⟩
  rw [tr_add,←List.append_assoc]
  have k := a.inner (show c< i by omega)
  exact u.2 _ _ ⟨k.toMove,a.rel,a.pos,a.lt,a.bc.trans k.lt⟩ _
    (by rw [List.length_append,tr_len,←ad,a.add];omega) ((t.map a).get z eq)

def Part (h b c : ℕ) (T : Pat) :=
  ∀ w, Persistent w → ∀ l : Level w, Two.Param.Stem w.push l
    (names l h) (names l b) (names l c) (tr (names l) T)

theorem Part.join (u : Part h b c S) (t : Part h b i T) (lo : 2≤c)
    (ad : c+S.length=i) : Part h b c (S++T) := by
  intro w per l
  rw [tr_add]
  exact stem_join (u w per l) (t w per l) (by rw [tr_len,←offset l lo,ad])

theorem repeat_part (hh : 3<h) (u : universal U) (k) :
    Part h (h+1) (start h U k)
      (tr (sh (h+2) ((bodyAt h U).length*k)) (bodyAt h U)) := by
  intro w per l
  change Two.Param.Stem _ _ _ _ _ (tr _ (tr _ (body h (h+1) (h+2) U)))
  rw [Two.body_shift hh (by omega) (by omega)]
  have e : names l ∘ rename h (h+1) (start h U k) =
      rename (names l h) (names l (h+1)) (names l (start h U k)) := by
    funext x
    have z : 2≤start h U k := by unfold start;omega
    simp only [Function.comp_apply,rename]
    split_ifs <;> first | rfl | exact offset l z _
  unfold start at e
  rw [body,tr_comp,e]
  exact u _ (push_persistent w) l _ _ _

theorem Patch.append (d : Patch h b D) (s : Part h b c S) (lo : 2≤b)
    (eq : b+D.length=c) : Patch h b (D++S) := by
  intro w per l
  rw [tr_add]
  exact (s w per l).get (d w per l) (by rw [tr_len,←offset l lo,eq])

theorem stored_patch (hh : 3<h) (u : universal U) (k) :
    Patch h (h+1) (stored h U k) := by
  induction k with
  | zero => simpa [stored,RawTransientClosure.copies] using point (i:=h+1) (by omega) h
  | succ k ih =>
    rw [stored,RawTransientClosure.copies,←List.append_assoc]
    exact ih.append (repeat_part hh u k) (by omega) (CopyStep.stored_length ..)

/-- The split is at an arbitrary earlier replica, including the first. -/
theorem replica_split (hh : 3<h) (u : universal U) (lt : j<k) :
    ∃ S, stored h U k=stored h U j++S ∧ Part h (h+1) (start h U j) S := by
  induction k with
  | zero => omega
  | succ k ih =>
    have t := repeat_part hh u k
    rw [stored,RawTransientClosure.copies,←List.append_assoc]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|a
    · subst k;exact ⟨_,rfl,t⟩
    obtain ⟨S,e,s⟩ := ih a
    have len := CopyStep.stored_length h U k
    rw [e,List.length_append] at len
    have l := CopyStep.stored_length h U j
    exact ⟨_,by rw [←List.append_assoc];exact congrArg (· ++ _) e,
      s.join t (by omega) (by omega)⟩

theorem Ready.inside (q : Ready P h) (v : Valid P) (ad : P.length+1=b)
    (d : Patch h b D) (eq : b+D.length=c) (t : Part h b c T) :
    Ready (P++(D++T)) c := by
  intro w per l E y
  have := v.base_len
  rw [List.length_append,List.length_append,
    show P.length+(D.length+T.length)+1=c+T.length by omega,
    offset l (by omega),←tr_len (names l) T] at y
  have k := (extend (t w per l) y).get (d w per l)
    (by rw [tr_len,←offset l (by omega : 2≤b),eq])
  rw [Two.body_add v,tr_add,List.append_assoc,List.append_assoc]
  apply q w per
  rw [ad]
  simpa [names] using Series.add (Series.nil (w:=w) (l:=l) (p:=names l h)
    (i:=names l b)) (by simpa using k :
      Block w.push l (names l h) (names l b+([] : Pat).length)
        (tr (names l) D++(tr (names l) T++E)))

theorem replica_ready (hh : 3<h) (v : Valid P) (ad : P.length+1=h)
    (p : universal P) (u : universal U) (vr : Valid (P++[rt h])) (lt : j<k) :
    Ready (many P h U k) (start h U j) := by
  obtain ⟨T,e,t⟩ := replica_split hh u lt
  rw [CopyStep.many_stored,e]
  exact (root_ready v p ad).inside vr (by simp [ad]) (stored_patch hh u j)
    (CopyStep.stored_length ..) t

#print axioms stem_join
#print axioms Part.join
#print axioms repeat_part
#print axioms Patch.append
#print axioms stored_patch
#print axioms replica_split
#print axioms Ready.inside
#print axioms replica_ready
end Receive
end LogicUnity.Lanes.AstraA9

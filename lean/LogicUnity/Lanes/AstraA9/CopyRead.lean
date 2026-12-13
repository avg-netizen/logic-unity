import LogicUnity.Lanes.AstraA9.CopyStep

/-! A boundary read takes the pointer and every completed earlier
replica. Its target is determined by the old last row. -/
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
namespace CopyStep
open RawStableFrontier RawAffineTransient
variable {X : Pat}

def stored (h : ℕ) (U : Pat) (k : ℕ) :=
  [pt h (h+1)]++copies (h+2) (bodyAt h U) k

theorem many_stored (P h U k) : many P h U k=P++[rt h]++stored h U k :=
  List.append_assoc .. 

theorem stored_length (h U k) : h+1+(stored h U k).length=start h U k := by
  simp only [stored,start,List.length_append,List.length_singleton,copies_len];omega

theorem book_long (q : Book U) : Two.LongTail U := by
  induction q with
  | base => simp [Two.LongTail,base]
  | @snoc U t b l ih =>
    intro r hr
    rw [List.drop_append_of_le_length b.size] at hr
    rcases List.mem_append.mp hr with m|m
    · exact ih _ m
    obtain rfl := List.mem_singleton.mp m
    cases l with
    | entry _ a => have := a.edgeOrd b;simp [Two.Long,w4];omega
    | pair e _ => have := b.size;simp [Two.Long,w4];omega
    | root => simp [Two.Long,w5]
    | node => simp [Two.Long,w6]

theorem stored_enclosed (hh : 3<h) (q : Book U) (k) :
    Two.Enclosed h (h+1) (stored h U k) := by
  induction k with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ k ih =>
    rw [stored,RawTransientClosure.copies,←List.append_assoc]
    apply ih.add
    change ∀ r∈tr _ (Two.body h (h+1) (h+2) U),_
    rw [Two.body_shift hh (by omega) (by omega)]
    exact Two.body_inside q.valid (book_long q) (by omega)

theorem stored_good (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) (k : ℕ) :
    Good h (h+1) (stored h U k) := by
  have g := under_floor _ (under_trans u (many_under hh u a k))
  have r := all_copies hh u a k
  rw [many_stored] at g r
  exact Two.enclosed_good hh (by omega) (by simp [(block_info u).2.1])
    (stored_enclosed hh (actual_root hh u a).1 k) g.valid g.stable r

/-- The last two parameters are the row and the image of h. -/
inductive Across (h b c : ℕ) : ℕ → R → ℕ → Prop
  | entry : Across h b c c (w4 h b c) b
  | root (i : ℕ) : Across h b c i (w5 h b c i) c
  | node (j i : ℕ) : Across h b c i (w6 h b c j i) j

theorem classify (g : G X) (h b c : ℕ) :
    (X=base ∧ Across h b c c (mapRow (rename h b c) (w4 0 1 2)) b) ∨
    ∃ Y r, X=Y++[r] ∧ Valid Y ∧
      (2≤cutLo r ∨ ∃ y, Across h b c (rename h b c (Y.length+1))
        (mapRow (rename h b c) r) y) := by
  rcases Two.base_or_more g.valid with rfl|⟨Y,r,rfl,v⟩
  · left
    refine ⟨rfl,?_⟩
    simpa [w4,mapRow,rename] using Across.entry (h:=h) (b:=b) (c:=c)
  right
  refine ⟨Y,r,rfl,v,?_⟩
  by_cases l : 2≤cutLo r
  · exact .inl l
  right
  let f := rename h b c
  have := v.base_len
  have e : f (Y.length+1+1)=f (Y.length+1)+1 := by
    simp [f,rename,show Y≠[] by intro e;subst Y;simp at *];omega
  have z : f 2=c := by simp [f,rename]
  change ∃ y, Across h b c (f (Y.length+1)) (mapRow f r) y
  rcases (g.low v (by omega)).2 with rfl|⟨p,_,_,_,rfl⟩
  · exact ⟨c,by simpa [mapRow,rt,w5,e,z,show f 0=h by rfl,show f 1=b by rfl]
      using Across.root (h:=h) (b:=b) (c:=c) (f (Y.length+1))⟩
  exact ⟨f p,by simpa [mapRow,pt,w6,e,z,show f 0=h by rfl,show f 1=b by rfl]
    using Across.node (h:=h) (b:=b) (c:=c) (f p) (f (Y.length+1))⟩

theorem across_read (hh : 3<h) (ad : P.length+1=h) (d : Good h (h+1) (stored h U k))
    (l : Across h (h+1) (start h U k) i r y) (e : (many P h U k++T).length+1=i)
    (g : G (many P h U k++T++[r])) :
    spanRows (many P h U k++T) r=stored h U k ∧
    Branch (many P h U k++T++[r])
      (fun _=>many P h U k++T++tr (action h (h+1) i y) (stored h U k)) := by
  have a := address ad U k
  have b : (P++[rt h]).length+1=h+1 := by simp [ad]
  have len := stored_length h U k
  rw [many_stored] at g ⊢
  constructor
  · have w := span_eq b (by rw [b,len] : (P++[rt h]).length+1+(stored h U k).length=start h U k) T
    cases l <;> exact w
  have v := g.valid
  have s := g.stable
  cases l with
  | entry =>
    have z : T=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at e;omega)
    subst T
    rw [List.append_nil] at v s ⊢
    exact Two.leading_call d hh (by omega) b len v (stable_prefix v s (List.prefix_append ..))
  | root => exact root_copy (d.get hh (by omega)).1 hh (by omega) b len (List.prefix_append ..) v s
  | node => exact point_copy (d.get hh (by omega)).1 hh (by omega) b len (List.prefix_append ..) v s

#print axioms many_stored
#print axioms stored_length
#print axioms book_long
#print axioms stored_enclosed
#print axioms stored_good
#print axioms classify
#print axioms across_read
end CopyStep
end LogicUnity.Lanes.AstraA9

import LogicUnity.Lanes.AstraA9.StackAction

/-! A mobile block may follow the top segment. Its replicas may
themselves be interrupted by further mobile blocks. -/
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
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower (Safe)
open Uniform
variable {P Q H B U V D S T E : Pat} {r : R} {x y z i j k h n b c p : ℕ}
namespace StackAction
variable {L : List ℕ} {f : ℕ → ℕ}

theorem levels.lower (k : levels n h b L D) : ∀ x∈L,b<x := by
  induction n generalizing D L with
  | zero => rw [k.1];simp
  | succ n ih =>
    cases L with
    | nil => exact False.elim k
    | cons c L =>
      obtain ⟨z,_,A,S,_,_,y,_⟩ := k
      exact List.forall_mem_cons.mpr ⟨z,ih y⟩

theorem levels.map (k : levels n h b L D) (a : At h b f) :
    levels n (f h) (f b) (L.map f) (tr f D) := by
  induction n generalizing D L with
  | zero => exact ⟨by rw [k.1];rfl,Mobile.map k.2 a⟩
  | succ n ih =>
    cases L with
    | nil => exact False.elim k
    | cons c L =>
      obtain ⟨z,w,A,S,rfl,ad,y,s⟩ := k
      refine ⟨(a.inner z).lt,?_,_,_,tr_add ..,by rw [tr_len,←a.add,ad],ih y,s.map (a.over z)⟩
      intro x hx
      obtain ⟨v,m,rfl⟩ := List.mem_map.mp hx
      rw [a.up v (y.lower v m).le,a.up c z.le]
      exact Nat.add_lt_add_right (w _ m) _

theorem levels.good (k : levels n h b L D) : Good h b D := by
  induction n generalizing D L with
  | zero => exact k.2
  | succ n ih =>
    cases L with
    | nil => exact False.elim k
    | cons c L =>
      obtain ⟨z,w,A,S,rfl,ad,y,s⟩ := k
      have g := ih y
      have := g.1
      refine ⟨by simp;omega,fun f a=>?_⟩
      rw [tr_add]
      exact s.2 _ (a.over z) (by
        intro x hx
        rw [a.up x (y.lower x hx).le,a.up c z.le]
        exact Nat.add_lt_add_right (w _ hx) _) _ (by rw [tr_len,←a.add,ad]) (y.map a)

def OnStack (i j : ℕ) (E : Pat) :=
  ∀ n h b L (D T : Pat), 3<h → h<b → b< i → (∀ a∈L,a< i) →
    b+D.length=i → i+T.length=j → levels n h b L D →
    Allows (levels n) h b L i T → Uniform.Live h b (D++T++E)

theorem Allows.extend (x : Allows (levels n) h b L i T) (y : Mobile OnStack i j E)
    (ad : i+T.length=j) : Allows (levels n) h b L i (T++E) := by
  have p := x.1
  refine ⟨by rw [List.length_append];omega,fun f a low D eq z=>?_⟩
  rw [tr_add,←List.append_assoc]
  have k := y.2 _ (a.inner (by omega))
  have l : f i+(tr f T).length=f j := by rw [tr_len,←a.add,ad]
  have := a.bc
  exact ⟨combine (x.2 f a low _ eq z).1 k.1 this.le (by omega),
    k.2 _ _ _ _ _ _ a.pos a.lt a.bc (by simpa using low) eq l z (x.map a)⟩

theorem Allows.many (x : Allows (levels n) h b L i T) (y : Mobile OnStack i j E)
    (ad : i+T.length=j) (hi : 3< i) (m) : Allows (levels n) h b L i (T++copies j E m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using x
  | succ m ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend (Uniform.slide y hi (by have := x.1;omega) _)
      (by rw [List.length_append,copies_len];omega)

theorem onStack (x : Uniform.Live i j E) : OnStack i j E := by
  apply x OnStack
  constructor
  · intro i j n h b L D T hh hb bi low eq _ z t
    apply Uniform.Live.step
    intro U ad v _
    have u := read (D:=T) (U:=U++D) (i:=j) (by omega : 3< i)
      (by rw [List.length_append];omega) (by simpa only [List.append_assoc] using v)
    apply live_one _ (by simpa only [List.append_assoc] using u)
    intro m
    have w := t.repeat hh hb bi low eq z (2^(m+1))
    -- Keep the entire earlier stack when the top is repeated.
    exact ⟨_,rfl,w.good⟩
  intro i j E e n h b L D T hh hb bi low eq ad z t
  apply Uniform.Live.step
  intro U l v s
  rw [←List.append_assoc] at v s
  obtain ⟨q,u,r⟩ := e _ (by simp only [List.length_append];omega) v s
  apply live_one q (by rw [←List.append_assoc];exact u)
  intro m
  obtain ⟨F,k,a,y⟩ := r m
  exact ⟨_,by rw [a,List.append_assoc,List.append_assoc D],
    ((t.many y ad (by omega) (k+1)).more eq z).good⟩

theorem Allows.child (x : Allows (levels n) h b L i T) (y : Good i j E) (ad : i+T.length=j) :
    Allows (levels n) h b L i (T++E) :=
  x.extend ⟨y.1,fun _ a=>⟨(y.2 _ a).1,onStack (y.2 _ a).2⟩⟩ ad

#print axioms levels.lower
#print axioms levels.map
#print axioms levels.good
#print axioms Allows.extend
#print axioms Allows.many
#print axioms onStack
#print axioms Allows.child
end StackAction
end LogicUnity.Lanes.AstraA9

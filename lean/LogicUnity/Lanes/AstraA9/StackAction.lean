import LogicUnity.Lanes.AstraA9.DeadCap
import LogicUnity.Lanes.AstraA7.RepeatPointer

/-! A higher-order version of Stem. Each push keeps a new address
available as a target and lets its prefix vary independently. -/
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

abbrev Env := ℕ → ℕ → List ℕ → Pat → Prop
variable {K : Env}

def Allows (K : Env) (h b : ℕ) (L : List ℕ) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ f, Over h b i f → (∀ a∈L,f a<f i) → ∀ D : Pat, f b+D.length=f i →
    K (f h) (f b) (L.map f) D → Safe (f h) (f b) (D++tr f T) ∧
      Uniform.Live (f h) (f b) (D++tr f T)

def initial : Env := fun h b L D => L=[] ∧ Good h b D

def push (K : Env) : Env
  | h,b,c::L,D => b<c ∧ (∀ a∈L,a<c) ∧ ∃ A S, D=A++S ∧ b+A.length=c ∧
      K h b L A ∧ Allows K h b L c S
  | _,_,[],_ => False

theorem Allows.map (t : Allows K h b L i T) (a : Over h b i f) :
    Allows K (f h) (f b) (L.map f) (f i) (tr f T) := by
  refine ⟨by simpa using t.1,fun g z low=>?_⟩
  rw [tr_comp,List.map_map]
  exact t.2 _ (a.comp z) (fun a ha=>low _ (List.mem_map_of_mem ha))

theorem Allows.apply (t : Allows K h b L i T) (hh : 3<h) (hb : h<b) (bi : b< i)
    (l : ∀ a∈L,a< i) (e : b+D.length=i) (k : K h b L D) :
    Safe h b (D++T) ∧ Uniform.Live h b (D++T) := by
  simpa using t.2 id (.refl hh hb bi) l D e (by simpa using k)

theorem Allows.join (t : Allows (push K) h b (c::L) i T)
    (s : Allows K h b L c S) (e : c+S.length=i) : Allows K h b L c (S++T) := by
  have := s.1
  refine ⟨by simp;omega,fun f a low D d y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have ai : Over h b i f := ⟨a.after (by omega),a.pos,a.lt,a.bc.trans (a.inner (by omega)).lt⟩
  have ci := (a.inner (show c< i by omega)).lt
  exact t.2 _ ai (by simp; grind) _ (by rw [List.length_append,tr_len,←e,a.add];omega)
    ⟨a.bc,by simpa using low,_,_,rfl,d,y,s.map a⟩

def levels : ℕ → Env
  | 0 => initial
  | n+1 => push (levels n)

theorem allows_nil :
    Allows (levels 0) h b [] i T ↔ Stem h b i T := by
  simp [Allows,levels,initial,Stem]

theorem Allows.slide (t : Allows K h b L i T) (hh : 3<h) (hb : h<b) (bi : b< i)
    (l : ∀ a∈L,a< i) (d) : Allows K h b L (i+d) (tr (sh i d) T) := by
  have a := t.map (Over.shift hh hb bi d)
  have e : L.map (sh i d)=L :=
    (List.map_congr_left (g:=id) fun x m=>if_pos (l x m)).trans (List.map_id L)
  rwa [e,show sh i d h=h from if_pos (by omega),show sh i d b=b from if_pos bi,
    show sh i d i=i+d from if_neg (by omega)] at a

theorem Allows.more (t : Allows (levels n) h b L i T) (e : b+D.length=i) (k : levels n h b L D) :
    levels n h b L (D++T) := by
  cases n with
  | zero =>
    obtain ⟨rfl,g⟩ := k
    exact ⟨rfl,(allows_nil.mp t).get g e⟩
  | succ n =>
    cases L with
    | nil => exact False.elim k
    | cons c L =>
      obtain ⟨z,w,A,S,rfl,ad,y,s⟩ := k
      exact ⟨z,w,A,S++T,List.append_assoc ..,ad,y,t.join s (by simp at e;omega)⟩

theorem Allows.repeat (t : Allows (levels n) h b L i T) (hh : 3<h) (hb : h<b)
    (bi : b< i) (l : ∀ a∈L,a< i) (e : b+D.length=i) (k : levels n h b L D) (m) :
    levels n h b L (D++copies i T m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using k
  | succ m ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact (t.slide hh hb bi l _).more (by rw [List.length_append,copies_len];omega) ih

theorem levels.get (k : levels n h b L D) (hh : 3<h) (hb : h<b) :
    Safe h b D ∧ Uniform.Live h b D := by
  cases n with
  | zero => exact (show Good h b D from k.2).get hh hb
  | succ n =>
    cases L with
    | nil => exact False.elim k
    | cons c L =>
      obtain ⟨z,w,A,S,rfl,ad,y,s⟩ := k
      exact s.apply hh hb z w ad y

#print axioms Allows.map
#print axioms Allows.apply
#print axioms Allows.join
#print axioms allows_nil
#print axioms Allows.slide
#print axioms Allows.more
#print axioms Allows.repeat
#print axioms levels.get

end StackAction
end LogicUnity.Lanes.AstraA9

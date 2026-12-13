import LogicUnity.Lanes.AstraA9.StackMobile

/-! Every marked position can receive a mobile block. A read
through the external interval may target any one of the marks. -/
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

theorem levels.prefix (k : levels n h b L D) (m : c∈L) :
    ∃ A, A <+: D ∧ Good h b A ∧ b+A.length=c := by
  induction n generalizing L D with
  | zero => rw [k.1] at m;contradiction
  | succ n ih =>
    cases L with
    | nil => contradiction
    | cons i L =>
      obtain ⟨_,_,A,S,rfl,e,y,_⟩ := k
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.prefix_append ..,y.good,e⟩
      obtain ⟨B,t,g,q⟩ := ih y m
      exact ⟨_,t.trans (List.prefix_append ..),g,q⟩

theorem levels.receive (k : levels n h b L D) (m : p∈L) (e : b+D.length=i)
    (g : Good p i E) : Good h b (D++E) := by
  induction n generalizing L D with
  | zero => rw [k.1] at m;contradiction
  | succ n ih =>
    cases L with
    | nil => contradiction
    | cons j L =>
      obtain ⟨_,_,A,S,rfl,d,y,t⟩ := k
      rcases List.mem_cons.mp m with rfl|m
      · rw [List.append_assoc]
        exact ((t.child g (by simp at e;omega)).more d y).good
      exact ih (t.more d y) m e

theorem root_mark (m : c∈L) :
    Allows (levels n) h b L i [w5 h b c i] := by
  refine ⟨by simp,fun f a low D eq k=>?_⟩
  have hh := a.pos
  have hb := a.lt
  have fc := List.mem_map_of_mem (f:=f) m
  have bc := k.lower _ fc
  have ci := low _ m
  obtain ⟨A,pre,g,e⟩ := k.prefix fc
  rw [show tr f [w5 h b c i]=[w5 (f h) (f b) (f c) (f i)] by simp [w5,tr,mapRow,a.add]]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with v|v
    · exact (k.get hh hb).1 _ v
    obtain rfl := List.mem_singleton.mp v
    simp [w5,suitable,gapHi];omega
  apply Uniform.Live.step
  intro U ad v s
  rw [←List.append_assoc] at v s
  have br := root_copy (j:=f i) (Z:=U++D) (g.get hh hb).1 hh hb ad e
    ((List.prefix_append_right_inj _).mpr pre) v s
  apply live_one _ (by rw [←List.append_assoc];exact br)
  exact fun _=>⟨_,List.append_assoc ..,k.receive fc eq (acted g hh hb bc.le ci)⟩

theorem node_mark (m : c∈L) (u : p∈L) :
    Allows (levels n) h b L i [w6 h b c p i] := by
  refine ⟨by simp,fun f a low D eq k=>?_⟩
  have hh := a.pos
  have hb := a.lt
  have fc := List.mem_map_of_mem (f:=f) m
  have fp := List.mem_map_of_mem (f:=f) u
  have bc := k.lower _ fc
  have bp := k.lower _ fp
  have pi := low _ u
  obtain ⟨A,pre,g,e⟩ := k.prefix fc
  rw [show tr f [w6 h b c p i]=[w6 (f h) (f b) (f c) (f p) (f i)] by simp [w6,tr,mapRow,a.add]]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with v|v
    · exact (k.get hh hb).1 _ v
    obtain rfl := List.mem_singleton.mp v
    simp [w6,suitable];omega
  apply Uniform.Live.step
  intro U ad v s
  rw [←List.append_assoc] at v s
  have br := point_copy (i:=f p) (j:=f i) (Z:=U++D) (g.get hh hb).1 hh hb ad e
    ((List.prefix_append_right_inj _).mpr pre) v s
  apply live_one _ (by rw [←List.append_assoc];exact br)
  exact fun _=>⟨_,List.append_assoc ..,k.receive fp eq (acted g hh hb bp.le pi)⟩

#print axioms levels.prefix
#print axioms levels.receive
#print axioms root_mark
#print axioms node_mark
end StackAction
end LogicUnity.Lanes.AstraA9

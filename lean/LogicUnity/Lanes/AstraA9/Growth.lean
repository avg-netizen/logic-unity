import LogicUnity.Lanes.AstraA9.Saved

/-! The exact repetition problem grows the set of live keys at
every positive count. All previously live keys survive unchanged. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two (Assignment image placed)
open LogicUnity.Lanes.AstraA8 (node_run)

theorem next_block (ad : P.length+1=h) (u : Book U) (k : ℕ) :
    let W := many P h U k
    let j := W.length+1
    ∃ T, many P h U (k+1)=W++[w4 h (h+1) j]++T ∧ High (j+1) T := by
  intro W j
  let d := (bodyAt h U).length*k
  have len : j=h+2+d := by
    simp only [j,W,many,List.length_append,copies_len,frame,List.length_singleton,d];omega
  let f := sh (h+2) d ∘ raiseBy h
  have eq : many P h U (k+1)=W++(U.drop 1).map (mapRow f) := by
    rw [many,RawTransientClosure.copies,←List.append_assoc]
    exact congrArg (W++·) (tr_comp (raiseBy h) (sh (h+2) d) (U.drop 1))
  have act : mapRow f (w4 0 1 2)=w4 h (h+1) j := by
    simp [mapRow,w4,f,sh,raise_eq,len];omega
  obtain ⟨D,e⟩ := u.starts
  have b : Book (base++D) := e.symm ▸ u
  have g : High 3 D := (b.seed.split (by decide)).2
  have form : U.drop 1=[w4 0 1 2]++D := by rw [←e];rfl
  rw [form,List.map_append,List.map_singleton,act,←List.append_assoc] at eq
  refine ⟨_,eq,?_⟩
  intro t m
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨H,l⟩ := Book.lineMem .base b mem
  rw [gate_map l]
  have := g r mem
  simp only [f,Function.comp_apply,raise_eq,sh]
  split <;> omega

theorem live_growth (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) (k : ℕ) :
    let W := many P h U k
    let Z := many P h U (k+1)
    let t := Key.level h (h+1) (W.length+1)
    (∀ key, Live W key → Live Z key) ∧ Live Z t ∧ ¬ Live W t := by
  intro W Z t
  have ad := (block_info u).2.1
  have b := (actual_root hh u a).1
  obtain ⟨D,eq,g⟩ := next_block ad b k
  have point : Points W h (h+1) := ⟨0,1,2,by simp [W,many,frame]⟩
  rw [show Z=W++[w4 h (h+1) (W.length+1)]++D from eq]
  refine ⟨?_,(Live.fresh (a:=t) rfl (.entry point)).more g,?_⟩
  · intro key l
    have bd : key.bound≤W.length+1 := by
      have := l.le
      cases key <;> simp only [Key.endAt,Key.bound] at * <;> omega
    exact (l.add (r:=w4 h (h+1) (W.length+1)) bd).more (g.mono (by change key.bound≤W.length+1+1;omega))
  · intro l
    exact Nat.not_succ_le_self _ l.le

#print axioms next_block
#print axioms live_growth
end LogicUnity.Lanes.AstraA9

import LogicUnity.Lanes.AstraA9.StackRead

/-! Allow arbitrary chains of old roots and back references within
the chain, with intervening actions between earlier marks. -/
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

variable {a : ℕ}

/-- The available old addresses are the whole interval [a,i). -/
inductive Chart (a : ℕ) : ℕ → Pat → Prop
  | nil (i : ℕ) : Chart a i []
  | step {i : ℕ} {r : R} {B : Pat} : (r=rt i ∨ ∃ p, a≤p ∧ p< i ∧ r=pt p i) →
      Chart a (i+1) B → Chart a i (r::B)

theorem chart_action (x : Chart a i B) (lo : 3≤a) (ai : a ≤ i) (m : c∈j::L)
    (marks : ∀ p, a≤p → p< i → rename h b c p∈j::L)
    (s : Allows (levels n) h b L j S) (len : j+S.length=rename h b c i) :
    Allows (levels n) h b L j (S++tr (rename h b c) B) := by
  induction x generalizing n L j S with
  | nil => simpa [tr] using s
  | @step i r B row _ ih =>
    let g := rename h b c
    have next : g (i+1)=g i+1 := by simp [g,rename,show i≠0 by omega,show i≠1 by omega];omega
    have single : Allows (levels (n+1)) h b (j::L) (g i) [mapRow g r] := by
      have e : g 2=c := by simp [g,rename]
      rcases row with rfl|⟨p,l,d,rfl⟩
      · rw [show mapRow g (rt i)=w5 h b c (g i) by
          simp [mapRow,rt,w5,next,e,show g 0=h by rfl,show g 1=b by rfl]]
        exact root_mark m
      rw [show mapRow g (pt p i)=w6 h b c (g p) (g i) by
        simp [mapRow,pt,w6,next,e,show g 0=h by rfl,show g 1=b by rfl]]
      exact node_mark m (marks p l d)
    have t := ih (by omega) (List.mem_cons_of_mem (g i) m) (by
      intro p l d
      by_cases y : p=i
      · subst p; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (marks p l (by omega))) single next.symm
    exact t.join s len

theorem chart_acts (v : Valid U) (act : Two.ActsOn U)
    (x : Chart (U.length+1) (U.length+1) B) : Two.ActsOn (U++B) := by
  intro h b c
  rw [Two.body_add v]
  have := v.base_len
  apply allows_nil.mp
  refine chart_action x (by omega) le_rfl (by simp) (by intros;omega)
    (allows_nil.mpr (act h b c)) ?_
  have := Two.body_len v h b c
  simp [rename,show U≠[] by intro e;subst U;simp at *];omega

#print axioms chart_action
#print axioms chart_acts
end StackAction
end LogicUnity.Lanes.AstraA9

import LogicUnity.Lanes.AstraA9.NodeTest

/-! Interruption and a rank extension that does not assume that
the larger history occurs below the floor. -/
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

open CopyStep (start stored)

/-- A copy followed by arbitrary mobile requests aimed at its start. -/
inductive Group (i : ℕ) (T : Pat) : ℕ → Pat → Prop
  | seed (d : ℕ) : Group i T (i+d) (tr (sh i d) T)
  | more {j : ℕ} {B E : Pat} : Group i T j B → Good j (j+B.length) E →
      Group i T j (B++E)

/-- Insertions contribute to the shift of the next copy. -/
inductive Interrupted (i : ℕ) (T : Pat) : Pat → Prop
  | nil : Interrupted i T []
  | add {S B : Pat} : Interrupted i T S → Group i T (i+S.length) B →
      Interrupted i T (S++B)

theorem uninterrupted (i T n) : Interrupted i T (copies i T n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [RawTransientClosure.copies]
    exact .add ih (by rw [copies_len];exact .seed _)

theorem Allows.group (t : Allows (levels n) h b L i T) (hh : 3<h) (hb : h<b)
    (bi : b< i) (low : ∀ a∈L,a< i) (g : Group i T j B) : Allows (levels n) h b L j B := by
  induction g with
  | seed d => exact t.slide hh hb bi low d
  | more _ z ih => exact ih.child z rfl

theorem Allows.interrupt (t : Allows (levels n) h b L i T) (hh : 3<h) (hb : h<b)
    (bi : b< i) (low : ∀ a∈L,a< i) (eq : b+D.length=i) (y : levels n h b L D)
    (g : Interrupted i T S) : levels n h b L (D++S) := by
  induction g with
  | nil => simpa using y
  | add _ z ih =>
    rw [←List.append_assoc]
    exact (t.group hh hb bi low z).more (by simp [←eq,Nat.add_assoc]) ih

theorem return_earlier (t : Allows (levels n) h b L i T) (hh : 3<h) (hb : h<b)
    (bi : b< i) (low : ∀ a∈L,a< i) (eq : b+D.length=i) (y : levels n h b L D)
    (g : Interrupted i T S) (mem : p∈L) (z : Good p (i+S.length) E) :
    Good h b (D++S++E) :=
  (t.interrupt hh hb bi low eq y g).receive mem (by simp [←eq,Nat.add_assoc]) z

/-- An arbitrary ranked stack of copies of U can receive a different
acting book V, with interruptions. Only the prefix must already be ranked. -/
theorem concat_rank (hh : 3<h) (ad : P.length+1=h) (q : Book U)
    (r : Ranked (many P h U k)) (act : Two.ActsOn V)
    (g : Interrupted (start h U k) (Two.body h (h+1) (start h U k) V) S)
    (v : Valid (many P h U k++S)) (s : Stable (many P h U k++S)) :
    Ranked (many P h U k++S) := by
  rw [CopyStep.many_stored] at v s r ⊢
  have pre := List.prefix_append (P++[rt h]++stored h U k) S
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts pre
    (by change 2≤_;simp;omega)) pre
  have l := RawStableFrontier.stable_prefix v s pre
  have good := Two.enclosed_good hh (by omega) (by simp [ad])
    (CopyStep.stored_enclosed hh q k) w l r
  have t := allows_nil.mpr (act h (h+1) (start h U k))
  have k' := (t.interrupt hh (by omega) (by unfold start;omega)
    (by simp) (CopyStep.stored_length ..) ⟨rfl,good⟩ g).good
  have p : P <+: P++[rt h]++stored h U k :=
    (List.prefix_append ..).trans (List.prefix_append ..)
  have rp := (under_rank w l r (.pre .self p
    (List.prefix_of_prefix_length_le w.starts p (by change 2≤_;omega)))).2.2
  rw [List.append_assoc,List.append_assoc] at v s ⊢
  exact ((strong_root hh).child k' hh rfl).apply ad v s rp

theorem append_acting (hh : 3<h) (ad : P.length+1=h) (q : Book U)
    (r : Ranked (many P h U k)) (act : Two.ActsOn U)
    (v : Valid (many P h U (k+1))) (s : Stable (many P h U (k+1))) :
    Ranked (many P h U (k+1)) := by
  rw [CopyStep.append_last hh] at v s ⊢
  apply concat_rank hh ad q r act _ v s
  simpa only [copies_one,Two.body] using uninterrupted (start h U k)
    (Two.body h (h+1) (start h U k) U) 1

#print axioms append_acting
#print axioms uninterrupted
#print axioms Allows.group
#print axioms Allows.interrupt
#print axioms return_earlier
#print axioms concat_rank
end StackAction
end LogicUnity.Lanes.AstraA9

import LogicUnity.CrossRepo.RawUnderExact
import LogicUnity.Lanes.AstraA7.RepeatBO
import LogicUnity.Lanes.AstraA9.Frontier

/-! A closure test for the four-entry row of a translated pair.
The root carries by the previous stage. The very first pair is paid. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA (Named.bo Named.pair)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare Stages.startTape)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w7 frame)
open RawRelativeClosure RawUnderExact
variable {h b k m : ℕ} {D U : Pat}

theorem first_pair_carries (hh : 3<h) (ad : P.length+1=h) (r : Ranked P) :
    Carries (host P h) h (h+1) (Floor.bare 1) := by
  intro D c eq z rd u
  have g := AstraA9.under_floor _ u
  have v := AstraA9.under_floor _ (floor_pre u (List.prefix_append ..) (by simp [host];omega))
  have y := enclosed_good hh (by omega) (by simp [host];omega) z v.valid v.stable rd
  exact acting_rank one_acts hh ad (strong_root hh) rfl y eq g.valid g.stable r

def pairHead (P : Pat) (h : ℕ) (D : Pat) (c j : ℕ) :=
  image (host P h++D) (rename h (h+1) c) (Floor.bare (j+1))

theorem pair_image (P : Pat) (h : ℕ) (D : Pat) (c j : ℕ) :
    let i := c+(3+2*j)
    pairHead P h D c (j+1) =
      pairHead P h D c j++[w5 h (h+1) c i]++[w4 c i (i+1)] := by
  dsimp only [pairHead]
  rw [bare_step,image_add (by have := (bare_call j).1;omega),List.append_assoc]
  congr 1
  simp [Named.pair,nodeRow,tr,mapRow,rename,w4,w5]
  split_ifs <;> omega

theorem carried_root (hh : 3<h) (ad : P.length+1=h)
    (a : Carries (host P h) h (h+1) (Floor.bare (j+1))) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D))
    (u : Under Floor.F (pairHead P h D c j++[w5 h (h+1) c (c+(3+2*j))])) :
    Ranked (pairHead P h D c j++[w5 h (h+1) c (c+(3+2*j))]) := by
  have e : w5 h (h+1) c (c+(3+2*j)) =
      mapRow (rename h (h+1) c) (rt ((Floor.bare (j+1)).length+1)) := by
    rw [(bare_call j).1]
    simp [w5,mapRow,rt,rename]
    split_ifs <;> omega
  rw [e] at u ⊢
  exact root_output hh (by omega) (by simp [host];omega) eq z rd
    (bare_under _).2.1 (long_bare _) a u

theorem pairHead_size (ad : P.length+1=h) (eq : h+1+D.length=c) :
    (pairHead P h D c j).length+1=c+(3+2*j) := by
  have := (bare_call j).1
  simp only [pairHead,image,host,List.length_append,List.length_singleton,tr_len,List.length_drop]
  omega

theorem pair_cap_iff (le : 2≤U.length)
    (u : Under Floor.F (U++[w5 h b c i]++[w4 c i (i+1)])) :
    Ranked (U++[w5 h b c i]++[w4 c i (i+1)]) ↔
      Ranked (frame U h b c i++[w7 h b c i]) := by
  have g := AstraA9.under_floor _ u
  have pre := List.prefix_append (U++[w5 h b c i]) [w4 c i (i+1)]
  have book := g.strict pre (List.prefix_of_prefix_length_le g.valid.starts pre
    (by change 2≤_;simp;omega)) (by intro e;have := congrArg List.length e;simp at this)
  obtain ⟨p,e,l⟩ := book.rootEnd
  exact ranked_iff_child g.valid (AstraA9.pair_case p l e) (AstraA9.M_pair p l e)

#print axioms first_pair_carries
#print axioms pair_image
#print axioms carried_root
#print axioms pairHead_size
#print axioms pair_cap_iff
end LogicUnity.Lanes.AstraA8.Transform


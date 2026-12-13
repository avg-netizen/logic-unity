import LogicUnity.Lanes.AstraA7.OrbitLink
import LogicUnity.Lanes.AstraA9.TapeReduce
import LogicUnity.Lanes.AstraA9.Frontier
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open AstraA9 (w4 w5 w6 Live Book G)

theorem link_book : Book linked := by
  let A := base++[w5 0 1 2 3]
  let B := A++[w6 0 1 2 3 4]
  have b : Book A := Book.base.snoc (.root rfl .seed)
  have a : AstraA9.Live A (.aim 3) := AstraA9.Live.fresh rfl .root
  have s : AstraA9.Live A (.level 0 1 2) := AstraA9.Live.seed.add (by decide)
  have c : Book B := b.snoc (.node rfl s (by decide) a)
  have t : AstraA9.Live B (.link 3 4) := AstraA9.Live.fresh rfl .edge
  have d : Book (B++[w5 0 1 2 5]) := c.snoc (.root rfl (s.add (by decide)))
  exact d.snoc (.entry rfl (t.add (by decide)))

theorem link_gap : Valid linked ∧ G linked ∧ Stable linked ∧ Raw.case linked=.M ∧
    ¬Affine linked ∧ Ranked linked.dropLast ∧ ¬Direct linked := by
  refine ⟨valid_iff_syntax.mpr (by decide),.plain link_book,link_book.stable,
    by decide,?_,?_,?_⟩
  · rintro ⟨r,e,_,q⟩
    obtain rfl := Option.some.inj (show some (w4 3 4 6)=some r from e)
    exact absurd (q (w6 0 1 2 3 4) (by decide) 3 (by decide)) (by decide)
  · have h : Script (.layer [3] 4) ([rowNode .start 3 4]++[rowRoot .start 5]) :=
      .seq (.read (by simp) .node) .root
    exact script_ranked (.extend .seed (.nest .root h))
      (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  rintro (⟨S,e,h⟩|e|e|s)
  · have u : Links (linked.drop 1) := by rw [e];exact h.links.1
    have v := u (w4 0 1 2)
    exact v.2.2.2.2.1 rfl rfl
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact absurd s (by decide)

theorem link_covered : Covered linked := by
  have a : Script (.layer [4,3] 6) ([rowNode .start 4 6]++[rowRoot .start 7]) :=
    .seq (.read (by simp) .node) .root
  have b := Script.seq .root (i:=5) a
  have c := Script.nest (.read (i:=3) (L:=[3]) (j:=4) (by simp) .node) b
  have d := Script.extend .seed (Script.nest (i:=3) .root c)
  exact .pull (by decide) (by decide) (.direct (.inl ⟨_,rfl,d⟩))

theorem link_ranked : Ranked linked :=
  covered_ranked link_covered link_gap.1 link_book.stable

theorem floor_closure : AstraA9.SmallClosure ∧ AstraA9.CapClosure :=
  AstraA9.floor_iff.mp floor_ranked

theorem tape_tests : ∀ c,AstraA9.Tape.Test c :=
  AstraA9.Tape.split_all.mp two_ranked

theorem tape_rest : AstraA9.Tape.Rest :=
  AstraA9.Tape.reduced.mp two_ranked

theorem under_two_ranked (u : Under (Stages.startTape 2) P) : Ranked P := by
  obtain ⟨v,s,_⟩ := AstraA9.under_two _ .self
  exact (RawUnderExact.under_ranked v s two_ranked _ u).2.2

#print axioms link_book
#print axioms link_gap
#print axioms link_covered
#print axioms link_ranked
#print axioms floor_closure
#print axioms tape_tests
#print axioms tape_rest
#print axioms under_two_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

import LogicUnity.Lanes.AstraA7.OrbitBounds
import LogicUnity.Lanes.AstraA8.Census
import LogicUnity.Lanes.AstraA8.Six
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- Shortest by row count, relative to Direct, including the short-prefix theorem. -/
theorem through_three (v : Valid P) (n : P.length≤3) : Direct P := by
  right;right;right
  have p : P.dropLast <+: base :=
    List.prefix_of_prefix_length_le (List.dropLast_prefix P) v.starts
      (by rw [List.length_dropLast];change _≤2;omega)
  intro r h
  have t := p.subset h
  simp [base] at t
  rcases t with rfl|rfl <;> decide

def small : Pat := base++[([0,1,2,3,4],2),([2,4,5],1)]

theorem small_gap : Valid small ∧ Stable small ∧ Raw.case small=.M ∧ ¬Affine small ∧
    Ranked small.dropLast ∧ ¬Direct small ∧ Ranked small := by
  refine ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),by decide,?_,?_,?_,
    Five.first_ranked.1⟩
  · rintro ⟨r,e,b,_⟩
    obtain rfl := Option.some.inj (show some (([2,4,5],1) : R)=some r from e)
    exact absurd b (by decide)
  · exact start_of_flight flight_zero
  intro d
  have h := direct_band d (by decide) (by decide) ([2,4,5],1) (by decide)
  exact absurd h.1 (by decide)

/-- Even within the clean width-six class a triple can supply a moved name. -/
def cleanGap : Pat := base++[([0,1,2,3,4],2),([3,4,5],1),([3,4,5,6],1)]

theorem clean_gap : AstraA8.Six cleanGap ∧ Stable cleanGap ∧ Raw.case cleanGap=.M ∧ ¬Affine cleanGap ∧
    Ranked cleanGap.dropLast ∧ ¬Direct cleanGap := by
  refine ⟨⟨valid_iff_syntax.mpr (by decide),?_,by unfold AstraA8.Width;decide⟩,
    stable_of_local (by decide),by decide,?_,?_,?_⟩
  · intro t m l
    simp [cleanGap,base] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact absurd l (by decide)
    · exact absurd l (by decide)
    · exact .inl ⟨3,4,rfl⟩
    · exact .inr (.inr (by decide))
    · exact .inr (.inr (by decide))
  · rintro ⟨r,e,_,h⟩
    obtain rfl := Option.some.inj (show some (([3,4,5,6],1) : R)=some r from e)
    exact absurd (h ([3,4,5],1) (by decide) 3 (by decide)) (by decide)
  · let Q := base++[([0,1,2,3,4],2),([0,1,2,4,5],2)]
    have r : Ranked Q :=
      script_ranked (S:=[Stages.pair 0 1 2]++([rowRoot .start 3]++[rowRoot .start 4]))
        (.extend .seed (.seq .root .root)) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
    exact (RawUnderExact.ranked_iff_child (X:=cleanGap.dropLast)
      (valid_iff_syntax.mpr (by decide)) (by decide) (Q:=Q) (by decide)).mpr r
  intro d
  have h := direct_band d (by decide) (by decide) ([3,4,5],1) (by decide)
  exact absurd h.1 (by decide)

#print axioms through_three
#print axioms small_gap
#print axioms clean_gap
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

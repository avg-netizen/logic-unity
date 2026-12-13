import LogicUnity.Lanes.AstraA7.ParamBase
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- Apply the count induction at a fresh root. No assumption on
the rank of the initial pattern or on any live-level depth. -/
theorem bo_ranked : Ranked Named.bo := by
  apply floor_test.mpr
  intro n r
  have hh : 3<5+2*n := by omega
  have ad := (bare_call n).1
  obtain ⟨v,s⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (floor_cap n).1
  obtain ⟨e,k⟩ := home_step hh ad v s
  rw [←seat_iff hh ad r v s,k]
  exact fresh_rank hh ad r (bare_all (n+1)) (raw_call_valid v e.choose_spec) (raw_stable v s e)

theorem floor_ranked : Ranked Floor.F :=
  (exists_congr fun α=>(Floor.floor_bo α).symm).mp bo_ranked

#print axioms bo_ranked
#print axioms floor_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param


import LogicUnity.Lanes.AstraA7.OrbitInvariant
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- Every proper prefix of a valid pattern of at most six rows
satisfies the shape test simply by address bounds. -/
theorem early_regular (v : Valid P) (n : P.length≤6) : RegularRows P.dropLast := by
  intro t m a
  obtain ⟨j,h,rfl⟩ := List.getElem_of_mem m
  rw [List.getElem_dropLast] at a
  rw [List.length_dropLast] at h
  have b := RawPersistentPrefix.width_bound (v.rows j (by omega))
  omega

def lowerEight : R := ([0,1,2,3,4,5,6,7],3)
def four : Pat := base++[rt 3,pt 3 4]
def before : Pat := four++[rt 5,lowerEight]
def outside : Pat := before++[([3,4,5,7,8],2)]
def target : Pat := before++[pt 5 7]

theorem before_covered : Covered before := by
  have a : Script (.layer [] 3) ([rt 3]++[pt 3 4]) :=
    .nest .root (.read (by simp) .node)
  have b : Script (.layer [] 5) ([rt 5]++[pt 5 6]) :=
    .nest .root (.read (by simp) .node)
  have d := Script.extend .seed (a.seq b)
  let mid := four++[rt 5,([3,4,5,6,7],2)]
  exact .pull (Q:=mid) (by decide) (by decide)
    (.pull (by decide) (by decide) (.direct (.inl ⟨_,rfl,d⟩)))

theorem before_ranked : Ranked before :=
  covered_ranked before_covered (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))

theorem outside_call : Raw.case outside=.M ∧ M outside=some target ∧ Raw.case target=.limit :=
  by decide

theorem outside_remaining : Remaining outside ∧ Ranked outside.dropLast := by
  have v : Valid outside := valid_iff_syntax.mpr (by decide)
  have s : Stable outside := stable_of_local (by decide)
  refine ⟨⟨v,s,outside_call.1,?_,?_⟩,before_ranked⟩
  · rintro ⟨r,e,_,q⟩
    obtain rfl := Option.some.inj (show some (([3,4,5,7,8],2) : R)=some r from e)
    exact absurd (q (pt 3 4) (by decide) 3 (by decide)) (by decide)
  intro h
  have u : Under outside target := .step .self ⟨0,by decide⟩
  have a := h.invariant v s target u (by decide) lowerEight (by decide) (by decide)
  exact absurd a (by decide)

def demand (m : ℕ) := four++RawTransientClosure.copies 5 [rt 5,lowerEight] (2^(m+1))

theorem outside_iff : Ranked outside ↔ ∀ m,Ranked (demand m) := by
  rw [RawUnderExact.ranked_iff_child outside_remaining.1.1 outside_call.1 outside_call.2.1]
  apply Branch.iff_rank
  apply limit_branch
  intro m
  exact node_step (Y:=before) (a:=5) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) m

#print axioms early_regular
#print axioms before_covered
#print axioms before_ranked
#print axioms outside_call
#print axioms outside_remaining
#print axioms outside_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

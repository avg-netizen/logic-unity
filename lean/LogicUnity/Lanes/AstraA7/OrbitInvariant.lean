import LogicUnity.Lanes.AstraA7.OrbitShapes
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawUnderExact RawStablePrefixAccess

theorem regular_pre (p : RegularRows P.dropLast) (b : Q <+: P) :
    RegularRows Q.dropLast := by
  have t : Q.dropLast <+: P.dropLast := List.prefix_of_prefix_length_le
    ((List.dropLast_prefix Q).trans b) (List.dropLast_prefix P)
    (by rw [List.length_dropLast,List.length_dropLast];exact Nat.sub_le_sub_right b.length_le _)
  exact fun _ m=>p _ (t.subset m)

theorem Direct.regular (d : Direct P) : RegularRows P.dropLast := by
  suffices h : RegularRows P ∨ RegularRows P.dropLast from h.elim
    (fun u _ m=>u _ ((List.dropLast_prefix _).subset m)) id
  rcases d with ⟨S,rfl,h⟩|rfl|rfl|d
  · left
    exact RegularRows.append (by simp [RegularRows,Usual,firstRow])
      (fun r m=>(h.band r m).2.2.2)
  · left;unfold RegularRows Usual;decide
  · left;unfold RegularRows Usual;decide
  right
  intro r m a
  have := d r m
  omega

theorem Direct.under (d : Direct P) (v : Valid P) (s : Stable P) :
    ∀ X,Under P X → RegularRows X.dropLast := by
  apply under_inv (P:=P) (I:=fun X=>RegularRows X.dropLast) d.regular
  · exact fun _ h p _=>regular_pre h p
  intro Y Z u h e t m
  exact regular_call h (under_ranked v s (direct_ranked d v s) _ u).1 e t
    ((List.dropLast_prefix _).subset m)

/-- The sole child of an M pattern contains the whole proper prefix.
Thus descent after a pullback adds only the parent itself. -/
theorem pull_under (v : Valid P) (s : Stable P) (c : Raw.case P=.M) (h : M P=some Q) :
    ∀ X,Under P X → X=P ∨ Under Q X := by
  refine under_inv (.inl rfl) ?_ ?_
  · rintro Y Z _ (rfl|u) p b
    · by_cases e : Z=Y
      · exact .inl e
      have a : Z <+: Y.dropLast := List.prefix_of_prefix_length_le p (List.dropLast_prefix _)
        (by rw [List.length_dropLast];have := p.length_le
            have t := mt p.eq_of_length e;omega)
      exact .inr (.pre .self (a.trans (M_keeps_stable_prefix v s h)) b)
    exact .inr (.pre u p b)
  rintro Y Z _ (rfl|u) e
  · rw [step_M c h e.choose_spec]
    exact .inr .self
  exact .inr (.step u e)

theorem Covered.invariant (p : Covered P) (v : Valid P) (s : Stable P) :
    ∀ X,Under P X → Raw.case X≠.M → RegularRows X.dropLast := by
  induction p with
  | direct d => exact fun _ u _=>d.under v s _ u
  | descend a b _ u ih => exact fun _ t=>ih a b _ (under_trans u t)
  | pull c h _ ih =>
    intro X u e
    have t : StepR rawStep _ _ := ⟨0,by rw [rawStep,c];exact h⟩
    exact ih (raw_call_valid v t.choose_spec) (raw_stable v s t) X
      ((pull_under v s c h _ u).resolve_left (by rintro rfl;contradiction)) e

#print axioms regular_pre
#print axioms Direct.regular
#print axioms Direct.under
#print axioms pull_under
#print axioms Covered.invariant
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

import LogicUnity.Lanes.AstraA7.ParamInternal
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}

theorem pair_case (per : Persistent w) (q : Acts w P) (u : Acts w.push P)
    (v : Valid P) (ad : P.length+1=i)
    (a : Valid (P++Named.pair i)) (l : Stable (P++Named.pair i))
    (ma : M (P++Named.pair i)=some (top P i)) :
    Acts w (P++Named.pair i) := by
  have hi := v.base_len
  have e : P++Named.pair i=P++[rt i]++[Stages.pair 2 i (i+1)] := by rw [List.append_assoc];rfl
  rw [e] at a l ma ⊢
  have vu : Valid (P++[rt i]) := by simpa using a.dropLast (by simp;omega)
  have lo : 2≤cutLo (Stages.pair 2 i (i+1)) := by change 2≤ i;omega
  apply internal vu a l lo (root_case per q v ad)
  intro Q ca mb
  have va := M_valid a ma
  have sa := raw_stable a l (show StepR rawStep (top P i) _ from ⟨0,by erw [rawStep,ca];exact ma⟩)
  rw [←Option.some.inj (ma.symm.trans mb)]
  unfold top at va sa ⊢
  have vs : Valid (seat P i) := by simpa using va.dropLast (by simp [seat])
  apply internal vs va sa le_rfl (seat_case per q v ad)
  intro R _ mr
  have m := (big_copy ad (show P <+: seat P i from
      (List.prefix_append ..).trans (List.prefix_append ..))
    (show (seat P i).length+1=i+2 by simp [seat];omega) va sa
    (Or.inl ⟨rfl,rfl,rfl⟩)).2
  rw [←Option.some.inj (m.symm.trans mr)]
  exact frame per q u v ad

/-- Pair count decreases in both uses of the hypothesis. The second
use retains a whole extra receiver, regardless of its length. -/
theorem bare_acts (n : ℕ) (w : World) (per : Persistent w) : Acts w (Floor.bare n) := by
  induction n generalizing w with
  | zero => exact base_case per
  | succ k ih =>
    obtain ⟨_,a,l⟩ := bare_under (k+1)
    have e : Floor.bare (k+1)=Floor.bare k++Named.pair (3+2*k) := by
      rw [Floor.bare,Named.pairs,←List.append_assoc];rfl
    have info : (Floor.bare k).length+1=3+2*k ∧
        M (Floor.bare (k+1))=some (top (Floor.bare k) (3+2*k)) := by
      cases k with
      | zero => decide
      | succ n => rw [show 3+2*(n+1)=5+2*n by omega];exact bare_call n
    rw [e] at a l info ⊢
    exact pair_case per (ih w per) (ih w.push (push_persistent w))
      (bare_under k).2.1 info.1 a l info.2

#print axioms pair_case
#print axioms bare_acts
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param


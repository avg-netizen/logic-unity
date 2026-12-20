import LogicUnity.CrossRepo.BOPathProjectionDichotomy
import LogicUnity.CrossRepo.RawLimitCofinal

/-!
# A single genuine limit opening detects the larger supremum

The first crossing along literal calls has no child at the threshold.
No monotonicity of the ranks of the children is assumed.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}

variable {w : ℕ → Pat} {f : ℕ → O}

structure Crossing (P : Pat) (w : ℕ → Pat) (f : ℕ → O) : Prop where
  valid : Valid P
  lim : Raw.case P=.limit
  openings : ∀ m, E P (m+1)=some (w m)
  ranks : ∀ m, HasRankRaw (w m) (f m)
  small : ∀ m,f m<stableSup
  total : (⨆ m,f m)=stableSup

theorem Crossing.rank (c : Crossing P w f) : HasRankRaw P stableSup :=
  c.total ▸ HasRankRaw.lim f w c.lim c.openings c.ranks

theorem Crossing.unstable (c : Crossing P w f) : ¬Stable P :=
  fun h=>lt_irrefl _ (below_stable c.valid h c.rank)

theorem Crossing.tail (c : Crossing P w f) (t : x<stableSup) (n : ℕ) :
    ∃ m,n≤m ∧ x<f m := by
  induction n generalizing x with
  | zero =>
    obtain ⟨m,h⟩ := Ordinal.lt_iSup_iff.mp (t.trans_eq c.total.symm)
    exact ⟨m,Nat.zero_le _,h⟩
  | succ n ih =>
    obtain ⟨m,p,h⟩ := ih (max_lt t (c.small n))
    have e := max_lt_iff.mp h
    exact ⟨m,lt_of_le_of_ne p (fun q=>e.2.ne (congrArg f q)),e.1⟩

theorem crossing_of_rank (v : Valid P) (r : HasRankRaw P a) (k : stableSup≤a) :
    ∃ Q w f, Reaches P Q ∧ Crossing Q w f := by
  induction r with
  | zero =>
    have h := Above.leaf_solid
    exact ((zero_le.trans_lt (below_stable h.ok h.st h.rank)).not_ge k).elim
  | @del p a c r ih =>
    have e : rawStep p 0=some p.dropLast := by simp [rawStep,c]
    obtain ⟨Q,w,f,m,z⟩ := ih (raw_call_valid v e) k
    exact ⟨Q,w,f,(Reaches.call ⟨0,e⟩).trans m,z⟩
  | @succ p a c r ih =>
    have t : stableSup≤a := le_of_not_gt fun l=>k.not_gt (stable_extension l (one_lt_omega0.trans (omega0_lt_epsilon _)))
    have e : rawStep p 0=some p.dropLast := by simp [rawStep,c]
    obtain ⟨Q,w,f,m,z⟩ := ih (raw_call_valid v e) t
    exact ⟨Q,w,f,(Reaches.call ⟨0,e⟩).trans m,z⟩
  | @trans p q a c e r _ =>
    have z : FirstMExit p q := ⟨p,.refl,c,e⟩
    exact ((below_stable (valid_path v (literal_exit z)) (exit_stable v z) r).not_ge k).elim
  | @lim p f w c e r ih =>
    by_cases s : ∀ i,f i<stableSup
    · exact ⟨p,w,f,.refl _,v,c,e,r,s,le_antisymm (Ordinal.iSup_le fun i=>(s i).le) k⟩
    push Not at s
    obtain ⟨i,h⟩ := s
    have d := Reaches.openAt c (e i)
    obtain ⟨Q,w',f',m,z⟩ := ih i (valid_path v d) h
    exact ⟨Q,w',f',d.trans m,z⟩

theorem crossing_iff : stableSup<allRankSup ↔ ∃ P w f,Crossing P w f := by
  constructor
  · intro h
    obtain ⟨P,v,r⟩ := all_spectrum.mpr h
    obtain ⟨Q,w,f,_,c⟩ := crossing_of_rank v r le_rfl
    exact ⟨Q,w,f,c⟩
  rintro ⟨_,_,_,c⟩
  exact below_all c.valid c.rank

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.Crossing.rank
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Crossing.unstable
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Crossing.tail
#print axioms LogicUnity.CrossRepo.BOPath.Projection.crossing_of_rank
#print axioms LogicUnity.CrossRepo.BOPath.Projection.crossing_iff

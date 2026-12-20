import LogicUnity.CrossRepo.StableCeilingAffine

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

open RawCompletionPrefix RawCompletionNormal RawStableSweep RawStableCopy RawOrderedCopy
open RawAffineTransient RawCompletionLocality RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two (index_map)
variable {Z B X : Pat} {t s r : Row × ℕ} {p d h : ℕ}

/-!
# A single surviving terminal defect gives a one-step comparison
-/

theorem stable_extend (v : Valid P) (u : U <+: P) (st : Stable U)
    (tail : ReadyTail P U.length) : Stable P := by
  apply to_stable v
  intro j _ live
  rcases lt_or_ge j U.length with lt|ge
  · obtain ⟨D,rfl⟩ := u
    rw [ReadyAt,List.getD_eq_getElem _ _ live,List.getElem_append_left lt]
    exact st D _ (List.getElem_mem lt)
  exact tail _ ge live

theorem terminal_failure (v : Valid (Z++[t])) (st : Stable Z) (bad : ¬ Stable (Z++[t])) :
    suitable t.1=true ∧ ¬Triv (Z++[t]) t := by
  by_contra h
  apply bad
  apply stable_extend v (List.prefix_append ..) st
  intro j lo hi
  have eq : j = Z.length := by simp at hi;omega
  subst j
  simp only [ReadyAt,List.getD_eq_getElem _ _ hi,List.getElem_append_right le_rfl,
    Nat.sub_self,List.getElem_cons_zero]
  exact fun e => by_contra fun n => h ⟨e,n⟩

theorem single_completion (v : Valid (Z++[t])) (st : Stable Z) (bad : ¬ Stable (Z++[t])) :
    canonical (Z++[t]) = fullcomp (Z++[t]) (Z.length+1) := by
  have fit : Z.length < (Z++[t]).length := by simp
  have awake : suitable (Z++[t])[Z.length].1=true := by
    simpa using (terminal_failure v st bad).1
  have real : Normalizes (Z++[t]) (fullcomp (Z++[t]) (Z.length+1)) :=
    .single (.atRow _ fit awake)
  apply unique_complete v (canonical_path _) real (canonical_stable v)
  have keep : Z <+: fullcomp (Z++[t]) (Z.length+1) := by
    simpa using fullcomp_keeps_before (Z++[t]) Z.length
  apply stable_extend (completes_valid real v) keep st
  exact ready_after v fit awake (by intro j lo hi;simp at hi;omega)

theorem Critical.single_of_affine (hit : Critical Z t Q) (v : Valid (Z++[t])) (len : 2 ≤ Z.length)
    (c : Raw.case (Z++[t])=.M) (out : M (Z++[t])=some Q)
    (aff : Affine (Z++[t])) (bad : ¬ Stable (Z++[t])) :
    canonical (Z++[t]) = fullcomp (Z++[t]) (Z.length+1) :=
  single_completion v (hit.stable_of_affine v len c out aff) bad

theorem Critical.moving (hit : Critical Z t Q) (v : Valid (Z++[t])) (len : 2 ≤ Z.length)
    (c : Raw.case (Z++[t])=.M) (out : M (Z++[t])=some Q) (bad : ¬ Stable Z) :
    ¬ Affine (Z++[t]) ∧
      (∃ j, j < Z.length ∧ cutLo t ≤ j+1 ∧ j+1 < cutHi t ∧ ¬ReadyAt Z j) ∧
      (∀ i, i < Z.length → ¬ReadyAt Z i → cutLo t ≤ i+1 ∧ i+1 < cutHi t) := by
  have vz : Valid Z := by
    have h := v.dropLast (by simp;omega)
    rwa [List.dropLast_concat] at h
  have no : ¬ReadyTail Z 0 := fun k => bad (to_stable vz k)
  unfold ReadyTail at no
  push Not at no
  obtain ⟨j,_,fit,active⟩ := no
  have b := hit.in_read v len c out fit active
  exact ⟨fun aff => bad (hit.stable_of_affine v len c out aff),⟨j,fit,b.1,b.2,active⟩,
    fun _ h => hit.in_read v len c out h⟩

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.terminal_failure
#print axioms LogicUnity.CrossRepo.StableCeiling.single_completion
#print axioms LogicUnity.CrossRepo.StableCeiling.Critical.single_of_affine
#print axioms LogicUnity.CrossRepo.StableCeiling.Critical.moving


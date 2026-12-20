import LogicUnity.CrossRepo.StableCeilingRead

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
# Reducing M rank loss to an irreducible source

Keep the exact M target while performing any allowed earlier
completion. Every genuine insertion strictly decreases the remaining
distance to the unique canonical length. At a maximal source all
remaining earlier defects must be read by the terminal row.
-/

theorem canonical_same (v : Valid P) (g : Normalizes P X) : canonical P = canonical X :=
  unique_complete v (canonical_path P) (g.trans (canonical_path X))
    (canonical_stable v) (canonical_stable (completes_valid g v))

theorem length_mono (g : Normalizes P X) : P.length ≤ X.length := by
  induction g with
  | refl => exact le_rfl
  | tail _ t h =>
    cases t with
    | atRow i fit _ => rw [length_complete fit];omega

theorem lift_target (v : Valid (Z++[t])) (len : 2 ≤ Z.length) (fit : i < Z.length)
    (awake : suitable Z[i].1=true) (c : Raw.case (Z++[t])=.M)
    (cp : copied (Z++[t])=some B) (cp' : copied (fullcomp (Z++[t]) (i+1))=some X)
    (g : Normalizes B X) :
    Raw.case (fullcomp (Z++[t]) (i+1)) = .M ∧
    M (fullcomp (Z++[t]) (i+1)) = some (canonical B) := by
  have vz : Valid Z := by
    have h := v.dropLast (by simp;omega)
    rwa [List.dropLast_concat] at h
  have l : 2 ≤ i := suitable_after_base vz fit awake
  have n : (fullcomp Z (i+1)).length ≠ 1 := by rw [length_complete fit];omega
  have eq : kind (fullcomp (Z++[t]) (i+1)) = kind (Z++[t]) := by
    rw [full_append vz fit awake,List.map_singleton]
    exact kind_transport (by omega) t n (by omega)
  have ne : (Z++[t]).length ≠ 2 := by simp;omega
  have ne' : (fullcomp (Z++[t]) (i+1)).length ≠ 2 := by
    rw [length_complete (i:=i) (by simp;omega)]
    simp;omega
  constructor
  · simpa only [Raw.case,if_neg ne,if_neg ne',cp,cp',reduceCtorEq,if_false,eq] using c
  · rw [M,cp',Option.map_some,canonical_same (copied_valid v cp) g]
    rfl

theorem outside_target (v : Valid (Z++[t])) (len : 2 ≤ Z.length)
    (fit : i < Z.length) (awake : suitable Z[i].1=true) (side : Outside (i+2) t)
    (c : Raw.case (Z++[t])=.M) (out : M (Z++[t])=some Q) :
    Raw.case (fullcomp (Z++[t]) (i+1)) = .M ∧ M (fullcomp (Z++[t]) (i+1))=some Q := by
  unfold M at out
  obtain ⟨B,cp,rfl⟩ := Option.map_eq_some_iff.mp out
  have keep : Z <+: B := by
    have z := copied_preserves cp
    rwa [List.dropLast_concat] at z
  exact lift_target v len fit awake c cp (lift_copy_outside v len fit awake side cp)
    (.single (.atRow i (fit.trans_le keep.length_le) (by rw [keep.getElem fit] at awake;exact awake)))

/-- No nontrivial earlier completion preserves the exact M target. -/
def Critical (Z : Pat) (t : Row × ℕ) (Q : Pat) : Prop :=
  ∀ i, ∀ fit : i < Z.length, suitable Z[i].1 = true → 0 < band Z i →
      ¬ (Raw.case (fullcomp (Z++[t]) (i+1)) = .M ∧ M (fullcomp (Z++[t]) (i+1))=some Q)

theorem critical_exists (v : Valid (Z++[t])) (len : 2 ≤ Z.length)
    (c : Raw.case (Z++[t])=.M) (out : M (Z++[t])=some Q) :
    ∃ X r, Normalizes (Z++[t]) (X++[r]) ∧ Normalizes Z X ∧
      r.1.length = t.1.length ∧ r.2=t.2 ∧
      Raw.case (X++[r])=.M ∧ M (X++[r])=some Q ∧ Critical X r Q := by
  generalize h : (canonical Z).length - Z.length = k
  induction k using Nat.strong_induction_on generalizing Z t with
  | h k ih =>
    by_cases hit : Critical Z t Q
    · exact ⟨Z,t,.refl,.refl,rfl,rfl,c,out,hit⟩
    unfold Critical at hit
    push Not at hit
    obtain ⟨i,fit,awake,live,c',out'⟩ := hit
    let U := fullcomp Z (i+1)
    let s := mapRow (sh (i+2) (band Z i)) t
    have vz : Valid Z := by
      have h := v.dropLast (by simp;omega)
      rwa [List.dropLast_concat] at h
    have gu : Normalizes Z U := .single (.atRow i fit awake)
    have l : Z.length < U.length := by
      unfold U
      rw [length_complete fit]
      omega
    have g : Normalizes (Z++[t]) (U++[s]) := by
      have a : Normalizes (Z++[t]) (fullcomp (Z++[t]) (i+1)) :=
        .single (.atRow i (by simp;omega) (by rwa [List.getElem_append_left fit]))
      rwa [full_append vz fit awake,List.map_singleton] at a
    have lt : (canonical U).length - U.length < k := by
      have := length_mono (canonical_path U)
      rw [canonical_same vz gu] at h
      omega
    rw [full_append vz fit awake,List.map_singleton] at c' out'
    obtain ⟨X,r,e,g',w,a,rest⟩ := ih _ lt (Z:=U) (t:=s) (completes_valid g v)
      (by omega) c' out' rfl
    exact ⟨X,r,g.trans e,gu.trans g',w.trans (List.length_map ..),a,rest⟩

theorem Critical.in_read (hit : Critical Z t Q) (v : Valid (Z++[t])) (len : 2 ≤ Z.length)
    (c : Raw.case (Z++[t])=.M) (out : M (Z++[t])=some Q) (fit : i < Z.length)
    (bad : ¬ReadyAt Z i) : cutLo t ≤ i+1 ∧ i+1 < cutHi t := by
  rw [ReadyAt,List.getD_eq_getElem _ _ fit] at bad
  push Not at bad
  obtain ⟨awake,n⟩ := bad
  have live : 0 < band Z i := by
    rw [band_eq fit]
    exact List.length_pos_of_ne_nil n
  by_contra h
  exact hit i fit awake live (outside_target v len fit awake (by unfold Outside;omega) c out)

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.outside_target
#print axioms LogicUnity.CrossRepo.StableCeiling.critical_exists
#print axioms LogicUnity.CrossRepo.StableCeiling.Critical.in_read


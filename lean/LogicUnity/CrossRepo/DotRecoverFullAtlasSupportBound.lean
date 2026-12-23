import LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
import LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles
import Mathlib.Data.Fintype.Card
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotRecoverFullAtlasSupportBound
open LogicUnity.TrackA Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LaverFBridge RealizeAbstractTables AppDyadicCritical
open DotRecoverFullActualOrbitIff DotRecoverFullActualOrbitBound
open DotRecoverFullOrbitAtlas DotRecoverFullActualSupportProfiles DotRecoverFullSupportProfileCore
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "κ" => kappa Alg z
local notation "γ" => gamma Alg z
local notation "O" => Set.Iio o

noncomputable def level (m : ℕ) : ℕ :=
  RealizeQiComparison.index (levelled z) (RealizeQiComparison.pure (uL (m+2)))

theorem witness_bound (m : ℕ) (s : Fin m → Bool) : witness z m s<κ (m+1) := by
  change (supportData z).add (κ m) (tail (supportData z) (extend s) m)<κ (m+1)
  exact (supportData z).closed (m+1) _ _ (kappa_lt_succ Alg z m)
    ((tail_below (supportData z) (extend s) m).trans (kappa_lt_succ Alg z m))

theorem ui_bound (m : ℕ) (s : Fin m → Bool) (i : Fin m) :
    (actualCore z).act (ui i.val) (witness z m s)<γ (level z m) := by
  have E : κ (m+2)=γ (level z m) := kappa_address z (m+2)
  rw [←E]
  have L := ((actualCore z).act_strict (ui i.val)) (witness_bound z m s)
  rw [ui_action z i.val (κ (m+1)),shift z i.val (m+1) (i.prop.le.trans (Nat.le_succ m))] at L
  exact L

theorem vi_bound (m : ℕ) (s : Fin m → Bool) (i : Fin m) :
    (actualCore z).act (vi i.val) (witness z m s)<γ (level z m) := by
  have E : κ (m+2)=γ (level z m) := kappa_address z (m+2)
  rw [←E]
  have L := ((actualCore z).act_strict (vi i.val)) (witness_bound z m s)
  rw [vi_shift z i.val (m+1) (i.prop.trans (Nat.lt_succ_self m))] at L
  exact L

/-- An explicit finite table level already distinguishes
all 2^m onepoint support profiles in the same named band. -/
theorem atlas_injective (m : ℕ) :
    Injective (fun s : Fin m → Bool=>sig z (level z m) (witness z m s)) := by
  intro s r H
  apply (exponential_band z m).2
  funext i
  apply propext
  let a := letterOf (level z m) (vi i.val)
  let b := letterOf (level z m) (ui i.val)
  have A (s : Fin m → Bool) : (actualCore z).act (vi i.val) (witness z m s)=output z (level z m) a (witness z m s) :=
    match_core z _ _ _ (Or.inl (vi_bound z m s i))
  have B (s : Fin m → Bool) : (actualCore z).act (ui i.val) (witness z m s)=output z (level z m) b (witness z m s) :=
    match_core z _ _ _ (Or.inl (ui_bound z m s i))
  change (actualCore z).act (vi i.val) (witness z m s)<(actualCore z).act (ui i.val) (witness z m s)↔
    (actualCore z).act (vi i.val) (witness z m r)<(actualCore z).act (ui i.val) (witness z m r)
  rw [A s,B s,A r,B r]
  exact sigCompare z H a b ((A s).symm.trans_lt (vi_bound z m s i)) ((B s).symm.trans_lt (ui_bound z m s i))

noncomputable def atlasEmbedding (m : ℕ) : (Fin m → Bool) ↪ Atlas z (level z m) where
  toFun s := ⟨sig z (level z m) (witness z m s),Set.mem_range_self _⟩
  inj' s r H := atlas_injective z m (congrArg Subtype.val H)

#print axioms ui_bound
#print axioms atlas_injective
#print axioms atlasEmbedding
end LogicUnity.CrossRepo.DotRecoverFullAtlasSupportBound

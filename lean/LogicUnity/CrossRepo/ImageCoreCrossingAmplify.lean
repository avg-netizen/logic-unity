import LogicUnity.CrossRepo.ImageCoreCrossingRaises

/-!
# Depth β at a pinned endpoint multiplies any finite step by ω to the β
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
open ImageCoreOrdinal
open Ordinal
open scoped Ordinal
variable {α β γ : Ordinal.{u}}

variable {φ : Ordinal.{u} → Ordinal.{u}} {δ : Ordinal.{u}}

/-- The pointwise conclusion used in the induction. Only the
depth of c itself is required. -/
def Amplifies (φ : Ordinal.{u} → Ordinal.{u}) (δ β : Ordinal.{u}) :=
  ∀ {a b c : Ω} {F H : Finset Ω} {α : Ordinal.{u}}, Raises reg φ δ a b F →
    (∀ y ∈ F, y < c) → Pin b c → Depth reg β c → FullForces reg (φ α) a H →
    (∀ y ∈ H, y < b) → FullDepth reg (φ (α + δ * ω ^ β)) a

theorem Amplifies.support (u : Amplifies reg φ δ β) (v : Raises reg φ δ a b F)
    (m : ∀ y ∈ F, y < c) (h : Fact [b,c,z] 1) (k : ImageCoreOrdinal.Forces reg β c G) :
    Raises reg φ (δ * ω ^ β) a b (insert z (F ∪ G)) := by
  have i : F ⊆ insert z (F ∪ G) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have j : G ⊆ insert z (F ∪ G) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  refine ⟨v.lt,i v.left,i v.right,?_⟩
  intro f t α H s l
  refine u (v.image reg (posCopy_mono_subset t i)) (c:=f c) ?_ ⟨f z,?_⟩
    (k.2 _ (posCopy_mono_subset t j)) s l
  · intro x e
    obtain ⟨x,o,rfl⟩ := Finset.mem_image.mp e
    exact t.1 _ (i o) _ (j k.1) (m _ o)
  · exact t.2.2 [b,c,z] 1 (by simp [v.right,k.1]) h

/-- A predecessor carries the full smaller rule, with its entire
finite witness below c. -/
theorem Amplifies.below (u : Amplifies reg φ δ β) (v : Raises reg φ δ a b F)
    (m : ∀ y ∈ F, y < c) (p : Pin b c) (w : Depth reg (β+1) c) :
    ∃ G, Raises reg φ (δ * ω ^ β) a b G ∧ ∀ y ∈ G, y < c := by
  have n : F.Nonempty := ⟨b,v.right⟩
  obtain ⟨t,l,j,k,G,z,q⟩ := (depth_iff reg).mp w β (Order.lt_succ β) _ (m _ (F.max'_mem n))
  obtain ⟨r,i,rc,_⟩ := (depth_iff reg).mp w β (Order.lt_succ β) _ j
  have small (x) (o : x ∈ F) := (F.le_max' _ o).trans_lt l
  have h := (p.tree k (small _ v.right)).at_succ (cov_step reg t)
  refine ⟨_,u.support reg v small h q,?_⟩
  intro x e
  rcases Finset.mem_insert.mp e with rfl | e
  · exact (le_of_not_gt ((cov_step reg _).2 i)).trans_lt rc
  exact (Finset.mem_union.mp e).elim (m _) (z _)

theorem amplifies (q : Order.IsNormal φ) (d₀ : 0 < δ) (β : Ordinal.{u}) :
    Amplifies reg φ δ β := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro a b c F H α v _ _ _ k l
    rw [Ordinal.opow_zero,mul_one]
    exact v.step id (posCopy_of_copy (copy_id _ _)) _ _ k l
  | add_one β ih =>
    intro a b c F H α v m p w k l
    obtain ⟨G,t,e⟩ := ih.below reg v m p w
    rw [Ordinal.opow_add_one,← mul_assoc]
    exact t.omega reg k l e p.reach q
      (mul_pos d₀ (Ordinal.opow_pos β Ordinal.omega0_pos))
  | limit β hlim ih =>
    intro a b c F H α v m p w k l
    let ψ := fun γ : Ordinal.{u} => φ (α + δ * ω ^ γ)
    have s : Order.IsNormal ψ :=
      q.comp ((Ordinal.isNormal_add_right α).comp ((Ordinal.isNormal_mul_right d₀).comp
        (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω))))
    exact FullDepth.closed reg (φ:=ψ) s hlim fun γ e =>
      ih γ e v m p (w.mono reg e.le) k l

#print axioms Amplifies.support
#print axioms Amplifies.below
#print axioms amplifies

end LogicUnity.CrossRepo.ImageCoreCofinalLift

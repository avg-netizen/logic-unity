import LogicUnity.CrossRepo.ImageCoreCrossingMonotone

/-!
# The parameter-free positive stage is the least positive core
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

def LossCuts (a d : Ω) : Prop :=
  ∀ t < d, ∃ q, t < q ∧ q < d ∧ UnitLoss reg a q ∧ Cut q

theorem LossCuts.cut (K : LossCuts reg a d) : Cut d := by
  rintro zs n h m ⟨t,i,l⟩ y j
  obtain ⟨q,k,v,_,C⟩ := K _ l
  exact (C h m ⟨_,i,k⟩ _ j).trans v

/-- A single loss above the support guards all the upper copies.
The global descent law gives all the mixed tests at once. -/
theorem LossCuts.localize (K : LossCuts reg a d) (ad : a < d) (dz : d ≤ z)
    (V : Local a d z) : Reach d z := by
  classical
  refine ⟨dz,?_⟩
  intro A lim
  let F := A.filter (· < d)
  let G := A.filter (d ≤ ·)
  have I : A ⊆ F ∪ G := by
    intro t i
    simp [F,G,i,lt_or_ge t d]
  have lo (t) (i : t ∈ F) := (Finset.mem_filter.mp i).2
  have hi (t) (i : t ∈ G) := (Finset.mem_filter.mp i).2
  let R := insert a F
  have ne : R.Nonempty := Finset.insert_nonempty _ _
  have l : R.max' ne < d := (Finset.mem_insert.mp (R.max'_mem ne)).elim
    (fun e => e.trans_lt ad) (lo _)
  obtain ⟨q,k,v,U,C⟩ := K _ l
  have small (t) (i : t ∈ F) := (R.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt k
  obtain ⟨H,t,i,u⟩ := U.guard reg
  obtain ⟨f,Q,m⟩ := V (H ∪ G) (fun _ j => (Finset.mem_union.mp j).elim
    (fun s => ((t _ s).trans_lt v).trans_le dz) (fun s => lim _ (Finset.mem_filter.mp s).1))
  have sub : G ⊆ H ∪ G := Finset.subset_union_right
  have j := u f (posCopy_mono_subset Q Finset.subset_union_left)
  have high (t) (s : t ∈ G) := j.trans_lt
    (Q.1 _ (Finset.mem_union_left _ i) _ (sub s) (v.trans_le (hi _ s)))
  have Z := posCopy_mono_subset Q sub
  have B : PosCopy d G f := ⟨Z.1,fun _ i p => (p.not_ge (hi _ i)).elim,Z.2.2⟩
  have W (t) (s : t ∈ G) : Tests F t (f t) := by
    intro xs n h
    exact ⟨h.1,Cut.descend reg C (high t s).le ((m _ (sub s)).le.trans (hi _ s))
      (fun _ y => small _ (h.1 _ y)) h.2⟩
  have e := Cut.paste (K.cut reg) lo hi (fun _ i _ s => (small _ i).trans (high _ s)) B W
  refine ⟨_,posCopy_mono_subset e I,?_⟩
  intro t s
  split
  · assumption
  · exact m _ (sub (Finset.mem_filter.mpr ⟨s,le_of_not_gt (by assumption)⟩))

theorem LossCuts.core (K : LossCuts reg a d) (ad : a < d) (V : PosCovers a d) :
    PosCoreI d := by
  intro F
  let G := insert d F
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have k := cov_step reg (G.max' n)
  have h := (G.le_max' _ (Finset.mem_insert_self ..)).trans_lt k.1
  exact (K.localize reg ad h.le (Local.of_covers V)).2 F
    (fun _ i => (G.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt k.1)

theorem loss_cuts_after (ca : (Set.Iio a).Countable) (C : Cut r)
    (ar : a ≤ r) (rp : r < posNext a) : LossCuts reg a (posNext a) := by
  intro t i
  obtain ⟨q,k,_,U⟩ := loss_cofinal reg ca (max_lt rp i)
  have h := U.step reg
  have v : UnitLoss reg r (stepUp reg q) :=
    fun l => h (l.mono ar le_rfl le_rfl)
  have m := cov_step reg q
  exact ⟨_,((le_max_right ..).trans k).trans_lt m.1,h.bound reg ca,h,
    Cut.unit_after reg C v (((le_max_left ..).trans k).trans m.1.le)⟩

include reg

theorem core_after_cut (ca : (Set.Iio a).Countable) (C : Cut r)
    (ar : a ≤ r) (rp : r < posNext a) : PosCoreI (posNext a) :=
  (loss_cuts_after reg ca C ar rp).core reg (ar.trans_lt rp) (posNext_spec reg ca).2.1

theorem Cut.next_core (ca : (Set.Iio a).Countable) (C : Cut a) : PosCoreI (posNext a) := by
  rcases (posNext_spec reg ca).1.eq_or_lt with e|v
  · rw [← e]
    exact (posNext_eq_iff reg ca).mp e.symm
  exact core_after_cut reg ca C le_rfl v

theorem positive_stage_is_core : PosCoreI (posStageOneI reg) := by
  apply Cut.next_core reg (Iio_botI_countable reg)
  rintro zs n h k ⟨x,_,v⟩
  exact (v.not_ge (botI_le reg x)).elim

theorem positive_stage_eq_core : posStageOneI reg = D :=
  le_antisymm (posStageOneI_le_leastPosCoreI reg) (leastPosCoreI_le reg (positive_stage_is_core reg))

theorem core_after_D (C : Cut r) (dr : D < r) (rp : r < P) : PosCoreI P :=
  core_after_cut reg (after_D_countable reg) C (le_of_not_gt ((cov_step reg D).2 dr)) rp

#print axioms LossCuts.localize
#print axioms LossCuts.core
#print axioms loss_cuts_after
#print axioms core_after_cut
#print axioms Cut.next_core
#print axioms positive_stage_is_core
#print axioms positive_stage_eq_core
#print axioms core_after_D

end LogicUnity.CrossRepo.ImageCoreCofinalLift

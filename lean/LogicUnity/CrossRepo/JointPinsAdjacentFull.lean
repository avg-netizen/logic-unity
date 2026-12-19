import LogicUnity.CrossRepo.JointPinsAdjacent

/-!
# An exact linear family of tests for FullDemand

The equivalence holds on the same tuple, hence also for requests
with named coordinates and for least tops.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}


def extend (w : Fin (m+1) → Ω) (i : ℕ) := w ⟨min i m,by omega⟩

variable {w : Fin (m+1) → Ω}

omit [WellFoundedLT Ω] [LinearOrder Ω] in
@[simp] theorem extend_val (w : Fin (m+1) → Ω) (i : Fin (m+1)) :
    extend w i.val = w i :=
  congrArg w (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))

theorem Adjacent.full (h : Adjacent m x) : Realizes (FullDemand m) (fun i => x i.val) := by
  refine ⟨fun i j v => h.inc _ _ v (Nat.le_of_lt_succ j.isLt),?_⟩
  rintro ⟨⟨n,l⟩,I,J⟩ z
  obtain ⟨a,b,r⟩ := mem_fullDemand_iff.mp z
  change Fin (n+1) → Fin (m+1) at I J
  change ∀ i : Fin (n+1), I i ≤ J i at r
  change StrictMono I at a
  change StrictMono J at b
  let U := fun i => (I ⟨min i n,by omega⟩).val
  let V := fun i => (J ⟨min i n,by omega⟩).val
  have d : E n (x ∘ U) (x ∘ V) := by
    apply h.row
    · intro i j s t
      exact a (Fin.mk_lt_mk.mpr (by omega))
    · intro i j s t
      exact b (Fin.mk_lt_mk.mpr (by omega))
    · intro i _
      exact r ⟨min i n,by omega⟩
    exact Nat.le_of_lt_succ (J _).isLt
  refine d.congr ?_ ?_ <;> intro i s <;>
    simp only [Function.comp_apply,U,V,padIdx,dif_pos (Nat.lt_succ_of_le s),min_eq_left s]

theorem adjacent_of_full (h : Realizes (FullDemand m) w) : Adjacent m (extend w) := by
  have g : ∀ i j, i < j → j ≤ m → extend w i < extend w j := by
    intro i j s t
    exact h.1 (Fin.mk_lt_mk.mpr (by omega))
  refine ⟨g,?_⟩
  intro i l
  have v (j) (s : j ≤ m-(i+1)) : i+1+j ≤ m := by omega
  have r (j : ℕ) : extend w j ∈ Set.range w := ⟨_,rfl⟩
  apply in_chart h
  · refine ⟨?_,fun j k t s => g _ _ (by omega) (v k s),?_⟩
    · intro j k t s
      simp only [nextHead]
      rw [if_neg (show k ≠ 0 by omega)]
      split <;> exact g _ _ (by omega) (v k s)
    intro j s
    unfold nextHead
    split
    · exact (g _ _ (by omega) (v j s)).le
    exact le_rfl
  intro j s
  exact ⟨by unfold nextHead;split <;> apply r,r _⟩

theorem adjacent_iff_full : Adjacent m (extend w) ↔ Realizes (FullDemand m) w := by
  refine ⟨fun t => ?_,adjacent_of_full⟩
  simpa only [extend_val] using t.full

include u in
theorem least_adjacent (m : ℕ) :
    IsLeast {b : Ω | ∃ x, Adjacent m x ∧ x m = b} (fullLeastTop u m) := by
  have e := fullLeastTop_spec u m
  obtain ⟨w,h,r⟩ := e.1
  refine ⟨⟨_,adjacent_of_full h,(extend_val w (Fin.last _)).trans r⟩,?_⟩
  rintro b ⟨x,k,rfl⟩
  exact e.2 _ k.full


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.extend_val
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Adjacent.full
#print axioms LogicUnity.CrossRepo.JointPinsRoom.adjacent_of_full
#print axioms LogicUnity.CrossRepo.JointPinsRoom.adjacent_iff_full
#print axioms LogicUnity.CrossRepo.JointPinsRoom.least_adjacent

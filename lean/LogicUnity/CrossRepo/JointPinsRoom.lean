import LogicUnity.CrossRepo.JointPinsFullDemandReduction
import LogicUnity.CrossRepo.JointPinsOpusRestart

/-!
# Finite full charts in every final segment of stage one

Once the full finite demands are realizable, the chart of least top
for size k+2 starts strictly after the least top for size k+1.
The hypothesis follows from a normal measure on any well-order.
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

def Supply (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] : Prop :=
  ∀ k, ∃ w : Fin (k+1) → Ω, Realizes (FullDemand k) w

variable (u : Supply Ω)

theorem of_measure {Λ : Type v} [LinearOrder Λ] [WellFoundedLT Λ]
    (hreg : OmegaRegular Ω) (U : NormalMeasure Λ) : Supply Ω := by
  haveI : Uncountable Ω := hreg.uncountable
  obtain ⟨X,h⟩ := JointPins.chart_everywhere (Λ:=Ω) U
  exact fun k => ⟨_,fullDemand_realizable_of_full h k⟩

theorem in_chart {w : Fin (k+1) → Ω} (h : Realizes (FullDemand k) w)
    (sh : Shape n x y) (l : ∀ i ≤ n, x i ∈ Set.range w ∧ y i ∈ Set.range w) : E n x y := by
  choose I e using fun i : Fin (n+1) => (l i.val (Nat.le_of_lt_succ i.isLt)).1
  choose J f using fun i : Fin (n+1) => (l i.val (Nat.le_of_lt_succ i.isLt)).2
  have si : StrictMono I := by
    intro i j a
    rw [←h.1.lt_iff_lt,e,e]; exact sh.left _ _ a (Nat.le_of_lt_succ j.isLt)
  have sj : StrictMono J := by
    intro i j a
    rw [←h.1.lt_iff_lt,f,f]
    exact sh.right _ _ a (Nat.le_of_lt_succ j.isLt)
  have sn : n < k+1 := by
    have := Fintype.card_le_of_injective I si.injective
    simpa using this
  let r : RowReq (k+1) := ⟨⟨n,sn⟩,I,J⟩
  have z : r ∈ FullDemand k := by
    refine mem_fullDemand_iff.mpr ⟨si,sj,?_⟩
    intro i
    change I i ≤ J i
    rw [←h.1.le_iff_le,e,f]
    exact sh.le _ (Nat.le_of_lt_succ i.isLt)
  refine (h.2 r z).congr (fun i il => ?_) (fun i il => ?_)
  · change i ≤ n at il
    simp only [r,padIdx,dif_pos (Nat.lt_succ_of_le il)]; exact e ⟨i,Nat.lt_succ_of_le il⟩
  · change i ≤ n at il
    simp only [r,padIdx,dif_pos (Nat.lt_succ_of_le il)]; exact f ⟨i,Nat.lt_succ_of_le il⟩

theorem head_last {w : Fin (k+1) → Ω} (h : Realizes (FullDemand k) w) :
    Reach (w 0) (w (Fin.last k)) := by
  exact in_chart h ⟨by omega,by omega,fun _ _ => h.1.monotone (Fin.zero_le _)⟩
    (fun _ _ => ⟨⟨0,rfl⟩,⟨Fin.last k,rfl⟩⟩)

include u

theorem separates {w : Fin (m+1) → Ω} (e : Realizes (FullDemand m) w) (l : k < m) :
    fullLeastTop u k < w 0 := by
  have z : fullLeastTop u k < w (Fin.last m) :=
    (fullLeastTop_strictMono u l).trans_le ((fullLeastTop_spec u m).2 w e)
  exact leastTop_lt_roof_imp (fullLeastTop_spec u k) (head_last e) z

theorem room (b : p < S) (k : ℕ) :
    ∃ (m : ℕ) (w : Fin (m+1) → Ω), k ≤ m ∧ Realizes (FullDemand m) w ∧
      p < w 0 ∧ w (Fin.last m) < S := by
  obtain ⟨t,_,⟨r,D,h⟩,l,_,_⟩ := limitOfTops_stageOne hreg p b
  obtain ⟨w,z,q⟩ := (fullLeastTop_spec u (r+k+1)).1
  exact ⟨_,w,by omega,z,(l.trans (leastTop_le_fullLeastTop u h)).trans_lt
    (separates u z (by omega)),q.trans_lt (leastTop_lt_stageOne hreg (fullLeastTop_spec u _))⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.of_measure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.in_chart
#print axioms LogicUnity.CrossRepo.JointPinsRoom.head_last
#print axioms LogicUnity.CrossRepo.JointPinsRoom.separates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.room

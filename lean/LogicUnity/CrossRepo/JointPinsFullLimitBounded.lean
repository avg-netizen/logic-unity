import LogicUnity.CrossRepo.JointPinsFullLimitNecessary

/-!
# Bounding finite parameter families

Normality bounds a family indexed by all finite subsets below a
fixed point and an additional natural number. No assumption on
the ground order beyond the normal measure is required here.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
    {a b c : Ω} {F G : Finset Ω} {x y : State Ω}


def Below (a : Ω) (F : Finset Ω) := ∀ b ∈ F, b < a

theorem sized_inter (M : NormalMeasure Ω) (a : Ω) (n : ℕ)
    (V : Finset Ω → Set Ω) (h : ∀ G, V G ∈ M.U) :
    {x | ∀ G : Finset Ω, G.card ≤ n → Below a G → x ∈ V G} ∈ M.U := by
  induction n generalizing V with
  | zero =>
    apply Filter.mem_of_superset (h ∅)
    intro x w G k _
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero k)]
    exact w
  | succ n ih =>
    let W (b : Set.Iio a) := {x | ∀ G : Finset Ω, G.card ≤ n → Below a G →
      x ∈ V (insert b.val G)}
    have m : ∀ b, W b ∈ M.U := fun b => ih (fun G => V (insert b.val G)) (fun _ => h _)
    apply Filter.mem_of_superset (M.U.inter_mem (h ∅) (PairSlots.bounded_inter M a W m))
    rintro x ⟨d,r⟩ G k l
    rcases G.eq_empty_or_nonempty with rfl|⟨b,v⟩
    · exact d
    rw [←Finset.insert_erase v]
    refine r ⟨b,l b v⟩ (G.erase b) ?_ (fun c m => l c (Finset.mem_of_mem_erase m))
    rw [Finset.card_erase_of_mem v]
    omega

theorem all_inter (M : NormalMeasure Ω) (a : Ω) (V : State Ω → Set Ω)
    (h : ∀ x, V x ∈ M.U) :
    {b | ∀ x, Below a x.1 → b ∈ V x} ∈ M.U := by
  let W (G : Finset Ω) := ⋂ i : ℕ, V (G,i)
  have u (G : Finset Ω) : W G ∈ M.U := M.countable _ (fun i => h _)
  have r := M.countable (fun n => {x | ∀ G : Finset Ω, G.card ≤ n → Below a G → x ∈ W G})
    (fun n => sized_inter M a n W u)
  refine Filter.mem_of_superset r ?_
  rintro x d ⟨G,i⟩ b
  exact Set.mem_iInter.mp ((Set.mem_iInter.mp d G.card) G le_rfl b) i

theorem big (M : NormalMeasure Ω) (a : Ω) (V : State Ω → Ω) :
    {b | ∀ x, Below a x.1 → V x < b} ∈ M.U :=
  all_inter M a (fun x => Set.Ioi (V x)) (fun _ => M.tail _)

theorem closed (M : NormalMeasure Ω) (g : Ω → State Ω → Ω) :
    {b | ∀ a < b, ∀ x, Below a x.1 → g a x < b} ∈ M.U :=
  M.diag _ (fun a => big M a (g a))

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.sized_inter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.all_inter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.big
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.closed

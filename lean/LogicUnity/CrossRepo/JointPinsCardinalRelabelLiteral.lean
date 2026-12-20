import LogicUnity.CrossRepo.JointPinsCardinalRelabelFixed

/-!
# The original shifts on the entire signed carrier

Once single omissions hold literally, all their composites and
all pointwise limits of these composites act literally as well.
For the full set this includes every increasing self-map of the
indices, regardless of how many positions it omits.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

variable {X H F : Set (IterUlt M)} {S : Set ℕ}
variable {B : EmbeddingAlgebra.{u,0} X} {C : ComposeLaws B} {z : B.A}
variable {a : ℕ → X} {w : Active L ≃ B.A}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)
open Realization (Chart map_word map_axis)

def Generated (S : Set ℕ) (f : ℕ → ℕ) :=
  ∀ n, ∃ l, (∀ i ∈ l, i ∈ S) ∧ ∀ j < n, route l j = f j

theorem all (h : StrictMono f) : Generated Set.univ f :=
  fun n => ⟨word h n,fun _ _ => Set.mem_univ _,fun _ p => match_word h p.le⟩

theorem single (n : ℕ) (h : n ∈ S) : Generated S (skipAt n) :=
  fun _ => ⟨[n],by simpa,fun _ _ => rfl⟩

theorem covered (t : Full.Matches S X B z) : Covers B z := by
  intro x
  obtain ⟨i,h⟩ := RealizePair.seed_cofinal M x.val
  exact ⟨i,h.trans_eq (t.axis i).symm⟩

theorem path_shift (t : Full.Matches S X B z)
    (d : ∀ i ∈ l, i ∈ S) (x : X) :
    (path B z l x).val = shift M _ (strict l) x.val := by
  induction l with
  | nil => exact (shift_id M _).symm
  | cons i l h =>
    rw [path,Function.comp_apply]
    exact (t.keeps i (d i List.mem_cons_self) _).trans
      ((congrArg (omitSlot M i) (h (fun j m => d j (List.mem_cons_of_mem _ m)))).trans
        (shift_comp M _ _ (skipAt_mono i) (strict l) x.val).symm)

theorem literal (r : Chart L B C z a w) (t : Full.Matches S X B z)
    (h : StrictMono f) (u : Generated S f) (x : X) :
    (run B w h x).val = shift M f h x.val := by
  obtain ⟨n,b⟩ := covered t x
  obtain ⟨l,d,v⟩ := u n
  have e : x.val < σ n := (show x.val < (κ n).val from b).trans_eq (t.axis n)
  rw [run_at r h v b,path_shift t d]
  exact (RealizePair.slot_agree _ _ _).mpr fun i m => v _ ((RealizePair.slots_below _ _).mp e i m)

theorem literal_iff (r : Chart L B C z a w) (d : ∀ n, (κ n).val = σ n) :
    Full.Matches S X B z ↔ ∀ f, ∀ h : StrictMono f, Generated S f →
      ∀ x : X, (run B w h x).val = shift M f h x.val := by
  refine ⟨fun t _ => literal r t,fun h => ⟨Subtype.strictMono_coe _,d,?_⟩⟩
  intro n b x
  have y := h _ (skipAt_mono n) (single n b) x
  rw [run_skip r] at y
  exact y

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.covered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.path_shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.literal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.literal_iff

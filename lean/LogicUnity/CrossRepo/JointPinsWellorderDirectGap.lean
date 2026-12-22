import LogicUnity.CrossRepo.JointPinsWellorderDirectTables
import LogicUnity.CrossRepo.JointPinsWellorderDirectTest

/-!
# The gaps that separate table iteration from full rank iteration
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z
open AppDyadicCritical RealizeAbstractTables RealizeLaverLists
open RealizeClosedShifts
open CardinalGap.Ground.Segment.Rank
variable (L : Leveled)
local notation "P" => position (Subtype.val z) (Subtype.prop z)
local notation "Sys" => RealizeClosedShifts.system L
local notation "Ops" => RealizeClosedShifts.compositions L
local notation "Gen" => gen L
local notation "Slots" => Stages.levels («D»:=Sys) Gen
local notation "Actives" => Stages.arrows («D»:=Sys) Gen
local notation "S" => Position («D»:=Sys) Gen
local notation "T" => Stages.Arrow («D»:=Sys) Gen
local notation "hts" => ordinals z
local notation "Shift" => ordinals z X
variable {i j n : ℕ} {d : Set.Iio o}

section
variable {α : Type v} {β : Type w} [LinearOrder α] [LinearOrder β] (g : α → β)

/-- The elements for which a is the first strict upper bound in the given sequence. -/
def Gap (a : α) := {x : β | x < g a ∧ ∀ b, b < a → g b ≤ x}

theorem locate_descent [WellFoundedLT α] (c : ∀ x, ∃ i, x < g i)
    (f : ℕ → β) (t : ∀ n, f (n+1) < f n) :
    ∃ i n, ∀ k, f (n+k) ∈ Gap g i := by
  let U := {i | ∃ n, f n < g i}
  obtain ⟨j,h⟩ := c (f 0)
  have e : U.Nonempty := ⟨j,0,h⟩
  let i := wellFounded_lt.min U e
  obtain ⟨n,m⟩ : ∃ n, f n < g i := wellFounded_lt.min_mem U e
  have l := strictAnti_nat_of_succ_lt t
  refine ⟨i,n,fun k => ⟨(l.antitone (Nat.le_add_right n k)).trans_lt m,?_⟩⟩
  intro b r
  exact le_of_not_gt fun q => r.not_ge (wellFounded_lt.min_le (show b ∈ U from ⟨_,q⟩))

theorem split (s : StrictMono g) (c : ∀ x, ∃ i, x < g i) :
    WellFoundedLT β ↔ WellFoundedLT α ∧ ∀ i, WellFoundedLT (Gap g i) := by
  constructor
  · intro h
    exact ⟨s.wellFoundedLT,fun _ => inferInstance⟩
  rintro ⟨h,t⟩
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,l⟩
  obtain ⟨i,n,v⟩ := locate_descent g c f l
  exact (wellFounded_iff_isEmpty_descending_chain.mp (t i).wf).false
    ⟨fun k => ⟨f (n+k),v k⟩,fun k => l (n+k)⟩
end

theorem full_iff (X : Type) [LinearOrder X] :
    Sound z X ↔ WellFounded (@Limit.Less X _ Sys Gen) ∧
      ∀ i : S X, WellFoundedLT (Gap (slot z L) i) := by
  rw [sound_height,split (slot z L (X:=X)) (slot_strict z L) _,← Stages.precise]
  intro x
  obtain ⟨n,h⟩ := slot_cofinal z L x ∅
  exact ⟨_,h⟩

/-- At every later common support the original level must still clear
all slots strictly before the transported upper endpoint. -/
def Stays (F : Finset X) (i : ℕ) (d : O) :=
  d < P i ∧ ∀ G : Finset X, F ⊆ G → ∀ n, n < (Slots X).send F G i →
    P n ≤ (Shift).send F G d

theorem stays_iff (F : Finset X) (i : ℕ) (d : O) :
    Stays z L F i d ↔
      (Shift).put F d ∈ Gap (slot z L) ((Slots X).put F i) := by
  change _ ↔ _ < slot z L ((Slots X).put F i) ∧ _
  rw [slot_put,put_lt]
  apply and_congr_right
  intro _
  constructor
  · intro t b h
    obtain ⟨G,n,rfl⟩ := (Slots X).full b
    let K := F ∪ G
    have m : F ⊆ K := Finset.subset_union_left
    have l : G ⊆ K := Finset.subset_union_right
    rw [← (Slots X).move l,← (Slots X).move m] at h
    rw [← (Slots X).move l,slot_put,← (Shift).move m]
    exact (level_strict z K).monotone (t K m _ ((Stages.level_strict _ K).lt_iff_lt.mp h))
  intro t G m n l
  have e := t ((Slots X).put G n)
  rw [← (Slots X).move m i,slot_put,← (Shift).move m] at e
  exact (level_strict z G).le_iff_le.mp (e (Stages.level_strict _ G l))

theorem Stays.move (h : Stays z L F i d) (l : F ⊆ G) :
    Stays z L G ((Slots X).send F G i) ((Shift).send F G d) := by
  rw [stays_iff,(Slots X).move l,(Shift).move l]
  exact (stays_iff z L _ _ _).mp h

#print axioms locate_descent
#print axioms split
#print axioms full_iff
#print axioms stays_iff
#print axioms Stays.move

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

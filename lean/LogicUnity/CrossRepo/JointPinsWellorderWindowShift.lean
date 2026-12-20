import LogicUnity.CrossRepo.JointPinsWellorderWindowHull

/-!
# An entire interval of room at a bounded label

If the source has room for the lower critical level, a bounded
label sends that interval to one containing the next level. The
exact target gap inherits every final interval width as well.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)

theorem Broad.next (h : Broad u d) (r : ExactCut z d (some k) b) : Broad u b := by
  intro a m
  obtain ⟨s,l,t⟩ := (r.image z).2 a m
  obtain ⟨f⟩ := (h s l).get
  have v := (A).act_strictMono (D k)
  let g (i : Set.Iio u) : Set.Ico a b :=
    ⟨(U) k (f i).val,t.trans (v.monotone (f i).prop.1),
      (r.image z).1 _ (f i).prop.2⟩
  exact Span.of (OrderEmbedding.ofStrictMono g (fun _ _ w => v (f.strictMono w)))

theorem Span.shift (h : Span L a b) (l : k ≤ n+1) :
    Span H ((U) k a) ((U) k b) := by
  have m : Span ((A).act (D k) L) ((U) k a) ((U) k b) := h.image (D k)
  rw [orbit_shift,if_neg (not_lt_of_ge l)] at m
  exact m

theorem Span.pos (h : Span L a b) : a < b := by
  obtain ⟨f⟩ := h.get
  obtain ⟨c,v,m⟩ := f ⟨κ n,kappa_lt_succ A z n⟩
  exact v.trans_lt m

theorem span_lt (h : Span L a d) (l : k ≤ n+1) (m : b ≤ (U) k a)
    (v : ¬ Span H b e) : e < (U) k d := by
  by_contra! t
  exact v ((h.shift z l).enlarge m t)

theorem indices (n : ℕ) (x : ℕ → O) :
    ∃ t : ℕ → O, (∀ i, κ (n+1) ≤ t i ∧ t i < κ (n+2)) ∧
      ∀ i r, x i < x r ↔ t i < t r := by
  obtain ⟨f⟩ := Bounds.place_countable _ _ (Set.countable_range x) (wide z (n+1))
  exact ⟨fun i => (f ⟨x i,Set.mem_range_self i⟩).val,
    fun i => (f ⟨x i,Set.mem_range_self i⟩).prop,
    fun i r => (f.lt_iff_lt (a:=⟨x i,Set.mem_range_self i⟩) (b:=⟨x r,Set.mem_range_self r⟩)).symm⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Broad.next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Span.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.span_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.indices

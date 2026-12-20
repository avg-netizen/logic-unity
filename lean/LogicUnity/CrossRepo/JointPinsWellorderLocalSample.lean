import LogicUnity.CrossRepo.JointPinsWellorderSample
import LogicUnity.CrossRepo.JointPinsWellorderMonogenic

/-!
# Every countable bounded ordinal system has an exact solution

On a nonidentity elementary embedding of the pure membership rank,
one bounded sample suffices for all requested comparisons and all
applications in the shift. No sample of unbounded support is assumed.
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


def Exact (S : Set O) (t : O → O) :=
  StrictMonoOn t S ∧ (∀ a ∈ S, t ((j) a) = a) ∧ ∀ i a, a ∈ S →
    t ((U) (i+1) a) = (U) i (t a)

theorem Exact.fits {S : Set O} {t : O → O} (h : Exact z S t) :
    Bounds.Fits (Bounds.actions A z) S t :=
  ⟨h.1,fun _ v => (h.2.1 _ v).le,fun _ _ v => (h.2.2 _ _ v).le⟩

theorem exact_at (d : O) [Nonempty (Set.Iio d)] (S : Set O) (c : S.Countable)
    (v : ∀ a ∈ S, a < d) (u : ∀ i a, a ∈ S → (U) (i+1) a < (j) d) :
    ∃ t, Exact z S t := by
  classical
  haveI : Countable S := c.to_subtype
  letI : Nonempty (Set.Iio (Horizon.index z.val d)) :=
    Nonempty.map (under z.val d) inferInstance
  let q (a : S) : Set.Iio ((j) d) := ⟨a.val,(v _ a.prop).trans_le ((A).act_strictMono z).le_apply⟩
  let r (a : S) : Set.Iio d := ⟨a.val,v _ a.prop⟩
  let p (i : ℕ) (a : S) : Set.Iio ((j) d) := ⟨(U) (i+1) a.val,u i _ a.prop⟩
  let T : ℕ × S → Set (Set.Iio ((j) d) → Set.Iio d) :=
    fun x => {s | (U) x.1 (s (q x.2)).val = (s (p x.1 x.2)).val}
  let F := Set.range q ∪ Set.range (under z.val d ∘ r)
  have k : F.Countable := (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨s,w,b,h⟩ := Strong.common_sample (a := z.val) z.prop F k T
    (fun x => shift_large z x.1 (q x.2) (p x.1 x.2) rfl)
  let t : O → O := fun a => if m : a < (j) d then (s ⟨a,m⟩).val else a
  have read (a : Set.Iio ((j) d)) : t a.val = (s a).val := dif_pos a.prop
  have at_q (a : S) : t a.val = (s (q a)).val := read (q a)
  refine ⟨t,?_,?_,?_⟩
  · intro a ha y hy l
    let x : S := ⟨a,ha⟩
    let z' : S := ⟨y,hy⟩
    change t x.val < t z'.val
    rw [at_q,at_q]
    exact (w _ (.inl (Set.mem_range_self x)) _ (.inl (Set.mem_range_self z'))).mp l
  · intro a ha
    let x : S := ⟨a,ha⟩
    exact (read (under z.val d (r x))).trans (congrArg Subtype.val
      (b (r x) (.inr (Set.mem_range_self x))))
  intro i a ha
  let x : S := ⟨a,ha⟩
  have e : (U) i (s (q x)).val = (s (p i x)).val := h (i,x)
  exact (read (p i x)).trans (e.symm.trans (congrArg ((U) i) (at_q x).symm))

theorem exact_bounded (S : Set O) (c : S.Countable) (b : BddAbove S) :
    ∃ t, Exact z S t := by
  obtain ⟨a,m⟩ := b
  obtain ⟨n,r⟩ := orbit_cofinal z a
  letI : Nonempty (Set.Iio (κ n)) := ⟨⟨a,r⟩⟩
  refine exact_at z (κ n) S c (fun _ v => (m v).trans_lt r) ?_
  intro i x v
  refine ((A).act_strictMono (D (i+1)) ((m v).trans_lt r)).trans_le ?_
  rw [orbit_shift]
  exact (kappa_strictMono A z).monotone (show (if n < i+1 then n else n+1) ≤ n+1 from by split <;> omega)

theorem fits_bounded (S : Set O) (c : S.Countable) (b : BddAbove S) :
    ∃ t, Bounds.Fits (Bounds.actions A z) S t := by
  obtain ⟨t,h⟩ := exact_bounded z S c b
  exact ⟨t,h.fits z⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.exact_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.exact_bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.fits_bounded

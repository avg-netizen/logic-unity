import LogicUnity.CrossRepo.JointPinsWellorderCoreExactCriterion

/-!
# Intrinsic ranks at a bounded support have the cardinality of the largest slot at most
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


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}


open Cardinal

theorem state_size [Infinite (Set.Iio d)] :
    #({x : State O // FitsUnder d x}) ≤ #(Set.Iio d) := by
  let g : Set.Iio d ↪o O := OrderEmbedding.ofStrictMono Subtype.val (fun _ _ t => t)
  have s (x : {x : State O // FitsUnder d x}) : ∃ y, Limit.map g y = x.val :=
    Limit.in_image g _ (fun a w => ⟨⟨a,x.prop a w⟩,rfl⟩)
  choose r w using s
  have p : Function.Injective r := fun a b t =>
    Subtype.ext ((w _).symm.trans ((congrArg (Limit.map g) t).trans (w _)))
  refine (mk_le_of_injective p).trans_eq ?_
  change #(Finset (Set.Iio d) × ℕ) = _
  rw [mk_prod,mk_nat,Cardinal.lift_aleph0,Cardinal.lift_id',mk_finset_of_infinite,
    mk_mul_aleph0_eq]

include ho in
theorem rank_cap [Infinite (Set.Iio d)] :
    #({x : State O // FitsUnder (after (ho:=ho) d) x}) ≤ #(Set.Iio d) := by
  have e : Set.Iio (after (ho:=ho) d) = insert d (Set.Iio d) := by
    ext a
    change a < after (ho:=ho) d ↔ a = d ∨ a < d
    rw [←le_iff_eq_or_lt]
    exact ⟨fun l => le_of_not_gt (fun u => l.not_ge (after_le u)),
      fun l => l.trans_lt (before_after _)⟩
  have c : #(Set.Iio (after (ho:=ho) d)) = #(Set.Iio d) := by
    rw [e,mk_insert (show d ∉ Set.Iio d from lt_irrefl d),mk_add_one_eq]
  haveI := aleph0_le_mk_iff.mp ((aleph0_le_mk _).trans_eq c.symm)
  exact state_size.trans_eq c

include ho in
theorem Scale.cap [Infinite (Set.Iio d)] (u : Scale L e u₀)
    (w : boundedAt s) (l : ∀ a ∈ s.1, a ≤ d) : #(Set.Iio (u₀ s)) ≤ #(Set.Iio d) := by
  have r := fits_point (d:=after (ho:=ho) d) (fun a t => (l a t).trans_lt (before_after _)) w
  have t (a : Set.Iio (u₀ s)) :
      ∃ x : {x : State O // FitsUnder (after (ho:=ho) d) x}, u₀ x.val = a.val := by
    obtain ⟨b,y,m⟩ := u.tight a.prop
    obtain ⟨c,f,_,g⟩ := before_point (Limit.trans _ y.2 r)
    exact ⟨⟨c,f⟩,(u.twin g).symm.trans m⟩
  choose f g using t
  have p : Function.Injective f := fun a b h =>
    Subtype.ext ((g _).symm.trans ((congrArg (fun x => u₀ x.val) h).trans (g _)))
  exact (mk_le_of_injective p).trans (rank_cap (ho:=ho))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.rank_cap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.cap

import LogicUnity.CrossRepo.JointPinsCardinalRelabelOldFiber

/-!
# Equal actions on the whole critical orbit inside the actual rank completion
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

variable (L : Leveled)
local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L
local notation "κ₀" => kappa S₀ (gen L)
open Full.Limit (step read_slot)

variable {o : Ordinal.{w}} {ho : Order.IsSuccPrelimit o}
local notation "A₁" => universeAlgebra ho
local notation "C₁" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ₁" => kappa A₁ z
local notation "P" => Rank.position z.val z.prop
local notation "V" => levels o
open Rank.Completion

def rankFiber (f : ℕ → ℕ) : Set (A₁).A :=
  {b | LocalRows z b.val.val ∧ ∀ i, (A₁).act b (κ₁ i) = κ₁ (f i)}

theorem rank_fiber (c : Active L) :
    Rank.Completion.arrow z c ∈ rankFiber z f ↔ c ∈ fiber L f := by
  have p := (Realization.rank_image z L _).mp (Set.mem_range_self c)
  change LocalRows _ _ ∧ _ ↔ _
  rw [and_iff_right p]
  apply forall_congr'
  intro i
  rw [←rank_axis L z i,←rank_axis L z (f i),arrow_act,
    (Rank.position_strict z.val z.prop).injective.eq_iff]

noncomputable def rankEquiv : fiber L f ≃ rankFiber z f := by
  let v : fiber L f → rankFiber z f :=
    fun c => ⟨_,(rank_fiber L z _).mpr c.property⟩
  apply Equiv.ofBijective v
  constructor
  · exact fun _ _ e => Subtype.ext (arrow_injective z (congrArg Subtype.val e))
  rintro ⟨b,p⟩
  obtain ⟨c,rfl⟩ := (Realization.rank_image z L b).mpr p.1
  exact ⟨⟨c,(rank_fiber L z c).mp p⟩,rfl⟩

open Proofs.III25

theorem rank_size (h : StrictMono f) (p : ∀ n, ¬Reindex.Tail f n) :
    #(rankFiber z f) = 𝔠 := by
  obtain ⟨i,q⟩ := z.val.prop.2
  let l := leveled_of_F (rank_total (ho:=ho) (Strong.embedding z.prop) ⟨V i,q⟩)
  have r := Cardinal.mk_congr_lift (rankEquiv (f:=f) l z)
  rw [fiber_size l h p,lift_continuum] at r
  simpa using r.symm

theorem unique_rank_lift (h : StrictMono f) (u : f ≠ id) (c : Active L)
    (q : c ∈ fiber L f) :
    Reindex.Lifted z (Rank.Completion.arrow z c) ↔ c = arrow L h u := by
  rw [reindex_image L z,←only_lifted L h u c q]
  constructor
  · rintro ⟨g,k,p,t⟩
    exact ⟨g,k,congrArg Subtype.val (arrow_injective z t)⟩
  rintro ⟨g,k,r⟩
  have p : g ≠ id := fun e => c.property.2 (r.symm.trans ((id_iff L k).mpr e))
  exact ⟨g,k,p,congrArg (Rank.Completion.arrow z) (Subtype.ext r)⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_fiber
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rankEquiv
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.unique_rank_lift

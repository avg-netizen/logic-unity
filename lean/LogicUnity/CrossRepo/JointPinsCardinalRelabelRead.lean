import LogicUnity.CrossRepo.JointPinsCardinalRelabelOld

/-!
# Exact old-to-old equality for arbitrary completed arrows

Once the images of the finitely supported seeds are prescribed,
all old outputs are determined by those names, also in the binary
models where the old domain need not satisfy full reflection.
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

open RealizePair (slots)
open RealizeRestriction (TotalMap rename)

theorem total_ne (t : TotalMap f) : f ≠ id := by
  obtain ⟨_,n,p,j,h⟩ := t
  intro d
  have u := h j le_rfl
  rw [d,id_eq] at u
  omega

theorem forced (m : Chart L B C z a w) (d : Unary.Domain H)
    (t : Unary.Display H X B z) {x : X} (u : x.val ∈ H)
    {b : B.A} {r₀ : ℕ → ℕ}
    (e : ∀ i ∈ slots x.val, B.act b (κ i) = κ (r₀ i)) :
    (B.act b x).val = rename r₀ x.val := by
  have hb : (B.act b x).val ∈ H := (t.returns b x u).mpr fun i q => ⟨_,(e i q).symm⟩
  obtain ⟨p,q,hp,hq,s⟩ := Full.merge _ (Full.Pattern.order_on e)
  let j := w (arrow L hp.1 (total_ne hp))
  let k := w (arrow L hq.1 (total_ne hq))
  have r := old_extend m d t hp.1 (total_ne hp)
  have v := old_extend m d t hq.1 (total_ne hq)
  have y : B.act (C.comp j b) x = B.act k x := by
    apply (t.compare _ _ _ u).mpr
    intro i h
    rw [C.act_comp,e i h,point m hp.1 (total_ne hp),point m hq.1 (total_ne hq),s i h]
  apply (shift_strictMono M _ hp.1).injective
  rw [RealizeRestriction.shift_rename _ hq.1 _ s,←r.2 _ hb,←v.2 _ u,←C.act_comp,y]

theorem answer (m : Chart L B C z a w) (d : Unary.Domain H)
    (t : Unary.Display H X B z) {x y : X} (u : x.val ∈ H) (v : y.val ∈ H) (b : B.A) :
    B.act b x = y ↔ ∃ r₀, (∀ i ∈ slots x.val, B.act b (κ i) = κ (r₀ i)) ∧
      rename r₀ x.val = y.val := by
  constructor
  · rintro rfl
    have q := (t.returns b x u).mp v
    unfold Set.range at q
    simp only [Set.mem_setOf_eq] at q
    choose! r₀ e using q
    exact ⟨r₀,fun i t => (e i t).symm,(forced m d t u (fun i t => (e i t).symm)).symm⟩
  rintro ⟨u₀,e,q⟩
  exact Subtype.ext ((forced m d t u e).trans q)

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.total_ne
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.forced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.answer

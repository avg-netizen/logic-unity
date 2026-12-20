import LogicUnity.CrossRepo.JointPinsCardinalStageBare

/-!
# Exact return from a one-sided test

After closing the old set under shifts and inverse shifts, agreement
of a partial orbit map with the orbit on the active slots forces the
returned point. Compose with a total shift on the output side. The two
composites agree on all active slots and the postcomposition is injective.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

open RealizePair (LocallyFinite)

variable {S : Set ℕ}
open RealizeRestriction (TotalMap peel eventual_id)

variable {B : EmbeddingAlgebra.{u,v} X} {z : B.A}

namespace Bare
variable (v : Bare F X B z) (l : PairSlots.Reflect F) (L : ComposeLaws B)
include v

theorem basis : Basis X := fun i => (v.axis i) ▸ (kappa B z i).property

theorem single (n : ℕ) :
    Full.Pattern.Extends F B z (uWord B z n) (skipAt_mono n) :=
  ⟨fun i => orbit_shift z n i,v.moves n⟩

include l L

theorem shifts {k : ℕ} (m : StrictMono p) (h : ∀ i ≥ n, p i = i+(k+1)) :
    ∃ a, Full.Pattern.Extends F B z a m := by
  induction k generalizing p with
  | zero =>
    obtain ⟨j,g,d,t,rfl⟩ := peel m h
    have e := eventual_id d t
    subst g
    exact ⟨_,v.single j⟩
  | succ k ih =>
    obtain ⟨i,g,d,t,rfl⟩ := peel m h
    obtain ⟨a,w⟩ := ih d t
    refine ⟨L.comp (uWord B z i) a,?_,?_⟩
    · intro j
      rw [L.act_comp,w.1,(v.single i).1]; rfl
    intro x u
    have e : (B.act a x).val ∈ F := (w.2 x u).symm ▸ l.maps d u
    rw [L.act_comp,(v.single i).2 _ e,w.2 _ u]
    exact (shift_comp M _ _ (skipAt_mono i) d x.val).symm

theorem extends_total (m : TotalMap p) :
    ∃ a, Full.Pattern.Extends F B z a m.1 := by
  rcases m with ⟨d,_|k,h,n,g⟩
  · exact False.elim ((Nat.lt_irrefl 0) h)
  exact v.shifts l L d g

theorem forced {a : B.A} {x : X} {σ : ℕ → ℕ} (m : x.val ∈ F)
    (e : ∀ i ∈ slots x.val, B.act a (kappa B z i) = kappa B z (σ i)) :
    (B.act a x).val = RealizeRestriction.rename σ x.val ∧ (B.act a x).val ∈ F := by
  obtain ⟨p,q,u,w,t⟩ := Full.merge _ (Full.Pattern.order_on e)
  obtain ⟨c,r⟩ := v.extends_total l L u
  obtain ⟨d,k⟩ := v.extends_total l L w
  have eq : B.act c (B.act a x) = B.act d x := by
    rw [←L.act_comp]
    apply (v.compare _ _ _ m).mpr
    intro i h
    rw [L.act_comp,e i h,r.1,k.1,t i h]
  let y := RealizeRestriction.rename σ x.val
  have j : shift M _ u.1 y = shift M _ w.1 x.val :=
    RealizeRestriction.shift_rename _ _ _ t
  have f : y ∈ F := l.reflects _ _ (j.symm ▸ l.maps w.1 m)
  have d' : B.act a x = ⟨y,v.subset f⟩ := by
    apply (B.act_strictMono c).injective
    rw [eq]
    exact Subtype.ext ((k.2 x m).trans (j.symm.trans (r.2 ⟨y,v.subset f⟩ f).symm))
  rw [d']
  exact ⟨rfl,f⟩

theorem test (a : B.A) (x : X) (m : x.val ∈ F) :
    (B.act a x).val ∈ F ↔
      ∀ i ∈ slots x.val, B.act a (kappa B z i) ∈ Set.range (kappa B z) := by
  refine ⟨v.back _ _ m,?_⟩
  intro e
  unfold Set.range at e
  simp only [Set.mem_setOf_eq] at e
  choose! σ h using e
  exact (v.forced l L m (fun i s' => (h i s').symm)).2

end Bare
end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.basis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.shifts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.extends_total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.forced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.test

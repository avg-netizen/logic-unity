import LogicUnity.CrossRepo.JointPinsCardinalStageTests

/-!
# Realizing the full native pattern

The specified omissions remain literal on the full new order, and all
omissions remain literal on the prepared old set. The native action is
an expansion of the given action through a strict embedding of its
label order fixing every seed.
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
variable (v : Bare F X B z) (l : Prepared C F) (t : Pointed A g) (L : ComposeLaws B)
local notation "Y" => hull A X
local notation "U" => algebra v.basis t B


theorem seed (i : ℕ) : (kappa U z i).val = s i := by
  rw [orbit]
  exact (congrArg (fun x => (mark v.basis t x).val)
    (show kappa B z i = ⟨_,v.basis i⟩ from Subtype.ext (v.axis i))).trans (seed_mark _ _ _)

theorem tracks (d : Full.Matches S X B z) : Full.Matches S Y U z := by
  refine ⟨fun _ _ h => h,v.seed t,?_⟩
  intro n e x
  obtain ⟨w,u,k,rfl⟩ := present x
  rw [word]
  exact shift_on v.basis (acts B (uWord B z n)) u k (skipAt_mono n)
    (fun i => (on_X _ _ ⟨_,u.2 i⟩).trans (d.keeps n e _))

include l

theorem old (n : ℕ) (x : Y) (m : x.val ∈ F) :
    ((U).act (uWord U z n) x).val = omitSlot M n x.val := by
  rw [word,v.action l t _ x m]
  have e : raw B (uWord B z n) ∘ C.labels x.val = omitSlot M n ∘ C.labels x.val :=
    funext fun i => (on_X _ _ ⟨_,(v.labels l m).2 i⟩).trans
      (v.moves n _ (l.labels _ m i))
  rw [e,omitSlot,A.shift_build,C.back]

variable (d : Ready A)
include L d

theorem pattern : Full.Pattern F Y U z :=
  ⟨l.smaller,l.subset v.subset,carrier d v.basis,v.seed t,v.old l t,
   v.returns l t L,v.same l t,signed_act v.basis t B d,pins v.basis t B d,
   images v.basis t B d,elem_act v.basis t B d,locally_finite v.basis t B v.bounded⟩

theorem solution (w : Laver B L) (i : Function.Injective B.act) :
    Full.Solution F Y U (operation v.basis t B L) z := by
  have h := v.pattern l t L d
  have j := inj v.basis t B i
  exact ⟨h,laws _ _ _ w,j,fun a b => j.eq_iff.trans (free U z (leveled_of_F h.forces) a b)⟩

end Bare
end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.tracks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.pattern
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.solution

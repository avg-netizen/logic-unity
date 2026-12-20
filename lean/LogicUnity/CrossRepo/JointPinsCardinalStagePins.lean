import LogicUnity.CrossRepo.JointPinsCardinalStageAlgebra

/-!
# All critical points of a relabelled algebra are moving cores

Every action is elementary and preserves and reflects the signed
rows. Each critical point is core in both the intrinsic and ambient
orders. The local finiteness bound is retained.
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
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
variable (b : Basis X) 
local notation "Y" => hull A X
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

open RealizePair (LocallyFinite)
variable (t : Pointed A g) (B : EmbeddingAlgebra.{u,v} X)
local notation "U" => algebra b t B
variable (v : Ready A)

theorem inj (k : Function.Injective B.act) : Function.Injective (U).act :=
  fun a c e => k ((eq_iff b t B a c).mp e)

theorem orbit (z : B.A) (n : ℕ) : kappa U z n = mark b t (kappa B z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kappa,ih]
    exact evaluation b t B _ _

theorem word (z : B.A) (n : ℕ) : uWord U z n = (uWord B z n : B.A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [uWord,ih]; rfl

theorem through (z a : B.A) (i : ℕ) :
    (U).act a (kappa U z i) = mark b t (B.act a (kappa B z i)) := by
  rw [orbit]
  exact evaluation b t B _ _

theorem in_axis (z a : B.A) (i : ℕ) : (U).act a (kappa U z i) ∈ Set.range (kappa U z) ↔
    B.act a (kappa B z i) ∈ Set.range (kappa B z) := by
  rw [through]
  simp only [Set.mem_range,orbit,(mark_mono b t).injective.eq_iff]

theorem locally_finite (l : LocallyFinite (Set.range B.crit)) :
    LocallyFinite (Set.range (U).crit) := by
  intro y
  obtain ⟨i,h⟩ := RealizePair.seed_cofinal M y.val
  apply ((l ⟨_,b i⟩).image (mark b t)).subset
  rintro _ ⟨⟨a,rfl⟩,d⟩
  have e : y < mark b t ⟨_,b i⟩ := h.trans_eq (seed_mark b t i).symm
  exact ⟨_,⟨⟨a,rfl⟩,(mark_mono b t).lt_iff_lt.mp (lt_trans d e)⟩,rfl⟩

include v

theorem pins (a : B.A) : Mover ((U).act a) ((U).crit a) :=
  mover b (acts B a) v t _ (low B a) (high B a)

theorem images (a : B.A) : MoverI ((U).act a) ((U).crit a) :=
  moverI b (acts B a) v t _ (low B a) (high B a)

theorem core (a : B.A) :
    Core ((U).crit a) ∧ CoreI ((U).crit a) ∧ Core ((U).crit a).val ∧ CoreI ((U).crit a).val :=
  ⟨(cores b v t _).1,(cores b v t _).2,ambient b v t _⟩

theorem elem_act (a : B.A) : Elementary ((U).act a) := elementary b (acts B a) v

theorem signed_act (a : B.A) (n : ℕ) (x y : ℕ → Y) :
    E n x y ↔ E n ((U).act a ∘ x) ((U).act a ∘ y) := signed b (acts B a) v n x y

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.through
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.in_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.locally_finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.pins
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.images
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.elem_act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.signed_act

import LogicUnity.CrossRepo.JointPinsCardinalBaseAlgebra

/-!
# Totality of Laver F and prescribed ground orbits

On one set of measure one the following holds for every increasing
sequence. It is the actual critical orbit of a faithful free
Laver system on the entire ground order exactly when F is total.
All critical points of the action lie in both cores and only finitely
many lie below each orbit point. The latter condition is local to
the orbit, as a globally locally finite critical set is impossible.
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

open ImageMover
variable {D : Set Ω} {p q : ℕ → ℕ} {t : ℕ → Ω} {x y : Ω} {i j : ℕ}


open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

variable {u' : ℕ → Ω}

structure Orbit (t : ℕ → Ω) (B : EmbeddingAlgebra.{u,0} Ω)
    (C : ComposeLaws B) (z : B.A) : Prop where
  specified : kappa B z = t
  finite : ∀ k, (Set.range B.crit ∩ Set.Iic (t k)).Finite
  covered : ∀ b, ∃ k, B.crit b < t k
  cores : ∀ b, Core (B.crit b) ∧ CoreI (B.crit b)
  elem : ∀ b, Elementary (B.act b)
  signs : ∀ b n x y, E n x y ↔ E n (B.act b ∘ x) (B.act b ∘ y)
  pins : ∀ b, Mover (B.act b) (B.crit b)
  images : ∀ b, MoverI (B.act b) (B.crit b)
  laws : Laver B C
  faithful : Function.Injective B.act
  free : ∀ a b, B.act (term B z a) = B.act (term B z b) ↔ LDEq a b

def Realized (t : ℕ → Ω) : Prop :=
  ∃ (B : EmbeddingAlgebra.{u,0} Ω) (C : ComposeLaws B) (z : B.A), Orbit t B C z

variable {B : EmbeddingAlgebra.{u,0} Ω} {C : ComposeLaws B} {z : B.A}

theorem Orbit.forces (w : Orbit t B C z) : FTotal := by
  rw [cofinal_iff B z]
  intro k
  rw [w.specified]
  by_contra! bad
  apply Set.infinite_range_of_injective (strict B z).injective
  refine (w.finite k).subset ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨term B z (shiftWord (2^i-1)),rfl⟩,bad i⟩

theorem Orbit.reply (w : Orbit t B C z) (b : B.A) (c : Ω)
    (l : B.act b (B.act b (B.crit b)) ≤ c) (X Y : List Ω)
    (k : X.head? = some (B.crit b)) (h : (X ++ Y).Pairwise (· < ·))
    (d : ∀ a ∈ X ++ Y, a < B.act b (B.crit b)) (r : 3 ≤ X.length) :
    SubtleOmega.Fact (X ++ (X.map (B.act b) ++ [c])) X.length ∧
      SubtleOmega.Fact ((X ++ Y) ++ ((X ++ Y).map (B.act b) ++ [c])) (X.length + Y.length) :=
  answer_by_image (w.images b) l k h d r

theorem global_impossible (M : NormalMeasure Ω) (B : EmbeddingAlgebra Ω) (z : B.A) :
    ¬ RealizePair.LocallyFinite (Set.range B.crit) := by
  intro v
  obtain ⟨x,d⟩ := M.U.nonempty_of_mem (M.countable (fun i => Set.Ioi (kappa B z i))
    fun _ => M.tail _)
  apply Set.infinite_range_of_injective (kappa_strictMono B z).injective
  refine (v x).subset ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨uWord B z i,crit_uWord _ _ _⟩,Set.mem_iInter.mp d i⟩

theorem concrete (L : Leveled) (R : Run t) (b : t ∘ kappa (RealizeClosedShifts.system L) (gen L) = u') :
    Realized u' := by
  let V := RealizeClosedShifts.system L
  let J := R.transport V
  have inj : Function.Injective J.act := R.inj V (fun _ _ g => Subtype.ext g)
  refine ⟨J,R.operation V (compositions L),gen L,⟨(funext (R.orbit V (gen L))).trans b,
    ?_,?_,R.core V,fun a => R.elem _,fun a => R.rows _,R.pin V,R.image V,
    R.laws _ (RealizeQiUniversality.laws L),inj,fun x y =>
      inj.eq_iff.trans (RealizeAbstractTables.free _ _ L x y)⟩⟩
  · intro k
    rw [←b]
    exact R.finite V _
  intro a
  refine ⟨V.crit a+1,?_⟩
  rw [←b]
  exact R.mono ((Nat.lt_succ_self _).trans_le (kappa_strictMono V (gen L)).le_apply)

theorem every_orbit (M : NormalMeasure Ω) :
    ∃ D ∈ M.U, ∀ t, Good D t → (Realized t ↔ FTotal) := by
  obtain ⟨D,h,w⟩ := Run.every M
  refine ⟨D,h,fun t v => ⟨?_,?_⟩⟩
  · rintro ⟨_,_,_,a⟩
    exact a.forces
  intro b
  let L := leveled_of_F b
  obtain ⟨u,⟨r⟩,e⟩ := w t v _ (Full.generator L)
  exact concrete L r e

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Orbit.forces
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Orbit.reply
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.global_impossible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.concrete
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.every_orbit

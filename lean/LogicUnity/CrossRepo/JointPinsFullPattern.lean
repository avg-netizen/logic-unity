import LogicUnity.CrossRepo.JointPinsFullTrace

/-!
# What a full solution on an internal domain must record

The smaller hull is the prescribed part. The larger suborder carries
full application and composition. Every old shift is required on the
smaller hull. Return and equality on an old input have finite tests on
the input's original support.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)


structure Pattern (H A : Set I) (B : EmbeddingAlgebra A) (z : B.A) : Prop where
  smaller : PairSlots.Reflect H
  subset : H ⊆ A
  carrier : Products.Carrier A
  seeds : ∀ n, (kappa B z n).val = s n
  shifts : ∀ n (a : A), a.val ∈ H → (B.act (uWord B z n) a).val = omitSlot M n a.val
  test : ∀ b (a : A), a.val ∈ H → ((B.act b a).val ∈ H ↔
    ∀ i ∈ slots a.val, B.act b (kappa B z i) ∈ Set.range (kappa B z))
  compare : ∀ b c (a : A), a.val ∈ H → (B.act b a = B.act c a ↔
    ∀ i ∈ slots a.val, B.act b (kappa B z i) = B.act c (kappa B z i))
  signed : ∀ b n x y, E n x y ↔ E n (B.act b ∘ x) (B.act b ∘ y)
  pins : ∀ b, Mover (B.act b) (B.crit b)
  images : ∀ b, MoverI (B.act b) (B.crit b)
  elem : ∀ b, Elementary (B.act b)
  bounded : LocallyFinite (Set.range B.crit)

structure Solution (H A : Set I) (B : EmbeddingAlgebra A) (C : ComposeLaws B) (z : B.A) :
    Prop extends Pattern H A B z where
  laver : Laver B C
  inj : Function.Injective B.act
  free : ∀ d e, B.act (term B z d) = B.act (term B z e) ↔ LDEq d e

namespace Source
variable (B : EmbeddingAlgebra.{0,w} ℕ) (z : B.A) (v : Frame (kappa B z) H f)
local notation "D" => algebra v.toSeedHull (chart v) B

theorem orbit_seed (n : ℕ) : (kappa D z n).val = s n := by
  rw [orbit]
  exact at_seed v n

theorem acts (b : B.A) (n : ℕ) :
    (D).act b (kappa D z n) =
      point v.toSeedHull (chart v) (B.act b (kappa B z n)) := by
  rw [orbit]
  exact at_point v.toSeedHull (chart v) (B.act_strictMono b) _

theorem in_axis (b : B.A) (i : ℕ) : (D).act b (kappa D z i) ∈ Set.range (kappa D z) ↔
    B.act b (kappa B z i) ∈ Set.range (kappa B z) := by
  rw [acts]
  simp only [Set.mem_range,orbit,(point_mono v.toSeedHull (chart v)).injective.eq_iff]

theorem pattern (w : PairSlots.Reflect H) : Pattern H (Set.range f) D z := by
  refine ⟨w,v.cover,carrier v,orbit_seed B z v,?_,?_,?_,fun b => signed _ _ (B.act_strictMono b),
    joint _ _ B,image _ _ B,elem _ _ B,locally_finite _ _ B⟩
  · intro n a t
    rw [word]
    exact congrArg Subtype.val (old_actions v (B.act_strictMono (uWord B z n))
      (skipAt_mono n) (funext fun i => orbit_shift z n i) ⟨_,t⟩)
  · intro b a t
    simp only [in_axis]
    exact trace v w (B.act_strictMono b) ⟨_,t⟩
  intro b c a t
  simp only [acts,(point_mono v.toSeedHull (chart v)).injective.eq_iff]
  exact old_comparison v (B.act_strictMono b) (B.act_strictMono c) ⟨_,t⟩

end Source

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.orbit_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.acts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.in_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.pattern

import LogicUnity.CrossRepo.JointPinsFullCriticalRun

/-!
# An exact test for the original hull on every generated point

The test uses the strictly increasing index of the critical orbit in
the dyadic ladder. A named point in the old hull is an original seed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s₀" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)

open RealizeRestriction (TotalMap peel eventual_id skip Record rename)
variable {B : EmbeddingAlgebra.{u,w} A} {C : ComposeLaws B} {z : B.A}
variable {x y : A} {b c : B.A} {F : Finset ℕ} {σ : ℕ → ℕ}
variable (v : Pattern H A B z)
local notation "orb" => kappa B z
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder ReflectionCompletion
open RealizePair (Answered)
open RealizeQiTrace (Deck Realized trace source line)
open RealizeQiProcess (rowCode)
open Critical (Checked)
variable {P Q : Pat} {T : RealizeQiTrace.Deck}
open RealizeQiComparison (index)
open RealizeQiUniversality (critical)
namespace Pattern
include v

theorem seed_test (b : B.A) (i : ℕ) :
    (B.act b (orb i)).val ∈ H ↔ B.act b (orb i) ∈ Set.range (orb) := by
  rw [v.test _ _ (v.old_seed i),v.seeds,slots_seed]
  simp

theorem dyadic_test (n : ℕ) :
    (gamma B z n).val ∈ H ↔ gamma B z n ∈ Set.range (orb) := by
  cases n with
  | zero => exact iff_of_true (v.old_seed 0) ⟨0,rfl⟩
  | succ n =>
    have t := v.seed_test (Critical.jump (B:=B) z 0 (n+1)) 0
    change (B.act _ (gamma B z 0)).val ∈ H ↔ B.act _ (gamma B z 0) ∈ Set.range (orb) at t
    rwa [Critical.sends z (Nat.zero_lt_succ n)] at t

def locate (L : Leveled) (n : ℕ) :=
  (List.range (n+1)).find? fun i => index L (RealizeQiComparison.pure (uL i)) == n

omit v in
theorem locates (L : Leveled) (z : B.A) (i n : ℕ) :
    locate L n = some i ↔ gamma B z n = kappa B z i := by
  let σ (i : ℕ) := index L (RealizeQiComparison.pure (uL i))
  have e (i : ℕ) : kappa B z i = gamma B z (σ i) := by
    rw [address L]
    exact congrArg _ (RealizeQiComparison.index_pure L _).symm
  have m : StrictMono σ := by
    intro i j l
    exact (strict B z).lt_iff_lt.mp (by rw [←e,←e];exact kappa_strictMono B z l)
  rw [e,(strict B z).injective.eq_iff]
  have t {k} (b : locate L n = some k) : σ k = n := by
    unfold locate at b
    have w := List.find?_some b
    exact beq_iff_eq.mp w
  refine ⟨fun b => (t b).symm,fun b => ?_⟩
  have l : i ≤ n := m.le_apply.trans_eq b.symm
  cases r : locate L n with
  | none =>
    rw [locate,List.find?_eq_none] at r
    exact (r i (List.mem_range.mpr (Nat.lt_succ_of_le l)) (beq_iff_eq.mpr b.symm)).elim
  | some k => exact congrArg some (m.injective ((t r).trans b))

theorem locate_domain (L : Leveled) (n : ℕ) :
    (gamma B z n).val ∈ H ↔ locate L n ≠ none := by
  rw [v.dyadic_test,Option.ne_none_iff_exists']
  exact exists_congr fun i => eq_comm.trans (locates L z i n).symm

def origin (L : Leveled) (w : Code) := locate L (index L w)

variable (L : Leveled) (J : Laver B C)
include J

theorem origin_seed (w : Code) (i : ℕ) :
    origin L w = some i ↔ (RealizeQiTrace.pin C z w).val = s₀ i := by
  rw [origin,locates L z,RealizeQiTrace.pin,critical L z J,←v.seeds i,Subtype.val_inj]

theorem origin_domain (w : Code) :
    (RealizeQiTrace.pin C z w).val ∈ H ↔ origin L w ≠ none := by
  rw [RealizeQiTrace.pin,critical L z J,v.locate_domain L,origin]


end Pattern

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.seed_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.dyadic_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.locates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.locate_domain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.origin_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.origin_domain

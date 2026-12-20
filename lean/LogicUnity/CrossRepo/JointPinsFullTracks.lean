import LogicUnity.CrossRepo.JointPinsFullStrength
import LogicUnity.CrossRepo.RealizeQiLeast

/-!
# The necessary data consist only of the critical addresses

For each specified omission, apply the old function at each address.
No signed facts or coherence conditions on arbitrary inputs are needed
in the test.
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
open RealizeQiUniversality (initial root ops build)
open RealizeQiLeast (initial_gamma)
variable {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] {B : EmbeddingAlgebra Y} {z : B.A}
variable {S : Set ℕ} {e : ℕ → IterUlt M} {obs : Y → IterUlt M}


/-- Only the order, the seed orbit and the specified omissions. -/
structure Tracks (S : Set ℕ) (B : EmbeddingAlgebra Y) (z : B.A) (obs : Y → I) : Prop where
  mono : StrictMono obs
  axis : ∀ i, obs (kappa B z i) = s i
  keeps : ∀ n ∈ S, ∀ x, obs (B.act (uWord B z n) x) = omitSlot M n (obs x)

def Matches (S : Set ℕ) (A : Set I) (B : EmbeddingAlgebra A) (z : B.A) :=
  Tracks S B z (Subtype.val : A → I)

def Addresses (M : NormalMeasure Ω) (S : Set ℕ) :=
  ∃ (L : Leveled) (e : ℕ → IterUlt M), Tracks S (initial L) (root L) e

def Entries (M : NormalMeasure Ω) (S : Set ℕ) :=
  ∃ (L : Leveled) (e : ℕ → IterUlt M), Tracks S (system L) (gen L) e

theorem address (L : Leveled) (B : EmbeddingAlgebra Y) (z : B.A) (i : ℕ) :
    kappa B z i = gamma B z (sig L (uL i)) := by
  rw [←crit_uWord,←u_eval]
  exact identifies _ _ _ _

theorem moves (L : Leveled) (B : EmbeddingAlgebra Y) (z : B.A) (n i : ℕ) :
    B.act (uWord B z n) (gamma B z i) = gamma B z (action L (uL n) i) := by
  rw [←u_eval]
  exact acts _ _ _ _ _

theorem address_nat (L : Leveled) (i : ℕ) :
    kappa (initial L) (root L) i = sig L (uL i) := by rw [address L,initial_gamma]

theorem moves_nat (L : Leveled) (n i : ℕ) :
    (initial L).act (uWord (initial L) (root L) n) i = action L (uL n) i := by
  have h := moves L (initial L) (root L) n i
  rwa [initial_gamma,initial_gamma] at h

theorem at_zero (L : Leveled) : kappa (initial L) (root L) 0 = 0 := initial_gamma L 0

theorem Tracks.critical (v : Tracks S B z obs) (L : Leveled) :
    Tracks S (initial L) (root L) (obs ∘ gamma B z) := by
  refine ⟨v.mono.comp (strict B z),fun i => ?_,fun n b i => ?_⟩
  · rw [Function.comp_apply,address_nat,←address,v.axis]
  rw [Function.comp_apply,Function.comp_apply,moves_nat,←moves,v.keeps n b]

theorem Tracks.addresses (v : Tracks S B z obs)
    (h : LocallyFinite (Set.range (B.crit ∘ term B z))) : Addresses M S :=
  let L := leveled_of_F (from_local B z h)
  ⟨L,_,v.critical L⟩

theorem Entries.addresses (v : Entries M S) : Addresses M S := by
  obtain ⟨L,e,h⟩ := v
  exact ⟨L,_,h.critical L⟩


end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.address
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.address_nat
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.moves_nat
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.at_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Tracks.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Tracks.addresses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Entries.addresses

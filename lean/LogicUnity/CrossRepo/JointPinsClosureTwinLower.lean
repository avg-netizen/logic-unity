import LogicUnity.CrossRepo.JointPinsClosureTwinFix

/-!
# Lowering an arbitrary test across a pinned point with two guards
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

/-- Tests relative to the part fixed below b and a lower bound at p.
Only the test set is bounded by c. -/
def LocalStamp (b p j c : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧ ∀ ⦃F s f⦄, A ⊆ F → PosCopy s b F f →
    f b = b → p ≤ f p → j ≤ f j

theorem PinStamp.local_stamp (T : PinStamp b j k) (H : k ≤ c) : LocalStamp b p j c := by
  obtain ⟨A,L,M⟩ := T
  exact ⟨A,fun _ a => (L _ a).trans H,fun {_ _ _} I P E _ => M I P E⟩

theorem LocalStamp.base (b p c : Ω) : LocalStamp b p p c :=
  ⟨∅,by simp,fun {_ _ _} _ _ _ => id⟩

theorem LocalStamp.enlarge (T : LocalStamp b p j k) (H : k ≤ c) : LocalStamp b p j c := by
  obtain ⟨A,L,M⟩ := T
  exact ⟨A,fun _ a => (L _ a).trans H,M⟩

theorem no_local_stamp (N : ¬LocalStamp b p j c) (L : ∀ z ∈ F, z ≤ c) :
    ∃ s f, PosCopy s b F f ∧ f b = b ∧ p ≤ f p ∧ f j < j := by
  by_contra! H
  exact N ⟨F,L,fun {_ _ _} I P B G => H _ _ (P.restrict I) B G⟩

variable (U : QuietObstruction q d t δ) (D : TwinGuard (botElem hreg) d b j k l t δ)
include hreg U D

theorem TwinGuard.flat : FlatRoof b j := by
  have M := D.pin.active hreg D.moves
  have L := U.limit.flat D.le U.base.bound (U.quiet_at hreg M.choose_spec D.le)
  exact fun _ _ _ e X Y _ i g => L _ _ _ e X Y _ i (D.pin.low.le.trans g)

theorem TwinGuard.lower (P : PosCopy s' b F f) (A : d ∈ F) (B : b ∈ F) (Z : f b = b)
    (K : u ∈ F) (J : j ∈ F) (g : b ≤ u) (G : u < j) (H : u ≤ f u)
    (I : ∀ z ∈ F, z < j → z ≤ u) (W : ∀ z ∈ F, z ≤ l)
    (V : ∀ z ∈ F, f z < j) (e : E n x y) (m : On F n x y) :
    E n (restoreThrough u f ∘ x) (restoreThrough u f ∘ y) := by
  rcases lt_or_ge (y n) j with h|h
  · have T (i) (g : i ≤ n) : y i < j := g.eq_or_lt.elim
      (fun t => (congrArg y t).trans_lt h) (fun t => (e.shape.right _ _ t le_rfl).trans h)
    exact e.congr (fun _ g => (show restoreThrough u f _ = _ from
      if_pos (I _ (m _ g).1 ((e.shape.le _ g).trans_lt (T _ g)))).symm)
      (fun _ g => (show restoreThrough u f _ = _ from if_pos (I _ (m _ g).2 (T _ g))).symm)
  have Y := W _ (m _ le_rfl).2
  by_cases T : ∃ i < n, j ≤ y i
  · obtain ⟨i,s,v⟩ := T
    by_cases M : Marked (Response n x y E E) (y n) d d ∧ Marked (Response n x y E E) (y n) b b
    · exact D.lower_marked hreg U e m P Y s v M.1 M.2 K H G
    exact D.exception_copy hreg U e m P A B Z K H g Y ((V _ (m _ le_rfl).2).le.trans D.le)
      s v (G.trans_le v) M
  push Not at T
  exact lower_flat e m P K J g G H (D.flat hreg U) D.pin.reach (D.reach.lower h Y)
    h (V _ (m _ le_rfl).2) I T

#print axioms PinStamp.local_stamp
#print axioms no_local_stamp
#print axioms TwinGuard.lower

end LogicUnity.CrossRepo.JointPinsClosure

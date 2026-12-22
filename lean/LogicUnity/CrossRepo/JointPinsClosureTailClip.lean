import LogicUnity.CrossRepo.JointPinsClosureTailCross

/-!
# Two successive restorations for arbitrary positive copies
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

variable (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
variable (M : AnyMotion (botElem hreg) d b)
include hreg U D M

theorem GuardTail.clip (R : Reach b l) (V : l ≤ t)
    (P : PosCopy s' d F f) (A : d ∈ F) (B : b ∈ F) (X : f d = d) (Y : f b = b)
    (L : ∀ z ∈ F, z ≤ l) (W : ∀ z ∈ F, f z ≤ l) :
    PosCopy s' b F (restoreThrough b f) := by
  have O := restore_order P.mono B Y.ge
  refine ⟨O,fun _ _ h => if_pos h.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z b with h|h
    · exact (show restoreThrough b f z = z from if_pos h).trans_lt
        (h.trans_lt (Y.symm.trans_lt (P.bound _ B)))
    exact (restored_above Y h.le).trans_lt (P.bound _ m)
  intro n x y e r
  rcases le_or_gt (y n) b with h|h
  · have J (i) (g : i ≤ n) : y i ≤ b := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough b f _ = _ from
      if_pos ((e.shape.le _ g).trans (J _ g))).symm)
      (fun _ g => (show restoreThrough b f _ = _ from if_pos (J _ g)).symm)
  have v := (r _ le_rfl).2
  have T := Y.symm.trans_lt (P.mono _ B _ v h)
  have J := R.lower T.le (W _ v)
  by_cases N : ∃ i < n, b ≤ y i
  · obtain ⟨i,s,Z⟩ := N
    exact D.clip_row hreg U M e r P A B X Y s Z J ((W _ v).trans V)
  push Not at N
  exact restore_lower (FiniteLayer.base _) e r h N (R.lower h.le (L _ v)) J T O
    (P.keep _ _ _ e r) B Y.ge P.mono

theorem GuardTail.rebase (T : IsGreatest {z | Reach b z} l) (V : l ≤ t)
    (P : PosCopy s' r F f) (A : d ∈ F) (B : b ∈ F) (Y : f b = b)
    (K : b ⋖ k) (J : k ∈ F) (L : ∀ z ∈ F, z ≤ l) :
    ∃ g, PosCopy s' b F g ∧ ∀ z, b ≤ z → g z = f z := by
  have R : Reach b l := T.1
  have W (z) (m : z ∈ F) : f z ≤ l := by
    rcases lt_or_ge z b with h|h
    · exact ((P.mono _ m _ B h).trans_eq Y).le.trans (reach_le R)
    have X : Reach (f b) (f z) := P.keep _ _ _ (R.lower h (L _ m)) (fun _ _ => ⟨B,m⟩)
    exact T.2 (Y ▸ X)
  have H := QuietObstruction.direct hreg U (M.choose_spec.trim K) ((L _ J).trans V)
  have Q := H.map P A B J
  rw [Y] at Q
  have fd := U.limit.floor Q ((W _ J).trans_lt (V.trans_lt U.base.bound)) (i:=0)
    (by decide) D.low.le D.bound
  have X : f d = d := (fd.eq_or_lt.resolve_right fun a => D.no_cross hreg U Q a
    ((P.mono _ A _ B D.low).trans_eq Y) (reach_refl _)).symm
  have E := U.limit.clip hreg U.lt.le U.base.bound P (fun _ m => (L _ m).trans V)
    (fun _ m => (W _ m).trans V) (fun _ m => (fixed_above P.mono A X m).mpr)
    (X.ge.trans (P.bound _ A).le)
  have Z (z) (a : d ≤ z) : resetAt d f z = f z := if_neg a.not_gt
  have b' := (Z _ D.low.le).trans Y
  have W' (z) (m : z ∈ F) : resetAt d f z ≤ l := by
    rcases lt_or_ge z d with h|h
    · exact (show resetAt d f z = z from if_pos h).le.trans (L _ m)
    exact (Z _ h).le.trans (W _ m)
  exact ⟨_,D.clip hreg U M R V E A B ((Z _ le_rfl).trans X) b' L W',
    fun _ a => (restored_above b' a).trans (Z _ (D.low.le.trans a))⟩

#print axioms GuardTail.clip
#print axioms GuardTail.rebase

end LogicUnity.CrossRepo.JointPinsClosure

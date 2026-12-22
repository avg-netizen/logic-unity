import LogicUnity.CrossRepo.DotJointPinsReachLimitSingletonComplete

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitMultiSource
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitWindow DotJointPinsReachLimitPlainTail DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitSingletonComplete
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v p : Ω}

theorem source_rows_from_multiple_origins (U : QuietObstruction q d t δ)
    (B : j ≤ t) (E : EarlierSourceTests (o) d j t δ)
    (P : ∀ a < j, AnyMotion (o) d a → ReachCofinal a a → (∃ b b', b ≠ b' ∧ PinnedFrom d b a ∧ PinnedFrom d b' a) →
      SourceRow (o) d a t δ) :
    ∀ a < j, ¬Step a → ChainActive (o) d a → SourceRow (o) d a t δ := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro L N M
    rcases M with rfl|M
    · exact SourceRow.base U
    by_cases Q : ReachCofinal a a
    · by_cases I : IncomingPin d a
      · by_cases V : ∃ b b', b ≠ b' ∧ PinnedFrom d b a ∧ PinnedFrom d b' a
        · exact P _ L M Q (by exact V)
        obtain ⟨b,Pin⟩ := I
        have D : OneOrigin d b a :=
          ⟨Pin,fun c T => by_contra fun H => V ⟨c,b,H,T,Pin⟩⟩
        have E' : EarlierSourceTests (o) d a t δ := fun _ g => E _ (g.trans L)
        have R : SourceRowsBefore (o) d a t δ := by
          intro w W A X
          exact ih _ W (W.trans L) (no_step_of_reach X W) (.inr A)
        exact singleton_cofinal_source_row hreg D Q U M (L.le.trans B) E' R
      have T := plain_tail_without_unique_sources hreg U (L.le.trans B) M Q I
        (fun _ h => E _ (h.trans L))
      have R : SourceRowsBefore (o) d a t δ := by
        intro w W A X
        exact ih _ W (W.trans L) (no_step_of_reach X W) (.inr A)
      exact source_row_from_plain_tail hreg U T R M
    have da := M.choose_spec.1
    obtain ⟨r,H,A⟩ := reach_parent_of_gap hreg
      ((U.limit.reach hreg U.lt.le).2.lower da.le (L.le.trans B)) da Q
    obtain ⟨l,T⟩ := E _ L N _ (ChainActive.before hreg (.inr M) A.reach H) A
    exact T.row


#print axioms source_rows_from_multiple_origins
end LogicUnity.CrossRepo.DotJointPinsReachLimitMultiSource

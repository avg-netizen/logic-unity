import LogicUnity.CrossRepo.DotRankNCTLimit

namespace LogicUnity.CrossRepo.DotRankNCTSound

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.DotRankNCTSuccessor
open LogicUnity.CrossRepo.RoadRankC
open LogicUnity.CrossRepo.DotRankTransientMoveJump DotRankTransientMoveSound
open LogicUnity.CrossRepo.DotRankNCTLimit
open U3

private abbrev Rk := Ordinal.{0}

/-- The entire N/C/T move law: the literal moved rows have the same
tail interface as the diagonal iterate at the original term rank. -/
theorem nct_sound_aux : ∀ (α : Rk) (n : ℕ) (x : U3),
    Top x → t3 x = α → steps3 x = n → (nctOp x (iter (t3 x))).Sound := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x H A N
      by_cases Z : steps3 x = 0
      · cases H with
        | nil => exact nct_nil_sound
        | @child i k I K =>
          by_cases E : k = U3.nil
          · subst k
            have l : t3 i < α := by rw [← A,t3_leaf]; exact lt_add_one _
            exact nct_succ_sound (ihα (t3 i) l (steps3 i) i I rfl rfl)
          · have L : Lim3 (.child i k) := ⟨E,Z⟩
            have H' := Top.child I K
            obtain ⟨F,_⟩ := (E3_facts (.child i k)).1 H'.ok L
            refine nct_limit_sound H' L (fun m => ?_)
            exact ihα _ (A ▸ F (m+1)) _ _ (top_E3 (m+1) H') rfl rfl
      · have Lt : steps3 (M3 x) < n := by
          have D := (steps3_M3 x).1 H.ok Z
          omega
        have E := t3_M3 H Z
        have Child := ihn _ Lt _ (top_M3 H) (E.trans A) rfl
        exact transient_sound_back H Z (E ▸ Child)

theorem nct_sound {x : U3} (H : Top x) : (nctOp x (iter (t3 x))).Sound :=
  nct_sound_aux (t3 x) (steps3 x) x H rfl rfl

#print axioms nct_sound
end LogicUnity.CrossRepo.DotRankNCTSound

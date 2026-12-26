-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightPureAgreement; 63 of 81 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightPureCof
import LogicUnity.CrossRepo.RnAllRowCore313

/-! # DotWilkenHeightPureAgreement

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeightPure:
`second_pure_iff`, `native_pure`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeightPure

open Classical Ordinal Alexander313.Carlson OriginalProblems.Patterns

open DotAnswerCoreWall

set_option pp.fullNames true

variable {r s : BinaryRow} {a b : O}

private theorem pull_zero (h : Pull 1 r s 0 b (fun _ _ => True)) : b = 0 := by
  by_contra hb
  obtain ⟨f,_,_,hy,_⟩ := h ∅ {0}
    (by simp) (by simpa using (bot_lt_iff_ne_bot.mpr hb : (0:O) < b)) (closed_one _)
  exact (not_lt_of_ge zero_le (hy 0 (Finset.mem_singleton_self _)))

private theorem no_property (p : O → O → Prop) :
    Pull 1 r s a b p → Pull 1 r s a b (fun _ _ => True) := by
  intro h X Y x y c
  obtain ⟨f,c,xy,bf,_⟩ := h X Y x y c
  exact ⟨f,c,xy,bf,fun _ _ => trivial⟩

theorem second_pure_iff :
    SecondCondition r s a b ↔ a ≤ b ∧ Up 1 r s a b ∧
      Pull 1 r s a b (fun y z => r y b → r z a) := by
  constructor
  · rintro ⟨ab,l,u⟩
    have p := (pull_one_linked ab).2 l
    refine ⟨ab,?_,p⟩
    by_cases ha : 0 < a
    · exact cofinal_to_up u ab ha
    · have az : a = 0 := le_antisymm (not_lt.mp ha) zero_le
      subst a
      have bz := pull_zero (no_property _ p)
      subst b
      intro _ _ _ _ _ _ _ h
      exact h
  · rintro ⟨ab,u,p⟩
    refine ⟨ab,(pull_one_linked ab).1 p,?_⟩
    by_cases ha : 0 < a
    · exact up_to_cofinal ab ha u
    · have az : a = 0 := le_antisymm (not_lt.mp ha) zero_le
      subst a
      have bz := pull_zero (no_property _ p)
      subst b
      intro _ _ _ _ _ h
      exact h

theorem carlson_pure (a b : O) :
    (rel1 1 a b ↔ R1 a b) ∧ (rel2 1 a b ↔ R2 a b) := by
  revert a
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    have e₁ (x y : O) (_ : x < b) (hy : y < b) := (ih y hy x).1
    have e₂ (x y : O) (_ : x < b) (hy : y < b) := (ih y hy x).2
    have first (x : O) : rel1 1 x b ↔ R1 x b := by
      rw [rel1_spec, R1_iff_firstCondition]
      exact and_congr_right fun xb => (pull_congr xb e₁ e₂).trans (pull_one_first xb)
    intro a
    refine ⟨first a, ?_⟩
    rw [rel2_spec, R2_iff_secondCondition, second_pure_iff]
    apply and_congr_right
    intro ab
    refine and_congr (up_congr ab e₁ e₂) ((pull_congr ab e₁ e₂).trans ?_)
    apply pull_side_congr
    intro y z _ _ _
    refine (first y).imp ?_
    rcases ab.lt_or_eq with lt|rfl
    · exact (ih a lt z).1
    · exact first z

theorem native_pure {rows : Rows} {A : ℕ → Prop} (h : presents A false rows)
    (h1 : A 1) (h2 : A 2) (ab : a < coreBound) (bb : b < coreBound) :
    (rel1 1 a b ↔ rows 1 a b) ∧ (rel2 1 a b ↔ rows 2 a b) := by
  let agr := RnAllRowCore313.all_row_coreAgreement h h1 h2
  exact ⟨(carlson_pure a b).1.trans (agr 1 (by decide) a b ab bb).symm,
    (carlson_pure a b).2.trans (agr 2 (by decide) a b ab bb).symm⟩

end LogicUnity.CrossRepo.DotWilkenHeightPure

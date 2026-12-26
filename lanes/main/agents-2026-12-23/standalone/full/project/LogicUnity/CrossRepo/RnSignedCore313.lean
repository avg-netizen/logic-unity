-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSignedCore313; 67 of 91 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Alexander313.Wilken.PureRelationsFiniteExtensionCriterion
import LogicUnity.CrossRepo.RnFiniteReturn313

/-! # RnSignedCore313

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCoreConverse313:
`agreement`, `clauses`, `signed_comparison`, `wilken_comparison`.
-/

namespace LogicUnity.CrossRepo.RnCoreConverse313

open Alexander313.Carlson

open Alexander313.Wilken

open OriginalProblems.Patterns (Rows presents pattern valueIs)

variable {a b : O}

theorem second_clause (hb : b < coreBound) (h : Earlier b) (a : O) :
    SecondCondition PureRelations.R1 PureRelations.R2 a b ↔ SecondCondition R1 R2 a b := by
  unfold SecondCondition
  apply and_congr_right
  intro ab
  have u := fun (x y : O) (l : y < b) => (h x y l).1
  have v := fun (x y : O) (l : y < b) => (h x y l).2
  have ea (x) : PureRelations.R1 x a ↔ R1 x a := by
    rcases ab.lt_or_eq with l|rfl
    · exact u x a l
    · exact first_column hb h x
  exact and_congr
    (linkedCondition_congr_below ab u v (fun x _ => first_column hb h x) (fun x _ => ea x))
    (cofinalCondition_congr_below ab u v)

theorem second_column (hb : b < coreBound) (h : Earlier b) (a : O) :
    PureRelations.R2 a b ↔ R2 a b := by
  constructor
  · intro r
    exact (R2_iff_secondCondition a b).mpr
      ((second_clause hb h a).mp (RnSignedCovering313.second r))
  · intro r
    apply PureRelations.R2_of_finiteExtensionReflection a b (R2_le r)
    intro F hF
    obtain ⟨f,l,fix,e,back⟩ := finite_return hb r F hF
    refine ⟨f,l,fix,e.signed h hF (fun x hx => (l x hx).trans_le (R2_le r)),?_⟩
    intro G hG m
    obtain ⟨g,t,w,j⟩ := back G hG m
    exact ⟨g,t,w,j.signed h (fun x hx => (hG x hx).trans_le (R2_le r)) t⟩

theorem agreement : Earlier coreBound := by
  suffices cols : ∀ b : O, b < coreBound → ∀ a : O,
      (PureRelations.R1 a b ↔ R1 a b) ∧ (PureRelations.R2 a b ↔ R2 a b) from
    fun a b l => cols b l a
  intro b
  apply Ordinal.lt_wf.induction b
  intro b ih hb a
  have h : Earlier b := fun x y l => ih y l (l.trans hb) x
  exact ⟨first_column hb h a,second_column hb h a⟩

theorem earlier (hb : b < coreBound) : Earlier b :=
  fun x y l => agreement x y (l.trans hb)

/-- Both converse implications in the exact language of the original reduction. -/
theorem coreConverse {R : Rows} (hp : presents (· ≤ 2) false R) :
    RnSignedCovering313.CoreConverse R := by
  intro a b hb
  rw [(RnWilken313.agree hp).1,(RnWilken313.agree hp).2]
  have h := earlier hb
  refine ⟨fun ab l => (agreement a b hb).1.mpr ((R1_iff_firstCondition a b).mpr ⟨ab,?_⟩),
    fun s => (agreement a b hb).2.mpr ((R2_iff_secondCondition a b).mpr ((second_clause hb h a).mp s))⟩
  exact (firstCondition_congr_below ab (fun x y l => (h x y l).1)
    (fun x y l => (h x y l).2)).mp l

theorem clauses {R : Rows} (hp : presents (· ≤ 2) false R) (hb : b < coreBound) (a : O) :
    (R 1 a b ↔ a ≤ b ∧ FirstCondition (R 1) (R 2) a b) ∧
    (R 2 a b ↔ SecondCondition (R 1) (R 2) a b) := by
  have s := RnSignedCovering313.forward hp a b
  have t := coreConverse hp a b hb
  exact ⟨⟨s.1,fun u => t.1 u.1 u.2⟩,⟨s.2,t.2⟩⟩

/-- All original valid order-two codes, with unmarked least maxima and
a single total computable comparison. The signature stops at row two. -/
theorem signed_comparison {R : Rows} (hp : presents (· ≤ 2) false R) :
    (∀ c, pattern 2 c → valueIs R 2 c (RnCarlson313.value c)) ∧
    Computable RnCarlson313.test ∧ ∀ c d, RnCarlson313.test (c,d) = true ↔
      RnCarlson313.value c ≤ RnCarlson313.value d :=
  RnSignedCovering313.signed_comparison hp (coreConverse hp)

theorem wilken_comparison :
    (∀ c, pattern 2 c → valueIs RnWilken313.rows 2 c (RnCarlson313.value c)) ∧
    Computable RnCarlson313.test ∧ ∀ c d, RnCarlson313.test (c,d) = true ↔
      RnCarlson313.value c ≤ RnCarlson313.value d :=
  signed_comparison RnWilken313.presents_rows

end LogicUnity.CrossRepo.RnCoreConverse313

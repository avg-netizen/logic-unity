-- Origin: logic-lineages, module Proofs.N61.OrderTwoSourceBridge; 108 of 135 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.HighRowConservativity
import Proofs.N61.Minima
import Proofs.N61.TerminalCuts

/-! # OrderTwoSourceBridge

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`orderTwo_value_actual`, `orderTwo_value_eq_any`, `ii3_two_of_restricted`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

theorem cofinal_row_covers_below {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {k n c : ℕ} (hK : A k) (hPrev : A (k+1)) (hNK : n ≤ k+1)
    (hAllowed : ∀ j ≤ n, A j) (hPat : pattern n c) {a : Ord} (h0 : 0 < a)
    (hC : ∀ p < a, ∃ x < a, p < x ∧ R (k+1) x a) :
    ∃ f : Fin (size c) → Ord, covers R n c f ∧ ∀ i, f i < a := by
  let S : Set Ord := {p | p < a ∧ R (k+1) p a}
  have hN : Nonempty S := by
    obtain ⟨x,hx,_,hX⟩ := hC 0 h0
    exact ⟨⟨x,hx,hX⟩⟩
  have hNext (p : S) : ∃ q : S, p.val < q.val := by
    obtain ⟨q,hq,hpq,hR⟩ := hC p.val p.2.1
    exact ⟨⟨q,hq,hR⟩,hpq⟩
  let F : ℕ → S := fun i =>
    i.rec (Classical.choice hN) (fun _ p => (hNext p).choose)
  have hF : StrictMono (fun i : ℕ => (F i).val) :=
    strictMono_nat_of_lt_succ (fun n => (hNext (F n)).choose_spec)
  let f : Fin (size c) → Ord := fun i => (F i.val).val
  refine ⟨f,⟨fun i j h => hF h,fun j hj i l h => ?_⟩,fun i => (F i.val).2.1⟩
  have hIL := pattern_index_le hPat i.isLt l.isLt j hj h
  have hLess : f i ≤ f l := hF.monotone hIL
  have hSmall : R k (f l) a :=
    presented_row_down hR hK hPrev (Nat.le_succ _) (F l.val).2.2
  have hHere : R (k+1) (f i) (f l) :=
    row_respects_previous hR hK hPrev hLess (F i.val).2.2 hSmall
  exact presented_row_down hR (hAllowed j hj) hPrev (hj.trans hNK) hHere

noncomputable def valueHorizon (n : ℕ) : Ord :=
  ⨆ c : {c : ℕ | pattern n c}, Order.succ (canonicalValue n c.val)

theorem value_lt_horizon {n c : ℕ} (h : pattern n c) : canonicalValue n c < valueHorizon n :=
  (Order.lt_succ _).trans_le (Ordinal.le_iSup _ (⟨c,h⟩ : {c : ℕ | pattern n c}))

theorem actual_valueHorizon_two_source {j : ℕ} (hj : 3 ≤ j) {a b : Ord}
    (hab : a < b) (h : canon (fun _ => True) false j a b) : valueHorizon 2 ≤ a := by
  let R := canon (fun _ => True) false
  have hR : presents (fun _ => True) false R := presents_canon _ _
  have h0 := (strict_row_source_isLimit hR (Nat.zero_lt_of_lt hj) trivial hab h).bot_lt
  have hP := higher_source_incoming_rowTwo hR trivial trivial hj trivial hab h
  apply Ordinal.iSup_le
  intro c
  obtain ⟨f,hF,hB⟩ := cofinal_row_covers_below hR (k := 1) trivial trivial le_rfl
    (fun _ _ => trivial) c.2 h0 hP
  let i : Fin (size c.val) := ⟨size c.val-1,by have E := c.2.1; omega⟩
  have hG : IsGreatest (Set.range f) (f i) := by
    refine ⟨⟨i,rfl⟩,?_⟩
    rintro x ⟨l,rfl⟩
    apply hF.1.monotone
    change l.val ≤ size c.val-1
    have hL := l.isLt
    omega
  have hV := (canonicalValue_spec c.2).2 ⟨f,hF,hG⟩
  exact Order.succ_le_iff.mpr (hV.trans_lt (hB i))

theorem orderTwo_horizon_agreement {j : ℕ} (hj : j ≤ 2) {a b : Ord} (hb : b ≤ Order.succ (valueHorizon 2)) :
    canon (fun _ => True) false j a b ↔ canon (· ≤ 2) false j a b :=
  lower_rows_conservative_through (presents_canon _ _) (presents_canon _ _)
    (fun _ _ => trivial) (valueHorizon 2) (fun j hj _ _ _ hlt h =>
      actual_valueHorizon_two_source (Nat.succ_le_of_lt hj) hlt h) b hb j hj a

theorem orderTwo_value_actual {c : ℕ} (hc : pattern 2 c) :
    valueIs (canon (· ≤ 2) false) 2 c (canonicalValue 2 c) := by
  let R := canon (fun _ => True) false
  let S := canon (· ≤ 2) false
  have hV := canonicalValue_spec hc
  have hH := value_lt_horizon hc
  obtain ⟨f,hF,hMax⟩ := hV.1
  have hfS : covers S 2 c f := by
    refine ⟨hF.1,fun k hk i j h => ?_⟩
    have hv : f j ≤ Order.succ (valueHorizon 2) :=
      (hMax.2 ⟨j,rfl⟩).trans (hH.le.trans (Order.le_succ _))
    exact (orderTwo_horizon_agreement hk hv).mp (hF.2 k hk i j h)
  refine ⟨⟨f,hfS,hMax⟩,fun β hβ => ?_⟩
  by_contra! hl
  obtain ⟨g,hG,hM⟩ := hβ
  have hgR : covers R 2 c g := by
    refine ⟨hG.1,fun k hk i j h => ?_⟩
    have hJ : g j ≤ Order.succ (valueHorizon 2) :=
      (hM.2 ⟨j,rfl⟩).trans (hl.le.trans (hH.le.trans (Order.le_succ _)))
    exact (orderTwo_horizon_agreement hk hJ).mpr (hG.2 k hk i j h)
  exact hl.not_ge (hV.2 ⟨g,hgR,hM⟩)

theorem orderTwo_value_eq_any {R : Rows} (hR : presents (· ≤ 2) false R)
    {c : ℕ} (hc : pattern 2 c) {a : Ord} (ha : valueIs R 2 c a) : a=canonicalValue 2 c := by
  have eq {f : Fin (size c) → Ord} : covers R 2 c f ↔ covers (canon (· ≤ 2) false) 2 c f := by
    refine and_congr_right (fun _ => ?_)
    constructor <;> intro h k hk i j hp
    · exact (presents_unique hR (presents_canon _ _) _ _ (Or.inr hk) _).mp (h k hk i j hp)
    · exact (presents_unique hR (presents_canon _ _) _ _ (Or.inr hk) _).mpr (h k hk i j hp)
  have hA : valueIs (canon (· ≤ 2) false) 2 c a := by
    obtain ⟨f,hF,hMax⟩ := ha.1
    refine ⟨⟨f,eq.mp hF,hMax⟩,?_⟩
    rintro β ⟨g,hg,hM⟩
    exact ha.2 ⟨g,eq.mpr hg,hM⟩
  have hQ := orderTwo_value_actual hc
  exact le_antisymm (hA.2 hQ.1) (hQ.2 hA.1)

/-- The exact endpoint consumed by a formalization of the published pure
order-two comparator and the separate unmarked-maxima calibration. -/
theorem ii3_two_of_restricted {R : Rows} (hR : presents (· ≤ 2) false R)
    (e : ℕ → Ord) (he : ∀ c, pattern 2 c → valueIs R 2 c (e c))
    (cmp : ℕ × ℕ → Bool) (hc : Computable cmp)
    (hcmp : ∀ c d, pattern 2 c → pattern 2 d → (cmp (c,d)=true ↔ e c ≤ e d))
    {θ : Ord} (hCal : Nonempty ((e '' {c | pattern 2 c}) ≃o Set.Iio θ)) :
    ii3 2 (Or.inl rfl) θ := by
  refine ⟨canon (fun _ => True) false,canonicalValue 2,presents_canon _ _,
    fun _ h => canonicalValue_spec h,⟨cmp,hc,?_⟩,?_⟩
  · intro c d hp hq
    rw [← orderTwo_value_eq_any hR hp (he c hp),← orderTwo_value_eq_any hR hq (he d hq)]
    exact hcmp c d hp hq
  · have heq : e '' {c | pattern 2 c}=canonicalValue 2 '' {c | pattern 2 c} := by
      ext x
      constructor <;> rintro ⟨c,h,He⟩
      · exact ⟨c,h,(orderTwo_value_eq_any hR h (he c h)).symm.trans He⟩
      · exact ⟨c,h,(orderTwo_value_eq_any hR h (he c h)).trans He⟩
    exact heq ▸ hCal

end Proofs.N61

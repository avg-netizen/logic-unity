-- Origin: logic-lineages, module Proofs.Dec8.IV6UnboundedClosure; 48 of 91 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveSuccessor

/-! # IV6UnboundedClosure

3 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`OneBlockClosed`, `oneBlockClosed_iff_unbounded`, `oneBlock_failure_exact_cut`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27

def OneBlockClosed (R : Rows) (a : Ord) : Prop :=
  ∀ (p : Matrix) (k n : ℕ) (v : ℕ → Ord),
    p.inScope (k+n) → (∀ i<n, v i<a) →
    wholeSigma R (· ≤ 1) true p [k] v → sigma R (· ≤ 1) true a p [k] v

theorem oneBlockClosed_iff_unbounded {R : Rows} (hR : presents (· ≤ 1) true R) (a : Ord) :
    OneBlockClosed R a ↔ ∀ b≥a, R 1 a b := by
  constructor
  · intro ha b hab
    refine (hR.2 1 Nat.one_pos le_rfl a b).mpr ⟨hab,?_⟩
    intro ks hks n p hp v hv
    refine ⟨one_block_up hab p ks hks v,?_⟩
    rcases ks with (_|⟨k,(_|⟨j,js⟩)⟩)
    · exact id
    · rintro ⟨w,_,hW⟩
      exact ha p k n v (by simpa using hp) hv ⟨w,hW⟩
    · simp at hks
  · intro ha p k n v hp hv h
    obtain ⟨w,hW⟩ := h
    let b := max a (⨆ i, w i + 1)
    have hab : a≤b := le_max_left ..
    have hB : sigma R (· ≤ 1) true b p [k] v :=
      ⟨w,fun i => (Ordinal.lt_iSup_add_one w i).trans_le (le_max_right ..),hW⟩
    exact ((hR.2 1 Nat.one_pos le_rfl a b).mp (ha b hab)).2 [k] (by simp) n p
      (by simpa using hp) v hv |>.mpr hB

/-- Every non-unbounded row-one source has a last target. The first
failure is its successor, so it cannot first appear at a limit. -/
theorem oneBlock_failure_exact_cut {R : Rows} (hR : presents (· ≤ 1) true R)
    {a : Ord} (ha : ¬ OneBlockClosed R a) :
    ∃ c≥a, ∀ b≥a, R 1 a b ↔ b≤c := by
  have hFail : ∃ b≥a, ¬ R 1 a b := by
    by_contra! H
    exact ha ((oneBlockClosed_iff_unbounded hR a).mpr H)
  let S := { b : Ord | a≤b ∧ ¬ R 1 a b }
  obtain ⟨b,hb,hmin⟩ := wellFounded_lt.has_min S hFail
  have hAB : a<b := lt_of_le_of_ne hb.1 (fun E => hb.2 (E ▸ row_reflexive hR Nat.one_pos le_rfl a))
  have hGood (d : Ord) (hd : a≤d) (hdb : d<b) : R 1 a d := by
    by_contra h
    exact hmin d ⟨hd,h⟩ hdb
  have hL : ¬ (∀ p<b, ∃ d<b, p<d) :=
    fun h => hb.2 (rowOne_right_at_limit hR le_rfl hAB h hGood)
  push Not at hL
  obtain ⟨c,hcb,hC⟩ := hL
  have hAC := hC a hAB
  refine ⟨c,hAC,fun d had => ⟨?_,fun hdc => hGood d had (hdc.trans_lt hcb)⟩⟩
  intro hd
  by_contra! hcd
  have hbd : b≤d := le_of_not_gt (fun hdb => hcd.not_ge (hC d hdb))
  exact hb.2 (rowOne_between hR le_rfl hb.1 hbd hd)

end Proofs.Dec8

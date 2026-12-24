import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapPlain
open LogicUnity.CrossRepo.PlainMeas LogicUnity.CrossRepo.MainCoitPart.Gap Ordinal Cardinal
#check @disagree_at_plus
#check @two_at_plus
#check @cof_lt
#check @plusL_eps
#check @wf_cut
#check @long_plus
#check @cut_exact
#print axioms Ev.sep
#print axioms exists_rnk
#print axioms exists_ord
#print axioms exists_diag
#print axioms ev_hr
#print axioms good_step
#print axioms good_ae
#print axioms split_ae
#print axioms exists_len
#print axioms node_fun
#print axioms small_col
#print axioms small_of
#print axioms exists_lim'
#print axioms gap_two
#print axioms gap_level
#print axioms gap_cof
#print axioms long_plus
#print axioms wf_cut
#print axioms gap_exact
#print axioms cut_exact
#print axioms disagree_at_plus
#print axioms disagree_from_plus
#print axioms two_at_plus
#print axioms cof_lt
#print axioms plusL_eps
/-- So the condition in `agree_exact` cannot be left out here, not even for V' with well-founded iterates. -/
example {V : Set ZFSet} {κ : Ordinal} (h : NormalAll V κ) (c : (plusL V κ).cof = ℵ₀) : ¬ ∀ V' d, plusL V κ ≤ d → SmallAt V' κ d → plusL V' κ ≤ d := by
  intro no
  obtain ⟨V', y, k, l⟩ := disagree_at_plus h c
  exact absurd (no V' _ le_rfl k.small) (not_le.mpr l)
/-- With μ = κ⁺ there is no small level of length ≥ μ at all. -/
example {V V' : Set ZFSet} {κ d : Ordinal} (e : plusL V κ = (Order.succ κ.card).ord) (l : plusL V κ ≤ d) (s : SmallAt V' κ d) : False :=
  absurd (Cardinal.ord_le.mp (e ▸ l)) (not_le.mpr (Order.lt_succ_iff.mpr s.card))

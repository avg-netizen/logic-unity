import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlain
open LogicUnity.CrossRepo.PlainMeas LogicUnity.CrossRepo.MainCoitPart.Bnd Ordinal Cardinal
#check @disagree_below
#check @same_length_below
#check @same_length
#check @agree_exact
#check @agree_own_plus
#check @disagree_remaining
#check @plusL_le
#check @lt_plusL
#print axioms nx_col
#print axioms exists_onto
#print axioms small_plus
#print axioms normal_plus
#print axioms exists_list
#print axioms below_plus
#print axioms two_below
#print axioms same_plus
#print axioms agree_iff
#print axioms agree_all
#print axioms disagree_gap
#print axioms plusL_eq
#print axioms plusL_le
#print axioms lt_plusL
#print axioms same_length
#print axioms disagree_below
#print axioms same_length_below
#print axioms agree_exact
#print axioms disagree_remaining
#print axioms agree_own_plus
/-- With d ≥ κ⁺ nothing is needed on L[V']: the earlier theorem is a special case. -/
example {V V' : Set ZFSet} {κ d : Ordinal} (h : NormalAll V κ) (l : (Order.succ κ.card).ord ≤ d) (h' : NormalFor V' κ d) : ∀ y ∈ L V' d, y ∈ L V d → (y ∈ V' ↔ y ∈ V) :=
  (agree_exact h ((plusL_le V κ).trans l) h').mpr ((plusL_le V' κ).trans l)

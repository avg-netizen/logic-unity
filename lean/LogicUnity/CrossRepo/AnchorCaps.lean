import LogicUnity.CrossRepo.CapCeiling

/-! Exact bounded caps with prescribed images of originally unbounded sources. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
universe u
private abbrev O := Ordinal.{0}
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {R : Rows}

/-- A minimal positive valuation realizes every selected exact cap even if
minimality compares only valuations agreeing on all originally unbounded
sources. Their images need not themselves have unbounded reach. -/
theorem exact_of_fixed_unbounded (hR : presents (·≤1) true R)
    {f g : ι→O} (S : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (tv : ∀ i∈S,(t i).Valid f)
    (caps : ∀ i∈S,RowOneExactCap R (f i) ((t i).val f))
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (minimal : ∀ k : ι→O, StrictMono k → (∀ i,(ω:O)^k i=k i) →
      (∀ i∈S,R 1 (k i) ((t i).val k)) →
      (∀ i,f i∈unboundedRowOne R → k i=g i) → ¬ k<g) :
    ∀ i∈S,RowOneExactCap R (g i) ((t i).val g) := by
  intro i si
  let c := (t i).val g
  have cap := caps i si
  have valid (j : ι) (js : j∈S) := EpsTerm.transfer_valid fm gm fe ge _ (tv j js)
  have ac : g i≤c := presented_row_le hR le_rfl (pos i si)
  refine ⟨ac,fun y iy=>⟨?_,fun yc=>rowOne_between hR le_rfl iy yc (pos i si)⟩⟩
  intro hit
  by_contra! cy
  obtain ⟨double,closed⟩ := EpsTerm.terminal_profile_transport_anywhere hR (t i) i
    fm gm fe ge (tv i si) (valid i si) cap
  have reach := rowOne_between hR le_rfl (ac.trans (Order.le_succ _)) (Order.succ_le_of_lt cy) hit
  have nested (j : ι) (js : j∈S) (ij : g i≤g j) (jc : g j≤c) : (t j).val g≤c :=
    moved_caps_nested hR fm fe gm ge (tv i si) (tv j js) cap (caps j js)
      (gm.le_iff_le.mp ij) jc
  obtain ⟨k,km,ke,kp,left,right,mid⟩ :=
    lower_interval_of_marker_closed hR S t gm ge (ge i) (epsilon_pos (ge i))
      double closed reach valid nested pos
  have fixed (j : ι) (unb : f j∈unboundedRowOne R) : k j=g j := by
    rcases lt_or_ge (g j) (g i) with before|after
    · exact left j before
    apply right
    -- Any such source inside the original interval would extend the cap.
    apply (EpsTerm.lt_transport fm gm fe ge (tv i si)
      (show (EpsTerm.eps j).Valid f from trivial) (valid i si)
      (show (EpsTerm.eps j).Valid g from trivial)).mp
    by_contra! under
    have ij := fm.monotone (gm.le_iff_le.mp after)
    have next := under.trans (Order.le_succ _)
    have past := rowOne_transitive hR le_rfl ((cap.2 _ ij).mpr under) (unb _ next)
    exact (Order.lt_succ _).not_ge ((cap.2 _ (ij.trans next)).mp past)
  apply minimal k km ke kp fixed
  refine ⟨?_,fun le=>(mid i le_rfl ac).2.not_ge (le i)⟩
  intro j
  rcases lt_or_ge (g j) (g i) with before|after
  · exact (left j before).le
  rcases lt_or_ge c (g j) with past|inside
  · exact (right j past).le
  · exact (mid j after inside).2.le.trans after

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.exact_of_fixed_unbounded

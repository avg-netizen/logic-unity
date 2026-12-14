import LogicUnity.CrossRepo.RnExtentGap
import LogicUnity.TrackA.BridgeLevel1
import LogicUnity.TrackA.TowerE
import R1Calculator.ArithmeticLaws

/-!
# The epsilon-limit of the level-one extent calibration

The principal-sum calibration is not continuous at every limit:
already P(omega) = omega + 1. Here a specific law is proved at epsilon_0.
Every normal-notation sequence cofinal in epsilon_0 has principal sums
cofinal there, including the actual PhiW forest-expansion subsequence.

Consequently an R_2 image containing a strict row-2 edge has a strict jump
above these extents, under the explicit first-pair target bound. With the
additional low-realization supplier of RnExtentGap, no finite positive
diagram has that supremum as its least top. This excludes the extra demand
of extent-cofinality at this unit limit, not the order-only TP-ord reading.
-/

namespace LogicUnity.CrossRepo.RnExtentContinuity

open OriginalProblems.Patterns Ordinal R1Calculator
open R1Calculator.OrderedForest
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap

/-- Principal sums preserve the strict epsilon_0 bound. -/
theorem principalSum_lt_epsilon {a : ONote} (ha : ONote.NF a)
    (hlt : a.repr < ε₀) : (principalSum a).repr < ε₀ := by
  have h := principalSum_lt_principal_bound ha
    (d := ε₀) (by simpa only [omega0_opow_epsilon] using hlt)
  simpa only [omega0_opow_epsilon] using h

/-- **Specific continuity at epsilon_0.** No continuity assertion at other
limits is used or concluded. -/
theorem iSup_principalSum_eq_epsilon (a : ℕ → ONote) (ha : ∀ n, ONote.NF (a n))
    (hlt : ∀ n, (a n).repr < ε₀) (hlim : (⨆ n, (a n).repr) = ε₀) :
    (⨆ n, (principalSum (a n)).repr) = ε₀ := by
  apply le_antisymm
  · exact Ordinal.iSup_le (fun n => (principalSum_lt_epsilon (ha n) (hlt n)).le)
  · rw [← hlim]
    exact Ordinal.iSup_le (fun n =>
      (repr_le_principalSum (ha n)).trans (Ordinal.le_iSup _ n))

/-- Ordered concatenation of the existing R1Calculator forest syntax. -/
def appendForest : Forest → Forest → Forest
  | .nil, H => H
  | .cons c r, H => .cons c (appendForest r H)

theorem appendForest_weight (G H : Forest) :
    (appendForest G H).weight.repr = G.weight.repr + H.weight.repr := by
  induction G with
  | nil => simp [appendForest, Forest.weight, ONote.repr]
  | cons c r _ ihr =>
      simp only [appendForest, Forest.weight_cons_repr, ihr, add_assoc]

/-- Change only the list convention: Qi's forest syntax uses snoc; the
existing R1Calculator syntax uses cons. -/
def toUp : F → Forest
  | .nil => .nil
  | .snoc i k => appendForest (toUp i) (.cons (toUp k) .nil)

theorem toUp_weight : ∀ t : F, (toUp t).weight.repr = t.o
  | .nil => rfl
  | .snoc i k => by
      rw [toUp, appendForest_weight, Forest.weight_cons_repr,
        toUp_weight i, toUp_weight k]
      simp [F.o, Forest.weight, ONote.repr]

/-- The exact level-one minimum above cut zero, from bridge_level1. -/
noncomputable def forestExtent (t : F) : Ord :=
  (principalSum (toUp t).weight).repr

theorem forestExtent_eq_greedy (t : F) :
    forestExtent t =
      Forest.extent (toUp t) 0 (fun i => ((toUp t).label 0 i).repr) := by
  have h := Forest.greedy_extent_eq (toUp t) (σ := 0) ONote.NF.zero
  simpa [forestExtent, ONote.repr] using h.symm

theorem rank_le_forestExtent (t : F) : t.o ≤ forestExtent t := by
  rw [← toUp_weight t]
  exact repr_le_principalSum (Forest.weight_nf _)

theorem forestExtent_lt_epsilon {t : F} (ht : t.o < ε₀) :
    forestExtent t < ε₀ := by
  apply principalSum_lt_epsilon (Forest.weight_nf _)
  simpa only [toUp_weight] using ht

/-- The same dyadic subsequence as TowerE.iSup_PhiW_fund, read through the
level-one least-extent calibration, is cofinal in epsilon_0. -/
theorem iSup_forestExtent_PhiW_fund :
    (⨆ m, forestExtent (PhiW (2 ^ (m + 1) - 1))) = ε₀ := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => (forestExtent_lt_epsilon (PhiW_lt_eps _)).le
  · rw [← iSup_PhiW_fund]
    exact Ordinal.iSup_le fun m =>
      (rank_le_forestExtent _).trans (Ordinal.le_iSup _ m)

theorem epsilon_lt_pairTarget :
    (ε₀ : Ord) < ε₀ * (ω + 1) := by
  have h := (mul_lt_mul_iff_right₀ (veblen_pos (o := 1) (a := 0))).2
    (one_lt_omega0.trans (lt_add_one ω))
  simpa only [mul_one] using h

/-- **Strict unit jump.** A positive target diagram containing a strict
row-2 edge cannot have its least top equal to the supremum of the unchanged
level-one forest extents, assuming Wilken's first-pair target bound. -/
theorem strict_unit_extent_jump {rows : Rows} {P : Pat2}
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1))) (hP : ∃ f, Cov rows P f)
    {i j d : Fin P.n} (hij : i < j) (hrel : P.rel 2 i j) (hjd : j ≤ d) :
    (⨆ m, forestExtent (PhiW (2 ^ (m + 1) - 1))) < leastVal rows P d := by
  rw [iSup_forestExtent_PhiW_fund]
  exact epsilon_lt_pairTarget.trans_le (pairTarget_le_leastVal hT hP hij hrel hjd)

/-- With the second semantic supplier, even choosing a target without a
strict row-2 edge cannot preserve this particular epsilon_0 cofinality.
Both supplier assumptions remain visible; this is not a no-go for TP-ord. -/
theorem no_epsilon_extent_limit {rows : Rows} {P : Pat2}
    (hord2 : ∀ a b, rows 2 a b → a ≤ b)
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1)))
    (hlow : LowWithoutSecond rows ε₀) (hP : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠ ⨆ m, forestExtent (PhiW (2 ^ (m + 1) - 1)) :=
  no_extent_at_gap_sup hord2 hT hlow hP d hd epsilon_lt_pairTarget
    (fun m => forestExtent (PhiW (2 ^ (m + 1) - 1))) iSup_forestExtent_PhiW_fund

end LogicUnity.CrossRepo.RnExtentContinuity

#print axioms LogicUnity.CrossRepo.RnExtentContinuity.iSup_principalSum_eq_epsilon
#print axioms LogicUnity.CrossRepo.RnExtentContinuity.forestExtent_eq_greedy
#print axioms LogicUnity.CrossRepo.RnExtentContinuity.iSup_forestExtent_PhiW_fund
#print axioms LogicUnity.CrossRepo.RnExtentContinuity.strict_unit_extent_jump
#print axioms LogicUnity.CrossRepo.RnExtentContinuity.no_epsilon_extent_limit

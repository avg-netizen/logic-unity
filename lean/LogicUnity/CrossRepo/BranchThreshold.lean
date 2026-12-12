import LogicUnity.CrossRepo.BranchControl
import LogicUnity.CrossRepo.BranchRank
import LogicUnity.CrossRepo.LongPartner
import LogicUnity.CrossRepo.HowardThreshold
import LogicUnity.Lanes.AstraA3.Range
import LogicUnity.Lanes.AstraA3.TwoMarkers

/-! Exact branching thresholds for the long partner and doubled partner.
The terminal segment is the entire rank range of local pending copies. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA6
open scoped Ordinal
private abbrev O := Ordinal.{0}
private noncomputable abbrev S := smallVeblenOrdinal
private abbrev Q := canon (· ≤ 1) true
variable {p : Pat} {α β L : O} {R : Rows}

theorem local_terminal_iff (a : O) :
    (∃ t : Roots, HasRankRaw t.rows a) ↔ a < smallVeblenOrdinal := by
  rw [local_raw_range,candidate_eq_smallVeblenOrdinal]

/-- Rank S itself is an attainable cofinal limit with zero budget.
The finite allowance need not grow through this first limit. -/
theorem local_boundary :
    BranchBudget smallVeblenOrdinal copyWithChild 0 ∧
    BranchFrontier copyWithChild smallVeblenOrdinal ∧
    ¬∃ t : Roots, HasRankRaw t.rows smallVeblenOrdinal := by
  have e : (ω:O)^S=S := by rw [S,←towerMinimum_one]; exact (towerMinimum_least 1).1.1
  have q : HasRankRaw copyWithChild S := by rw [S,←candidate_eq_smallVeblenOrdinal]; exact raw_Qprime
  exact ⟨branchBudget_iff.mpr ⟨_,q,by simp⟩,
    branchFrontier_of_rank q (epsilon_is_limit e) le_rfl,
    fun h=>(lt_irrefl S) ((local_terminal_iff _).mp h)⟩

private theorem fixed_mul (e : (ω:O)^L=L) : ω*L=L := by
  calc ω*L=(ω : O)^1*ω^L := by rw [opow_one,e]
       _ = (ω : O)^(1+L) := (opow_add ω 1 L).symm
       _ = L := by rw [one_add_of_omega0_le (omega_lt_of_epsilon e).le,e]

private theorem cut_below (hl : IsSuccLimit L) (fix : S+ω*L=L) (bl : β<L) :
    S+ω*(β+1)<L :=
  ((add_lt_add_iff_left S).mpr
    (mul_lt_mul_of_pos_left (hl.add_one_lt bl) omega0_pos)).trans_eq fix

private theorem threshold (hr : HasRankRaw p α) (hl : IsSuccLimit L)
    (fix : S+ω*L=L) :
    BranchFrontier p L ↔ ¬ ∃ β<L, BranchBudget S p β := by
  rw [branchFrontier_iff hr hl]
  constructor
  · rintro le ⟨b,bl,h⟩
    obtain ⟨a,ha,lt⟩ := h.bound
    exact (lt.trans (cut_below hl fix bl)).not_ge (le.trans_eq (hasRankRaw_unique hr ha))
  · intro no
    apply le_of_not_gt
    intro small
    apply no
    refine ⟨α,small,branchBudget_iff.mpr ⟨_,hr,?_⟩⟩
    exact (lt_add_one α).trans_le ((le_mul_of_one_le_left zero_le one_lt_omega0.le).trans le_add_self)

private theorem fixed_cut (e : (ω:O)^L=L) (sl : S<L) : S+ω*L=L := by
  rw [fixed_mul e]
  exact (show IsPrincipal (·+·) L from e ▸ isPrincipal_add_omega0_opow _).add_eq_right_of_le sl le_rfl

/-- For every long-partner index, the existence of a reflection diagram
with base at most the raw rank is exactly failure of every smaller budget. -/
theorem long_partner_branching (hR : presents (· ≤ 1) true R) (k : ℕ)
    (hr : HasRankRaw p α) :
    ((∃ a≤α, ∃ b, LongPartner R k a b) ↔ BranchFrontier p (longMinimum (k+1))) ∧
    (BranchFrontier p (longMinimum (k+1)) ↔
      ¬ ∃ β<longMinimum (k+1), BranchBudget smallVeblenOrdinal p β) := by
  have T := longMinimum_least hR k
  have e := ((longPartner_iff hR k).mp T.1).1
  have hl := epsilon_is_limit e
  refine ⟨?_,threshold hr hl (fixed_cut e (longMinimum_bounds k).1)⟩
  rw [branchFrontier_iff hr hl]
  exact ⟨fun ⟨_,le,h⟩=>(T.2 h).trans le, fun le=>⟨_,le,T.1⟩⟩

theorem howard_branching (hR : presents (· ≤ 1) true R) (hr : HasRankRaw p α) :
    ((∃ a≤α, R 1 a (ε_ (a+1))) ↔ BranchFrontier p howardThreshold) ∧
    (BranchFrontier p howardThreshold ↔
      ¬ ∃ β<howardThreshold, BranchBudget smallVeblenOrdinal p β) := by
  have T := howard_least hR (Nat.zero_le _) le_rfl
  have e := level_epsilon _ (show howardThreshold∈level Q 1 from towerMinimum_sup_least.1)
  have hl := epsilon_is_limit e
  have B := longMinimum_bounds 0
  refine ⟨?_,threshold hr hl (fixed_cut e (B.1.trans (B.2.1.trans B.2.2.1)))⟩
  rw [branchFrontier_iff hr hl]
  exact ⟨fun ⟨_,le,h⟩=>(T.2 h).trans le,fun le=>⟨_,le,T.1⟩⟩

private theorem bo_cut :
    IsSuccLimit (S * ω ^ (4:O)) ∧ S + ω * (S * ω ^ (4:O)) = S * ω ^ (4:O) := by
  have e : (ω:O)^S=S := by rw [S,←towerMinimum_one]; exact (towerMinimum_least 1).1.1
  have E : (ω:O)^(4:O) = ω^(3:O)*ω := by
    rw [show (4 : O) = ((4 : ℕ) : O) by norm_cast,
      show (3 : O) = ((3 : ℕ) : O) by norm_cast, opow_natCast, opow_natCast]
    rfl
  have lim : IsSuccLimit ((ω:O)^(4:O)) :=
    E.symm ▸ isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0
  refine ⟨isSuccLimit_mul_right (epsilon_pos e) lim,?_⟩
  rw [← mul_assoc,fixed_mul e]
  calc S+S*ω^(4:O) = S*1+S*ω^(4:O) := by rw [mul_one]
       _ = S*ω^(4:O) := by rw [← mul_add,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]

theorem bo_no_small_budget :
    ¬ ∃ β<smallVeblenOrdinal * ω ^ (4:O), BranchBudget smallVeblenOrdinal Named.bo β := by
  rintro ⟨b,bl,h⟩
  obtain ⟨_,hr,lt⟩ := h.bound
  exact (lt.trans (cut_below bo_cut.1 bo_cut.2 bl)).not_ge (bo_rank_lower_smallVeblen_omega4 hr)

/-- A ranked BO has a literal E fan at its entire previously known lower
bound, and the finite-allowance obstruction at every earlier block. -/
theorem bo_branch_fans (hr : HasRankRaw Named.bo α) :
    BranchFrontier Named.bo (smallVeblenOrdinal * ω ^ (4:O)) ∧
    ∀ β<smallVeblenOrdinal * ω ^ (4:O),
      ∃ (t : Pat) (q : ℕ → Pat), BranchReach Named.bo t ∧
        HasRankRaw t (smallVeblenOrdinal + ω * (β + 1)) ∧ Raw.case t = .limit ∧
        (∀ m, E t (m + 1) = some (q m)) ∧
        (∀ m, BranchBudget smallVeblenOrdinal (q m) β) ∧
        ∀ n N : ℕ, ∃ m ≥ N, ¬ BranchRun smallVeblenOrdinal (q m) β n :=
  ⟨branchFrontier_of_rank hr bo_cut.1 (bo_rank_lower_smallVeblen_omega4 hr),
    fun _ bl=>branchBudget_obstruction hr
      ((cut_below bo_cut.1 bo_cut.2 bl).le.trans (bo_rank_lower_smallVeblen_omega4 hr))⟩

/-- Reaching a long partner is exactly failure of all smaller tail labels.
In particular, even the whole inverse system of one critical index cannot
supply a decreasing label on those sites. -/
theorem long_partner_control (hR : presents (· ≤ 1) true R) (k : ℕ)
    (hr : HasRankRaw p α) :
    ((∃ a≤α, ∃ b, LongPartner R k a b) ↔
      ¬ ∃ c : Pat → O, (∀ t, c t < longMinimum (k+1)) ∧ FanDrop S p c) ∧
    ((∃ a≤α, ∃ b, LongPartner R k a b) →
      ∀ c : Pat → Seed.Literal.IndexLimit, ¬ FanDrop S p c) := by
  have e := ((longPartner_iff hR k).mp (longMinimum_least hR k).1).1
  have hl := epsilon_is_limit e
  have fix := fixed_cut e (longMinimum_bounds k).1
  have eq := (long_partner_branching hR k hr).1.trans (branchFrontier_iff hr hl)
  rw [eq, fanDrop_iff hr hl fix, not_lt]
  exact ⟨Iff.rfl,no_criticalIndex_drop hr hl fix (omega_lt_of_epsilon e)⟩

/-- This tests any labeling of the branching recursion, including labels
computed solely from the active suffix. BO rank existence is a hypothesis. -/
theorem bo_no_fan_drop (hr : HasRankRaw Named.bo α) :
    (¬ ∃ c : Pat → O, (∀ t, c t < S * ω ^ (4:O)) ∧ FanDrop S Named.bo c) ∧
    ∀ c : Pat → Seed.Literal.IndexLimit, ¬ FanDrop S Named.bo c := by
  have ge := bo_rank_lower_smallVeblen_omega4 hr
  have e : (ω:O)^S=S := by rw [S,←towerMinimum_one]; exact (towerMinimum_least 1).1.1
  have big : ω < S * ω ^ (4:O) :=
    (omega_lt_of_epsilon e).trans_le (le_self_add.trans_eq bo_cut.2)
  rw [fanDrop_iff hr bo_cut.1 bo_cut.2]
  exact ⟨ge.not_gt,no_criticalIndex_drop hr bo_cut.1 bo_cut.2 big ge⟩

end LogicUnity.CrossRepo

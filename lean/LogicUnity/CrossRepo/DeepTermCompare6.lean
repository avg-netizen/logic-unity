import LogicUnity.CrossRepo.DeepTermCompare5Cofinal
import LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge

/-! # The call-closed fragment `InF5`, read in the transfinite Veblen codes

A-R1019's normal form `nf5c` lands in the finitary codes (order type S). Here it is pointed at
the transfinite codes of A-R1024 (order type L(1)) through the computable translation
`TransfiniteVeblenCodeFinite.ofFin`:

* `nf6 t = ofFin (nf5c t)`; `nf6_spec` (normal form, value), `cmp6_spec`, `cmp6_rank`,
  `cmp6_eq_cmp5` (the new comparator agrees with the old one on the fragment);
* closure under the term moves and limits (`move_inF6`, `lim_inF6`, inherited);
* `cofinal6`, `cofinal6_code`: notation-level cofinality, now for **transfinite** codes below
  a fragment root;
* `acc_code_of_acc_rows6`, `wo_S_of_bare_ranked6`: ranked `root (bareUnit d)` gives a
  well-founded transfinite code order on every code of value below S, with every root met
  in the call-tree induction inside the computable fragment.

The fragment is unchanged; the values stay below S (`val_lt_svo6`). Going past S is in
`DeepTermCompare6Tapes`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare6

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (TermCall leaf_call move_call lim_call roots_plain root
  root_val)
open LogicUnity.CrossRepo.DeepTermCompare4 (bareUnit sup_bareUnit le_root_val)
open LogicUnity.CrossRepo.DeepTermCompare5 (InF5 nf5c nf5c_good nf5c_val move_inF5 lim_inF5
  bareUnit_inF5 root_inF5 val_lt_svo5)

abbrev TC := LogicUnity.CrossRepo.TransfiniteVeblenCode.Code

local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval
local notation "tless" => LogicUnity.CrossRepo.TransfiniteVeblenCode.less

/-! ## 1. Normal forms in the transfinite codes -/

def InF6 (t : Term z) : Bool := InF5 t

/-- The normal form, as a transfinite Veblen code. -/
def nf6 (t : Term z) : TC := LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.ofFin (nf5c t)

/-- **Value theorem.** -/
theorem nf6_spec {t : Term z} (h : InF6 t = true) : (nf6 t).Good ∧ tev (nf6 t) = t.eval.val := by
  obtain ⟨g, e⟩ := LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.ofFin_spec _ (nf5c_good h)
  exact ⟨g, e.trans (nf5c_val h)⟩

def cmp6 (t u : Term z) : Ordering := LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp (nf6 t) (nf6 u)

/-- **Correctness of the comparison.** -/
theorem cmp6_spec {t u : Term z} (ht : InF6 t = true) (hu : InF6 u = true) :
    cmp6 t u = compare t.eval.val u.eval.val := by
  unfold cmp6
  rw [LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp_spec (nf6_spec ht).1 (nf6_spec hu).1,
    (nf6_spec ht).2, (nf6_spec hu).2]

/-- `cmp6` decides how the exact ranks of the literal patterns of fragment roots compare. -/
theorem cmp6_rank {t u : Roots} (ht : InF6 t = true) (hu : InF6 u = true) {α β : O}
    (ha : HasRankRaw t.rows α) (hb : HasRankRaw u.rows β) : cmp6 t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmp6_spec ht hu

/-- The new comparator agrees with A-R1019's. -/
theorem cmp6_eq_cmp5 {t u : Term z} (ht : InF6 t = true) (hu : InF6 u = true) :
    cmp6 t u = LogicUnity.CrossRepo.DeepTermCompare5.cmp5 t u := by
  rw [cmp6_spec ht hu, LogicUnity.CrossRepo.DeepTermCompare5.cmp5_spec ht hu]

theorem val_lt_svo6 {t : Term z} (h : InF6 t = true) :
    t.eval.val < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := val_lt_svo5 h

/-! ## 2. Closure (inherited) -/

theorem move_inF6 {s : Items} {t u : Term z} (h : Term.Move s t u) (hs : InF6 s = true)
    (ht : InF6 t = true) : InF6 u = true := (move_inF5 h hs ht).1

theorem lim_inF6 {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) (ht : InF6 t = true) (m : ℕ) :
    InF6 (f m) = true := (lim_inF5 h ht m).1

/-! ## 3. Cofinality and transfer in the transfinite codes -/

/-- Every ordinal below the value of a fragment root is dominated by a fragment root it calls. -/
theorem cofinal_val (x : Roots) (hx : InF6 x = true) {α : O} (alt : α < x.eval.val) :
    ∃ y : Roots, InF6 y = true ∧ TermCall x y ∧ α ≤ y.eval.val := by
  rcases Term.classify .nil x with rfl | ⟨i, rfl⟩ | ⟨u, hm⟩ | ⟨f, hl⟩
  · exact absurd alt (by simp [Term.eval])
  · have hi : InF6 i = true := by
      simp only [InF6, InF5, LogicUnity.CrossRepo.DeepTermCompare5.ok_node,
        Bool.and_eq_true] at hx
      exact hx.1
    refine ⟨i, hi, leaf_call i, ?_⟩
    rw [Term.node_leaf_val] at alt
    exact Order.lt_add_one_iff.mp alt
  · have hu : InF6 u = true := move_inF6 hm rfl hx
    refine ⟨u, hu, move_call hm, ?_⟩
    rw [← (hm.agree.1 roots_plain)]
    exact alt.le
  · have conv := hl.converges.1 roots_plain
    rw [← conv.2] at alt
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp alt
    exact ⟨f (m + 1), lim_inF6 hl hx (m + 1), lim_call hl m, hm.le⟩

/-- **Notation-level cofinality**, for transfinite codes. -/
theorem cofinal6 (x : Roots) (hx : InF6 x = true) (a : TC) (ha : a.Good)
    (lt : tless a (nf6 x) = true) :
    ∃ y : Roots, InF6 y = true ∧ TermCall x y ∧ tev a ≤ tev (nf6 y) := by
  have alt : tev a < x.eval.val := by
    rw [← (nf6_spec hx).2]
    exact (LogicUnity.CrossRepo.TransfiniteVeblenCode.less_spec ha (nf6_spec hx).1).1 lt
  obtain ⟨y, hy, c, le⟩ := cofinal_val x hx alt
  exact ⟨y, hy, c, by rw [(nf6_spec hy).2]; exact le⟩

/-- The same step with the executable order only. -/
theorem cofinal6_code (x : Roots) (hx : InF6 x = true) (a : TC) (ha : a.Good)
    (lt : tless a (nf6 x) = true) :
    ∃ y : Roots, InF6 y = true ∧ TermCall x y ∧ tless (nf6 y) a = false := by
  obtain ⟨y, hy, c, le⟩ := cofinal6 x hx a ha lt
  refine ⟨y, hy, c, ?_⟩
  cases e : tless (nf6 y) a with
  | false => rfl
  | true =>
    exact absurd ((LogicUnity.CrossRepo.TransfiniteVeblenCode.less_spec (nf6_spec hy).1 ha).1 e)
      (not_lt.2 le)

/-- The executable order on transfinite normal forms. -/
def CodeLT6 (a b : TC) : Prop := a.Good ∧ b.Good ∧ tless a b = true

theorem acc_of_le6 {a b : TC} (ha : a.Good) (hb : b.Good) (le : tev a ≤ tev b)
    (h : Acc CodeLT6 b) : Acc CodeLT6 a := by
  rcases le.lt_or_eq with lt | eq
  · exact h.inv ⟨ha, hb, (LogicUnity.CrossRepo.TransfiniteVeblenCode.less_spec ha hb).2 lt⟩
  · rwa [(LogicUnity.CrossRepo.TransfiniteVeblenCode.eq_spec ha hb).1 eq]

theorem acc_of_le_val6 {a : TC} (ha : a.Good) {v : O}
    (P : ∀ b : TC, b.Good → tev b < v → Acc CodeLT6 b) (le : tev a ≤ v) : Acc CodeLT6 a := by
  refine .intro _ ?_
  rintro b ⟨hb, -, lt⟩
  exact P b hb (((LogicUnity.CrossRepo.TransfiniteVeblenCode.less_spec hb ha).1 lt).trans_le le)

/-- **Transfer through the computable fragment.** -/
theorem acc_code_of_acc_rows6 (x : Roots) (hx : InF6 x = true)
    (h : Acc (StepR rawStep) x.rows) : Acc CodeLT6 (nf6 x) := by
  have H := h.transGen
  suffices ∀ p, Acc (Relation.TransGen (StepR rawStep)) p →
      ∀ x : Roots, InF6 x = true → x.rows = p → Acc CodeLT6 (nf6 x) from this _ H x hx rfl
  intro p hp
  induction hp with
  | intro p _ ih =>
    intro x hx e
    refine .intro _ ?_
    rintro a ⟨ha, _, lt⟩
    obtain ⟨y, hy, call, le⟩ := cofinal6 x hx a ha lt
    exact acc_of_le6 ha (nf6_spec hy).1 le (ih y.rows (e ▸ call) y hy rfl)

theorem root_bare_inF6 (d : ℕ) : InF6 (root (bareUnit d)) = true := root_inF5 (bareUnit_inF5 d)

/-- **WO of the transfinite codes below S from ranked copy-head patterns, through the
computable fragment.** -/
theorem wo_S_of_bare_ranked6 (h : ∀ d, Acc (StepR rawStep) (root (bareUnit d)).rows)
    (a : TC) (ha : a.Good) (hS : tev a < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal) :
    Acc CodeLT6 a := by
  rw [← sup_bareUnit] at hS
  obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.mp hS
  have hx := root_bare_inF6 d
  have acc := acc_code_of_acc_rows6 _ hx (h d)
  apply acc_of_le6 ha (nf6_spec hx).1 _ acc
  rw [(nf6_spec hx).2]
  exact (hd.trans_le (le_root_val _)).le

end LogicUnity.CrossRepo.DeepTermCompare6

#print axioms LogicUnity.CrossRepo.DeepTermCompare6.nf6_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.cmp6_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.cmp6_rank
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.cmp6_eq_cmp5
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.cofinal6_code
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.acc_code_of_acc_rows6
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.wo_S_of_bare_ranked6

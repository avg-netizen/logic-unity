import LogicUnity.CrossRepo.DeepTermCompare6
import LogicUnity.CrossRepo.DeepTermCompare6Arith
import LogicUnity.CrossRepo.DeepPairsExact

/-! # Past S: the tapes of n pairs, with computable comparison cofinal in L(1)

**Semantics (§1).** Below a limit position `P`, fixing every depth `D i (ω^·)`, `i < P`, is the
same as fixing `ω^·` and every diagonal below `P` (`depths_iff_fixAll`, from A-R1024's
`D_fix_closed` and `D_le_sec`); so these points are the range of `φ(1@P) = Sec P F 1`. The least
of them lies above every `y ≤ P` below `L(1)` (`lt_first`: otherwise it would be a positive
ordinal fixed by every diagonal below itself, below `LV = L(1)`). Hence (`supE_eq_first`)
the copy-head supremum `supE P (action 0) y` is `φ(1@P)(0)`, and for **every** Items term
`i` with value below `L(1)` (`om_val`):

    (om i).val = φ(1@ω^ω^(i.val))(0).

In particular `v (n+1) = φ(1@u n)(0)` (`v_succ_eq_sec`), and `⨆ v n = ⨆ u n = L(1)`
(`iSup_v`, `iSup_u`): the tapes of n pairs are cofinal in L(1).

**Fragment (§2).** `nfT` extends `nf6`: nodes (Cantor addition `plus`), the pair `om`, and
the foreign atom `omega` over any terms it accepts; units, markers and copy heads are taken
from `InF6`. `nfT_spec`, `cmpT_spec`, `cmpT_rank`; `inF6_inT`; the tapes `oms n` and their
roots are in the fragment, with explicit codes `vC` (`nfT_oms`); `tapes_cofinal_code`: every
transfinite normal form is below the code of some tape root, by the executable `less`.

**Transfer (§3).** `wo_L1_of_tapes_ranked`: if every tape root is ranked (well-founded call
tree), the executable order on the whole notation below L(1) is well-founded. The cofinality
step is semantic (as A-R1015 at S), not through the fragment: `InT` is **not** closed under
the term calls (the move of `om i` produces a copy head with a node under it, and its limits
produce copy forests of transfinite depth). -/
namespace LogicUnity.CrossRepo.DeepTermCompare6

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (TermCall leaf_call move_call lim_call roots_plain root
  root_val)
open LogicUnity.CrossRepo.DepthHierarchy (D good_depth)
open LogicUnity.CrossRepo.DepthLimits (supE supE_least_common)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec Diag FixAll)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (F F_normal F_pos good_atom good_zero eval_atom
  eval_zero power power_spec plus plus_spec one one_spec one_ne_zero' less_spec)
open LogicUnity.CrossRepo.DeepPairs (oms v u)

local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval
local notation "tless" => LogicUnity.CrossRepo.TransfiniteVeblenCode.less
local notation "L1" => LogicUnity.CrossRepo.longMinimum 1

/-! ## 1. The next common fixed point of a limit stretch of depths -/

/-- Below a limit position, fixing every depth is fixing `ω^·` and every diagonal. -/
theorem depths_iff_fixAll {P : O} (lp : IsSuccLimit P) (z : O) :
    (∀ i < P, D i (scale 0) z = z) ↔ FixAll P F z := by
  have c := calibrates 0
  constructor
  · intro h
    refine ⟨(TransfiniteVeblenCodeBridge.D_fix_closed 0 c z
      (h 0 (pos_iff_ne_zero.2 lp.ne_bot))).1, fun q hq => ?_⟩
    exact (TransfiniteVeblenCodeBridge.D_fix_closed (q+1) c z
      (h (q+1) (lp.add_one_lt hq))).2 q (lt_add_one q)
  · rintro ⟨fz, hd⟩ i hi
    have two := TransfiniteVeblenCodeBridge.two_le_of_eps (show (ω : O) ^ z = z from fz)
    have fx := TransfiniteVeblenCodeBridge.first_fix (i+1) F_normal F_pos two
      (hd (i+1) (lp.add_one_lt hi))
    exact TransfiniteVeblenCodeBridge.fix_of_le ((good_depth i).cal c).normal
      (TransfiniteVeblenCodeBridge.D_le_sec i c) fx

theorem fixAll_iff_range {P z : O} : FixAll P F z ↔ z ∈ Set.range (Sec P F 1) := by
  rw [TransfiniteVeblenCodeSem.mem_range_sec P F_normal F_pos one_ne_zero]
  constructor
  · intro h b hb
    rw [Order.lt_one_iff.1 hb, TransfiniteVeblenCodeSem.sec_zero_coef]
    exact h
  · intro h
    have := h 0 zero_lt_one
    rwa [TransfiniteVeblenCodeSem.sec_zero_coef] at this

/-- The first common fixed point at position `P` lies above every `y ≤ P` below `L(1)`. -/
theorem lt_first {P y : O} (hyP : y ≤ P) (hy : y < L1) : y < Sec P F 1 0 := by
  by_contra! h
  have mem : FixAll P F (Sec P F 1 0) := fixAll_iff_range.2 ⟨0, rfl⟩
  have inLV : Sec P F 1 0 ∈ TransfiniteVeblenCodeSurj.LVset :=
    ⟨TransfiniteVeblenCodeSem.sec_pos P F_normal F_pos 1,
      fun q hq => mem.2 q (hq.trans_le (h.trans hyP))⟩
  have le := TransfiniteVeblenCodeSurj.LV_isLeast.2 inLV
  rw [TransfiniteVeblenCodeBridge.LV_eq_longMinimum_one] at le
  exact absurd (le.trans h) (not_le.2 hy)

/-- **The next common fixed point of the depths below a limit `P`, above `y ≤ P`.** -/
theorem least_first {P y : O} (lp : IsSuccLimit P) (hyP : y ≤ P) (hy : y < L1) :
    IsLeast {z : O | y < z ∧ ∀ i < P, D i (scale 0) z = z} (Sec P F 1 0) := by
  refine ⟨⟨lt_first hyP hy, (depths_iff_fixAll lp _).2 (fixAll_iff_range.2 ⟨0, rfl⟩)⟩, ?_⟩
  rintro z ⟨-, hz⟩
  obtain ⟨w, rfl⟩ := fixAll_iff_range.1 ((depths_iff_fixAll lp z).1 hz)
  exact (TransfiniteVeblenCodeSem.sec_normal P F_normal F_pos 1).monotone zero_le

theorem supE_eq_first {P y : O} (lp : IsSuccLimit P) (hyP : y ≤ P) (hy : y < L1) :
    supE P (action 0) y = Sec P F 1 0 :=
  (supE_least_common (calibrates 0) lp y).unique (least_first lp hyP hy)

theorem le_tower (y : O) : y ≤ ω ^ ω ^ y :=
  (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

/-- **The pair placed after any list of value below `L(1)`.** -/
theorem om_val (i : Items) (hi : i.eval.val < L1) :
    (Term.om i).eval.val = Sec (ω ^ ω ^ i.eval.val) F 1 0 := by
  have lim : IsSuccLimit ((ω : O) ^ (ω ^ i.eval.val)) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
  have e : (Term.om i).eval.val = supE (ω ^ ω ^ i.eval.val) (action 0) i.eval.val := by
    change LogicUnity.Lanes.AstraA2.Operators.it
      (LogicUnity.CrossRepo.DeepStem.deepStem (0+ω^(i.eval.val)) LogicUnity.TrackA.Delta 0)
      (ω^(0:O)) (action 0) (i.eval.val) = _
    rw [opow_zero, LogicUnity.Lanes.AstraA3.iter_one, zero_add,
      LogicUnity.CrossRepo.DeepCalibration.deepStem_limit_depth (calibrates 0) lim]
  rw [e]
  exact supE_eq_first lim (le_tower _) hi

/-! ### The tapes -/

theorem v_le_u (n : ℕ) : v n ≤ u n := le_tower _

theorem v_mono : StrictMono v := strictMono_nat_of_lt_succ DeepPairs.v_lt

/-- **One more pair: `v (n+1) = φ(1@u n)(0)`.** -/
theorem v_succ_eq_sec (n : ℕ) : v (n+1) = Sec (u n) F 1 0 := by
  have lim : IsSuccLimit (u n) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
  exact (DeepPairs.v_least n).unique (least_first lim (v_le_u n) (DeepPairsExact.v_lt_long n))

/-- **The tapes of n pairs are cofinal in `L(1)`.** -/
theorem iSup_v : ⨆ n, v n = L1 := by
  apply le_antisymm (Ordinal.iSup_le fun n => (DeepPairsExact.v_lt_long n).le)
  have vσ (n : ℕ) : v n ≤ ⨆ n, v n := Ordinal.le_iSup v n
  have lt_σ {b : O} (hb : b < ⨆ n, v n) : ∃ n, b < v n := Ordinal.lt_iSup_iff.1 hb
  have v01 : v 0 < v 1 := DeepPairs.v_lt 0
  have σpos : 0 < ⨆ n, v n := by
    rw [DeepPairs.v_zero] at v01
    exact v01.trans_le (vσ 1)
  have σlim : IsSuccLimit (⨆ n, v n) := by
    refine ⟨not_isMin_iff.2 ⟨v 0, v01.trans_le (vσ 1)⟩, fun b hb => ?_⟩
    obtain ⟨n, hn⟩ := lt_σ hb.lt
    have := (Order.succ_le_of_lt hn).trans_lt (v_mono (Nat.lt_succ_self n))
    exact hb.2 (Order.lt_succ b) (this.trans_le (vσ (n+1)))
  have fix : ∀ q < ⨆ n, v n, Diag q F (⨆ n, v n) = ⨆ n, v n := by
    intro q hq
    have dn := TransfiniteVeblenCodeSem.diag_normal q F_normal F_pos
    apply le_antisymm _ dn.strictMono.le_apply
    rw [dn.le_iff_forall_le σlim]
    intro s hs
    obtain ⟨n, hn⟩ := lt_σ hq
    obtain ⟨m, hm⟩ := lt_σ hs
    have fa : FixAll (u (max n m)) F (v (max n m + 1)) :=
      fixAll_iff_range.2 ⟨0, (v_succ_eq_sec _).symm⟩
    have qk : q < u (max n m) :=
      hn.trans_le ((v_mono.monotone (le_max_left n m)).trans (v_le_u _))
    have sk : s ≤ v (max n m + 1) :=
      (hm.trans (v_mono (Nat.lt_succ_of_le (le_max_right n m)))).le
    calc Diag q F s ≤ Diag q F (v (max n m + 1)) := dn.monotone sk
      _ = v (max n m + 1) := fa.2 q qk
      _ ≤ ⨆ n, v n := vσ _
  have le := TransfiniteVeblenCodeSurj.LV_isLeast.2 ⟨σpos, fix⟩
  rwa [TransfiniteVeblenCodeBridge.LV_eq_longMinimum_one] at le

/-- **The exact ranks of the tapes of n pairs are cofinal in `L(1)`.** -/
theorem iSup_u : ⨆ n, u n = L1 := by
  apply le_antisymm (Ordinal.iSup_le fun n => (DeepPairsExact.u_lt_long n).le)
  rw [← iSup_v]
  exact Ordinal.iSup_le fun n => (v_le_u n).trans (Ordinal.le_iSup u n)

/-! ## 2. Codes -/

/-- `φ(1@P)(0)`: the first common fixed point of `ω^·` and of the diagonals below position `P`. -/
def secCode (P : TC) : TC := .atom [(P, one)] .zero

theorem secCode_eval (P : TC) : tev (secCode P) = Sec (tev P) F 1 0 := by
  rw [secCode, eval_atom, eval_zero, List.map_cons, List.map_nil,
    TransfiniteVeblenCodeSem.V_cons, TransfiniteVeblenCodeSem.V_nil]
  simp only [LogicUnity.CrossRepo.TransfiniteVeblenCode.ev, one_spec.2]

theorem secCode_spec {P : TC} (hP : P.Good) :
    (secCode P).Good ∧ tev (secCode P) = Sec (tev P) F 1 0 := by
  have ev := secCode_eval P
  have fz : F (Sec (tev P) F 1 0) = Sec (tev P) F 1 0 :=
    TransfiniteVeblenCodeSem.base_fix_of_sec (tev P) F_normal F_pos zero_lt_one ⟨0, rfl⟩
  have big : (ω : O) < Sec (tev P) F 1 0 := Proofs.Dec8.omega_lt_of_epsilon fz
  refine ⟨good_atom.2 ⟨fun e he => ?_, good_zero, List.cons_ne_nil _ _, fun e he => ?_, ?_,
    fun e he => ?_, ?_⟩, ev⟩
  · rw [List.mem_singleton.1 he]; exact ⟨hP, one_spec.1⟩
  · rw [List.mem_singleton.1 he]; exact one_ne_zero'
  · simp [TransfiniteVeblenCodeSem.Dec]
  · rw [List.mem_singleton.1 he]
    change tev one < tev (secCode P)
    rw [one_spec.2, ev]
    exact one_lt_omega0.trans big
  · change tev .zero < tev (secCode P)
    rw [eval_zero, ev]
    exact TransfiniteVeblenCodeSem.sec_pos _ F_normal F_pos 1

/-- The code of the small Veblen ordinal. -/
def svoC : TC := secCode (power (power .zero))

theorem svoC_spec : svoC.Good ∧ tev svoC = LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
  obtain ⟨g1, e1⟩ := power_spec (t := .zero) good_zero
  obtain ⟨g2, e2⟩ := power_spec g1
  obtain ⟨g, e⟩ := secCode_spec g2
  refine ⟨g, ?_⟩
  rw [svoC, e, e2, e1, eval_zero, opow_zero, opow_one]
  exact LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.sec_omega_svo

/-! ### The fragment -/

/-- Normal forms: Cantor sums, pairs and the foreign atom over the fragment, `InF6` for units,
markers and copy heads. -/
def nfT : Term z → Option TC
  | .nil => some .zero
  | .node i k =>
    match nfT i, nfT k with
    | some a, some b => some (plus a (power b))
    | _, _ => none
  | .om i => (nfT i).map fun a => secCode (power (power a))
  | .omega => some svoC
  | .unit i l => if InF6 (Term.unit i l) then some (nf6 (Term.unit i l)) else none
  | .mark l b => if InF6 (Term.mark l b) then some (nf6 (Term.mark l b)) else none
  | .copy b k => if InF6 (Term.copy b k) then some (nf6 (Term.copy b k)) else none
  | .kf => none

/-- **Value theorem.** -/
theorem nfT_spec : ∀ {z} (t : Term z) {c : TC}, nfT t = some c → c.Good ∧ tev c = t.eval.val := by
  intro z t
  induction t with
  | nil =>
    intro c h
    simp only [nfT, Option.some.injEq] at h
    subst h
    exact ⟨good_zero, eval_zero⟩
  | node i k hi hk =>
    intro c h
    cases ei : nfT i with
    | none => simp [nfT, ei] at h
    | some a =>
      cases ek : nfT k with
      | none => simp [nfT, ei, ek] at h
      | some b =>
        simp only [nfT, ei, ek, Option.some.injEq] at h
        subst h
        obtain ⟨ga, va⟩ := hi ei
        obtain ⟨gb, vb⟩ := hk ek
        obtain ⟨pg, pv⟩ := power_spec gb
        obtain ⟨g, e⟩ := plus_spec a (power b) ga pg
        refine ⟨g, ?_⟩
        change _ = i.eval.val + ω ^ k.eval.val
        rw [e, pv, va, vb]
  | unit i l _ _ =>
    intro c h
    simp only [nfT] at h
    split at h
    next ok =>
      simp only [Option.some.injEq] at h
      subst h
      exact nf6_spec ok
    next => simp at h
  | mark l b _ _ =>
    intro c h
    simp only [nfT] at h
    split at h
    next ok =>
      simp only [Option.some.injEq] at h
      subst h
      exact nf6_spec ok
    next => simp at h
  | copy b k _ _ =>
    intro c h
    simp only [nfT] at h
    split at h
    next ok =>
      simp only [Option.some.injEq] at h
      subst h
      exact nf6_spec ok
    next => simp at h
  | omega =>
    intro c h
    simp only [nfT, Option.some.injEq] at h
    subst h
    exact svoC_spec
  | om i hi =>
    intro c h
    simp only [nfT, Option.map_eq_some_iff] at h
    obtain ⟨a, ea, rfl⟩ := h
    obtain ⟨ga, va⟩ := hi ea
    obtain ⟨g1, e1⟩ := power_spec ga
    obtain ⟨g2, e2⟩ := power_spec g1
    obtain ⟨g, e⟩ := secCode_spec g2
    refine ⟨g, ?_⟩
    have lt : i.eval.val < L1 := va ▸ TransfiniteVeblenCodeBridge.eval_lt_L1 a ga
    rw [e, e2, e1, va, om_val i lt]
  | kf => intro c h; simp [nfT] at h

def InT (t : Term z) : Bool := (nfT t).isSome

def nfTc (t : Term z) : TC := (nfT t).getD .zero

theorem nfTc_spec {t : Term z} (h : InT t = true) : (nfTc t).Good ∧ tev (nfTc t) = t.eval.val := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [nfTc, hc, Option.getD_some]
  exact nfT_spec t hc

def cmpT (t u : Term z) : Ordering :=
  LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp (nfTc t) (nfTc u)

/-- **Correctness of the comparison.** -/
theorem cmpT_spec {t u : Term z} (ht : InT t = true) (hu : InT u = true) :
    cmpT t u = compare t.eval.val u.eval.val := by
  unfold cmpT
  rw [LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp_spec (nfTc_spec ht).1 (nfTc_spec hu).1,
    (nfTc_spec ht).2, (nfTc_spec hu).2]

/-- `cmpT` decides how the exact ranks of the literal patterns of fragment roots compare. -/
theorem cmpT_rank {t u : Roots} (ht : InT t = true) (hu : InT u = true) {α β : O}
    (ha : HasRankRaw t.rows α) (hb : HasRankRaw u.rows β) : cmpT t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmpT_spec ht hu

theorem node_inT {i : Term z} {k : Term z.under} (hi : InT i = true) (hk : InT k = true) :
    InT (Term.node i k) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 hk
  simp [InT, nfT, ea, eb]

theorem om_inT {i : Items} (hi : InT i = true) : InT (Term.om i) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  simp [InT, nfT, ea]

/-- The fragment extends `InF6`. -/
theorem inF6_inT : ∀ {z} (t : Term z), InF6 t = true → InT t = true := by
  intro z t
  induction t with
  | nil => intro _; rfl
  | node i k hi hk =>
    intro h
    simp only [InF6, LogicUnity.CrossRepo.DeepTermCompare5.InF5,
      LogicUnity.CrossRepo.DeepTermCompare5.ok_node, Bool.and_eq_true] at h
    exact node_inT (hi h.1) (hk h.2)
  | unit i l _ _ => intro h; simp [InT, nfT, h]
  | mark l b _ _ => intro h; simp [InT, nfT, h]
  | copy b k _ _ => intro h; simp [InT, nfT, h]
  | omega => intro _; rfl
  | om i _ => intro h; simp [InF6, LogicUnity.CrossRepo.DeepTermCompare5.InF5,
    LogicUnity.CrossRepo.DeepTermCompare5.nf5] at h
  | kf => intro h; simp [InF6, LogicUnity.CrossRepo.DeepTermCompare5.InF5,
    LogicUnity.CrossRepo.DeepTermCompare5.nf5] at h

theorem root_inT {i : Items} (h : InT i = true) : InT (root i) = true :=
  node_inT rfl (node_inT rfl h)

/-- Codes of the tapes of n pairs. -/
def vC : ℕ → TC
  | 0 => .zero
  | n+1 => secCode (power (power (vC n)))

theorem nfT_oms : ∀ n, nfT (oms n) = some (vC n)
  | 0 => rfl
  | n+1 => by
    change (nfT (oms n)).map _ = _
    rw [nfT_oms n]
    rfl

theorem oms_inT (n : ℕ) : InT (oms n) = true := by simp [InT, nfT_oms]

theorem vC_spec (n : ℕ) : (vC n).Good ∧ tev (vC n) = v n :=
  nfT_spec (oms n) (nfT_oms n)

/-- **Executable cofinality in `L(1)`.** Every transfinite normal form is below the code of some
tape root, by the executable `less`. -/
theorem tapes_cofinal_code (a : TC) (ha : a.Good) :
    ∃ n, tless a (nfTc (root (oms n))) = true := by
  have lt := TransfiniteVeblenCodeBridge.eval_lt_L1 a ha
  rw [← iSup_u] at lt
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 lt
  have h := nfTc_spec (root_inT (oms_inT n))
  refine ⟨n, (less_spec ha h.1).2 ?_⟩
  rw [h.2, root_val]
  exact hn

/-! ## 3. Transfer at L(1) -/

/-- **Semantic transfer, for every root**, into the transfinite codes. -/
theorem acc_code_of_acc_rows_semT (x : Roots) (h : Acc (StepR rawStep) x.rows) :
    ∀ a : TC, a.Good → tev a < x.eval.val → Acc CodeLT6 a := by
  have H := h.transGen
  suffices ∀ p, Acc (Relation.TransGen (StepR rawStep)) p → ∀ x : Roots, x.rows = p →
      ∀ a : TC, a.Good → tev a < x.eval.val → Acc CodeLT6 a from this _ H x rfl
  intro p hp
  induction hp with
  | intro p _ ih =>
    intro x e a ha alt
    have IH : ∀ y : Roots, TermCall x y → ∀ b : TC, b.Good → tev b < y.eval.val →
        Acc CodeLT6 b := fun y call => ih y.rows (e ▸ call) y rfl
    rcases Term.classify .nil x with rfl | ⟨i, rfl⟩ | ⟨u, hm⟩ | ⟨f, hl⟩
    · exact absurd alt (by simp [Term.eval])
    · rw [Term.node_leaf_val] at alt
      exact acc_of_le_val6 ha (IH i (leaf_call i)) (Order.lt_add_one_iff.mp alt)
    · rw [hm.agree.1 roots_plain] at alt
      exact acc_of_le_val6 ha (IH u (move_call hm)) alt.le
    · have conv := hl.converges.1 roots_plain
      rw [← conv.2] at alt
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp alt
      exact acc_of_le_val6 ha (IH (f (m+1)) (lim_call hl m)) hm.le

/-- **WO of the notation for L(1) from the ranked tapes of n pairs.** -/
theorem wo_L1_of_tapes_ranked (h : ∀ n, Acc (StepR rawStep) (root (oms n)).rows)
    (a : TC) (ha : a.Good) : Acc CodeLT6 a := by
  have lt := TransfiniteVeblenCodeBridge.eval_lt_L1 a ha
  rw [← iSup_u] at lt
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 lt
  refine acc_code_of_acc_rows_semT _ (h n) a ha ?_
  rw [root_val]
  exact hn

/-- The tapes are ranked (`Term.rank`), so the route closes unconditionally. -/
theorem wo_L1 (a : TC) (ha : a.Good) : Acc CodeLT6 a :=
  wo_L1_of_tapes_ranked (fun _ => raw_calls_accessible (Term.rank _)) a ha

end LogicUnity.CrossRepo.DeepTermCompare6

#print axioms LogicUnity.CrossRepo.DeepTermCompare6.supE_eq_first
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.om_val
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.v_succ_eq_sec
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.iSup_v
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.iSup_u
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.nfT_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.cmpT_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.cmpT_rank
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.inF6_inT
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.tapes_cofinal_code
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.wo_L1_of_tapes_ranked
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.wo_L1

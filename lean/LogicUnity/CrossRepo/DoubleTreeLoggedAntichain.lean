import LogicUnity.CrossRepo.DotDoubleTreeLiveParentSync
import R1Calculator

/-!
# DOUBLETREE: Antichain for `Synchronized` on Actual `Logged` Runs at `k ≥ 2`

Advances `ROADMAP.md` Queue target `DOUBLETREE` (components 5, 8, 10), resolving the
open `k ≥ 2` question left by `2026-12-17-DoubleTreeLoggedSync.lean` (which proved WQO
of `DotDoubleTreeLiveParent.Synchronized` on actual single-anchor `Logged` runs for
`k = 1` and for all `k` under `CopyInvariantLvl`).

## Main results (all Lean-checked, zero `sorry`, zero `native_decide`, standard axioms only)

1. **Actual single-anchor `Logged` runs (`LoggedFull k`):**
   - `logged_nil`: for every `m : ℕ`, `Logged 3 m (body .nil) (loggedHist3 m) (child .nil m)`
     is an actual certified Qi `Eiter` run with exact copy history `loggedHist3 m` and
     `M = (child .nil m).length + 1 = 3 + 2 ^ m`.

2. **Binomial-tree parent and DFS-order lemmas on `loggedHist3 (n + 4)`:**
   - `histParent_loggedHist3_eq`: exact parent formula for `4 + t` (`0 < t < 2 ^ m`).
   - `dfs_lt_of_children_lt`: general DFS-preorder monotonicity lemma for `buildTree` /
     `derivedPins` — if `c₁ < c₂` are children of `r` in `{0, ..., M}`, every descendant
     of `c₁` precedes every descendant of `c₂` in `derivedPins`.

3. **Explicit `k ≥ 2` antichain inside `LoggedFull k`:**
   - For every `k ≥ 2` and `n : ℕ`, `antiLogged k hk n : LoggedFull k` is an actual
     single-anchor `Logged` run on `child .nil (n + 4)` (exact raw rank `2 ^ (n + 4)`),
     with `Fin k` level tags `1` on the sparse binomial-tree markers
     `xPin i = 4 + 2^i` (`i < n + 4`), `bPin i = 4 + 2^i + 2^(i+1)` (`i < n + 3`),
     `cPin 0 = 11`, and `cPin (n + 1) = 4 + 7 * 2^(n+1)`, and `0` elsewhere.
   - `antiLogged_weakSynchronized_eq`: even **without** `DerivedR2` (requiring only
     DFS `StrictMono`, `DerivedR1`, `DerivedLvl`, and `RawPositive`),
     `WeakSynchronized (antiLogged k hk n₁).toFull (antiLogged k hk n₂).toFull → n₁ = n₂`.
   - `antiLogged_synchronized_eq` & `loggedFull_synchronized_not_wqo`: for every `k ≥ 2`,
     `¬ WellQuasiOrdered (fun P Q : LoggedFull k => Synchronized P.toFull Q.toFull)`.
   - `antiLogged_not_copyInvariant`: every `antiLogged k hk n` fails `CopyInvariantLvl`,
     confirming that `CopyInvariantLvl` in `DoubleTreeLoggedSync` is sharp for `k ≥ 2`.

4. **Exact raw ranks & `< ε₀` `R1Calculator` checks (`by decide`):**
   - `antiLogged_rank`: `HasRankRaw (antiLogged k hk n).tape ((2 ^ (n + 4) : ℕ) : Ordinal.{0})`.
   - `r1calc_antichain_checks`: `R1Calculator.endpoint` and `intervalCheck` verified by
     `decide` on `16`, `32`, and `64` (`2^4, 2^5, 2^6`).
-/

namespace LogicUnity.CrossRepo.DoubleTreeLoggedAntichain

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw Proofs.N61
open DoubleTreeQiDiagrams DoubleTreeQiDerivedWQO RankLowerBounds
open DotDoubleTreeHistoryRank DotDoubleTreeLiveParent
open RnRespectingForestWQO
open scoped Ordinal

/-! ### 1. Actual `Logged` Runs `LoggedFull k` and `loggedHist3` -/

/-- A `DotDoubleTreeLiveParent.Full k` diagram whose `CopyHistory` is witnessed by an
actual single-anchor `DotDoubleTreeHistoryRank.Logged` `Eiter` run with exact `M = tape.length + 1`. -/
structure LoggedFull (k : ℕ) extends Full k where
  anchor : ℕ
  steps : ℕ
  initTape : Pat
  logged : Logged anchor steps initTape diagram.hist tape
  exact_M : diagram.M = tape.length + 1

/-- Weaker synchronized cover dropping `DerivedR2` (keeps DFS `StrictMono`, `DerivedR1`,
`DerivedLvl`, and `RawPositive` synchronization). -/
noncomputable def WeakSynchronized {k : ℕ} (P Q : Full k) : Prop :=
  ∃ f : Fin (P.diagram.M + 1) → Fin (Q.diagram.M + 1),
    StrictMono f ∧
    (∀ i j : Fin (P.diagram.M + 1),
      DerivedR1 P.diagram.hist P.diagram.M P.diagram.lvl i.val j.val →
      DerivedR1 Q.diagram.hist Q.diagram.M Q.diagram.lvl (f i).val (f j).val) ∧
    (∀ i : Fin (P.diagram.M + 1),
      DerivedLvl P.diagram.hist P.diagram.M P.diagram.lvl i.val =
      DerivedLvl Q.diagram.hist Q.diagram.M Q.diagram.lvl (f i).val) ∧
    ∃ g : ℕ → ℕ, RawPositive P.tape Q.tape g ∧
      ∀ i (h : i < (TapeParents P.tape).length),
        (rawImage f ⟨i + 3, P.row_bound i h⟩).val = g i + 3

theorem synchronized_implies_weak {k : ℕ} {P Q : Full k} (h : Synchronized P Q) :
    WeakSynchronized P Q := by
  obtain ⟨f, ⟨hf_mono, hf_r1, _, hf_lvl⟩, g, hg_pos, hg_sync⟩ := h
  exact ⟨f, hf_mono, hf_r1, hf_lvl, g, hg_pos, hg_sync⟩

/-- Canonical doubling copy history of anchor `a`, initial width `w > 0`, and `m` steps
(newest step at the head). -/
def loggedHist (a w : ℕ) (hw : 0 < w) : ℕ → CopyHistory
  | 0 => []
  | m + 1 =>
    ⟨a, a + 2 ^ m * w, by have : 0 < 2 ^ m := Nat.two_pow_pos m; nlinarith⟩ ::
      loggedHist a w hw m

/-- Width-1 doubling history at anchor `3`. -/
def loggedHist3 : ℕ → CopyHistory
  | 0 => []
  | m + 1 => ⟨3, 3 + 2 ^ m, by have := Nat.two_pow_pos m; omega⟩ :: loggedHist3 m

private theorem loggedHist3_eq_loggedHist (m : ℕ) :
    loggedHist3 m = loggedHist 3 1 (by omega) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [loggedHist3, loggedHist, ih, Nat.mul_one]

private theorem loggedHist_append_base (a w : ℕ) (hw : 0 < w) (m : ℕ) :
    loggedHist a (2 * w) (by omega) m ++ [⟨a, a + w, by omega⟩] =
      loggedHist a w hw (m + 1) := by
  induction m with
  | zero => simp [loggedHist]
  | succ m ih =>
    simp only [loggedHist, List.cons_append]
    congr 1
    · congr 1
      have : 2 ^ m * (2 * w) = 2 ^ (m + 1) * w := by rw [pow_succ]; ring
      rw [this]

private theorem logged_hist_eq {a m : ℕ} {P₀ R : Pat} {h : CopyHistory}
    (t : Logged a m P₀ h R) (hp2 : 2 ≤ P₀.length) (ha1 : 1 ≤ a) (ha2 : a ≤ P₀.length) :
    h = loggedHist a (P₀.length + 1 - a) (by omega) m := by
  induction t with
  | zero P => rfl
  | @cons m P Q R h' lt hstep tail ih =>
    have hlenQ := estep_length hp2 ha1 ha2 hstep
    have hh' := ih (by omega) (by omega)
    have hwQ : Q.length + 1 - a = 2 * (P.length + 1 - a) := by omega
    rw [hh']
    have hsub : loggedHist a (Q.length + 1 - a) (by omega) m =
        loggedHist a (2 * (P.length + 1 - a)) (by omega) m := by
      congr 1
    rw [hsub]
    have hstep_eq : (⟨a, P.length + 1, lt⟩ : CopyStep) =
        ⟨a, a + (P.length + 1 - a), by omega⟩ := by
      congr 1; omega
    rw [hstep_eq]
    exact loggedHist_append_base a (P.length + 1 - a) (by omega) m

/-- For every `m : ℕ`, `child .nil m` is an actual single-anchor `Logged` run from `body .nil`
with anchor `3` and exact copy history `loggedHist3 m`. -/
theorem logged_nil (m : ℕ) : Logged 3 m (body .nil) (loggedHist3 m) (child .nil m) := by
  have hcut : cut .nil = 3 := rfl
  have hblen : (body .nil).length = 3 := by rw [body_len, hcut]
  obtain ⟨h, U, _, T, _, _⟩ :=
    Logged.exists_pair (a := 3) (P := body .nil) (Q := body .nil)
      (by omega) m (RankLowerBounds.valid_pat _) (RankLowerBounds.valid_pat _) rfl (by omega)
  have hU : U = child .nil m :=
    Option.some.inj (T.run.symm.trans (by rw [← hcut, ← root_Eiter]; exact root_E .nil m))
  subst hU
  have hh : h = loggedHist3 m := by
    have := logged_hist_eq T (by omega) (by omega) (by omega)
    rw [loggedHist3_eq_loggedHist]
    simpa [hblen] using this
  rwa [← hh]

private theorem child_nil_length (m : ℕ) : (child .nil m).length = 2 + 2 ^ m := by
  have h := child_len .nil m
  simp [cut, size] at h
  generalize 2 ^ m = x at h ⊢
  omega

private theorem tapeParents_child_nil_length (m : ℕ) :
    (TapeParents (child .nil m)).length = 2 ^ m := by
  simp only [TapeParents, List.length_map, List.length_drop, child_nil_length]
  exact Nat.add_sub_cancel_left 2 (2 ^ m)

/-! ### 2. Exact `histParent` and `CopyAnc` on `loggedHist3 m` -/

private theorem histParent_loggedHist3_le_four (m p : ℕ) (hp : p ≤ 4) :
    histParent (loggedHist3 m) p = none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [loggedHist3, histParent, CopyStep.parent]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hcond : ¬ (3 + 2 ^ m < p ∧ p ≤ 2 * (3 + 2 ^ m) - 3) := by omega
    rw [if_neg hcond]
    exact ih

private theorem histParent_loggedHist3_window (m j t : ℕ) (hj : j < m)
    (hlo : 2 ^ j ≤ t) (hhi : t < 2 ^ (j + 1)) :
    histParent (loggedHist3 m) (4 + t) = some (4 + (t - 2 ^ j)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [loggedHist3, histParent, CopyStep.parent]
    by_cases hjm : j = m
    · subst hjm
      have hcond : 3 + 2 ^ j < 4 + t ∧ 4 + t ≤ 2 * (3 + 2 ^ j) - 3 := by
        rw [Nat.pow_succ] at hhi
        generalize 2 ^ j = x at hlo hhi ⊢
        omega
      rw [if_pos hcond]
      dsimp only
      congr 1
      rw [Nat.add_sub_cancel_left]
      exact Nat.add_sub_assoc hlo 4
    · have hjlt : j < m := by omega
      have hle : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have hcond : ¬ (3 + 2 ^ m < 4 + t ∧ 4 + t ≤ 2 * (3 + 2 ^ m) - 3) := by omega
      rw [if_neg hcond]
      exact ih hjlt

/-- Functional parent-chain induction: if `histParent h v = none` and `CopyAnc h u v`, then `u = v`. -/
private theorem copyAnc_eq_of_parent_none {h : CopyHistory} {u v : ℕ}
    (hp : histParent h v = none) (hanc : CopyAnc h u v) : u = v := by
  cases hanc.cases_tail with
  | inl heq => exact heq.symm
  | inr hstep =>
    obtain ⟨_, _, hpar⟩ := hstep
    rw [hp] at hpar
    cases hpar

/-- Functional parent-chain step: if `histParent h v = some p` and `CopyAnc h u v`,
then `u = v ∨ CopyAnc h u p`. -/
private theorem copyAnc_of_parent_some {h : CopyHistory} {u v p : ℕ}
    (hp : histParent h v = some p) (hanc : CopyAnc h u v) : u = v ∨ CopyAnc h u p := by
  cases hanc.cases_tail with
  | inl heq => exact Or.inl heq.symm
  | inr hstep =>
    obtain ⟨w, huw, hwv⟩ := hstep
    rw [hp] at hwv
    injection hwv with hwp
    subst hwp
    exact Or.inr huw

/-! ### 3. General DFS-Order Monotonicity Lemma for `buildTree` / `derivedPins` -/

private theorem nodup_flatten_idx_lt_of_block_lt :
    ∀ {L : List (List ℕ)}, L.flatten.Nodup →
      ∀ {b₁ b₂ : ℕ} (hb₁ : b₁ < L.length) (hb₂ : b₂ < L.length), b₁ < b₂ →
      ∀ {x y : ℕ}, x ∈ L[b₁] → y ∈ L[b₂] →
      ∀ {i j : ℕ} (hi : i < L.flatten.length) (hj : j < L.flatten.length),
        L.flatten[i] = x → L.flatten[j] = y → i < j
  | [], _, _, _, _, hb₂, _, _, _, _, _, _, _, _, _, _, _ => by simp at hb₂
  | a :: L', hnd, 0, b₂ + 1, _, hb₂, _, x, y, hx, hy, i, j, hi, hj, hix, hjy => by
    simp only [List.flatten_cons] at hnd hi hj hix hjy
    have hdisj := (List.nodup_append.mp hnd).2.2
    have hy' : y ∈ L'.flatten :=
      List.mem_flatten.mpr ⟨L'[b₂]'(Nat.lt_of_succ_lt_succ hb₂), List.getElem_mem _, hy⟩
    have hi_lt : i < a.length := by
      by_contra hge
      have hge' : a.length ≤ i := Nat.le_of_not_lt hge
      rw [List.getElem_append_right hge'] at hix
      have hx' : x ∈ L'.flatten := hix ▸ List.getElem_mem _
      exact hdisj x hx x hx' rfl
    have hj_ge : a.length ≤ j := by
      by_contra hlt
      have hlt' : j < a.length := Nat.lt_of_not_le hlt
      rw [List.getElem_append_left hlt'] at hjy
      have hy_a : y ∈ a := hjy ▸ List.getElem_mem _
      exact hdisj y hy_a y hy' rfl
    omega
  | a :: L', hnd, b₁ + 1, b₂ + 1, hb₁, hb₂, hlt, x, y, hx, hy, i, j, hi, hj, hix, hjy => by
    simp only [List.flatten_cons] at hnd hi hj hix hjy
    have hdisj := (List.nodup_append.mp hnd).2.2
    have hnd' := (List.nodup_append.mp hnd).2.1
    have hb₁' : b₁ < L'.length := Nat.lt_of_succ_lt_succ hb₁
    have hb₂' : b₂ < L'.length := Nat.lt_of_succ_lt_succ hb₂
    have hx' : x ∈ L'.flatten := List.mem_flatten.mpr ⟨L'[b₁], List.getElem_mem _, hx⟩
    have hy' : y ∈ L'.flatten := List.mem_flatten.mpr ⟨L'[b₂], List.getElem_mem _, hy⟩
    have hi_ge : a.length ≤ i := by
      by_contra hlt'
      rw [List.getElem_append_left (Nat.lt_of_not_le hlt')] at hix
      exact hdisj x (hix ▸ List.getElem_mem _) x hx' rfl
    have hj_ge : a.length ≤ j := by
      by_contra hlt'
      rw [List.getElem_append_left (Nat.lt_of_not_le hlt')] at hjy
      exact hdisj y (hjy ▸ List.getElem_mem _) y hy' rfl
    rw [List.getElem_append_right hi_ge] at hix
    rw [List.getElem_append_right hj_ge] at hjy
    have hi' : i - a.length < L'.flatten.length := by rw [List.length_append] at hi; omega
    have hj' : j - a.length < L'.flatten.length := by rw [List.length_append] at hj; omega
    have hsub := nodup_flatten_idx_lt_of_block_lt hnd' hb₁' hb₂' (Nat.lt_of_succ_lt_succ hlt)
      hx hy hi' hj' hix hjy
    omega

private theorem nodup_flatten_idx_lt_of_same_block :
    ∀ {L : List (List ℕ)}, L.flatten.Nodup →
      ∀ {b : ℕ} (hb : b < L.length) {x y : ℕ},
      (∀ {p q : ℕ} (hp : p < L[b].length) (hq : q < L[b].length),
        L[b][p] = x → L[b][q] = y → p < q) →
      x ∈ L[b] → y ∈ L[b] →
      ∀ {i j : ℕ} (hi : i < L.flatten.length) (hj : j < L.flatten.length),
        L.flatten[i] = x → L.flatten[j] = y → i < j
  | [], _, _, hb, _, _, _, _, _, _, _, _, _, _, _ => by simp at hb
  | a :: L', hnd, 0, _, x, y, hord, hx, hy, i, j, hi, hj, hix, hjy => by
    simp only [List.flatten_cons] at hnd hi hj hix hjy
    have hdisj := (List.nodup_append.mp hnd).2.2
    have hi_lt : i < a.length := by
      by_contra hge
      rw [List.getElem_append_right (Nat.le_of_not_lt hge)] at hix
      exact hdisj x hx x (hix ▸ List.getElem_mem _) rfl
    have hj_lt : j < a.length := by
      by_contra hge
      rw [List.getElem_append_right (Nat.le_of_not_lt hge)] at hjy
      exact hdisj y hy y (hjy ▸ List.getElem_mem _) rfl
    rw [List.getElem_append_left hi_lt] at hix
    rw [List.getElem_append_left hj_lt] at hjy
    exact hord hi_lt hj_lt hix hjy
  | a :: L', hnd, b + 1, hb, x, y, hord, hx, hy, i, j, hi, hj, hix, hjy => by
    simp only [List.flatten_cons] at hnd hi hj hix hjy
    have hdisj := (List.nodup_append.mp hnd).2.2
    have hnd' := (List.nodup_append.mp hnd).2.1
    have hb' : b < L'.length := Nat.lt_of_succ_lt_succ hb
    have hx' : x ∈ L'.flatten := List.mem_flatten.mpr ⟨L'[b], List.getElem_mem _, hx⟩
    have hy' : y ∈ L'.flatten := List.mem_flatten.mpr ⟨L'[b], List.getElem_mem _, hy⟩
    have hi_ge : a.length ≤ i := by
      by_contra hlt'
      rw [List.getElem_append_left (Nat.lt_of_not_le hlt')] at hix
      exact hdisj x (hix ▸ List.getElem_mem _) x hx' rfl
    have hj_ge : a.length ≤ j := by
      by_contra hlt'
      rw [List.getElem_append_left (Nat.lt_of_not_le hlt')] at hjy
      exact hdisj y (hjy ▸ List.getElem_mem _) y hy' rfl
    rw [List.getElem_append_right hi_ge] at hix
    rw [List.getElem_append_right hj_ge] at hjy
    have hi' : i - a.length < L'.flatten.length := by rw [List.length_append] at hi; omega
    have hj' : j - a.length < L'.flatten.length := by rw [List.length_append] at hj; omega
    have hsub := nodup_flatten_idx_lt_of_same_block hnd' hb' hord hx hy hi' hj' hix hjy
    omega

private theorem childrenOf_pairwise_lt (h : CopyHistory) (M r : ℕ) :
    (childrenOf h M r).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem pairwise_lt_idx_lt {l : List ℕ} (hpw : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hlt : l[i] < l[j]) : i < j := by
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
  · exact Nat.lt_irrefl _ hlt
  · have := List.pairwise_iff_getElem.mp hpw j i hj hi hji
    omega

/-- **General DFS-order monotonicity between sibling subtrees:**
if `r` is a root in `{0, ..., M}`, `c₁ < c₂` are children of `r` in `{0, ..., M}`,
and `x`, `y` lie in `{0, ..., M}` with `CopyAnc h c₁ x` and `CopyAnc h c₂ y`,
then `x` strictly precedes `y` in `derivedPins h M lvl`. -/
theorem dfs_lt_of_children_lt {h : CopyHistory} {M k : ℕ} {lvl : ℕ → Fin k}
    {r c₁ c₂ x y : ℕ} (hr : r ≤ M) (hr_root : histParent h r = none)
    (hc₁ : c₁ ≤ M) (hp₁ : histParent h c₁ = some r)
    (hc₂ : c₂ ≤ M) (hp₂ : histParent h c₂ = some r)
    (hc_lt : c₁ < c₂)
    (hxM : x ≤ M) (hx : CopyAnc h c₁ x)
    (hyM : y ≤ M) (hy : CopyAnc h c₂ y)
    {i j : ℕ} (hi : i < (derivedPins h M lvl).length) (hj : j < (derivedPins h M lvl).length)
    (hix : (derivedPins h M lvl)[i] = x) (hjy : (derivedPins h M lvl)[j] = y) :
    i < j := by
  have hnd_all : (derivedPins h M lvl).Nodup := derivedPins_nodup h M lvl
  have hr_mem : r ∈ rootsOf h M := mem_rootsOf_iff.mpr ⟨hr, hr_root⟩
  obtain ⟨br, hbr, hbr_eq⟩ := List.getElem_of_mem hr_mem
  have hc₁_mem : c₁ ∈ childrenOf h M r := mem_childrenOf_iff.mpr ⟨hc₁, hp₁⟩
  have hc₂_mem : c₂ ∈ childrenOf h M r := mem_childrenOf_iff.mpr ⟨hc₂, hp₂⟩
  obtain ⟨b₁, hb₁, hb₁_eq⟩ := List.getElem_of_mem hc₁_mem
  obtain ⟨b₂, hb₂, hb₂_eq⟩ := List.getElem_of_mem hc₂_mem
  have hb_lt : b₁ < b₂ :=
    pairwise_lt_idx_lt (childrenOf_pairwise_lt h M r) hb₁ hb₂ (by rw [hb₁_eq, hb₂_eq]; exact hc_lt)
  have hx_in_c₁ : x ∈ (buildTree h M lvl c₁).pins := (mem_buildTree_pins_iff hc₁).mpr ⟨hxM, hx⟩
  have hy_in_c₂ : y ∈ (buildTree h M lvl c₂).pins := (mem_buildTree_pins_iff hc₂).mpr ⟨hyM, hy⟩
  have hx_in_r : x ∈ (buildTree h M lvl r).pins :=
    (mem_buildTree_pins_iff hr).mpr ⟨hxM, Relation.ReflTransGen.head hp₁ hx⟩
  have hy_in_r : y ∈ (buildTree h M lvl r).pins :=
    (mem_buildTree_pins_iff hr).mpr ⟨hyM, Relation.ReflTransGen.head hp₂ hy⟩
  have hx_ne_r : x ≠ r := by
    have hrc₁ : r < c₁ := histParent_lt hp₁
    have hc₁x : c₁ ≤ x := copyAnc_isIncreasing h hx
    omega
  have hy_ne_r : y ≠ r := by
    have hrc₂ : r < c₂ := histParent_lt hp₂
    have hc₂y : c₂ ≤ y := copyAnc_isIncreasing h hy
    omega
  -- Unfold `derivedPins` as flatten of root trees
  set L_roots := (buildForest h M lvl).map QTree.pins
  have hL_roots_len : L_roots.length = (rootsOf h M).length := by
    simp [L_roots, buildForest]
  have hbr' : br < L_roots.length := by omega
  have hL_roots_get : L_roots[br] = (buildTree h M lvl r).pins := by
    simp [L_roots, buildForest, hbr_eq]
  have hnd_r : (buildTree h M lvl r).pins.Nodup := by
    have hmem : (buildTree h M lvl r).pins ∈ L_roots := hL_roots_get ▸ List.getElem_mem hbr'
    exact (List.nodup_flatten.mp hnd_all).1 _ hmem
  -- Order `x` before `y` inside `(buildTree h M lvl r).pins`
  have hord_r : ∀ {p q : ℕ} (hp : p < L_roots[br].length) (hq : q < L_roots[br].length),
      L_roots[br][p] = x → L_roots[br][q] = y → p < q := by
    intro p q hp hq hpx hqy
    simp only [hL_roots_get] at hp hq hpx hqy
    have hpins := buildTree_pins h M lvl r
    set L_ch := (childrenOf h M r).map (fun c => (buildTree h M lvl c).pins)
    have hnd_ch : L_ch.flatten.Nodup := by
      rw [hpins] at hnd_r
      exact (List.nodup_cons.mp hnd_r).2
    cases p with
    | zero =>
      exfalso
      have : (buildTree h M lvl r).pins[0] = r := by
        simp [hpins]
      exact hx_ne_r (hpx.symm.trans this)
    | succ p' =>
      cases q with
      | zero =>
        exfalso
        have : (buildTree h M lvl r).pins[0] = r := by
          simp [hpins]
        exact hy_ne_r (hqy.symm.trans this)
      | succ q' =>
        have hp' : p' < L_ch.flatten.length := by rw [hpins, List.length_cons] at hp; omega
        have hq' : q' < L_ch.flatten.length := by rw [hpins, List.length_cons] at hq; omega
        have hpx' : L_ch.flatten[p'] = x := by
          have : (r :: L_ch.flatten)[p' + 1]'(by rw [List.length_cons]; omega) =
              (buildTree h M lvl r).pins[p' + 1] := by
            congr 1; exact hpins.symm
          simpa using this.trans hpx
        have hqy' : L_ch.flatten[q'] = y := by
          have : (r :: L_ch.flatten)[q' + 1]'(by rw [List.length_cons]; omega) =
              (buildTree h M lvl r).pins[q' + 1] := by
            congr 1; exact hpins.symm
          simpa using this.trans hqy
        have hb₁' : b₁ < L_ch.length := by simp [L_ch, hb₁]
        have hb₂' : b₂ < L_ch.length := by simp [L_ch, hb₂]
        have hx_b₁ : x ∈ L_ch[b₁] := by simpa [L_ch, hb₁_eq] using hx_in_c₁
        have hy_b₂ : y ∈ L_ch[b₂] := by simpa [L_ch, hb₂_eq] using hy_in_c₂
        have := nodup_flatten_idx_lt_of_block_lt hnd_ch hb₁' hb₂' hb_lt hx_b₁ hy_b₂ hp' hq' hpx' hqy'
        omega
  exact nodup_flatten_idx_lt_of_same_block hnd_all hbr' hord_r
    (hL_roots_get ▸ hx_in_r) (hL_roots_get ▸ hy_in_r) hi hj hix hjy

/-! ### 4. Explicit `k ≥ 2` Antichain Inside `LoggedFull k` -/

/-- Level-1 marker positions inside the binomial tree `B_{n+4}` rooted at pin `4`. -/
def xPin (i : ℕ) : ℕ := 4 + 2 ^ i
def bPin (i : ℕ) : ℕ := 4 + 2 ^ i + 2 ^ (i + 1)
def cPin (i : ℕ) : ℕ := 4 + 2 ^ i + 2 ^ (i + 1) + 2 ^ (i + 2)

/-- Decidable predicate for the sparse level-`1` markers of `antiLogged k hk n`. -/
def isMarked (n p : ℕ) : Prop :=
  (∃ i < n + 4, p = xPin i) ∨
  (∃ i < n + 3, p = bPin i) ∨
  p = cPin 0 ∨
  p = cPin (n + 1)

/-- Computable Boolean version of `isMarked`. -/
def isMarkedBool (n p : ℕ) : Bool :=
  (List.range (n + 4)).any (fun i => p == xPin i) ||
  (List.range (n + 3)).any (fun i => p == bPin i) ||
  (p == cPin 0) ||
  (p == cPin (n + 1))

theorem isMarkedBool_eq_true_iff (n p : ℕ) : isMarkedBool n p = true ↔ isMarked n p := by
  simp [isMarkedBool, isMarked, List.any_eq_true, beq_iff_eq, or_assoc]

/-- Level tagging `ℕ → Fin k` for `antiLogged k hk n` (`k ≥ 2`). -/
def antiLvl (k : ℕ) (hk : 2 ≤ k) (n p : ℕ) : Fin k :=
  if isMarkedBool n p then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem antiLvl_val_eq_one_iff (k : ℕ) (hk : 2 ≤ k) (n p : ℕ) :
    (antiLvl k hk n p).val = 1 ↔ isMarked n p := by
  unfold antiLvl
  cases hb : isMarkedBool n p
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_iff]
    intro hm
    have := (isMarkedBool_eq_true_iff n p).mpr hm
    rw [hb] at this
    exact Bool.false_ne_true this
  · simp only [↓reduceIte, true_iff]
    exact (isMarkedBool_eq_true_iff n p).mp hb

/-- The explicit `k ≥ 2` sequence of actual single-anchor `Logged` runs (`LoggedFull k`). -/
def antiLogged (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : LoggedFull k where
  diagram := ⟨loggedHist3 (n + 4), (child .nil (n + 4)).length + 1, antiLvl k hk n⟩
  tape := child .nil (n + 4)
  live := F.rep (2 ^ (n + 4)) .nil .nil
  actual := rfl
  row_bound := by
    intro i hi
    dsimp only
    rw [tapeParents_child_nil_length] at hi
    rw [child_nil_length]
    omega
  anchor := 3
  steps := n + 4
  initTape := body .nil
  logged := logged_nil (n + 4)
  exact_M := rfl

/-! #### Parent & Ancestor Classification of Marked Pins -/

private theorem histParent_xPin (n i : ℕ) (hi : i < n + 4) :
    histParent (loggedHist3 (n + 4)) (xPin i) = some 4 := by
  have hlo : 2 ^ i ≤ 2 ^ i := le_rfl
  have hhi : 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega
  have := histParent_loggedHist3_window (n + 4) i (2 ^ i) hi hlo hhi
  simpa [xPin] using this

private theorem histParent_bPin (n i : ℕ) (hi : i < n + 3) :
    histParent (loggedHist3 (n + 4)) (bPin i) = some (xPin i) := by
  have hlo : 2 ^ (i + 1) ≤ 2 ^ i + 2 ^ (i + 1) := Nat.le_add_left _ _
  have hhi : 2 ^ i + 2 ^ (i + 1) < 2 ^ (i + 2) := by
    have hp1 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
    have hp2 : 2 ^ (i + 2) = 2 ^ (i + 1) * 2 := Nat.pow_succ 2 (i + 1)
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    omega
  have := histParent_loggedHist3_window (n + 4) (i + 1) (2 ^ i + 2 ^ (i + 1)) (by omega) hlo hhi
  have hsub : 2 ^ i + 2 ^ (i + 1) - 2 ^ (i + 1) = 2 ^ i := Nat.add_sub_cancel _ _
  rw [hsub] at this
  simpa [bPin, xPin, Nat.add_assoc] using this

private theorem histParent_cPin (n i : ℕ) (hi : i < n + 2) :
    histParent (loggedHist3 (n + 4)) (cPin i) = some (bPin i) := by
  have hlo : 2 ^ (i + 2) ≤ 2 ^ i + 2 ^ (i + 1) + 2 ^ (i + 2) := Nat.le_add_left _ _
  have hhi : 2 ^ i + 2 ^ (i + 1) + 2 ^ (i + 2) < 2 ^ (i + 3) := by
    have hp1 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
    have hp2 : 2 ^ (i + 2) = 2 ^ (i + 1) * 2 := Nat.pow_succ 2 (i + 1)
    have hp3 : 2 ^ (i + 3) = 2 ^ (i + 2) * 2 := Nat.pow_succ 2 (i + 2)
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    omega
  have := histParent_loggedHist3_window (n + 4) (i + 2)
    (2 ^ i + 2 ^ (i + 1) + 2 ^ (i + 2)) (by omega) hlo hhi
  have hsub : 2 ^ i + 2 ^ (i + 1) + 2 ^ (i + 2) - 2 ^ (i + 2) = 2 ^ i + 2 ^ (i + 1) :=
    Nat.add_sub_cancel _ _
  rw [hsub] at this
  simpa [cPin, bPin, Nat.add_assoc] using this

private theorem marked_ge_five {n p : ℕ} (hp : isMarked n p) : 5 ≤ p := by
  rcases hp with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | rfl | rfl
  · have := Nat.one_le_two_pow (n := i); unfold xPin; omega
  · have := Nat.one_le_two_pow (n := i); unfold bPin; omega
  · unfold cPin; omega
  · have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    unfold cPin
    exact le_trans (by omega : 5 ≤ 4 + 2 ^ (n + 1)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem marked_le_tape_len {n p : ℕ} (hp : isMarked n p) :
    p ≤ 2 + 2 ^ (n + 4) := by
  have hpow : ∀ a b, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl
  · unfold xPin
    have h1 : 2 ^ i ≤ 2 ^ (n + 3) := hpow i (n + 3) (by omega)
    have h2 : 2 ^ (n + 4) = 2 ^ (n + 3) * 2 := Nat.pow_succ 2 (n + 3)
    have h3 : 2 ≤ 2 ^ (n + 3) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 3) := hpow 1 (n + 3) (by omega)
    omega
  · unfold bPin
    have h1 : 2 ^ i ≤ 2 ^ (n + 2) := hpow i (n + 2) (by omega)
    have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
    have h3 : 2 ^ (n + 3) = 2 ^ (n + 2) * 2 := Nat.pow_succ 2 (n + 2)
    have h4 : 2 ^ (n + 4) = 2 ^ (n + 3) * 2 := Nat.pow_succ 2 (n + 3)
    have h5 : 2 ≤ 2 ^ (n + 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 2) := hpow 1 (n + 2) (by omega)
    omega
  · unfold cPin
    have : 16 ≤ 2 ^ (n + 4) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (n + 4) := hpow 4 (n + 4) (by omega)
    omega
  · change 4 + 2 ^ (n + 1) + 2 ^ (n + 2) + 2 ^ (n + 3) ≤ 2 + 2 ^ (n + 4)
    have h1 : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
    have h2 : 2 ^ (n + 3) = 2 ^ (n + 2) * 2 := Nat.pow_succ 2 (n + 2)
    have h3 : 2 ^ (n + 4) = 2 ^ (n + 3) * 2 := Nat.pow_succ 2 (n + 3)
    have h4 : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := hpow 1 (n + 1) (by omega)
    omega

private theorem marked_no_strict_anc_of_xPin {n u i : ℕ} (hi : i < n + 4)
    (hu : isMarked n u) (hne : u ≠ xPin i)
    (hanc : CopyAnc (loggedHist3 (n + 4)) u (xPin i)) : False := by
  rcases copyAnc_of_parent_some (histParent_xPin n i hi) hanc with rfl | h4
  · exact hne rfl
  · have hu4 : u = 4 := copyAnc_eq_of_parent_none (histParent_loggedHist3_le_four (n + 4) 4 le_rfl) h4
    have := marked_ge_five hu
    omega

private theorem marked_strict_anc_of_bPin {n u i : ℕ} (hi : i < n + 3)
    (hu : isMarked n u) (hne : u ≠ bPin i)
    (hanc : CopyAnc (loggedHist3 (n + 4)) u (bPin i)) : u = xPin i := by
  rcases copyAnc_of_parent_some (histParent_bPin n i hi) hanc with rfl | hx
  · exact absurd rfl hne
  · by_cases hux : u = xPin i
    · exact hux
    · exact (marked_no_strict_anc_of_xPin (by omega) hu hux hx).elim

private theorem marked_strict_anc_of_cPin {n u i : ℕ} (hi : i < n + 2)
    (hu : isMarked n u) (hne : u ≠ cPin i)
    (hanc : CopyAnc (loggedHist3 (n + 4)) u (cPin i)) : u = bPin i ∨ u = xPin i := by
  rcases copyAnc_of_parent_some (histParent_cPin n i hi) hanc with rfl | hb
  · exact absurd rfl hne
  · by_cases hub : u = bPin i
    · exact Or.inl hub
    · exact Or.inr (marked_strict_anc_of_bPin (by omega) hu hub hb)

/-- Any 3-element strict `CopyAnc` chain of marked pins in `loggedHist3 (n + 4)` must be
`(xPin 0, bPin 0, cPin 0)` or `(xPin (n + 1), bPin (n + 1), cPin (n + 1))`. -/
private theorem marked_chain3_eq {n u v w : ℕ}
    (hu : isMarked n u) (hv : isMarked n v) (hw : isMarked n w)
    (huv_ne : u ≠ v) (hvw_ne : v ≠ w)
    (huv : CopyAnc (loggedHist3 (n + 4)) u v)
    (hvw : CopyAnc (loggedHist3 (n + 4)) v w) :
    (u = xPin 0 ∧ v = bPin 0 ∧ w = cPin 0) ∨
    (u = xPin (n + 1) ∧ v = bPin (n + 1) ∧ w = cPin (n + 1)) := by
  rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl
  · exact (marked_no_strict_anc_of_xPin hj hv hvw_ne hvw).elim
  · have hvx := marked_strict_anc_of_bPin hj hv hvw_ne hvw
    subst hvx
    exact (marked_no_strict_anc_of_xPin (by omega) hu huv_ne huv).elim
  · left
    rcases marked_strict_anc_of_cPin (by omega) hv hvw_ne hvw with rfl | rfl
    · exact ⟨marked_strict_anc_of_bPin (by omega) hu huv_ne huv, rfl, rfl⟩
    · exact (marked_no_strict_anc_of_xPin (by omega) hu huv_ne huv).elim
  · right
    rcases marked_strict_anc_of_cPin (by omega) hv hvw_ne hvw with rfl | rfl
    · exact ⟨marked_strict_anc_of_bPin (by omega) hu huv_ne huv, rfl, rfl⟩
    · exact (marked_no_strict_anc_of_xPin (by omega) hu huv_ne huv).elim

private theorem xPin_lt_iff {i j : ℕ} : xPin i < xPin j ↔ i < j := by
  unfold xPin
  constructor
  · intro h
    by_contra hge
    have : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
    omega
  · intro h
    have : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega) h
    omega

private theorem xPin_inj {i j : ℕ} (h : xPin i = xPin j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.ne_of_lt (xPin_lt_iff.mpr hlt) h
  · exact Nat.ne_of_gt (xPin_lt_iff.mpr hgt) h

/-- **MAIN ANTICHAIN THEOREM (even without `DerivedR2`):**
`WeakSynchronized (antiLogged k hk n₁).toFull (antiLogged k hk n₂).toFull` forces `n₁ = n₂`. -/
theorem antiLogged_weakSynchronized_eq (k : ℕ) (hk : 2 ≤ k) {n₁ n₂ : ℕ}
    (hsync : WeakSynchronized (antiLogged k hk n₁).toFull (antiLogged k hk n₂).toFull) :
    n₁ = n₂ := by
  set P₁ := (antiLogged k hk n₁).toFull
  set P₂ := (antiLogged k hk n₂).toFull
  obtain ⟨f, hf_mono, hf_r1, hf_lvl, g, hg_pos, hg_sync⟩ := hsync
  have hM₁ : P₁.diagram.M = 3 + 2 ^ (n₁ + 4) := by
    show (child .nil (n₁ + 4)).length + 1 = 3 + 2 ^ (n₁ + 4)
    rw [child_nil_length]; omega
  have hM₂ : P₂.diagram.M = 3 + 2 ^ (n₂ + 4) := by
    show (child .nil (n₂ + 4)).length + 1 = 3 + 2 ^ (n₂ + 4)
    rw [child_nil_length]; omega
  have h4M₁ : 4 ≤ P₁.diagram.M := by
    have : 1 ≤ 2 ^ (n₁ + 4) := Nat.one_le_two_pow; omega
  have h4M₂ : 4 ≤ P₂.diagram.M := by
    have : 1 ≤ 2 ^ (n₂ + 4) := Nat.one_le_two_pow; omega
  -- Helper: DFS index of a raw pin `p ≤ P₁.diagram.M`
  let idx₁ (p : ℕ) (hp : p < P₁.diagram.M + 1) : Fin (P₁.diagram.M + 1) :=
    (pinPerm P₁.diagram).symm ⟨p, hp⟩
  let idx₂ (q : ℕ) (hq : q < P₂.diagram.M + 1) : Fin (P₂.diagram.M + 1) :=
    (pinPerm P₂.diagram).symm ⟨q, hq⟩
  -- Raw image of `p`
  let φ (p : ℕ) (hp : p < P₁.diagram.M + 1) : ℕ := (rawImage f ⟨p, hp⟩).val
  have hpinAt₁ : ∀ (p : ℕ) (hp : p < P₁.diagram.M + 1),
      (derivedPins P₁.diagram.hist P₁.diagram.M P₁.diagram.lvl)[(idx₁ p hp).val]'(by
        simpa [derivedPins_length] using (idx₁ p hp).isLt) = p := by
    intro p hp
    have h := (pinPerm P₁.diagram).apply_symm_apply ⟨p, hp⟩
    exact congrArg Fin.val h
  have hpinAt₂ : ∀ (q : ℕ) (hq : q < P₂.diagram.M + 1),
      (derivedPins P₂.diagram.hist P₂.diagram.M P₂.diagram.lvl)[(idx₂ q hq).val]'(by
        simpa [derivedPins_length] using (idx₂ q hq).isLt) = q := by
    intro q hq
    have h := (pinPerm P₂.diagram).apply_symm_apply ⟨q, hq⟩
    exact congrArg Fin.val h
  have hφ_lt : ∀ (p : ℕ) (hp : p < P₁.diagram.M + 1), φ p hp < P₂.diagram.M + 1 :=
    fun p hp => (rawImage f ⟨p, hp⟩).isLt
  have hidx₂_φ : ∀ (p : ℕ) (hp : p < P₁.diagram.M + 1),
      idx₂ (φ p hp) (hφ_lt p hp) = f (idx₁ p hp) := by
    intro p hp
    apply (pinPerm P₂.diagram).injective
    simp only [idx₂, Equiv.apply_symm_apply]
    rfl
  -- Property 1: `φ` preserves `isMarked`
  have hφ_marked : ∀ (p : ℕ) (hp : p < P₁.diagram.M + 1),
      isMarked n₁ p → isMarked n₂ (φ p hp) := by
    intro p hp hm
    have hl := hf_lvl (idx₁ p hp)
    unfold DerivedLvl at hl
    have hi₁ : (idx₁ p hp).val < (derivedPins P₁.diagram.hist P₁.diagram.M P₁.diagram.lvl).length := by
      simpa [derivedPins_length] using (idx₁ p hp).isLt
    have hi₂ : (f (idx₁ p hp)).val < (derivedPins P₂.diagram.hist P₂.diagram.M P₂.diagram.lvl).length := by
      simpa [derivedPins_length] using (f (idx₁ p hp)).isLt
    rw [dif_pos hi₁, dif_pos hi₂, hpinAt₁ p hp] at hl
    have hpin₂ : (derivedPins P₂.diagram.hist P₂.diagram.M P₂.diagram.lvl)[(f (idx₁ p hp)).val]'hi₂ =
        φ p hp := rfl
    rw [hpin₂] at hl
    have h1 : (antiLvl k hk n₁ p).val = 1 := (antiLvl_val_eq_one_iff k hk n₁ p).mpr hm
    exact (antiLvl_val_eq_one_iff k hk n₂ (φ p hp)).mp (hl.symm.trans h1)
  -- Property 2: `φ` preserves `CopyAnc`
  have hφ_anc : ∀ (p q : ℕ) (hp : p < P₁.diagram.M + 1) (hq : q < P₁.diagram.M + 1),
      CopyAnc (loggedHist3 (n₁ + 4)) p q →
      CopyAnc (loggedHist3 (n₂ + 4)) (φ p hp) (φ q hq) := by
    intro p q hp hq hanc
    have hi₁ : (idx₁ p hp).val < (derivedPins P₁.diagram.hist P₁.diagram.M P₁.diagram.lvl).length := by
      simpa [derivedPins_length] using (idx₁ p hp).isLt
    have hj₁ : (idx₁ q hq).val < (derivedPins P₁.diagram.hist P₁.diagram.M P₁.diagram.lvl).length := by
      simpa [derivedPins_length] using (idx₁ q hq).isLt
    have hr1 : DerivedR1 P₁.diagram.hist P₁.diagram.M P₁.diagram.lvl (idx₁ p hp).val (idx₁ q hq).val :=
      Or.inr ⟨hi₁, hj₁, by rw [hpinAt₁ p hp, hpinAt₁ q hq]; exact hanc⟩
    rcases hf_r1 (idx₁ p hp) (idx₁ q hq) hr1 with heq | ⟨_, _, hanc₂⟩
    · have : φ p hp = φ q hq := by
        show (rawImage f ⟨p, hp⟩).val = (rawImage f ⟨q, hq⟩).val
        unfold rawImage
        congr 1; congr 1
        exact Fin.ext heq
      rw [this]; exact Relation.ReflTransGen.refl
    · exact hanc₂
  -- Property 3: `φ` is strictly increasing on marked pins (from `RawPositive`)
  have hφ_raw_lt : ∀ (p q : ℕ) (hp : p < P₁.diagram.M + 1) (hq : q < P₁.diagram.M + 1),
      isMarked n₁ p → isMarked n₁ q → p < q → φ p hp < φ q hq := by
    intro p q hp hq hmp hmq hpq
    have hp5 := marked_ge_five hmp
    have hq5 := marked_ge_five hmq
    have hple := marked_le_tape_len hmp
    have hqle := marked_le_tape_len hmq
    have hp_tp : p - 3 < (TapeParents P₁.tape).length := by
      show p - 3 < (TapeParents (child .nil (n₁ + 4))).length
      rw [tapeParents_child_nil_length]; omega
    have hq_tp : q - 3 < (TapeParents P₁.tape).length := by
      show q - 3 < (TapeParents (child .nil (n₁ + 4))).length
      rw [tapeParents_child_nil_length]; omega
    have hsync_p := hg_sync (p - 3) hp_tp
    have hsync_q := hg_sync (q - 3) hq_tp
    have hp_eq : (⟨p - 3 + 3, P₁.row_bound (p - 3) hp_tp⟩ : Fin (P₁.diagram.M + 1)) = ⟨p, hp⟩ := by
      apply Fin.ext; dsimp; omega
    have hq_eq : (⟨q - 3 + 3, P₁.row_bound (q - 3) hq_tp⟩ : Fin (P₁.diagram.M + 1)) = ⟨q, hq⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hp_eq] at hsync_p
    rw [hq_eq] at hsync_q
    have hg_lt : g (p - 3) < g (q - 3) := hg_pos.2.1 (p - 3) (q - 3) (by omega) hq_tp
    show (rawImage f ⟨p, hp⟩).val < (rawImage f ⟨q, hq⟩).val
    omega
  -- Property 4: `φ` preserves DFS order
  have hφ_dfs_lt : ∀ (p q : ℕ) (hp : p < P₁.diagram.M + 1) (hq : q < P₁.diagram.M + 1),
      (idx₁ p hp).val < (idx₁ q hq).val →
      (idx₂ (φ p hp) (hφ_lt p hp)).val < (idx₂ (φ q hq) (hφ_lt q hq)).val := by
    intro p q hp hq hlt
    rw [hidx₂_φ p hp, hidx₂_φ q hq]
    exact hf_mono hlt
  -- Bounds for marked pins
  have hbound₁ : ∀ p, isMarked n₁ p → p < P₁.diagram.M + 1 := fun p hp => by
    have := marked_le_tape_len hp; omega
  -- Step A: Apply 3-element chain classification to `i = 0` and `i = n₁ + 1`
  have hm_x0 : isMarked n₁ (xPin 0) := Or.inl ⟨0, by omega, rfl⟩
  have hm_b0 : isMarked n₁ (bPin 0) := Or.inr (Or.inl ⟨0, by omega, rfl⟩)
  have hm_c0 : isMarked n₁ (cPin 0) := Or.inr (Or.inr (Or.inl rfl))
  have hm_xn : isMarked n₁ (xPin (n₁ + 1)) := Or.inl ⟨n₁ + 1, by omega, rfl⟩
  have hm_bn : isMarked n₁ (bPin (n₁ + 1)) := Or.inr (Or.inl ⟨n₁ + 1, by omega, rfl⟩)
  have hm_cn : isMarked n₁ (cPin (n₁ + 1)) := Or.inr (Or.inr (Or.inr rfl))
  have hchain0 :
      (φ (xPin 0) (hbound₁ _ hm_x0) = xPin 0 ∧
        φ (bPin 0) (hbound₁ _ hm_b0) = bPin 0 ∧
        φ (cPin 0) (hbound₁ _ hm_c0) = cPin 0) ∨
      (φ (xPin 0) (hbound₁ _ hm_x0) = xPin (n₂ + 1) ∧
        φ (bPin 0) (hbound₁ _ hm_b0) = bPin (n₂ + 1) ∧
        φ (cPin 0) (hbound₁ _ hm_c0) = cPin (n₂ + 1)) := by
    apply marked_chain3_eq
      (hφ_marked _ _ hm_x0) (hφ_marked _ _ hm_b0) (hφ_marked _ _ hm_c0)
    · exact Nat.ne_of_lt (hφ_raw_lt _ _ _ _ hm_x0 hm_b0 (by unfold xPin bPin; omega))
    · exact Nat.ne_of_lt (hφ_raw_lt _ _ _ _ hm_b0 hm_c0 (by unfold bPin cPin; omega))
    · exact hφ_anc _ _ _ _ (Relation.ReflTransGen.single (histParent_bPin n₁ 0 (by omega)))
    · exact hφ_anc _ _ _ _ (Relation.ReflTransGen.single (histParent_cPin n₁ 0 (by omega)))
  have hchainN :
      (φ (xPin (n₁ + 1)) (hbound₁ _ hm_xn) = xPin 0 ∧
        φ (bPin (n₁ + 1)) (hbound₁ _ hm_bn) = bPin 0 ∧
        φ (cPin (n₁ + 1)) (hbound₁ _ hm_cn) = cPin 0) ∨
      (φ (xPin (n₁ + 1)) (hbound₁ _ hm_xn) = xPin (n₂ + 1) ∧
        φ (bPin (n₁ + 1)) (hbound₁ _ hm_bn) = bPin (n₂ + 1) ∧
        φ (cPin (n₁ + 1)) (hbound₁ _ hm_cn) = cPin (n₂ + 1)) := by
    apply marked_chain3_eq
      (hφ_marked _ _ hm_xn) (hφ_marked _ _ hm_bn) (hφ_marked _ _ hm_cn)
    · exact Nat.ne_of_lt (hφ_raw_lt _ _ _ _ hm_xn hm_bn
        (by unfold xPin bPin; have := Nat.two_pow_pos (n₁ + 1 + 1); omega))
    · exact Nat.ne_of_lt (hφ_raw_lt _ _ _ _ hm_bn hm_cn
        (by unfold bPin cPin; have := Nat.two_pow_pos (n₁ + 1 + 2); omega))
    · exact hφ_anc _ _ _ _ (Relation.ReflTransGen.single (histParent_bPin n₁ (n₁ + 1) (by omega)))
    · exact hφ_anc _ _ _ _ (Relation.ReflTransGen.single (histParent_cPin n₁ (n₁ + 1) (by omega)))
  have hx0_lt_xn : φ (xPin 0) (hbound₁ _ hm_x0) < φ (xPin (n₁ + 1)) (hbound₁ _ hm_xn) :=
    hφ_raw_lt _ _ _ _ hm_x0 hm_xn (xPin_lt_iff.mpr (by omega))
  have hx0_lt_xn2 : xPin 0 < xPin (n₂ + 1) := xPin_lt_iff.mpr (by omega)
  have hfix0 : φ (xPin 0) (hbound₁ _ hm_x0) = xPin 0 ∧
      φ (bPin 0) (hbound₁ _ hm_b0) = bPin 0 := by
    rcases hchain0 with ⟨h1, h2, _⟩ | ⟨h1, _, _⟩
    · exact ⟨h1, h2⟩
    · rcases hchainN with ⟨hN, _, _⟩ | ⟨hN, _, _⟩ <;> omega
  have hfixN : φ (xPin (n₁ + 1)) (hbound₁ _ hm_xn) = xPin (n₂ + 1) := by
    rcases hchainN with ⟨hN, _, _⟩ | ⟨hN, _, _⟩
    · rcases hchain0 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
    · exact hN
  -- Step B: Induction `∀ i ≤ n₁ + 1, φ (xPin i) = xPin i`
  have hind : ∀ i (hi : i ≤ n₁ + 1),
      φ (xPin i) (hbound₁ _ (Or.inl ⟨i, by omega, rfl⟩)) = xPin i := by
    intro i
    induction i with
    | zero =>
      intro _; exact hfix0.1
    | succ i ih =>
      intro hi
      have hmi : isMarked n₁ (xPin i) := Or.inl ⟨i, by omega, rfl⟩
      have hmbi : isMarked n₁ (bPin i) := Or.inr (Or.inl ⟨i, by omega, rfl⟩)
      have hmi1 : isMarked n₁ (xPin (i + 1)) := Or.inl ⟨i + 1, by omega, rfl⟩
      have hxi : φ (xPin i) (hbound₁ _ hmi) = xPin i := ih (by omega)
      -- First, `i < n₂ + 1`
      have hi_lt_n2 : i < n₂ + 1 := by
        have hlt := hφ_raw_lt _ _ (hbound₁ _ hmi) (hbound₁ _ hm_xn) hmi hm_xn
          (xPin_lt_iff.mpr (by omega))
        rw [hxi, hfixN] at hlt
        exact xPin_lt_iff.mp hlt
      -- Second, `φ (bPin i) = bPin i`
      have hbi : φ (bPin i) (hbound₁ _ hmbi) = bPin i := by
        by_cases hi0 : i = 0
        · subst hi0; exact hfix0.2
        · have hanc_bi : CopyAnc (loggedHist3 (n₂ + 4)) (xPin i) (φ (bPin i) (hbound₁ _ hmbi)) := by
            rw [← hxi]
            exact hφ_anc _ _ _ _ (Relation.ReflTransGen.single (histParent_bPin n₁ i (by omega)))
          have hne_bi : xPin i ≠ φ (bPin i) (hbound₁ _ hmbi) := by
            rw [← hxi]
            exact Nat.ne_of_lt (hφ_raw_lt _ _ _ _ hmi hmbi
              (by unfold xPin bPin; have := Nat.two_pow_pos (i + 1); omega))
          have hmb2 := hφ_marked _ (hbound₁ _ hmbi) hmbi
          rcases hmb2 with ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | heq | heq
          · rw [heq] at hanc_bi hne_bi
            exact (marked_no_strict_anc_of_xPin hj (Or.inl ⟨i, by omega, rfl⟩) hne_bi hanc_bi).elim
          · rw [heq] at hanc_bi hne_bi
            have hxj := marked_strict_anc_of_bPin hj (Or.inl ⟨i, by omega, rfl⟩) hne_bi hanc_bi
            have hij := xPin_inj hxj
            subst hij; exact heq
          · rw [heq] at hanc_bi hne_bi
            rcases marked_strict_anc_of_cPin (by omega) (Or.inl ⟨i, by omega, rfl⟩) hne_bi hanc_bi with h1 | h2
            · unfold xPin bPin at h1
              have : 2 ^ i = 3 := by omega
              have hdiv : 2 ^ i % 2 = 0 := by
                have ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
                rw [hk', Nat.pow_succ]; omega
              omega
            · exact (hi0 (xPin_inj h2)).elim
          · rw [heq] at hanc_bi hne_bi
            rcases marked_strict_anc_of_cPin (by omega) (Or.inl ⟨i, by omega, rfl⟩) hne_bi hanc_bi with h1 | h2
            · unfold xPin bPin at h1
              have h21 : 2 ^ (n₂ + 2) = 2 ^ (n₂ + 1) * 2 := Nat.pow_succ 2 (n₂ + 1)
              have hlt : 2 ^ i < 2 ^ (n₂ + 1) := Nat.pow_lt_pow_right (by omega) hi_lt_n2
              omega
            · have := xPin_inj h2; omega
      -- Third, pin `p := φ (xPin (i + 1))` using raw order + DFS order
      set p := φ (xPin (i + 1)) (hbound₁ _ hmi1)
      have hp_marked : isMarked n₂ p := hφ_marked _ (hbound₁ _ hmi1) hmi1
      have hp_gt : xPin i < p := by
        rw [← hxi]
        exact hφ_raw_lt _ _ _ _ hmi hmi1 (xPin_lt_iff.mpr (by omega))
      have hp_lt : p < bPin i := by
        rw [← hbi]
        exact hφ_raw_lt _ _ _ _ hmi1 hmbi
          (by unfold xPin bPin; have := Nat.two_pow_pos i; omega)
      -- DFS order: `idx₁ (bPin i) < idx₁ (xPin (i + 1))`
      have h_dfs1 : (idx₁ (bPin i) (hbound₁ _ hmbi)).val < (idx₁ (xPin (i + 1)) (hbound₁ _ hmi1)).val := by
        apply dfs_lt_of_children_lt (h := loggedHist3 (n₁ + 4)) (M := P₁.diagram.M) (lvl := antiLvl k hk n₁)
          (r := 4) (c₁ := xPin i) (c₂ := xPin (i + 1)) (x := bPin i) (y := xPin (i + 1))
          h4M₁ (histParent_loggedHist3_le_four (n₁ + 4) 4 le_rfl)
          (by have := hbound₁ _ hmi; omega) (histParent_xPin n₁ i (by omega))
          (by have := hbound₁ _ hmi1; omega) (histParent_xPin n₁ (i + 1) (by omega))
          (xPin_lt_iff.mpr (by omega))
          (by have := hbound₁ _ hmbi; omega) (Relation.ReflTransGen.single (histParent_bPin n₁ i (by omega)))
          (by have := hbound₁ _ hmi1; omega) Relation.ReflTransGen.refl
          (by simpa [derivedPins_length] using (idx₁ (bPin i) (hbound₁ _ hmbi)).isLt)
          (by simpa [derivedPins_length] using (idx₁ (xPin (i + 1)) (hbound₁ _ hmi1)).isLt)
          (hpinAt₁ _ _) (hpinAt₁ _ _)
      have hbi_lt : bPin i < P₂.diagram.M + 1 := by rw [← hbi]; exact hφ_lt _ _
      have hp_bound : p < P₂.diagram.M + 1 := hφ_lt _ _
      have h_dfs2 : (idx₂ (bPin i) hbi_lt).val < (idx₂ p hp_bound).val := by
        have := hφ_dfs_lt (bPin i) (xPin (i + 1)) (hbound₁ _ hmbi) (hbound₁ _ hmi1) h_dfs1
        simpa [hbi, p] using this
      -- Case split on `hp_marked : isMarked n₂ p`
      rcases hp_marked with ⟨j, hj, hp_eq⟩ | ⟨j, hj, hp_eq⟩ | hp_eq | hp_eq
      · -- `p = xPin j`: `2^i < 2^j < 3 * 2^i` forces `j = i + 1`
        rw [hp_eq] at hp_gt hp_lt
        have hj_gt : i < j := xPin_lt_iff.mp hp_gt
        have hj_lt : j < i + 2 := by
          by_contra hge
          have h1 : 2 ^ (i + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
          have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
          have h3 : 2 ^ (i + 2) = 2 ^ (i + 1) * 2 := Nat.pow_succ 2 (i + 1)
          unfold xPin bPin at hp_lt
          omega
        have : j = i + 1 := by omega
        subst this; exact hp_eq
      · -- `p = bPin j`: raw upper bound forces `j < i`, contradicting `h_dfs2`
        rw [hp_eq] at hp_lt
        have hj_lt : j < i := by
          by_contra hge
          have h1 : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
          have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
          have h3 : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
          unfold bPin at hp_lt
          omega
        have h_rev : (idx₂ p hp_bound).val < (idx₂ (bPin i) hbi_lt).val := by
          apply dfs_lt_of_children_lt (h := loggedHist3 (n₂ + 4)) (M := P₂.diagram.M) (lvl := antiLvl k hk n₂)
            (r := 4) (c₁ := xPin j) (c₂ := xPin i) (x := bPin j) (y := bPin i)
            h4M₂ (histParent_loggedHist3_le_four (n₂ + 4) 4 le_rfl)
            (by have := marked_le_tape_len (n := n₂) (Or.inl ⟨j, by omega, rfl⟩); omega)
            (histParent_xPin n₂ j (by omega))
            (by have := marked_le_tape_len (n := n₂) (Or.inl ⟨i, by omega, rfl⟩); omega)
            (histParent_xPin n₂ i (by omega))
            (xPin_lt_iff.mpr hj_lt)
            (by have := marked_le_tape_len (n := n₂) (Or.inr (Or.inl ⟨j, hj, rfl⟩)); omega)
            (Relation.ReflTransGen.single (histParent_bPin n₂ j hj))
            (by have := marked_le_tape_len (n := n₂) (Or.inr (Or.inl ⟨i, by omega, rfl⟩)); omega)
            (Relation.ReflTransGen.single (histParent_bPin n₂ i (by omega)))
            (by simpa [derivedPins_length] using (idx₂ p hp_bound).isLt)
            (by simpa [derivedPins_length] using (idx₂ (bPin i) hbi_lt).isLt)
            ((hpinAt₂ p hp_bound).trans hp_eq) (hpinAt₂ _ _)
        omega
      · -- `p = cPin 0`: if `i = 0`, `cPin 0 > bPin 0`; if `i ≥ 1`, `dfs(cPin 0) < dfs(bPin i)`
        rw [hp_eq] at hp_lt
        by_cases hi0 : i = 0
        · subst hi0; unfold cPin bPin at hp_lt; omega
        · have h_rev : (idx₂ p hp_bound).val < (idx₂ (bPin i) hbi_lt).val := by
            apply dfs_lt_of_children_lt (h := loggedHist3 (n₂ + 4)) (M := P₂.diagram.M) (lvl := antiLvl k hk n₂)
              (r := 4) (c₁ := xPin 0) (c₂ := xPin i) (x := cPin 0) (y := bPin i)
              h4M₂ (histParent_loggedHist3_le_four (n₂ + 4) 4 le_rfl)
              (by have := marked_le_tape_len (n := n₂) (Or.inl ⟨0, by omega, rfl⟩); omega)
              (histParent_xPin n₂ 0 (by omega))
              (by have := marked_le_tape_len (n := n₂) (Or.inl ⟨i, by omega, rfl⟩); omega)
              (histParent_xPin n₂ i (by omega))
              (xPin_lt_iff.mpr (by omega))
              (by have := marked_le_tape_len (n := n₂) (Or.inr (Or.inr (Or.inl rfl))); omega)
              (Relation.ReflTransGen.head (histParent_bPin n₂ 0 (by omega))
                (Relation.ReflTransGen.single (histParent_cPin n₂ 0 (by omega))))
              (by have := marked_le_tape_len (n := n₂) (Or.inr (Or.inl ⟨i, by omega, rfl⟩)); omega)
              (Relation.ReflTransGen.single (histParent_bPin n₂ i (by omega)))
              (by simpa [derivedPins_length] using (idx₂ p hp_bound).isLt)
              (by simpa [derivedPins_length] using (idx₂ (bPin i) hbi_lt).isLt)
              ((hpinAt₂ p hp_bound).trans hp_eq) (hpinAt₂ _ _)
          omega
      · -- `p = cPin (n₂ + 1)`: `bPin i < cPin (n₂ + 1)` contradicts `hp_lt`
        rw [hp_eq] at hp_lt
        change 4 + 2 ^ (n₂ + 1) + 2 ^ (n₂ + 2) + 2 ^ (n₂ + 3) < 4 + 2 ^ i + 2 ^ (i + 1) at hp_lt
        have h1 : 2 ^ i < 2 ^ (n₂ + 1) := Nat.pow_lt_pow_right (by omega) hi_lt_n2
        have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
        have h3 : 2 ^ (n₂ + 2) = 2 ^ (n₂ + 1) * 2 := Nat.pow_succ 2 (n₂ + 1)
        have h4 : 2 ^ (n₂ + 3) = 2 ^ (n₂ + 2) * 2 := Nat.pow_succ 2 (n₂ + 2)
        omega
  -- Step C: Combine `hind (n₁ + 1)` with `hfixN`
  have hfinal := (hind (n₁ + 1) le_rfl).symm.trans hfixN
  have := xPin_inj hfinal
  omega

/-- **Corollary:** `DotDoubleTreeLiveParent.Synchronized` on `antiLogged k hk` is discrete. -/
theorem antiLogged_synchronized_eq (k : ℕ) (hk : 2 ≤ k) {n₁ n₂ : ℕ}
    (hsync : Synchronized (antiLogged k hk n₁).toFull (antiLogged k hk n₂).toFull) :
    n₁ = n₂ :=
  antiLogged_weakSynchronized_eq k hk (synchronized_implies_weak hsync)

/-- **Failure of WQO on actual single-anchor `Logged` runs for every `k ≥ 2`:**
`DotDoubleTreeLiveParent.Synchronized` is NOT a well-quasi-order on `LoggedFull k`
whenever `k ≥ 2` (and likewise for `WeakSynchronized`). -/
theorem loggedFull_synchronized_not_wqo (k : ℕ) (hk : 2 ≤ k) :
    ¬ WellQuasiOrdered (fun P Q : LoggedFull k => Synchronized P.toFull Q.toFull) := by
  intro hwqo
  obtain ⟨i, j, hij, hcov⟩ := hwqo (antiLogged k hk)
  exact Nat.ne_of_lt hij (antiLogged_synchronized_eq k hk hcov)

theorem loggedFull_weakSynchronized_not_wqo (k : ℕ) (hk : 2 ≤ k) :
    ¬ WellQuasiOrdered (fun P Q : LoggedFull k => WeakSynchronized P.toFull Q.toFull) := by
  intro hwqo
  obtain ⟨i, j, hij, hcov⟩ := hwqo (antiLogged k hk)
  exact Nat.ne_of_lt hij (antiLogged_weakSynchronized_eq k hk hcov)

/-- **Sharpness of `CopyInvariantLvl`:** every `antiLogged k hk n` violates copy-invariance
of level tags across the first copy step (pin `4` has level `0`, its copy `5 = xPin 0` has level `1`). -/
theorem antiLogged_not_copyInvariant (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    (antiLogged k hk n).diagram.lvl 4 ≠ (antiLogged k hk n).diagram.lvl 5 := by
  intro h
  have hval := congrArg Fin.val h
  have h4 : ¬ isMarked n 4 := fun hm => by have := marked_ge_five hm; omega
  have h5 : isMarked n 5 := Or.inl ⟨0, by omega, rfl⟩
  have h5_val : (antiLvl k hk n 5).val = 1 := (antiLvl_val_eq_one_iff k hk n 5).mpr h5
  have h4_ne : (antiLvl k hk n 4).val ≠ 1 := fun h1 => h4 ((antiLvl_val_eq_one_iff k hk n 4).mp h1)
  exact h4_ne (hval.trans h5_val)

/-! ### 5. Exact Raw Ranks & `< ε₀` `R1Calculator` Corroboration (`by decide`) -/

/-- Exact raw rank of `antiLogged k hk n`: `HasRankRaw (child .nil (n + 4)) (2 ^ (n + 4))`. -/
theorem antiLogged_rank (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    HasRankRaw (antiLogged k hk n).tape ((2 ^ (n + 4) : ℕ) : Ordinal.{0}) := by
  simpa [antiLogged, F.o] using rank_child .nil (n + 4)

/-- Sub-`ε₀` `R1Calculator` checks (`by decide`) on the first three ranks `16`, `32`, `64`
of `antiLogged k hk n` (`n = 0, 1, 2`). -/
private def n16 : ONote := ONote.oadd ONote.zero 16 ONote.zero
private def n32 : ONote := ONote.oadd ONote.zero 32 ONote.zero
private def n64 : ONote := ONote.oadd ONote.zero 64 ONote.zero

theorem r1calc_antichain_checks :
    R1Calculator.endpoint n16 = n16 ∧
    R1Calculator.endpoint n32 = n32 ∧
    R1Calculator.endpoint n64 = n64 ∧
    R1Calculator.intervalCheck ⟨n16, by decide⟩ ⟨n16, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨n32, by decide⟩ ⟨n32, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨n64, by decide⟩ ⟨n64, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨n16, by decide⟩ ⟨n32, by decide⟩ = false := by
  decide

/-! ### 6. Axiom Audit -/

#print axioms logged_nil
#print axioms dfs_lt_of_children_lt
#print axioms antiLogged_weakSynchronized_eq
#print axioms antiLogged_synchronized_eq
#print axioms loggedFull_synchronized_not_wqo
#print axioms loggedFull_weakSynchronized_not_wqo
#print axioms antiLogged_not_copyInvariant
#print axioms antiLogged_rank
#print axioms r1calc_antichain_checks

end LogicUnity.CrossRepo.DoubleTreeLoggedAntichain

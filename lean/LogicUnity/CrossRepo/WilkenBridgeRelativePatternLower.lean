import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.HeightAllLevelTowerBridge
import LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.RelativeMinShift
import LogicUnity.CrossRepo.DotBuchholzWilken
import LogicUnity.CrossRepo.Wilken2021Segment
import R1Calculator

/-!
# WILKEN-BRIDGE: Unconditional All-Base Relative Wilken Pattern Lower Bound,
# Native Tower `muBase 1 (towerID n) ≤ muVal R (towerID n)` for All `n : ℕ`,
# and Unconditional `relGammaZero` / `relSVO` / `relLVO` / `relTowerID τ 1` Fixedness

Relativizes the `HeightWilkenPattern` play/reflection/cofinal-lifting/shrinking/rank lower bound
from base `1` to arbitrary Wilken bases `τ ∈ E₁` (`τ = 1 ∨ IsEps τ`), operating directly in
Carlson's relative row structure `(rel1 τ, rel2 τ)` over the relative Wilken ladder `baseΩ τ`:

1. **Relative Wilken traces (`RelTrace`)** for arbitrary `L : Ladder Ω` with `AddIndec (Ω 0)`:
   a trace ends in a base remainder `.nil r` (`r < Ω 0`), matching `T Ω N 0` exactly.
2. **Relative play, reflection, and cofinal lifting (`RelPlay`, `RelCof`)**:
   - `RelPlay.reflect`: uses `rel1_spec` (`Pull τ`) on the `τ`-closure of the finite support.
   - `RelPlay.tight`: tightens every play so all support remainders lie in the finite set
     `traceRems t`.
   - `RelCof.lift`: uses finite-type pigeonhole on `traceRems`, `lemma_2_4_3_imp_1`, and
     `rel2_spec` (`Up τ`).
3. **Relative shrinking and `relativeIndex` rank bound (`AnchoredRel.lower_relIdx`)**:
   proves `Ordinal.lift.{1, 0} (thetaSup Ω N 0) ≤ relativeIndex τ (relRoot τ (A 0))` for any
   anchored `rel2 τ`-chain `A` of length `N + 1`.
4. **Main unconditional theorems**:
   - `relTowerID_le_firstIndex`: `∀ τ ∈ E₁, ∀ d : ℕ, relTowerID τ d ≤ firstIndex τ p d`
     (and `relTowerID τ d < firstTop τ d`).
   - `muBase_one_le_muVal_towerID`: for every `R : Rows` with `presents (· ≤ 2) false R` and
     every `n : ℕ`, `muBase 1 (towerID n) ≤ muVal R (towerID n)`.
   - `infOp_le_indexCut`: `∀ τ ∈ E₁, infOp τ ≤ indexCut τ p`.
   - Unconditional `relGammaZero τ < relSVO τ < relLVO τ < relTowerID τ 1 ≤ firstIndex τ p 1`,
     `relKappa τ α = α`, and `RelStops τ α` across `(τ, relTowerID τ 1]`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open DotAnswerCoreWall (O Cover Pull Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le
  rel2_le_rel1 rel1_refl proper_rel1_dvd)
open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem
  parts_injective parts_ex head_le_sumL sumL_lt_of)
open RnCarlson2016Part1Sec2 (AddIndec fOp rem fOp_zero fOp_zero_le fOp_zero_eq_self_iff_dvd
  rem_lt rem_eq_zero_iff_dvd div_add_rem IsRhoClosed IsRhoEmb IsRhoCovering
  lemma_2_2_3_f0 lemma_2_2_4_union lemma_2_4_3_imp_1 lemma_2_4_tfae)
open RnKappaIndex (Min1)
open DotWilkenHeight (RelativeChainTop nativeChainFirst nativeChainLast nativeChainFirst_lt_last
  nativeChainFirst_le nativeChain_le_last relRoot relRoot_le relRoot_reaches relRoot_minimal
  relative_first_between relative_first_trans relative_second_trans towerID nativeChainIndex
  relativeIndex relativeIndex_monotone relativeIndex_strict)
open RelativeKappaWallRecurrence (HasRelKappa relKappa relKappa_relativeIndex relLh)
open DotLinkSixCanonicalChains (firstTop firstTop_spec firstRoot firstIndex firstIndex_spec
  native_mu_eq_first_relative_index)
open DotLinkSixRelativeChainCut (indexCut)
open DotLinkSixRelativeThresholdLeast (relMuAt)
open HeightRelBaseWilkenMuTower (relTowerID isEps_relTowerID lt_relTowerID relTowerID_lt_infOp
  relTowerID_one_eq_towerID muBase_relTowerID_zero muBase_relTowerID_succ)
open HeightRichWilkenMuTowerExact (muBase_one_towerID_zero muBase_one_towerID_succ)
open HeightChainUpper (index)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open HeightStopsEpsilonBoundary (RelStops)
open HeightAllLevelTowerBridge (addIndec_of_isE1 firstIndex_proof_irrel)
open WilkenBridgeRelativeFirstBand (relKappa_eq_self_of_eps_le_firstIndex_one
  relMuAt_lt_nextEps_of_eps_lt_firstIndex_one relLh_lt_nextEps_of_eps_lt_firstIndex_one)
open WilkenBridgeRelativeGammaZero (relGammaZero relGammaZero_spec)
open WilkenBridgeRelativeSvoAndLvo (relSVO relLVO)
open HeightRelStopsThirdEps (relStops_relKappa_of_isSuccLimit)
open RnCarlsonRow2Recurrence (muVal omega0_le_muVal)

noncomputable section
set_option maxHeartbeats 400000

/-! ### Section 1: Relative Wilken Traces for Arbitrary `AddIndec (Ω 0)` Ladders -/

section RelativeTraces

variable {Ω : ℕ → O} {N i j k n m : ℕ} {x y b : O}

inductive RelTrace where
  | nil (rem : O)
  | cons (rank : ℕ) (arg rest : RelTrace)

def relSingle (j : ℕ) (a : RelTrace) : RelTrace := .cons j a (.nil 0)

def relWidth : RelTrace → ℕ
  | .nil _ => 2
  | .cons _ a r => relWidth a + relWidth r + 1

theorem relWidth_pos (t : RelTrace) : 0 < relWidth t := by
  cases t <;> simp [relWidth]

theorem two_le_relWidth (t : RelTrace) : 2 ≤ relWidth t := by
  cases t with
  | nil _ => exact le_rfl
  | cons _ a _ => rw [relWidth]; have := relWidth_pos a; omega

noncomputable def relVal (Ω : ℕ → O) (N : ℕ) : RelTrace → O
  | .nil r => r
  | .cons j a r => theta Ω N j (relVal Ω N a) + relVal Ω N r

noncomputable def relHeadV (Ω : ℕ → O) (N j : ℕ) (a : RelTrace) : O :=
  theta Ω N j (relVal Ω N a)

noncomputable def relHeads (Ω : ℕ → O) (N : ℕ) : RelTrace → List O
  | .nil _ => []
  | .cons j a r => relHeadV Ω N j a :: relHeads Ω N r

def relRem : RelTrace → O
  | .nil r => r
  | .cons _ _ r => relRem r

theorem relVal_nil (Ω : ℕ → O) (N : ℕ) (r : O) : relVal Ω N (.nil r) = r := rfl

theorem relVal_cons (Ω : ℕ → O) (N j : ℕ) (a r : RelTrace) :
    relVal Ω N (.cons j a r) = relHeadV Ω N j a + relVal Ω N r := rfl

theorem relVal_single (Ω : ℕ → O) (N j : ℕ) (a : RelTrace) :
    relVal Ω N (relSingle j a) = relHeadV Ω N j a := by
  rw [relSingle, relVal_cons, relVal_nil, add_zero]

private theorem sumL_cons (a : O) (xs : List O) : sumL (a :: xs) = a + sumL xs := rfl

private theorem sumL_append (xs ys : List O) : sumL (xs ++ ys) = sumL xs + sumL ys := by
  induction xs with
  | nil => simp [sumL]
  | cons a xs ih => rw [List.cons_append, sumL_cons, sumL_cons, ih, add_assoc]

theorem relVal_eq_sumL_add_rem (Ω : ℕ → O) (N : ℕ) (t : RelTrace) :
    relVal Ω N t = sumL (relHeads Ω N t) + relRem t := by
  induction t with
  | nil r => simp [relVal, relHeads, relRem, sumL]
  | cons j a r _ ihr =>
    rw [relVal_cons, relHeads, sumL_cons, relRem, ihr, add_assoc]

def RelGood (Ω : ℕ → O) (N : ℕ) : RelTrace → Prop
  | .nil r => r < Ω 0
  | .cons j a r => j < N ∧ RelGood Ω N a ∧ relVal Ω N a < Ω (j + 2) ∧
      RelGood Ω N r ∧ ∀ x ∈ relHeads Ω N r, x ≤ relHeadV Ω N j a

theorem RelGood.parts {a r : RelTrace} (h : RelGood Ω N (.cons j a r)) :
    j < N ∧ RelGood Ω N a ∧ relVal Ω N a < Ω (j + 2) ∧
      RelGood Ω N r ∧ ∀ x ∈ relHeads Ω N r, x ≤ relHeadV Ω N j a := h

theorem RelGood.rem_lt {t : RelTrace} (h : RelGood Ω N t) : relRem t < Ω 0 := by
  induction t with
  | nil r => exact h
  | cons _ _ _ _ ihr => exact ihr h.parts.2.2.2.1

theorem RelGood.letter (L : Ladder Ω) {a : RelTrace} (hj : j < N) (ha : RelGood Ω N a)
    (b : relVal Ω N a < Ω (j + 2)) : RelGood Ω N (relSingle j a) :=
  ⟨hj, ha, b, L.pos 0, by simp [relHeads]⟩

theorem RelGood.in_T {t : RelTrace} (h : RelGood Ω N t) :
    T Ω N 0 (relVal Ω N t) := by
  induction t with
  | nil r => exact Hull.lowΩ h
  | cons j a r iha ihr =>
    obtain ⟨hj, ha, b, hr, _⟩ := h.parts
    refine Hull.add ?_ (ihr hr)
    cases j with
    | zero => exact Hull.self b (iha ha)
    | succ j => exact Hull.high (Nat.zero_lt_succ j) hj b (iha ha)

theorem RelGood.upper (L : Ladder Ω) {t : RelTrace} (h : RelGood Ω N t) (hj : j < N) :
    relHeadV Ω N j t < Ω (j + 1) :=
  theta_lt_of_Tp L hj (Wilken2021.lift L (Nat.zero_le j) hj zero_le h.in_T)

theorem RelGood.heads_desc {t : RelTrace} (h : RelGood Ω N t) : Desc (relHeads Ω N t) := by
  induction t with
  | nil _ => simp [relHeads, Desc]
  | cons _ _ _ _ ihr =>
    exact List.pairwise_cons.mpr ⟨h.parts.2.2.2.2, ihr h.parts.2.2.2.1⟩

theorem RelGood.heads_ge_base (L : Ladder Ω) {t : RelTrace} (h : RelGood Ω N t) :
    ∀ x ∈ relHeads Ω N t, Ω 0 ≤ x := by
  induction t with
  | nil _ => simp [relHeads]
  | cons j _ _ _ ihr =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (L.strictMono.monotone (Nat.zero_le j)).trans (Omega_le_theta h.parts.1 L)
    · exact ihr h.parts.2.2.2.1 x hx

theorem RelGood.heads_principal (L : Ladder Ω) {t : RelTrace} (h : RelGood Ω N t) :
    Heads (relHeads Ω N t) := by
  induction t with
  | nil _ => simp [relHeads, Heads]
  | cons _ _ _ _ ihr =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨(L.pos _).trans_le (Omega_le_theta h.parts.1 L), theta_principal h.parts.1 L⟩
    · exact ihr h.parts.2.2.2.1 x hx

theorem separate_of_ladder (L : Ladder Ω) (e : j < k) (hk : k < N)
    (t : theta Ω N j x < Ω (j + 1)) : theta Ω N j x < theta Ω N k y :=
  (t.trans_le (L.strictMono.monotone e)).trans_le (Omega_le_theta hk L)

theorem theta_unique_of_ladder (L : Ladder Ω) (hj : j < N) (hk : k < N)
    (u : theta Ω N j x < Ω (j + 1)) (v : theta Ω N k y < Ω (k + 1))
    (h : theta Ω N j x = theta Ω N k y) : j = k ∧ x = y := by
  rcases lt_trichotomy j k with e | rfl | e
  · exact ((separate_of_ladder L e hk u).ne h).elim
  · exact ⟨rfl, theta_injective hj u v h⟩
  · exact ((separate_of_ladder L e hj v).ne h.symm).elim

/-- Every `RelGood` trace has a canonical descending principal expansion
`(relHeads Ω N t) ++ remParts`, where every element of `remParts` is `< Ω 0`. -/
theorem RelGood.full_parts (L : Ladder Ω) {t : RelTrace} (h : RelGood Ω N t) :
    ∃ l : List O, sumL (relHeads Ω N t ++ l) = relVal Ω N t ∧
      Desc (relHeads Ω N t ++ l) ∧ Heads (relHeads Ω N t ++ l) ∧
      sumL l = relRem t ∧ ∀ x ∈ l, x < Ω 0 := by
  obtain ⟨l, hl_sum, hl_desc, hl_heads⟩ := parts_ex (relRem t)
  have hl_lt : ∀ x ∈ l, x < Ω 0 := fun x hx =>
    ((head_le_sumL hx).trans_eq hl_sum).trans_lt h.rem_lt
  refine ⟨l, ?_, ?_, ?_, hl_sum, hl_lt⟩
  · rw [sumL_append, relVal_eq_sumL_add_rem, hl_sum]
  · rw [Desc, List.pairwise_append]
    exact ⟨h.heads_desc, hl_desc, fun a ha b hb =>
      (hl_lt b hb).le.trans (h.heads_ge_base L a ha)⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.heads_principal L x hx
    · exact hl_heads x hx

theorem RelGood.val_lt_of_heads_lt (L : Ladder Ω) {t : RelTrace} {b : O}
    (h : RelGood Ω N t) (hb : Principal b) (h0 : Ω 0 ≤ b)
    (hh : ∀ x ∈ relHeads Ω N t, x < b) : relVal Ω N t < b := by
  obtain ⟨l, hsum, _, _, _, hlt⟩ := h.full_parts L
  rw [← hsum]
  apply sumL_lt_of hb
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hh x hx
  · exact (hlt x hx).trans_le h0

theorem RelGood.unique (L : Ladder Ω) {t s : RelTrace}
    (vt : RelGood Ω N t) (vs : RelGood Ω N s) (e : relVal Ω N t = relVal Ω N s) :
    t = s := by
  induction t generalizing s with
  | nil r₁ =>
    cases s with
    | nil r₂ => exact congrArg RelTrace.nil e
    | cons j a r =>
      have hge : Ω 0 ≤ relVal Ω N (.cons j a r) :=
        ((L.strictMono.monotone (Nat.zero_le j)).trans (Omega_le_theta vs.parts.1 L)).trans
          le_self_add
      exact (not_lt_of_ge hge (e ▸ vt)).elim
  | cons j a r iha ihr =>
    cases s with
    | nil r₂ =>
      have hge : Ω 0 ≤ relVal Ω N (.cons j a r) :=
        ((L.strictMono.monotone (Nat.zero_le j)).trans (Omega_le_theta vt.parts.1 L)).trans
          le_self_add
      exact (not_lt_of_ge hge (e.symm ▸ vs)).elim
    | cons k b z =>
      obtain ⟨lt, htsum, htdesc, htheads, _, _⟩ := vt.full_parts L
      obtain ⟨ls, hssum, hsdesc, hsheads, _, _⟩ := vs.full_parts L
      have heq := parts_injective htdesc hsdesc htheads hsheads
        (htsum.trans (e.trans hssum.symm))
      simp only [relHeads, List.cons_append] at heq
      obtain ⟨hhead, _⟩ := List.cons.inj heq
      obtain ⟨rfl, hval⟩ := theta_unique_of_ladder L vt.parts.1 vs.parts.1
        (vt.parts.2.1.upper L vt.parts.1) (vs.parts.2.1.upper L vs.parts.1) hhead
      have ha : a = b := iha vt.parts.2.1 vs.parts.2.1 hval
      subst ha
      rw [relVal_cons, relVal_cons] at e
      have hr : r = z := ihr vt.parts.2.2.2.1 vs.parts.2.2.2.1 (add_left_cancel e)
      rw [hr]

/-- Adding a remainder `< Ω 0` to the end of a `RelGood` trace (when `AddIndec (Ω 0)`). -/
def relTraceAddRem (r₀ : O) : RelTrace → RelTrace
  | .nil r => .nil (r + r₀)
  | .cons j a r => .cons j a (relTraceAddRem r₀ r)

theorem relHeads_addRem (r₀ : O) (t : RelTrace) :
    relHeads Ω N (relTraceAddRem r₀ t) = relHeads Ω N t := by
  induction t with
  | nil _ => rfl
  | cons j a r _ ihr => simp [relTraceAddRem, relHeads, ihr]

theorem relVal_addRem (r₀ : O) (t : RelTrace) :
    relVal Ω N (relTraceAddRem r₀ t) = relVal Ω N t + r₀ := by
  induction t with
  | nil r => rfl
  | cons j a r _ ihr => simp [relTraceAddRem, relVal, ihr, add_assoc]

theorem RelGood.addRem (h0 : AddIndec (Ω 0)) {t : RelTrace} (ht : RelGood Ω N t)
    {r₀ : O} (hr₀ : r₀ < Ω 0) : RelGood Ω N (relTraceAddRem r₀ t) := by
  induction t with
  | nil r => exact h0.2 r r₀ ht hr₀
  | cons j a r _ ihr =>
    obtain ⟨hj, ha, hb, hr, hdesc⟩ := ht.parts
    exact ⟨hj, ha, hb, ihr hr, by simpa [relHeads_addRem] using hdesc⟩

/-- Merging two `RelGood` traces: drops the first remainder if the second trace has a head `≥ Ω 0`. -/
noncomputable def relTraceAdd (Ω : ℕ → O) (N : ℕ) : RelTrace → RelTrace → RelTrace
  | t, .nil r₂ => relTraceAddRem r₂ t
  | .nil _, .cons k b z => .cons k b z
  | .cons j a r, .cons k b z =>
    if relHeadV Ω N j a < relHeadV Ω N k b then .cons k b z
    else .cons j a (relTraceAdd Ω N r (.cons k b z))

theorem relTraceAdd_spec (L : Ladder Ω) (h0 : AddIndec (Ω 0)) {t s : RelTrace}
    (ht : RelGood Ω N t) (hs : RelGood Ω N s) :
    RelGood Ω N (relTraceAdd Ω N t s) ∧
      relVal Ω N (relTraceAdd Ω N t s) = relVal Ω N t + relVal Ω N s ∧
      ∀ x ∈ relHeads Ω N (relTraceAdd Ω N t s), x ∈ relHeads Ω N t ∨ x ∈ relHeads Ω N s := by
  induction t with
  | nil r₁ =>
    cases s with
    | nil r₂ =>
      exact ⟨ht.addRem h0 hs, relVal_addRem r₂ (.nil r₁), by simp [relTraceAdd, relTraceAddRem, relHeads]⟩
    | cons k b z =>
      have hk : Principal (relHeadV Ω N k b) :=
        ⟨(L.pos _).trans_le (Omega_le_theta hs.parts.1 L), theta_principal hs.parts.1 L⟩
      have hr₁_lt : r₁ < relHeadV Ω N k b :=
        ht.trans_le ((L.strictMono.monotone (Nat.zero_le k)).trans (Omega_le_theta hs.parts.1 L))
      refine ⟨hs, ?_, fun x hx => Or.inr hx⟩
      rw [relTraceAdd, relVal_nil, relVal_cons, ← add_assoc, hk.2.add_eq_right hr₁_lt]
  | cons j a r _ ihr =>
    cases s with
    | nil r₂ =>
      exact ⟨ht.addRem h0 hs, relVal_addRem r₂ (.cons j a r),
        fun x hx => Or.inl (by simpa [relTraceAdd, relHeads_addRem] using hx)⟩
    | cons k b z =>
      simp only [relTraceAdd]
      split_ifs with hlt
      · have hk : Principal (relHeadV Ω N k b) :=
          ⟨(L.pos _).trans_le (Omega_le_theta hs.parts.1 L), theta_principal hs.parts.1 L⟩
        have h0le : Ω 0 ≤ relHeadV Ω N k b :=
          (L.strictMono.monotone (Nat.zero_le k)).trans (Omega_le_theta hs.parts.1 L)
        have ht_lt : relVal Ω N (.cons j a r) < relHeadV Ω N k b := by
          apply ht.val_lt_of_heads_lt L hk h0le
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hlt
          · exact (ht.parts.2.2.2.2 x hx).trans_lt hlt
        refine ⟨hs, ?_, fun x hx => Or.inr hx⟩
        rw [relVal_cons, ← add_assoc, hk.2.add_eq_right ht_lt]
      · have hle : relHeadV Ω N k b ≤ relHeadV Ω N j a := not_lt.mp hlt
        obtain ⟨hgood, hval, hmem⟩ := ihr ht.parts.2.2.2.1
        refine ⟨⟨ht.parts.1, ht.parts.2.1, ht.parts.2.2.1, hgood, ?_⟩, ?_, ?_⟩
        · intro x hx
          rcases hmem x hx with hx | hx
          · exact ht.parts.2.2.2.2 x hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hle
            · exact (hs.parts.2.2.2.2 x hx).trans hle
        · simp only [relVal_cons, hval, add_assoc]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl List.mem_cons_self
          · rcases hmem x hx with hx | hx
            · exact Or.inl (List.mem_cons_of_mem _ hx)
            · exact Or.inr hx

theorem represented_rel (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hN : 0 < N)
    (h : T Ω N 0 x) : ∃ t, RelGood Ω N t ∧ relVal Ω N t = x := by
  induction h with
  | @lowΩ y hy => exact ⟨.nil y, hy, rfl⟩
  | lowβ hy => exact (not_lt_of_ge zero_le hy).elim
  | add _ _ iha ihb =>
    obtain ⟨t, vt, rfl⟩ := iha
    obtain ⟨s, vs, rfl⟩ := ihb
    obtain ⟨vg, hv, _⟩ := relTraceAdd_spec L h0 vt vs
    exact ⟨relTraceAdd Ω N t s, vg, hv⟩
  | @high j y _ hj hb _ ih =>
    obtain ⟨a, va, rfl⟩ := ih
    exact ⟨relSingle j a, va.letter L hj hb, relVal_single Ω N j a⟩
  | @self y hb _ ih =>
    obtain ⟨a, va, rfl⟩ := ih
    exact ⟨relSingle 0 a, va.letter L hN hb, relVal_single Ω N 0 a⟩

theorem below_threshold_rel (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hN : 0 < N)
    (hx : x < thetaSup Ω N 0) : ∃ t, RelGood Ω N t ∧ relVal Ω N t = x :=
  represented_rel L h0 hN ((T_iff_lt_thetaSup L hN (hx.trans (thetaSup_lt L hN))).mpr hx)

/-! #### Occurrences, Visibility, Parameter Hulls, and Head Comparison -/

inductive RelOuter (i : ℕ) (s : RelTrace) : RelTrace → Prop
  | here {r : RelTrace} : RelOuter i s (.cons i s r)
  | rest {j : ℕ} {a r : RelTrace} : RelOuter i s r → RelOuter i s (.cons j a r)

inductive RelVisible (i : ℕ) (s : RelTrace) : RelTrace → Prop
  | here {r : RelTrace} : RelVisible i s (.cons i s r)
  | rest {j : ℕ} {a r : RelTrace} : RelVisible i s r → RelVisible i s (.cons j a r)
  | inside {j : ℕ} {a r : RelTrace} : i < j → RelVisible i s a → RelVisible i s (.cons j a r)

theorem RelOuter.visible {s t : RelTrace} (h : RelOuter i s t) : RelVisible i s t := by
  induction h with
  | here => exact .here
  | rest _ ih => exact .rest ih

theorem RelOuter.mem_heads {s t : RelTrace} (h : RelOuter i s t) :
    relHeadV Ω N i s ∈ relHeads Ω N t := by
  induction h with
  | here => exact List.mem_cons_self
  | rest _ ih => exact List.mem_cons_of_mem _ ih

theorem RelVisible.valid {s t : RelTrace} (h : RelVisible i s t) (v : RelGood Ω N t) :
    i < N ∧ RelGood Ω N s ∧ relVal Ω N s < Ω (i + 2) := by
  induction h with
  | here => exact ⟨v.parts.1, v.parts.2.1, v.parts.2.2.1⟩
  | rest _ ih => exact ih v.parts.2.2.2.1
  | inside _ _ ih => exact ih v.parts.2.1

theorem RelVisible.good (L : Ladder Ω) {s t : RelTrace} (h : RelVisible i s t)
    (v : RelGood Ω N t) : RelGood Ω N (relSingle i s) :=
  RelGood.letter L (h.valid v).1 (h.valid v).2.1 (h.valid v).2.2

theorem RelVisible.smaller {s t : RelTrace} (h : RelVisible i s t) :
    relWidth (relSingle i s) ≤ relWidth t := by
  induction h with
  | @here r =>
    have w := two_le_relWidth r
    simp only [relSingle, relWidth]
    omega
  | rest _ ih => rw [relWidth]; omega
  | inside _ _ ih => rw [relWidth]; omega

theorem RelVisible.inner {a s t : RelTrace} (h : RelVisible i s t) (ji : j < i)
    (g : RelVisible j a s) : RelVisible j a t := by
  induction h with
  | here => exact .inside ji g
  | rest _ ih => exact .rest ih
  | inside ij _ ih => exact .inside (ji.trans ij) ih

theorem RelOuter.le {s t : RelTrace} (h : RelOuter i s t) :
    relHeadV Ω N i s ≤ relVal Ω N t := by
  rw [relVal_eq_sumL_add_rem]
  exact (head_le_sumL (h.mem_heads (Ω := Ω) (N := N))).trans le_self_add

theorem RelOuter.le_head {s a r : RelTrace} (h : RelOuter i s (.cons j a r))
    (v : RelGood Ω N (.cons j a r)) : relHeadV Ω N i s ≤ relHeadV Ω N j a := by
  cases h with
  | here => exact le_rfl
  | rest h => exact v.parts.2.2.2.2 _ h.mem_heads

theorem head_unique_rel (L : Ladder Ω) {t r a z : RelTrace}
    (v : RelGood Ω N (.cons i t r)) (w : RelGood Ω N (.cons j a z))
    (e : relHeadV Ω N i t = relHeadV Ω N j a) : i = j ∧ t = a := by
  obtain ⟨hi, vt, _⟩ := v.parts
  obtain ⟨hj, va, _⟩ := w.parts
  obtain ⟨rfl, g⟩ := theta_unique_of_ladder L hi hj (vt.upper L hi) (va.upper L hj) e
  exact ⟨rfl, vt.unique L va g⟩

theorem head_lt_value_rel (L : Ladder Ω) {t r a z : RelTrace}
    (v : RelGood Ω N (.cons i t r)) (w : RelGood Ω N (.cons j a z))
    (e : relHeadV Ω N i t < relHeadV Ω N j a) :
    relVal Ω N (.cons i t r) < relVal Ω N (.cons j a z) := by
  have p : Principal (relHeadV Ω N j a) :=
    ⟨(L.pos _).trans_le (Omega_le_theta w.parts.1 L), theta_principal w.parts.1 L⟩
  have h0le : Ω 0 ≤ relHeadV Ω N j a :=
    (L.strictMono.monotone (Nat.zero_le j)).trans (Omega_le_theta w.parts.1 L)
  refine lt_of_lt_of_le (b := relHeadV Ω N j a) ?_ le_self_add
  apply v.val_lt_of_heads_lt L p h0le
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact e
  · exact (v.parts.2.2.2.2 x hx).trans_lt e

theorem head_cases_rel (L : Ladder Ω) {t r a z : RelTrace}
    (v : RelGood Ω N (.cons i t r)) (w : RelGood Ω N (.cons j a z))
    (e : relVal Ω N (.cons i t r) < relVal Ω N (.cons j a z)) :
    relHeadV Ω N i t < relHeadV Ω N j a ∨ (i = j ∧ t = a ∧ relVal Ω N r < relVal Ω N z) := by
  rcases lt_trichotomy (relHeadV Ω N i t) (relHeadV Ω N j a) with l | l | l
  · exact Or.inl l
  · obtain ⟨rfl, rfl⟩ := head_unique_rel L v w l
    rw [relVal_cons, relVal_cons, add_lt_add_iff_left] at e
    exact Or.inr ⟨rfl, rfl, e⟩
  · exact (lt_asymm e (head_lt_value_rel L w v l)).elim

theorem head_rank_le_rel (L : Ladder Ω) {s t : RelTrace} (vi : i < N) (vj : j < N)
    (v : RelGood Ω N t) (l : relHeadV Ω N i s < relHeadV Ω N j t) : i ≤ j :=
  le_of_not_gt fun ji => lt_asymm l (separate_of_ladder L ji vi (v.upper L vj))

theorem param_parts_of_ladder (L : Ladder Ω) (h : C Ω N i 0 b x) :
    ∃ l : List O, sumL l = x ∧ Desc l ∧ Heads l ∧ ∀ a ∈ l, C Ω N i 0 b a := by
  induction h with
  | @lowΩ x e =>
    obtain ⟨l, he, hd, hp⟩ := parts_ex x
    exact ⟨l, he, hd, hp, fun a ha => .lowΩ (((head_le_sumL ha).trans_eq he).trans_lt e)⟩
  | @lowβ x e =>
    obtain ⟨l, he, hd, hp⟩ := parts_ex x
    exact ⟨l, he, hd, hp, fun a ha => .lowβ (((head_le_sumL ha).trans_eq he).trans_lt e)⟩
  | add _ _ u v =>
    obtain ⟨l, el, dl, pl, ul⟩ := u
    obtain ⟨r, er, dr, pr, ur⟩ := v
    refine ⟨merge l r, by rw [merge_sum dl pr, el, er], merge_desc dl dr, ?_, ?_⟩
    · exact fun a ha => (merge_mem ha).elim (pl a) (pr a)
    · exact fun a ha => (merge_mem ha).elim (ul a) (ur a)
  | @high j z ij hj e h _ =>
    refine ⟨[theta Ω N j z], by simp [sumL], by simp, ?_, ?_⟩
    · intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨(L.pos _).trans_le (Omega_le_theta hj L), theta_principal hj L⟩
    · intro a ha
      rw [List.mem_singleton.mp ha]
      exact .high ij hj e h
  | self e _ _ => exact (not_lt_of_ge zero_le e).elim

theorem param_invert_of_ladder (L : Ladder Ω) (ij : i ≤ j) (hj : j < N) (hb : b ≤ Ω (i + 1))
    (t : theta Ω N j x < Ω (j + 1)) (h : C Ω N i 0 b (theta Ω N j x)) :
    theta Ω N j x < b ∨ (i < j ∧ C Ω N i 0 b x) := by
  rcases h.principal_cases (theta_principal hj L) with u | u | ⟨k, y, ik, hk, _, v, u⟩ | ⟨_, u, _⟩
  · exact (u.not_ge ((L.strictMono.monotone ij).trans (Omega_le_theta hj L))).elim
  · exact Or.inl u
  · have q := theta_lt_of_Tp L hk (Wilken2021.lift L ik.le hk hb v)
    obtain ⟨rfl, rfl⟩ := theta_unique_of_ladder L hj hk t q u
    exact Or.inr ⟨ik, v⟩
  · exact (not_lt_of_ge zero_le u).elim

theorem RelGood.param_split (L : Ladder Ω) {a r : RelTrace}
    (v : RelGood Ω N (.cons j a r)) (h : C Ω N i 0 b (relVal Ω N (.cons j a r))) :
    C Ω N i 0 b (relHeadV Ω N j a) ∧ C Ω N i 0 b (relVal Ω N r) := by
  obtain ⟨l, hsum, hdesc, hheads, hl⟩ := param_parts_of_ladder L h
  obtain ⟨lr, hrsum, hrdesc, hrheads, _, _⟩ := v.full_parts L
  have heq := parts_injective hdesc hrdesc hheads hrheads (hsum.trans hrsum.symm)
  subst heq
  simp only [relHeads, List.cons_append] at hl hrsum
  refine ⟨hl _ List.mem_cons_self, ?_⟩
  have htail_sum : sumL (relHeads Ω N r ++ lr) = relVal Ω N r := by
    rw [sumL_cons, relVal_cons] at hrsum
    exact add_left_cancel hrsum
  rw [← htail_sum]
  have hmem : ∀ z ∈ relHeads Ω N r ++ lr, C Ω N i 0 b z :=
    fun z hz => hl z (List.mem_cons_of_mem _ hz)
  clear hsum hdesc hheads hl hrsum hrdesc hrheads htail_sum h v
  generalize relHeads Ω N r ++ lr = zs at hmem ⊢
  induction zs with
  | nil => exact Hull.zero_mem L
  | cons z zs ih =>
    rw [sumL_cons]
    exact Hull.add (hmem z List.mem_cons_self) (ih fun w hw => hmem w (List.mem_cons_of_mem _ hw))

theorem RelVisible.lt_param (L : Ladder Ω) {s t : RelTrace} (g : RelVisible i s t)
    (v : RelGood Ω N t) (hb : b ≤ Ω (i + 1)) (h : C Ω N i 0 b (relVal Ω N t)) :
    relHeadV Ω N i s < b := by
  induction g with
  | here =>
    have u := v.parts
    exact (param_invert_of_ladder L le_rfl u.1 hb (u.2.1.upper L u.1)
      (v.param_split L h).1).resolve_right fun p => lt_irrefl _ p.1
  | rest _ ih => exact ih v.parts.2.2.2.1 (v.param_split L h).2
  | @inside j a r ij _ ih =>
    have u := v.parts
    have q := param_invert_of_ladder L ij.le u.1 hb (u.2.1.upper L u.1) (v.param_split L h).1
    have l := hb.trans (Omega_succ_le_theta_high L ij u.1 (relVal Ω N a))
    exact ih u.2.1 (q.resolve_left l.not_gt).2

theorem RelGood.param (L : Ladder Ω) {t : RelTrace} (v : RelGood Ω N t) (hb : Ω i ≤ b)
    (h : ∀ s, RelVisible i s t → relHeadV Ω N i s < b) : C Ω N i 0 b (relVal Ω N t) := by
  induction t with
  | nil r => exact Hull.lowΩ (v.trans_le (L.strictMono.monotone (Nat.zero_le i)))
  | cons j a r iha ihr =>
    obtain ⟨hj, va, q, vr, _⟩ := v.parts
    refine Hull.add ?_ (ihr vr fun s g => h s (.rest g))
    rcases lt_trichotomy i j with ij | rfl | ji
    · exact Hull.high ij hj q (iha va fun s g => h s (.inside ij g))
    · exact Hull.lowβ (h a .here)
    · exact Hull.lowβ (((va.upper L hj).trans_le (L.strictMono.monotone ji)).trans_le hb)

theorem visible_lt_of_lt_rel (L : Ladder Ω) {a s t : RelTrace} (hi : i < N)
    (v : RelGood Ω N s) (w : RelGood Ω N t)
    (l : relVal Ω N s < relVal Ω N t) (e : relHeadV Ω N i s < relHeadV Ω N i t)
    (g : RelVisible i a s) : relHeadV Ω N i a < relHeadV Ω N i t := by
  have u := v.upper L hi
  have q := w.upper L hi
  exact g.lt_param L v q.le (mem_param_hull hi L le_rfl q.le (theta_spec hi q).2.1
    ((theta_lt_theta_iff hi l u q).mp e))

theorem visible_ge_of_gt_rel (L : Ladder Ω) {s t : RelTrace} (hi : i < N)
    (v : RelGood Ω N s) (w : RelGood Ω N t)
    (l : relVal Ω N t < relVal Ω N s) (e : relHeadV Ω N i s < relHeadV Ω N i t) :
    ∃ a, RelVisible i a t ∧ relHeadV Ω N i s ≤ relHeadV Ω N i a := by
  by_contra! h
  have p := w.param L (Omega_le_theta hi L) h
  exact lt_asymm e (theta_lt_theta hi l (v.upper L hi) (p.mono zero_le le_rfl) (w.upper L hi))

end RelativeTraces

/-! ### Section 2: Relative Play, Support, Tightening, Reflection, and Cofinal Lifting -/

section RelativePlay

variable {τ : O} {N i j k n m : ℕ} {A B : ℕ → O} {u v c d e x y z : O}
variable {t s r a : RelTrace}

def relInstall (A : ℕ → O) (j : ℕ) (c : O) (k : ℕ) : O := if k = j then c else A k

theorem relInstall_same (A : ℕ → O) (i : ℕ) (c : O) : relInstall A i c i = c := if_pos rfl
theorem relInstall_before (ki : k < i) : relInstall A i c k = A k := if_neg ki.ne

theorem relInstall_original (A : ℕ → O) (j : ℕ) : relInstall A j (A j) = A := by
  funext k
  rcases eq_or_ne k j with rfl | kj
  · exact relInstall_same ..
  · exact if_neg kj

def RelLinks (τ : O) (A : ℕ → O) (j : ℕ) (c : O) : Prop :=
  ∀ k < j, A k < c ∧ rel2 τ (A k) c

def RelOrdered (A : ℕ → O) (i : ℕ) : Prop := ∀ j < i, ∀ k < j, A k < A j

theorem RelOrdered.lower (p : RelOrdered A i) (ji : j ≤ i) : RelOrdered A j :=
  fun k kj => p k (kj.trans_le ji)

theorem RelOrdered.install (p : RelOrdered A i) (ji : j ≤ i) (h : RelLinks τ A j c) :
    RelOrdered (relInstall A j c) (j + 1) := by
  intro k hk l lk
  rw [relInstall_before (show l < j by omega)]
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | kj
  · rw [relInstall_same]
    exact (h _ lk).1
  · rw [relInstall_before kj]
    exact p k (kj.trans_le ji) l lk

inductive RelPlay (τ : O) : (ℕ → O) → ℕ → RelTrace → O → O → Prop
  | nil0 {A : ℕ → O} {i : ℕ} {u y : O} : u ≤ y → RelPlay τ A i (.nil 0) u y
  | nilPos {A : ℕ → O} {i : ℕ} {r u c y : O} :
      0 < r → r < τ → u < c → τ ∣ c → c + r ≤ y → RelPlay τ A i (.nil r) u y
  | cons {A : ℕ → O} {i j : ℕ} {a r : RelTrace} {u c e d y : O} :
      j ≤ i → u < c → RelLinks τ A j c → RelPlay τ (relInstall A j c) (j + 1) a c e →
      e < d → c + τ ≤ d → rel1 τ c d → RelPlay τ A i r d y →
      RelPlay τ A i (.cons j a r) u y

theorem RelPlay.le (h : RelPlay τ A i t u y) : u ≤ y := by
  induction h with
  | nil0 l => exact l
  | nilPos _ _ uc _ cy => exact uc.le.trans (le_self_add.trans cy)
  | cons _ uc _ _ ed _ _ _ va vr => exact (uc.le.trans va).trans (ed.le.trans vr)

theorem RelPlay.weaken (h : RelPlay τ A i t u y) (l : v ≤ u) : RelPlay τ A i t v y := by
  cases h with
  | nil0 q => exact .nil0 (l.trans q)
  | nilPos hr hrt uc dv cy => exact .nilPos hr hrt (l.trans_lt uc) dv cy
  | cons ji uc lk arg ed ct row rest => exact .cons ji (l.trans_lt uc) lk arg ed ct row rest

theorem RelPlay.extend_right (h : RelPlay τ A i t u y) (l : y ≤ z) : RelPlay τ A i t u z := by
  induction h with
  | nil0 q => exact .nil0 (q.trans l)
  | nilPos hr hrt uc dv cy => exact .nilPos hr hrt uc dv (cy.trans l)
  | cons ji uc lk arg ed ct row _ _ ihr => exact .cons ji uc lk arg ed ct row (ihr l)

theorem RelPlay.congr (h : RelPlay τ A i t u y) (l : ∀ k < i, A k = B k) :
    RelPlay τ B i t u y := by
  induction h generalizing B with
  | nil0 q => exact .nil0 q
  | nilPos hr hrt uc dv cy => exact .nilPos hr hrt uc dv cy
  | @cons A i j a r u c e d y ji uc lk _ ed ct row _ va vr =>
    refine .cons ji uc ?_ (va ?_) ed ct row (vr l)
    · intro k kj
      rw [← l k (kj.trans_le ji)]
      exact lk k kj
    · intro k kj
      rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl | kj
      · rw [relInstall_same, relInstall_same]
      · rw [relInstall_before kj, relInstall_before kj, l k (kj.trans_le ji)]

theorem RelPlay.prepend (q : RelPlay τ A j (relSingle j a) u d) (ji : j ≤ i)
    (w : RelPlay τ A i r d y) : RelPlay τ A i (.cons j a r) u y := by
  cases q with
  | cons _ uc lk arg ed ct row tail =>
    exact .cons ji uc lk arg ed ct row (w.weaken tail.le)

theorem RelPlay.visible (h : RelPlay τ A i t u y) (g : RelVisible j s t) :
    ∃ v w, u ≤ v ∧ w ≤ y ∧ RelPlay τ A j (relSingle j s) v w := by
  induction h with
  | nil0 => cases g
  | nilPos => cases g
  | @cons A i k a r u c e d y ki uc lk arg ed ct row tail va vr =>
    cases g with
    | here => exact ⟨u, d, le_rfl, tail.le, .cons le_rfl uc lk arg ed ct row (.nil0 le_rfl)⟩
    | rest g =>
      obtain ⟨v, w, dv, wy, pl⟩ := vr g
      exact ⟨v, w, ((uc.le.trans arg.le).trans ed.le).trans dv, wy, pl⟩
    | inside jk g =>
      obtain ⟨v, w, cv, we, pl⟩ := va g
      refine ⟨v, w, uc.le.trans cv, (we.trans ed.le).trans tail.le, ?_⟩
      exact pl.congr fun l lj => relInstall_before (lj.trans jk)

theorem RelPlay.add_base_le_end (hτ : 0 < τ) (h : RelPlay τ A i t u y)
    (hu : τ ∣ u) (hpos : t ≠ .nil 0) : u + τ ≤ y := by
  cases h with
  | nil0 => exact (hpos rfl).elim
  | @nilPos _ _ r _ c _ hr _ uc dv cy =>
    rcases hu with ⟨q₁, rfl⟩
    rcases dv with ⟨q₂, rfl⟩
    have hq : q₁ < q₂ := by
      by_contra hge
      exact (not_le_of_gt uc) (mul_le_mul_right (not_lt.mp hge) τ)
    have hstep : τ * q₁ + τ ≤ τ * q₂ := by
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.succ_le_of_lt hq) τ
    exact hstep.trans (le_self_add.trans cy)
  | @cons _ _ _ _ _ _ c e d _ _ uc _ arg ed _ row tail =>
    have dv : τ ∣ c := proper_rel1_dvd hτ (arg.le.trans_lt ed) row
    rcases hu with ⟨q₁, rfl⟩
    rcases dv with ⟨q₂, rfl⟩
    have hq : q₁ < q₂ := by
      by_contra hge
      exact (not_le_of_gt uc) (mul_le_mul_right (not_lt.mp hge) τ)
    have hstep : τ * q₁ + τ ≤ τ * q₂ := by
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.succ_le_of_lt hq) τ
    exact hstep.trans ((arg.le.trans ed.le).trans tail.le)

/-! #### `τ`-closure, Support, Tightening, and Transport under `IsRhoCovering` -/

noncomputable def rhoClose (τ : O) (S : Finset O) : Finset O :=
  S ∪ S.image (fOp τ 0)

theorem subset_rhoClose (τ : O) (S : Finset O) : S ⊆ rhoClose τ S :=
  Finset.subset_union_left

theorem rhoClose_closed (hτ : 0 < τ) (S : Finset O) :
    IsRhoClosed τ (↑(rhoClose τ S) : Set O) := by
  refine (lemma_2_2_3_f0 hτ).2 ?_
  intro x hx
  have hx' : x ∈ rhoClose τ S := Finset.mem_coe.mp hx
  rcases Finset.mem_union.mp hx' with hS | hImg
  · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS))
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hImg
    have hdvd : τ ∣ fOp τ 0 s := by rw [fOp_zero]; exact dvd_mul_right τ _
    rw [(fOp_zero_eq_self_iff_dvd hτ).2 hdvd]
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))

theorem rhoClose_le (h : ∀ x ∈ S, x ≤ b) : ∀ x ∈ rhoClose τ S, x ≤ b := by
  intro x hx
  rcases Finset.mem_union.mp hx with hS | hImg
  · exact h x hS
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hImg
    exact (fOp_zero_le τ s).trans (h s hs)

theorem rhoClose_lt (h : ∀ x ∈ S, x < b) : ∀ x ∈ rhoClose τ S, x < b := by
  intro x hx
  rcases Finset.mem_union.mp hx with hS | hImg
  · exact h x hS
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hImg
    exact (fOp_zero_le τ s).trans_lt (h s hs)

theorem rhoClose_gt_of_dvd (hτ : 0 < τ) (hc : τ ∣ c) (h : ∀ x ∈ S, c ≤ x) :
    ∀ x ∈ rhoClose τ S, c ≤ x := by
  intro x hx
  rcases Finset.mem_union.mp hx with hS | hImg
  · exact h x hS
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hImg
    have hcs := h s hs
    rcases hc with ⟨q, rfl⟩
    rw [fOp_zero]
    have hq : q ≤ s / τ := by
      by_contra hlt
      have h1 : s / τ + 1 ≤ q := Order.succ_le_of_lt (not_le.mp hlt)
      have h2 : s < τ * (s / τ + 1) := by
        rw [mul_add_one]
        calc s = τ * (s / τ) + rem τ s := (div_add_rem τ s).symm
          _ < τ * (s / τ) + τ := (add_lt_add_iff_left _).mpr (rem_lt hτ s)
      exact (not_le_of_gt (h2.trans_le (mul_le_mul_right h1 τ))) hcs
    exact mul_le_mul_right hq τ

noncomputable def relAnchors (A : ℕ → O) (i : ℕ) : Finset O :=
  Finset.image A (Finset.range i)

theorem mem_relAnchors (A : ℕ → O) (ki : k < i) : A k ∈ relAnchors A i :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr ki)

theorem relAnchors_lt (p : ∀ k < i, A k < c) : ∀ x ∈ relAnchors A i, x < c := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  exact p k (Finset.mem_range.mp hk)

private theorem dvd_add_le_iff_lt_fOp_zero (hτ : 0 < τ) (hc : τ ∣ c) :
    c + τ ≤ d ↔ c < fOp τ 0 d := by
  rcases hc with ⟨q, rfl⟩
  rw [fOp_zero, ← mul_add_one]
  constructor
  · intro h
    have hq : q + 1 ≤ d / τ := by
      by_contra hlt
      have h1 : d / τ + 1 ≤ q + 1 := Order.succ_le_of_lt (not_le.mp hlt)
      have h2 : d < τ * (d / τ + 1) := by
        rw [mul_add_one]
        calc d = τ * (d / τ) + rem τ d := (div_add_rem τ d).symm
          _ < τ * (d / τ) + τ := (add_lt_add_iff_left _).mpr (rem_lt hτ d)
      exact (not_le_of_gt (h2.trans_le (mul_le_mul_right h1 τ))) h
    exact (mul_lt_mul_iff_right₀ hτ).mpr ((lt_add_one q).trans_le hq)
  · intro h
    have hq : q < d / τ := by
      by_contra hge
      exact (not_le_of_gt h) (mul_le_mul_right (not_lt.mp hge) τ)
    exact (mul_le_mul_right (Order.succ_le_of_lt hq) τ).trans
      (by rw [← fOp_zero]; exact fOp_zero_le τ d)

private theorem covering_preserves_dvd {Z : Set O} {h : O → O} (hτ : 0 < τ)
    (hcov : IsRhoCovering τ (rel1 τ) (rel2 τ) Z h) {c : O} (hc : c ∈ Z) (hdvd : τ ∣ c) :
    τ ∣ h c := by
  have h0 : c + 0 ∈ Z := by simpa using hc
  exact ((lemma_2_4_tfae hτ hcov.1 hcov.2.1.1).1.mp hcov.2.1 c 0 hdvd hτ h0).2

private theorem covering_preserves_add_rem {Z : Set O} {h : O → O} (hτ : 0 < τ)
    (hcov : IsRhoCovering τ (rel1 τ) (rel2 τ) Z h) {c r : O} (hr : r < τ)
    (hdvd : τ ∣ c) (hcr : c + r ∈ Z) : h (c + r) = h c + r :=
  ((lemma_2_4_tfae hτ hcov.1 hcov.2.1.1).1.mp hcov.2.1 c r hdvd hr hcr).1

private theorem covering_preserves_add_base_le {Z : Set O} {h : O → O} (hτ : 0 < τ)
    (hcov : IsRhoCovering τ (rel1 τ) (rel2 τ) Z h) {c d : O}
    (hc : c ∈ Z) (hd : d ∈ Z) (hdvd : τ ∣ c) (hct : c + τ ≤ d) :
    h c + τ ≤ h d := by
  have hcl : fOp τ 0 d ∈ Z := (lemma_2_2_3_f0 hτ).1 hcov.1 d hd
  have hlt : c < fOp τ 0 d := (dvd_add_le_iff_lt_fOp_zero hτ hdvd).1 hct
  have hlt' : h c < h (fOp τ 0 d) := hcov.2.1.1 hc hcl hlt
  have hfeq : h (fOp τ 0 d) = fOp τ 0 (h d) := by
    have := (hcov.2.1.2 d hd (fOp τ 0 d) hcl 0 hτ).1 rfl
    exact this.symm
  rw [hfeq] at hlt'
  exact (dvd_add_le_iff_lt_fOp_zero hτ (covering_preserves_dvd hτ hcov hc hdvd)).2 hlt'

private theorem covering_mono {Z : Set O} {h : O → O}
    (hcov : IsRhoCovering τ (rel1 τ) (rel2 τ) Z h) {a b : O}
    (ha : a ∈ Z) (hb : b ∈ Z) (hab : a ≤ b) : h a ≤ h b :=
  hcov.2.1.1.monotoneOn ha hb hab

/-- Finite support of a `RelPlay`, transportable along any `IsRhoCovering`. -/
def ValidRelPlay (τ : O) (A : ℕ → O) (i : ℕ) (t : RelTrace) (u y : O) (S : Finset O) : Prop :=
  u ∈ S ∧ y ∈ S ∧ (∀ s ∈ S, s ≤ y) ∧
    ∀ (Z : Set O) (h : O → O), IsRhoCovering τ (rel1 τ) (rel2 τ) Z h →
      (∀ s ∈ S, s ∈ Z) → (∀ k < i, A k ∈ Z) →
      RelPlay τ (fun k => h (A k)) i t (h u) (h y)

theorem RelPlay.support (hτ : 0 < τ) (p : RelPlay τ A i t u y) :
    ∃ S : Finset O, ValidRelPlay τ A i t u y S := by
  induction p with
  | @nil0 A i u y uy =>
    refine ⟨{u, y}, by simp, by simp, ?_, ?_⟩
    · intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs
      · exact uy
      · rw [Finset.mem_singleton.mp hs]
    · intro Z h hcov hS _
      exact .nil0 (covering_mono hcov (hS u (by simp)) (hS y (by simp)) uy)
  | @nilPos A i r u c y hr hrt uc dv cy =>
    refine ⟨{u, c, c + r, y}, by simp, by simp, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact uc.le.trans (le_self_add.trans cy)
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact le_self_add.trans cy
        · rcases Finset.mem_insert.mp hs with rfl | hs
          · exact cy
          · rw [Finset.mem_singleton.mp hs]
    · intro Z h hcov hS _
      have huZ := hS u (by simp)
      have hcZ := hS c (by simp)
      have hcrZ := hS (c + r) (by simp)
      have hyZ := hS y (by simp)
      refine .nilPos hr hrt (hcov.2.1.1 huZ hcZ uc)
        (covering_preserves_dvd hτ hcov hcZ dv) ?_
      rw [← covering_preserves_add_rem hτ hcov hrt dv hcrZ]
      exact covering_mono hcov hcrZ hyZ cy
  | @cons A i j a r u c e d y ji uc lk arg ed ct row tail iha ihr =>
    obtain ⟨Sa, hSa_u, hSa_y, hSa_le, hSa_mv⟩ := iha
    obtain ⟨Sr, hSr_u, hSr_y, hSr_le, hSr_mv⟩ := ihr
    have hd_le : d ≤ y := tail.le
    have hc_le : c ≤ y := (arg.le.trans ed.le).trans hd_le
    refine ⟨insert u (insert c (Sa ∪ Sr)), by simp, ?_, ?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hSr_y))
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact uc.le.trans hc_le
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hc_le
        · rcases Finset.mem_union.mp hs with hs | hs
          · exact (hSa_le s hs).trans (ed.le.trans hd_le)
          · exact hSr_le s hs
    · intro Z h hcov hS hA
      have huZ : u ∈ Z := hS u (by simp)
      have hcZ : c ∈ Z := hS c (by simp)
      have hSaZ : ∀ s ∈ Sa, s ∈ Z := fun s hs =>
        hS s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)))
      have hSrZ : ∀ s ∈ Sr, s ∈ Z := fun s hs =>
        hS s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hs)))
      have heZ : e ∈ Z := hSaZ e hSa_y
      have hdZ : d ∈ Z := hSrZ d hSr_u
      have hdvd : τ ∣ c := proper_rel1_dvd hτ (arg.le.trans_lt ed) row
      have hlk : RelLinks τ (fun k => h (A k)) j (h c) := fun k kj =>
        ⟨hcov.2.1.1 (hA k (kj.trans_le ji)) hcZ (lk k kj).1,
         (hcov.2.2 _ (hA k (kj.trans_le ji)) _ hcZ).2 (lk k kj).2⟩
      have harg0 := hSa_mv Z h hcov hSaZ (fun k kj => by
        rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl | kj
        · rw [relInstall_same]; exact hcZ
        · rw [relInstall_before kj]; exact hA k (kj.trans_le ji))
      have harg : RelPlay τ (relInstall (fun k => h (A k)) j (h c)) (j + 1) a (h c) (h e) :=
        harg0.congr fun k kj => by
          rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl | kj
          · rw [relInstall_same, relInstall_same]
          · rw [relInstall_before kj, relInstall_before kj]
      exact .cons ji (hcov.2.1.1 huZ hcZ uc) hlk harg (hcov.2.1.1 heZ hdZ ed)
        (covering_preserves_add_base_le hτ hcov hcZ hdZ hdvd ct)
        ((hcov.2.2 _ hcZ _ hdZ).1 row) (hSr_mv Z h hcov hSrZ hA)

theorem RelPlay.reflect (hτ : 0 < τ) (p : RelPlay τ A i t u y) (row : rel1 τ c d)
    (an : ∀ k < i, A k < c) (uc : u < c) (yd : y < d) :
    ∃ x < c, RelPlay τ A i t u x := by
  rcases (rel1_le row).eq_or_lt with rfl | cd
  · exact ⟨y, yd, p⟩
  · obtain ⟨S, _, hyS, hSle, hSmv⟩ := p.support hτ
    let Z := rhoClose τ (insert u (relAnchors A i) ∪ S)
    let X := Z.filter (· < c)
    let Y := Z.filter (c ≤ ·)
    have hXY : X ∪ Y = Z := by
      ext z; simp only [X, Y, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hz =>
        (lt_or_ge z c).elim (fun h => Or.inl ⟨hz, h⟩) (fun h => Or.inr ⟨hz, h⟩)⟩
    have hcl : IsRhoClosed τ (↑(X ∪ Y) : Set O) := by
      rw [hXY]; exact rhoClose_closed hτ _
    have hXlt : ∀ x ∈ X, x < c := fun x hx => (Finset.mem_filter.mp hx).2
    have hYbd : ∀ y' ∈ Y, c ≤ y' ∧ y' < d := by
      intro y' hy'
      refine ⟨(Finset.mem_filter.mp hy').2, ?_⟩
      refine rhoClose_lt (b := d) ?_ y' (Finset.mem_filter.mp hy').1
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact uc.trans cd
        · exact (relAnchors_lt an s hs).trans cd
      · exact (hSle s hs).trans_lt yd
    obtain ⟨h, ⟨hcov, hfix⟩, _, hYlt, _⟩ := (rel1_spec.mp row).2 X Y hXlt hYbd hcl
    have hZsub : ∀ s ∈ S, s ∈ (↑(X ∪ Y) : Set O) := fun s hs => by
      rw [hXY]; exact Finset.mem_coe.mpr (subset_rhoClose τ _ (Finset.mem_union_right _ hs))
    have huX : u ∈ X := Finset.mem_filter.mpr
      ⟨subset_rhoClose τ _ (Finset.mem_union_left _ (Finset.mem_insert_self ..)), uc⟩
    have hAX : ∀ k < i, A k ∈ X := fun k ki => Finset.mem_filter.mpr
      ⟨subset_rhoClose τ _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_relAnchors A ki))),
       an k ki⟩
    have hpl := hSmv (↑(X ∪ Y) : Set O) h hcov hZsub
      (fun k ki => Finset.mem_coe.mpr (Finset.mem_union_left _ (hAX k ki)))
    rw [hfix u huX] at hpl
    have hpl' : RelPlay τ A i t u (h y) := hpl.congr fun k ki => hfix (A k) (hAX k ki)
    refine ⟨h y, ?_, hpl'⟩
    have hyZ : y ∈ Z := subset_rhoClose τ _ (Finset.mem_union_right _ hyS)
    rcases lt_or_ge y c with hyc | hcy
    · rw [hfix y (Finset.mem_filter.mpr ⟨hyZ, hyc⟩)]; exact hyc
    · exact hYlt y (Finset.mem_filter.mpr ⟨hyZ, hcy⟩)

/-! #### Tightening `RelPlay` for Finite-Type Pigeonhole & `RelCof.lift` -/

def traceRems : RelTrace → Finset O
  | .nil r => {0, r}
  | .cons _ a r => traceRems a ∪ (traceRems a).image (· + 1) ∪ traceRems r

theorem zero_mem_traceRems (t : RelTrace) : (0 : O) ∈ traceRems t := by
  induction t with
  | nil _ => simp [traceRems]
  | cons _ a _ iha _ =>
    exact Finset.mem_union_left _ (Finset.mem_union_left _ iha)

def relPlayBound : RelTrace → ℕ
  | .nil _ => 2
  | .cons _ a r => 3 + relPlayBound a + relPlayBound r

private theorem rem_mul_add {τ q r : O} (hτ : 0 < τ) (hr : r < τ) :
    rem τ (τ * q + r) = r := by
  have hdiv : (τ * q + r) / τ = q := by
    rw [Ordinal.mul_add_div _ hτ.ne', Ordinal.div_eq_zero_of_lt hr, add_zero]
  have hEq : τ * q + rem τ (τ * q + r) = τ * q + r := by
    have := div_add_rem τ (τ * q + r)
    rwa [hdiv] at this
  exact add_left_cancel hEq

private theorem rem_add_one_of_lt {τ x d : O} (hτ : 0 < τ)
    (hd0 : fOp τ 0 d ≤ x) (hxd : x < d) : rem τ (x + 1) = rem τ x + 1 := by
  have hd_eq : fOp τ 0 d + rem τ d = d := by rw [fOp_zero]; exact div_add_rem τ d
  have hrem_d : rem τ d < τ := rem_lt hτ d
  set q := d / τ
  have hd0' : τ * q ≤ x := by rwa [fOp_zero] at hd0
  have hsub_lt : x - τ * q < rem τ d := by
    have h1 : fOp τ 0 d + (x - fOp τ 0 d) = x := Ordinal.add_sub_cancel_of_le hd0
    rw [← h1] at hxd
    conv_rhs at hxd => rw [← hd_eq]
    have := (add_lt_add_iff_left (fOp τ 0 d)).mp hxd
    simpa [fOp_zero] using this
  have hx_eq : x = τ * q + (x - τ * q) := (Ordinal.add_sub_cancel_of_le hd0').symm
  have hrx : rem τ x = x - τ * q := by
    have hlt1 : x - τ * q < τ := hsub_lt.trans hrem_d
    conv_lhs => rw [hx_eq]
    exact rem_mul_add hτ hlt1
  have hlt2 : (x - τ * q) + 1 < τ := (Order.succ_le_of_lt hsub_lt).trans_lt hrem_d
  have hx1_eq : x + 1 = τ * q + ((x - τ * q) + 1) := by rw [← add_assoc, ← hx_eq]
  rw [hrx, hx1_eq]
  exact rem_mul_add hτ hlt2

/-- Tight support strictly above `u`: for any `RelPlay τ A i t u y`, produces a `τ`-closed finite
set `S` strictly above `u` (`∀ s ∈ S, u < s ∧ s ≤ y ∧ rem τ s ∈ traceRems t`) with
`S.card ≤ relPlayBound t`, such that any `IsRhoCovering` mapping `S` above `u'` transports the
play to start at `u'` and end at `max(u', max(h '' S))` (specifically at `h y'` when `S` is
nonempty). -/
theorem RelPlay.tight_support (hτ : 0 < τ) (p : RelPlay τ A i t u y) :
    ∃ (y' : O) (S : Finset O), u ≤ y' ∧ y' ≤ y ∧ (S = ∅ → y' = u) ∧ (S.Nonempty → y' ∈ S) ∧
      IsRhoClosed τ (↑S : Set O) ∧ S.card ≤ relPlayBound t ∧
      (∀ s ∈ S, u < s ∧ s ≤ y' ∧ rem τ s ∈ traceRems t) ∧
      ∀ (Z : Set O) (h : O → O) (u' : O), IsRhoCovering τ (rel1 τ) (rel2 τ) Z h →
        (∀ s ∈ S, s ∈ Z) → (∀ k < i, A k ∈ Z) → (∀ s ∈ S, u' < h s) →
        RelPlay τ (fun k => h (A k)) i t u' (if S.Nonempty then h y' else u') := by
  induction p with
  | @nil0 A i u y uy =>
    refine ⟨u, ∅, le_rfl, uy, fun _ => rfl, fun h => (Finset.not_nonempty_empty h).elim,
      by simp [IsRhoClosed], by simp [relPlayBound], by simp, ?_⟩
    intro Z h u' _ _ _ _
    simp only [Finset.not_nonempty_empty, ↓reduceIte]
    exact .nil0 le_rfl
  | @nilPos A i r u c y hr hrt uc dv cy =>
    let S : Finset O := {c, c + r}
    have hcrf : fOp τ 0 (c + r) = c := by
      rcases dv with ⟨q, rfl⟩
      rw [fOp_zero, Ordinal.mul_add_div _ hτ.ne', Ordinal.div_eq_zero_of_lt hrt, add_zero]
    have hScl : IsRhoClosed τ (↑S : Set O) := by
      refine (lemma_2_2_3_f0 hτ).2 ?_
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · rw [(fOp_zero_eq_self_iff_dvd hτ).2 dv]; exact Finset.mem_coe.mpr (by simp [S])
      · rw [Finset.mem_singleton.mp hx, hcrf]; exact Finset.mem_coe.mpr (by simp [S])
    have hScard : S.card ≤ 2 := by
      have := Finset.card_insert_le c ({c + r} : Finset O); simpa [S] using this
    have hSne : S.Nonempty := ⟨c, by simp [S]⟩
    refine ⟨c + r, S, uc.le.trans le_self_add, cy, fun h => (hSne.ne_empty h).elim,
      fun _ => by simp [S], hScl, hScard, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨uc, le_self_add, ((rem_eq_zero_iff_dvd hτ).2 dv) ▸ zero_mem_traceRems _⟩
      · rw [Finset.mem_singleton.mp hs]
        have hremr : rem τ (c + r) = r := by
          rcases dv with ⟨q, rfl⟩
          exact rem_mul_add hτ hrt
        refine ⟨uc.trans_le le_self_add, le_rfl, ?_⟩
        rw [hremr]; simp [traceRems]
    · intro Z h u' hcov hS _ hu'
      simp only [hSne, ↓reduceIte]
      have hcZ : c ∈ Z := hS c (by simp [S])
      have hcrZ : c + r ∈ Z := hS (c + r) (by simp [S])
      refine .nilPos hr hrt (hu' c (by simp [S])) (covering_preserves_dvd hτ hcov hcZ dv) ?_
      rw [covering_preserves_add_rem hτ hcov hrt dv hcrZ]
  | @cons A i j a r u c e d y ji uc lk arg ed ct row tail iha ihr =>
    have hdvd : τ ∣ c := proper_rel1_dvd hτ (arg.le.trans_lt ed) row
    obtain ⟨e', Sa, hce', he'e, hSa_emp, hSa_ne, hSa_cl, hSa_card, hSa_bd, hSa_mv⟩ := iha
    obtain ⟨y', Sr, hdy', hy'y, hSr_emp, hSr_ne, hSr_cl, hSr_card, hSr_bd, hSr_mv⟩ := ihr
    have he'_lt : e' < d := he'e.trans_lt ed
    have htight_d : ∃ d', e' < d' ∧ d' ≤ d ∧ c + τ ≤ d' ∧ rel1 τ c d' ∧
        rem τ d' ∈ traceRems a ∪ (traceRems a).image (· + 1) := by
      by_cases hlt : e' < fOp τ 0 d
      · refine ⟨fOp τ 0 d, hlt, fOp_zero_le τ d, ?_, ?_, ?_⟩
        · have hcf : c < fOp τ 0 d := (dvd_add_le_iff_lt_fOp_zero hτ hdvd).1 ct
          rcases hdvd with ⟨q, rfl⟩
          rw [fOp_zero] at hcf ⊢
          have hq : q < d / τ := by
            by_contra hge
            exact (not_le_of_gt hcf) (mul_le_mul_right (not_lt.mp hge) τ)
          rw [← mul_add_one]
          exact mul_le_mul_right (Order.succ_le_of_lt hq) τ
        · exact relative_first_between ((dvd_add_le_iff_lt_fOp_zero hτ hdvd).1 ct).le
            (fOp_zero_le τ d) row
        · have hrem0 : rem τ (fOp τ 0 d) = 0 :=
            (rem_eq_zero_iff_dvd hτ).2 (by rw [fOp_zero]; exact dvd_mul_right τ _)
          refine Finset.mem_union_left _ ?_
          rw [hrem0]; exact zero_mem_traceRems a
      · have hd0_le : fOp τ 0 d ≤ e' := not_lt.mp hlt
        refine ⟨e' + 1, lt_add_one e', Order.succ_le_of_lt he'_lt, ?_, ?_, ?_⟩
        · have hcf : c < fOp τ 0 d := (dvd_add_le_iff_lt_fOp_zero hτ hdvd).1 ct
          rcases hdvd with ⟨q, rfl⟩
          rw [fOp_zero] at hcf hd0_le
          have hq : q < d / τ := by
            by_contra hge
            exact (not_le_of_gt hcf) (mul_le_mul_right (not_lt.mp hge) τ)
          have h1 : τ * q + τ ≤ τ * (d / τ) := by
            rw [← mul_add_one]
            exact mul_le_mul_right (Order.succ_le_of_lt hq) τ
          exact h1.trans (hd0_le.trans (lt_add_one e').le)
        · exact relative_first_between
            (((dvd_add_le_iff_lt_fOp_zero hτ hdvd).1 ct).le.trans (hd0_le.trans (lt_add_one e').le))
            (Order.succ_le_of_lt he'_lt) row
        · rw [rem_add_one_of_lt hτ hd0_le he'_lt]
          have he'_rem : rem τ e' ∈ traceRems a := by
            by_cases hne : Sa.Nonempty
            · exact (hSa_bd e' (hSa_ne hne)).2.2
            · rw [hSa_emp (Finset.not_nonempty_iff_eq_empty.mp hne)]
              exact ((rem_eq_zero_iff_dvd hτ).2 hdvd) ▸ zero_mem_traceRems a
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he'_rem)
    obtain ⟨d', he'd', hd'd, hct', hrow', hd'_rem⟩ := htight_d
    let baseS : Finset O := {c, d', fOp τ 0 d'}
    let S : Finset O := baseS ∪ Sa ∪ Sr
    have hbase_cl : IsRhoClosed τ (↑baseS : Set O) := by
      refine (lemma_2_2_3_f0 hτ).2 ?_
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · rw [(fOp_zero_eq_self_iff_dvd hτ).2 hdvd]; exact Finset.mem_coe.mpr (by simp [baseS])
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_coe.mpr (by simp [baseS])
        · rw [Finset.mem_singleton.mp hx]
          have hd0 : τ ∣ fOp τ 0 d' := by rw [fOp_zero]; exact dvd_mul_right τ _
          rw [(fOp_zero_eq_self_iff_dvd hτ).2 hd0]; exact Finset.mem_coe.mpr (by simp [baseS])
    have hScl : IsRhoClosed τ (↑S : Set O) := by
      rw [Finset.coe_union, Finset.coe_union]
      exact lemma_2_2_4_union (lemma_2_2_4_union hbase_cl hSa_cl) hSr_cl
    have hScard : S.card ≤ 3 + relPlayBound a + relPlayBound r := by
      have h1a : baseS.card ≤ ({d', fOp τ 0 d'} : Finset O).card + 1 := Finset.card_insert_le ..
      have h1b : ({d', fOp τ 0 d'} : Finset O).card ≤ ({fOp τ 0 d'} : Finset O).card + 1 :=
        Finset.card_insert_le ..
      simp only [Finset.card_singleton] at h1b
      have h1 : baseS.card ≤ 3 := by omega
      have h2 := Finset.card_union_le (baseS ∪ Sa) Sr
      have h3 := Finset.card_union_le baseS Sa
      dsimp only [S]
      omega
    have hSne : S.Nonempty := ⟨c, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [baseS]))⟩
    let yFin : O := if Sr.Nonempty then y' else d'
    have hd'_le_yFin : d' ≤ yFin := by
      dsimp only [yFin]
      split_ifs with hne
      · exact hd'd.trans hdy'
      · exact le_rfl
    have hyFin_le_y : yFin ≤ y := by
      dsimp only [yFin]
      split_ifs with hne
      · exact hy'y
      · exact hd'd.trans tail.le
    have hyFin_mem : yFin ∈ S := by
      dsimp only [yFin]
      split_ifs with hne
      · exact Finset.mem_union_right _ (hSr_ne hne)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [baseS]))
    have hcf0 : c < fOp τ 0 d' := (dvd_add_le_iff_lt_fOp_zero hτ hdvd).1 hct'
    refine ⟨yFin, S, uc.le.trans ((hce'.trans he'd'.le).trans hd'_le_yFin), hyFin_le_y,
      fun h => (hSne.ne_empty h).elim, fun _ => hyFin_mem, hScl, hScard, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · rcases Finset.mem_union.mp hs with hs | hs
        · rcases Finset.mem_insert.mp hs with rfl | hs
          · exact ⟨uc, (hce'.trans he'd'.le).trans hd'_le_yFin,
              ((rem_eq_zero_iff_dvd hτ).2 hdvd) ▸ zero_mem_traceRems _⟩
          · rcases Finset.mem_insert.mp hs with rfl | hs
            · exact ⟨uc.trans (hce'.trans_lt he'd'), hd'_le_yFin, Finset.mem_union_left _ hd'_rem⟩
            · rw [Finset.mem_singleton.mp hs]
              have hrem0 : rem τ (fOp τ 0 d') = 0 :=
                (rem_eq_zero_iff_dvd hτ).2 (by rw [fOp_zero]; exact dvd_mul_right τ _)
              refine ⟨uc.trans hcf0, (fOp_zero_le τ d').trans hd'_le_yFin, ?_⟩
              rw [hrem0]; exact zero_mem_traceRems _
        · obtain ⟨hs1, hs2, hs3⟩ := hSa_bd s hs
          exact ⟨uc.trans hs1, (hs2.trans he'd'.le).trans hd'_le_yFin,
            Finset.mem_union_left _ (Finset.mem_union_left _ hs3)⟩
      · obtain ⟨hs1, hs2, hs3⟩ := hSr_bd s hs
        have hne : Sr.Nonempty := ⟨s, hs⟩
        have hyF : yFin = y' := if_pos hne
        exact ⟨(uc.trans (hce'.trans_lt he'd')).trans (hd'd.trans_lt hs1), hyF ▸ hs2,
          Finset.mem_union_right _ hs3⟩
    · intro Z h u' hcov hS hA hu'
      simp only [hSne, ↓reduceIte]
      have hcS : c ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [baseS]))
      have hd'S : d' ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [baseS]))
      have hcZ : c ∈ Z := hS c hcS
      have hd'Z : d' ∈ Z := hS d' hd'S
      have hSaZ : ∀ s ∈ Sa, s ∈ Z := fun s hs => hS s (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
      have hSrZ : ∀ s ∈ Sr, s ∈ Z := fun s hs => hS s (Finset.mem_union_right _ hs)
      have hlk : RelLinks τ (fun k => h (A k)) j (h c) := fun k kj =>
        ⟨hcov.2.1.1 (hA k (kj.trans_le ji)) hcZ (lk k kj).1,
         (hcov.2.2 _ (hA k (kj.trans_le ji)) _ hcZ).2 (lk k kj).2⟩
      have harg0 := hSa_mv Z h (h c) hcov hSaZ
        (fun k kj => by
          rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl | kj
          · rw [relInstall_same]; exact hcZ
          · rw [relInstall_before kj]; exact hA k (kj.trans_le ji))
        (fun s hs => hcov.2.1.1 hcZ (hSaZ s hs) (hSa_bd s hs).1)
      have harg : RelPlay τ (relInstall (fun k => h (A k)) j (h c)) (j + 1) a (h c)
          (if Sa.Nonempty then h e' else h c) :=
        harg0.congr fun k kj => by
          rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl | kj
          · rw [relInstall_same, relInstall_same]
          · rw [relInstall_before kj, relInstall_before kj]
      have he'lt : (if Sa.Nonempty then h e' else h c) < h d' := by
        split_ifs with hne
        · exact hcov.2.1.1 (hSaZ e' (hSa_ne hne)) hd'Z he'd'
        · exact hcov.2.1.1 hcZ hd'Z (hce'.trans_lt he'd')
      have htail0 := hSr_mv Z h (h d') hcov hSrZ hA
        (fun s hs => hcov.2.1.1 hd'Z (hSrZ s hs) (hd'd.trans_lt (hSr_bd s hs).1))
      have hyFin_eq : (if Sr.Nonempty then h y' else h d') = h yFin := by
        dsimp only [yFin]; split_ifs <;> rfl
      rw [hyFin_eq] at htail0
      exact .cons ji (hu' c hcS) hlk harg he'lt
        (covering_preserves_add_base_le hτ hcov hcZ hd'Z hdvd hct')
        ((hcov.2.2 _ hcZ _ hd'Z).1 hrow') htail0

/-! #### Cofinality, Limit of `τ`-Multiples, and `RelCof.lift` via Finite-Type Pigeonhole -/

def RelCof (τ : O) (A : ℕ → O) (j : ℕ) (a : RelTrace) (c : O) : Prop :=
  ∀ u < c, ∃ y < c, RelPlay τ A j (relSingle j a) u y

theorem RelCof.congr (p : RelCof τ A j a c) (l : ∀ k < j, A k = B k) :
    RelCof τ B j a c := fun u hu => by
  obtain ⟨y, hy, pl⟩ := p u hu
  exact ⟨y, hy, pl.congr l⟩

theorem rel1_left_limit_dvd (hτ : 0 < τ) (cd : c < d) (row : rel1 τ c d) :
    ∀ w < c, ∃ w', w < w' ∧ w' < c ∧ τ ∣ w' := by
  intro w hw
  have hdvd : τ ∣ c := proper_rel1_dvd hτ cd row
  let X := rhoClose τ {w}
  let Y : Finset O := {c}
  have hXlt : ∀ x ∈ X, x < c := rhoClose_lt fun x hx => by
    rw [Finset.mem_singleton.mp hx]; exact hw
  have hYbd : ∀ y ∈ Y, c ≤ y ∧ y < d := fun y hy => by
    rw [Finset.mem_singleton.mp hy]; exact ⟨le_rfl, cd⟩
  have hYcl : IsRhoClosed τ (↑Y : Set O) := by
    refine (lemma_2_2_3_f0 hτ).2 fun x hx => ?_
    rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hx), (fOp_zero_eq_self_iff_dvd hτ).2 hdvd]
    exact Finset.mem_coe.mpr (by simp [Y])
  have hcl : IsRhoClosed τ (↑(X ∪ Y) : Set O) := by
    rw [Finset.coe_union]; exact lemma_2_2_4_union (rhoClose_closed hτ _) hYcl
  obtain ⟨h, ⟨hcov, hfix⟩, hXY, hYlt, _⟩ := (rel1_spec.mp row).2 X Y hXlt hYbd hcl
  have hwX : w ∈ X := subset_rhoClose τ _ (by simp)
  have hcY : c ∈ Y := by simp [Y]
  have hcZ : c ∈ (↑(X ∪ Y) : Set O) := Finset.mem_coe.mpr (Finset.mem_union_right _ hcY)
  exact ⟨h c, hXY w hwX c hcY, hYlt c hcY, covering_preserves_dvd hτ hcov hcZ hdvd⟩

theorem rel2_right_limit_dvd (hτ : 0 < τ) (cd : c < d) (row : rel2 τ c d) :
    ∀ w < d, ∃ w', w < w' ∧ w' < d ∧ τ ∣ w' := by
  have hlim_c := rel1_left_limit_dvd hτ cd (rel2_le_rel1 row)
  have h0c : (0 : O) < c := by
    by_contra h0
    have hc0 : c = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    subst hc0
    exact cd.ne' (RelativeMinShift.rel1_zero_eq hτ (rel2_le_rel1 row))
  have hcof_c : Cof τ (rel1 τ) (rel2 τ) ∅ {0} c := by
    intro u hu
    obtain ⟨w', uw', w'c, dv⟩ := hlim_c u hu
    refine ⟨fun _ => w', ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, by simp⟩, fun y hy => by
      rw [Finset.mem_singleton.mp hy]; exact ⟨uw', w'c⟩⟩
    · refine (lemma_2_2_3_f0 hτ).2 fun x hx => ?_
      have hx0 : x = 0 := by simpa using hx
      subst hx0
      rw [(fOp_zero_eq_self_iff_dvd hτ).2 (dvd_zero τ)]; simp
    · intro x hx y hy hxy
      have hx0 : x = 0 := by simpa using hx
      have hy0 : y = 0 := by simpa using hy
      exact (lt_irrefl _ (hx0 ▸ hy0 ▸ hxy)).elim
    · intro x hx y hy ξ hξ
      have hx0 : x = 0 := by simpa using hx
      have hy0 : y = 0 := by simpa using hy
      subst hx0 hy0
      have h1 : fOp τ ξ 0 = 0 ↔ ξ = 0 := by
        have hrem0 : rem τ 0 = 0 := (rem_eq_zero_iff_dvd hτ).2 (dvd_zero τ)
        simp [fOp, hrem0]
      have h2 : fOp τ ξ w' = w' ↔ ξ = 0 := by
        have hremw : rem τ w' = 0 := (rem_eq_zero_iff_dvd hτ).2 dv
        simp [fOp, hremw]
      exact h1.trans h2.symm
    · intro x hx y hy
      have hx0 : x = 0 := by simpa using hx
      have hy0 : y = 0 := by simpa using hy
      subst hx0 hy0
      exact ⟨fun _ => rel1_refl τ w', fun _ => DotWilkenHeight.rel2_refl τ w'⟩
  have hYcl : IsRhoClosed τ (↑({0} : Finset O) : Set O) := by
    refine (lemma_2_2_3_f0 hτ).2 fun x hx => ?_
    have hx0 : x = 0 := by simpa using hx
    subst hx0; rw [(fOp_zero_eq_self_iff_dvd hτ).2 (dvd_zero τ)]; simp
  have hcof_d : Cof τ (rel1 τ) (rel2 τ) ∅ {0} d :=
    (rel2_spec.mp row).2.1 ∅ {0} (by simp) (by simpa using h0c) (by simp [IsRhoClosed]) hYcl
      (by simp) hcof_c
  intro w hw
  obtain ⟨h, ⟨hcov, _⟩, hbd⟩ := hcof_d w hw
  have h0Z : (0 : O) ∈ (↑((∅ : Finset O) ∪ {0}) : Set O) := by simp
  exact ⟨h 0, (hbd 0 (by simp)).1, (hbd 0 (by simp)).2,
    covering_preserves_dvd hτ hcov h0Z (dvd_zero τ)⟩

/-- Finite diagram type of an `X`-anchored, `R`-remainder-bounded support of size `≤ M`. -/
private structure RelDiagram (nX M : ℕ) (R : Finset O) where
  sz : Fin (M + 1)
  remOf : Fin sz.1 → R
  rel1XY : Fin nX → Fin sz.1 → Bool
  rel1YY : Fin sz.1 → Fin sz.1 → Bool
  rel2XY : Fin nX → Fin sz.1 → Bool
  rel2YY : Fin sz.1 → Fin sz.1 → Bool

private theorem RelDiagram.ext_rem {nX M : ℕ} {R : Finset O} {d₁ d₂ : RelDiagram nX M R}
    (h : d₁ = d₂) (hsz : d₁.sz.1 = d₂.sz.1) (i : Fin d₁.sz.1) :
    (d₁.remOf i).1 = (d₂.remOf (Fin.cast hsz i)).1 := by subst h; rfl

private theorem RelDiagram.ext_rel1XY {nX M : ℕ} {R : Finset O} {d₁ d₂ : RelDiagram nX M R}
    (h : d₁ = d₂) (hsz : d₁.sz.1 = d₂.sz.1) (ix : Fin nX) (iy : Fin d₁.sz.1) :
    d₁.rel1XY ix iy = d₂.rel1XY ix (Fin.cast hsz iy) := by subst h; rfl

private theorem RelDiagram.ext_rel2XY {nX M : ℕ} {R : Finset O} {d₁ d₂ : RelDiagram nX M R}
    (h : d₁ = d₂) (hsz : d₁.sz.1 = d₂.sz.1) (ix : Fin nX) (iy : Fin d₁.sz.1) :
    d₁.rel2XY ix iy = d₂.rel2XY ix (Fin.cast hsz iy) := by subst h; rfl

private theorem RelDiagram.ext_rel1YY {nX M : ℕ} {R : Finset O} {d₁ d₂ : RelDiagram nX M R}
    (h : d₁ = d₂) (hsz : d₁.sz.1 = d₂.sz.1) (ix iy : Fin d₁.sz.1) :
    d₁.rel1YY ix iy = d₂.rel1YY (Fin.cast hsz ix) (Fin.cast hsz iy) := by subst h; rfl

private theorem RelDiagram.ext_rel2YY {nX M : ℕ} {R : Finset O} {d₁ d₂ : RelDiagram nX M R}
    (h : d₁ = d₂) (hsz : d₁.sz.1 = d₂.sz.1) (ix iy : Fin d₁.sz.1) :
    d₁.rel2YY ix iy = d₂.rel2YY (Fin.cast hsz ix) (Fin.cast hsz iy) := by subst h; rfl

private theorem finite_relDiagram (nX M : ℕ) (R : Finset O) :
    Finite (RelDiagram nX M R) := by
  let f : RelDiagram nX M R →
      Σ k : Fin (M + 1), (Fin k.1 → R) × (Fin nX → Fin k.1 → Bool) ×
        (Fin k.1 → Fin k.1 → Bool) × (Fin nX → Fin k.1 → Bool) × (Fin k.1 → Fin k.1 → Bool) :=
    fun d => ⟨d.sz, d.remOf, d.rel1XY, d.rel1YY, d.rel2XY, d.rel2YY⟩
  refine Finite.of_injective f ?_
  intro d₁ d₂ h
  cases d₁; cases d₂
  simp only [f, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 := eq_of_heq h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3
  rfl

/-- Finite pigeonhole on a limit ordinal: if `f : {w // w < c} → α` into a finite type `α`
and `c` is a limit ordinal, some value `d : α` occurs cofinally below `c`. -/
private theorem finite_pigeonhole_cofinal {α : Type*} [Finite α] {c : O}
    (hc : IsSuccLimit c) (f : ∀ w, w < c → α) :
    ∃ d : α, ∀ u < c, ∃ w, ∃ hw : w < c, u < w ∧ f w hw = d := by
  by_contra h
  push Not at h
  choose b hb_lt hb_spec using h
  haveI : Fintype α := Fintype.ofFinite α
  have hne : (Finset.univ : Finset α).Nonempty := by
    exact ⟨f 0 hc.pos, Finset.mem_univ _⟩
  let M := (Finset.univ : Finset α).sup' hne b
  have hM_lt : M < c := by
    rw [Finset.sup'_lt_iff]
    intro d _; exact hb_lt d
  let w := M + 1
  have hw_lt : w < c := hc.add_one_lt hM_lt
  have hMw : b (f w hw_lt) < w :=
    (Finset.le_sup' b (Finset.mem_univ (f w hw_lt))).trans_lt (lt_add_one M)
  exact hb_spec (f w hw_lt) w hw_lt hMw rfl

theorem RelCof.lift (hτ : 0 < τ) (p : RelCof τ A j a c) (row : rel2 τ c d)
    (an : ∀ k < j, A k < c) : RelCof τ A j a d := by
  rcases (rel2_le row).eq_or_lt with rfl | cd
  · exact p
  · have hlim_c := rel1_left_limit_dvd hτ cd (rel2_le_rel1 row)
    have h0c : (0 : O) < c := by
      by_contra h0
      have hc0 : c = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      subst hc0
      exact cd.ne' (RelativeMinShift.rel1_zero_eq hτ (rel2_le_rel1 row))
    have hc_lim : IsSuccLimit c := by
      refine isSuccLimit_iff.mpr ⟨h0c.ne', fun x hx => ?_⟩
      obtain ⟨w', xw', w'c, _⟩ := hlim_c x hx.lt
      exact hx.2 xw' w'c
    let X : Finset O := rhoClose τ (relAnchors A j)
    have hXlt : ∀ x ∈ X, x < c := rhoClose_lt (relAnchors_lt an)
    have hXcl : IsRhoClosed τ (↑X : Set O) := rhoClose_closed hτ _
    let eX : Fin X.card ≃o X := X.orderIsoOfFin rfl
    let M : ℕ := relPlayBound (relSingle j a)
    let R : Finset O := traceRems (relSingle j a)
    -- Bound above X strictly below c
    let xMax : O := if hne : X.Nonempty then X.max' hne else 0
    have hxMax_lt : xMax < c := by
      dsimp only [xMax]
      split_ifs with hne
      · exact hXlt _ (Finset.max'_mem X hne)
      · exact h0c
    have hX_le_max : ∀ x ∈ X, x ≤ xMax := by
      intro x hx
      have hne : X.Nonempty := ⟨x, hx⟩
      simp only [xMax, hne, ↓reduceDIte]
      exact Finset.le_max' X x hx
    -- For every w < c, pick a tightened play strictly above max xMax w
    let pick (w : O) (hw : w < c) :=
      Classical.choose (p (max xMax w) (max_lt hxMax_lt hw))
    have hpick_spec (w : O) (hw : w < c) :
        pick w hw < c ∧ RelPlay τ A j (relSingle j a) (max xMax w) (pick w hw) :=
      Classical.choose_spec (p (max xMax w) (max_lt hxMax_lt hw))
    let tightY (w : O) (hw : w < c) : Finset O :=
      Classical.choose (Classical.choose_spec ((hpick_spec w hw).2.tight_support hτ))
    let tightEnd (w : O) (hw : w < c) : O :=
      Classical.choose ((hpick_spec w hw).2.tight_support hτ)
    have htight_spec (w : O) (hw : w < c) :=
      Classical.choose_spec (Classical.choose_spec ((hpick_spec w hw).2.tight_support hτ))
    -- Extract the finite diagram of tightY w hw
    let diag (w : O) (hw : w < c) : RelDiagram X.card M R :=
      let Y := tightY w hw
      let eY : Fin Y.card ≃o Y := Y.orderIsoOfFin rfl
      { sz := ⟨Y.card, Nat.lt_succ_of_le (htight_spec w hw).2.2.2.2.2.1⟩
        remOf := fun idx => ⟨rem τ (eY idx).1, ((htight_spec w hw).2.2.2.2.2.2.1 _ (eY idx).2).2.2⟩
        rel1XY := fun ix iy => decide (rel1 τ (eX ix).1 (eY iy).1)
        rel1YY := fun iy₁ iy₂ => decide (rel1 τ (eY iy₁).1 (eY iy₂).1)
        rel2XY := fun ix iy => decide (rel2 τ (eX ix).1 (eY iy).1)
        rel2YY := fun iy₁ iy₂ => decide (rel2 τ (eY iy₁).1 (eY iy₂).1) }
    haveI : Finite (RelDiagram X.card M R) := finite_relDiagram X.card M R
    obtain ⟨δ, hδ_cof⟩ := finite_pigeonhole_cofinal hc_lim diag
    obtain ⟨w₀, hw₀, _, hdiag₀⟩ := hδ_cof 0 h0c
    let Y₀ : Finset O := tightY w₀ hw₀
    have hY₀_spec := htight_spec w₀ hw₀
    have hY₀_lt : ∀ y ∈ Y₀, y < c := fun y hy =>
      (hY₀_spec.2.2.2.2.2.2.1 y hy).2.1.trans_lt (hY₀_spec.2.1.trans_lt (hpick_spec w₀ hw₀).1)
    have hY₀_cl : IsRhoClosed τ (↑Y₀ : Set O) := hY₀_spec.2.2.2.2.1
    have hX_lt_Y₀ : ∀ x ∈ X, ∀ y ∈ Y₀, x < y := fun x hx y hy =>
      (hX_le_max x hx).trans_lt ((le_max_left xMax w₀).trans_lt (hY₀_spec.2.2.2.2.2.2.1 y hy).1)
    -- Show Cof τ (rel1 τ) (rel2 τ) X Y₀ c
    have hcof_c : Cof τ (rel1 τ) (rel2 τ) X Y₀ c := by
      intro u hu
      obtain ⟨w₁, hw₁, uw₁, hdiag₁⟩ := hδ_cof u hu
      let Y₁ : Finset O := tightY w₁ hw₁
      have hY₁_spec := htight_spec w₁ hw₁
      have hY₁_lt : ∀ y ∈ Y₁, y < c := fun y hy =>
        (hY₁_spec.2.2.2.2.2.2.1 y hy).2.1.trans_lt (hY₁_spec.2.1.trans_lt (hpick_spec w₁ hw₁).1)
      have hX_lt_Y₁ : ∀ x ∈ X, ∀ y ∈ Y₁, x < y := fun x hx y hy =>
        (hX_le_max x hx).trans_lt ((le_max_left xMax w₁).trans_lt (hY₁_spec.2.2.2.2.2.2.1 y hy).1)
      have hcard_eq : Y₀.card = Y₁.card := by
        have := congrArg (fun d => d.sz.1) (hdiag₀.trans hdiag₁.symm)
        simpa [diag, Y₀, Y₁] using this
      let eY₀ : Fin Y₀.card ≃o Y₀ := Y₀.orderIsoOfFin rfl
      let eY₁ : Fin Y₀.card ≃o Y₁ := (Fin.castOrderIso hcard_eq).trans (Y₁.orderIsoOfFin rfl)
      let h : O → O := fun x =>
        if hx : x ∈ Y₀ then (eY₁ (eY₀.symm ⟨x, hx⟩)).1 else x
      have hh_X : ∀ x ∈ X, h x = x := fun x hx => by
        dsimp only [h]
        rw [dif_neg]
        intro hmem
        exact (lt_irrefl x) (hX_lt_Y₀ x hx x hmem)
      have hh_Y : ∀ idx : Fin Y₀.card, h (eY₀ idx).1 = (eY₁ idx).1 := fun idx => by
        dsimp only [h]
        rw [dif_pos (eY₀ idx).2]
        simp
      have hh_Y_mem : ∀ y ∈ Y₀, h y ∈ Y₁ := fun y hy => by
        have := hh_Y (eY₀.symm ⟨y, hy⟩)
        simp only [OrderIso.apply_symm_apply] at this
        rw [this]
        exact (eY₁ _).2
      have hmono : StrictMonoOn h (↑(X ∪ Y₀) : Set O) := by
        intro x hx y hy hxy
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxX | hxY <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyX | hyY
        · rw [hh_X x hxX, hh_X y hyX]; exact hxy
        · rw [hh_X x hxX]; exact hX_lt_Y₁ x hxX (h y) (hh_Y_mem y hyY)
        · exact (not_lt_of_gt (hX_lt_Y₀ y hyX x hxY) hxy).elim
        · have hx' : x = (eY₀ (eY₀.symm ⟨x, hxY⟩)).1 := by simp
          have hy' : y = (eY₀ (eY₀.symm ⟨y, hyY⟩)).1 := by simp
          rw [hx', hy', hh_Y, hh_Y]
          have hlt : eY₀.symm ⟨x, hxY⟩ < eY₀.symm ⟨y, hyY⟩ := by
            rw [← eY₀.lt_iff_lt]; simpa using hxy
          exact eY₁.lt_iff_lt.mpr hlt
      have himg : h '' (↑(X ∪ Y₀) : Set O) = (↑(X ∪ Y₁) : Set O) := by
        ext z
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_union]
        constructor
        · rintro ⟨x, hx | hx, rfl⟩
          · left; rwa [hh_X x hx]
          · right; exact hh_Y_mem x hx
        · rintro (hz | hz)
          · exact ⟨z, Or.inl hz, hh_X z hz⟩
          · let idx := eY₁.symm ⟨z, hz⟩
            refine ⟨(eY₀ idx).1, Or.inr (eY₀ idx).2, ?_⟩
            rw [hh_Y]; simp [idx]
      have hrem_eq : ∀ x ∈ (↑(X ∪ Y₀) : Set O), rem τ x = rem τ (h x) := by
        intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxX | hxY
        · rw [hh_X x hxX]
        · let idx := eY₀.symm ⟨x, hxY⟩
          have hx' : x = (eY₀ idx).1 := by simp [idx]
          rw [hx', hh_Y]
          have hd := hdiag₀.trans hdiag₁.symm
          have hval := RelDiagram.ext_rem hd hcard_eq idx
          simpa [diag, eY₀, eY₁] using hval
      have hXY₀_cl : IsRhoClosed τ (↑(X ∪ Y₀) : Set O) := by
        rw [Finset.coe_union]; exact lemma_2_2_4_union hXcl hY₀_cl
      have hXY₁_cl : IsRhoClosed τ (↑(X ∪ Y₁) : Set O) := by
        rw [Finset.coe_union]; exact lemma_2_2_4_union hXcl hY₁_spec.2.2.2.2.1
      have hemb : IsRhoEmb τ (↑(X ∪ Y₀) : Set O) h :=
        lemma_2_4_3_imp_1 hτ hXY₀_cl hmono ⟨himg ▸ hXY₁_cl, hrem_eq⟩
      have hpres : ∀ x ∈ (↑(X ∪ Y₀) : Set O), ∀ y ∈ (↑(X ∪ Y₀) : Set O),
          (rel1 τ x y → rel1 τ (h x) (h y)) ∧ (rel2 τ x y → rel2 τ (h x) (h y)) := by
        have hd := hdiag₀.trans hdiag₁.symm
        intro x hx y hy
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxX | hxY <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyX | hyY
        · rw [hh_X x hxX, hh_X y hyX]; exact ⟨id, id⟩
        · rw [hh_X x hxX]
          let ix := eX.symm ⟨x, hxX⟩
          let iy := eY₀.symm ⟨y, hyY⟩
          have hx' : x = (eX ix).1 := by simp [ix]
          have hy' : y = (eY₀ iy).1 := by simp [iy]
          rw [hx', hy', hh_Y]
          have h1 := RelDiagram.ext_rel1XY hd hcard_eq ix iy
          have h2 := RelDiagram.ext_rel2XY hd hcard_eq ix iy
          simp only [diag, decide_eq_decide] at h1 h2
          exact ⟨h1.mp, h2.mp⟩
        · rw [hh_X y hyX]
          have hlt0 : y < x := hX_lt_Y₀ y hyX x hxY
          exact ⟨fun r => ((not_le_of_gt hlt0) (rel1_le r)).elim,
                 fun r => ((not_le_of_gt hlt0) (rel2_le r)).elim⟩
        · let ix := eY₀.symm ⟨x, hxY⟩
          let iy := eY₀.symm ⟨y, hyY⟩
          have hx' : x = (eY₀ ix).1 := by simp [ix]
          have hy' : y = (eY₀ iy).1 := by simp [iy]
          rw [hx', hy', hh_Y, hh_Y]
          have h1 := RelDiagram.ext_rel1YY hd hcard_eq ix iy
          have h2 := RelDiagram.ext_rel2YY hd hcard_eq ix iy
          simp only [diag, decide_eq_decide] at h1 h2
          exact ⟨h1.mp, h2.mp⟩
      refine ⟨h, ⟨⟨hXY₀_cl, hemb, hpres⟩, hh_X⟩, fun y hy => ?_⟩
      have hhy : h y ∈ Y₁ := hh_Y_mem y hy
      exact ⟨uw₁.trans ((le_max_right xMax w₁).trans_lt (hY₁_spec.2.2.2.2.2.2.1 (h y) hhy).1),
        hY₁_lt (h y) hhy⟩
    -- Lift Cof from c to d via Up τ!
    have hcof_d : Cof τ (rel1 τ) (rel2 τ) X Y₀ d :=
      (rel2_spec.mp row).2.1 X Y₀ hXlt hY₀_lt hXcl hY₀_cl hX_lt_Y₀ hcof_c
    -- Now for any u < d, apply hcof_d and transport the play!
    intro u hu
    obtain ⟨h, ⟨hcov, hfix⟩, hbd⟩ := hcof_d u hu
    have hY₀_ne : Y₀.Nonempty := by
      by_contra hem
      have hpl := hY₀_spec.2.2.2.2.2.2.2 (↑(X ∪ Y₀) : Set O) id (max xMax w₀)
        ⟨hcov.1, ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ => Iff.rfl⟩, fun _ _ _ _ => ⟨id, id⟩⟩
        (fun s hs => Finset.mem_coe.mpr (Finset.mem_union_right _ hs))
        (fun k kj => Finset.mem_coe.mpr (Finset.mem_union_left _ (subset_rhoClose τ _ (mem_relAnchors A kj))))
        (fun s hs => (hY₀_spec.2.2.2.2.2.2.1 s hs).1)
      rw [if_neg hem] at hpl
      cases hpl with
      | cons _ uc _ arg ed _ _ tail =>
        have hlt : max xMax w₀ < max xMax w₀ :=
          lt_of_lt_of_le ((lt_of_lt_of_le uc arg.le).trans ed) tail.le
        exact (lt_irrefl _ hlt).elim
    have hpl := hY₀_spec.2.2.2.2.2.2.2 (↑(X ∪ Y₀) : Set O) h u hcov
      (fun s hs => Finset.mem_coe.mpr (Finset.mem_union_right _ hs))
      (fun k kj => Finset.mem_coe.mpr (Finset.mem_union_left _ (subset_rhoClose τ _ (mem_relAnchors A kj))))
      (fun s hs => (hbd s hs).1)
    rw [if_pos hY₀_ne] at hpl
    have hpl' : RelPlay τ A j (relSingle j a) u (h (tightEnd w₀ hw₀)) :=
      hpl.congr fun k kj => hfix (A k) (subset_rhoClose τ _ (mem_relAnchors A kj))
    exact ⟨h (tightEnd w₀ hw₀), (hbd _ (hY₀_spec.2.2.2.1 hY₀_ne)).2, hpl'⟩

theorem cofinal_of_reach_rel (hτ : 0 < τ) (p : RelLinks τ A j c) (row : rel1 τ c d)
    (arg : RelPlay τ (relInstall A j c) (j + 1) a c e) (l : e < y) (hct : c + τ ≤ y)
    (yd : y < d) : RelCof τ A j a c := by
  intro u hu
  have ry := relative_first_between (arg.le.trans l.le) yd.le row
  have pl : RelPlay τ A j (relSingle j a) u y :=
    .cons le_rfl hu p arg l hct ry (.nil0 le_rfl)
  exact pl.reflect hτ row (fun k h => (p k h).1) hu yd

theorem play_of_cofinal_rel {s : RelTrace} (hrem : relRem s < τ)
    (hlim : ∀ w < c, ∃ w', w < w' ∧ w' < c ∧ τ ∣ w')
    (p : ∀ j a, RelOuter j a s → j ≤ i ∧ RelCof τ A j a c)
    (hu : u < c) : ∃ y < c, RelPlay τ A i s u y := by
  induction s generalizing u with
  | nil r =>
    rcases eq_zero_or_pos r with rfl | hr
    · exact ⟨u, hu, .nil0 le_rfl⟩
    · obtain ⟨w₁, uw₁, w₁c, dv₁⟩ := hlim u hu
      obtain ⟨w₂, w₁w₂, w₂c, dv₂⟩ := hlim w₁ w₁c
      have hstep : w₁ + τ ≤ w₂ := by
        rcases dv₁ with ⟨q₁, rfl⟩
        rcases dv₂ with ⟨q₂, rfl⟩
        have hq : q₁ < q₂ := by
          by_contra hge
          exact (not_le_of_gt w₁w₂) (mul_le_mul_right (not_lt.mp hge) τ)
        rw [← mul_add_one]
        exact mul_le_mul_right (Order.succ_le_of_lt hq) τ
      have hlt : w₁ + r < c := ((add_lt_add_iff_left w₁).mpr hrem).trans (hstep.trans_lt w₂c)
      exact ⟨w₁ + r, hlt, .nilPos hr hrem uw₁ dv₁ le_rfl⟩
  | cons j a r _ ihr =>
    obtain ⟨ji, c1⟩ := p j a .here
    obtain ⟨d, dc, q⟩ := c1 u hu
    obtain ⟨y, yc, w⟩ := ihr hrem (fun k b m => p k b (.rest m)) dc
    exact ⟨y, yc, q.prepend ji w⟩

end RelativePlay


/-! ### 3. Relative Shrinking, Anchored Chain Realization, and `relativeIndex` Rank Bound -/

section RelativeShrinkingAndRank

variable {τ : O} {Ω : ℕ → O} {N i j k n m : ℕ} {A B : ℕ → O} {u v c d e x y z : O}
variable {t s r a : RelTrace}

def RelReady (τ : O) (A : ℕ → O) (i : ℕ) (t : RelTrace) : Prop :=
  ∀ j < i, ∀ a, RelVisible j a t → RelCof τ A j a (A j)

theorem RelReady.zero (τ : O) (A : ℕ → O) (t : RelTrace) : RelReady τ A 0 t :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem RelReady.rest (h : RelReady τ A i (.cons j a r)) : RelReady τ A i r :=
  fun _ l _ m => h _ l _ (.rest m)

theorem RelReady.inner (h : RelReady τ A i t) (ji : j ≤ i) (g : RelVisible j a t) :
    RelReady τ A j a :=
  fun _ kj _ m => h _ (kj.trans_le ji) _ (g.inner kj m)

theorem RelReady.single (h : RelReady τ A j a) : RelReady τ A j (relSingle j a) := by
  intro k kj s hs
  cases hs with
  | here => exact (lt_irrefl _ kj).elim
  | rest g => cases g
  | inside _ g => exact h _ kj _ g

theorem RelReady.install (h : RelReady τ A i t)
    (p : ∀ s, RelVisible i s t → RelCof τ A i s c) :
    RelReady τ (relInstall A i c) (i + 1) t := by
  intro j hj a g
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | ji
  · rw [relInstall_same]
    exact (p a g).congr fun _ l => (relInstall_before l).symm
  · rw [relInstall_before ji]
    exact (h _ ji _ g).congr fun _ l => (relInstall_before (l.trans ji)).symm

theorem RelReady.lift_lower (hτ : 0 < τ) (h : RelReady τ A i t)
    (o : RelOrdered A i) (jk : j < k) (ki : k ≤ i) (p : RelLinks τ A k c) (g : RelOuter j a t) :
    RelCof τ A j a c :=
  (h _ (jk.trans_le ki) a g.visible).lift hτ (p _ jk).2 (o j (jk.trans_le ki))

/-- Strong induction hypothesis for contracting a relative play of bounded width. -/
def RelShorter (τ : O) (Ω : ℕ → O) (N m : ℕ) : Prop :=
  ∀ {A i t s u y}, relWidth t < m → RelOrdered A i → RelGood Ω N t → RelGood Ω N s →
    RelPlay τ A i t u y → relVal Ω N s < relVal Ω N t → RelReady τ A i s →
    ∃ z < y, RelPlay τ A i s u z

theorem cofinal_of_visible_rel (hτ : 0 < τ) (L : Ladder Ω) (_h0 : AddIndec (Ω 0))
    (short : RelShorter τ Ω N m) (o : RelOrdered A i)
    (ht : relWidth t < m) (vt : RelGood Ω N t) (p : RelLinks τ A i c)
    (arg : RelPlay τ (relInstall A i c) (i + 1) t c e) (ed : e < d) (row : rel1 τ c d)
    (vs : RelGood Ω N (relSingle i s)) (rdy : RelReady τ A i s)
    (g : RelVisible i a t) (l : relHeadV Ω N i s ≤ relHeadV Ω N i a) :
    RelCof τ A i s c := by
  obtain ⟨u, y, cu, ye, tr⟩ := arg.visible g
  have pl : RelPlay τ A i (relSingle i a) u y := tr.congr fun _ ki => relInstall_before ki
  have va := g.good L vt
  intro z zc
  rcases l.lt_or_eq with l | l
  · have lt : relVal Ω N (relSingle i s) < relVal Ω N (relSingle i a) := by
      rw [relVal_single, relVal_single]
      exact l
    obtain ⟨w, wy, q⟩ := short (g.smaller.trans_lt ht) o va vs pl lt rdy.single
    exact (q.weaken (zc.le.trans cu)).reflect hτ row (fun _ h => (p _ h).1)
      zc ((wy.trans_le ye).trans ed)
  · have sv : s = a := (head_unique_rel L vs va l).2
    rw [sv]
    exact (pl.weaken (zc.le.trans cu)).reflect hτ row (fun _ h => (p _ h).1) zc (ye.trans_lt ed)

theorem smaller_letter_rel (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0))
    (short : RelShorter τ Ω N m) (o : RelOrdered A i)
    (ht : relWidth t < m) (vt : RelGood Ω N t) (p : RelLinks τ A i c)
    (arg : RelPlay τ (relInstall A i c) (i + 1) t c e) (ed : e < d) (row : rel1 τ c d)
    (vs : RelGood Ω N (relSingle i s)) (rdy : RelReady τ A i s)
    (l : relHeadV Ω N i s < relHeadV Ω N i t) :
    RelCof τ A i s c := by
  induction z : relWidth s using Nat.strong_induction_on generalizing s with
  | h b ih =>
    obtain ⟨hi, v, _⟩ := vs.parts
    rcases lt_trichotomy (relVal Ω N s) (relVal Ω N t) with q | q | q
    · have previous : ∀ a, RelVisible i a s → RelCof τ A i a c := by
        intro a g
        have w := g.smaller
        simp only [relSingle, relWidth] at w
        exact ih (relWidth a) (by omega) (g.good L v) (rdy.inner le_rfl g)
          (visible_lt_of_lt_rel L hi v vt q l g) rfl
      obtain ⟨e', e'e, h⟩ := short ht (o.install le_rfl p) vt v arg q (rdy.install previous)
      have ht_ne0 : t ≠ .nil 0 := by
        intro h0t
        subst h0t
        exact (not_lt_of_ge bot_le) q
      have hdvd : τ ∣ c := proper_rel1_dvd hτ (arg.le.trans_lt ed) row
      have hct : c + τ ≤ e := arg.add_base_le_end hτ hdvd ht_ne0
      exact cofinal_of_reach_rel hτ p row h e'e hct ed
    · exact (l.ne (congrArg (theta Ω N i) q)).elim
    · obtain ⟨a, g, le⟩ := visible_ge_of_gt_rel L hi v vt q l
      exact cofinal_of_visible_rel hτ L h0 short o ht vt p arg ed row vs rdy g le

theorem shorter_rel (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hΩ0 : Ω 0 = τ)
    (N m : ℕ) : RelShorter τ Ω N m := by
  induction m with
  | zero => exact fun {_ _ _ _ _ _} h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    intro A i t s u y ht o vt vs pl lt rdy
    cases pl with
    | nil0 _ =>
      exact (not_lt_of_ge bot_le lt).elim
    | @nilPos _ _ r _ c _ hr hrt uc dv cy =>
      cases s with
      | nil r' =>
        have hr'r : r' < r := by simpa [relVal] using lt
        rcases eq_zero_or_pos r' with rfl | hr'
        · exact ⟨u, uc.trans_le (le_self_add.trans cy), .nil0 le_rfl⟩
        · exact ⟨c + r', ((add_lt_add_iff_left c).mpr hr'r).trans_le cy,
            .nilPos hr' (hr'r.trans hrt) uc dv le_rfl⟩
      | cons j b z =>
        exfalso
        have hge : τ ≤ relVal Ω N (.cons j b z) := by
          rw [← hΩ0, relVal_cons]
          exact ((L.strictMono.monotone (Nat.zero_le j)).trans (Omega_le_theta vs.parts.1 L)).trans le_self_add
        exact (not_lt_of_ge hge) (lt.trans hrt)
    | @cons _ _ k a r _ c e d _ ki uc p arg ed ct row rest =>
      have cy : c < y := (arg.le.trans_lt ed).trans_le rest.le
      have wa : relWidth a < m := by rw [relWidth] at ht; omega
      have wr : relWidth r < m := by rw [relWidth] at ht; omega
      cases s with
      | nil r' =>
        rcases eq_zero_or_pos r' with rfl | hr'
        · exact ⟨u, uc.trans cy, .nil0 le_rfl⟩
        · have hr't : r' < τ := hΩ0 ▸ vs.rem_lt
          have hdvd : τ ∣ c := proper_rel1_dvd hτ (arg.le.trans_lt ed) row
          have hlt : c + r' < y :=
            ((add_lt_add_iff_left c).mpr hr't).trans_le (ct.trans rest.le)
          exact ⟨c + r', hlt, .nilPos hr' hr't uc hdvd le_rfl⟩
      | cons j b z =>
        rcases head_cases_rel L vs vt lt with l | ⟨rfl, rfl, l⟩
        · obtain ⟨hk, va, _⟩ := vt.parts
          have need : ∀ j' x, RelOuter j' x (.cons j b z) →
              j' ≤ i ∧ RelCof τ A j' x c := by
            intro j' x g
            have h := (g.le_head vs).trans_lt l
            have v := g.visible.good L vs
            have jk := head_rank_le_rel L v.parts.1 hk va h
            refine ⟨jk.trans ki, ?_⟩
            rcases jk.eq_or_lt with q | jk
            · subst j'
              exact smaller_letter_rel hτ L h0 ih (o.lower ki) wa va p arg ed row v
                (rdy.inner ki g.visible) h
            · exact rdy.lift_lower hτ o jk ki p g
          have hlim : ∀ w < c, ∃ w', w < w' ∧ w' < c ∧ τ ∣ w' :=
            rel1_left_limit_dvd hτ (arg.le.trans_lt ed) row
          obtain ⟨w, wc, q⟩ := play_of_cofinal_rel (hΩ0 ▸ vs.rem_lt) hlim need uc
          exact ⟨w, wc.trans cy, q⟩
        · obtain ⟨w, wy, q⟩ := ih wr o vt.parts.2.2.2.1 vs.parts.2.2.2.1 rest l rdy.rest
          exact ⟨w, wy, .cons ki uc p arg ed ct row q⟩

theorem shrink_rel (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hΩ0 : Ω 0 = τ)
    (o : RelOrdered A i) (vt : RelGood Ω N t) (vs : RelGood Ω N s)
    (pl : RelPlay τ A i t u y) (lt : relVal Ω N s < relVal Ω N t) (rdy : RelReady τ A i s) :
    ∃ z < y, RelPlay τ A i s u z :=
  shorter_rel hτ L h0 hΩ0 N (relWidth t + 1) (Nat.lt_succ_self _) o vt vs pl lt rdy

theorem shrink_zero_rel (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hΩ0 : Ω 0 = τ)
    (hN : 0 < N) (vt : RelGood Ω N t) (low : relVal Ω N t < Ω 1)
    (pl : RelPlay τ A 0 t u y) (l : x < relVal Ω N t) :
    ∃ s z, RelGood Ω N s ∧ relVal Ω N s = x ∧ z < y ∧ RelPlay τ A 0 s u z := by
  have h := (T_iff_lt_thetaSup L hN low).mp vt.in_T
  obtain ⟨s, vs, rfl⟩ := below_threshold_rel L h0 hN (l.trans h)
  obtain ⟨z, zy, q⟩ := shrink_rel hτ L h0 hΩ0 (fun _ h => (Nat.not_lt_zero _ h).elim)
    vt vs pl l (RelReady.zero τ A s)
  exact ⟨s, z, vs, rfl, zy, q⟩

theorem value_le_end_rel (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hΩ0 : Ω 0 = τ)
    (hN : 0 < N) (vt : RelGood Ω N t) (low : relVal Ω N t < Ω 1)
    (pl : RelPlay τ A 0 t u y) : relVal Ω N t ≤ y := by
  induction x : relVal Ω N t using WellFoundedLT.induction generalizing t y with
  | ind b ih =>
    apply le_of_forall_lt
    intro a ab
    have l := ab.trans_eq x.symm
    obtain ⟨s, z, vs, rfl, zy, q⟩ := shrink_zero_rel hτ L h0 hΩ0 hN vt low pl l
    exact (ih _ ab vs (l.trans low) q rfl).trans_lt zy

theorem relRoot_pos_of_pos (hτ : 0 < τ) (hy : 0 < y) : 0 < relRoot τ y := by
  by_contra h0
  have hr0 : relRoot τ y = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have h1 : rel1 τ 0 y := hr0 ▸ relRoot_reaches τ y
  exact hy.ne' (RelativeMinShift.rel1_zero_eq hτ h1)

theorem value_le_relIdx (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hΩ0 : Ω 0 = τ)
    (hN : 0 < N) (vt : RelGood Ω N t) (low : relVal Ω N t < Ω 1)
    (pl : RelPlay τ A 0 t 0 y) :
    Ordinal.lift.{1, 0} (relVal Ω N t) ≤ relativeIndex τ (relRoot τ y) := by
  induction x : relVal Ω N t using WellFoundedLT.induction generalizing t y with
  | ind b ih =>
    apply le_of_forall_lt
    intro a' ha'
    rw [Ordinal.lt_lift_iff] at ha'
    obtain ⟨a, ab, rfl⟩ := ha'
    have l := ab.trans_eq x.symm
    obtain ⟨s, z, vs, rfl, zy, q⟩ := shrink_zero_rel hτ L h0 hΩ0 hN vt low pl l
    have hy : 0 < y := bot_le.trans_lt zy
    obtain ⟨w, hw, pw⟩ := q.reflect hτ (relRoot_reaches τ y)
      (fun k h => (Nat.not_lt_zero k h).elim) (relRoot_pos_of_pos hτ hy) zy
    have hrw_lt : relRoot τ w < relRoot τ y :=
      (relRoot_le (rel1_refl τ w)).trans_lt hw
    exact (ih _ ab vs (l.trans low) pw rfl).trans_lt
      (relativeIndex_strict hrw_lt (relRoot_minimal hτ))

/-! #### Anchored `rel2 τ`-Chains -/

def AnchoredRel (τ : O) (A : ℕ → O) (N : ℕ) : Prop :=
  ∀ i ≤ N, RelLinks τ A i (A i)

theorem AnchoredRel.ordered (h : AnchoredRel τ A N) : RelOrdered A (N + 1) :=
  fun j hj k kj => (h j (Nat.le_of_lt_succ hj) k kj).1

theorem AnchoredRel.lift (hτ : 0 < τ) (h : AnchoredRel τ A N) (jk : j ≤ k) (hk : k ≤ N)
    (p : RelCof τ A j a (A j)) : RelCof τ A j a (A k) := by
  rcases jk.eq_or_lt with rfl | jk
  · exact p
  · exact p.lift hτ (h _ hk _ jk).2 (h.ordered j (by omega))

theorem AnchoredRel.play_letter (hτ : 0 < τ) (L : Ladder Ω) (hΩ0 : Ω 0 = τ)
    (h : AnchoredRel τ A N) (hj : j < N) (ha : RelGood Ω N a) (b : relVal Ω N a < Ω (j + 2))
    (prior : ∀ k s, RelOuter k s a → RelCof τ A k s (A k)) :
    RelCof τ A j a (A j) := by
  have dj := h (j + 1) hj j (Nat.lt_succ_self j)
  have prep : ∀ k s, RelOuter k s a → k ≤ j + 1 ∧ RelCof τ A k s (A (j + 1)) := by
    intro k s mem
    have rank : k ≤ j + 1 := by
      have u := mem.le.trans_lt b
      exact le_of_not_gt fun l => u.not_ge
        (Omega_succ_le_theta_high L l (mem.visible.good L ha).parts.1 _)
    exact ⟨rank, h.lift hτ rank hj (prior k s mem)⟩
  have hlim_next : ∀ w < A (j + 1), ∃ w', w < w' ∧ w' < A (j + 1) ∧ τ ∣ w' :=
    rel2_right_limit_dvd hτ dj.1 dj.2
  obtain ⟨e, lt, pl⟩ := play_of_cofinal_rel (hΩ0 ▸ ha.rem_lt) hlim_next prep dj.1
  -- Pick `y` strictly between `max e (A j)` and `A (j + 1)` with `A j + τ ≤ y`.
  obtain ⟨w₁, hw₁_gt, hw₁_lt, dv₁⟩ := hlim_next (max e (A j)) (max_lt lt dj.1)
  obtain ⟨w₂, hw₂_gt, hw₂_lt, dv₂⟩ := hlim_next w₁ hw₁_lt
  have hstep : w₁ + τ ≤ w₂ := by
    rcases dv₁ with ⟨q₁, rfl⟩
    rcases dv₂ with ⟨q₂, rfl⟩
    have hq : q₁ < q₂ := by
      by_contra hge
      exact (not_le_of_gt hw₂_gt) (mul_le_mul_right (not_lt.mp hge) τ)
    rw [← mul_add_one]
    exact mul_le_mul_right (Order.succ_le_of_lt hq) τ
  have hct : A j + τ ≤ w₂ :=
    (add_le_add_left ((le_max_right e (A j)).trans hw₁_gt.le) τ).trans hstep
  have hey : e < w₂ := ((le_max_left e (A j)).trans_lt hw₁_gt).trans hw₂_gt
  have row : rel1 τ (A j) (A (j + 1)) := rel2_le_rel1 dj.2
  refine cofinal_of_reach_rel hτ (h j hj.le) row (e := e) ?_ hey hct hw₂_lt
  rw [relInstall_original]
  exact pl

theorem AnchoredRel.all_letters (hτ : 0 < τ) (L : Ladder Ω) (hΩ0 : Ω 0 = τ)
    (h : AnchoredRel τ A N) (vt : RelGood Ω N t) :
    ∀ j a, RelOuter j a t → RelCof τ A j a (A j) := by
  induction t with
  | nil _ => intro j a m; cases m
  | cons j a r iha ihr =>
    obtain ⟨hj, ha, b, hr, _⟩ := vt.parts
    intro k s mem
    cases mem with
    | here => exact h.play_letter hτ L hΩ0 hj ha b (iha ha)
    | rest q => exact ihr hr _ _ q

theorem AnchoredRel.start_pos (hτ : 0 < τ) (h : AnchoredRel τ A N) (hN : 0 < N) : 0 < A 0 := by
  have p := h N le_rfl 0 hN
  by_contra h0
  have ha0 : A 0 = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have h1 : rel1 τ 0 (A N) := ha0 ▸ rel2_le_rel1 p.2
  exact (ha0 ▸ p.1).ne' (RelativeMinShift.rel1_zero_eq hτ h1)

theorem AnchoredRel.realize (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hΩ0 : Ω 0 = τ)
    (h : AnchoredRel τ A N) (hN : 0 < N) (hx : x < thetaSup Ω N 0) (hu : u < A 0) :
    ∃ t y, RelGood Ω N t ∧ relVal Ω N t = x ∧ y < A 0 ∧ RelPlay τ A 0 t u y := by
  obtain ⟨t, vt, rfl⟩ := below_threshold_rel L h0 hN hx
  have lo := hx.trans (thetaSup_lt L hN)
  have p : ∀ j a, RelOuter j a t → j ≤ 0 ∧ RelCof τ A j a (A 0) := by
    intro j a m
    have l : j ≤ 0 :=
      le_of_not_gt fun g => (m.le.trans_lt lo).not_ge
        (Omega_succ_le_theta_high L g (m.visible.good L vt).parts.1 _)
    exact ⟨l, h.lift hτ l hN.le (h.all_letters hτ L hΩ0 vt j a m)⟩
  have pN := h N le_rfl 0 hN
  have hlim0 : ∀ w < A 0, ∃ w', w < w' ∧ w' < A 0 ∧ τ ∣ w' :=
    rel1_left_limit_dvd hτ pN.1 (rel2_le_rel1 pN.2)
  obtain ⟨y, hy, pl⟩ := play_of_cofinal_rel (hΩ0 ▸ vt.rem_lt) hlim0 p hu
  exact ⟨t, y, vt, rfl, hy, pl⟩

theorem AnchoredRel.lower (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hΩ0 : Ω 0 = τ)
    (h : AnchoredRel τ A N) (hN : 0 < N) : thetaSup Ω N 0 ≤ A 0 := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨t, y, vt, rfl, hy, pl⟩ := h.realize hτ L h0 hΩ0 hN hx (h.start_pos hτ hN)
  exact (value_le_end_rel hτ L h0 hΩ0 hN vt (hx.trans (thetaSup_lt L hN)) pl).trans_lt hy

theorem AnchoredRel.lower_relIdx (hτ : 0 < τ) (L : Ladder Ω) (h0 : AddIndec (Ω 0)) (hΩ0 : Ω 0 = τ)
    (h : AnchoredRel τ A N) (hN : 0 < N) :
    Ordinal.lift.{1, 0} (thetaSup Ω N 0) ≤ relativeIndex τ (relRoot τ (A 0)) := by
  refine le_of_forall_lt fun x' hx' => ?_
  rw [Ordinal.lt_lift_iff] at hx'
  obtain ⟨x, hx, rfl⟩ := hx'
  have pos := h.start_pos hτ hN
  obtain ⟨t, y, vt, rfl, hy, pl⟩ := h.realize hτ L h0 hΩ0 hN hx pos
  obtain ⟨w, hw, pw⟩ := pl.reflect hτ (relRoot_reaches τ (A 0))
    (fun k h => (Nat.not_lt_zero k h).elim) (relRoot_pos_of_pos hτ pos) hy
  have hrw_lt : relRoot τ w < relRoot τ (A 0) :=
    (relRoot_le (rel1_refl τ w)).trans_lt hw
  exact (value_le_relIdx hτ L h0 hΩ0 hN vt (hx.trans (thetaSup_lt L hN)) pw).trans_lt
    (relativeIndex_strict hrw_lt (relRoot_minimal hτ))

end RelativeShrinkingAndRank

/-! ### 4. Main Unconditional Theorems (`WILKEN-BRIDGE`) -/

section MainTheorems

open DotLinkSixRelativeChainCut (index_lt_cut has_before_indexCut)
open RelativeKappaWallRecurrence (relKappa_spec isKappaIndex_iff_relativeIndex)
open HeightRelBaseWilkenMuTower (isE1_relTowerID iSup_relTowerID_eq_infOp)
open WilkenBridgeRelativeSvoAndLvo (relSVO_spec relLVO_spec relSvoStep_spec
  relSvoStep_one_eq_relGammaZero)
open WilkenBridgeRelativeFirstBand (relPhiTwo_spec)

private def extendRelChain {N : ℕ} (f : Fin (N + 1) → O) (k : ℕ) : O :=
  if h : k < N + 1 then f ⟨k, h⟩ else 0

private theorem anchoredRel_of_chain {τ : O} {N : ℕ} {f : Fin (N + 1) → O}
    (hfS : StrictMono f) (hfE : ∀ i j : Fin (N + 1), i ≤ j → rel2 τ (f i) (f j)) :
    AnchoredRel τ (extendRelChain f) N := by
  intro j hj k kj
  have jn : j < N + 1 := Nat.lt_succ_of_le hj
  have kn : k < N + 1 := kj.trans jn
  rw [extendRelChain, extendRelChain, dif_pos kn, dif_pos jn]
  have q : (⟨k, kn⟩ : Fin (N + 1)) < ⟨j, jn⟩ := kj
  exact ⟨hfS q, hfE _ _ q.le⟩

/-- Along any strict `rel2 τ`-chain `f` ending at `y`, the `rel1 τ`-root of `f 0` equals
the `rel1 τ`-root of `y`. -/
private theorem relRoot_first_eq_last {τ y : O} {d : ℕ} {f : Fin (d + 2) → O}
    (hτ : 0 < τ) (hfS : StrictMono f) (hfE : ∀ i j : Fin (d + 2), i ≤ j → rel2 τ (f i) (f j))
    (hlast : f nativeChainLast = y) :
    relRoot τ (f nativeChainFirst) = relRoot τ y := by
  have hlt : f nativeChainFirst < y := hlast ▸ hfS (nativeChainFirst_lt_last d)
  have h1 : rel1 τ (f nativeChainFirst) y :=
    hlast ▸ rel2_le_rel1 (hfE nativeChainFirst nativeChainLast (nativeChainFirst_lt_last d).le)
  have hroot_le : relRoot τ y ≤ relRoot τ (f nativeChainFirst) :=
    relRoot_le (relative_first_trans hτ (relRoot_reaches τ (f nativeChainFirst)) h1)
  have hroot_le_first : relRoot τ y ≤ f nativeChainFirst :=
    hroot_le.trans (relRoot_le (rel1_refl τ (f nativeChainFirst)))
  have hfirst_reach : rel1 τ (relRoot τ y) (f nativeChainFirst) :=
    relative_first_between hroot_le_first hlt.le (relRoot_reaches τ y)
  exact le_antisymm (relRoot_le hfirst_reach) hroot_le

/-- **Main Theorem 1 (All-Base Relative Wilken Lower Bound on `firstIndex` and `firstTop`)**:
For every Wilken base `τ ∈ E₁`, every witness `p : AddIndec τ`, and every chain depth `d : ℕ`,
`relTowerID τ d ≤ firstIndex τ p d` and `relTowerID τ d < firstTop τ d`. -/
theorem relTowerID_le_firstIndex_and_lt_firstTop {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) (d : ℕ) :
    relTowerID τ d ≤ firstIndex τ p d ∧ relTowerID τ d < firstTop τ d := by
  obtain ⟨f, hfS, hfE, hlast⟩ := (firstTop_spec p.pos d).1
  have hanc : AnchoredRel τ (extendRelChain f) (d + 1) := anchoredRel_of_chain hfS hfE
  have hL : Ladder (baseΩ τ) := baseLadder hτ
  have hΩ0 : baseΩ τ 0 = τ := baseΩ_zero τ
  have h0 : AddIndec (baseΩ τ 0) := hΩ0.symm ▸ p
  have hA0 : extendRelChain f 0 = f nativeChainFirst := by
    simp [extendRelChain, nativeChainFirst]
  have hval : relTowerID τ d ≤ f nativeChainFirst := by
    rw [← hA0]
    exact hanc.lower p.pos hL h0 hΩ0 (Nat.zero_lt_succ d)
  have hlt_top : relTowerID τ d < firstTop τ d :=
    hval.trans_lt (hlast ▸ hfS (nativeChainFirst_lt_last d))
  have hidx_lift : Ordinal.lift.{1, 0} (relTowerID τ d) ≤
      relativeIndex τ (relRoot τ (f nativeChainFirst)) := by
    rw [← hA0]
    exact hanc.lower_relIdx p.pos hL h0 hΩ0 (Nat.zero_lt_succ d)
  have hroot_eq : relRoot τ (f nativeChainFirst) = firstRoot τ d :=
    relRoot_first_eq_last p.pos hfS hfE hlast
  obtain ⟨hK, hKe, _⟩ := firstIndex_spec τ p d
  have hrelIdx_eq : relativeIndex τ (firstRoot τ d) = Ordinal.lift.{1, 0} (firstIndex τ p d) := by
    rw [← hKe]
    exact (isKappaIndex_iff_relativeIndex.1 (relKappa_spec hK)).2
  rw [hroot_eq, hrelIdx_eq, Ordinal.lift_le] at hidx_lift
  exact ⟨hidx_lift, hlt_top⟩

theorem relTowerID_le_firstIndex {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) (d : ℕ) :
    relTowerID τ d ≤ firstIndex τ p d :=
  (relTowerID_le_firstIndex_and_lt_firstTop hτ p d).1

theorem relTowerID_lt_firstTop {τ : O} (hτ : IsE1 τ) (d : ℕ) :
    relTowerID τ d < firstTop τ d :=
  (relTowerID_le_firstIndex_and_lt_firstTop hτ (addIndec_of_isE1 hτ) d).2

/-- **Main Theorem 2 (All-Level Unconditional Native `μ` Lower Bound)**:
For every `R : Rows` presenting `(· ≤ 2)` (with `false`) and every tower level `n : ℕ`,
Wilken's `muBase 1 (towerID n)` is bounded above by the native Carlson `muVal R (towerID n)`. -/
theorem muBase_one_le_muVal_towerID {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    muBase 1 (towerID n) ≤ muVal R (towerID n) := by
  cases n with
  | zero =>
    rw [muBase_one_towerID_zero]
    have hidx0 : nativeChainIndex 0 = towerID 0 := HeightChainUpper.index 0
    have hltA : towerID 0 < DotAnswerCoreWall.A :=
      hidx0 ▸ DotWilkenHeight.nativeChainIndex_lt_A 0
    have hep0 : (ω : O) ^ towerID 0 = towerID 0 := by
      rw [← relTowerID_one_eq_towerID 0]
      exact isEps_relTowerID (.inl rfl) 0
    exact omega0_le_muVal hR hltA hep0
  | succ d =>
    rw [muBase_one_towerID_succ d]
    have hidx : nativeChainIndex (d + 1) = towerID (d + 1) :=
      HeightChainUpper.index (d + 1)
    have hmu := native_mu_eq_first_relative_index hR d
    dsimp only at hmu
    rw [← hidx, hmu]
    have hE1 : IsE1 (nativeChainIndex (d + 1)) := by
      rw [hidx, ← relTowerID_one_eq_towerID (d + 1)]
      exact isE1_relTowerID (.inl rfl) (d + 1)
    exact relTowerID_le_firstIndex hE1 _ d

/-- **Main Theorem 3 (Unconditional `infOp τ ≤ indexCut τ p` for All `τ ∈ E₁`)**:
At every Wilken base `τ ∈ E₁`, the Wilken tower limit `infOp τ = ⨆ d, relTowerID τ d` is
bounded above by the canonical relative chain index cut `indexCut τ p = ⨆ d, firstIndex τ p d`. -/
theorem infOp_le_indexCut {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) :
    infOp τ ≤ indexCut τ p := by
  rw [← iSup_relTowerID_eq_infOp τ]
  refine Ordinal.iSup_le fun d => ?_
  exact (relTowerID_le_firstIndex hτ p d).trans (index_lt_cut p d).le

/-- **Main Theorem 4a (Unconditional `relKappa τ α = α` and `RelStops τ α` on `(τ, relTowerID τ 1]`)**:
Completely removes the conditional upper-bound hypothesis from `WilkenBridgeRelativeFirstBand`
across the entire first relative band `(τ, relTowerID τ 1]`. -/
theorem relKappa_eq_self_and_relStops_of_eps_le_relTowerID_one {τ α : O} (hτ : IsE1 τ)
    (hτα : τ < α) (hα : α ≤ relTowerID τ 1) (hαep : IsEps α) :
    relKappa τ α = α ∧ RelStops τ α := by
  let p := addIndec_of_isE1 hτ
  have hle1 : α ≤ firstIndex τ p 1 := hα.trans (relTowerID_le_firstIndex hτ p 1)
  obtain ⟨_, _, hfix⟩ := relKappa_eq_self_of_eps_le_firstIndex_one p hτα hle1 hαep
  have hlim : IsSuccLimit α := by
    have h1 : (1 : O) < α := one_lt_of_eps hαep
    refine isSuccLimit_iff.mpr ⟨(zero_lt_one.trans h1).ne', fun x hx => ?_⟩
    exact hx.2 (lt_add_one x) (principal_of_eps hαep hx.lt h1)
  have hstops : RelStops τ α := by
    rw [← hfix]
    exact (relStops_relKappa_of_isSuccLimit hlim
      (fun η hη => has_before_indexCut p (hη.trans (hle1.trans_lt (index_lt_cut p 1))))).2.2.2
  exact ⟨hfix, hstops⟩

/-- **Main Theorem 4b (Unconditional `relMuAt τ α < nextEps α` and `relLh τ α < nextEps α` on `(τ, relTowerID τ 1)`)**: -/
theorem relMuAt_and_relLh_lt_nextEps_of_eps_lt_relTowerID_one {τ α : O} (hτ : IsE1 τ)
    (hτα : τ < α) (hα : α < relTowerID τ 1) (hαep : IsEps α) :
    relMuAt τ α < nextEps α ∧ relLh τ α < nextEps α := by
  let p := addIndec_of_isE1 hτ
  have hlt1 : α < firstIndex τ p 1 := hα.trans_le (relTowerID_le_firstIndex hτ p 1)
  exact ⟨relMuAt_lt_nextEps_of_eps_lt_firstIndex_one p hτα hlt1 hαep,
    relLh_lt_nextEps_of_eps_lt_firstIndex_one p hτα hlt1 hαep⟩

/-- **Main Theorem 4c (Unconditional Placement of `relGammaZero τ`, `relSVO τ`, `relLVO τ`, and
`relTowerID τ 1` Below/At `firstIndex τ p 1`)**: -/
theorem relLandmarks_lt_firstIndex_one_unconditional {τ : O} (hτ : IsE1 τ) (p : AddIndec τ) :
    relGammaZero τ < relSVO τ ∧
    relSVO τ < relLVO τ ∧
    relLVO τ < relTowerID τ 1 ∧
    relTowerID τ 1 ≤ firstIndex τ p 1 := by
  have hG_S : relGammaZero τ < relSVO τ := by
    rw [← relSvoStep_one_eq_relGammaZero τ]
    exact (relSvoStep_spec hτ 1).2.2.1
  have hS_L : relSVO τ < relLVO τ := (relSVO_spec hτ).2.2.1
  have hL_T : relLVO τ < relTowerID τ 1 := (relLVO_spec hτ).2.2.1
  exact ⟨hG_S, hS_L, hL_T, relTowerID_le_firstIndex hτ p 1⟩

/-- **Main Theorem 4d (Unconditional `relKappa = id` and `RelStops` at `relGammaZero τ`,
`relSVO τ`, `relLVO τ`, and `relTowerID τ 1`)**: -/
theorem relLandmarks_fixed_and_stops_unconditional {τ : O} (hτ : IsE1 τ) :
    (relKappa τ (relGammaZero τ) = relGammaZero τ ∧ RelStops τ (relGammaZero τ)) ∧
    (relKappa τ (relSVO τ) = relSVO τ ∧ RelStops τ (relSVO τ)) ∧
    (relKappa τ (relLVO τ) = relLVO τ ∧ RelStops τ (relLVO τ)) ∧
    (relKappa τ (relTowerID τ 1) = relTowerID τ 1 ∧ RelStops τ (relTowerID τ 1)) := by
  have hord := relLandmarks_lt_firstIndex_one_unconditional hτ (addIndec_of_isE1 hτ)
  have hG_spec := relGammaZero_spec hτ
  have hS_spec := relSVO_spec hτ
  have hL_spec := relLVO_spec hτ
  have hτG : τ < relGammaZero τ := (lt_relTowerID hτ 0).trans ((relPhiTwo_spec hτ).2.1.trans hG_spec.2.1)
  have hτS : τ < relSVO τ := hτG.trans hord.1
  have hτL : τ < relLVO τ := hτS.trans hord.2.1
  have hτT : τ < relTowerID τ 1 := lt_relTowerID hτ 1
  refine ⟨relKappa_eq_self_and_relStops_of_eps_le_relTowerID_one hτ hτG
      (hord.1.trans (hord.2.1.trans hord.2.2.1)).le hG_spec.1,
    relKappa_eq_self_and_relStops_of_eps_le_relTowerID_one hτ hτS
      (hord.2.1.trans hord.2.2.1).le hS_spec.1,
    relKappa_eq_self_and_relStops_of_eps_le_relTowerID_one hτ hτL
      hord.2.2.1.le hL_spec.1,
    relKappa_eq_self_and_relStops_of_eps_le_relTowerID_one hτ hτT
      le_rfl (isEps_relTowerID hτ 1)⟩

end MainTheorems

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nFive : NONote := ⟨.oadd .zero 5 .zero, by decide⟩
private def nOmegaMul5 : NONote := ⟨.oadd nOne.val 5 .zero, by decide⟩
private def nPowOmegaMul5 : NONote := ⟨.oadd nOmegaMul5.val 1 .zero, by decide⟩
private def nPowOmegaMul5End : NONote :=
  ⟨.oadd nOmegaMul5.val 1 (.oadd nOne.val 5 nOne.val), by decide⟩
private def nPowOmegaMul5Past : NONote :=
  ⟨.oadd nOmegaMul5.val 1 (.oadd nOne.val 5 nTwo.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω · 5)) = ω ^ (ω · 5) + ω · 5 + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaMul5 :
    endpoint nPowOmegaMul5.val = nPowOmegaMul5End.val := by decide

theorem r1calc_interval_omegaPowOmegaMul5_at_wall :
    intervalCheck nPowOmegaMul5 nPowOmegaMul5End = true := by decide

theorem r1calc_interval_omegaPowOmegaMul5_past_wall :
    intervalCheck nPowOmegaMul5 nPowOmegaMul5Past = false := by decide

end R1CalculatorChecks

end

end LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower

#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.RelPlay.reflect
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.RelCof.lift
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.shorter_rel
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.value_le_relIdx
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.AnchoredRel.lower_relIdx
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.relTowerID_le_firstIndex_and_lt_firstTop
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.relTowerID_le_firstIndex
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.relTowerID_lt_firstTop
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.muBase_one_le_muVal_towerID
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.infOp_le_indexCut
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.relKappa_eq_self_and_relStops_of_eps_le_relTowerID_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.relMuAt_and_relLh_lt_nextEps_of_eps_lt_relTowerID_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.relLandmarks_lt_firstIndex_one_unconditional
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.relLandmarks_fixed_and_stops_unconditional
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.r1calc_endpoint_omegaPowOmegaMul5
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.r1calc_interval_omegaPowOmegaMul5_at_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativePatternLower.r1calc_interval_omegaPowOmegaMul5_past_wall

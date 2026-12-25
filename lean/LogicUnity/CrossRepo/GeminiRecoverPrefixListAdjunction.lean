import LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction
import LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance

/-!
# RECOVER: Exact Prefix-List Application-vs-Composition `Coinc` Adjunction,
# Critical-Point Dichotomy, and Unconditional All-`n` `Fin 2` Families

Advances Row 12 / Row 24 (`RECOVER`, `OPEN-TARGETS.md` §7, `BLOCKED-OPUS56.md`,
`ROW-12-RECOVER.md`) with general, stage-independent (`∀ n`), `Leveled`-free algebraic laws
for arbitrary finite lists `L : List (Self ho)` (resp. `L : List Code`) of strong movers at
arbitrary limit ranks `o, o'`:

1. **Exact Prefix-List Application-vs-Composition `Coinc` Adjunction**:
   - `coinc_appPrefixList_compPrefixList_iff`:
     `Coinc (appPrefixListMover L b₁) (compPrefixListMover L b₂) ↔ Coinc b₁ (compSuffixListMover b₂ L)`
     for every list `L : List (Self ho)` and all `b₁, b₂ : Self ho` (generalizing the
     length-1 adjunction `coinc_app_comp_adj` in `GeminiRecoverAppCompAdjunction` to
     arbitrary heterogeneous prefix lists).
2. **Exact Nonempty Critical-Point Equality Dichotomy**:
   - `crit_appPrefixListMover_eq_compPrefixListMover_iff`:
     for every nonempty list `a :: rest` and all `b₁, b₂ : Self ho`,
     `crit (appPrefixListMover (a :: rest) b₁) = crit (compPrefixListMover (a :: rest) b₂) ↔
       crit b₁ = crit b₂ ∧ crit b₁ < crit (compListMover a rest)`.
3. **Exact `Coinc` Characterizations for Heterogeneous Prefix Lists**:
   - `coinc_appPrefixList_compPrefixList_diag_iff` (`b₁ = b₂ = b`):
     `↔ crit b < crit (compListMover a rest)`.
   - `coinc_appPrefixList_compList_compPrefixList_iff` (`b₁ = compListMover a rest`):
     `↔ (compListMover a rest)(crit (compListMover a rest)) < crit v`.
   - `coinc_appPrefixList_app_compList_compPrefixList_iff` (`b₁ = v · compListMover a rest`):
     `↔ crit (compListMover a rest) < crit v`.
   - `coinc_appPrefixList_compPow_compPrefixList_compPow_iff` (`b₁ = M^{m+1}`, `b₂ = M^{k+1}`):
     `↔ m = k + 1`.
4. **Exact All-`n` `Fin 2` Reductions & Five Unconditional Families (With Arbitrary Outer `appPrefixList` Lifts)**:
   - `two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff` (unequal critical points).
   - `two_invariant_pair_appPrefixList_compPrefixList_of_shift_ne_iff` (unequal `codeShift`,
     zero critical-point hypotheses).
   - Five unconditional all-`n` `Fin 2` invariance families (zero hypotheses, arbitrary
     nonempty `a :: rest : List Code`, arbitrary outer prefix `M : List Code`):
     * Diagonal: `{appPrefixList (M ++ (a :: rest)) u, appPrefixList M (compPrefixListCode (a :: rest) u)}`,
     * Self-list: `{appPrefixList (M ++ (a :: rest)) (compListCode a rest), appPrefixList M (compPrefixListCode (a :: rest) v)}`,
     * App-of-list: `{appPrefixList (M ++ (a :: rest)) (.app v (compListCode a rest)), appPrefixList M (compPrefixListCode (a :: rest) v)}`,
     * Iterated powers of `compListCode a rest`,
     * Right- and left-composed powers of `compListCode a rest`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverUnrelatedMovers
open GeminiRecoverAppPrefixCancel
open GeminiRecoverAppCompAdjunction
open GeminiRecoverSubThresholdDominance
open scoped Classical

universe u v

/-! ## Section 1. Prefix-List Operations on Movers and Codes -/

section MoverDefinitions

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- Iterated left-application of a list of movers: `a₁ · (a₂ · (… · b))`. -/
noncomputable def appPrefixListMover (L : List (Self ho)) (b : Self ho) : Self ho :=
  L.foldr (Alg).app b

/-- Iterated left-composition of a list of movers: `a₁ ∘ (a₂ ∘ (… ∘ b))`. -/
noncomputable def compPrefixListMover (L : List (Self ho)) (b : Self ho) : Self ho :=
  L.foldr (Cmp).comp b

/-- Iterated right-composition of a list of movers: `((b ∘ a₁) ∘ a₂) ∘ … ∘ a_r`. -/
noncomputable def compSuffixListMover (b : Self ho) (L : List (Self ho)) : Self ho :=
  L.foldl (Cmp).comp b

/-- Composition of a nonempty list of movers `a :: rest`: `a ∘ (b₁ ∘ … ∘ b_r)`. -/
noncomputable def compListMover (a : Self ho) : List (Self ho) → Self ho
  | [] => a
  | b :: rest => (Cmp).comp a (compListMover b rest)

/-- Pointwise action of a list of movers: `a₁ (a₂ (… (x)))`. -/
noncomputable def compPrefixAct : List (Self ho) → Set.Iio o → Set.Iio o
  | [], x => x
  | a :: rest, x => (Alg).act a (compPrefixAct rest x)

@[simp] theorem appPrefixListMover_nil (b : Self ho) :
    appPrefixListMover [] b = b := rfl

@[simp] theorem appPrefixListMover_cons (a : Self ho) (rest : List (Self ho)) (b : Self ho) :
    appPrefixListMover (a :: rest) b = (Alg).app a (appPrefixListMover rest b) := rfl

@[simp] theorem compPrefixListMover_nil (b : Self ho) :
    compPrefixListMover [] b = b := rfl

@[simp] theorem compPrefixListMover_cons (a : Self ho) (rest : List (Self ho)) (b : Self ho) :
    compPrefixListMover (a :: rest) b = (Cmp).comp a (compPrefixListMover rest b) := rfl

@[simp] theorem compSuffixListMover_nil (b : Self ho) :
    compSuffixListMover b [] = b := rfl

@[simp] theorem compSuffixListMover_cons (b a : Self ho) (rest : List (Self ho)) :
    compSuffixListMover b (a :: rest) = compSuffixListMover ((Cmp).comp b a) rest := rfl

@[simp] theorem compListMover_nil (a : Self ho) :
    compListMover a [] = a := rfl

@[simp] theorem compListMover_cons (a b : Self ho) (rest : List (Self ho)) :
    compListMover a (b :: rest) = (Cmp).comp a (compListMover b rest) := rfl

theorem act_compPrefixListMover (L : List (Self ho)) (b : Self ho) (x : Set.Iio o) :
    (Alg).act (compPrefixListMover L b) x = compPrefixAct L ((Alg).act b x) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [compPrefixListMover_cons, compPrefixAct, (Cmp).act_comp, ih]

theorem act_compSuffixListMover (b : Self ho) (L : List (Self ho)) (x : Set.Iio o) :
    (Alg).act (compSuffixListMover b L) x = (Alg).act b (compPrefixAct L x) := by
  induction L generalizing b with
  | nil => rfl
  | cons a rest ih =>
    simp only [compSuffixListMover_cons, compPrefixAct]
    rw [ih ((Cmp).comp b a), (Cmp).act_comp]

theorem act_compListMover (a : Self ho) (rest : List (Self ho)) (x : Set.Iio o) :
    (Alg).act (compListMover a rest) x = compPrefixAct (a :: rest) x := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [compListMover_cons, compPrefixAct, (Cmp).act_comp]
    rw [ih b]
    rfl

theorem act_compPrefixListMover_comp (L : List (Self ho)) (b c : Self ho) (x : Set.Iio o) :
    (Alg).act ((Cmp).comp (compPrefixListMover L b) c) x =
      (Alg).act (compPrefixListMover L ((Cmp).comp b c)) x := by
  rw [(Cmp).act_comp, act_compPrefixListMover, act_compPrefixListMover, (Cmp).act_comp]

theorem crit_compPrefixListMover_comp (L : List (Self ho)) (b c : Self ho) :
    (Alg).crit ((Cmp).comp (compPrefixListMover L b) c) =
      (Alg).crit (compPrefixListMover L ((Cmp).comp b c)) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [compPrefixListMover_cons]
    rw [crit_comp_eq_min, crit_comp_eq_min, min_assoc, ← crit_comp_eq_min, ih, crit_comp_eq_min]

theorem crit_compSuffixListMover_eq_min (b a : Self ho) (rest : List (Self ho)) :
    (Alg).crit (compSuffixListMover b (a :: rest)) =
      min ((Alg).crit b) ((Alg).crit (compListMover a rest)) := by
  induction rest generalizing b a with
  | nil =>
    simp only [compSuffixListMover_cons, compSuffixListMover_nil, compListMover_nil]
    exact crit_comp_eq_min b a
  | cons c rest ih =>
    rw [compSuffixListMover_cons, compListMover_cons, ih ((Cmp).comp b a) c,
        crit_comp_eq_min, crit_comp_eq_min, min_assoc]

theorem crit_compPrefixListMover_eq_min (a : Self ho) (rest : List (Self ho)) (b : Self ho) :
    (Alg).crit (compPrefixListMover (a :: rest) b) =
      min ((Alg).crit (compListMover a rest)) ((Alg).crit b) := by
  induction rest generalizing a with
  | nil =>
    simp only [compPrefixListMover_cons, compPrefixListMover_nil, compListMover_nil]
    exact crit_comp_eq_min a b
  | cons c rest ih =>
    rw [compPrefixListMover_cons, compListMover_cons, crit_comp_eq_min, ih c,
        crit_comp_eq_min, min_assoc]

theorem act_compSuffixListMover_eq_comp_compListMover
    (b a : Self ho) (rest : List (Self ho)) (x : Set.Iio o) :
    (Alg).act (compSuffixListMover b (a :: rest)) x =
      (Alg).act ((Cmp).comp b (compListMover a rest)) x := by
  rw [act_compSuffixListMover, (Cmp).act_comp, act_compListMover]

theorem crit_compSuffixListMover_eq_crit_comp_compListMover
    (b a : Self ho) (rest : List (Self ho)) :
    (Alg).crit (compSuffixListMover b (a :: rest)) =
      (Alg).crit ((Cmp).comp b (compListMover a rest)) := by
  rw [crit_compSuffixListMover_eq_min, crit_comp_eq_min]

theorem crit_appPrefixListMover (L : List (Self ho)) (b : Self ho) :
    (Alg).crit (appPrefixListMover L b) = compPrefixAct L ((Alg).crit b) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [appPrefixListMover_cons, compPrefixAct, (Alg).crit_app, ih]

theorem compPrefixAct_strictMono (L : List (Self ho)) : StrictMono (compPrefixAct L) := by
  induction L with
  | nil => exact strictMono_id
  | cons a rest ih =>
    intro x y hxy
    exact (Alg).act_strictMono a (ih hxy)

private theorem self_le_act_mover (a : Self ho) (x : Set.Iio o) : x ≤ (Alg).act a x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra hlt
    have hlt' : (Alg).act a x < x := lt_of_not_ge hlt
    have hle := ih ((Alg).act a x) hlt'
    exact (not_le_of_gt ((Alg).act_strictMono a hlt')) hle

theorem compPrefixAct_le_apply (L : List (Self ho)) (x : Set.Iio o) :
    x ≤ compPrefixAct L x := by
  induction L with
  | nil => exact le_rfl
  | cons a rest ih =>
    exact ih.trans (self_le_act_mover a (compPrefixAct rest x))

theorem compPrefixAct_fix_of_lt_crit (a : Self ho) (rest : List (Self ho)) {x : Set.Iio o}
    (hx : x < (Alg).crit (compListMover a rest)) :
    compPrefixAct (a :: rest) x = x := by
  rw [← act_compListMover]
  exact (Alg).crit_fix (compListMover a rest) x hx

theorem crit_lt_compPrefixAct_of_le (a : Self ho) (rest : List (Self ho)) {x : Set.Iio o}
    (hx : (Alg).crit (compListMover a rest) ≤ x) :
    (Alg).crit (compListMover a rest) < compPrefixAct (a :: rest) x := by
  rw [← act_compListMover]
  exact hx.trans_lt ((crit_le_iff_lt_act (compListMover a rest) x).mp hx)

/-! ## Section 2. Exact Prefix-List Adjunction & Critical-Point Dichotomy -/

/-- **Exact Prefix-List Application-vs-Composition `Coinc` Adjunction**:
for every finite list of strong movers `L : List (Self ho)` and all `b₁, b₂ : Self ho`,
`Coinc (appPrefixListMover L b₁) (compPrefixListMover L b₂) ↔ Coinc b₁ (compSuffixListMover b₂ L)`. -/
theorem coinc_appPrefixList_compPrefixList_iff (L : List (Self ho)) (b₁ b₂ : Self ho) :
    Coinc (appPrefixListMover L b₁) (compPrefixListMover L b₂) ↔
      Coinc b₁ (compSuffixListMover b₂ L) := by
  induction L generalizing b₂ with
  | nil => rfl
  | cons a rest ih =>
    simp only [appPrefixListMover_cons, compPrefixListMover_cons, compSuffixListMover_cons]
    rw [coinc_app_comp_adj]
    have hreassoc : Coinc (appPrefixListMover rest b₁)
          ((Cmp).comp (compPrefixListMover rest b₂) a) ↔
        Coinc (appPrefixListMover rest b₁)
          (compPrefixListMover rest ((Cmp).comp b₂ a)) :=
      coinc_of_act_eq rfl (crit_compPrefixListMover_comp rest b₂ a)
        (fun _ => rfl) (act_compPrefixListMover_comp rest b₂ a)
    rw [hreassoc]
    exact ih ((Cmp).comp b₂ a)

/-- **Exact Nonempty Critical-Point Equality Dichotomy**:
for every nonempty list `a :: rest` and all `b₁, b₂ : Self ho`,
`crit (appPrefixListMover (a :: rest) b₁) = crit (compPrefixListMover (a :: rest) b₂)`
if and only if `crit b₁ = crit b₂` and `crit b₁ < crit (compListMover a rest)`. -/
theorem crit_appPrefixListMover_eq_compPrefixListMover_iff
    (a : Self ho) (rest : List (Self ho)) (b₁ b₂ : Self ho) :
    (Alg).crit (appPrefixListMover (a :: rest) b₁) =
        (Alg).crit (compPrefixListMover (a :: rest) b₂) ↔
      (Alg).crit b₁ = (Alg).crit b₂ ∧ (Alg).crit b₁ < (Alg).crit (compListMover a rest) := by
  rw [crit_appPrefixListMover, crit_compPrefixListMover_eq_min]
  constructor
  · intro heq
    have hlt : (Alg).crit b₁ < (Alg).crit (compListMover a rest) := by
      by_contra hge
      have hgt : (Alg).crit (compListMover a rest) < compPrefixAct (a :: rest) ((Alg).crit b₁) :=
        crit_lt_compPrefixAct_of_le a rest (not_lt.mp hge)
      rw [heq] at hgt
      exact (not_le_of_gt hgt) (min_le_left _ _)
    rw [compPrefixAct_fix_of_lt_crit a rest hlt] at heq
    have hle : (Alg).crit b₁ ≤ (Alg).crit b₂ := heq ▸ min_le_right _ _
    have hmin : min ((Alg).crit (compListMover a rest)) ((Alg).crit b₂) = (Alg).crit b₂ := by
      by_contra hne
      have hlt2 : (Alg).crit (compListMover a rest) < (Alg).crit b₂ := by
        rcases lt_or_ge ((Alg).crit (compListMover a rest)) ((Alg).crit b₂) with h | h
        · exact h
        · exact absurd (min_eq_right h) hne
      rw [min_eq_left hlt2.le] at heq
      exact hlt.ne heq
    rw [hmin] at heq
    exact ⟨heq, hlt⟩
  · rintro ⟨heq, hlt⟩
    rw [compPrefixAct_fix_of_lt_crit a rest hlt, ← heq, min_eq_right hlt.le]

/-- **Diagonal Prefix-List `Coinc` Dichotomy**:
`Coinc (appPrefixListMover (a :: rest) b) (compPrefixListMover (a :: rest) b) ↔
  crit b < crit (compListMover a rest)`. -/
theorem coinc_appPrefixList_compPrefixList_diag_iff
    (a : Self ho) (rest : List (Self ho)) (b : Self ho) :
    Coinc (appPrefixListMover (a :: rest) b) (compPrefixListMover (a :: rest) b) ↔
      (Alg).crit b < (Alg).crit (compListMover a rest) := by
  rw [coinc_appPrefixList_compPrefixList_iff]
  have hrew : Coinc b (compSuffixListMover b (a :: rest)) ↔
      Coinc b ((Cmp).comp b (compListMover a rest)) :=
    coinc_of_act_eq rfl (crit_compSuffixListMover_eq_crit_comp_compListMover b a rest)
      (fun _ => rfl) (act_compSuffixListMover_eq_comp_compListMover b a rest)
  rw [hrew, coinc_comp_right_iff]

/-- **Self-List Prefix `Coinc` Dichotomy**:
`Coinc (appPrefixListMover (a :: rest) (compListMover a rest)) (compPrefixListMover (a :: rest) v) ↔
  (compListMover a rest)(crit (compListMover a rest)) < crit v`. -/
theorem coinc_appPrefixList_compList_compPrefixList_iff
    (a : Self ho) (rest : List (Self ho)) (v : Self ho) :
    Coinc (appPrefixListMover (a :: rest) (compListMover a rest))
        (compPrefixListMover (a :: rest) v) ↔
      (Alg).act (compListMover a rest) ((Alg).crit (compListMover a rest)) < (Alg).crit v := by
  rw [coinc_appPrefixList_compPrefixList_iff]
  have hrew : Coinc (compListMover a rest) (compSuffixListMover v (a :: rest)) ↔
      Coinc (compListMover a rest) ((Cmp).comp v (compListMover a rest)) :=
    coinc_of_act_eq rfl (crit_compSuffixListMover_eq_crit_comp_compListMover v a rest)
      (fun _ => rfl) (act_compSuffixListMover_eq_comp_compListMover v a rest)
  rw [hrew, coinc_comp_left_iff]

/-- **App-of-List Prefix `Coinc` Dichotomy**:
`Coinc (appPrefixListMover (a :: rest) (v · compListMover a rest)) (compPrefixListMover (a :: rest) v) ↔
  crit (compListMover a rest) < crit v`. -/
theorem coinc_appPrefixList_app_compList_compPrefixList_iff
    (a : Self ho) (rest : List (Self ho)) (v : Self ho) :
    Coinc (appPrefixListMover (a :: rest) ((Alg).app v (compListMover a rest)))
        (compPrefixListMover (a :: rest) v) ↔
      (Alg).crit (compListMover a rest) < (Alg).crit v := by
  rw [coinc_appPrefixList_compPrefixList_iff]
  have hrew : Coinc ((Alg).app v (compListMover a rest)) (compSuffixListMover v (a :: rest)) ↔
      Coinc ((Alg).app v (compListMover a rest)) ((Cmp).comp v (compListMover a rest)) :=
    coinc_of_act_eq rfl (crit_compSuffixListMover_eq_crit_comp_compListMover v a rest)
      (fun _ => rfl) (act_compSuffixListMover_eq_comp_compListMover v a rest)
  rw [hrew]
  exact GeminiRecoverAppCompTowerCoinc.coinc_app_comp_iff v (compListMover a rest)

/-- **Iterated-Power Prefix-List `Coinc` Dichotomy**:
with `M := compListMover a rest`,
`Coinc (appPrefixListMover (a :: rest) (compPowMover M m))
       (compPrefixListMover (a :: rest) (compPowMover M k)) ↔ m = k + 1`. -/
theorem coinc_appPrefixList_compPow_compPrefixList_compPow_iff
    (a : Self ho) (rest : List (Self ho)) (m k : ℕ) :
    Coinc (appPrefixListMover (a :: rest) (compPowMover (compListMover a rest) m))
        (compPrefixListMover (a :: rest) (compPowMover (compListMover a rest) k)) ↔
      m = k + 1 := by
  let M := compListMover a rest
  rw [coinc_appPrefixList_compPrefixList_iff]
  have hrew : Coinc (compPowMover M m) (compSuffixListMover (compPowMover M k) (a :: rest)) ↔
      Coinc (compPowMover M m) (compPowMover M (k + 1)) := by
    apply coinc_of_act_eq rfl
    · rw [crit_compSuffixListMover_eq_min, crit_compPowMover, crit_compPowMover, min_self]
    · intro _; rfl
    · intro x
      rw [act_compSuffixListMover_eq_comp_compListMover, (Cmp).act_comp, act_compPowMover_succ_right]
  rw [hrew, coinc_compPowMover_compPowMover_iff]

theorem crit_compPrefixList_lt_appPrefixList_compList
    (a : Self ho) (rest : List (Self ho)) (v : Self ho) :
    (Alg).crit (compPrefixListMover (a :: rest) v) <
      (Alg).crit (appPrefixListMover (a :: rest) (compListMover a rest)) := by
  rw [crit_compPrefixListMover_eq_min, crit_appPrefixListMover]
  exact (min_le_left _ _).trans_lt (crit_lt_compPrefixAct_of_le a rest le_rfl)

theorem crit_compPrefixList_lt_appPrefixList_app_compList
    (a : Self ho) (rest : List (Self ho)) (v : Self ho) :
    (Alg).crit (compPrefixListMover (a :: rest) v) <
      (Alg).crit (appPrefixListMover (a :: rest) ((Alg).app v (compListMover a rest))) := by
  rw [crit_compPrefixListMover_eq_min, crit_appPrefixListMover, (Alg).crit_app]
  rcases lt_or_ge ((Alg).crit (compListMover a rest)) ((Alg).crit v) with hlt | hge
  · rw [(Alg).crit_fix v _ hlt]
    exact (min_le_left _ _).trans_lt (crit_lt_compPrefixAct_of_le a rest le_rfl)
  · have hgt : (Alg).crit v < (Alg).act v ((Alg).crit (compListMover a rest)) :=
      ((Alg).crit_lt v).trans_le (((Alg).act_strictMono v).monotone hge)
    exact (min_le_right _ _).trans_lt (hgt.trans_le (compPrefixAct_le_apply (a :: rest) _))

theorem crit_compPrefixList_compPow_lt_appPrefixList_compPow
    (a : Self ho) (rest : List (Self ho)) (m k : ℕ) :
    (Alg).crit (compPrefixListMover (a :: rest) (compPowMover (compListMover a rest) k)) <
      (Alg).crit (appPrefixListMover (a :: rest) (compPowMover (compListMover a rest) m)) := by
  rw [crit_compPrefixListMover_eq_min, crit_appPrefixListMover, crit_compPowMover,
      crit_compPowMover, min_self]
  exact crit_lt_compPrefixAct_of_le a rest le_rfl

theorem crit_appPrefixList_compPow_comp_right_ne
    (a : Self ho) (rest : List (Self ho)) (v : Self ho) (m k : ℕ) :
    (Alg).crit (appPrefixListMover (a :: rest)
        ((Cmp).comp (compPowMover (compListMover a rest) m) v)) ≠
      (Alg).crit (compPrefixListMover (a :: rest) (compPowMover (compListMover a rest) k)) := by
  rw [crit_appPrefixListMover, crit_compPrefixListMover_eq_min, crit_comp_eq_min,
      crit_compPowMover, crit_compPowMover, min_self]
  rcases lt_or_ge ((Alg).crit v) ((Alg).crit (compListMover a rest)) with hlt | hge
  · rw [min_eq_right hlt.le, compPrefixAct_fix_of_lt_crit a rest hlt]
    exact hlt.ne
  · rw [min_eq_left hge]
    exact (crit_lt_compPrefixAct_of_le a rest le_rfl).ne'

theorem crit_appPrefixList_compPow_comp_left_ne
    (a : Self ho) (rest : List (Self ho)) (v : Self ho) (m k : ℕ) :
    (Alg).crit (appPrefixListMover (a :: rest)
        ((Cmp).comp v (compPowMover (compListMover a rest) m))) ≠
      (Alg).crit (compPrefixListMover (a :: rest) (compPowMover (compListMover a rest) k)) := by
  rw [crit_appPrefixListMover, crit_compPrefixListMover_eq_min, crit_comp_eq_min,
      crit_compPowMover, crit_compPowMover, min_self]
  rcases lt_or_ge ((Alg).crit v) ((Alg).crit (compListMover a rest)) with hlt | hge
  · rw [min_eq_left hlt.le, compPrefixAct_fix_of_lt_crit a rest hlt]
    exact hlt.ne
  · rw [min_eq_right hge]
    exact (crit_lt_compPrefixAct_of_le a rest le_rfl).ne'

end MoverDefinitions

/-! ## Section 3. Code-Level Prefix Lists, Shifts, and Exact All-`n` `Fin 2` Reductions -/

section CodePrefixLists

/-- Iterated left-composition of a list of codes: `a₁ ∘ (a₂ ∘ (… ∘ w))`. -/
def compPrefixListCode (L : List Code) (w : Code) : Code :=
  L.foldr Code.comp w

/-- Iterated right-composition of a list of codes: `((w ∘ a₁) ∘ a₂) ∘ … ∘ a_r`. -/
def compSuffixListCode (w : Code) (L : List Code) : Code :=
  L.foldl Code.comp w

/-- Composition of a nonempty list of codes `a :: rest`: `a ∘ (b₁ ∘ … ∘ b_r)`. -/
def compListCode (a : Code) : List Code → Code
  | [] => a
  | b :: rest => .comp a (compListCode b rest)

/-- Total `codeShift` sum of a list of codes. -/
def listCodeShift : List Code → ℕ
  | [] => 0
  | a :: rest => codeShift a + listCodeShift rest

theorem listCodeShift_pos_of_cons (a : Code) (rest : List Code) :
    1 ≤ listCodeShift (a :: rest) := by
  have ha := codeShift_pos a
  simp only [listCodeShift]
  omega

theorem codeShift_appPrefixList (L : List Code) (w : Code) :
    codeShift (appPrefixList L w) = codeShift w := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    change codeShift (.app a (appPrefixList rest w)) = codeShift w
    simp only [codeShift, ih]

theorem codeShift_compPrefixListCode (L : List Code) (w : Code) :
    codeShift (compPrefixListCode L w) = listCodeShift L + codeShift w := by
  induction L with
  | nil => simp [compPrefixListCode, listCodeShift]
  | cons a rest ih =>
    change codeShift (.comp a (compPrefixListCode rest w)) = _
    simp only [codeShift, listCodeShift, ih, Nat.add_assoc]

theorem appPrefixList_append (M L : List Code) (w : Code) :
    appPrefixList (M ++ L) w = appPrefixList M (appPrefixList L w) := by
  induction M with
  | nil => rfl
  | cons a rest ih =>
    change Code.app a (appPrefixList (rest ++ L) w) = Code.app a (appPrefixList rest (appPrefixList L w))
    rw [ih]

theorem eval_appPrefixList {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (L : List Code) (w : Code) :
    RealizeQiSource.eval (universeComp ho) z (appPrefixList L w) =
      appPrefixListMover (L.map (RealizeQiSource.eval (universeComp ho) z))
        (RealizeQiSource.eval (universeComp ho) z w) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    change (universeAlgebra ho).app (RealizeQiSource.eval (universeComp ho) z a)
        (RealizeQiSource.eval (universeComp ho) z (appPrefixList rest w)) = _
    rw [ih]
    rfl

theorem eval_compPrefixListCode {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (L : List Code) (w : Code) :
    RealizeQiSource.eval (universeComp ho) z (compPrefixListCode L w) =
      compPrefixListMover (L.map (RealizeQiSource.eval (universeComp ho) z))
        (RealizeQiSource.eval (universeComp ho) z w) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    change (universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z a)
        (RealizeQiSource.eval (universeComp ho) z (compPrefixListCode rest w)) = _
    rw [ih]
    rfl

theorem eval_compSuffixListCode {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (w : Code) (L : List Code) :
    RealizeQiSource.eval (universeComp ho) z (compSuffixListCode w L) =
      compSuffixListMover (RealizeQiSource.eval (universeComp ho) z w)
        (L.map (RealizeQiSource.eval (universeComp ho) z)) := by
  induction L generalizing w with
  | nil => rfl
  | cons a rest ih =>
    change RealizeQiSource.eval (universeComp ho) z (compSuffixListCode (.comp w a) rest) = _
    rw [ih (.comp w a)]
    rfl

theorem eval_compListCode {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (a : Code) (rest : List Code) :
    RealizeQiSource.eval (universeComp ho) z (compListCode a rest) =
      compListMover (RealizeQiSource.eval (universeComp ho) z a)
        (rest.map (RealizeQiSource.eval (universeComp ho) z)) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    change (universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z a)
        (RealizeQiSource.eval (universeComp ho) z (compListCode b rest)) = _
    rw [ih b]
    rfl

/-- **Exact All-`n` `Fin 2` Reduction for Prefix-List App-vs-Comp Pairs (Unequal Critical Points)**
(with arbitrary outer `appPrefixList M` lift). -/
theorem two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M L : List Code) (w₁ w₂ : Code)
    (hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (appPrefixList L w₁)) ≠
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (compPrefixListCode L w₂))) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z
        ({appPrefixList (M ++ L) w₁, appPrefixList M (compPrefixListCode L w₂)} : Set Code) P ↔
      Observes (universeComp ho') z'
        ({appPrefixList (M ++ L) w₁, appPrefixList M (compPrefixListCode L w₂)} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z (compSuffixListCode w₂ L)) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' (compSuffixListCode w₂ L))) := by
  rw [appPrefixList_append, recover_appPrefixList_pair_iff z z' M,
      two_invariant_pair_of_crit_ne_iff_coinc z z' (appPrefixList L w₁) (compPrefixListCode L w₂) hne,
      eval_appPrefixList, eval_compPrefixListCode,
      eval_appPrefixList, eval_compPrefixListCode,
      coinc_appPrefixList_compPrefixList_iff, coinc_appPrefixList_compPrefixList_iff,
      eval_compSuffixListCode, eval_compSuffixListCode]

/-- **Exact All-`n` `Fin 2` Reduction for Prefix-List App-vs-Comp Pairs (Unequal `codeShift`)**:
zero critical-point hypotheses (covers equal-critical-point shielded pairs as well),
with arbitrary outer `appPrefixList M` lift. -/
theorem two_invariant_pair_appPrefixList_compPrefixList_of_shift_ne_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M L : List Code) (w₁ w₂ : Code)
    (hshift : codeShift w₁ ≠ listCodeShift L + codeShift w₂) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z
        ({appPrefixList (M ++ L) w₁, appPrefixList M (compPrefixListCode L w₂)} : Set Code) P ↔
      Observes (universeComp ho') z'
        ({appPrefixList (M ++ L) w₁, appPrefixList M (compPrefixListCode L w₂)} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z (compSuffixListCode w₂ L)) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' (compSuffixListCode w₂ L))) := by
  rw [appPrefixList_append, recover_appPrefixList_pair_iff z z' M]
  have hshift' : codeShift (appPrefixList L w₁) ≠ codeShift (compPrefixListCode L w₂) := by
    rw [codeShift_appPrefixList, codeShift_compPrefixListCode]
    exact hshift
  rw [GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc z z'
        (appPrefixList L w₁) (compPrefixListCode L w₂)
        (Or.inr (Or.inr (by
          have h := pairSep_of_codeShift_ne_base z .gen hshift'
          simpa only [substCode_gen] using h)))]
  change (Coinc (RealizeQiSource.eval (universeComp ho) z (appPrefixList L w₁))
            (RealizeQiSource.eval (universeComp ho) z (compPrefixListCode L w₂)) ↔
          Coinc (RealizeQiSource.eval (universeComp ho') z' (appPrefixList L w₁))
            (RealizeQiSource.eval (universeComp ho') z' (compPrefixListCode L w₂))) ↔ _
  rw [eval_appPrefixList, eval_compPrefixListCode,
      eval_appPrefixList, eval_compPrefixListCode,
      coinc_appPrefixList_compPrefixList_iff, coinc_appPrefixList_compPrefixList_iff,
      eval_compSuffixListCode, eval_compSuffixListCode]

/-! ## Section 4. Five Unconditional All-`n` `Fin 2` Invariance Families (Zero Hypotheses) -/

private theorem crit_lt_iff_movers_local
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u w : Code) :
    ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w)) ↔
    ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' u) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' w)) := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  rw [RealizeQiUniversality.critical H z L u, RealizeQiUniversality.critical H z L w,
      RealizeQiUniversality.critical H z' L' u, RealizeQiUniversality.critical H z' L' w,
      (RealizeAbstractTables.strict (universeAlgebra ho) z).lt_iff_lt,
      (RealizeAbstractTables.strict (universeAlgebra ho') z').lt_iff_lt]

private theorem act_crit_lt_iff_movers_local
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u w : Code) :
    ((universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z u)
        ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u)) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w)) ↔
    ((universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' u)
        ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' u)) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' w)) := by
  have h1 : (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z u)
        ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u)) =
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.app u u)) := by
    rw [RealizeQiSource.eval, (universeAlgebra ho).crit_app]
  have h2 : (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' u)
        ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' u)) =
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' (.app u u)) := by
    rw [RealizeQiSource.eval, (universeAlgebra ho').crit_app]
  rw [h1, h2]
  exact crit_lt_iff_movers_local z z' (.app u u) w

private theorem coinc_compPow_comp_right_suffix_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (y : Self ho) (a : Code) (rest : List Code) (v : Code) (k : ℕ) :
    Coinc (RealizeQiSource.eval (universeComp ho) y
        (.comp (compPowCode (compListCode a rest) (k + 1)) v))
      (compSuffixListMover (RealizeQiSource.eval (universeComp ho) y
          (compPowCode (compListCode a rest) k))
        ((a :: rest).map (RealizeQiSource.eval (universeComp ho) y))) ↔
    (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) y (compPowCode (compListCode a rest) (k + 1))) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) y v) := by
  let M₁ := compListMover (RealizeQiSource.eval (universeComp ho) y a)
    (rest.map (RealizeQiSource.eval (universeComp ho) y))
  have hrew : Coinc (RealizeQiSource.eval (universeComp ho) y
          (.comp (compPowCode (compListCode a rest) (k + 1)) v))
        (compSuffixListMover (RealizeQiSource.eval (universeComp ho) y
            (compPowCode (compListCode a rest) k))
          ((a :: rest).map (RealizeQiSource.eval (universeComp ho) y))) ↔
      Coinc ((universeComp ho).comp (compPowMover M₁ (k + 1))
          (RealizeQiSource.eval (universeComp ho) y v))
        (compPowMover M₁ (k + 1)) := by
    apply coinc_of_act_eq
    · change (universeAlgebra ho).crit ((universeComp ho).comp _ _) = _
      rw [eval_compPowCode, eval_compListCode]
    · rw [eval_compPowCode, eval_compListCode, List.map_cons]
      rw [crit_compSuffixListMover_eq_min, crit_compPowMover, crit_compPowMover, min_self]
    · intro x
      change (universeAlgebra ho).act ((universeComp ho).comp _ _) x = _
      rw [eval_compPowCode, eval_compListCode]
    · intro x
      rw [eval_compPowCode, eval_compListCode, List.map_cons]
      rw [act_compSuffixListMover_eq_comp_compListMover, (universeComp ho).act_comp,
          act_compPowMover_succ_right]
  rw [hrew]
  have hsym : Coinc ((universeComp ho).comp (compPowMover M₁ (k + 1))
        (RealizeQiSource.eval (universeComp ho) y v)) (compPowMover M₁ (k + 1)) ↔
      Coinc (compPowMover M₁ (k + 1))
        ((universeComp ho).comp (compPowMover M₁ (k + 1))
          (RealizeQiSource.eval (universeComp ho) y v)) := by
    simp only [Coinc, max_comm, eq_comm]
  rw [hsym, coinc_comp_right_iff, eval_compPowCode, eval_compListCode]

private theorem coinc_compPow_comp_left_suffix_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (y : Self ho) (a : Code) (rest : List Code) (v : Code) (k : ℕ) :
    Coinc (RealizeQiSource.eval (universeComp ho) y
        (.comp v (compPowCode (compListCode a rest) (k + 1))))
      (compSuffixListMover (RealizeQiSource.eval (universeComp ho) y
          (compPowCode (compListCode a rest) k))
        ((a :: rest).map (RealizeQiSource.eval (universeComp ho) y))) ↔
    (universeAlgebra ho).act
        (RealizeQiSource.eval (universeComp ho) y (compPowCode (compListCode a rest) (k + 1)))
        ((universeAlgebra ho).crit
          (RealizeQiSource.eval (universeComp ho) y (compPowCode (compListCode a rest) (k + 1)))) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) y v) := by
  let M₁ := compListMover (RealizeQiSource.eval (universeComp ho) y a)
    (rest.map (RealizeQiSource.eval (universeComp ho) y))
  have hrew : Coinc (RealizeQiSource.eval (universeComp ho) y
          (.comp v (compPowCode (compListCode a rest) (k + 1))))
        (compSuffixListMover (RealizeQiSource.eval (universeComp ho) y
            (compPowCode (compListCode a rest) k))
          ((a :: rest).map (RealizeQiSource.eval (universeComp ho) y))) ↔
      Coinc ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) y v)
          (compPowMover M₁ (k + 1)))
        (compPowMover M₁ (k + 1)) := by
    apply coinc_of_act_eq
    · change (universeAlgebra ho).crit ((universeComp ho).comp _ _) = _
      rw [eval_compPowCode, eval_compListCode]
    · rw [eval_compPowCode, eval_compListCode, List.map_cons]
      rw [crit_compSuffixListMover_eq_min, crit_compPowMover, crit_compPowMover, min_self]
    · intro x
      change (universeAlgebra ho).act ((universeComp ho).comp _ _) x = _
      rw [eval_compPowCode, eval_compListCode]
    · intro x
      rw [eval_compPowCode, eval_compListCode, List.map_cons]
      rw [act_compSuffixListMover_eq_comp_compListMover, (universeComp ho).act_comp,
          act_compPowMover_succ_right]
  rw [hrew]
  have hsym : Coinc ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) y v)
        (compPowMover M₁ (k + 1))) (compPowMover M₁ (k + 1)) ↔
      Coinc (compPowMover M₁ (k + 1))
        ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) y v)
          (compPowMover M₁ (k + 1))) := by
    simp only [Coinc, max_comm, eq_comm]
  rw [hsym, coinc_comp_left_iff, eval_compPowCode, eval_compListCode]

/-- **Family 1 — Unconditional Diagonal Heterogeneous Prefix-List App-vs-Comp**:
for all `M, rest : List Code` and all `a, u : Code` (zero hypotheses, all `n`). -/
theorem two_invariant_pair_prefixList_diag
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M : List Code) (a : Code) (rest : List Code) (u : Code)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList (M ++ (a :: rest)) u,
        appPrefixList M (compPrefixListCode (a :: rest) u)} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList (M ++ (a :: rest)) u,
        appPrefixList M (compPrefixListCode (a :: rest) u)} : Set Code) P := by
  have hshift : codeShift u ≠ listCodeShift (a :: rest) + codeShift u := by
    have hpos := listCodeShift_pos_of_cons a rest
    omega
  refine (two_invariant_pair_appPrefixList_compPrefixList_of_shift_ne_iff
    z z' M (a :: rest) u u hshift).mpr ?_ P
  rw [eval_compSuffixListCode, eval_compSuffixListCode,
      ← coinc_appPrefixList_compPrefixList_iff, ← coinc_appPrefixList_compPrefixList_iff,
      List.map_cons, List.map_cons,
      coinc_appPrefixList_compPrefixList_diag_iff, coinc_appPrefixList_compPrefixList_diag_iff,
      ← eval_compListCode, ← eval_compListCode]
  exact crit_lt_iff_movers_local z z' u (compListCode a rest)

/-- **Family 2 — Unconditional Self-List Prefix App-vs-Comp**:
for all `M, rest : List Code` and all `a, v : Code` (zero hypotheses, all `n`). -/
theorem two_invariant_pair_prefixList_selfList
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M : List Code) (a : Code) (rest : List Code) (v : Code)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList (M ++ (a :: rest)) (compListCode a rest),
        appPrefixList M (compPrefixListCode (a :: rest) v)} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList (M ++ (a :: rest)) (compListCode a rest),
        appPrefixList M (compPrefixListCode (a :: rest) v)} : Set Code) P := by
  have hne : (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z (appPrefixList (a :: rest) (compListCode a rest))) ≠
      (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z (compPrefixListCode (a :: rest) v)) := by
    rw [eval_appPrefixList, eval_compPrefixListCode, eval_compListCode, List.map_cons]
    exact (crit_compPrefixList_lt_appPrefixList_compList
      (RealizeQiSource.eval (universeComp ho) z a)
      (rest.map (RealizeQiSource.eval (universeComp ho) z))
      (RealizeQiSource.eval (universeComp ho) z v)).ne'
  refine (two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff
    z z' M (a :: rest) (compListCode a rest) v hne).mpr ?_ P
  rw [eval_compSuffixListCode, eval_compSuffixListCode,
      ← coinc_appPrefixList_compPrefixList_iff, ← coinc_appPrefixList_compPrefixList_iff,
      eval_compListCode, eval_compListCode, List.map_cons, List.map_cons,
      coinc_appPrefixList_compList_compPrefixList_iff,
      coinc_appPrefixList_compList_compPrefixList_iff,
      ← eval_compListCode, ← eval_compListCode]
  exact act_crit_lt_iff_movers_local z z' (compListCode a rest) v

/-- **Family 3 — Unconditional App-of-List Prefix App-vs-Comp**:
for all `M, rest : List Code` and all `a, v : Code` (zero hypotheses, all `n`). -/
theorem two_invariant_pair_prefixList_app_selfList
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M : List Code) (a : Code) (rest : List Code) (v : Code)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList (M ++ (a :: rest)) (.app v (compListCode a rest)),
        appPrefixList M (compPrefixListCode (a :: rest) v)} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList (M ++ (a :: rest)) (.app v (compListCode a rest)),
        appPrefixList M (compPrefixListCode (a :: rest) v)} : Set Code) P := by
  have hne : (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z
          (appPrefixList (a :: rest) (.app v (compListCode a rest)))) ≠
      (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z (compPrefixListCode (a :: rest) v)) := by
    rw [eval_appPrefixList, eval_compPrefixListCode, List.map_cons]
    change (universeAlgebra ho).crit (appPrefixListMover
        (RealizeQiSource.eval (universeComp ho) z a ::
          rest.map (RealizeQiSource.eval (universeComp ho) z))
        ((universeAlgebra ho).app (RealizeQiSource.eval (universeComp ho) z v)
          (RealizeQiSource.eval (universeComp ho) z (compListCode a rest)))) ≠ _
    rw [eval_compListCode]
    exact (crit_compPrefixList_lt_appPrefixList_app_compList
      (RealizeQiSource.eval (universeComp ho) z a)
      (rest.map (RealizeQiSource.eval (universeComp ho) z))
      (RealizeQiSource.eval (universeComp ho) z v)).ne'
  refine (two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff
    z z' M (a :: rest) (.app v (compListCode a rest)) v hne).mpr ?_ P
  rw [eval_compSuffixListCode, eval_compSuffixListCode,
      ← coinc_appPrefixList_compPrefixList_iff, ← coinc_appPrefixList_compPrefixList_iff,
      List.map_cons, List.map_cons]
  change Coinc (appPrefixListMover
        (RealizeQiSource.eval (universeComp ho) z a ::
          rest.map (RealizeQiSource.eval (universeComp ho) z))
        ((universeAlgebra ho).app (RealizeQiSource.eval (universeComp ho) z v)
          (RealizeQiSource.eval (universeComp ho) z (compListCode a rest)))) _ ↔
      Coinc (appPrefixListMover
        (RealizeQiSource.eval (universeComp ho') z' a ::
          rest.map (RealizeQiSource.eval (universeComp ho') z'))
        ((universeAlgebra ho').app (RealizeQiSource.eval (universeComp ho') z' v)
          (RealizeQiSource.eval (universeComp ho') z' (compListCode a rest)))) _
  rw [eval_compListCode, eval_compListCode,
      coinc_appPrefixList_app_compList_compPrefixList_iff,
      coinc_appPrefixList_app_compList_compPrefixList_iff,
      ← eval_compListCode, ← eval_compListCode]
  exact crit_lt_iff_movers_local z z' (compListCode a rest) v

/-- **Family 4 — Unconditional Iterated-Power Prefix-List App-vs-Comp**:
for all `M, rest : List Code`, `a : Code`, and all `m, k : ℕ` (zero hypotheses, all `n`). -/
theorem two_invariant_pair_prefixList_compPow
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M : List Code) (a : Code) (rest : List Code) (m k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList (M ++ (a :: rest)) (compPowCode (compListCode a rest) m),
        appPrefixList M (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList (M ++ (a :: rest)) (compPowCode (compListCode a rest) m),
        appPrefixList M (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))} : Set Code) P := by
  have hne : (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z
          (appPrefixList (a :: rest) (compPowCode (compListCode a rest) m))) ≠
      (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z
          (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))) := by
    rw [eval_appPrefixList, eval_compPrefixListCode, eval_compPowCode, eval_compPowCode,
        eval_compListCode, List.map_cons]
    exact (crit_compPrefixList_compPow_lt_appPrefixList_compPow
      (RealizeQiSource.eval (universeComp ho) z a)
      (rest.map (RealizeQiSource.eval (universeComp ho) z)) m k).ne'
  refine (two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff
    z z' M (a :: rest) (compPowCode (compListCode a rest) m)
    (compPowCode (compListCode a rest) k) hne).mpr ?_ P
  rw [eval_compSuffixListCode, eval_compSuffixListCode,
      ← coinc_appPrefixList_compPrefixList_iff, ← coinc_appPrefixList_compPrefixList_iff,
      eval_compPowCode, eval_compPowCode, eval_compPowCode, eval_compPowCode,
      eval_compListCode, eval_compListCode, List.map_cons, List.map_cons,
      coinc_appPrefixList_compPow_compPrefixList_compPow_iff,
      coinc_appPrefixList_compPow_compPrefixList_compPow_iff]

/-- **Family 5a — Unconditional Right-Composed Power Prefix-List App-vs-Comp**:
for all `M, rest : List Code`, `a, v : Code`, and all `k : ℕ` (zero hypotheses, all `n`). -/
theorem two_invariant_pair_prefixList_compPow_comp_right
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M : List Code) (a : Code) (rest : List Code) (v : Code) (k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList (M ++ (a :: rest)) (.comp (compPowCode (compListCode a rest) (k + 1)) v),
        appPrefixList M (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList (M ++ (a :: rest)) (.comp (compPowCode (compListCode a rest) (k + 1)) v),
        appPrefixList M (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))} : Set Code) P := by
  have hne : (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z
          (appPrefixList (a :: rest) (.comp (compPowCode (compListCode a rest) (k + 1)) v))) ≠
      (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z
          (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))) := by
    rw [eval_appPrefixList, eval_compPrefixListCode, List.map_cons]
    change (universeAlgebra ho).crit (appPrefixListMover
        (RealizeQiSource.eval (universeComp ho) z a ::
          rest.map (RealizeQiSource.eval (universeComp ho) z))
        ((universeComp ho).comp
          (RealizeQiSource.eval (universeComp ho) z (compPowCode (compListCode a rest) (k + 1)))
          (RealizeQiSource.eval (universeComp ho) z v))) ≠ _
    rw [eval_compPowCode, eval_compPowCode, eval_compListCode]
    exact crit_appPrefixList_compPow_comp_right_ne
      (RealizeQiSource.eval (universeComp ho) z a)
      (rest.map (RealizeQiSource.eval (universeComp ho) z))
      (RealizeQiSource.eval (universeComp ho) z v) (k + 1) k
  refine (two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff
    z z' M (a :: rest) (.comp (compPowCode (compListCode a rest) (k + 1)) v)
    (compPowCode (compListCode a rest) k) hne).mpr ?_ P
  rw [eval_compSuffixListCode, eval_compSuffixListCode,
      coinc_compPow_comp_right_suffix_iff, coinc_compPow_comp_right_suffix_iff]
  exact crit_lt_iff_movers_local z z' (compPowCode (compListCode a rest) (k + 1)) v

/-- **Family 5b — Unconditional Left-Composed Power Prefix-List App-vs-Comp**:
for all `M, rest : List Code`, `a, v : Code`, and all `k : ℕ` (zero hypotheses, all `n`). -/
theorem two_invariant_pair_prefixList_compPow_comp_left
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (M : List Code) (a : Code) (rest : List Code) (v : Code) (k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList (M ++ (a :: rest)) (.comp v (compPowCode (compListCode a rest) (k + 1))),
        appPrefixList M (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList (M ++ (a :: rest)) (.comp v (compPowCode (compListCode a rest) (k + 1))),
        appPrefixList M (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))} : Set Code) P := by
  have hne : (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z
          (appPrefixList (a :: rest) (.comp v (compPowCode (compListCode a rest) (k + 1))))) ≠
      (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z
          (compPrefixListCode (a :: rest) (compPowCode (compListCode a rest) k))) := by
    rw [eval_appPrefixList, eval_compPrefixListCode, List.map_cons]
    change (universeAlgebra ho).crit (appPrefixListMover
        (RealizeQiSource.eval (universeComp ho) z a ::
          rest.map (RealizeQiSource.eval (universeComp ho) z))
        ((universeComp ho).comp
          (RealizeQiSource.eval (universeComp ho) z v)
          (RealizeQiSource.eval (universeComp ho) z (compPowCode (compListCode a rest) (k + 1))))) ≠ _
    rw [eval_compPowCode, eval_compPowCode, eval_compListCode]
    exact crit_appPrefixList_compPow_comp_left_ne
      (RealizeQiSource.eval (universeComp ho) z a)
      (rest.map (RealizeQiSource.eval (universeComp ho) z))
      (RealizeQiSource.eval (universeComp ho) z v) (k + 1) k
  refine (two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff
    z z' M (a :: rest) (.comp v (compPowCode (compListCode a rest) (k + 1)))
    (compPowCode (compListCode a rest) k) hne).mpr ?_ P
  rw [eval_compSuffixListCode, eval_compSuffixListCode,
      coinc_compPow_comp_left_suffix_iff, coinc_compPow_comp_left_suffix_iff]
  exact act_crit_lt_iff_movers_local z z' (compPowCode (compListCode a rest) (k + 1)) v

end CodePrefixLists

#print axioms coinc_appPrefixList_compPrefixList_iff
#print axioms crit_appPrefixListMover_eq_compPrefixListMover_iff
#print axioms coinc_appPrefixList_compPrefixList_diag_iff
#print axioms coinc_appPrefixList_compList_compPrefixList_iff
#print axioms coinc_appPrefixList_app_compList_compPrefixList_iff
#print axioms coinc_appPrefixList_compPow_compPrefixList_compPow_iff
#print axioms two_invariant_pair_appPrefixList_compPrefixList_of_crit_ne_iff
#print axioms two_invariant_pair_appPrefixList_compPrefixList_of_shift_ne_iff
#print axioms two_invariant_pair_prefixList_diag
#print axioms two_invariant_pair_prefixList_selfList
#print axioms two_invariant_pair_prefixList_app_selfList
#print axioms two_invariant_pair_prefixList_compPow
#print axioms two_invariant_pair_prefixList_compPow_comp_right
#print axioms two_invariant_pair_prefixList_compPow_comp_left

end LogicUnity.CrossRepo.GeminiRecoverPrefixListAdjunction

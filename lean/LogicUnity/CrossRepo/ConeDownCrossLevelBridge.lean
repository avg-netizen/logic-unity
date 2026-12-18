import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.DotConeCompactRankEndpoint
import LogicUnity.CrossRepo.O14Gain2Exact
import R1Calculator

/-!
# CONE (Down Direction), Cross-Level Bridge Analysis: Iterated Multi-Level Hull Collapse,
# Supremum Strength `strM`, Family-Level `MultiStrongKF`, and Exact Pointwise `.ask` Obstruction

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction:
`∀ k, ∃ m, index (level k) < fundamentalGain m`) on top of the self-contained Step A+B core
(Sections 1–9, inherited verbatim from `2026-12-18-ConeDownStepB.lean`) under the fresh module
`LogicUnity.CrossRepo.ConeDownCrossLevelBridge`:

- **Section 10 (Iterated Multi-Level Hull Collapse Upgrade & Uniform `N ≥ 2` Reduction):**
  Generalizes `hull_collapse_upgrade` / `multiStrongK_upgrade_omegaN` from a single level step
  (`k + 1 < N`) to arbitrary multi-level jumps `k < j < N` (`hull_collapse_upgrade_iter`,
  `multiStrongK_upgrade_omegaN_iter`, `multiStrongK_upgrade_omegaN_top`), closing the `N ≥ 3`
  upgrade gap and reducing full `CONE` Down (`cone_down_of_top_psiN_bridge`) to the single
  canonical ordinal bridge `MultiStrongK N 0 _ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)`
  for each `N ≥ 2` (with exact equivalence `MultiStrongK 2 0 _ (ΩN 2) T ↔ MultiStrongK 2 0 _ (psiN 2 1 (capN 2)) T`).
- **Section 11 (Supremum Strength Functional `strM`, Supremum Closure, and Structural Laws):**
  Proves `stageRel_zero_le`, `multiStrongK_omegaN_all`, defines `strM N k hkN T`, and proves
  supremum closure (`multiStrongK_strM`), the exact `< ΩN (k + 2)` characterization
  (`multiStrongK_iff_le_strM`), `stageRel`-monotonicity (`strM_mono_stageRel`), and `seedK` /
  `nodeF (seedK)` growth laws (`strM_seedK_ge`, `strM_nodeF_seedK_ge`).
- **Section 12 (Family-Level `MultiStrongKF`, `boostKF`, `towerKF`, and Level-0 `psiN` Join):**
  Lifts `boostK` and `towerK` to arbitrary families `P : Fam (Tree (sig (k + 1)))` (`boostKF`,
  `towerKF`) and proves the `N = 2, k = 0` hull-join criterion `multiStrongK_psiN_join`.
- **Section 13 (Exact Pointwise `.ask`-Diagonalization Obstruction & `R1Calculator` Checks):**
  Proves `not_baseK_pointwise_diagonal` and `not_baseK_pointwise_diagonal_seedK`: for any `h`
  satisfying `BaseK N 0 0 t (one h)`, there is an explicit family `g : Tree (sig 0) → U (sig 0)`
  with `∀ w, BaseK N 0 0 t (one (g w))` whose diagonal `fun x => g x x` equals `Tree.s` and
  fails `BaseK N 0 0 t`. This formally rules out any pointwise `.ask (newSlot)` transfer (or
  singleton `strM` / `min strM evalM` level-1 valuation) on arbitrary trees.
-/

namespace LogicUnity.CrossRepo.ConeDownCrossLevelBridge

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotBuchholzReferenceSource
open LogicUnity.CrossRepo.DotBuchholzReference
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain)
open LogicUnity.CrossRepo.DotConeCompactRank (fundamentalTree fundamentalGain_exact mass mass_normal)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}
private noncomputable abbrev ht0 := LogicUnity.CrossRepo.DotConeCompactRank.height

private theorem one_le_of_pos {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

/-! ### Section 1: `sig` Indexing, ZFC Multi-Level Height `evalM`, and Exact Surjectivity `repM` -/

section EvalM

theorem sig_length (k : ℕ) : (sig k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sig, extend, ih]

theorem sig_get_eq : ∀ (k : ℕ) (j : Fin (sig k).length),
    (sig k).get j = Tree (sig j.val)
  | 0, j => absurd j.isLt (by simp [sig])
  | k + 1, j => by
    change (extend (sig k)).get j = Tree (sig j.val)
    by_cases h : j.val < (sig k).length
    · have hj : j = oldSlot ⟨j.val, h⟩ := by apply Fin.ext; rfl
      rw [hj, oldSlot_get]
      exact sig_get_eq k ⟨j.val, h⟩
    · have hj : j = newSlot (sig k) := eq_newSlot_of_not_old j h
      rw [hj, newSlot_get]
      simp only [newSlot, sig_length]

/-- Cast a reply from slot `j` in `sig k` to `Tree (sig j.val)`. -/
def slotToTree {k : ℕ} (j : Fin (sig k).length) (x : (sig k).get j) : Tree (sig j.val) :=
  cast (sig_get_eq k j) x

/-- Cast `Tree (sig j.val)` into slot `j` of `sig k`. -/
def treeToSlot {k : ℕ} (j : Fin (sig k).length) (t : Tree (sig j.val)) : (sig k).get j :=
  cast (sig_get_eq k j).symm t

@[simp] theorem slotToTree_treeToSlot {k : ℕ} (j : Fin (sig k).length) (t : Tree (sig j.val)) :
    slotToTree j (treeToSlot j t) = t := by
  simp [slotToTree, treeToSlot]

@[simp] theorem treeToSlot_slotToTree {k : ℕ} (j : Fin (sig k).length) (x : (sig k).get j) :
    treeToSlot j (slotToTree j x) = x := by
  simp [slotToTree, treeToSlot]

/-- Auxiliary structural recursion for `evalM (k + 1)` given `evalM` on all strictly smaller levels. -/
noncomputable def evalMStep (k : ℕ) (evalPrev : ∀ j : ℕ, j < k + 1 → Tree (sig j) → O) :
    Tree (sig (k + 1)) → O
  | .z => 0
  | .s t => evalMStep k evalPrev t + 1
  | .lim f => ⨆ n : ℕ, evalMStep k evalPrev (f (n + 1))
  | .ask j f =>
      have hj : j.val < k + 1 := Nat.lt_of_lt_of_eq j.isLt (sig_length (k + 1))
      ⨆ α : Set.Iio (ΩN (j.val + 1)),
        ⨅ x : {t : Tree (sig j.val) // α.val ≤ evalPrev j.val hj t},
          evalMStep k evalPrev (f (treeToSlot j x.val))
termination_by structural t => t

/-- ZFC-unconditional multi-level ordinal height `evalM k : Tree (sig k) → O`.
At `k = 0`, `evalM 0 = DotConeCompactRank.height`. -/
noncomputable def evalM : ∀ k : ℕ, Tree (sig k) → O
  | 0 => ht0
  | k + 1 => evalMStep k (fun j _ => evalM j)

@[simp] theorem evalM_zero_level (t : Tree (sig 0)) : evalM 0 t = ht0 t := by
  rw [evalM]

@[simp] theorem evalM_zero_tree (k : ℕ) : evalM k .z = 0 := by
  cases k with
  | zero => simp [ht0, DotConeCompactRank.height]
  | succ k => simp [evalM, evalMStep]

@[simp] theorem evalM_succ_tree (k : ℕ) (t : Tree (sig k)) : evalM k (.s t) = evalM k t + 1 := by
  cases k with
  | zero => simp [ht0, DotConeCompactRank.height]
  | succ k => simp [evalM, evalMStep]

@[simp] theorem evalM_lim_tree (k : ℕ) (f : ℕ → Tree (sig k)) :
    evalM k (.lim f) = ⨆ n : ℕ, evalM k (f (n + 1)) := by
  cases k with
  | zero => simp [ht0, DotConeCompactRank.height]
  | succ k => simp [evalM, evalMStep]

theorem evalM_ask_tree (k : ℕ) (j : Fin (sig (k + 1)).length)
    (f : (sig (k + 1)).get j → Tree (sig (k + 1))) :
    evalM (k + 1) (.ask j f) =
      ⨆ α : Set.Iio (ΩN (j.val + 1)),
        ⨅ x : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
          evalM (k + 1) (f (treeToSlot j x.val)) := by
  simp [evalM, evalMStep]

theorem card_Iio_omegaN (m : ℕ) :
    #(Set.Iio (ΩN m)) = Cardinal.lift.{1, 0} (ℵ_ (m : Ordinal.{0})) := by
  rw [Cardinal.mk_Iio_ordinal (ΩN m), ΩN, ← Cardinal.ord_aleph, Cardinal.card_ord]

theorem aleph_le_lt_succ {j k : ℕ} (hjk : j < k + 1) :
    (ℵ_ ((j + 1 : ℕ) : Ordinal.{0})) < ℵ_ ((k + 2 : ℕ) : Ordinal.{0}) :=
  Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast Nat.succ_lt_succ hjk)

theorem ht0_lt_omegaN_one (t : Tree (sig 0)) : ht0 t < ΩN 1 := by
  induction t with
  | z => exact omegaN_pos 1
  | s t ih => exact omegaN_succ_succ ih
  | lim f ih =>
    have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((1 : ℕ) : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat]
      exact aleph0_lt_aleph_succ 0
    exact iSup_lt_omegaN_succ hnat (fun n => ih (n + 1))
  | ask j => exact absurd j.isLt (by simp [sig])

/-- Unconditional ZFC cardinal bound: `evalM k t < ΩN (k + 1)` for every `k : ℕ` and
`t : Tree (sig k)` (uses regularity of `ℵ_{k+1}` only; no Continuum Hypothesis). -/
theorem evalM_lt_omegaN_succ : ∀ (k : ℕ) (t : Tree (sig k)), evalM k t < ΩN (k + 1)
  | 0, t => by rw [evalM_zero_level]; exact ht0_lt_omegaN_one t
  | k + 1, t => by
    induction t with
    | z =>
      rw [evalM_zero_tree]
      exact omegaN_pos (k + 2)
    | s t ih =>
      rw [evalM_succ_tree]
      exact omegaN_succ_succ ih
    | lim f ih =>
      rw [evalM_lim_tree]
      have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 2 : ℕ) : Ordinal.{0})) := by
        rw [Cardinal.lift_id, Cardinal.mk_nat]
        exact aleph0_lt_aleph_succ (k + 1)
      exact iSup_lt_omegaN_succ hnat (fun n => ih (n + 1))
    | ask j f ih =>
      rw [evalM_ask_tree]
      have hj : j.val < k + 1 := Nat.lt_of_lt_of_eq j.isLt (sig_length (k + 1))
      have hcard : #(Set.Iio (ΩN (j.val + 1))) <
          Cardinal.lift.{1, 0} (ℵ_ ((k + 2 : ℕ) : Ordinal.{0})) := by
        rw [card_Iio_omegaN (j.val + 1)]
        exact Cardinal.lift_lt.mpr (aleph_le_lt_succ hj)
      refine iSup_lt_omegaN_succ hcard (fun α => ?_)
      by_cases hne : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t}
      · obtain ⟨x⟩ := hne
        exact (ciInf_le (OrderBot.bddBelow _) x).trans_lt (ih (treeToSlot j x.val))
      · haveI : IsEmpty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} := not_nonempty_iff.mp hne
        have h0 : (⨅ x : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
            evalM (k + 1) (f (treeToSlot j x.val))) = 0 := by
          rw [iInf, Set.range_eq_empty, Ordinal.sInf_empty]
        rw [h0]
        exact omegaN_pos (k + 2)

theorem exists_aleph_eq_of_lt_succ {k : ℕ} {c : Cardinal.{0}}
    (h0 : ℵ₀ ≤ c) (hlt : c < ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) :
    ∃ j ≤ k, c = ℵ_ (j : Ordinal.{0}) := by
  induction k with
  | zero =>
    have hle : c ≤ ℵ₀ := by
      have hs : ℵ_ ((1 : ℕ) : Ordinal.{0}) = Order.succ (ℵ₀ : Cardinal.{0}) := by
        rw [show ((1 : ℕ) : Ordinal.{0}) = (0 : Ordinal.{0}) + 1 by norm_num,
          ← Cardinal.succ_aleph, Cardinal.aleph_zero]
      exact Order.le_of_lt_succ (hs ▸ hlt)
    exact ⟨0, le_rfl, (le_antisymm hle h0).trans Cardinal.aleph_zero.symm⟩
  | succ k ih =>
    have hs : ℵ_ ((k + 2 : ℕ) : Ordinal.{0}) = Order.succ (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
      rw [Nat.cast_succ, ← Cardinal.succ_aleph]
    have hle : c ≤ ℵ_ ((k + 1 : ℕ) : Ordinal.{0}) := Order.le_of_lt_succ (hs ▸ hlt)
    rcases lt_or_eq_of_le hle with hlt' | rfl
    · obtain ⟨j, hjk, hj⟩ := ih hlt'
      exact ⟨j, Nat.le_succ_of_le hjk, hj⟩
    · exact ⟨k + 1, le_rfl, rfl⟩

/-- Exact surjectivity of `evalM k` onto `Set.Iio (ΩN (k + 1))`, unconditional in ZFC. -/
theorem exists_repM : ∀ (k : ℕ) (α : O), α < ΩN (k + 1) → ∃ t : Tree (sig k), evalM k t = α := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro α hα
    induction α using Ordinal.limitRecOn with
    | zero => exact ⟨.z, evalM_zero_tree k⟩
    | add_one α ihα =>
      obtain ⟨t, ht⟩ := ihα ((lt_add_one α).trans hα)
      exact ⟨.s t, by rw [evalM_succ_tree, ht]⟩
    | limit α hlim ihα =>
      have hcof_ge : ℵ₀ ≤ α.cof :=
        Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hlim)
      have hcof_lt : α.cof < ℵ_ ((k + 1 : ℕ) : Ordinal.{0}) :=
        (Ordinal.cof_le_card α).trans_lt (lt_omegaN_iff_card_lt.mp hα)
      obtain ⟨j, hjk, hj⟩ := exists_aleph_eq_of_lt_succ hcof_ge hcof_lt
      obtain ⟨s, hs_cof, hs_card⟩ := Order.exists_cof_eq (α := Set.Iio α)
      rw [Ordinal.cof_Iio, ← Ordinal.lift_cof] at hs_card
      cases j with
      | zero =>
        have hs0 : #s = Cardinal.lift.{1, 0} ℵ₀ := by
          rw [hs_card, hj]; simp
        have hnat : #(ULift.{1, 0} ℕ) = #s := by
          rw [Cardinal.mk_uLift, Cardinal.mk_nat, hs0]
        obtain ⟨e⟩ := Cardinal.eq.mp hnat
        have hlt (n : ℕ) : (e (ULift.up n)).val.val < α := (e (ULift.up n)).val.property
        choose f hf using fun n : ℕ => ihα (e (ULift.up n)).val.val (hlt n) ((hlt n).trans hα)
        refine ⟨.lim (fun n => f (n - 1)), ?_⟩
        rw [evalM_lim_tree]
        apply le_antisymm
        · exact Ordinal.iSup_le fun n => (hf n).le.trans (hlt n).le
        · refine le_of_forall_lt fun β hβ => ?_
          obtain ⟨x, hx, hβx⟩ := hs_cof ⟨β + 1, hlim.add_one_lt hβ⟩
          obtain ⟨⟨n⟩, hn⟩ := e.surjective ⟨x, hx⟩
          have hxn : (e (ULift.up n)).val.val = x.val := congrArg (fun u => u.val.val) hn
          have h1 : x.val = evalM k (f n) := by rw [hf n, hxn]
          have hβx' : β < x.val := lt_of_lt_of_le (lt_add_one β) hβx
          exact (hβx'.trans_eq h1).trans_le
            (Ordinal.le_iSup (fun m => evalM k (f (m + 1 - 1))) n)
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          have hj'lt : j' < k' + 1 := Nat.lt_of_succ_le hjk
          have hs_eq : #(Set.Iio (ΩN (j' + 1))) = #s := by
            rw [card_Iio_omegaN (j' + 1), hs_card, hj]
          obtain ⟨e⟩ := Cardinal.eq.mp hs_eq
          let g (β : Set.Iio (ΩN (j' + 1))) : O :=
            ⨆ γ : Set.Iic β, (e γ.val).val.val
          have hg_lt (β : Set.Iio (ΩN (j' + 1))) : g β < α := by
            refine Ordinal.lift_iSup_lt_of_lt_cof ?_ (fun γ => (e γ.val).val.property)
            rw [← Ordinal.lift_cof, hj, Cardinal.lift_id']
            have hsub : #(Set.Iic β) ≤ #(Set.Iio (β.val + 1)) := by
              refine Cardinal.mk_le_of_injective (f := fun γ => ⟨γ.val.val, Set.mem_Iio.mpr (Order.lt_add_one_iff.mpr γ.2)⟩) ?_
              intro a b hab
              exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab))
            apply hsub.trans_lt
            rw [Cardinal.mk_Iio_ordinal (β.val + 1)]
            exact Cardinal.lift_lt.mpr (lt_omegaN_iff_card_lt.mp (omegaN_succ_succ β.2))
          have hg_mono : Monotone g := by
            intro β₁ β₂ hβ
            exact ciSup_le fun γ => le_ciSup_of_le Ordinal.bddAbove_of_small
              ⟨γ.val, γ.2.trans hβ⟩ le_rfl
          choose repG hrepG using fun β : Set.Iio (ΩN (j' + 1)) =>
            ihα (g β) (hg_lt β) ((hg_lt β).trans hα)
          let slot : Fin (sig (k' + 1)).length := ⟨j', by rw [sig_length]; exact hj'lt⟩
          let f : (sig (k' + 1)).get slot → Tree (sig (k' + 1)) := fun x =>
            repG ⟨evalM j' (slotToTree slot x), evalM_lt_omegaN_succ j' _⟩
          refine ⟨.ask slot f, ?_⟩
          rw [evalM_ask_tree]
          apply le_antisymm
          · refine Ordinal.iSup_le fun β => ?_
            obtain ⟨t₀, ht₀⟩ := ihk j' hj'lt β.val β.2
            have hmem : β.val ≤ evalM j' t₀ := ht₀.ge
            calc (⨅ x : {t : Tree (sig j') // β.val ≤ evalM j' t},
                    evalM (k' + 1) (f (treeToSlot slot x.val)))
                ≤ evalM (k' + 1) (f (treeToSlot slot t₀)) :=
                  ciInf_le (OrderBot.bddBelow _) (⟨t₀, hmem⟩ : {t : Tree (sig j') // β.val ≤ evalM j' t})
              _ = g ⟨evalM j' t₀, evalM_lt_omegaN_succ j' t₀⟩ := by
                  simp only [f, slotToTree_treeToSlot, hrepG]
              _ = g β := by congr 1; exact Subtype.ext ht₀
              _ ≤ α := (hg_lt β).le
          · refine le_of_forall_lt fun γ hγ => ?_
            obtain ⟨x, hx, hγx⟩ := hs_cof ⟨γ + 1, hlim.add_one_lt hγ⟩
            obtain ⟨β, hβ⟩ := e.surjective ⟨x, hx⟩
            have hgx : x.val ≤ g β := by
              have hx' : (e β).val.val = x.val := congrArg (fun u => u.val.val) hβ
              rw [← hx']
              exact le_ciSup Ordinal.bddAbove_of_small (⟨β, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic β)
            have hinf : g β ≤ ⨅ y : {t : Tree (sig j') // β.val ≤ evalM j' t},
                evalM (k' + 1) (f (treeToSlot slot y.val)) := by
              obtain ⟨t₀, ht₀⟩ := ihk j' hj'lt β.val β.2
              haveI : Nonempty {t : Tree (sig j') // β.val ≤ evalM j' t} := ⟨⟨t₀, ht₀.ge⟩⟩
              refine le_ciInf fun y => ?_
              simp only [f, slotToTree_treeToSlot, hrepG]
              exact hg_mono y.2
            have hγx' : γ < x.val := lt_of_lt_of_le (lt_add_one γ) hγx
            exact (hγx'.trans_le (hgx.trans hinf)).trans_le
              (Ordinal.le_iSup (fun β : Set.Iio (ΩN (j' + 1)) =>
                ⨅ y : {t : Tree (sig j') // β.val ≤ evalM j' t},
                  evalM (k' + 1) (f (treeToSlot slot y.val))) β)

/-- Noncomputable representative `repM k α h : Tree (sig k)` with `evalM k (repM k α h) = α`. -/
noncomputable def repM (k : ℕ) (α : O) (h : α < ΩN (k + 1)) : Tree (sig k) :=
  Classical.choose (exists_repM k α h)

theorem evalM_repM (k : ℕ) (α : O) (h : α < ΩN (k + 1)) : evalM k (repM k α h) = α :=
  Classical.choose_spec (exists_repM k α h)

/-- Every threshold `α < ΩN (k + 1)` has a nonempty witness set `{t // α ≤ evalM k t}`. -/
theorem nonempty_above_evalM (k : ℕ) (α : O) (h : α < ΩN (k + 1)) :
    Nonempty {t : Tree (sig k) // α ≤ evalM k t} :=
  ⟨⟨repM k α h, (evalM_repM k α h).ge⟩⟩

end EvalM

/-! ### Section 2: Structural Exponentiation on `evalM k` & Canonical Owner Stack -/

section StructuralExp

/-- Structural helper: for `d, t : Tree (sig k)`, `evalM k d + ω ^ (evalM k t) ≤ evalM k (nodeI d t)`. -/
theorem evalM_nodeI_ge (k : ℕ) (d t : Tree (sig k)) :
    evalM k d + ω ^ (evalM k t) ≤ evalM k (nodeI d t) := by
  induction t generalizing d with
  | z =>
    simp [nodeI]
  | s t ih =>
    rw [evalM_succ_tree, opow_add_one, nodeI, evalM_lim_tree]
    have hiter : ∀ m : ℕ, evalM k d + ω ^ evalM k t * (m : O) ≤
        evalM k ((fun u => nodeI u t)^[m] d) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact (add_le_add ihm le_rfl).trans (ih _)
    have hcof : ∀ z < evalM k d + ω ^ evalM k t * ω,
        ∃ n : ℕ, z < evalM k d + ω ^ evalM k t * ((2 ^ (n + 1) : ℕ) : O) := by
      intro z hz
      have hnorm := (isNormal_add_right (evalM k d)).comp
        (isNormal_mul_right (opow_pos (evalM k t) omega0_pos))
      obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hz
      exact ⟨n, hn.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))⟩
    refine le_of_forall_lt fun z hz => ?_
    obtain ⟨n, hn⟩ := hcof z hz
    exact hn.trans_le ((hiter (2 ^ (n + 1))).trans
      (Ordinal.le_iSup (fun m => evalM k (dy (fun u => nodeI u t) d (m + 1))) n))
  | lim f ih =>
    rw [evalM_lim_tree, nodeI, evalM_lim_tree]
    have hnorm := (isNormal_add_right (evalM k d)).comp (isNormal_opow one_lt_omega0)
    change ((fun x => evalM k d + x) ∘ fun x => ω ^ x) (⨆ n, evalM k (f (n + 1))) ≤ _
    rw [Order.IsNormal.map_iSup hnorm Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun n => (ih (n + 1) d).trans
      (Ordinal.le_iSup (fun m => evalM k (nodeI d (f (m + 1)))) n)
  | ask j f ih =>
    cases k with
    | zero => exact absurd j.isLt (by simp [sig])
    | succ k' =>
      rw [nodeI, evalM_ask_tree, evalM_ask_tree]
      haveI : Nonempty (Set.Iio (ΩN (j.val + 1))) := ⟨⟨0, omegaN_pos (j.val + 1)⟩⟩
      have hnorm := (isNormal_add_right (evalM (k' + 1) d)).comp (isNormal_opow one_lt_omega0)
      change ((fun x => evalM (k' + 1) d + x) ∘ fun x => ω ^ x) _ ≤ _
      rw [Order.IsNormal.map_iSup hnorm Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun α => ?_
      haveI : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} :=
        nonempty_above_evalM j.val α.val α.2
      have hinf : evalM (k' + 1) d + ω ^ (⨅ x : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
            evalM (k' + 1) (f (treeToSlot j x.val))) ≤
          ⨅ x : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
            evalM (k' + 1) (nodeI d (f (treeToSlot j x.val))) := by
        refine le_ciInf fun x => ?_
        have hle : (⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
            evalM (k' + 1) (f (treeToSlot j y.val))) ≤ evalM (k' + 1) (f (treeToSlot j x.val)) :=
          ciInf_le (OrderBot.bddBelow _) x
        exact (hnorm.monotone hle).trans (ih (treeToSlot j x.val) d)
      exact hinf.trans (Ordinal.le_iSup
        (fun β : Set.Iio (ΩN (j.val + 1)) =>
          ⨅ x : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
            evalM (k' + 1) (nodeI d (f (treeToSlot j x.val)))) α)

/-- Structural exponentiation for `foldReqI`: whenever each reply step increases `evalM k` by at
least `1`, `foldReqI` grows by at least `+ ω ^ (evalM k t)`. -/
theorem evalM_foldReqI_ge {k : ℕ} (r : Fin (sig (k + 1)).length)
    (H : (sig (k + 1)).get r → Tree (sig (k + 1)) → Tree (sig (k + 1)))
    (hH : ∀ x d, evalM (k + 1) d + 1 ≤ evalM (k + 1) (H x d))
    (d t : Tree (sig (k + 1))) :
    evalM (k + 1) d + ω ^ (evalM (k + 1) t) ≤ evalM (k + 1) (foldReqI r H d t) := by
  induction t generalizing d with
  | z =>
    rw [evalM_zero_tree, opow_zero, foldReqI, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (r.val + 1) := omegaN_pos (r.val + 1)
    haveI : Nonempty {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t} :=
      nonempty_above_evalM r.val 0 h0
    have hinf : evalM (k + 1) d + 1 ≤
        ⨅ x : {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r x.val) d) :=
      le_ciInf fun x => hH (treeToSlot r x.val) d
    exact hinf.trans (Ordinal.le_iSup
      (fun α : Set.Iio (ΩN (r.val + 1)) =>
        ⨅ x : {t : Tree (sig r.val) // α.val ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r x.val) d)) ⟨0, h0⟩)
  | s t ih =>
    rw [evalM_succ_tree, opow_add_one, foldReqI, evalM_lim_tree]
    have hiter : ∀ m : ℕ, evalM (k + 1) d + ω ^ evalM (k + 1) t * (m : O) ≤
        evalM (k + 1) ((fun u => foldReqI r H u t)^[m] d) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact (add_le_add ihm le_rfl).trans (ih _)
    refine le_of_forall_lt fun z hz => ?_
    have hnorm := (isNormal_add_right (evalM (k + 1) d)).comp
      (isNormal_mul_right (opow_pos (evalM (k + 1) t) omega0_pos))
    obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hz
    have hn' : z < evalM (k + 1) d + ω ^ evalM (k + 1) t * ((2 ^ (n + 1) : ℕ) : O) :=
      hn.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
    exact hn'.trans_le ((hiter (2 ^ (n + 1))).trans
      (Ordinal.le_iSup (fun m => evalM (k + 1) (dy (fun u => foldReqI r H u t) d (m + 1))) n))
  | lim f ih =>
    rw [evalM_lim_tree, foldReqI, evalM_lim_tree]
    have hnorm := (isNormal_add_right (evalM (k + 1) d)).comp (isNormal_opow one_lt_omega0)
    change ((fun x => evalM (k + 1) d + x) ∘ fun x => ω ^ x) (⨆ n, evalM (k + 1) (f (n + 1))) ≤ _
    rw [Order.IsNormal.map_iSup hnorm Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun n => (ih (n + 1) d).trans
      (Ordinal.le_iSup (fun m => evalM (k + 1) (foldReqI r H d (f (m + 1)))) n)
  | ask j f ih =>
    rw [foldReqI, evalM_ask_tree, evalM_ask_tree]
    haveI : Nonempty (Set.Iio (ΩN (j.val + 1))) := ⟨⟨0, omegaN_pos (j.val + 1)⟩⟩
    have hnorm := (isNormal_add_right (evalM (k + 1) d)).comp (isNormal_opow one_lt_omega0)
    change ((fun x => evalM (k + 1) d + x) ∘ fun x => ω ^ x) _ ≤ _
    rw [Order.IsNormal.map_iSup hnorm Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun α => ?_
    haveI : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} :=
      nonempty_above_evalM j.val α.val α.2
    have hinf : evalM (k + 1) d + ω ^ (⨅ x : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
          evalM (k + 1) (f (treeToSlot j x.val))) ≤
        ⨅ x : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
          evalM (k + 1) (foldReqI r H d (f (treeToSlot j x.val))) := by
      refine le_ciInf fun x => ?_
      exact (hnorm.monotone (ciInf_le (OrderBot.bddBelow _) x)).trans (ih (treeToSlot j x.val) d)
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (j.val + 1)) =>
        ⨅ x : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
          evalM (k + 1) (foldReqI r H d (f (treeToSlot j x.val)))) α)

/-- Canonical owner-environment bundle at depth `k : ℕ`, matching the recursion of
`pendingPositive` starting from `R0`, `none`. -/
structure CanonEnv (k : ℕ) where
  G : Config (sig k)
  R : Ready G
  o : DotConeForest.Form
  h : Bounded (sig k).length o

def canonEnv : ∀ k : ℕ, CanonEnv k
  | 0 => ⟨DotConeCompactRank.G0, DotConeCompactRank.R0, none, bounded_none 0⟩
  | k + 1 =>
      let E := canonEnv k
      ⟨pushed E.G E.o, E.R.push E.o E.h, active E.G E.o, active_bounded E.G E.o⟩

abbrev algsK (k : ℕ) : Algs (sig k) :=
  boundedAlgs (canonEnv k).R (canonEnv k).o (canonEnv k).h

abbrev seedK (k : ℕ) : U (sig k) :=
  seed (canonEnv k).R (canonEnv k).o (canonEnv k).h

abbrev muK (k : ℕ) : C (sig k) :=
  mu (canonEnv k).R (canonEnv k).o (canonEnv k).h

abbrev zeroK (k : ℕ) : C (sig k) → C (sig k) :=
  zero (canonEnv k).R (canonEnv k).o (canonEnv k).h

abbrev pendingK (k n : ℕ) : U (sig k) :=
  pendingPositive n (canonEnv k).R (canonEnv k).o (canonEnv k).h

theorem pendingK_succ (k n : ℕ) :
    pendingK k (n + 1) =
      readScoped (zeroK k) (muK k) (pendingK (k + 1) n .z) (pendingK k n) := rfl

theorem evalM_ready_alg_i_ge : ∀ {k : ℕ} {G : Config (sig k)} (R : Ready G)
    (r : Fin (sig k).length) (d t : Tree (sig k)),
    evalM k d + ω ^ (evalM k t) ≤ evalM k ((R.alg r).i d t) := by
  intro k G R r
  induction hrv : r.val using Nat.strong_induction_on generalizing r with
  | h m ihm =>
    cases k with
    | zero => exact absurd r.isLt (by simp [sig])
    | succ k' =>
      intro d t
      rw [Ready.alg]
      simp only [reqAlgs]
      refine evalM_foldReqI_ge r _ (fun x u => ?_) d t
      split
      · exact (add_le_add le_rfl (one_le_of_pos (opow_pos _ omega0_pos))).trans
          (evalM_nodeI_ge (k' + 1) u (R.liftReply r x))
      · rename_i j hj
        have hjlt : j < m := hrv ▸ R.wellTyped r j hj
        have hstep := ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl u (R.liftReply r x)
        exact (add_le_add le_rfl (one_le_of_pos (opow_pos _ omega0_pos))).trans hstep

theorem evalM_boundedAlgs_i_ge {k : ℕ} {G : Config (sig k)} (R : Ready G)
    (o : DotConeForest.Form) (hb : Bounded (sig k).length o) (d t : Tree (sig k)) :
    evalM k d + ω ^ (evalM k t) ≤ evalM k ((boundedAlgs R o hb).i d t) := by
  cases o with
  | none =>
    simp only [boundedAlgs, nodeAlgs]
    exact evalM_nodeI_ge k d t
  | some j =>
    simp only [boundedAlgs]
    exact evalM_ready_alg_i_ge R ⟨j, hb j rfl⟩ d t

theorem evalM_algsK_i_ge (k : ℕ) (d t : Tree (sig k)) :
    evalM k d + ω ^ (evalM k t) ≤ evalM k ((algsK k).i d t) :=
  evalM_boundedAlgs_i_ge (canonEnv k).R (canonEnv k).o (canonEnv k).h d t

theorem evalM_seedK_gt (k : ℕ) (v : Tree (sig k)) :
    evalM k v < evalM k (seedK k v) := by
  have h := evalM_algsK_i_ge k v v
  exact (lt_add_of_pos_right (evalM k v) (opow_pos (evalM k v) omega0_pos)).trans_le h

theorem evalM_opow_le_seedK (k : ℕ) (v : Tree (sig k)) :
    ω ^ (evalM k v) ≤ evalM k (seedK k v) :=
  le_add_self.trans (evalM_algsK_i_ge k v v)

end StructuralExp

/-! ### Section 3: Uniform `N`-Cardinal `GenHull` Arithmetic for `ConeBuchholzNCardinal.psiN` -/

section UniformHullArith

theorem constN_E_and_ge {N k : ℕ} (hkN : k < N) {c : O} (hc : c ∈ [baseN N]) :
    E c ∧ ΩN (k + 1) ≤ c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  cases N with
  | zero => omega
  | succ N' => exact ⟨omegaN_succ_E N', omegaN_strictMono.monotone (by omega)⟩

theorem psiStack_E_and_ge {N d k : ℕ} (hd : d ≤ N - 1 - k) (hkN : k < N)
    {f : O → O} (hf : f ∈ psiStack N d) (x : O) :
    E (f x) ∧ ΩN (k + 1) ≤ f x := by
  induction d with
  | zero => simp [psiStack] at hf
  | succ d ih =>
    simp only [psiStack, List.mem_cons] at hf
    rcases hf with rfl | hf'
    · have hj : k + 1 ≤ N - 1 - d := by omega
      have hspec := genPsi_spec (N - 1 - d) [baseN N] (psiStack N d) x
        (baseN_lt_omegaN_succ (N - 1 - d))
      have hbase : ΩN (k + 1) ≤ baseN (N - 1 - d) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show N - 1 - d ≠ 0 by omega)
        rw [hm]
        change ΩN (k + 1) ≤ ΩN (m + 1)
        exact omegaN_strictMono.monotone (by omega)
      exact ⟨hspec.2.2.e, hbase.trans hspec.1.le⟩
    · exact ih (Nat.le_of_succ_le hd) hf'

theorem fsN_E_and_ge {N k : ℕ} (hkN : k < N) {f : O → O} (hf : f ∈ fsN N k) (x : O) :
    E (f x) ∧ ΩN (k + 1) ≤ f x :=
  psiStack_E_and_ge le_rfl hkN hf x

/-- Every ordinal `< ΩN (k + 1)` in `GenHull [baseN N] (fsN N k) a` lies strictly below `a`. -/
theorem oldHull_gen {N k : ℕ} (hkN : k < N) {a z : O} (ha : E a)
    (hz : z < ΩN (k + 1)) (h : GenHull [baseN N] (fsN N k) a z) : z < a := by
  induction h with
  | old hlt => exact hlt
  | c hc => exact False.elim ((constN_E_and_ge hkN hc).2.not_gt hz)
  | add _ _ ih1 ih2 =>
    exact plus ha (ih1 (le_self_add.trans_lt hz)) (ih2 (le_add_self.trans_lt hz))
  | exp _ ih =>
    exact pow ha (ih ((right_le_opow _ one_lt_omega0).trans_lt hz))
  | app hf _ _ =>
    exact False.elim ((fsN_E_and_ge hkN hf _).2.not_gt hz)

/-- Uniform hull interpolation at level `k < N` for `GenHull [baseN N] (fsN N k)`. -/
theorem interpolate_gen {N k : ℕ} (hkN : k < N) {a z t : O}
    (ha : E a) (hc : GenHull [baseN N] (fsN N k) a z) (ht : 0 < t) (v : O)
    (hz : z < v + ω ^ t) :
    ∃ y < t, GenHull [baseN N] (fsN N k) a y ∧ z < v + ω ^ (y + 1) := by
  have atom {w : O} (c : GenHull [baseN N] (fsN N k) a w) {u : O} (h : ω ^ w < u + ω ^ t) :
      ∃ y < t, GenHull [baseN N] (fsN N k) a y ∧ ω ^ w < u + ω ^ (y + 1) := by
    rcases le_or_gt (ω ^ w) u with b | b
    · exact ⟨0, ht, .old (ep ha), b.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))⟩
    have m : w < t := by
      by_contra! k'
      exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos k')).trans_eq
        (add_omega0_opow b))
    exact ⟨w, m, c, ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le le_add_self⟩
  induction hc generalizing v with
  | @old z b =>
    rcases lt_or_ge z t with hzt | htz
    · exact ⟨z, hzt, .old b,
        ((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le le_add_self⟩
    · obtain ⟨y, u, m⟩ := O11Gain2.pre ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) ht hz
      exact ⟨y, u, .old (u.trans (htz.trans_lt b)), m _ (lt_add_one _)⟩
  | @c c hc =>
    have hE : ω ^ c = c := (constN_E_and_ge hkN hc).1
    simpa only [hE] using atom (.c hc) (u := v) (by rwa [hE])
  | @exp w cw _ => exact atom cw hz
  | @app f x hf cx _ =>
    have hE : ω ^ (f x) = f x := (fsN_E_and_ge hkN hf x).1
    simpa only [hE] using atom (.app hf cx) (u := v) (by rwa [hE])
  | @add x y _ _ ihx ihy =>
    rcases le_total x v with b | b
    · have k' : y < v - x + ω ^ t := by
        apply (add_lt_add_iff_left x).mp
        rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b]
      obtain ⟨w, m, c, g⟩ := ihy _ k'
      exact ⟨w, m, c, by
        simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using
          (add_lt_add_iff_left x).mpr g⟩
    · have k' : y < 0 + ω ^ t := by
        rw [zero_add]
        exact (add_lt_add_iff_left v).mp ((add_le_add b le_rfl).trans_lt hz)
      obtain ⟨i, u, c, fi⟩ := ihx v (le_self_add.trans_lt hz)
      obtain ⟨j, w, g, fj⟩ := ihy _ k'
      rw [zero_add] at fj
      have inc {b' d' : O} (h : b' ≤ d') : ω ^ (b' + 1) ≤ ω ^ (d' + 1) :=
        opow_le_opow_right omega0_pos (add_le_add h le_rfl)
      refine ⟨max i j, max_lt u w, ?_, ?_⟩
      · rcases le_total i j with hij | hji
        · rwa [max_eq_right hij]
        · rwa [max_eq_left hji]
      · have f' : x < v + ω ^ (max i j + 1) :=
          fi.trans_le (add_le_add le_rfl (inc (le_max_left ..)))
        have q : x - v < ω ^ (max i j + 1) :=
          (add_lt_add_iff_left v).mp (by rwa [Ordinal.add_sub_cancel_of_le b])
        simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using
          (add_lt_add_iff_left v).mpr
            (isPrincipal_add_omega0_opow _ q (fj.trans_le (inc (le_max_right ..))))

/-- Helper: every epsilon number `≥ ΩN (k + 1)` is divisible on the left by `ΩN (k + 1)`. -/
theorem mod_omegaN_eq_zero_of_E_ge {k : ℕ} {c : O} (hE : E c) (hle : ΩN (k + 1) ≤ c) :
    c % ΩN (k + 1) = 0 := by
  have hdiv : ΩN (k + 1) ∣ c := by
    refine ⟨ω ^ (c - ΩN (k + 1)), ?_⟩
    calc c = ω ^ c := hE.symm
      _ = ω ^ (ΩN (k + 1) + (c - ΩN (k + 1))) := by rw [Ordinal.add_sub_cancel_of_le hle]
      _ = ω ^ ΩN (k + 1) * ω ^ (c - ΩN (k + 1)) := Ordinal.opow_add ..
      _ = ΩN (k + 1) * ω ^ (c - ΩN (k + 1)) := by rw [omegaN_succ_E k]
  exact Ordinal.mod_eq_zero_of_dvd hdiv

/-- Remainder bound for `GenHull [baseN N] (fsN N k)`: for `a < ΩN (k + 1)` with `E a`,
every `y` in the hull has `y % ΩN (k + 1) < a`. -/
theorem mod_omegaN_lt {N k : ℕ} (hkN : k < N) {a y : O}
    (ha : E a) (ha_lt : a < ΩN (k + 1)) (hy : GenHull [baseN N] (fsN N k) a y) :
    y % ΩN (k + 1) < a := by
  have hΩpos : (0 : O) < ΩN (k + 1) := omegaN_pos (k + 1)
  induction hy with
  | @old z hz =>
    rw [Ordinal.mod_eq_of_lt (hz.trans ha_lt)]
    exact hz
  | @c c hc =>
    rw [mod_omegaN_eq_zero_of_E_ge (constN_E_and_ge hkN hc).1 (constN_E_and_ge hkN hc).2]
    exact ep ha
  | @app f x hf _ _ =>
    rw [mod_omegaN_eq_zero_of_E_ge (fsN_E_and_ge hkN hf x).1 (fsN_E_and_ge hkN hf x).2]
    exact ep ha
  | @exp x hx _ =>
    rcases lt_or_ge x (ΩN (k + 1)) with hlt | hge
    · have hxa : x < a := oldHull_gen hkN ha hlt hx
      have hpow : ω ^ x < a := pow ha hxa
      rw [Ordinal.mod_eq_of_lt (hpow.trans ha_lt)]
      exact hpow
    · have hdiv : ΩN (k + 1) ∣ ω ^ x := by
        refine ⟨ω ^ (x - ΩN (k + 1)), ?_⟩
        calc ω ^ x = ω ^ (ΩN (k + 1) + (x - ΩN (k + 1))) := by rw [Ordinal.add_sub_cancel_of_le hge]
          _ = ω ^ ΩN (k + 1) * ω ^ (x - ΩN (k + 1)) := Ordinal.opow_add ..
          _ = ΩN (k + 1) * ω ^ (x - ΩN (k + 1)) := by rw [omegaN_succ_E k]
      rw [Ordinal.mod_eq_zero_of_dvd hdiv]
      exact ep ha
  | @add x y _ _ ihx ihy =>
    have hx_eq : x = ΩN (k + 1) * (x / ΩN (k + 1)) + x % ΩN (k + 1) := (Ordinal.div_add_mod ..).symm
    have hy_eq : y = ΩN (k + 1) * (y / ΩN (k + 1)) + y % ΩN (k + 1) := (Ordinal.div_add_mod ..).symm
    rcases eq_zero_or_pos (y / ΩN (k + 1)) with hq0 | hqpos
    · have hyr : y = y % ΩN (k + 1) := by
        conv_lhs => rw [hy_eq, hq0, mul_zero, zero_add]
      have hsum : x % ΩN (k + 1) + y % ΩN (k + 1) < ΩN (k + 1) :=
        (plus ha ihx ihy).trans ha_lt
      have hxy : x + y = ΩN (k + 1) * (x / ΩN (k + 1)) + (x % ΩN (k + 1) + y % ΩN (k + 1)) := by
        conv_lhs => rw [hx_eq, hyr, add_assoc]
      have hmod : (x + y) % ΩN (k + 1) = x % ΩN (k + 1) + y % ΩN (k + 1) := by
        rw [hxy, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hsum]
      rw [hmod]
      exact plus ha ihx ihy
    · have hq1 : (1 : O) ≤ y / ΩN (k + 1) := one_le_of_pos hqpos
      have hΩ_add : x % ΩN (k + 1) + ΩN (k + 1) * (y / ΩN (k + 1)) =
          ΩN (k + 1) * (y / ΩN (k + 1)) := by
        have h1 : x % ΩN (k + 1) < ΩN (k + 1) := Ordinal.mod_lt x hΩpos.ne'
        have h3 : x % ΩN (k + 1) + ΩN (k + 1) = ΩN (k + 1) := by
          conv_rhs => rw [← omegaN_succ_E k]
          conv_lhs => rhs; rw [← omegaN_succ_E k]
          exact add_omega0_opow (by rwa [omegaN_succ_E k])
        calc x % ΩN (k + 1) + ΩN (k + 1) * (y / ΩN (k + 1))
            = x % ΩN (k + 1) + ΩN (k + 1) * (1 + (y / ΩN (k + 1) - 1)) := by
              rw [Ordinal.add_sub_cancel_of_le hq1]
          _ = x % ΩN (k + 1) + (ΩN (k + 1) + ΩN (k + 1) * (y / ΩN (k + 1) - 1)) := by
              rw [mul_add, mul_one]
          _ = (x % ΩN (k + 1) + ΩN (k + 1)) + ΩN (k + 1) * (y / ΩN (k + 1) - 1) := by
              rw [add_assoc]
          _ = ΩN (k + 1) + ΩN (k + 1) * (y / ΩN (k + 1) - 1) := by rw [h3]
          _ = ΩN (k + 1) * (1 + (y / ΩN (k + 1) - 1)) := by rw [mul_add, mul_one]
          _ = ΩN (k + 1) * (y / ΩN (k + 1)) := by
              rw [Ordinal.add_sub_cancel_of_le hq1]
      have hxy : x + y = ΩN (k + 1) * (x / ΩN (k + 1) + y / ΩN (k + 1)) + y % ΩN (k + 1) := by
        calc x + y
            = ΩN (k + 1) * (x / ΩN (k + 1)) +
                ((x % ΩN (k + 1) + ΩN (k + 1) * (y / ΩN (k + 1))) + y % ΩN (k + 1)) := by
              conv_lhs => rw [hx_eq, hy_eq]
              simp only [add_assoc]
          _ = ΩN (k + 1) * (x / ΩN (k + 1)) +
                (ΩN (k + 1) * (y / ΩN (k + 1)) + y % ΩN (k + 1)) := by rw [hΩ_add]
          _ = ΩN (k + 1) * (x / ΩN (k + 1) + y / ΩN (k + 1)) + y % ΩN (k + 1) := by
              rw [mul_add, add_assoc]
      have hmod : (x + y) % ΩN (k + 1) = y % ΩN (k + 1) := by
        rw [hxy, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.mod_lt y hΩpos.ne')]
      rw [hmod]
      exact ihy

/-- Consequence of `mod_omegaN_lt`: any `y < D + ΩN (k + 1)` with `D ≤ y` satisfies
`y ≤ D + (y % ΩN (k + 1))` (without requiring `D` to lie in the hull). -/
theorem le_add_mod_omegaN {k : ℕ} {D y : O} (hDy : D ≤ y) (hlt : y < D + ΩN (k + 1)) :
    y ≤ D + y % ΩN (k + 1) := by
  have hΩpos : (0 : O) < ΩN (k + 1) := omegaN_pos (k + 1)
  have hD_eq : D + ΩN (k + 1) = ΩN (k + 1) * (D / ΩN (k + 1) + 1) := by
    have hrem : D % ΩN (k + 1) + ΩN (k + 1) = ΩN (k + 1) := by
      have h1 := Ordinal.mod_lt D hΩpos.ne'
      conv_rhs => rw [← omegaN_succ_E k]
      conv_lhs => rhs; rw [← omegaN_succ_E k]
      exact add_omega0_opow (by rwa [omegaN_succ_E k])
    calc D + ΩN (k + 1)
        = ΩN (k + 1) * (D / ΩN (k + 1)) + (D % ΩN (k + 1) + ΩN (k + 1)) := by
          rw [← add_assoc, Ordinal.div_add_mod]
      _ = ΩN (k + 1) * (D / ΩN (k + 1)) + ΩN (k + 1) := by rw [hrem]
      _ = ΩN (k + 1) * (D / ΩN (k + 1) + 1) := by rw [mul_add, mul_one]
  have hq_le : y / ΩN (k + 1) ≤ D / ΩN (k + 1) := by
    by_contra! hgt
    have h1 : D / ΩN (k + 1) + 1 ≤ y / ΩN (k + 1) := Order.add_one_le_of_lt hgt
    have h2 : D + ΩN (k + 1) ≤ y := by
      rw [hD_eq]
      exact (mul_le_mul_right h1 _).trans (le_self_add.trans_eq (Ordinal.div_add_mod y (ΩN (k + 1))))
    exact hlt.not_ge h2
  have hq_ge : D / ΩN (k + 1) ≤ y / ΩN (k + 1) := by
    by_contra! hlt'
    have h1 : y / ΩN (k + 1) + 1 ≤ D / ΩN (k + 1) := Order.add_one_le_of_lt hlt'
    have h2 : y < ΩN (k + 1) * (y / ΩN (k + 1) + 1) := by
      rw [mul_add, mul_one]
      conv_lhs => rw [← Ordinal.div_add_mod y (ΩN (k + 1))]
      exact (add_lt_add_iff_left _).mpr (Ordinal.mod_lt y hΩpos.ne')
    have h3 : ΩN (k + 1) * (y / ΩN (k + 1) + 1) ≤ D :=
      (mul_le_mul_right h1 _).trans (le_self_add.trans_eq (Ordinal.div_add_mod D (ΩN (k + 1))))
    exact (h2.trans_le h3).not_ge hDy
  have hqeq : y / ΩN (k + 1) = D / ΩN (k + 1) := le_antisymm hq_le hq_ge
  calc y = ΩN (k + 1) * (D / ΩN (k + 1)) + y % ΩN (k + 1) := by
        rw [← hqeq, Ordinal.div_add_mod]
    _ ≤ (ΩN (k + 1) * (D / ΩN (k + 1)) + D % ΩN (k + 1)) + y % ΩN (k + 1) :=
        add_le_add le_self_add le_rfl
    _ = D + y % ΩN (k + 1) := by rw [Ordinal.div_add_mod]

end UniformHullArith

/-! ### Section 4: Uniform Level-`k` Lower Semantics (`TestK`, `groundK`, `bodiesK`, `nodesK`, `diagonalK`, `StrongK`) -/

section LevelKLowerSemantics

abbrev Fam (α : Type) := α → Prop
abbrev RelK (k : ℕ) (α : Type) := Tree (sig k) → α → α → Prop
abbrev Check (α : Type) := O → O → Fam α → Prop

def one {α : Type} (a : α) : Fam α := (· = a)
def pair {α β γ : Type} (op : α → β → γ) (P : Fam α) (L : Fam β) : Fam γ :=
  fun w => ∃ g, P g ∧ ∃ b, L b ∧ w = op g b
def aboveK (k : ℕ) (i : O) : Fam (Tree (sig k)) := fun v => i ≤ evalM k v

def DropK (k : ℕ) {α : Type} (r : RelK k α) (p : O) (P L : Fam α) : Prop :=
  ∀ ⦃x : Tree (sig k)⦄, p ≤ evalM k x → ∀ ⦃v⦄, P v → ∃ u, L u ∧ r x u v

def PartK (k : ℕ) {α : Type} (r : RelK k α) (R : Check α) (P : Fam α) (q w : O) : Prop :=
  ∃ L, R q w L ∧ DropK k r q P L

/-- Level-`k` lower test structure generalizing `O14Gain2.Test` to `Tree (sig k)` with `evalM k`
and `GenHull [baseN N] (fsN N k)`. -/
structure TestK (N k : ℕ) (α : Type) where
  r : RelK k α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, PartK k r R P b w) →
    (∀ a, E a → p < a → a < ΩN (k + 1) → ∀ z < t, GenHull [baseN N] (fsN N k) a z →
      ∃ q < a, ∃ w, z < w ∧ PartK k r R P q w) → R p t P

theorem TestK.project {N k : ℕ} {α : Type} (A : TestK N k α) {p t : O} {P Q : Fam α}
    (d : A.R p t P) (l : DropK k A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem TestK.weaken {N k : ℕ} {α : Type} (A : TestK N k α) {p q t w : O} {P : Fam α}
    (d : A.R p t P) (h : p ≤ q) (hw : w ≤ t) : A.R q w P := by
  have u : PartK k A.r A.R P p t := ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ _ z _ => ⟨p, h.trans_lt l, t, z.trans_le hw, u⟩

def LiftK (N k : ℕ) {α β : Type} (A : TestK N k α) (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def promoteK (N k : ℕ) (hkN : k < N) {α β : Type} (A : TestK N k α) (op : α → β → α)
    (r : RelK k β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : TestK N k β where
  r := r
  refl := re
  R := LiftK N k A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : PartK k r (LiftK N k A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        PartK k A.r A.R (pair op G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (A.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine A.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen hkN e c ht v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Cofinality of a family `G : Fam (U (sig k))` below `a` under `evalM k`. -/
def CofK (k : ℕ) (G : Fam (U (sig k))) (a : O) : Prop :=
  ∀ y < a, ∃ g, G g ∧ ∃ x, y ≤ evalM k x ∧ evalM k (g x) < a

/-- Base lower test on `U (sig k)` using `evalM k` and `GenReflect [baseN N] (fsN N k)`. -/
def BaseK (N k : ℕ) : Check (U (sig k)) := fun p t G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ evalM k x → evalM k x < evalM k (g x)) ∧
  ∀ ⦃a⦄, p < a → a < ΩN (k + 1) → CofK k G a → GenReflect [baseN N] (fsN N k) a t

def groundK (N k : ℕ) : TestK N k (U (sig k)) where
  r := fun x g f => evalM k (g x) ≤ evalM k (f x)
  refl := fun _ _ => le_rfl
  R := BaseK N k
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w, hw, l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa ha_lt c
    have close {q w} (qa : q < a)
        (v : PartK k (fun x g f => evalM k (g x) ≤ evalM k (f x)) (BaseK N k) G q w) :
        GenReflect [baseN N] (fsN N k) a w := by
      obtain ⟨J, j, s'⟩ := v
      apply j.2 qa ha_lt
      intro y ya
      obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
      obtain ⟨w, hw, m⟩ := s' ((le_max_left ..).trans hx) hg
      exact ⟨_, hw, _, (le_max_right ..).trans hx, m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
    rw [GenReflect]
    refine ⟨e, ?_⟩
    intro z hz f y l
    obtain ⟨q, qa, w, j, v⟩ := co a e pa ha_lt z hz f
    obtain ⟨b', h', k', r'⟩ := (close qa v).sub j f l
    exact ⟨b', h', k', r'⟩

def bodiesK (N k : ℕ) (hkN : k < N) : TestK N k (C (sig k)) :=
  promoteK N k hkN (groundK N k) (fun g b => b g)
    (fun x b c => ∀ g, evalM k (b g x) ≤ evalM k (c g x))
    (fun _ _ _ => le_rfl)
    (fun h => h)

/-- Rolling iteration (`2^(n+1)` steps, matching `evalM_lim_tree`) for any `TestK N k`. -/
theorem rollK {N k : ℕ} {α β : Type} (A : TestK N k α) (op : α → β → α)
    {p t w : O} {P Q : Fam α} {L : Fam β}
    (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L))
    (sel : ∀ ⦃x⦄, p ≤ evalM k x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g (n + 1)) v) : A.R p (t + w * ω) Q := by
  have aux (j : ℕ) : ∃ H, A.R p (t + w * (j : O)) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨P, d, fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H, r, h⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, step r, fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨_, h g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : PartK k A.r A.R Q p (t + w * ((2 ^ (n + 1) : ℕ) : O)) := by
    obtain ⟨H, r, h⟩ := aux (2 ^ (n + 1))
    refine ⟨H, r, fun x hx v hv => ?_⟩
    obtain ⟨g, hg, b, hb, l⟩ := sel hx hv n
    exact ⟨_, h g hg b hb, l⟩
  refine A.join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  have hnorm := (isNormal_add_right t).comp (isNormal_mul_right u)
  obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
  have hj' : z < t + w * ((2 ^ (j + 1) : ℕ) : O) :=
    hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
  exact ⟨p, pa, _, hj', sub j⟩

/-- Successor lift rule (`t ↦ t + 1`) for `LiftK`. -/
theorem riseK {N k : ℕ} {α β : Type} (A : TestK N k α) (op : α → β → α) (s : β → β)
    {p t : O} {L : Fam β}
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g (n + 1)) (op g (s b)))
    (d : LiftK N k A op p t L) : LiftK N k A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [bill, opow_add_one]
  refine rollK A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

/-- Generalized `Scheme` at level `k`, supporting all 4 constructors of `Tree (sig k)`,
including `.ask j f` via `csInf_mem` on ordinals. -/
structure SchemeK (N k : ℕ) {α : Type} (A : TestK N k α) (op : α → Tree (sig k) → α) : Prop where
  trans : ∀ {x u v w}, A.r x u v → A.r x v w → A.r x u w
  lim : ∀ x g v n, A.r x (op g (v (n + 1))) (op g (.lim v))
  suc : ∀ x g y n, A.r x (dy (fun a => op a y) g (n + 1)) (op g (.s y))
  ask : ∀ x g (j : Fin (sig k).length) (f : (sig k).get j → Tree (sig k))
    (α : Set.Iio (ΩN (j.val + 1))),
    ∃ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
      A.r x (op g (f (treeToSlot j y.val))) (op g (.ask j f))
  zero_all : ∀ {p t P}, A.R p t P → A.R p (t + 1) (pair op P (aboveK k 0))

/-- Level-`k` node iteration: `A.R p t P → A.R p (t + ω^i) (pair op P (aboveK k i))`.
Handles `.ask j f` uniformly via `SchemeK.ask` (ordinal infimum attainment). -/
theorem nodesK {N k : ℕ} {α : Type} {A : TestK N k α} {op : α → Tree (sig k) → α}
    (m : SchemeK N k A op) (i : O) {p t : O} {P : Fam α}
    (d : A.R p t P) : A.R p (t + ω ^ i) (pair op P (aboveK k i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]
    exact m.zero_all d
  | add_one i ih =>
    rw [opow_add_one]
    refine rollK A op (L := aboveK k i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
    rintro x _ _ ⟨g, hg, y, hy, rfl⟩ n
    refine ⟨g, hg, ?_⟩
    have hk : i < evalM k y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z =>
      rw [evalM_zero_tree] at hk
      exact False.elim ((not_lt_of_ge (zero_le (a := i))) hk)
    | s y =>
      rw [evalM_succ_tree] at hk
      exact ⟨y, Order.lt_add_one_iff.mp hk, m.suc x g y n⟩
    | lim v hv =>
      rw [evalM_lim_tree] at hk
      obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp hk
      obtain ⟨w, hw, r⟩ := hv (b + 1) bh
      exact ⟨w, hw, m.trans r (m.lim x g v b)⟩
    | ask j f hf =>
      cases k with
      | zero => exact absurd j.isLt (by simp [sig])
      | succ k' =>
        rw [evalM_ask_tree] at hk
        obtain ⟨α, hα⟩ := Ordinal.lt_iSup_iff.mp hk
        obtain ⟨y₀, hy₀⟩ := m.ask x g j f α
        have hi_y₀ : i < evalM (k' + 1) (f (treeToSlot j y₀.val)) :=
          lt_of_lt_of_le hα (ciInf_le (OrderBot.bddBelow _) y₀)
        obtain ⟨w, hw, r⟩ := hf (treeToSlot j y₀.val) hi_y₀
        exact ⟨w, hw, m.trans r hy₀⟩
  | limit i li ih =>
    have sub (j) (u : j < i) : PartK k A.r A.R (pair op P (aboveK k i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨g, hg, y, hy, rfl⟩
      exact ⟨_, ⟨g, hg, y, u.le.trans hy, rfl⟩, A.refl ..⟩
    refine A.join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

/-- Level-`k` diagonalization to `ΩN (k + 1)` using `interpolate_gen` and `oldHull_gen`. -/
theorem diagonalK {N k : ℕ} (hkN : k < N) {α : Type} {A : TestK N k α}
    {op : α → Tree (sig k) → α} (m : SchemeK N k A op)
    {p t : O} {P Q : Fam α} (d : A.R p t P)
    (s : ∀ ⦃x⦄, p ≤ evalM k x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bill t (ΩN (k + 1))) Q := by
  have sub (i) (l : p ≤ i) : PartK k A.r A.R Q i (t + ω ^ i) := by
    refine ⟨_, nodesK m i (A.weaken d l le_rfl), fun x hx v hv => ?_⟩
    obtain ⟨g, hg, u⟩ := s (l.trans hx) hv
    exact ⟨_, ⟨g, hg, x, hx, rfl⟩, u⟩
  refine A.join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa _ z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_gen hkN e c (omegaN_pos (k + 1)) t hz
  have ya : y + 1 < a := plus e (oldHull_gen hkN e hy fy) (big e)
  exact ⟨_, max_lt pa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

/-- `seedK k` satisfies `BaseK N k 0 0` at every level `k < N`. -/
theorem seedK_base (N k : ℕ) : (groundK N k).R 0 0 (one (seedK k)) := by
  constructor
  · rintro _ rfl x _
    exact evalM_seedK_gt k x
  · intro a pa _ hcof
    rw [GenReflect]
    refine ⟨?_, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
    have hlog : Ordinal.log ω a < a :=
      (Ordinal.lt_opow_iff_log_lt one_lt_omega0 pa.ne').mp h
    obtain ⟨_, rfl, x, hx, hlt⟩ := hcof (Ordinal.log ω a) hlog
    have hlog1 : Ordinal.log ω a + 1 < a :=
      (Order.add_one_le_of_lt (hx.trans_lt (evalM_seedK_gt k x))).trans_lt hlt
    obtain ⟨_, rfl, x', hx', hlt'⟩ := hcof (Ordinal.log ω a + 1) hlog1
    have hpow : ω ^ (Ordinal.log ω a + 1) < a :=
      ((opow_le_opow_right omega0_pos hx').trans (evalM_opow_le_seedK k x')).trans_lt hlt'
    exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 a).not_gt hpow

/-- Family-level strength at level `k`: `LiftK` of `bodiesK N k` along `readScoped (zeroK k)`. -/
def StrongKF (N k : ℕ) (hkN : k < N) (p α : O) (L : Fam (Tree (sig (k + 1)))) : Prop :=
  LiftK N k (bodiesK N k hkN) (readScoped (zeroK k)) p α L

/-- `StrongK N k hkN α T`: level-`k` lower strength of a single level-`(k + 1)` tree `T`
via `readScoped`. -/
def StrongK (N k : ℕ) (hkN : k < N) (α : O) (T : Tree (sig (k + 1))) : Prop :=
  StrongKF N k hkN 0 α (one T)

/-- Successor rule for `StrongK`: `StrongK α T → StrongK (α + 1) (.s T)`. -/
theorem strongK_succ {N k : ℕ} (hkN : k < N) {α : O} {T : Tree (sig (k + 1))}
    (h : StrongK N k hkN α T) : StrongK N k hkN (α + 1) (.s T) := by
  have hr := riseK (bodiesK N k hkN) (readScoped (zeroK k)) Tree.s
    (fun x c t n g => by
      change evalM k (dy (fun d => readScoped (zeroK k) d t) c (n + 1) g x) ≤
        evalM k (readScoped (zeroK k) c (.s t) g x)
      rw [readScoped, evalM_lim_tree]
      exact Ordinal.le_iSup (fun m => evalM k (dy (fun d => readScoped (zeroK k) d t) c (m + 1) g x)) n)
    h
  intro q v G hq d
  apply (bodiesK N k hkN).project (hr hq d)
  rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
  exact ⟨_, ⟨c, hc, .s T, ⟨T, rfl, rfl⟩, rfl⟩, fun _ => le_rfl⟩

/-- Limit rule for `StrongK`: `∀ n, StrongK (f n) (T (n + 1)) → StrongK (⨆ n, f n) (.lim T)`. -/
theorem strongK_lim {N k : ℕ} (hkN : k < N) {f : ℕ → O} {T : ℕ → Tree (sig (k + 1))}
    (h : ∀ n, StrongK N k hkN (f n) (T (n + 1))) :
    StrongK N k hkN (⨆ n, f n) (.lim T) := by
  intro q v G hq d
  have sub (n : ℕ) : PartK k (bodiesK N k hkN).r (bodiesK N k hkN).R
      (pair (readScoped (zeroK k)) G (one (.lim T))) q (bill v (f n)) := by
    refine ⟨_, h n hq d, ?_⟩
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    refine ⟨_, ⟨c, hc, T (n + 1), rfl, rfl⟩, fun g => ?_⟩
    rw [readScoped, evalM_lim_tree]
    exact Ordinal.le_iSup (fun m => evalM k (readScoped (zeroK k) c (T (m + 1)) g x)) n
  refine (bodiesK N k hkN).join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a e qa _ z hz c
  rcases eq_zero_or_pos (⨆ n, f n) with h0 | hpos
  · exact ⟨q, qa, _, hz.trans_le (by rw [h0]; exact add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := _)))),
      sub 0⟩
  obtain ⟨y, hy, _, m⟩ := interpolate_gen hkN e c hpos v hz
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
  exact ⟨q, qa, bill v (f n),
    m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hn))),
    sub n⟩

/-- Old-slot `.ask` rule for `StrongK`: for `j : Fin (sig k).length` and any family-uniform
lower bound `w` above threshold `α < ΩN (j.val + 1)`, `readScoped` relays `oldSlot j` and
`groundK.project` attains the ordinal infimum via `csInf_mem`. -/
theorem strongK_ask_old {N k : ℕ} (hkN : k < N)
    (j : Fin (sig k).length)
    (α : Set.Iio (ΩN (j.val + 1))) (w : O)
    (T : (sig (k + 1)).get (oldSlot j) → Tree (sig (k + 1)))
    (h : StrongKF N k hkN 0 w (fun u =>
      ∃ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
        u = T (cast (oldSlot_get j).symm (treeToSlot j y.val)))) :
    StrongK N k hkN w (.ask (oldSlot j) T) := by
  cases k with
  | zero => exact absurd j.isLt (by simp [sig])
  | succ k' =>
    intro q v G hq d q' v' G' hqq' d'
    have hrun := h hq d hqq' d'
    apply (groundK N (k' + 1)).project hrun
    rintro x _ _ ⟨g, hg, _, ⟨c, hc, _, rfl, rfl⟩, rfl⟩
    let S : Set O := Set.range fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
      evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (T (cast (oldSlot_get j).symm (treeToSlot j y.val))) g x)
    haveI : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} :=
      nonempty_above_evalM j.val α.val α.2
    have hmem : sInf S ∈ S := csInf_mem (Set.range_nonempty _)
    obtain ⟨y₀, hy₀⟩ := hmem
    refine ⟨_, ⟨g, hg, _, ⟨c, hc, _, ⟨y₀, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    change evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (T (cast (oldSlot_get j).symm (treeToSlot j y₀.val))) g x) ≤
      evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (.ask (oldSlot j) T) g x)
    rw [readScoped]
    dsimp only
    rw [ownerEnv_oldSlot, evalM_ask_tree]
    have hinf : evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (T (cast (oldSlot_get j).symm (treeToSlot j y₀.val))) g x) =
        ⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
          evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (T (cast (oldSlot_get j).symm (treeToSlot j y.val))) g x) :=
      hy₀
    rw [hinf]
    exact Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (j.val + 1)) =>
        ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
          evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (T (cast (oldSlot_get j).symm (treeToSlot j y.val))) g x)) α

/-- New-slot `.ask` diagonalization rule for `StrongK`: if for every threshold `i < ΩN (k + 1)`
the family `{T v | i ≤ evalM k v}` has `StrongKF N k hkN i (D + i)`, then
`StrongK N k hkN (D + ΩN (k + 1)) (.ask (newSlot (sig k)) T)`.
Uses `interpolate_gen`, `mod_omegaN_lt`, and `le_add_mod_omegaN` (no hull membership needed for `D`). -/
theorem strongK_ask_new {N k : ℕ} (hkN : k < N) (D : O)
    (T : (sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1)))
    (h : ∀ i < ΩN (k + 1), StrongKF N k hkN i (D + i) (fun u =>
      ∃ v : Tree (sig k), i ≤ evalM k v ∧ u = T (cast (newSlot_get (sig k)).symm v))) :
    StrongK N k hkN (D + ΩN (k + 1)) (.ask (newSlot (sig k)) T) := by
  intro q v G hq d
  have sub (i : O) (hi : q ≤ i) (hi_lt : i < ΩN (k + 1)) :
      PartK k (bodiesK N k hkN).r (bodiesK N k hkN).R
        (pair (readScoped (zeroK k)) G (one (.ask (newSlot (sig k)) T))) i (bill v (D + i)) := by
    refine ⟨_, h i hi_lt le_rfl ((bodiesK N k hkN).weaken d hi le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    refine ⟨_, ⟨c, hc, T (cast (newSlot_get (sig k)).symm x), ⟨x, hx, rfl⟩, rfl⟩, fun g => ?_⟩
    rw [readScoped]
    dsimp only
    rw [ownerEnv_newSlot]
    exact le_rfl
  have hq_sub : ∃ b ≤ q, ∃ w, PartK k (bodiesK N k hkN).r (bodiesK N k hkN).R
      (pair (readScoped (zeroK k)) G (one (.ask (newSlot (sig k)) T))) b w := by
    by_cases hqlt : q < ΩN (k + 1)
    · exact ⟨q, le_rfl, bill v (D + q), sub q le_rfl hqlt⟩
    · refine ⟨q, le_rfl, 0, fun _ => False, ?_, ?_⟩
      · intro q' v' G' hqq' d'
        refine (groundK N k).join ⟨q', le_rfl, v', G', d', ?_⟩ ?_
        · rintro x _ _ ⟨_, _, _, hF, _⟩; exact False.elim hF
        · intro a _ qa' ha_lt
          exact False.elim ((lt_of_le_of_lt (le_trans (not_lt.mp hqlt) hqq') qa').not_ge ha_lt.le)
      · intro x hx
        exact False.elim ((not_lt.mp hqlt).not_gt ((evalM_lt_omegaN_succ k x).trans_le' hx))
  refine (bodiesK N k hkN).join hq_sub ?_
  intro a e qa ha_lt z hz c
  have hpos : 0 < D + ΩN (k + 1) := (omegaN_pos (k + 1)).trans_le le_add_self
  obtain ⟨y, hy, fy, m⟩ := interpolate_gen hkN e c hpos v hz
  rcases lt_or_ge y D with hyD | hDy
  · have hqlt : q < ΩN (k + 1) := qa.trans ha_lt
    refine ⟨q, qa, bill v (D + q), ?_, sub q le_rfl hqlt⟩
    have h1 : y + 1 ≤ D + q := (Order.add_one_le_of_lt hyD).trans le_self_add
    exact m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos h1))
  · have hrem : y % ΩN (k + 1) < a := mod_omegaN_lt hkN e ha_lt fy
    have hrem1 : y % ΩN (k + 1) + 1 < a := plus e hrem (big e)
    let i := max q (y % ΩN (k + 1) + 1)
    have hia : i < a := max_lt qa hrem1
    have hi_lt : i < ΩN (k + 1) := hia.trans ha_lt
    refine ⟨i, hia, bill v (D + i), ?_, sub i (le_max_left ..) hi_lt⟩
    have h1 : y + 1 ≤ D + i := by
      have hle := le_add_mod_omegaN hDy hy
      calc y + 1 ≤ (D + y % ΩN (k + 1)) + 1 := add_le_add hle le_rfl
        _ = D + (y % ΩN (k + 1) + 1) := by rw [add_assoc]
        _ ≤ D + i := add_le_add le_rfl (le_max_right ..)
    exact m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos h1))

/-- Orbit reflection for `nodeF`: any function `g ∈ G` with `BaseK N k p t G` maps any
`x` (`p ≤ evalM k x`) via `nodeF g .z x = .lim (dy g x)` to a `t`-reflecting point `> evalM k x`. -/
theorem orbitK_nodeF {N k : ℕ} {p t : O} {G : Fam (U (sig k))}
    (d : BaseK N k p t G) {g : U (sig k)} (hg : G g) {x : Tree (sig k)} (hx : p ≤ evalM k x) :
    evalM k x < evalM k (nodeF g .z x) ∧
    GenReflect [baseN N] (fsN N k) (evalM k (nodeF g .z x)) t := by
  let v (n : ℕ) := evalM k (g^[n] x)
  have inc (n : ℕ) : v n < v (n + 1) := by
    have l : p ≤ evalM k (g^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (d.1 hg ih).le
    unfold v; rw [Function.iterate_succ_apply']; exact d.1 hg l
  have mono := strictMono_nat_of_lt_succ inc
  have bound (n : ℕ) : v n < evalM k (nodeF g .z x) := by
    rw [nodeF, evalM_lim_tree]
    have hlt : n < 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n)).trans
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
    exact (mono hlt).trans_le (Ordinal.le_iSup (fun j => evalM k (dy g x (j + 1))) n)
  refine ⟨bound 0, d.2 (hx.trans_lt (bound 0)) (evalM_lt_omegaN_succ k _) ?_⟩
  intro y hy
  rw [nodeF, evalM_lim_tree] at hy
  obtain ⟨n, h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g, hg, g^[2 ^ (n + 1)] x, h.le, ?_⟩
  simpa only [v, Function.iterate_succ_apply'] using bound (2 ^ (n + 1) + 1)

/-- Extracting `GenReflect` and a `psiD` lower bound from `StrongK` once `muK k` is ranked. -/
theorem strongK_reflect {N k : ℕ} (hkN : k < N) {α w : O} {T : Tree (sig (k + 1))}
    (hT : StrongK N k hkN α T)
    (hmu : (bodiesK N k hkN).R 0 w (one (muK k))) :
    GenReflect [baseN N] (fsN N k)
      (evalM k (nodeF (readScoped (zeroK k) (muK k) T (seedK k)) .z .z)) α := by
  have hb : (bodiesK N k hkN).R 0 (bill w α) (pair (readScoped (zeroK k)) (one (muK k)) (one T)) :=
    hT le_rfl hmu
  have hg : BaseK N k 0 (bill 0 (bill w α))
      (pair (fun g b => b g) (one (seedK k)) (pair (readScoped (zeroK k)) (one (muK k)) (one T))) :=
    hb le_rfl (seedK_base N k)
  have hmem : pair (fun g b => b g) (one (seedK k))
      (pair (readScoped (zeroK k)) (one (muK k)) (one T))
      (readScoped (zeroK k) (muK k) T (seedK k)) :=
    ⟨seedK k, rfl, readScoped (zeroK k) (muK k) T, ⟨muK k, rfl, T, rfl, rfl⟩, rfl⟩
  have horb := orbitK_nodeF hg hmem (x := .z) (zero_le (a := _))
  have hlow : α ≤ bill 0 (bill w α) :=
    ((right_le_opow _ one_lt_omega0).trans le_add_self).trans
      ((right_le_opow _ one_lt_omega0).trans le_add_self)
  exact horb.2.down hlow

theorem psiN_le_of_strongK {N k : ℕ} (hkN : k < N) {α w : O} {T : Tree (sig (k + 1))}
    (hT : StrongK N k hkN α T)
    (hmu : (bodiesK N k hkN).R 0 w (one (muK k)))
    (hgt : baseN k < evalM k (nodeF (readScoped (zeroK k) (muK k) T (seedK k)) .z .z)) :
    psiN N k α ≤ evalM k (nodeF (readScoped (zeroK k) (muK k) T (seedK k)) .z .z) :=
  genPsi_le hgt (strongK_reflect hkN hT hmu)

end LevelKLowerSemantics

/-! ### Section 5 (Step A1): Uniform `groveK`, `muK` Ranking at All Levels `k < N`, and Level-0 `stemsK` -/

section StepA1_MuRanking

/-- Pointwise strict progress of `u : U (sig k)` above floor `p`. -/
def IncK (k : ℕ) (p : O) (u : U (sig k)) : Prop :=
  ∀ x : Tree (sig k), p ≤ evalM k x → evalM k x < evalM k (u x)

theorem incK_of_baseK {N k : ℕ} {p t : O} {G : Fam (U (sig k))}
    (d : BaseK N k p t G) {g : U (sig k)} (hg : G g) : IncK k p g :=
  fun _ hx => d.1 hg hx

/-- `nodeF u .z` strictly advances `u` above floor `p` whenever `IncK k p u`. -/
theorem evalM_lt_nodeF_zero {k : ℕ} {p : O} {u : U (sig k)} (hu : IncK k p u)
    {x : Tree (sig k)} (hx : p ≤ evalM k x) :
    evalM k (u x) < evalM k (nodeF u .z x) := by
  have h1 : p ≤ evalM k (u x) := hx.trans (hu x hx).le
  have h2 : evalM k (u x) < evalM k (u (u x)) := hu (u x) h1
  have hdy : dy u x 1 = u (u x) := rfl
  rw [nodeF, evalM_lim_tree]
  exact h2.trans_le (hdy ▸ Ordinal.le_iSup (fun n => evalM k (dy u x (n + 1))) 0)

theorem incK_nodeF_zero {k : ℕ} {p : O} {u : U (sig k)} (hu : IncK k p u) :
    IncK k p (nodeF u .z) :=
  fun x hx => (hu x hx).trans (evalM_lt_nodeF_zero hu hx)

/-- Every `nodeF u t` dominates `nodeF u .z` pointwise above floor `p` for `IncK k p u`. -/
theorem evalM_nodeF_zero_le {k : ℕ} {p : O}
    (t : Tree (sig k)) {u : U (sig k)} (hu : IncK k p u)
    {x : Tree (sig k)} (hx : p ≤ evalM k x) :
    evalM k (nodeF u .z x) ≤ evalM k (nodeF u t x) := by
  induction t generalizing u x with
  | z => exact le_rfl
  | s t ih =>
    have ih1 : ∀ y, p ≤ evalM k y → evalM k (nodeF u .z y) ≤ evalM k (nodeF u t y) :=
      fun _ hy => ih hu hy
    have hinc1 : IncK k p (nodeF u t) :=
      fun y hy => (incK_nodeF_zero hu y hy).trans_le (ih1 y hy)
    have hstep : evalM k (nodeF u .z x) ≤ evalM k (nodeF (nodeF u t) t x) :=
      (ih1 x hx).trans ((evalM_lt_nodeF_zero hinc1 hx).le.trans (ih hinc1 hx))
    have hdy : dy (fun e => nodeF e t) u 1 = nodeF (nodeF u t) t := rfl
    change evalM k (nodeF u .z x) ≤ evalM k (.lim fun n => dy (fun e => nodeF e t) u n x)
    rw [evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup (fun n => evalM k (dy (fun e => nodeF e t) u (n + 1) x)) 0)
  | lim f ih =>
    change evalM k (nodeF u .z x) ≤ evalM k (.lim fun n => nodeF u (f n) x)
    rw [evalM_lim_tree]
    exact (ih 1 hu hx).trans
      (Ordinal.le_iSup (fun n => evalM k (nodeF u (f (n + 1)) x)) 0)
  | ask j f ih =>
    cases k with
    | zero => exact absurd j.isLt (by simp [sig])
    | succ k' =>
      change evalM (k' + 1) (nodeF u .z x) ≤ evalM (k' + 1) (.ask j fun z => nodeF u (f z) x)
      rw [evalM_ask_tree]
      have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
      haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
        nonempty_above_evalM j.val 0 h0
      have hinf : evalM (k' + 1) (nodeF u .z x) ≤
          ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
            evalM (k' + 1) (nodeF u (f (treeToSlot j y.val)) x) :=
        le_ciInf fun y => ih (treeToSlot j y.val) hu hx
      exact hinf.trans (Ordinal.le_iSup
        (fun β : Set.Iio (ΩN (j.val + 1)) =>
          ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
            evalM (k' + 1) (nodeF u (f (treeToSlot j y.val)) x)) ⟨0, h0⟩)

/-- Every `foldReqF r H u t` dominates `nodeF u .z` pointwise above floor `p` whenever each
reply branch `H z` dominates `nodeF · .z`. -/
theorem evalM_foldReqF_ge_nodeF_zero {k : ℕ} {p : O}
    (r : Fin (sig (k + 1)).length)
    (H : (sig (k + 1)).get r → U (sig (k + 1)) → U (sig (k + 1)))
    (hH : ∀ z u, IncK (k + 1) p u → ∀ x, p ≤ evalM (k + 1) x →
      evalM (k + 1) (nodeF u .z x) ≤ evalM (k + 1) (H z u x)) :
    ∀ (t : Tree (sig (k + 1))) {u : U (sig (k + 1))}, IncK (k + 1) p u →
      ∀ {x : Tree (sig (k + 1))}, p ≤ evalM (k + 1) x →
        evalM (k + 1) (nodeF u .z x) ≤ evalM (k + 1) (foldReqF r H u t x)
  | .z, u, hu, x, hx => by
    rw [foldReqF, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (r.val + 1) := omegaN_pos (r.val + 1)
    haveI : Nonempty {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t} :=
      nonempty_above_evalM r.val 0 h0
    have hinf : evalM (k + 1) (nodeF u .z x) ≤
        ⨅ y : {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r y.val) u x) :=
      le_ciInf fun y => hH (treeToSlot r y.val) u hu x hx
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (r.val + 1)) =>
        ⨅ y : {t : Tree (sig r.val) // β.val ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r y.val) u x)) ⟨0, h0⟩)
  | .s t, u, hu, x, hx => by
    have ih1 : ∀ y, p ≤ evalM (k + 1) y →
        evalM (k + 1) (nodeF u .z y) ≤ evalM (k + 1) (foldReqF r H u t y) :=
      fun _ hy => evalM_foldReqF_ge_nodeF_zero r H hH t hu hy
    have hinc1 : IncK (k + 1) p (foldReqF r H u t) :=
      fun y hy => (incK_nodeF_zero hu y hy).trans_le (ih1 y hy)
    have hstep : evalM (k + 1) (nodeF u .z x) ≤
        evalM (k + 1) (foldReqF r H (foldReqF r H u t) t x) :=
      (ih1 x hx).trans
        ((evalM_lt_nodeF_zero hinc1 hx).le.trans (evalM_foldReqF_ge_nodeF_zero r H hH t hinc1 hx))
    have hdy : dy (fun e => foldReqF r H e t) u 1 = foldReqF r H (foldReqF r H u t) t := rfl
    rw [foldReqF, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM (k + 1) (dy (fun e => foldReqF r H e t) u (n + 1) x)) 0)
  | .lim f, u, hu, x, hx => by
    rw [foldReqF, evalM_lim_tree]
    exact (evalM_foldReqF_ge_nodeF_zero r H hH (f 1) hu hx).trans
      (Ordinal.le_iSup (fun n => evalM (k + 1) (foldReqF r H u (f (n + 1)) x)) 0)
  | .ask j f, u, hu, x, hx => by
    rw [foldReqF, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
    haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
      nonempty_above_evalM j.val 0 h0
    have hinf : evalM (k + 1) (nodeF u .z x) ≤
        ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
          evalM (k + 1) (foldReqF r H u (f (treeToSlot j y.val)) x) :=
      le_ciInf fun y => evalM_foldReqF_ge_nodeF_zero r H hH (f (treeToSlot j y.val)) hu hx
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (j.val + 1)) =>
        ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
          evalM (k + 1) (foldReqF r H u (f (treeToSlot j y.val)) x)) ⟨0, h0⟩)

theorem evalM_ready_alg_f_ge_nodeF_zero :
    ∀ {k : ℕ} {G : Config (sig k)} (R : Ready G) (r : Fin (sig k).length)
      {p : O} {u : U (sig k)}, IncK k p u →
      ∀ (t : Tree (sig k)) {x : Tree (sig k)}, p ≤ evalM k x →
        evalM k (nodeF u .z x) ≤ evalM k ((R.alg r).f u t x) := by
  intro k G R r
  induction hrv : r.val using Nat.strong_induction_on generalizing r with
  | h m ihm =>
    cases k with
    | zero => exact absurd r.isLt (by simp [sig])
    | succ k' =>
      intro p u hu t x hx
      rw [Ready.alg]
      simp only [reqAlgs]
      refine evalM_foldReqF_ge_nodeF_zero r _ (fun z u' hu' y hy => ?_) t hu hx
      split
      · exact evalM_nodeF_zero_le (R.liftReply r z) hu' hy
      · rename_i j hj
        have hjlt : j < m := hrv ▸ R.wellTyped r j hj
        exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl hu' (R.liftReply r z) hy

theorem evalM_boundedAlgs_f_ge_nodeF_zero {k : ℕ} {G : Config (sig k)} (R : Ready G)
    (o : DotConeForest.Form) (hb : Bounded (sig k).length o)
    {p : O} {u : U (sig k)} (hu : IncK k p u)
    (t : Tree (sig k)) {x : Tree (sig k)} (hx : p ≤ evalM k x) :
    evalM k (nodeF u .z x) ≤ evalM k ((boundedAlgs R o hb).f u t x) := by
  cases o with
  | none =>
    simp only [boundedAlgs, nodeAlgs]
    exact evalM_nodeF_zero_le t hu hx
  | some j =>
    simp only [boundedAlgs]
    exact evalM_ready_alg_f_ge_nodeF_zero R ⟨j, hb j rfl⟩ hu t hx

theorem evalM_algsK_f_ge_nodeF_zero {k : ℕ} {p : O} {u : U (sig k)} (hu : IncK k p u)
    (t : Tree (sig k)) {x : Tree (sig k)} (hx : p ≤ evalM k x) :
    evalM k (nodeF u .z x) ≤ evalM k ((algsK k).f u t x) :=
  evalM_boundedAlgs_f_ge_nodeF_zero (canonEnv k).R (canonEnv k).o (canonEnv k).h hu t hx

/-- `nodeF · .z` upgrades `BaseK N k p t P` to `BaseK N k p (t + 1)` via `orbitK_nodeF`. -/
theorem baseK_nodeF_zero {N k : ℕ} {p t : O} {P : Fam (U (sig k))}
    (d : BaseK N k p t P) :
    BaseK N k p (t + 1) (pair nodeF P (one .z)) := by
  constructor
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ x hx
    exact (orbitK_nodeF d hg hx).1
  · intro a pa ha_lt hcof
    have co (y : O) (hy : y < a) : ∃ b < a, y < b ∧ GenReflect [baseN N] (fsN N k) b t := by
      obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, hlt⟩ := hcof _ (max_lt pa hy)
      obtain ⟨hl, hr⟩ := orbitK_nodeF d hg ((le_max_left ..).trans hx)
      exact ⟨_, hlt, ((le_max_right ..).trans hx).trans_lt hl, hr⟩
    rw [GenReflect]
    constructor
    · refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
      obtain ⟨y, hy, hm⟩ := O11Gain2.pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
      obtain ⟨b, hba, hyb, hr⟩ := co y hy
      exact hba.not_ge ((hm b hyb).trans_eq hr.e).le
    · intro z hz _ x hx
      obtain ⟨b, hba, hxb, hr⟩ := co x hx
      exact ⟨b, hxb, hba, hr.down (Order.lt_add_one_iff.mp hz)⟩

/-- Helper for `SchemeK.ask` on any `op` preserving `.ask j f` in the tree argument. -/
private theorem ask_inf_witness {k : ℕ} (op : U (sig k) → Tree (sig k) → U (sig k))
    (hask : ∀ g (j : Fin (sig k).length) (f : (sig k).get j → Tree (sig k)) x,
      op g (.ask j f) x = .ask j fun z => op g (f z) x)
    (x : Tree (sig k)) (g : U (sig k))
    (j : Fin (sig k).length) (f : (sig k).get j → Tree (sig k))
    (α : Set.Iio (ΩN (j.val + 1))) :
    ∃ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
      evalM k (op g (f (treeToSlot j y.val)) x) ≤ evalM k (op g (.ask j f) x) := by
  cases k with
  | zero => exact absurd j.isLt (by simp [sig])
  | succ k' =>
    haveI : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} :=
      nonempty_above_evalM j.val α.val α.2
    let S : Set O := Set.range fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
      evalM (k' + 1) (op g (f (treeToSlot j y.val)) x)
    obtain ⟨y₀, hy₀⟩ := csInf_mem (Set.range_nonempty fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
      evalM (k' + 1) (op g (f (treeToSlot j y.val)) x))
    refine ⟨y₀, ?_⟩
    rw [hask, evalM_ask_tree]
    have hinf : evalM (k' + 1) (op g (f (treeToSlot j y₀.val)) x) =
        ⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
          evalM (k' + 1) (op g (f (treeToSlot j y.val)) x) := hy₀
    rw [hinf]
    exact Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (j.val + 1)) =>
        ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
          evalM (k' + 1) (op g (f (treeToSlot j y.val)) x)) α

/-- `nodeF` satisfies `SchemeK N k (groundK N k)` at every level `k : ℕ`. -/
theorem groveK_nodeF (N k : ℕ) : SchemeK N k (groundK N k) nodeF where
  trans := le_trans
  lim x g v n := by
    change evalM k (nodeF g (v (n + 1)) x) ≤ evalM k (nodeF g (.lim v) x)
    rw [nodeF, evalM_lim_tree]
    exact Ordinal.le_iSup (fun m => evalM k (nodeF g (v (m + 1)) x)) n
  suc x g y n := by
    change evalM k (dy (fun a => nodeF a y) g (n + 1) x) ≤ evalM k (nodeF g (.s y) x)
    rw [nodeF, evalM_lim_tree]
    exact Ordinal.le_iSup (fun m => evalM k (dy (fun a => nodeF a y) g (m + 1) x)) n
  ask x g j f α := ask_inf_witness nodeF (fun _ _ _ _ => rfl) x g j f α
  zero_all {p t P} d := by
    apply (groundK N k).project (baseK_nodeF_zero d)
    rintro x hx _ ⟨g, hg, y, _, rfl⟩
    exact ⟨_, ⟨g, hg, .z, rfl, rfl⟩, evalM_nodeF_zero_le y (incK_of_baseK d hg) hx⟩

private theorem algsK_f_lim (k : ℕ) (g : U (sig k)) (v : ℕ → Tree (sig k)) (x : Tree (sig k)) :
    (algsK k).f g (.lim v) x = .lim fun n => (algsK k).f g (v n) x := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rename_i j hj
    rw [Ready.alg]; rfl

private theorem algsK_f_suc (k : ℕ) (g : U (sig k)) (y : Tree (sig k)) (x : Tree (sig k)) :
    (algsK k).f g (.s y) x = .lim fun n => dy (fun a => (algsK k).f a y) g n x := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rename_i j hj
    rw [Ready.alg]; rfl

private theorem algsK_f_ask (k : ℕ) (g : U (sig k)) (j : Fin (sig k).length)
    (f : (sig k).get j → Tree (sig k)) (x : Tree (sig k)) :
    (algsK k).f g (.ask j f) x = .ask j fun z => (algsK k).f g (f z) x := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rename_i j' hj'
    rw [Ready.alg]; rfl

/-- Uniform level-`k` forest scheme: `(algsK k).f` satisfies `SchemeK N k (groundK N k)`
for every `N, k : ℕ`. -/
theorem groveK_algsK (N k : ℕ) : SchemeK N k (groundK N k) (algsK k).f where
  trans := le_trans
  lim x g v n := by
    change evalM k ((algsK k).f g (v (n + 1)) x) ≤ evalM k ((algsK k).f g (.lim v) x)
    rw [algsK_f_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun m => evalM k ((algsK k).f g (v (m + 1)) x)) n
  suc x g y n := by
    change evalM k (dy (fun a => (algsK k).f a y) g (n + 1) x) ≤ evalM k ((algsK k).f g (.s y) x)
    rw [algsK_f_suc, evalM_lim_tree]
    exact Ordinal.le_iSup (fun m => evalM k (dy (fun a => (algsK k).f a y) g (m + 1) x)) n
  ask x g j f α := ask_inf_witness (algsK k).f (algsK_f_ask k) x g j f α
  zero_all {p t P} d := by
    apply (groundK N k).project (baseK_nodeF_zero d)
    rintro x hx _ ⟨g, hg, y, _, rfl⟩
    exact ⟨_, ⟨g, hg, .z, rfl, rfl⟩, evalM_algsK_f_ge_nodeF_zero (incK_of_baseK d hg) y hx⟩

/-- **Step A1 (Uniform `muK` ranking at all levels `k < N`):**
For every `N : ℕ` and `k < N`, `(bodiesK N k hkN).R 0 (ΩN (k + 1)) (one (muK k))` holds
unconditionally in ZFC. -/
theorem muK_rank (N k : ℕ) (hkN : k < N) :
    (bodiesK N k hkN).R 0 (ΩN (k + 1)) (one (muK k)) := by
  change LiftK N k (groundK N k) (fun g (b : C (sig k)) => b g) 0 (ΩN (k + 1)) (one (muK k))
  intro p v G _ r
  apply diagonalK hkN (groveK_algsK N k) r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
  exact ⟨g, hg, le_rfl⟩

end StepA1_MuRanking

/-! ### Section 6 (Step A2): `readScoped` & `pendingK` Progress, `fundamentalTree` Domination, and Pure Step-B Reduction -/

section StepA2_FundamentalDomination

/-- Pointwise strict progress of a body `c : C (sig k)` on all `IncK k 0` functions. -/
def IncC (k : ℕ) (c : C (sig k)) : Prop :=
  ∀ u : U (sig k), IncK k 0 u → ∀ x : Tree (sig k), evalM k (u x) < evalM k (c u x)

theorem incC_muK (k : ℕ) : IncC k (muK k) := by
  intro u hu x
  have h1 : evalM k (u x) < evalM k (nodeF u .z x) := evalM_lt_nodeF_zero hu (zero_le (a := _))
  have h2 : evalM k (nodeF u .z x) ≤ evalM k ((algsK k).f u x x) :=
    evalM_algsK_f_ge_nodeF_zero hu x (zero_le (a := _))
  exact h1.trans_le h2

theorem incK_of_incC {k : ℕ} {c : C (sig k)} (hc : IncC k c) {u : U (sig k)} (hu : IncK k 0 u) :
    IncK k 0 (c u) :=
  fun x hx => (hu x hx).trans (hc u hu x)

/-- Every `nodeB c t` strictly advances `c u x` (by at least `+ 1`) whenever `IncC k c` and
`IncK k 0 u`. -/
theorem evalM_nodeB_ge {k : ℕ} (t : Tree (sig k)) {c : C (sig k)} (hc : IncC k c)
    {u : U (sig k)} (hu : IncK k 0 u) (x : Tree (sig k)) :
    evalM k (c u x) + 1 ≤ evalM k (nodeB c t u x) := by
  induction t generalizing c u x with
  | z =>
    have hcu : IncK k 0 (c u) := incK_of_incC hc hu
    have h1 : evalM k (c u x) + 1 ≤ evalM k (c (c u) x) :=
      Order.add_one_le_of_lt (hc (c u) hcu x)
    have hdy : dy c u 1 = c (c u) := rfl
    rw [nodeB, evalM_lim_tree]
    exact h1.trans (hdy ▸ Ordinal.le_iSup (fun n => evalM k (dy c u (n + 1) x)) 0)
  | s t ih =>
    have ih1 : ∀ u', IncK k 0 u' → ∀ y, evalM k (c u' y) + 1 ≤ evalM k (nodeB c t u' y) :=
      fun _ hu' y => ih hc hu' y
    have hinc1 : IncC k (nodeB c t) := fun u' hu' y =>
      (hc u' hu' y).trans ((lt_add_one (evalM k (c u' y))).trans_le (ih1 u' hu' y))
    have hstep : evalM k (c u x) + 1 ≤ evalM k (nodeB (nodeB c t) t u x) :=
      (ih1 u hu x).trans ((lt_add_one _).le.trans (ih hinc1 hu x))
    have hdy : dy (fun e => nodeB e t) c 1 = nodeB (nodeB c t) t := rfl
    rw [nodeB, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup (fun n => evalM k (dy (fun e => nodeB e t) c (n + 1) u x)) 0)
  | lim f ih =>
    rw [nodeB, evalM_lim_tree]
    exact (ih 1 hc hu x).trans
      (Ordinal.le_iSup (fun n => evalM k (nodeB c (f (n + 1)) u x)) 0)
  | ask j f ih =>
    cases k with
    | zero => exact absurd j.isLt (by simp [sig])
    | succ k' =>
      rw [nodeB, evalM_ask_tree]
      have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
      haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
        nonempty_above_evalM j.val 0 h0
      have hinf : evalM (k' + 1) (c u x) + 1 ≤
          ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
            evalM (k' + 1) (nodeB c (f (treeToSlot j y.val)) u x) :=
        le_ciInf fun y => ih (treeToSlot j y.val) hc hu x
      exact hinf.trans (Ordinal.le_iSup
        (fun β : Set.Iio (ΩN (j.val + 1)) =>
          ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
            evalM (k' + 1) (nodeB c (f (treeToSlot j y.val)) u x)) ⟨0, h0⟩)

/-- Every `foldReqB r H c t` strictly advances `c u x` (by at least `+ 1`) whenever each reply
branch `H z` advances `c u x` by `+ 1`. -/
theorem evalM_foldReqB_ge {k : ℕ}
    (r : Fin (sig (k + 1)).length)
    (H : (sig (k + 1)).get r → C (sig (k + 1)) → C (sig (k + 1)))
    (hH : ∀ z c, IncC (k + 1) c → ∀ u, IncK (k + 1) 0 u → ∀ x,
      evalM (k + 1) (c u x) + 1 ≤ evalM (k + 1) (H z c u x)) :
    ∀ (t : Tree (sig (k + 1))) {c : C (sig (k + 1))}, IncC (k + 1) c →
      ∀ {u : U (sig (k + 1))}, IncK (k + 1) 0 u → ∀ (x : Tree (sig (k + 1))),
        evalM (k + 1) (c u x) + 1 ≤ evalM (k + 1) (foldReqB r H c t u x)
  | .z, c, hc, u, hu, x => by
    rw [foldReqB, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (r.val + 1) := omegaN_pos (r.val + 1)
    haveI : Nonempty {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t} :=
      nonempty_above_evalM r.val 0 h0
    have hinf : evalM (k + 1) (c u x) + 1 ≤
        ⨅ y : {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r y.val) c u x) :=
      le_ciInf fun y => hH (treeToSlot r y.val) c hc u hu x
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (r.val + 1)) =>
        ⨅ y : {t : Tree (sig r.val) // β.val ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r y.val) c u x)) ⟨0, h0⟩)
  | .s t, c, hc, u, hu, x => by
    have ih1 : ∀ u', IncK (k + 1) 0 u' → ∀ y,
        evalM (k + 1) (c u' y) + 1 ≤ evalM (k + 1) (foldReqB r H c t u' y) :=
      fun _ hu' y => evalM_foldReqB_ge r H hH t hc hu' y
    have hinc1 : IncC (k + 1) (foldReqB r H c t) := fun u' hu' y =>
      (hc u' hu' y).trans ((lt_add_one (evalM (k + 1) (c u' y))).trans_le (ih1 u' hu' y))
    have hstep : evalM (k + 1) (c u x) + 1 ≤
        evalM (k + 1) (foldReqB r H (foldReqB r H c t) t u x) :=
      (ih1 u hu x).trans ((lt_add_one _).le.trans (evalM_foldReqB_ge r H hH t hinc1 hu x))
    have hdy : dy (fun e => foldReqB r H e t) c 1 = foldReqB r H (foldReqB r H c t) t := rfl
    rw [foldReqB, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM (k + 1) (dy (fun e => foldReqB r H e t) c (n + 1) u x)) 0)
  | .lim f, c, hc, u, hu, x => by
    rw [foldReqB, evalM_lim_tree]
    exact (evalM_foldReqB_ge r H hH (f 1) hc hu x).trans
      (Ordinal.le_iSup (fun n => evalM (k + 1) (foldReqB r H c (f (n + 1)) u x)) 0)
  | .ask j f, c, hc, u, hu, x => by
    rw [foldReqB, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
    haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
      nonempty_above_evalM j.val 0 h0
    have hinf : evalM (k + 1) (c u x) + 1 ≤
        ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
          evalM (k + 1) (foldReqB r H c (f (treeToSlot j y.val)) u x) :=
      le_ciInf fun y => evalM_foldReqB_ge r H hH (f (treeToSlot j y.val)) hc hu x
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (j.val + 1)) =>
        ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
          evalM (k + 1) (foldReqB r H c (f (treeToSlot j y.val)) u x)) ⟨0, h0⟩)

theorem evalM_ready_alg_b_ge :
    ∀ {k : ℕ} {G : Config (sig k)} (R : Ready G) (r : Fin (sig k).length)
      {c : C (sig k)}, IncC k c → ∀ (t : Tree (sig k)) {u : U (sig k)},
      IncK k 0 u → ∀ (x : Tree (sig k)),
        evalM k (c u x) + 1 ≤ evalM k ((R.alg r).b c t u x) := by
  intro k G R r
  induction hrv : r.val using Nat.strong_induction_on generalizing r with
  | h m ihm =>
    cases k with
    | zero => exact absurd r.isLt (by simp [sig])
    | succ k' =>
      intro c hc t u hu x
      rw [Ready.alg]
      simp only [reqAlgs]
      refine evalM_foldReqB_ge r _ (fun z c' hc' u' hu' y => ?_) t hc hu x
      split
      · exact evalM_nodeB_ge (R.liftReply r z) hc' hu' y
      · rename_i j hj
        have hjlt : j < m := hrv ▸ R.wellTyped r j hj
        exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl hc' (R.liftReply r z) hu' y

theorem evalM_boundedAlgs_b_ge {k : ℕ} {G : Config (sig k)} (R : Ready G)
    (o : DotConeForest.Form) (hb : Bounded (sig k).length o)
    {c : C (sig k)} (hc : IncC k c)
    (t : Tree (sig k)) {u : U (sig k)} (hu : IncK k 0 u) (x : Tree (sig k)) :
    evalM k (c u x) + 1 ≤ evalM k ((boundedAlgs R o hb).b c t u x) := by
  cases o with
  | none =>
    simp only [boundedAlgs, nodeAlgs]
    exact evalM_nodeB_ge t hc hu x
  | some j =>
    simp only [boundedAlgs]
    exact evalM_ready_alg_b_ge R ⟨j, hb j rfl⟩ hc t hu x

theorem evalM_algsK_b_ge {k : ℕ} {c : C (sig k)} (hc : IncC k c)
    (t : Tree (sig k)) {u : U (sig k)} (hu : IncK k 0 u) (x : Tree (sig k)) :
    evalM k (c u x) + 1 ≤ evalM k ((algsK k).b c t u x) :=
  evalM_boundedAlgs_b_ge (canonEnv k).R (canonEnv k).o (canonEnv k).h hc t hu x

theorem evalM_zeroK_ge {k : ℕ} {c : C (sig k)} (hc : IncC k c)
    {u : U (sig k)} (hu : IncK k 0 u) (x : Tree (sig k)) :
    evalM k (c u x) + 1 ≤ evalM k (zeroK k c u x) :=
  evalM_algsK_b_ge hc x hu x

/-- Every `readScoped (zeroK k) c T` strictly advances `c u x` (by at least `+ 1`) for any
`T : Tree (sig (k + 1))`, `IncC k c`, and `IncK k 0 u`. -/
theorem evalM_readScoped_ge {k : ℕ} (T : Tree (sig (k + 1))) {c : C (sig k)} (hc : IncC k c)
    {u : U (sig k)} (hu : IncK k 0 u) (x : Tree (sig k)) :
    evalM k (c u x) + 1 ≤ evalM k (readScoped (zeroK k) c T u x) := by
  induction T generalizing c u x with
  | z => exact evalM_zeroK_ge hc hu x
  | s T ih =>
    have ih1 : ∀ u', IncK k 0 u' → ∀ y,
        evalM k (c u' y) + 1 ≤ evalM k (readScoped (zeroK k) c T u' y) :=
      fun _ hu' y => ih hc hu' y
    have hinc1 : IncC k (readScoped (zeroK k) c T) := fun u' hu' y =>
      (hc u' hu' y).trans ((lt_add_one (evalM k (c u' y))).trans_le (ih1 u' hu' y))
    have hstep : evalM k (c u x) + 1 ≤
        evalM k (readScoped (zeroK k) (readScoped (zeroK k) c T) T u x) :=
      (ih1 u hu x).trans ((lt_add_one _).le.trans (ih hinc1 hu x))
    have hdy : dy (fun d => readScoped (zeroK k) d T) c 1 =
        readScoped (zeroK k) (readScoped (zeroK k) c T) T := rfl
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    rw [evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM k (dy (fun d => readScoped (zeroK k) d T) c (n + 1) u x)) 0)
  | lim f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    rw [evalM_lim_tree]
    exact (ih 1 hc hu x).trans
      (Ordinal.le_iSup (fun n => evalM k (readScoped (zeroK k) c (f (n + 1)) u x)) 0)
  | ask i f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    by_cases hi : i.val < (sig k).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [ownerEnv_oldSlot]
      cases k with
      | zero => exact absurd j.isLt (by simp [sig])
      | succ k' =>
        rw [evalM_ask_tree]
        have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
        haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
          nonempty_above_evalM j.val 0 h0
        have hinf : evalM (k' + 1) (c u x) + 1 ≤
            ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (f (cast (oldSlot_get j).symm (treeToSlot j y.val))) u x) :=
          le_ciInf fun y => ih (cast (oldSlot_get j).symm (treeToSlot j y.val)) hc hu x
        exact hinf.trans (Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (f (cast (oldSlot_get j).symm (treeToSlot j y.val))) u x))
          ⟨0, h0⟩)
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq
      rw [ownerEnv_newSlot]
      exact ih (cast (newSlot_get (sig k)).symm x) hc hu x

theorem incK_seedK (k : ℕ) : IncK k 0 (seedK k) :=
  fun x _ => evalM_seedK_gt k x

/-- `pendingK k n` dominates `seedK k` pointwise and is strictly increasing in `n`. -/
theorem evalM_seedK_lt_pendingK_and_inc (k : ℕ) :
    ∀ n : ℕ, (∀ x : Tree (sig k), evalM k (seedK k x) < evalM k (pendingK k n x)) ∧
      IncK k 0 (pendingK k n)
  | 0 => by
    have hgt : ∀ x : Tree (sig k), evalM k (seedK k x) < evalM k (pendingK k 0 x) := fun x => by
      have h1 : evalM k (seedK k x) < evalM k (muK k (seedK k) x) := incC_muK k (seedK k) (incK_seedK k) x
      have h2 : evalM k (muK k (seedK k) x) + 1 ≤
          evalM k (readScoped (zeroK k) (muK k) (singleHead (canonEnv k).R (canonEnv k).o (canonEnv k).h x) (seedK k) x) :=
        evalM_readScoped_ge _ (incC_muK k) (incK_seedK k) x
      exact h1.trans ((lt_add_one _).trans_le h2)
    exact ⟨hgt, fun x _ => (evalM_seedK_gt k x).trans (hgt x)⟩
  | n + 1 => by
    obtain ⟨hseed, hinc⟩ := evalM_seedK_lt_pendingK_and_inc k n
    have hstep : ∀ x : Tree (sig k), evalM k (pendingK k n x) < evalM k (pendingK k (n + 1) x) := fun x => by
      have h1 : evalM k (pendingK k n x) < evalM k (muK k (pendingK k n) x) := incC_muK k _ hinc x
      have h2 : evalM k (muK k (pendingK k n) x) + 1 ≤
          evalM k (readScoped (zeroK k) (muK k) (pendingK (k + 1) n .z) (pendingK k n) x) :=
        evalM_readScoped_ge _ (incC_muK k) hinc x
      exact h1.trans ((lt_add_one _).trans_le h2)
    exact ⟨fun x => (hseed x).trans (hstep x), fun x hx => (hinc x hx).trans (hstep x)⟩

theorem evalM_pendingK_lt_succ (k n : ℕ) (x : Tree (sig k)) :
    evalM k (pendingK k n x) < evalM k (pendingK k (n + 1) x) := by
  have hinc := (evalM_seedK_lt_pendingK_and_inc k n).2
  have h1 : evalM k (pendingK k n x) < evalM k (muK k (pendingK k n) x) := incC_muK k _ hinc x
  have h2 : evalM k (muK k (pendingK k n) x) + 1 ≤
      evalM k (readScoped (zeroK k) (muK k) (pendingK (k + 1) n .z) (pendingK k n) x) :=
    evalM_readScoped_ge _ (incC_muK k) hinc x
  exact h1.trans ((lt_add_one _).trans_le h2)

theorem evalM_pendingK_mono (k : ℕ) {n m : ℕ} (hnm : n ≤ m) (x : Tree (sig k)) :
    evalM k (pendingK k n x) ≤ evalM k (pendingK k m x) := by
  induction hnm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (evalM_pendingK_lt_succ k _ x).le

/-- Every `pendingK k n` satisfies `BaseK N k 0 0` unconditionally in ZFC. -/
theorem pendingK_base (N k n : ℕ) : (groundK N k).R 0 0 (one (pendingK k n)) := by
  apply (groundK N k).project (seedK_base N k)
  rintro x _ _ rfl
  exact ⟨seedK k, rfl, (evalM_seedK_lt_pendingK_and_inc k n).1 x |>.le⟩

/-- **Step A2 (Orbit reflection for `pendingK 0 (n + 1)` without external `muK` hypothesis):**
Whenever `StrongK N 0 hN α (pendingK 1 n .z)` holds, `psiN N 0 α` is bounded directly by
`evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z)`. -/
theorem psiN_le_evalM_nodeF_pendingK {N n : ℕ} (hN : 0 < N) {α : O}
    (hT : StrongK N 0 hN α (pendingK 1 n .z)) :
    psiN N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
  have hmu : (bodiesK N 0 hN).R 0 (ΩN 1) (one (muK 0)) := muK_rank N 0 hN
  have hb : (bodiesK N 0 hN).R 0 (bill (ΩN 1) α)
      (pair (readScoped (zeroK 0)) (one (muK 0)) (one (pendingK 1 n .z))) :=
    hT le_rfl hmu
  have hg : BaseK N 0 0 (bill 0 (bill (ΩN 1) α))
      (pair (fun g b => b g) (one (pendingK 0 n))
        (pair (readScoped (zeroK 0)) (one (muK 0)) (one (pendingK 1 n .z)))) :=
    hb le_rfl (pendingK_base N 0 n)
  have hmem : pair (fun g b => b g) (one (pendingK 0 n))
      (pair (readScoped (zeroK 0)) (one (muK 0)) (one (pendingK 1 n .z)))
      (pendingK 0 (n + 1)) :=
    ⟨pendingK 0 n, rfl, readScoped (zeroK 0) (muK 0) (pendingK 1 n .z),
      ⟨muK 0, rfl, pendingK 1 n .z, rfl, rfl⟩, rfl⟩
  have horb := orbitK_nodeF hg hmem (x := .z) (zero_le (a := _))
  have hlow : α ≤ bill 0 (bill (ΩN 1) α) :=
    ((right_le_opow _ one_lt_omega0).trans le_add_self).trans
      ((right_le_opow _ one_lt_omega0).trans le_add_self)
  have hgt0 : baseN 0 < evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
    simpa [baseN, evalM_zero_tree] using horb.1
  exact genPsi_le hgt0 (horb.2.down hlow)

/-- **Step A2 (Strict domination of `nodeF (pendingK 0 (n + 1)) .z .z` by `pendingK 0 (n + 2) .z`):** -/
theorem evalM_nodeF_pendingK_lt_next (n : ℕ) :
    evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) < evalM 0 (pendingK 0 (n + 2) .z) := by
  have hinc : IncK 0 0 (pendingK 0 (n + 1)) := (evalM_seedK_lt_pendingK_and_inc 0 (n + 1)).2
  have hle : evalM 0 (muK 0 (pendingK 0 (n + 1)) .z) + 1 ≤
      evalM 0 (readScoped (zeroK 0) (muK 0) (pendingK 1 (n + 1) .z) (pendingK 0 (n + 1)) .z) :=
    evalM_readScoped_ge (pendingK 1 (n + 1) .z) (incC_muK 0) hinc .z
  exact (lt_add_one _).trans_le hle

private theorem fundamentalTree_eq_pendingK (m : ℕ) :
    fundamentalTree m = pendingK 0 (2 ^ (m + 1) - 1) .z := by
  have hpos : 0 < 2 ^ (m + 1) := Nat.pow_pos (by norm_num)
  have hsucc : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by omega
  unfold fundamentalTree DotConeCompactRank.compactTree
  rw [hsucc]
  rfl

/-- **Step A2 (`fundamentalTree` domination):** For every `n : ℕ`,
`evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) < evalM 0 (fundamentalTree (n + 2))`. -/
theorem evalM_nodeF_pendingK_lt_fundamentalTree (n : ℕ) :
    evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) < evalM 0 (fundamentalTree (n + 2)) := by
  rw [fundamentalTree_eq_pendingK (n + 2)]
  have hle : n + 2 ≤ 2 ^ ((n + 2) + 1) - 1 := by
    have hpow : (n + 2) + 1 < 2 ^ ((n + 2) + 1) := Nat.lt_two_pow_self
    omega
  exact (evalM_nodeF_pendingK_lt_next n).trans_le (evalM_pendingK_mono 0 hle .z)

theorem evalM_zero_le_mass (t : Tree (sig 0)) :
    evalM 0 t ≤ mass (ht0 t) := by
  simp only [evalM]
  change ht0 t ≤ ω ^ (ω ^ ht0 t)
  exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

/-- **Pure Step-B Reduction of `CONE` Down (`∀ n, ∃ m, index (level n) < fundamentalGain m`):**
With Step A completely discharged unconditionally in ZFC (`muK_rank` + `pendingK_base` +
`evalM_nodeF_pendingK_lt_fundamentalTree`), full `CONE` Down reduces purely to Step B:
establishing `StrongK N 0 _ (capN N) (pendingK 1 n .z)` for each `N ≥ 1`. -/
theorem cone_down_of_strongK_pendingK
    (hB : ∀ (N : ℕ) (hN : 1 ≤ N), ∃ n : ℕ,
      StrongK N 0 (Nat.pos_of_ne_zero (by omega)) (capN N) (pendingK 1 n .z)) :
    ∀ k : ℕ, ∃ m : ℕ, index (level k) < fundamentalGain m := by
  have hpos : ∀ N : ℕ, 1 ≤ N → ∃ m : ℕ, index (level N) < fundamentalGain m := by
    intro N hN
    obtain ⟨n, hT⟩ := hB N hN
    have h1 : index (level N) ≤ psiN N 0 (capN N) := index_level_le_psiN hN
    have h2 : psiN N 0 (capN N) ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) :=
      psiN_le_evalM_nodeF_pendingK (Nat.pos_of_ne_zero (by omega)) hT
    have h3 : evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) < evalM 0 (fundamentalTree (n + 2)) :=
      evalM_nodeF_pendingK_lt_fundamentalTree n
    have h4 : evalM 0 (fundamentalTree (n + 2)) ≤ fundamentalGain (n + 2) := by
      rw [fundamentalGain_exact]
      exact evalM_zero_le_mass (fundamentalTree (n + 2))
    exact ⟨n + 2, (h1.trans h2).trans_lt h3 |>.trans_le h4⟩
  intro k
  cases k with
  | zero =>
    obtain ⟨m, hm⟩ := hpos 1 le_rfl
    have h01 : index (level 0) < index (level 1) :=
      (Ordinal.typein_lt_typein CutLt).2 (by
        change TLT [.D (.fin 0) [.D (.fin 1) []]] [.D (.fin 0) [.D (.fin 2) []]]
        exact (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inr ⟨rfl,
          (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inl
            ((OrdIdx.fin_lt_fin 1 2).2 (by omega)))))⟩))))
    exact ⟨m, h01.trans hm⟩
  | succ k =>
    exact hpos (k + 1) (Nat.succ_pos k)

end StepA2_FundamentalDomination


/-! ### Section 7 (Step B1): Extensive Bodies (`extBodiesK`, `StrongExtK`) and Uniform `strongExtK_zero` at All Levels `k < N` -/

section StepB1_ExtBodiesAndZero

/-- Floor-uniform strict progress of a body `c : C (sig k)` on all `IncK k q` functions (`p ≤ q`). -/
def ExtC (k : ℕ) (p : O) (c : C (sig k)) : Prop :=
  ∀ q : O, p ≤ q → ∀ u : U (sig k), IncK k q u → ∀ x : Tree (sig k), q ≤ evalM k x →
    evalM k (u x) < evalM k (c u x)

/-- Pointwise comparison of bodies at `x : Tree (sig k)` over all `IncK k q` functions (`q ≤ evalM k x`). -/
def extBodyRel (k : ℕ) : RelK k (C (sig k)) :=
  fun x b c => ∀ q : O, q ≤ evalM k x → ∀ u : U (sig k), IncK k q u →
    evalM k (b u x) ≤ evalM k (c u x)

theorem extC_mono {k : ℕ} {p q : O} {c : C (sig k)} (h : ExtC k p c) (hpq : p ≤ q) :
    ExtC k q c :=
  fun r hr => h r (hpq.trans hr)

theorem extC_muK (k : ℕ) : ExtC k 0 (muK k) := by
  intro q _ u hu x hx
  have h1 : evalM k (u x) < evalM k (nodeF u .z x) := evalM_lt_nodeF_zero hu hx
  have h2 : evalM k (nodeF u .z x) ≤ evalM k ((algsK k).f u x x) :=
    evalM_algsK_f_ge_nodeF_zero hu x hx
  exact h1.trans_le h2

/-- Extensive body test at level `k < N`: strengthens `bodiesK N k hkN` with `ExtC k p`
while preserving `TestK` closure under `join` and `promoteK`. -/
def extBodiesK (N k : ℕ) (hkN : k < N) : TestK N k (C (sig k)) where
  r := extBodyRel k
  refl := fun _ _ _ _ _ _ => le_rfl
  R := fun p t P => (∀ c, P c → ExtC k p c) ∧ LiftK N k (groundK N k) (fun g b => b g) p t P
  join := by
    intro p t P first co
    constructor
    · obtain ⟨b, bp, _, L, ⟨hExtL, _⟩, s⟩ := first
      intro c hc q hpq u hu x hx
      obtain ⟨c', hc', hle⟩ := s ((bp.trans hpq).trans hx) hc
      exact (hExtL c' hc' q (bp.trans hpq) u hu x hx).trans_le (hle q hx u hu)
    · intro q v G pq d
      have sub {b w} (h : PartK k (extBodyRel k)
          (fun p t P => (∀ c, P c → ExtC k p c) ∧ LiftK N k (groundK N k) (fun g b => b g) p t P)
          P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
          PartK k (groundK N k).r (groundK N k).R (pair (fun g b => b g) G P) c (bill v w) := by
        obtain ⟨L, ⟨_, l⟩, s⟩ := h
        have d' : BaseK N k c v G := (groundK N k).weaken d qc le_rfl
        refine ⟨_, l bc d', ?_⟩
        rintro x hx _ ⟨g, hg, y, hy, rfl⟩
        obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
        exact ⟨_, ⟨g, hg, u, hu, rfl⟩, hle c hx g (incK_of_baseK d' hg)⟩
      obtain ⟨b, bp, u, h⟩ := first
      refine (groundK N k).join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
      intro a e qa ha_lt z hz c
      rcases eq_zero_or_pos t with rfl | ht
      · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
          sub h (bp.trans pq) le_rfl⟩
      obtain ⟨y, hy, fy, m⟩ := interpolate_gen hkN e c ht v hz
      obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
      exact ⟨_, max_lt ba qa, bill v w,
        m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
        sub s (le_max_left ..) (le_max_right ..)⟩

theorem muK_rank_ext (N k : ℕ) (hkN : k < N) :
    (extBodiesK N k hkN).R 0 (ΩN (k + 1)) (one (muK k)) :=
  ⟨by rintro _ rfl; exact extC_muK k, muK_rank N k hkN⟩

/-- Family-level extensive strength at level `k`: `LiftK` of `extBodiesK N k` along `readScoped (zeroK k)`. -/
def StrongExtKF (N k : ℕ) (hkN : k < N) (p α : O) (L : Fam (Tree (sig (k + 1)))) : Prop :=
  LiftK N k (extBodiesK N k hkN) (readScoped (zeroK k)) p α L

/-- Single-tree extensive strength at level `k`. -/
def StrongExtK (N k : ℕ) (hkN : k < N) (α : O) (T : Tree (sig (k + 1))) : Prop :=
  StrongExtKF N k hkN 0 α (one T)

/-- Orbit reflection for `pendingK (k + 1)` from `StrongExtK` at any level `k < N` and any
starting point `x : Tree (sig k)`. -/
theorem strongExtK_reflect_at {N k n : ℕ} (hkN : k < N) {α : O}
    (hT : StrongExtK N k hkN α (pendingK (k + 1) n .z)) (x : Tree (sig k)) :
    evalM k x < evalM k (nodeF (pendingK k (n + 1)) .z x) ∧
    GenReflect [baseN N] (fsN N k) (evalM k (nodeF (pendingK k (n + 1)) .z x)) α := by
  have hb := hT le_rfl (muK_rank_ext N k hkN)
  have hg : BaseK N k 0 (bill 0 (bill (ΩN (k + 1)) α))
      (pair (fun g b => b g) (one (pendingK k n))
        (pair (readScoped (zeroK k)) (one (muK k)) (one (pendingK (k + 1) n .z)))) :=
    hb.2 le_rfl (pendingK_base N k n)
  have hmem : pair (fun g b => b g) (one (pendingK k n))
      (pair (readScoped (zeroK k)) (one (muK k)) (one (pendingK (k + 1) n .z)))
      (pendingK k (n + 1)) :=
    ⟨pendingK k n, rfl, readScoped (zeroK k) (muK k) (pendingK (k + 1) n .z),
      ⟨muK k, rfl, pendingK (k + 1) n .z, rfl, rfl⟩, rfl⟩
  have horb := orbitK_nodeF hg hmem (x := x) (zero_le (a := _))
  have hlow : α ≤ bill 0 (bill (ΩN (k + 1)) α) :=
    ((right_le_opow _ one_lt_omega0).trans le_add_self).trans
      ((right_le_opow _ one_lt_omega0).trans le_add_self)
  exact ⟨horb.1, horb.2.down hlow⟩

theorem psiN_le_evalM_nodeF_pendingK_ext {N n : ℕ} (hN : 0 < N) {α : O}
    (hT : StrongExtK N 0 hN α (pendingK 1 n .z)) :
    psiN N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
  have horb := strongExtK_reflect_at hN hT .z
  have hgt0 : baseN 0 < evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
    simpa [baseN, evalM_zero_tree] using horb.1
  exact genPsi_le hgt0 horb.2

theorem cone_down_of_strongExtK_pendingK
    (hB : ∀ (N : ℕ) (hN : 1 ≤ N), ∃ n : ℕ,
      StrongExtK N 0 (Nat.pos_of_ne_zero (by omega)) (capN N) (pendingK 1 n .z)) :
    ∀ k : ℕ, ∃ m : ℕ, index (level k) < fundamentalGain m := by
  have hpos : ∀ N : ℕ, 1 ≤ N → ∃ m : ℕ, index (level N) < fundamentalGain m := by
    intro N hN
    obtain ⟨n, hT⟩ := hB N hN
    have h1 : index (level N) ≤ psiN N 0 (capN N) := index_level_le_psiN hN
    have h2 : psiN N 0 (capN N) ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) :=
      psiN_le_evalM_nodeF_pendingK_ext (Nat.pos_of_ne_zero (by omega)) hT
    have h3 : evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) < evalM 0 (fundamentalTree (n + 2)) :=
      evalM_nodeF_pendingK_lt_fundamentalTree n
    have h4 : evalM 0 (fundamentalTree (n + 2)) ≤ fundamentalGain (n + 2) := by
      rw [fundamentalGain_exact]
      exact evalM_zero_le_mass (fundamentalTree (n + 2))
    exact ⟨n + 2, (h1.trans h2).trans_lt h3 |>.trans_le h4⟩
  intro k
  cases k with
  | zero =>
    obtain ⟨m, hm⟩ := hpos 1 le_rfl
    have h01 : index (level 0) < index (level 1) :=
      (Ordinal.typein_lt_typein CutLt).2 (by
        change TLT [.D (.fin 0) [.D (.fin 1) []]] [.D (.fin 0) [.D (.fin 2) []]]
        exact (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inr ⟨rfl,
          (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inl
            ((OrdIdx.fin_lt_fin 1 2).2 (by omega)))))⟩))))
    exact ⟨m, h01.trans hm⟩
  | succ k =>
    exact hpos (k + 1) (Nat.succ_pos k)

theorem incK_of_extC {k : ℕ} {p q : O} {c : C (sig k)} (hc : ExtC k p c) (hpq : p ≤ q)
    {u : U (sig k)} (hu : IncK k q u) : IncK k q (c u) :=
  fun x hx => (hu x hx).trans (hc q hpq u hu x hx)

theorem evalM_nodeB_ge_ext {k : ℕ} (t : Tree (sig k)) {p q : O} {c : C (sig k)}
    (hc : ExtC k p c) (hpq : p ≤ q) {u : U (sig k)} (hu : IncK k q u)
    {x : Tree (sig k)} (hx : q ≤ evalM k x) :
    evalM k (c u x) + 1 ≤ evalM k (nodeB c t u x) := by
  induction t generalizing q c u x with
  | z =>
    have hcu : IncK k q (c u) := incK_of_extC hc hpq hu
    have h1 : evalM k (c u x) + 1 ≤ evalM k (c (c u) x) :=
      Order.add_one_le_of_lt (hc q hpq (c u) hcu x hx)
    have hdy : dy c u 1 = c (c u) := rfl
    rw [nodeB, evalM_lim_tree]
    exact h1.trans (hdy ▸ Ordinal.le_iSup (fun n => evalM k (dy c u (n + 1) x)) 0)
  | s t ih =>
    have hinc1 : ExtC k p (nodeB c t) := fun q' hpq' u' hu' y hy =>
      (hc q' hpq' u' hu' y hy).trans ((lt_add_one _).trans_le (ih hc hpq' hu' hy))
    have hstep : evalM k (c u x) + 1 ≤ evalM k (nodeB (nodeB c t) t u x) :=
      (ih hc hpq hu hx).trans ((lt_add_one _).le.trans (ih hinc1 hpq hu hx))
    have hdy : dy (fun e => nodeB e t) c 1 = nodeB (nodeB c t) t := rfl
    rw [nodeB, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup (fun n => evalM k (dy (fun e => nodeB e t) c (n + 1) u x)) 0)
  | lim f ih =>
    rw [nodeB, evalM_lim_tree]
    exact (ih 1 hc hpq hu hx).trans
      (Ordinal.le_iSup (fun n => evalM k (nodeB c (f (n + 1)) u x)) 0)
  | ask j f ih =>
    cases k with
    | zero => exact absurd j.isLt (by simp [sig])
    | succ k' =>
      rw [nodeB, evalM_ask_tree]
      have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
      haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
        nonempty_above_evalM j.val 0 h0
      have hinf : evalM (k' + 1) (c u x) + 1 ≤
          ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
            evalM (k' + 1) (nodeB c (f (treeToSlot j y.val)) u x) :=
        le_ciInf fun y => ih (treeToSlot j y.val) hc hpq hu hx
      exact hinf.trans (Ordinal.le_iSup
        (fun β : Set.Iio (ΩN (j.val + 1)) =>
          ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
            evalM (k' + 1) (nodeB c (f (treeToSlot j y.val)) u x)) ⟨0, h0⟩)

theorem evalM_foldReqB_ge_ext {k : ℕ}
    (r : Fin (sig (k + 1)).length)
    (H : (sig (k + 1)).get r → C (sig (k + 1)) → C (sig (k + 1)))
    (hH : ∀ z p c, ExtC (k + 1) p c → ∀ q, p ≤ q → ∀ u, IncK (k + 1) q u →
      ∀ x, q ≤ evalM (k + 1) x → evalM (k + 1) (c u x) + 1 ≤ evalM (k + 1) (H z c u x)) :
    ∀ (t : Tree (sig (k + 1))) {p q : O} {c : C (sig (k + 1))},
      ExtC (k + 1) p c → p ≤ q → ∀ {u : U (sig (k + 1))}, IncK (k + 1) q u →
      ∀ {x : Tree (sig (k + 1))}, q ≤ evalM (k + 1) x →
        evalM (k + 1) (c u x) + 1 ≤ evalM (k + 1) (foldReqB r H c t u x)
  | .z, p, q, c, hc, hpq, u, hu, x, hx => by
    rw [foldReqB, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (r.val + 1) := omegaN_pos (r.val + 1)
    haveI : Nonempty {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t} :=
      nonempty_above_evalM r.val 0 h0
    have hinf : evalM (k + 1) (c u x) + 1 ≤
        ⨅ y : {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r y.val) c u x) :=
      le_ciInf fun y => hH (treeToSlot r y.val) p c hc q hpq u hu x hx
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (r.val + 1)) =>
        ⨅ y : {t : Tree (sig r.val) // β.val ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r y.val) c u x)) ⟨0, h0⟩)
  | .s t, p, q, c, hc, hpq, u, hu, x, hx => by
    have hinc1 : ExtC (k + 1) p (foldReqB r H c t) := fun q' hpq' u' hu' y hy =>
      (hc q' hpq' u' hu' y hy).trans
        ((lt_add_one _).trans_le (evalM_foldReqB_ge_ext r H hH t hc hpq' hu' hy))
    have hstep : evalM (k + 1) (c u x) + 1 ≤
        evalM (k + 1) (foldReqB r H (foldReqB r H c t) t u x) :=
      (evalM_foldReqB_ge_ext r H hH t hc hpq hu hx).trans
        ((lt_add_one _).le.trans (evalM_foldReqB_ge_ext r H hH t hinc1 hpq hu hx))
    have hdy : dy (fun e => foldReqB r H e t) c 1 = foldReqB r H (foldReqB r H c t) t := rfl
    rw [foldReqB, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM (k + 1) (dy (fun e => foldReqB r H e t) c (n + 1) u x)) 0)
  | .lim f, p, q, c, hc, hpq, u, hu, x, hx => by
    rw [foldReqB, evalM_lim_tree]
    exact (evalM_foldReqB_ge_ext r H hH (f 1) hc hpq hu hx).trans
      (Ordinal.le_iSup (fun n => evalM (k + 1) (foldReqB r H c (f (n + 1)) u x)) 0)
  | .ask j f, p, q, c, hc, hpq, u, hu, x, hx => by
    rw [foldReqB, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
    haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
      nonempty_above_evalM j.val 0 h0
    have hinf : evalM (k + 1) (c u x) + 1 ≤
        ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
          evalM (k + 1) (foldReqB r H c (f (treeToSlot j y.val)) u x) :=
      le_ciInf fun y => evalM_foldReqB_ge_ext r H hH (f (treeToSlot j y.val)) hc hpq hu hx
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (j.val + 1)) =>
        ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
          evalM (k + 1) (foldReqB r H c (f (treeToSlot j y.val)) u x)) ⟨0, h0⟩)

theorem evalM_ready_alg_b_ge_ext :
    ∀ {k : ℕ} {G : Config (sig k)} (R : Ready G) (r : Fin (sig k).length)
      {p q : O} {c : C (sig k)}, ExtC k p c → p ≤ q → ∀ (t : Tree (sig k))
      {u : U (sig k)}, IncK k q u → ∀ {x : Tree (sig k)}, q ≤ evalM k x →
        evalM k (c u x) + 1 ≤ evalM k ((R.alg r).b c t u x) := by
  intro k G R r
  induction hrv : r.val using Nat.strong_induction_on generalizing r with
  | h m ihm =>
    cases k with
    | zero => exact absurd r.isLt (by simp [sig])
    | succ k' =>
      intro p q c hc hpq t u hu x hx
      rw [Ready.alg]
      simp only [reqAlgs]
      refine evalM_foldReqB_ge_ext r _ (fun z p' c' hc' q' hpq' u' hu' y hy => ?_) t hc hpq hu hx
      split
      · exact evalM_nodeB_ge_ext (R.liftReply r z) hc' hpq' hu' hy
      · rename_i j hj
        have hjlt : j < m := hrv ▸ R.wellTyped r j hj
        exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl hc' hpq' (R.liftReply r z) hu' hy

theorem evalM_algsK_b_ge_ext {k : ℕ} {p q : O} {c : C (sig k)} (hc : ExtC k p c) (hpq : p ≤ q)
    (t : Tree (sig k)) {u : U (sig k)} (hu : IncK k q u) {x : Tree (sig k)} (hx : q ≤ evalM k x) :
    evalM k (c u x) + 1 ≤ evalM k ((algsK k).b c t u x) := by
  unfold algsK boundedAlgs
  split
  · exact evalM_nodeB_ge_ext t hc hpq hu hx
  · exact evalM_ready_alg_b_ge_ext (canonEnv k).R _ hc hpq t hu hx

theorem extC_algsK_b {k : ℕ} {p : O} {c : C (sig k)} (hc : ExtC k p c) (t : Tree (sig k)) :
    ExtC k p ((algsK k).b c t) :=
  fun q hpq u hu x hx =>
    (hc q hpq u hu x hx).trans ((lt_add_one _).trans_le (evalM_algsK_b_ge_ext hc hpq t hu hx))

theorem extC_readScoped {k : ℕ} {p : O} {c : C (sig k)} (hc : ExtC k p c)
    (T : Tree (sig (k + 1))) : ExtC k p (readScoped (zeroK k) c T) := by
  induction T generalizing c with
  | z => exact fun q hpq u hu x hx => extC_algsK_b hc x q hpq u hu x hx
  | s T ih =>
    intro q hpq u hu x hx
    have h1 : ExtC k p (readScoped (zeroK k) c T) := ih hc
    have h2 : ExtC k p (readScoped (zeroK k) (readScoped (zeroK k) c T) T) := ih h1
    have hdy : dy (fun d => readScoped (zeroK k) d T) c 1 =
        readScoped (zeroK k) (readScoped (zeroK k) c T) T := rfl
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    rw [evalM_lim_tree]
    exact (h2 q hpq u hu x hx).trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM k (dy (fun d => readScoped (zeroK k) d T) c (n + 1) u x)) 0)
  | lim f ih =>
    intro q hpq u hu x hx
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    rw [evalM_lim_tree]
    exact (ih 1 hc q hpq u hu x hx).trans_le
      (Ordinal.le_iSup (fun n => evalM k (readScoped (zeroK k) c (f (n + 1)) u x)) 0)
  | ask i f ih =>
    intro q hpq u hu x hx
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    by_cases hi : i.val < (sig k).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [ownerEnv_oldSlot]
      cases k with
      | zero => exact absurd j.isLt (by simp [sig])
      | succ k' =>
        rw [evalM_ask_tree]
        have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
        haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
          nonempty_above_evalM j.val 0 h0
        have hinf : evalM (k' + 1) (u x) + 1 ≤
            ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (f (cast (oldSlot_get j).symm (treeToSlot j y.val))) u x) :=
          le_ciInf fun y => Order.add_one_le_of_lt (ih _ hc q hpq u hu x hx)
        exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (readScoped (zeroK (k' + 1)) c (f (cast (oldSlot_get j).symm (treeToSlot j y.val))) u x))
          ⟨0, h0⟩))
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq
      rw [ownerEnv_newSlot]
      exact ih _ hc q hpq u hu x hx

theorem evalM_nodeB_zero_le_nodeB {k : ℕ} (t : Tree (sig k)) {p q : O} {c : C (sig k)}
    (hc : ExtC k p c) (hpq : p ≤ q) {u : U (sig k)} (hu : IncK k q u)
    {x : Tree (sig k)} (hx : q ≤ evalM k x) :
    evalM k (nodeB c .z u x) ≤ evalM k (nodeB c t u x) := by
  induction t generalizing c u x with
  | z => exact le_rfl
  | s t ih =>
    have h1 : evalM k (nodeB c .z u x) ≤ evalM k (nodeB c t u x) := ih hc hu hx
    have hinc1 : ExtC k p (nodeB c t) := fun q' hpq' u' hu' y hy =>
      (hc q' hpq' u' hu' y hy).trans ((lt_add_one _).trans_le (evalM_nodeB_ge_ext t hc hpq' hu' hy))
    have h2 : evalM k (nodeB c t u x) ≤ evalM k (nodeB (nodeB c t) t u x) :=
      (lt_add_one _).le.trans (evalM_nodeB_ge_ext t hinc1 hpq hu hx)
    have hdy : dy (fun e => nodeB e t) c 1 = nodeB (nodeB c t) t := rfl
    conv_rhs => rw [nodeB, evalM_lim_tree]
    exact (h1.trans h2).trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM k (dy (fun e => nodeB e t) c (n + 1) u x)) 0)
  | lim f ih =>
    conv_rhs => rw [nodeB, evalM_lim_tree]
    exact (ih 1 hc hu hx).trans (Ordinal.le_iSup (fun n => evalM k (nodeB c (f (n + 1)) u x)) 0)
  | ask j f ih =>
    cases k with
    | zero => exact absurd j.isLt (by simp [sig])
    | succ k' =>
      conv_rhs => rw [nodeB, evalM_ask_tree]
      have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
      haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
        nonempty_above_evalM j.val 0 h0
      have hinf : evalM (k' + 1) (nodeB c .z u x) ≤
          ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
            evalM (k' + 1) (nodeB c (f (treeToSlot j y.val)) u x) :=
        le_ciInf fun y => ih (treeToSlot j y.val) hc hu hx
      exact hinf.trans (Ordinal.le_iSup
        (fun β : Set.Iio (ΩN (j.val + 1)) =>
          ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
            evalM (k' + 1) (nodeB c (f (treeToSlot j y.val)) u x)) ⟨0, h0⟩)

theorem evalM_nodeB_zero_le_foldReqB {k : ℕ}
    (r : Fin (sig (k + 1)).length)
    (H : (sig (k + 1)).get r → C (sig (k + 1)) → C (sig (k + 1)))
    (hH_ext : ∀ z p c, ExtC (k + 1) p c → ∀ q, p ≤ q → ∀ u, IncK (k + 1) q u →
      ∀ x, q ≤ evalM (k + 1) x → evalM (k + 1) (c u x) + 1 ≤ evalM (k + 1) (H z c u x))
    (hH_dom : ∀ z p c, ExtC (k + 1) p c → ∀ q, p ≤ q → ∀ u, IncK (k + 1) q u →
      ∀ x, q ≤ evalM (k + 1) x → evalM (k + 1) (nodeB c .z u x) ≤ evalM (k + 1) (H z c u x)) :
    ∀ (t : Tree (sig (k + 1))) {p q : O} {c : C (sig (k + 1))},
      ExtC (k + 1) p c → p ≤ q → ∀ {u : U (sig (k + 1))}, IncK (k + 1) q u →
      ∀ {x : Tree (sig (k + 1))}, q ≤ evalM (k + 1) x →
        evalM (k + 1) (nodeB c .z u x) ≤ evalM (k + 1) (foldReqB r H c t u x)
  | .z, p, q, c, hc, hpq, u, hu, x, hx => by
    rw [foldReqB, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (r.val + 1) := omegaN_pos (r.val + 1)
    haveI : Nonempty {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t} :=
      nonempty_above_evalM r.val 0 h0
    have hinf : evalM (k + 1) (nodeB c .z u x) ≤
        ⨅ y : {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r y.val) c u x) :=
      le_ciInf fun y => hH_dom (treeToSlot r y.val) p c hc q hpq u hu x hx
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (r.val + 1)) =>
        ⨅ y : {t : Tree (sig r.val) // β.val ≤ evalM r.val t},
          evalM (k + 1) (H (treeToSlot r y.val) c u x)) ⟨0, h0⟩)
  | .s t, p, q, c, hc, hpq, u, hu, x, hx => by
    have h1 : evalM (k + 1) (nodeB c .z u x) ≤ evalM (k + 1) (foldReqB r H c t u x) :=
      evalM_nodeB_zero_le_foldReqB r H hH_ext hH_dom t hc hpq hu hx
    have hinc1 : ExtC (k + 1) p (foldReqB r H c t) := fun q' hpq' u' hu' y hy =>
      (hc q' hpq' u' hu' y hy).trans
        ((lt_add_one _).trans_le (evalM_foldReqB_ge_ext r H hH_ext t hc hpq' hu' hy))
    have h2 : evalM (k + 1) (foldReqB r H c t u x) ≤
        evalM (k + 1) (foldReqB r H (foldReqB r H c t) t u x) :=
      (lt_add_one _).le.trans (evalM_foldReqB_ge_ext r H hH_ext t hinc1 hpq hu hx)
    have hdy : dy (fun e => foldReqB r H e t) c 1 = foldReqB r H (foldReqB r H c t) t := rfl
    rw [foldReqB, evalM_lim_tree]
    exact (h1.trans h2).trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM (k + 1) (dy (fun e => foldReqB r H e t) c (n + 1) u x)) 0)
  | .lim f, p, q, c, hc, hpq, u, hu, x, hx => by
    rw [foldReqB, evalM_lim_tree]
    exact (evalM_nodeB_zero_le_foldReqB r H hH_ext hH_dom (f 1) hc hpq hu hx).trans
      (Ordinal.le_iSup (fun n => evalM (k + 1) (foldReqB r H c (f (n + 1)) u x)) 0)
  | .ask j f, p, q, c, hc, hpq, u, hu, x, hx => by
    rw [foldReqB, evalM_ask_tree]
    have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
    haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
      nonempty_above_evalM j.val 0 h0
    have hinf : evalM (k + 1) (nodeB c .z u x) ≤
        ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
          evalM (k + 1) (foldReqB r H c (f (treeToSlot j y.val)) u x) :=
      le_ciInf fun y => evalM_nodeB_zero_le_foldReqB r H hH_ext hH_dom (f (treeToSlot j y.val)) hc hpq hu hx
    exact hinf.trans (Ordinal.le_iSup
      (fun β : Set.Iio (ΩN (j.val + 1)) =>
        ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
          evalM (k + 1) (foldReqB r H c (f (treeToSlot j y.val)) u x)) ⟨0, h0⟩)

theorem evalM_nodeB_zero_le_ready_alg_b :
    ∀ {k : ℕ} {G : Config (sig k)} (R : Ready G) (r : Fin (sig k).length)
      {p q : O} {c : C (sig k)}, ExtC k p c → p ≤ q → ∀ (t : Tree (sig k))
      {u : U (sig k)}, IncK k q u → ∀ {x : Tree (sig k)}, q ≤ evalM k x →
        evalM k (nodeB c .z u x) ≤ evalM k ((R.alg r).b c t u x) := by
  intro k G R r
  induction hrv : r.val using Nat.strong_induction_on generalizing r with
  | h m ihm =>
    cases k with
    | zero => exact absurd r.isLt (by simp [sig])
    | succ k' =>
      intro p q c hc hpq t u hu x hx
      rw [Ready.alg]
      simp only [reqAlgs]
      refine evalM_nodeB_zero_le_foldReqB r _ (fun z p' c' hc' q' hpq' u' hu' y hy => ?_)
        (fun z p' c' hc' q' hpq' u' hu' y hy => ?_) t hc hpq hu hx
      · split
        · exact evalM_nodeB_ge_ext (R.liftReply r z) hc' hpq' hu' hy
        · exact evalM_ready_alg_b_ge_ext R _ hc' hpq' (R.liftReply r z) hu' hy
      · split
        · exact evalM_nodeB_zero_le_nodeB (R.liftReply r z) hc' hpq' hu' hy
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl hc' hpq' (R.liftReply r z) hu' hy

theorem evalM_nodeB_zero_le_algsK_b {k : ℕ} {p q : O} {c : C (sig k)}
    (hc : ExtC k p c) (hpq : p ≤ q) (t : Tree (sig k))
    {u : U (sig k)} (hu : IncK k q u) {x : Tree (sig k)} (hx : q ≤ evalM k x) :
    evalM k (nodeB c .z u x) ≤ evalM k ((algsK k).b c t u x) := by
  unfold algsK boundedAlgs
  split
  · exact evalM_nodeB_zero_le_nodeB t hc hpq hu hx
  · exact evalM_nodeB_zero_le_ready_alg_b (canonEnv k).R _ hc hpq t hu hx

private theorem algsK_b_lim (k : ℕ) (c : C (sig k)) (v : ℕ → Tree (sig k)) (u : U (sig k)) (x : Tree (sig k)) :
    (algsK k).b c (.lim v) u x = .lim fun n => (algsK k).b c (v n) u x := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_b_suc (k : ℕ) (c : C (sig k)) (y : Tree (sig k)) (u : U (sig k)) (x : Tree (sig k)) :
    (algsK k).b c (.s y) u x = .lim fun n => dy (fun e => (algsK k).b e y) c n u x := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_b_ask (k : ℕ) (c : C (sig k)) (j : Fin (sig k).length)
    (f : (sig k).get j → Tree (sig k)) (u : U (sig k)) (x : Tree (sig k)) :
    (algsK k).b c (.ask j f) u x = .ask j fun z => (algsK k).b c (f z) u x := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

/-- Uniform transfinite iteration of `(algsK k).b` on `extBodiesK N k hkN` across all levels `k < N`,
handling `.ask j f` at `k ≥ 1` via `groundK`-level `csInf_mem` (at fixed `g, x`). -/
theorem nodesK_extBodies {N k : ℕ} (hkN : k < N) (i : O) {p t : O} {P : Fam (C (sig k))}
    (d : (extBodiesK N k hkN).R p t P) :
    (extBodiesK N k hkN).R p (t + ω ^ i) (pair (algsK k).b P (aboveK k i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]
    constructor
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extC_algsK_b (d.1 c hc) y
    · have hr := riseK (groundK N k) (fun g b => b g) (fun c => nodeB c .z)
        (fun x g c n => by
          change evalM k (dy c g (n + 1) x) ≤ evalM k (nodeB c .z g x)
          rw [nodeB, evalM_lim_tree]
          exact Ordinal.le_iSup (fun m => evalM k (dy c g (m + 1) x)) n)
        d.2
      intro q v G pq dG
      apply (groundK N k).project (hr pq dG)
      rintro x hx _ ⟨g, hg, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, nodeB c .z, ⟨c, hc, rfl⟩, rfl⟩,
        evalM_nodeB_zero_le_algsK_b (d.1 c hc) pq y (incK_of_baseK dG hg) hx⟩
  | add_one i ih =>
    rw [opow_add_one]
    constructor
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extC_algsK_b (d.1 c hc) y
    · have aux (j : ℕ) : ∃ H, (extBodiesK N k hkN).R p (t + ω ^ i * (j : O)) H ∧
          ∀ c, P c → ∀ y, aboveK k i y → H ((fun e => (algsK k).b e y)^[j] c) := by
        induction j with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, add_zero]
          exact ⟨P, d, fun _ hc _ _ => hc⟩
        | succ j ihj =>
          obtain ⟨H, rH, hH⟩ := ihj
          rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
          refine ⟨_, ih rH, fun c hc y hy => ?_⟩
          rw [Function.iterate_succ_apply']
          exact ⟨_, hH c hc y hy, y, hy, rfl⟩
      intro q v G pq dG
      have sub (n : ℕ) : PartK k (groundK N k).r (groundK N k).R
          (pair (fun g b => b g) G (pair (algsK k).b P (aboveK k (i + 1))))
          q (bill v (t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O))) := by
        obtain ⟨H, rH, hH⟩ := aux (2 ^ (n + 1))
        refine ⟨_, rH.2 pq dG, ?_⟩
        rintro x _ _ ⟨g, hg, _, ⟨c, hc, y, hy, rfl⟩, rfl⟩
        have hk : i < evalM k y := lt_of_lt_of_le (lt_add_one i) hy
        clear hy
        have hfind : ∃ w, aboveK k i w ∧
            evalM k (dy (fun e => (algsK k).b e w) c (n + 1) g x) ≤ evalM k ((algsK k).b c y g x) := by
          induction y with
          | z =>
            rw [evalM_zero_tree] at hk
            exact False.elim ((not_lt_of_ge (zero_le (a := i))) hk)
          | s y =>
            rw [evalM_succ_tree] at hk
            refine ⟨y, Order.lt_add_one_iff.mp hk, ?_⟩
            rw [algsK_b_suc, evalM_lim_tree]
            exact Ordinal.le_iSup (fun m => evalM k (dy (fun e => (algsK k).b e y) c (m + 1) g x)) n
          | lim f ihf =>
            rw [evalM_lim_tree] at hk
            obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hk
            obtain ⟨w, hw, hle⟩ := ihf (b + 1) hb
            refine ⟨w, hw, hle.trans ?_⟩
            rw [algsK_b_lim, evalM_lim_tree]
            exact Ordinal.le_iSup (fun m => evalM k ((algsK k).b c (f (m + 1)) g x)) b
          | ask j f ihf =>
            cases k with
            | zero => exact absurd j.isLt (by simp [sig])
            | succ k' =>
              rw [evalM_ask_tree] at hk
              obtain ⟨α, hα⟩ := Ordinal.lt_iSup_iff.mp hk
              haveI : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} :=
                nonempty_above_evalM j.val α.val α.2
              obtain ⟨y₀, hy₀⟩ := csInf_mem (Set.range_nonempty
                fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
                  evalM (k' + 1) ((algsK (k' + 1)).b c (f (treeToSlot j y.val)) g x))
              have hi_y₀ : i < evalM (k' + 1) (f (treeToSlot j y₀.val)) :=
                lt_of_lt_of_le hα (ciInf_le (OrderBot.bddBelow _) y₀)
              obtain ⟨w, hw, hle⟩ := ihf (treeToSlot j y₀.val) hi_y₀
              refine ⟨w, hw, hle.trans ?_⟩
              rw [algsK_b_ask, evalM_ask_tree]
              have hinf : evalM (k' + 1) ((algsK (k' + 1)).b c (f (treeToSlot j y₀.val)) g x) =
                  ⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                    evalM (k' + 1) ((algsK (k' + 1)).b c (f (treeToSlot j y.val)) g x) := hy₀
              rw [hinf]
              exact Ordinal.le_iSup
                (fun β : Set.Iio (ΩN (j.val + 1)) =>
                  ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                    evalM (k' + 1) ((algsK (k' + 1)).b c (f (treeToSlot j y.val)) g x)) α
        obtain ⟨w, hw, hle⟩ := hfind
        exact ⟨_, ⟨g, hg, dy (fun e => (algsK k).b e w) c (n + 1), hH c hc w hw, rfl⟩, hle⟩
      refine (groundK N k).join ⟨q, le_rfl, _, sub 0⟩ ?_
      intro a e qa _ z hz c
      have htpos : 0 < t + ω ^ i * ω :=
        (mul_pos (opow_pos i omega0_pos) omega0_pos).trans_le le_add_self
      obtain ⟨y, hy, _, m⟩ := interpolate_gen hkN e c htpos v hz
      have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
      obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hy
      have hn' : y + 1 ≤ t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O) := by
        have hlt : y < t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O) :=
          hn.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
        exact Order.add_one_le_of_lt hlt
      exact ⟨q, qa, _, m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hn')), sub n⟩
  | limit i li ih =>
    have sub (j : O) (u : j < i) : PartK k (extBodiesK N k hkN).r (extBodiesK N k hkN).R
        (pair (algsK k).b P (aboveK k i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨c, hc, y, hy, rfl⟩
      exact ⟨_, ⟨c, hc, y, u.le.trans hy, rfl⟩, (extBodiesK N k hkN).refl x _⟩
    refine (extBodiesK N k hkN).join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

/-- **Step B1 (Uniform `.z` strength at all levels `k < N`):**
For every `N, k : ℕ` with `k < N`, `StrongExtK N k hkN (ΩN (k + 1)) .z` holds unconditionally in ZFC. -/
theorem strongExtK_zero {N k : ℕ} (hkN : k < N) :
    StrongExtK N k hkN (ΩN (k + 1)) .z := by
  intro q v G _ d
  have sub (i : O) (l : q ≤ i) : PartK k (extBodiesK N k hkN).r (extBodiesK N k hkN).R
      (pair (readScoped (zeroK k)) G (one .z)) i (v + ω ^ i) := by
    refine ⟨_, nodesK_extBodies hkN i ((extBodiesK N k hkN).weaken d l le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ => le_rfl⟩
  refine (extBodiesK N k hkN).join ⟨q, le_rfl, _, sub q le_rfl⟩ ?_
  intro a e qa _ z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_gen hkN e c (omegaN_pos (k + 1)) v hz
  have ya : y + 1 < a := plus e (oldHull_gen hkN e hy fy) (big e)
  exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

end StepB1_ExtBodiesAndZero

/-! ### Section 8 (Step B2): Uniform Multi-Stage Tower (`stageK`, `MultiStrongK`), Top-Level Step B, and `N = 1` Closure -/

section StepB2_MultiStageAndTopLevel

/-- Iterated `(algsK (k + 1)).i` folding of a list of level-`(k + 1)` trees onto a target tree `t`. -/
def evalFold (k : ℕ) : List (Tree (sig (k + 1))) → Tree (sig (k + 1)) → Tree (sig (k + 1))
  | [], t => t
  | d :: ds, t => evalFold k ds ((algsK (k + 1)).i d t)

/-- Evaluation of a level-`(k + 1)` tree `t` through an arbitrary finite stack `ds` of
`(algsK (k + 1)).i` stages followed by `readScoped (zeroK k) c · u x`. -/
def evalStage (k : ℕ) (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k))
    (t : Tree (sig (k + 1))) (x : Tree (sig k)) : Tree (sig k) :=
  readScoped (zeroK k) c (evalFold k ds t) u x

private theorem algsK_i_lim (k : ℕ) (d : Tree (sig k)) (f : ℕ → Tree (sig k)) :
    (algsK k).i d (.lim f) = .lim fun n => (algsK k).i d (f n) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_i_suc (k : ℕ) (d t : Tree (sig k)) :
    (algsK k).i d (.s t) = .lim (dy (fun u => (algsK k).i u t) d) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_i_ask (k : ℕ) (d : Tree (sig k)) (j : Fin (sig k).length)
    (f : (sig k).get j → Tree (sig k)) :
    (algsK k).i d (.ask j f) = .ask j fun z => (algsK k).i d (f z) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

theorem evalFold_lim (k : ℕ) (ds : List (Tree (sig (k + 1)))) (f : ℕ → Tree (sig (k + 1))) :
    evalFold k ds (.lim f) = .lim fun n => evalFold k ds (f n) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [evalFold, algsK_i_lim]
    exact ih _

theorem evalFold_ask (k : ℕ) (ds : List (Tree (sig (k + 1)))) (j : Fin (sig (k + 1)).length)
    (f : (sig (k + 1)).get j → Tree (sig (k + 1))) :
    evalFold k ds (.ask j f) = .ask j fun z => evalFold k ds (f z) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [evalFold, algsK_i_ask]
    exact ih _

theorem evalStage_lim (k : ℕ) (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k))
    (f : ℕ → Tree (sig (k + 1))) (x : Tree (sig k)) :
    evalStage k ds c u (.lim f) x = .lim fun n => evalStage k ds c u (f n) x := by
  simp only [evalStage, evalFold_lim, readScoped]

theorem evalStage_ask_old (k : ℕ) (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k))
    (j : Fin (sig k).length) (f : (sig (k + 1)).get (oldSlot j) → Tree (sig (k + 1)))
    (x : Tree (sig k)) :
    evalStage k ds c u (.ask (oldSlot j) f) x =
      .ask j fun z => evalStage k ds c u (f (cast (oldSlot_get j).symm z)) x := by
  simp only [evalStage, evalFold_ask]
  rw [DotConeOwnerComposition.readScoped.eq_def]
  dsimp only
  rw [ownerEnv_oldSlot]
  rfl

theorem evalStage_ask_new (k : ℕ) (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k))
    (f : (sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1))) (x : Tree (sig k)) :
    evalStage k ds c u (.ask (newSlot (sig k)) f) x =
      evalStage k ds c u (f (cast (newSlot_get (sig k)).symm x)) x := by
  simp only [evalStage, evalFold_ask]
  rw [DotConeOwnerComposition.readScoped.eq_def]
  dsimp only
  rw [ownerEnv_newSlot]
  rfl

/-- Universal stage comparison relation on `Tree (sig (k + 1))` at `x : Tree (sig k)`:
pointwise `evalM k` monotonicity under every finite `(algsK (k + 1)).i` stack `ds`,
every extensive body `c`, and every increasing `u`. -/
def stageRel (k : ℕ) : RelK k (Tree (sig (k + 1))) :=
  fun x t₁ t₂ =>
    ∀ (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (q : O),
      q ≤ evalM k x → ExtC k q c → ∀ (u : U (sig k)), IncK k q u →
        evalM k (evalStage k ds c u t₁ x) ≤ evalM k (evalStage k ds c u t₂ x)

/-- Stage 0 test on `Tree (sig (k + 1))`: `LiftK` of `extBodiesK N k` along `readScoped (zeroK k)`. -/
def stage0 (N k : ℕ) (hkN : k < N) : TestK N k (Tree (sig (k + 1))) where
  r := stageRel k
  refl := fun _ _ _ _ _ _ _ _ _ => le_rfl
  R := LiftK N k (extBodiesK N k hkN) (readScoped (zeroK k))
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : PartK k (stageRel k) (LiftK N k (extBodiesK N k hkN) (readScoped (zeroK k))) P b w)
        {c} (bc : b ≤ c) (qc : q ≤ c) :
        PartK k (extBodiesK N k hkN).r (extBodiesK N k hkN).R (pair (readScoped (zeroK k)) G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' := (extBodiesK N k hkN).weaken d qc le_rfl
      refine ⟨_, l bc d', ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      refine ⟨_, ⟨g, hg, u, hu, rfl⟩, fun q' hq' f hf => ?_⟩
      have hmax : max c q' ≤ evalM k x := max_le hx hq'
      have hExt : ExtC k (max c q') g := extC_mono (d'.1 g hg) (le_max_left c q')
      have hInc : IncK k (max c q') f := fun w hw => hf w ((le_max_right c q').trans hw)
      exact hle [] g (max c q') hmax hExt f hInc
    obtain ⟨b, bp, u, h⟩ := first
    refine (extBodiesK N k hkN).join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt w hw c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hw.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen hkN e c ht v hw
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Uniform `m`-th stage test on `Tree (sig (k + 1))` at level `k < N`:
`stageK 0 = stage0`, `stageK (m + 1) = promoteK (stageK m) (algsK (k + 1)).i`. -/
def stageK (N k : ℕ) (hkN : k < N) : ℕ → {A : TestK N k (Tree (sig (k + 1))) // A.r = stageRel k}
  | 0 => ⟨stage0 N k hkN, rfl⟩
  | m + 1 => ⟨promoteK N k hkN (stageK N k hkN m).1 (algsK (k + 1)).i
      (stageRel k) (fun _ _ _ _ _ _ _ _ _ => le_rfl)
      (fun {x v w} h d => by
        rw [(stageK N k hkN m).2]
        intro ds c q hq hExt u hu
        exact h (d :: ds) c q hq hExt u hu), rfl⟩

abbrev stageT (N k : ℕ) (hkN : k < N) (m : ℕ) : TestK N k (Tree (sig (k + 1))) :=
  (stageK N k hkN m).1

theorem stageT_r (N k : ℕ) (hkN : k < N) (m : ℕ) : (stageT N k hkN m).r = stageRel k :=
  (stageK N k hkN m).2

/-- Multi-stage strength at level `k < N`: `T` is strong at every finite `(algsK (k + 1)).i` stage. -/
def MultiStrongK (N k : ℕ) (hkN : k < N) (α : O) (T : Tree (sig (k + 1))) : Prop :=
  ∀ m : ℕ, (stageT N k hkN m).R 0 α (one T)

theorem strongExtK_of_multiStrongK {N k : ℕ} {hkN : k < N} {α : O} {T : Tree (sig (k + 1))}
    (h : MultiStrongK N k hkN α T) : StrongExtK N k hkN α T :=
  h 0

/-- Cofinal join along `evalStage` at every stage `m : ℕ` and every level `k < N`:
allows `.ask` infimum witnesses to be chosen at the `groundK` level where `ds, c, u, x` are all fixed. -/
theorem stageT_cofinal_join {N k : ℕ} (hkN : k < N) :
    ∀ (m : ℕ) {p W : O} {Q : Fam (Tree (sig (k + 1)))} {w : ℕ → O} {H : ℕ → Fam (Tree (sig (k + 1)))},
      (∀ n, (stageT N k hkN m).R p (w n) (H n)) →
      (∀ a, E a → p < a → a < ΩN (k + 1) → ∀ z < W, GenHull [baseN N] (fsN N k) a z → ∃ n, z < w n) →
      (∀ (x : Tree (sig k)) (ds : List (Tree (sig (k + 1)))), ds.length = m →
        ∀ (c : C (sig k)) (q : O), p ≤ q → q ≤ evalM k x → ExtC k q c →
        ∀ (u : U (sig k)), IncK k q u → ∀ (v : Tree (sig (k + 1))), Q v →
        ∀ n : ℕ, ∃ h, H n h ∧ evalM k (evalStage k ds c u h x) ≤ evalM k (evalStage k ds c u v x)) →
      (stageT N k hkN m).R p W Q
  | 0, p, W, Q, w, H, hH, hcof, hsel => by
    intro q v G pq dG
    constructor
    · rintro _ ⟨c, hc, T, _, rfl⟩
      exact extC_readScoped (dG.1 c hc) T
    · intro q' v' G' qq' dG'
      have sub (n : ℕ) : PartK k (groundK N k).r (groundK N k).R
          (pair (fun g b => b g) G' (pair (readScoped (zeroK k)) G Q))
          q' (bill v' (bill v (w n))) := by
        refine ⟨_, (hH n pq dG).2 qq' dG', ?_⟩
        rintro x hx _ ⟨g, hg, _, ⟨c, hc, T, hT, rfl⟩, rfl⟩
        have hExt : ExtC k q' c := extC_mono (dG.1 c hc) qq'
        have hInc : IncK k q' g := incK_of_baseK dG' hg
        obtain ⟨h, hh, hle⟩ := hsel x [] rfl c q' (pq.trans qq') hx hExt g hInc T hT n
        exact ⟨_, ⟨g, hg, readScoped (zeroK k) c h, ⟨c, hc, h, hh, rfl⟩, rfl⟩, hle⟩
      refine (groundK N k).join ⟨q', le_rfl, _, sub 0⟩ ?_
      intro a e qa' ha_lt z hz cz
      rcases eq_zero_or_pos W with rfl | hWpos
      · have h0 : bill v 0 ≤ bill v (w 0) :=
          add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := w 0)))
        have h1 : bill v' (bill v 0) ≤ bill v' (bill v (w 0)) :=
          add_le_add le_rfl (opow_le_opow_right omega0_pos h0)
        exact ⟨q', qa', _, hz.trans_le h1, sub 0⟩
      · have hbvpos : 0 < bill v W := (opow_pos W omega0_pos).trans_le le_add_self
        obtain ⟨y₁, hy₁, cy₁, m₁⟩ := interpolate_gen hkN e cz hbvpos v' hz
        obtain ⟨y₂, hy₂, cy₂, m₂⟩ := interpolate_gen hkN e cy₁ hWpos v hy₁
        obtain ⟨n, hn⟩ := hcof a e ((pq.trans qq').trans_lt qa') ha_lt y₂ hy₂ cy₂
        have hle1 : y₂ + 1 ≤ w n := Order.add_one_le_of_lt hn
        have hle2 : y₁ + 1 ≤ bill v (w n) :=
          Order.add_one_le_of_lt (m₂.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hle1)))
        exact ⟨q', qa', _, m₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hle2)), sub n⟩
  | m + 1, p, W, Q, w, H, hH, hcof, hsel => by
    intro q v G pq dG
    refine stageT_cofinal_join hkN m (w := fun n => bill v (w n))
      (H := fun n => pair (algsK (k + 1)).i G (H n))
      (fun n => hH n pq dG) ?_ ?_
    · intro a e qa ha_lt z hz cz
      rcases eq_zero_or_pos W with rfl | hWpos
      · exact ⟨0, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := w 0))))⟩
      · obtain ⟨y, hy, cy, m₁⟩ := interpolate_gen hkN e cz hWpos v hz
        obtain ⟨n, hn⟩ := hcof a e (pq.trans_lt qa) ha_lt y hy cy
        exact ⟨n, m₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hn)))⟩
    · rintro x ds hlen c q' hqq' hx hExt u hu _ ⟨d, hd, T, hT, rfl⟩ n
      obtain ⟨h, hh, hle⟩ := hsel x (d :: ds) (by simp [hlen]) c q' (pq.trans hqq') hx hExt u hu T hT n
      exact ⟨(algsK (k + 1)).i d h, ⟨d, hd, h, hh, rfl⟩, hle⟩

/-- `evalStage`-strict progress of `.s t` over `t` for every `ds, c, u, x`. -/
theorem evalM_evalStage_lt_succ {k : ℕ} (ds : List (Tree (sig (k + 1))))
    {c : C (sig k)} {q : O} {x : Tree (sig k)} (hx : q ≤ evalM k x) (hc : ExtC k q c)
    {u : U (sig k)} (hu : IncK k q u) (t : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u t x) < evalM k (evalStage k ds c u (.s t) x) := by
  induction ds generalizing c t with
  | nil =>
    change evalM k (readScoped (zeroK k) c t u x) < evalM k (readScoped (zeroK k) c (.s t) u x)
    have h1 : ExtC k q (readScoped (zeroK k) c t) := extC_readScoped hc t
    have hstep : evalM k (readScoped (zeroK k) c t u x) + 1 ≤
        evalM k (readScoped (zeroK k) (readScoped (zeroK k) c t) t u x) := by
      -- Prove via floor-`q` version of `evalM_readScoped_ge`
      have hge : ∀ (T : Tree (sig (k + 1))) {c' : C (sig k)}, ExtC k q c' →
          evalM k (c' u x) + 1 ≤ evalM k (readScoped (zeroK k) c' T u x) := by
        intro T
        induction T with
        | z =>
          intro c' hc'
          exact evalM_algsK_b_ge_ext hc' le_rfl x hu hx
        | s T ihT =>
          intro c' hc'
          have hinc1 : ExtC k q (readScoped (zeroK k) c' T) := extC_readScoped hc' T
          have hs : evalM k (c' u x) + 1 ≤
              evalM k (readScoped (zeroK k) (readScoped (zeroK k) c' T) T u x) :=
            (ihT hc').trans ((lt_add_one _).le.trans (ihT hinc1))
          have hdy : dy (fun d => readScoped (zeroK k) d T) c' 1 =
              readScoped (zeroK k) (readScoped (zeroK k) c' T) T := rfl
          rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
          rw [evalM_lim_tree]
          exact hs.trans (hdy ▸ Ordinal.le_iSup
            (fun n => evalM k (dy (fun d => readScoped (zeroK k) d T) c' (n + 1) u x)) 0)
        | lim f ihf =>
          intro c' hc'
          rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
          rw [evalM_lim_tree]
          exact (ihf 1 hc').trans
            (Ordinal.le_iSup (fun n => evalM k (readScoped (zeroK k) c' (f (n + 1)) u x)) 0)
        | ask i f ihf =>
          intro c' hc'
          rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
          by_cases hi : i.val < (sig k).length
          · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
            rw [ownerEnv_oldSlot]
            cases k with
            | zero => exact absurd j.isLt (by simp [sig])
            | succ k' =>
              rw [evalM_ask_tree]
              have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
              haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
                nonempty_above_evalM j.val 0 h0
              have hinf : evalM (k' + 1) (c' u x) + 1 ≤
                  ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                    evalM (k' + 1) (readScoped (zeroK (k' + 1)) c' (f (cast (oldSlot_get j).symm (treeToSlot j y.val))) u x) :=
                le_ciInf fun y => ihf _ hc'
              exact hinf.trans (Ordinal.le_iSup
                (fun β : Set.Iio (ΩN (j.val + 1)) =>
                  ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                    evalM (k' + 1) (readScoped (zeroK (k' + 1)) c' (f (cast (oldSlot_get j).symm (treeToSlot j y.val))) u x))
                ⟨0, h0⟩)
          · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
            subst heq
            rw [ownerEnv_newSlot]
            exact ihf _ hc'
      exact hge t h1
    have hdy : dy (fun d => readScoped (zeroK k) d t) c 1 =
        readScoped (zeroK k) (readScoped (zeroK k) c t) t := rfl
    change evalM k (readScoped (zeroK k) c t u x) <
      evalM k (.lim (fun n => dy (fun d => readScoped (zeroK k) d t) c n u x))
    rw [evalM_lim_tree]
    exact (lt_add_one _).trans_le (hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM k (dy (fun d => readScoped (zeroK k) d t) c (n + 1) u x)) 0))
  | cons d ds ih =>
    -- `evalStage k (d :: ds) c u (.s t) x = .lim fun n => evalStage k ds c u (dy (fun a => (algsK (k + 1)).i a t) d n) x`
    have hlt_i : ∀ (d' t' : Tree (sig (k + 1))),
        evalM k (evalStage k ds c u d' x) < evalM k (evalStage k ds c u ((algsK (k + 1)).i d' t') x) := by
      -- Prove via `evalM_evalStage_nodeI_gt` and `foldReqI`
      intro d' t'
      have hnodeI : ∀ (t₀ d₀ : Tree (sig (k + 1))),
          evalM k (evalStage k ds c u d₀ x) < evalM k (evalStage k ds c u (nodeI d₀ t₀) x) := by
        intro t₀
        induction t₀ with
        | z => intro d₀; exact ih hc d₀
        | s t₀ iht =>
          intro d₀
          have h1 := iht d₀
          have h2 := iht (nodeI d₀ t₀)
          have hdy : dy (fun a => nodeI a t₀) d₀ 1 = nodeI (nodeI d₀ t₀) t₀ := rfl
          rw [nodeI, evalStage_lim, evalM_lim_tree]
          exact (h1.trans h2).trans_le (hdy ▸ Ordinal.le_iSup
            (fun n => evalM k (evalStage k ds c u (dy (fun a => nodeI a t₀) d₀ (n + 1)) x)) 0)
        | lim f ihf =>
          intro d₀
          rw [nodeI, evalStage_lim, evalM_lim_tree]
          exact (ihf 1 d₀).trans_le (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (nodeI d₀ (f (n + 1))) x)) 0)
        | ask i f ihf =>
          intro d₀
          rw [nodeI]
          by_cases hi : i.val < (sig k).length
          · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
            rw [evalStage_ask_old]
            cases k with
            | zero => exact absurd j.isLt (by simp [sig])
            | succ k' =>
              rw [evalM_ask_tree]
              have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
              haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
                nonempty_above_evalM j.val 0 h0
              have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u d₀ x) + 1 ≤
                  ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                    evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeI d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x) :=
                le_ciInf fun y => Order.add_one_le_of_lt (ihf _ d₀)
              exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
                (fun β : Set.Iio (ΩN (j.val + 1)) =>
                  ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                    evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeI d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x))
                ⟨0, h0⟩))
          · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
            subst heq
            rw [evalStage_ask_new]
            exact ihf _ d₀
      have hfoldReqI : ∀ (r : Fin (sig (k + 1)).length)
          (H : (sig (k + 1)).get r → Tree (sig (k + 1)) → Tree (sig (k + 1)))
          (_hH : ∀ z d₀, evalM k (evalStage k ds c u d₀ x) < evalM k (evalStage k ds c u (H z d₀) x))
          (t₀ d₀ : Tree (sig (k + 1))),
          evalM k (evalStage k ds c u d₀ x) < evalM k (evalStage k ds c u (foldReqI r H d₀ t₀) x) := by
        intro r H hH t₀
        induction t₀ with
        | z =>
          intro d₀
          rw [foldReqI]
          by_cases hr : r.val < (sig k).length
          · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, r = oldSlot j := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
            rw [evalStage_ask_old]
            cases k with
            | zero => exact absurd j.isLt (by simp [sig])
            | succ k' =>
              rw [evalM_ask_tree]
              have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
              haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
                nonempty_above_evalM j.val 0 h0
              have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u d₀ x) + 1 ≤
                  ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                    evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j y.val)) d₀) x) :=
                le_ciInf fun y => Order.add_one_le_of_lt (hH _ d₀)
              exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
                (fun β : Set.Iio (ΩN (j.val + 1)) =>
                  ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                    evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j y.val)) d₀) x))
                ⟨0, h0⟩))
          · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
            subst heq
            rw [evalStage_ask_new]
            exact hH _ d₀
        | s t₀ iht =>
          intro d₀
          have h1 := iht d₀
          have h2 := iht (foldReqI r H d₀ t₀)
          have hdy : dy (fun a => foldReqI r H a t₀) d₀ 1 = foldReqI r H (foldReqI r H d₀ t₀) t₀ := rfl
          rw [foldReqI, evalStage_lim, evalM_lim_tree]
          exact (h1.trans h2).trans_le (hdy ▸ Ordinal.le_iSup
            (fun n => evalM k (evalStage k ds c u (dy (fun a => foldReqI r H a t₀) d₀ (n + 1)) x)) 0)
        | lim f ihf =>
          intro d₀
          rw [foldReqI, evalStage_lim, evalM_lim_tree]
          exact (ihf 1 d₀).trans_le (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (foldReqI r H d₀ (f (n + 1))) x)) 0)
        | ask i f ihf =>
          intro d₀
          rw [foldReqI]
          by_cases hi : i.val < (sig k).length
          · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
            rw [evalStage_ask_old]
            cases k with
            | zero => exact absurd j.isLt (by simp [sig])
            | succ k' =>
              rw [evalM_ask_tree]
              have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
              haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
                nonempty_above_evalM j.val 0 h0
              have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u d₀ x) + 1 ≤
                  ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                    evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqI r H d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x) :=
                le_ciInf fun y => Order.add_one_le_of_lt (ihf _ d₀)
              exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
                (fun β : Set.Iio (ΩN (j.val + 1)) =>
                  ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                    evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqI r H d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x))
                ⟨0, h0⟩))
          · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
            subst heq
            rw [evalStage_ask_new]
            exact ihf _ d₀
      have hready : ∀ {G : Config (sig (k + 1))} (R : Ready G) (r : Fin (sig (k + 1)).length)
          (t₀ d₀ : Tree (sig (k + 1))),
          evalM k (evalStage k ds c u d₀ x) < evalM k (evalStage k ds c u ((R.alg r).i d₀ t₀) x) := by
        intro G R r
        induction hrv : r.val using Nat.strong_induction_on generalizing r with
        | h m ihm =>
          intro t₀ d₀
          rw [Ready.alg]; simp only [reqAlgs]
          refine hfoldReqI r _ (fun z d₁ => ?_) t₀ d₀
          split
          · exact hnodeI (R.liftReply r z) d₁
          · rename_i j hj
            have hjlt : j < m := hrv ▸ R.wellTyped r j hj
            exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) d₁
      unfold algsK boundedAlgs
      split
      · exact hnodeI t' d'
      · exact hready (canonEnv (k + 1)).R _ t' d'
    have hstep := hlt_i ((algsK (k + 1)).i d t) t
    have hdy : dy (fun a => (algsK (k + 1)).i a t) d 1 = (algsK (k + 1)).i ((algsK (k + 1)).i d t) t := rfl
    change evalM k (evalStage k ds c u ((algsK (k + 1)).i d t) x) <
      evalM k (evalStage k ds c u ((algsK (k + 1)).i d (.s t)) x)
    rw [algsK_i_suc, evalStage_lim, evalM_lim_tree]
    exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
      (fun n => evalM k (evalStage k ds c u (dy (fun a => (algsK (k + 1)).i a t) d (n + 1)) x)) 0)

/-- Inner algebra at level `k + 1` invoked by `(algsK (k + 1)).i` on `.z`. -/
def innerAlgK (k : ℕ) : Algs (sig (k + 1)) :=
  boundedAlgs (canonEnv (k + 1)).R (canonEnv k).o ((canonEnv k).h.mono (by rw [sig_length, sig_length]; omega))

theorem evalStage_algsK_i_zero (k : ℕ) (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k))
    (d : Tree (sig (k + 1))) (x : Tree (sig k)) :
    evalStage k ds c u ((algsK (k + 1)).i d .z) x =
      evalStage k ds c u ((innerAlgK k).i d (weaken x)) x := by
  have hi : (algsK (k + 1)).i d .z =
      .ask (newSlot (sig k)) fun z => (innerAlgK k).i d ((canonEnv (k + 1)).R.liftReply (newSlot (sig k)) z) := by
    change ((canonEnv (k + 1)).R.alg (newSlot (sig k))).i d .z = _
    rw [Ready.alg]
    simp only [reqAlgs, foldReqI]
    congr 1
    funext z
    have hform : (canonEnv (k + 1)).G.form (newSlot (sig k)) = (canonEnv k).o :=
      Config.form_new (canonEnv k).G (canonEnv k).o _
    simp only [innerAlgK, boundedAlgs]
    split
    · rename_i h1
      split
      · rfl
      · rename_i j _ _ h2 _
        rw [hform] at h1
        cases h1.symm.trans h2
    · rename_i j1 h1
      split
      · rename_i h2 _
        rw [hform] at h1
        cases h1.symm.trans h2
      · rename_i j2 _ _ h2 _
        rw [hform] at h1
        cases Option.some.inj (h1.symm.trans h2)
        rfl
  rw [hi, evalStage_ask_new]
  have hlift : (canonEnv (k + 1)).R.liftReply (newSlot (sig k)) (cast (newSlot_get (sig k)).symm x) = weaken x := by
    change (if h : (newSlot (sig k)).val < (sig k).length then _ else weaken (cast (castSlotNew _ h) _)) = _
    have hnot : ¬ (newSlot (sig k)).val < (sig k).length := by simp [newSlot]
    rw [dif_neg hnot]
    congr 1
    apply eq_of_heq
    exact (cast_heq _ _).trans (cast_heq _ _)
  rw [hlift]

theorem evalM_evalStage_succ_le_boundedAlgs_i {k : ℕ} (ds : List (Tree (sig (k + 1))))
    {c : C (sig k)} {q : O} {x : Tree (sig k)} (hx : q ≤ evalM k x) (hc : ExtC k q c)
    {u : U (sig k)} (hu : IncK k q u) (o : DotConeForest.Form) (ho : Bounded (sig (k + 1)).length o)
    (d : Tree (sig (k + 1))) (t : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u (.s d) x) ≤
      evalM k (evalStage k ds c u ((boundedAlgs (canonEnv (k + 1)).R o ho).i d t) x) := by
  have hgt_nodeI : ∀ (t₀ d₀ : Tree (sig (k + 1))),
      evalM k (evalStage k ds c u d₀ x) < evalM k (evalStage k ds c u (nodeI d₀ t₀) x) := by
    intro t₀
    induction t₀ with
    | z => intro d₀; exact evalM_evalStage_lt_succ ds hx hc hu d₀
    | s t₀ iht =>
      intro d₀
      have hdy : dy (fun a => nodeI a t₀) d₀ 1 = nodeI (nodeI d₀ t₀) t₀ := rfl
      rw [nodeI, evalStage_lim, evalM_lim_tree]
      exact ((iht d₀).trans (iht (nodeI d₀ t₀))).trans_le (hdy ▸ Ordinal.le_iSup
        (fun n => evalM k (evalStage k ds c u (dy (fun a => nodeI a t₀) d₀ (n + 1)) x)) 0)
    | lim f ihf =>
      intro d₀
      rw [nodeI, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 d₀).trans_le (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (nodeI d₀ (f (n + 1))) x)) 0)
    | ask i f ihf =>
      intro d₀
      rw [nodeI]
      by_cases hi : i.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u d₀ x) + 1 ≤
              ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeI d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x) :=
            le_ciInf fun y => Order.add_one_le_of_lt (ihf _ d₀)
          exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeI d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x))
            ⟨0, h0⟩))
      · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
        subst heq
        rw [evalStage_ask_new]
        exact ihf _ d₀
  have hle_nodeI : ∀ (t₀ d₀ : Tree (sig (k + 1))),
      evalM k (evalStage k ds c u (.s d₀) x) ≤ evalM k (evalStage k ds c u (nodeI d₀ t₀) x) := by
    intro t₀
    induction t₀ with
    | z => intro d₀; exact le_rfl
    | s t₀ iht =>
      intro d₀
      have h1 := iht d₀
      have h2 := hgt_nodeI t₀ (nodeI d₀ t₀)
      have hdy : dy (fun a => nodeI a t₀) d₀ 1 = nodeI (nodeI d₀ t₀) t₀ := rfl
      rw [nodeI, evalStage_lim, evalM_lim_tree]
      exact (h1.trans h2.le).trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM k (evalStage k ds c u (dy (fun a => nodeI a t₀) d₀ (n + 1)) x)) 0)
    | lim f ihf =>
      intro d₀
      rw [nodeI, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 d₀).trans (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (nodeI d₀ (f (n + 1))) x)) 0)
    | ask i f ihf =>
      intro d₀
      rw [nodeI]
      by_cases hi : i.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (.s d₀) x) ≤
              ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeI d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x) :=
            le_ciInf fun y => ihf _ d₀
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeI d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x))
            ⟨0, h0⟩)
      · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
        subst heq
        rw [evalStage_ask_new]
        exact ihf _ d₀
  have hle_foldReqI : ∀ (r : Fin (sig (k + 1)).length)
      (H : (sig (k + 1)).get r → Tree (sig (k + 1)) → Tree (sig (k + 1)))
      (_hH_gt : ∀ z d₀, evalM k (evalStage k ds c u d₀ x) < evalM k (evalStage k ds c u (H z d₀) x))
      (_hH_le : ∀ z d₀, evalM k (evalStage k ds c u (.s d₀) x) ≤ evalM k (evalStage k ds c u (H z d₀) x))
      (t₀ d₀ : Tree (sig (k + 1))),
      evalM k (evalStage k ds c u (.s d₀) x) ≤ evalM k (evalStage k ds c u (foldReqI r H d₀ t₀) x) := by
    intro r H hH_gt hH_le t₀
    have hgt_fold : ∀ (t₁ d₁ : Tree (sig (k + 1))),
        evalM k (evalStage k ds c u d₁ x) < evalM k (evalStage k ds c u (foldReqI r H d₁ t₁) x) := by
      intro t₁
      induction t₁ with
      | z =>
        intro d₁; rw [foldReqI]
        by_cases hr : r.val < (sig k).length
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, r = oldSlot j := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
          rw [evalStage_ask_old]
          cases k with
          | zero => exact absurd j.isLt (by simp [sig])
          | succ k' =>
            rw [evalM_ask_tree]
            have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
            haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
              nonempty_above_evalM j.val 0 h0
            have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u d₁ x) + 1 ≤
                ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j y.val)) d₁) x) :=
              le_ciInf fun y => Order.add_one_le_of_lt (hH_gt _ d₁)
            exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
              (fun β : Set.Iio (ΩN (j.val + 1)) =>
                ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j y.val)) d₁) x))
              ⟨0, h0⟩))
        · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
          subst heq; rw [evalStage_ask_new]; exact hH_gt _ d₁
      | s t₁ iht =>
        intro d₁
        have hdy : dy (fun a => foldReqI r H a t₁) d₁ 1 = foldReqI r H (foldReqI r H d₁ t₁) t₁ := rfl
        rw [foldReqI, evalStage_lim, evalM_lim_tree]
        exact ((iht d₁).trans (iht (foldReqI r H d₁ t₁))).trans_le (hdy ▸ Ordinal.le_iSup
          (fun n => evalM k (evalStage k ds c u (dy (fun a => foldReqI r H a t₁) d₁ (n + 1)) x)) 0)
      | lim f ihf =>
        intro d₁
        rw [foldReqI, evalStage_lim, evalM_lim_tree]
        exact (ihf 1 d₁).trans_le (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (foldReqI r H d₁ (f (n + 1))) x)) 0)
      | ask i f ihf =>
        intro d₁; rw [foldReqI]
        by_cases hi : i.val < (sig k).length
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          rw [evalStage_ask_old]
          cases k with
          | zero => exact absurd j.isLt (by simp [sig])
          | succ k' =>
            rw [evalM_ask_tree]
            have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
            haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
              nonempty_above_evalM j.val 0 h0
            have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u d₁ x) + 1 ≤
                ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqI r H d₁ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x) :=
              le_ciInf fun y => Order.add_one_le_of_lt (ihf _ d₁)
            exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
              (fun β : Set.Iio (ΩN (j.val + 1)) =>
                ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqI r H d₁ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x))
              ⟨0, h0⟩))
        · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
          subst heq; rw [evalStage_ask_new]; exact ihf _ d₁
    induction t₀ with
    | z =>
      intro d₀; rw [foldReqI]
      by_cases hr : r.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, r = oldSlot j := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (.s d₀) x) ≤
              ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j y.val)) d₀) x) :=
            le_ciInf fun y => hH_le _ d₀
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j y.val)) d₀) x))
            ⟨0, h0⟩)
      · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
        subst heq; rw [evalStage_ask_new]; exact hH_le _ d₀
    | s t₀ iht =>
      intro d₀
      have h1 := iht d₀
      have h2 := hgt_fold t₀ (foldReqI r H d₀ t₀)
      have hdy : dy (fun a => foldReqI r H a t₀) d₀ 1 = foldReqI r H (foldReqI r H d₀ t₀) t₀ := rfl
      rw [foldReqI, evalStage_lim, evalM_lim_tree]
      exact (h1.trans h2.le).trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM k (evalStage k ds c u (dy (fun a => foldReqI r H a t₀) d₀ (n + 1)) x)) 0)
    | lim f ihf =>
      intro d₀
      rw [foldReqI, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 d₀).trans (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (foldReqI r H d₀ (f (n + 1))) x)) 0)
    | ask i f ihf =>
      intro d₀; rw [foldReqI]
      by_cases hi : i.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (.s d₀) x) ≤
              ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqI r H d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x) :=
            le_ciInf fun y => ihf _ d₀
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqI r H d₀ (f (cast (oldSlot_get j).symm (treeToSlot j y.val)))) x))
            ⟨0, h0⟩)
      · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
        subst heq; rw [evalStage_ask_new]; exact ihf _ d₀
  have hle_ready : ∀ {G : Config (sig (k + 1))} (R : Ready G) (r : Fin (sig (k + 1)).length)
      (t₀ d₀ : Tree (sig (k + 1))),
      evalM k (evalStage k ds c u (.s d₀) x) ≤ evalM k (evalStage k ds c u ((R.alg r).i d₀ t₀) x) := by
    intro G R r
    induction hrv : r.val using Nat.strong_induction_on generalizing r with
    | h m ihm =>
      intro t₀ d₀
      rw [Ready.alg]; simp only [reqAlgs]
      refine hle_foldReqI r _ (fun z d₁ => ?_) (fun z d₁ => ?_) t₀ d₀
      · split
        · exact hgt_nodeI (R.liftReply r z) d₁
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact (evalM_evalStage_lt_succ ds hx hc hu d₁).trans_le
            (ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) d₁)
      · split
        · exact hle_nodeI (R.liftReply r z) d₁
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) d₁
  unfold boundedAlgs
  split
  · exact hle_nodeI t d
  · exact hle_ready (canonEnv (k + 1)).R _ t d

theorem evalM_evalStage_succ_le_innerAlgK_i {k : ℕ} (ds : List (Tree (sig (k + 1))))
    {c : C (sig k)} {q : O} {x : Tree (sig k)} (hx : q ≤ evalM k x) (hc : ExtC k q c)
    {u : U (sig k)} (hu : IncK k q u) (d : Tree (sig (k + 1))) (t : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u (.s d) x) ≤ evalM k (evalStage k ds c u ((innerAlgK k).i d t) x) :=
  evalM_evalStage_succ_le_boundedAlgs_i ds hx hc hu (canonEnv k).o
    ((canonEnv k).h.mono (by rw [sig_length, sig_length]; omega)) d t

theorem evalM_evalStage_succ_le_algsK_i {k : ℕ} (ds : List (Tree (sig (k + 1))))
    {c : C (sig k)} {q : O} {x : Tree (sig k)} (hx : q ≤ evalM k x) (hc : ExtC k q c)
    {u : U (sig k)} (hu : IncK k q u) (d : Tree (sig (k + 1))) (t : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u (.s d) x) ≤ evalM k (evalStage k ds c u ((algsK (k + 1)).i d t) x) :=
  evalM_evalStage_succ_le_boundedAlgs_i ds hx hc hu (canonEnv (k + 1)).o (canonEnv (k + 1)).h d t

private theorem innerAlgK_i_lim (k : ℕ) (d : Tree (sig (k + 1))) (f : ℕ → Tree (sig (k + 1))) :
    (innerAlgK k).i d (.lim f) = .lim fun n => (innerAlgK k).i d (f n) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_i_suc (k : ℕ) (d t : Tree (sig (k + 1))) :
    (innerAlgK k).i d (.s t) = .lim (dy (fun u => (innerAlgK k).i u t) d) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_i_ask (k : ℕ) (d : Tree (sig (k + 1))) (j : Fin (sig (k + 1)).length)
    (f : (sig (k + 1)).get j → Tree (sig (k + 1))) :
    (innerAlgK k).i d (.ask j f) = .ask j fun z => (innerAlgK k).i d (f z) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

/-- Uniform transfinite iteration of `fun d y => (innerAlgK k).i d (weaken y)` at every stage `m : ℕ`
and every level `k < N`. -/
theorem nodesK_stageT {N k : ℕ} (hkN : k < N) (m : ℕ) (i : O) {p t : O}
    {P : Fam (Tree (sig (k + 1)))} (d : (stageT N k hkN m).R p t P) :
    (stageT N k hkN m).R p (t + ω ^ i)
      (pair (fun a (y : Tree (sig k)) => (innerAlgK k).i a (weaken y)) P (aboveK k i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]
    have hr : (stageT N k hkN m).R p (t + 1) (fun v => ∃ a, P a ∧ v = .s a) := by
      cases m with
      | zero =>
        exact riseK (extBodiesK N k hkN) (readScoped (zeroK k)) Tree.s
          (fun x c b n q' hq' u hu => by
            rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
            rw [evalM_lim_tree]
            exact Ordinal.le_iSup (fun j => evalM k (dy (fun e => readScoped (zeroK k) e b) c (j + 1) u x)) n)
          d
      | succ m =>
        exact riseK (stageT N k hkN m) (algsK (k + 1)).i Tree.s
          (fun x a b n => by
            rw [stageT_r]
            intro ds c q' hq' hc u hu
            rw [algsK_i_suc, evalStage_lim, evalM_lim_tree]
            exact Ordinal.le_iSup
              (fun j => evalM k (evalStage k ds c u (dy (fun e => (algsK (k + 1)).i e b) a (j + 1)) x)) n)
          d
    apply (stageT N k hkN m).project hr
    rintro x _ _ ⟨a, ha, y, _, rfl⟩
    refine ⟨.s a, ⟨a, ha, rfl⟩, ?_⟩
    rw [stageT_r]
    intro ds c q' hq' hc u hu
    exact evalM_evalStage_succ_le_innerAlgK_i ds hq' hc hu a (weaken y)
  | add_one i ih =>
    rw [opow_add_one]
    have aux (j : ℕ) : ∃ H, (stageT N k hkN m).R p (t + ω ^ i * (j : O)) H ∧
        ∀ a, P a → ∀ y, aboveK k i y →
          H ((fun e => (innerAlgK k).i e (weaken y))^[j] a) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨P, d, fun _ ha _ _ => ha⟩
      | succ j ihj =>
        obtain ⟨H, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, ih rH, fun a ha y hy => ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨_, hH a ha y hy, y, hy, rfl⟩
    let w : ℕ → O := fun n => t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O)
    let H : ℕ → Fam (Tree (sig (k + 1))) := fun n => (aux (2 ^ (n + 1))).choose
    have hH : ∀ n, (stageT N k hkN m).R p (w n) (H n) := fun n => (aux (2 ^ (n + 1))).choose_spec.1
    have hHmem : ∀ n a, P a → ∀ y, aboveK k i y →
        H n (dy (fun e => (innerAlgK k).i e (weaken y)) a (n + 1)) :=
      fun n a ha y hy => (aux (2 ^ (n + 1))).choose_spec.2 a ha y hy
    refine stageT_cofinal_join hkN m hH ?_ ?_
    · intro a _ _ _ z hz _
      have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
      obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hz
      exact ⟨n, hn.trans (hnorm.strictMono
        (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))⟩
    · rintro x ds _ c q' _ _ _ u _ _ ⟨a, ha, y, hy, rfl⟩ n
      have hk : i < evalM k y := lt_of_lt_of_le (lt_add_one i) hy
      clear hy
      have hfind : ∃ v, aboveK k i v ∧
          evalM k (evalStage k ds c u (dy (fun e => (innerAlgK k).i e (weaken v)) a (n + 1)) x) ≤
            evalM k (evalStage k ds c u ((innerAlgK k).i a (weaken y)) x) := by
        induction y with
        | z =>
          rw [evalM_zero_tree] at hk
          exact False.elim ((not_lt_of_ge (zero_le (a := i))) hk)
        | s y =>
          rw [evalM_succ_tree] at hk
          refine ⟨y, Order.lt_add_one_iff.mp hk, ?_⟩
          change evalM k (evalStage k ds c u (dy (fun e => (innerAlgK k).i e (weaken y)) a (n + 1)) x) ≤
            evalM k (evalStage k ds c u ((innerAlgK k).i a (.s (weaken y))) x)
          rw [innerAlgK_i_suc, evalStage_lim, evalM_lim_tree]
          exact Ordinal.le_iSup
            (fun r => evalM k (evalStage k ds c u (dy (fun e => (innerAlgK k).i e (weaken y)) a (r + 1)) x)) n
        | lim f ihf =>
          rw [evalM_lim_tree] at hk
          obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hk
          obtain ⟨v, hv, hle⟩ := ihf (b + 1) hb
          refine ⟨v, hv, hle.trans ?_⟩
          change evalM k (evalStage k ds c u ((innerAlgK k).i a (weaken (f (b + 1)))) x) ≤
            evalM k (evalStage k ds c u ((innerAlgK k).i a (.lim fun r => weaken (f r))) x)
          rw [innerAlgK_i_lim, evalStage_lim, evalM_lim_tree]
          exact Ordinal.le_iSup
            (fun r => evalM k (evalStage k ds c u ((innerAlgK k).i a (weaken (f (r + 1)))) x)) b
        | ask j f ihf =>
          cases k with
          | zero => exact absurd j.isLt (by simp [sig])
          | succ k' =>
            rw [evalM_ask_tree] at hk
            obtain ⟨α, hα⟩ := Ordinal.lt_iSup_iff.mp hk
            haveI : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} :=
              nonempty_above_evalM j.val α.val α.2
            obtain ⟨y₀, hy₀⟩ := csInf_mem (Set.range_nonempty
              fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
                evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y.val)))) x))
            have hi_y₀ : i < evalM (k' + 1) (f (treeToSlot j y₀.val)) :=
              lt_of_lt_of_le hα (ciInf_le (OrderBot.bddBelow _) y₀)
            obtain ⟨v, hv, hle⟩ := ihf (treeToSlot j y₀.val) hi_y₀
            refine ⟨v, hv, hle.trans ?_⟩
            change evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y₀.val)))) x) ≤
              evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a
                (.ask (oldSlot j) fun z => weaken (f (cast (oldSlot_get j) z)))) x)
            rw [innerAlgK_i_ask, evalStage_ask_old, evalM_ask_tree]
            have hcast : ∀ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                cast (oldSlot_get j) (cast (oldSlot_get j).symm (treeToSlot j y.val)) = treeToSlot j y.val :=
              fun y => by simp
            have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y₀.val)))) x) =
                ⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y.val)))) x) := hy₀
            have hfun : (fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
                evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (cast (oldSlot_get j) (cast (oldSlot_get j).symm (treeToSlot j y.val)))))) x)) =
                (fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
                evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y.val)))) x)) := by
              funext y; rw [hcast y]
            have hstep : evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y₀.val)))) x) ≤
                ⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (cast (oldSlot_get j) (cast (oldSlot_get j).symm (treeToSlot j y.val)))))) x) := by
              rw [hfun, hinf]
            exact hstep.trans (Ordinal.le_iSup
              (fun β : Set.Iio (ΩN (j.val + 1)) =>
                ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (cast (oldSlot_get j) (cast (oldSlot_get j).symm (treeToSlot j y.val)))))) x)) α)
      obtain ⟨v, hv, hle⟩ := hfind
      exact ⟨dy (fun e => (innerAlgK k).i e (weaken v)) a (n + 1), hHmem n a ha v hv, hle⟩
  | limit i li ih =>
    have sub (j : O) (u : j < i) : PartK k (stageT N k hkN m).r (stageT N k hkN m).R
        (pair (fun a (y : Tree (sig k)) => (innerAlgK k).i a (weaken y)) P (aboveK k i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨a, ha, y, hy, rfl⟩
      exact ⟨_, ⟨a, ha, y, u.le.trans hy, rfl⟩, (stageT N k hkN m).refl x _⟩
    refine (stageT N k hkN m).join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

/-- **Step B2 (`startK`):** `.z` has `MultiStrongK N k hkN (ΩN (k + 1)) .z` at every level `k < N`. -/
theorem startK {N k : ℕ} (hkN : k < N) :
    MultiStrongK N k hkN (ΩN (k + 1)) .z := by
  intro m
  cases m with
  | zero => exact strongExtK_zero hkN
  | succ m =>
    intro q v G _ d
    have sub (i : O) (l : q ≤ i) : PartK k (stageT N k hkN m).r (stageT N k hkN m).R
        (pair (algsK (k + 1)).i G (one .z)) i (v + ω ^ i) := by
      refine ⟨_, nodesK_stageT hkN m i ((stageT N k hkN m).weaken d l le_rfl), ?_⟩
      rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
      rw [stageT_r]
      intro ds c _ _ _ u _
      rw [evalStage_algsK_i_zero]
    refine (stageT N k hkN m).join ⟨q, le_rfl, _, sub q le_rfl⟩ ?_
    intro a e qa _ z hz c
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen hkN e c (omegaN_pos (k + 1)) v hz
    have ya : y + 1 < a := plus e (oldHull_gen hkN e hy fy) (big e)
    exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
      (le_max_right ..))), sub _ (le_max_left ..)⟩

/-- **Step B2 (`boostK`):** Self-application `seedK (k + 1)` boosts `MultiStrongK t u` to `bill t t`. -/
theorem boostK {N k : ℕ} {hkN : k < N} {t : O} {u : Tree (sig (k + 1))}
    (d : MultiStrongK N k hkN t u) : MultiStrongK N k hkN (bill t t) (seedK (k + 1) u) := by
  intro m
  apply (stageT N k hkN m).project (d (m + 1) le_rfl (d m))
  rintro x _ _ rfl
  exact ⟨_, ⟨u, rfl, u, rfl, rfl⟩, (stageT N k hkN m).refl x _⟩

/-- Dyadic self-billing exhausts `Ordinal.nfp (fun x => ω ^ x) (t + 1)` for any `t : O`. -/
private theorem dyadic_bill_cofinal_nfp (t : O) {z : O}
    (hz : z < Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) :
    ∃ n : ℕ, z < (fun s => bill s s)^[2 ^ (n + 1)] t := by
  let f : O → O := fun s => bill s s
  have hinc : StrictMono (fun n : ℕ => f^[n] t) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  by_contra! hb
  apply hz.not_ge
  apply Ordinal.nfp_le
  intro n
  have hm : (fun x : O => ω ^ x)^[n] (t + 1) ≤ f^[n + 1] t := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, f, bill]
      exact add_le_add le_rfl (one_le_of_pos (opow_pos _ omega0_pos))
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
      exact (opow_le_opow_right omega0_pos ih).trans le_add_self
  have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  exact hm.trans ((hinc.monotone hlt.le).trans (hb n))

/-- `ε_ o = Ordinal.deriv (fun y => ω ^ y) o`. -/
private theorem epsilon_eq_deriv_opow (o : O) :
    ε_ o = Ordinal.deriv (fun y : O => ω ^ y) o := by
  have h1 : (1 : O) = 0 + 1 := by simp
  change Ordinal.veblen 1 o = Ordinal.deriv (fun y : O => ω ^ y) o
  rw [h1, Ordinal.veblen_add_one]
  congr 1
  funext y
  exact Ordinal.veblen_zero_apply y

/-- Every uncountable regular initial ordinal `ΩN (k + 1)` is a fixed point of `ε_`. -/
theorem epsilon_omegaN_succ (k : ℕ) : ε_ (ΩN (k + 1)) = ΩN (k + 1) := by
  have hlt_eps : ∀ x : O, x < ΩN (k + 1) → ε_ x < ΩN (k + 1) := by
    intro x
    induction x using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [epsilon_eq_deriv_opow, Ordinal.deriv_zero_right]
      have hiter : ∀ n : ℕ, (fun y : O => ω ^ y)^[n] 0 < ΩN (k + 1) := by
        intro n
        induction n with
        | zero => exact omegaN_pos (k + 1)
        | succ n ih => rw [Function.iterate_succ_apply']; exact omegaN_succ_pow ih
      have hnat : #(ℕ) < Cardinal.lift.{0, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
        simp
      exact (Ordinal.nfp_le fun n => Ordinal.le_iSup (fun m : ℕ => (fun y : O => ω ^ y)^[m] 0) n).trans_lt
        (iSup_lt_omegaN_succ hnat hiter)
    | add_one x ih =>
      intro hx
      have hx' : ε_ x < ΩN (k + 1) := ih ((lt_add_one x).trans hx)
      rw [epsilon_eq_deriv_opow, ← Order.succ_eq_add_one, Ordinal.deriv_succ,
        ← epsilon_eq_deriv_opow, Order.succ_eq_add_one]
      have hiter : ∀ n : ℕ, (fun y : O => ω ^ y)^[n] (ε_ x + 1) < ΩN (k + 1) := by
        intro n
        induction n with
        | zero => exact omegaN_succ_succ hx'
        | succ n ih' => rw [Function.iterate_succ_apply']; exact omegaN_succ_pow ih'
      have hnat : #(ℕ) < Cardinal.lift.{0, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
        simp
      exact (Ordinal.nfp_le fun n => Ordinal.le_iSup (fun m : ℕ => (fun y : O => ω ^ y)^[m] (ε_ x + 1)) n).trans_lt
        (iSup_lt_omegaN_succ hnat hiter)
    | limit x lx ih =>
      intro hx
      rw [epsilon_eq_deriv_opow, Ordinal.deriv_limit _ lx]
      have hcard : #(Set.Iio x) < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
        rw [Cardinal.mk_Iio_ordinal]
        exact Cardinal.lift_lt.mpr (lt_omegaN_iff_card_lt.mp hx)
      have hsub : ∀ y : Set.Iio x, Ordinal.deriv (fun z : O => ω ^ z) y.val < ΩN (k + 1) :=
        fun y => by rw [← epsilon_eq_deriv_opow]; exact ih y.val y.2 (y.2.trans hx)
      exact iSup_lt_omegaN_succ hcard hsub
  refine le_antisymm ?_ ((show Order.IsNormal epsilon from isNormal_veblen 1).strictMono.id_le _)
  have hlim : Order.IsSuccLimit (ΩN (k + 1)) := by
    rw [ΩN, ← Cardinal.ord_aleph]
    exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)
  rw [epsilon_eq_deriv_opow, Ordinal.deriv_limit _ hlim]
  exact Ordinal.iSup_le fun y => by
    rw [← epsilon_eq_deriv_opow]
    exact (hlt_eps y.val y.2).le

theorem epsilon_omegaN_succ_add_one (k : ℕ) :
    ε_ (ΩN (k + 1) + 1) = Ordinal.nfp (fun x : O => ω ^ x) (ΩN (k + 1) + 1) := by
  rw [epsilon_eq_deriv_opow, ← Order.succ_eq_add_one, Ordinal.deriv_succ,
    ← epsilon_eq_deriv_opow, epsilon_omegaN_succ, Order.succ_eq_add_one]

/-- **Step B2 (`towerK`):** Iterating `seedK (k + 1)` via `nodeF (seedK (k + 1)) .z` boosts
`MultiStrongK N k hkN t u` to `MultiStrongK N k hkN (Ordinal.nfp (fun x => ω ^ x) (t + 1))` for ANY `t : O`. -/
theorem towerK {N k : ℕ} {hkN : k < N} {t : O} {u : Tree (sig (k + 1))}
    (d : MultiStrongK N k hkN t u) :
    MultiStrongK N k hkN (Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) (nodeF (seedK (k + 1)) .z u) := by
  let f : O → O := fun s => bill s s
  have hiter : ∀ j : ℕ, MultiStrongK N k hkN (f^[j] t) ((seedK (k + 1))^[j] u) := by
    intro j
    induction j with
    | zero => exact d
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact boostK ih
  intro m
  have sub (n : ℕ) : PartK k (stageT N k hkN m).r (stageT N k hkN m).R
      (one (nodeF (seedK (k + 1)) .z u)) 0 (f^[2 ^ (n + 1)] t) := by
    refine ⟨_, hiter (2 ^ (n + 1)) m, ?_⟩
    rintro x _ _ rfl
    refine ⟨dy (seedK (k + 1)) u (n + 1), rfl, ?_⟩
    rw [stageT_r]
    intro ds c _ _ _ g _
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c g (dy (seedK (k + 1)) u (j + 1)) x)) n
  refine (stageT N k hkN m).join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨n, hn⟩ := dyadic_bill_cofinal_nfp t hz
  exact ⟨0, pa, _, hn, sub n⟩

/-- `evalStage`-domination of `nodeF g .z y` by `(algsK (k + 1)).f g t y` whenever `g` strictly
advances `evalStage`. -/
private theorem evalM_evalStage_nodeF_zero_le_algsK_f {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    {g : U (sig (k + 1))}
    (hg : ∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x))
    (t y : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u (nodeF g .z y) x) ≤
      evalM k (evalStage k ds c u ((algsK (k + 1)).f g t y) x) := by
  have hgt_nodeF_z : ∀ {g' : U (sig (k + 1))},
      (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (nodeF g' .z v) x) := by
    intro g' hg' v
    have hdy : dy g' v 1 = g' (g' v) := rfl
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact (hg' (g' v)).trans_le (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy g' v (n + 1)) x)) 0)
  have hnodeF : ∀ (t₀ : Tree (sig (k + 1))) {g' : U (sig (k + 1))},
      (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
      ∀ v, evalM k (evalStage k ds c u (nodeF g' .z v) x) ≤ evalM k (evalStage k ds c u (nodeF g' t₀ v) x) := by
    intro t₀
    induction t₀ with
    | z => intro _ _ _; exact le_rfl
    | s t₀ iht =>
      intro g' hg' v
      have hinc1 : ∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (nodeF g' t₀ w) x) :=
        fun w => (hg' w).trans ((hgt_nodeF_z hg' w).trans_le (iht hg' w))
      have hstep : evalM k (evalStage k ds c u (nodeF g' .z v) x) ≤
          evalM k (evalStage k ds c u (nodeF (nodeF g' t₀) t₀ v) x) :=
        (iht hg' v).trans ((hgt_nodeF_z hinc1 v).le.trans (iht hinc1 v))
      have hdy : dy (fun e => nodeF e t₀) g' 1 = nodeF (nodeF g' t₀) t₀ := rfl
      conv_rhs => rw [nodeF, evalStage_lim, evalM_lim_tree]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM k (evalStage k ds c u (dy (fun e => nodeF e t₀) g' (n + 1) v) x)) 0)
    | lim f ihf =>
      intro g' hg' v
      conv_rhs => rw [nodeF, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 hg' v).trans (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (nodeF g' (f (n + 1)) v) x)) 0)
    | ask i f ihf =>
      intro g' hg' v
      conv_rhs => rw [nodeF]
      by_cases hi : i.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeF g' .z v) x) ≤
              ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeF g' (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x) :=
            le_ciInf fun z => ihf _ hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeF g' (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x))
            ⟨0, h0⟩)
      · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
        subst heq; rw [evalStage_ask_new]; exact ihf _ hg' v
  have hfoldReqF : ∀ (r : Fin (sig (k + 1)).length)
      (H : (sig (k + 1)).get r → U (sig (k + 1)) → U (sig (k + 1)))
      (_hH : ∀ z g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (nodeF g' .z v) x) ≤ evalM k (evalStage k ds c u (H z g' v) x))
      (t₀ : Tree (sig (k + 1))) {g' : U (sig (k + 1))},
      (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
      ∀ v, evalM k (evalStage k ds c u (nodeF g' .z v) x) ≤ evalM k (evalStage k ds c u (foldReqF r H g' t₀ v) x) := by
    intro r H hH t₀
    induction t₀ with
    | z =>
      intro g' hg' v
      rw [foldReqF]
      by_cases hr : r.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, r = oldSlot j := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeF g' .z v) x) ≤
              ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) g' v) x) :=
            le_ciInf fun z => hH _ g' hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) g' v) x))
            ⟨0, h0⟩)
      · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
        subst heq; rw [evalStage_ask_new]; exact hH _ g' hg' v
    | s t₀ iht =>
      intro g' hg' v
      have hinc1 : ∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (foldReqF r H g' t₀ w) x) :=
        fun w => (hg' w).trans ((hgt_nodeF_z hg' w).trans_le (iht hg' w))
      have hstep : evalM k (evalStage k ds c u (nodeF g' .z v) x) ≤
          evalM k (evalStage k ds c u (foldReqF r H (foldReqF r H g' t₀) t₀ v) x) :=
        (iht hg' v).trans ((hgt_nodeF_z hinc1 v).le.trans (iht hinc1 v))
      have hdy : dy (fun e => foldReqF r H e t₀) g' 1 = foldReqF r H (foldReqF r H g' t₀) t₀ := rfl
      rw [foldReqF, evalStage_lim, evalM_lim_tree]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM k (evalStage k ds c u (dy (fun e => foldReqF r H e t₀) g' (n + 1) v) x)) 0)
    | lim f ihf =>
      intro g' hg' v
      rw [foldReqF, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 hg' v).trans (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (foldReqF r H g' (f (n + 1)) v) x)) 0)
    | ask i f ihf =>
      intro g' hg' v
      rw [foldReqF]
      by_cases hi : i.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeF g' .z v) x) ≤
              ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqF r H g' (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x) :=
            le_ciInf fun z => ihf _ hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqF r H g' (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x))
            ⟨0, h0⟩)
      · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
        subst heq; rw [evalStage_ask_new]; exact ihf _ hg' v
  have hready : ∀ {G : Config (sig (k + 1))} (R : Ready G) (r : Fin (sig (k + 1)).length)
      (t₀ : Tree (sig (k + 1))) {g' : U (sig (k + 1))},
      (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
      ∀ v, evalM k (evalStage k ds c u (nodeF g' .z v) x) ≤ evalM k (evalStage k ds c u ((R.alg r).f g' t₀ v) x) := by
    intro G R r
    induction hrv : r.val using Nat.strong_induction_on generalizing r with
    | h m ihm =>
      intro t₀ g' hg' v
      rw [Ready.alg]; simp only [reqAlgs]
      refine hfoldReqF r _ (fun z g₁ hg₁ w => ?_) t₀ hg' v
      split
      · exact hnodeF (R.liftReply r z) hg₁ w
      · rename_i j hj
        have hjlt : j < m := hrv ▸ R.wellTyped r j hj
        exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) hg₁ w
  unfold algsK boundedAlgs
  split
  · exact hnodeF t hg y
  · exact hready (canonEnv (k + 1)).R _ t hg y

/-- `evalStage`-strict progress of `readScoped (zeroK (k + 1)) c₁ T g y` over `c₁ g y` for any
`evalStage`-extensive body `c₁`. -/
private theorem evalM_evalStage_readScoped_ge {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (T : Tree (sig (k + 2))) {c₁ : C (sig (k + 1))}
    (hc₁ : ∀ g, (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (c₁ g v) x))
    {g : U (sig (k + 1))}
    (hg : ∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x))
    (y : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u (c₁ g y) x) + 1 ≤
      evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) c₁ T g y) x) := by
  -- First prove `nodeB`, `foldReqB`, `algsK_b` step
  have hnodeB : ∀ (t₀ : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
      (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
      ∀ {g' : U (sig (k + 1))},
        (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u (nodeB c' t₀ g' v) x) := by
    intro t₀
    induction t₀ with
    | z =>
      intro c' hc' g' hg' v
      have hcg' : ∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (c' g' w) x) :=
        fun w => (hg' w).trans (hc' g' hg' w)
      have h1 : evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤
          evalM k (evalStage k ds c u (c' (c' g') v) x) :=
        Order.add_one_le_of_lt (hc' (c' g') hcg' v)
      have hdy : dy c' g' 1 = c' (c' g') := rfl
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      exact h1.trans (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy c' g' (n + 1) v) x)) 0)
    | s t₀ iht =>
      intro c' hc' g' hg' v
      have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
          ∀ w, evalM k (evalStage k ds c u (g₁ w) x) < evalM k (evalStage k ds c u (nodeB c' t₀ g₁ w) x) :=
        fun g₁ hg₁ w => (hc' g₁ hg₁ w).trans ((lt_add_one _).trans_le (iht hc' hg₁ w))
      have hstep := (iht hc' hg' v).trans ((lt_add_one _).le.trans (iht hinc1 hg' v))
      have hdy : dy (fun e => nodeB e t₀) c' 1 = nodeB (nodeB c' t₀) t₀ := rfl
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM k (evalStage k ds c u (dy (fun e => nodeB e t₀) c' (n + 1) g' v) x)) 0)
    | lim f ihf =>
      intro c' hc' g' hg' v
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 hc' hg' v).trans
        (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (nodeB c' (f (n + 1)) g' v) x)) 0)
    | ask i f ihf =>
      intro c' hc' g' hg' v
      rw [nodeB]
      by_cases hi : i.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (c' g' v) x) + 1 ≤
              ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeB c' (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) g' v) x) :=
            le_ciInf fun z => ihf _ hc' hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeB c' (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) g' v) x))
            ⟨0, h0⟩)
      · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
        subst heq; rw [evalStage_ask_new]; exact ihf _ hc' hg' v
  have hfoldReqB : ∀ (r : Fin (sig (k + 1)).length)
      (H : (sig (k + 1)).get r → C (sig (k + 1)) → C (sig (k + 1)))
      (_hH : ∀ z c',
        (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
        ∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u (H z c' g' v) x))
      (t₀ : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
      (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
      ∀ {g' : U (sig (k + 1))},
        (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u (foldReqB r H c' t₀ g' v) x) := by
    intro r H hH t₀
    induction t₀ with
    | z =>
      intro c' hc' g' hg' v; rw [foldReqB]
      by_cases hr : r.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, r = oldSlot j := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (c' g' v) x) + 1 ≤
              ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) c' g' v) x) :=
            le_ciInf fun z => hH _ c' hc' g' hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) c' g' v) x))
            ⟨0, h0⟩)
      · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
        subst heq; rw [evalStage_ask_new]; exact hH _ c' hc' g' hg' v
    | s t₀ iht =>
      intro c' hc' g' hg' v
      have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
          ∀ w, evalM k (evalStage k ds c u (g₁ w) x) < evalM k (evalStage k ds c u (foldReqB r H c' t₀ g₁ w) x) :=
        fun g₁ hg₁ w => (hc' g₁ hg₁ w).trans ((lt_add_one _).trans_le (iht hc' hg₁ w))
      have hstep := (iht hc' hg' v).trans ((lt_add_one _).le.trans (iht hinc1 hg' v))
      have hdy : dy (fun e => foldReqB r H e t₀) c' 1 = foldReqB r H (foldReqB r H c' t₀) t₀ := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM k (evalStage k ds c u (dy (fun e => foldReqB r H e t₀) c' (n + 1) g' v) x)) 0)
    | lim f ihf =>
      intro c' hc' g' hg' v
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 hc' hg' v).trans
        (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (foldReqB r H c' (f (n + 1)) g' v) x)) 0)
    | ask i f ihf =>
      intro c' hc' g' hg' v; rw [foldReqB]
      by_cases hi : i.val < (sig k).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
          haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
            nonempty_above_evalM j.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (c' g' v) x) + 1 ≤
              ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqB r H c' (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) g' v) x) :=
            le_ciInf fun z => ihf _ hc' hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (foldReqB r H c' (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) g' v) x))
            ⟨0, h0⟩)
      · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
        subst heq; rw [evalStage_ask_new]; exact ihf _ hc' hg' v
  have hzero : ∀ {c' : C (sig (k + 1))},
      (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
      ∀ {g' : U (sig (k + 1))},
        (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u (zeroK (k + 1) c' g' v) x) := by
    have hready : ∀ {G : Config (sig (k + 1))} (R : Ready G) (r : Fin (sig (k + 1)).length)
        (t₀ : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
        (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
        ∀ {g' : U (sig (k + 1))},
          (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u ((R.alg r).b c' t₀ g' v) x) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t₀ c' hc' g' hg' v
        rw [Ready.alg]; simp only [reqAlgs]
        refine hfoldReqB r _ (fun z c₁ hc₁ g₁ hg₁ w => ?_) t₀ hc' hg' v
        split
        · exact hnodeB (R.liftReply r z) hc₁ hg₁ w
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) hc₁ hg₁ w
    intro c' hc' g' hg' v
    change evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤
      evalM k (evalStage k ds c u ((algsK (k + 1)).b c' v g' v) x)
    unfold algsK boundedAlgs
    split
    · exact hnodeB v hc' hg' v
    · exact hready (canonEnv (k + 1)).R _ v hc' hg' v
  induction T generalizing c₁ g y with
  | z => exact hzero hc₁ hg y
  | s T ih =>
    have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
        ∀ w, evalM k (evalStage k ds c u (g₁ w) x) < evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) c₁ T g₁ w) x) :=
      fun g₁ hg₁ w => (hc₁ g₁ hg₁ w).trans ((lt_add_one _).trans_le (ih hc₁ hg₁ w))
    have hstep := (ih hc₁ hg y).trans ((lt_add_one _).le.trans (ih hinc1 hg y))
    have hdy : dy (fun d => readScoped (zeroK (k + 1)) d T) c₁ 1 =
        readScoped (zeroK (k + 1)) (readScoped (zeroK (k + 1)) c₁ T) T := rfl
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    rw [evalStage_lim, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM k (evalStage k ds c u (dy (fun d => readScoped (zeroK (k + 1)) d T) c₁ (n + 1) g y) x)) 0)
  | lim f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    rw [evalStage_lim, evalM_lim_tree]
    exact (ih 1 hc₁ hg y).trans
      (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) c₁ (f (n + 1)) g y) x)) 0)
  | ask i f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    by_cases hi : i.val < (sig (k + 1)).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig (k + 1)).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [ownerEnv_oldSlot]
      by_cases hj : j.val < (sig k).length
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin (sig k).length, j = oldSlot j' := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j'.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j'.val + 1) := omegaN_pos (j'.val + 1)
          haveI : Nonempty {t : Tree (sig j'.val) // (0 : O) ≤ evalM j'.val t} :=
            nonempty_above_evalM j'.val 0 h0
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (c₁ g y) x) + 1 ≤
              ⨅ z : {t : Tree (sig j'.val) // (0 : O) ≤ evalM j'.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u
                  (readScoped (zeroK (k' + 2)) c₁ (f (cast (oldSlot_get (oldSlot j')).symm (cast (oldSlot_get j').symm (treeToSlot j' z.val)))) g y) x) :=
            le_ciInf fun z => ih _ hc₁ hg y
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j'.val + 1)) =>
              ⨅ z : {t : Tree (sig j'.val) // β.val ≤ evalM j'.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u
                  (readScoped (zeroK (k' + 2)) c₁ (f (cast (oldSlot_get (oldSlot j')).symm (cast (oldSlot_get j').symm (treeToSlot j' z.val)))) g y) x))
            ⟨0, h0⟩)
      · have heq : j = newSlot (sig k) := eq_newSlot_of_not_old j hj
        subst heq; rw [evalStage_ask_new]; exact ih _ hc₁ hg y
    · have heq : i = newSlot (sig (k + 1)) := eq_newSlot_of_not_old i hi
      subst heq; rw [ownerEnv_newSlot]; exact ih _ hc₁ hg y

/-- `stageRel` domination of `nodeF (seedK (k + 1)) .z y` by `pendingK (k + 1) n y`, together with
`evalStage`-strictness of `pendingK (k + 1) n`, for every `k, n : ℕ`. -/
private theorem evalM_evalStage_pendingK_aux (k n : ℕ)
    {ds : List (Tree (sig (k + 1)))} {c : C (sig k)} {q : O} {x : Tree (sig k)}
    (hx : q ≤ evalM k x) (hc : ExtC k q c) {u : U (sig k)} (hu : IncK k q u) :
    (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (pendingK (k + 1) n v) x)) ∧
    (∀ v, evalM k (evalStage k ds c u (nodeF (seedK (k + 1)) .z v) x) ≤
      evalM k (evalStage k ds c u (pendingK (k + 1) n v) x)) := by
  have hseed : ∀ v, evalM k (evalStage k ds c u v x) <
      evalM k (evalStage k ds c u (seedK (k + 1) v) x) := fun v =>
    (evalM_evalStage_lt_succ ds hx hc hu v).trans_le
      (evalM_evalStage_succ_le_algsK_i ds hx hc hu v v)
  have hmu : ∀ g, (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (muK (k + 1) g v) x) := by
    intro g hg v
    have hdy : dy g v 1 = g (g v) := rfl
    have h1 : evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (nodeF g .z v) x) := by
      rw [nodeF, evalStage_lim, evalM_lim_tree]
      exact (hg (g v)).trans_le
        (hdy ▸ Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (dy g v (j + 1)) x)) 0)
    exact h1.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f ds c u x hg v v)
  induction n with
  | zero =>
    constructor
    · intro v
      have h1 : evalM k (evalStage k ds c u (muK (k + 1) (seedK (k + 1)) v) x) + 1 ≤
          evalM k (evalStage k ds c u (pendingK (k + 1) 0 v) x) :=
        evalM_evalStage_readScoped_ge ds c u x
          (singleHead (canonEnv (k + 1)).R (canonEnv (k + 1)).o (canonEnv (k + 1)).h v) hmu hseed v
      exact ((hseed v).trans (hmu (seedK (k + 1)) hseed v)).trans ((lt_add_one _).trans_le h1)
    · intro v
      have h1 : evalM k (evalStage k ds c u (nodeF (seedK (k + 1)) .z v) x) ≤
          evalM k (evalStage k ds c u (muK (k + 1) (seedK (k + 1)) v) x) :=
        evalM_evalStage_nodeF_zero_le_algsK_f ds c u x hseed v v
      have h2 : evalM k (evalStage k ds c u (muK (k + 1) (seedK (k + 1)) v) x) + 1 ≤
          evalM k (evalStage k ds c u (pendingK (k + 1) 0 v) x) :=
        evalM_evalStage_readScoped_ge ds c u x
          (singleHead (canonEnv (k + 1)).R (canonEnv (k + 1)).o (canonEnv (k + 1)).h v) hmu hseed v
      exact h1.trans ((lt_add_one _).le.trans h2)
  | succ n ih =>
    obtain ⟨hinc, hle⟩ := ih
    have hstep : ∀ v, evalM k (evalStage k ds c u (pendingK (k + 1) n v) x) <
        evalM k (evalStage k ds c u (pendingK (k + 1) (n + 1) v) x) := by
      intro v
      have h1 : evalM k (evalStage k ds c u (muK (k + 1) (pendingK (k + 1) n) v) x) + 1 ≤
          evalM k (evalStage k ds c u (pendingK (k + 1) (n + 1) v) x) :=
        evalM_evalStage_readScoped_ge ds c u x (pendingK (k + 2) n .z) hmu hinc v
      exact (hmu (pendingK (k + 1) n) hinc v).trans ((lt_add_one _).trans_le h1)
    exact ⟨fun v => (hinc v).trans (hstep v), fun v => (hle v).trans (hstep v).le⟩

/-- `stageRel` domination of `nodeF (seedK (k + 1)) .z y` by `pendingK (k + 1) n y` for every `k, n : ℕ`. -/
theorem stageRel_nodeF_seedK_le_pendingK (k n : ℕ) (x : Tree (sig k)) (y : Tree (sig (k + 1))) :
    stageRel k x (nodeF (seedK (k + 1)) .z y) (pendingK (k + 1) n y) :=
  fun _ _ _ hx hc _ hu => (evalM_evalStage_pendingK_aux k n hx hc hu).2 y

/-- **Step B2 (Uniform Multi-Stage Epsilon Strength):** For EVERY `N ≥ 1`, EVERY `k < N`, and
EVERY `n : ℕ`, `pendingK (k + 1) n .z` has multi-stage strength `ε_ (ΩN (k + 1) + 1)` at level `k`. -/
theorem multiStrongK_pendingK_eps {N k : ℕ} (hkN : k < N) (n : ℕ) :
    MultiStrongK N k hkN (ε_ (ΩN (k + 1) + 1)) (pendingK (k + 1) n .z) := by
  have h1 : MultiStrongK N k hkN (ε_ (ΩN (k + 1) + 1)) (nodeF (seedK (k + 1)) .z .z) := by
    rw [epsilon_omegaN_succ_add_one k]
    exact towerK (startK hkN)
  intro m
  apply (stageT N k hkN m).project (h1 m)
  rintro x _ _ rfl
  refine ⟨_, rfl, ?_⟩
  rw [stageT_r]
  exact stageRel_nodeF_seedK_le_pendingK k n x .z

/-- Single-stage `StrongExtK` corollary of `multiStrongK_pendingK_eps` for all `k < N` and `n : ℕ`. -/
theorem strongExtK_pendingK_eps {N k : ℕ} (hkN : k < N) (n : ℕ) :
    StrongExtK N k hkN (ε_ (ΩN (k + 1) + 1)) (pendingK (k + 1) n .z) :=
  multiStrongK_pendingK_eps hkN n 0

/-- **Step B2 (`N = 1` Closure):** Unconditional Step B for `N = 1` at every `n : ℕ`. -/
theorem stepB_level1 (n : ℕ) :
    StrongExtK 1 0 (by omega) (capN 1) (pendingK 1 n .z) := by
  simpa [capN, baseN] using strongExtK_pendingK_eps (N := 1) (k := 0) (by omega) n

/-- **Step B2 (`N = 1` CONE Down Corollary):** `index (level 1) < fundamentalGain 2`, proved
directly through the uniform Step A + Step B pipeline. -/
theorem index_level_one_lt_fundamentalGain_two :
    index (level 1) < fundamentalGain 2 := by
  have h1 : index (level 1) ≤ psiN 1 0 (capN 1) := index_level_le_psiN (by omega)
  have h2 : psiN 1 0 (capN 1) ≤ evalM 0 (nodeF (pendingK 0 1) .z .z) :=
    psiN_le_evalM_nodeF_pendingK_ext (N := 1) (n := 0) (by omega) (stepB_level1 0)
  have h3 : evalM 0 (nodeF (pendingK 0 1) .z .z) < evalM 0 (fundamentalTree 2) :=
    evalM_nodeF_pendingK_lt_fundamentalTree 0
  have h4 : evalM 0 (fundamentalTree 2) ≤ fundamentalGain 2 := by
    rw [fundamentalGain_exact]
    exact evalM_zero_le_mass (fundamentalTree 2)
  exact ((h1.trans h2).trans_lt h3).trans_le h4

/-- **Step B2 (Top-Level Closure for ALL `N + 1 ≥ 1`):** At `k = N`, `ε_ (ΩN (N + 1) + 1) = capN (N + 1)`,
so Step B holds unconditionally at the top level for EVERY `N, n : ℕ`. -/
theorem stepB_top_level (N n : ℕ) :
    StrongExtK (N + 1) N (Nat.lt_succ_self N) (capN (N + 1)) (pendingK (N + 1) n .z) := by
  simpa [capN, baseN] using strongExtK_pendingK_eps (N := N + 1) (k := N) (Nat.lt_succ_self N) n

/-- **Step B2 (Explicit Top-Level Reflection Witness for ALL `N + 1 ≥ 1`):** For every `N, n : ℕ`,
`evalM N (nodeF (pendingK N (n + 1)) .z x₀)` (starting at a representative of `baseN N`) lies
strictly between `baseN N` and `ΩN (N + 1)`, reflects `capN (N + 1)` in
`GenHull [baseN (N + 1)] (fsN (N + 1) N)`, and dominates `psiN (N + 1) N (capN (N + 1))`. -/
theorem top_level_reflect_witness (N n : ℕ) :
    ∃ b : O, baseN N < b ∧ b < ΩN (N + 1) ∧
      GenReflect [baseN (N + 1)] (fsN (N + 1) N) b (capN (N + 1)) ∧
      psiN (N + 1) N (capN (N + 1)) ≤ b := by
  have hbase_lt : baseN N < ΩN (N + 1) := baseN_lt_omegaN_succ N
  let x₀ : Tree (sig N) := repM N (baseN N) hbase_lt
  have hx₀ : evalM N x₀ = baseN N := evalM_repM N (baseN N) hbase_lt
  have horb := strongExtK_reflect_at (Nat.lt_succ_self N) (stepB_top_level N n) x₀
  rw [hx₀] at horb
  let b : O := evalM N (nodeF (pendingK N (n + 1)) .z x₀)
  exact ⟨b, horb.1, evalM_lt_omegaN_succ N _, horb.2, genPsi_le horb.1 horb.2⟩

end StepB2_MultiStageAndTopLevel

/-! ### Section 9 (Step B3): Uniform `N`-Cardinal Hull Collapse Upgrade & Tightened `N = 2` Reduction -/

section StepB3_HullCollapseUpgrade

private theorem fsN_eq_cons_psiN {N k : ℕ} (hk1 : k + 1 < N) :
    fsN N k = psiN N (k + 1) :: fsN N (k + 1) := by
  unfold fsN
  have h1 : N - 1 - k = (N - 1 - (k + 1)) + 1 := by omega
  have h2 : N - 1 - (N - 1 - (k + 1)) = k + 1 := by omega
  rw [h1, psiStack]
  simp only [h2]
  rfl

private theorem psiStack_lt_omegaN {N d : ℕ} (hd : d ≤ N) {f : O → O}
    (hf : f ∈ psiStack N d) (z : O) : f z < ΩN N := by
  induction d with
  | zero => simp [psiStack] at hf
  | succ d ih =>
    simp only [psiStack, List.mem_cons] at hf
    rcases hf with rfl | hrest
    · have hspec := genPsi_spec (N - 1 - d) [baseN N] (psiStack N d) z
        (baseN_lt_omegaN_succ (N - 1 - d))
      exact hspec.2.1.trans_le (omegaN_strictMono.monotone (by omega))
    · exact ih (by omega) hrest

private theorem psiStack_gt_baseN {N d j : ℕ} (hd : d ≤ N) (hj : d + j ≤ N) {f : O → O}
    (hf : f ∈ psiStack N d) (z : O) : baseN j < f z := by
  induction d with
  | zero => simp [psiStack] at hf
  | succ d ih =>
    simp only [psiStack, List.mem_cons] at hf
    rcases hf with rfl | hrest
    · have hspec := genPsi_spec (N - 1 - d) [baseN N] (psiStack N d) z
        (baseN_lt_omegaN_succ (N - 1 - d))
      exact (baseN_mono (by omega : j ≤ N - 1 - d)).trans_lt hspec.1
    · exact ih (by omega) (by omega) hrest

/-- Every ordinal in `GenHull [baseN N] (fsN N k) a` (with `k < N` and `a < ΩN (k + 1)`) lies
strictly below `capN N`. -/
theorem genHull_lt_capN {N k : ℕ} (hkN : k < N) {a y : O} (ha : a < ΩN (k + 1))
    (hy : GenHull [baseN N] (fsN N k) a y) : y < capN N := by
  have hbaseN_eq : ΩN N = baseN N := by
    cases N with
    | zero => omega
    | succ m => rfl
  have hΩN_lt_cap : ΩN N < capN N := hbaseN_eq ▸ baseN_lt_capN N
  induction hy with
  | old l =>
    exact l.trans (ha.trans_le ((omegaN_strictMono.monotone (by omega : k + 1 ≤ N)).trans hΩN_lt_cap.le))
  | c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    exact baseN_lt_capN N
  | add _ _ ihx ihy =>
    exact E_isPrincipal_add (capN_E N) ihx ihy
  | exp _ ihx =>
    exact pow (capN_E N) ihx
  | app hf _ _ =>
    exact (psiStack_lt_omegaN (by omega : N - 1 - k ≤ N) hf _).trans hΩN_lt_cap

/-- **Step B3 (Uniform `N`-Cardinal Hull Collapse Upgrade):** For EVERY `N ≥ 2`, EVERY `k` with
`k + 1 < N`, EVERY `a < ΩN (k + 1)`, and EVERY `b ∈ (baseN (k + 1), ΩN (k + 2))` that reflects
`capN N` at level `k + 1`, every `y ∈ GenHull [baseN N] (fsN N k) a` embeds into
`GenHull [baseN N] (fsN N (k + 1)) b` and satisfies `y < ΩN (k + 2) → y < b`. -/
theorem hull_collapse_upgrade {N k : ℕ} (hk1 : k + 1 < N) {a b y : O}
    (ha : a < ΩN (k + 1)) (hb_lo : baseN (k + 1) < b)
    (hrb : GenReflect [baseN N] (fsN N (k + 1)) b (capN N))
    (hy : GenHull [baseN N] (fsN N k) a y) :
    GenHull [baseN N] (fsN N (k + 1)) b y ∧ (y < ΩN (k + 2) → y < b) := by
  have hbase_k1 : ΩN (k + 1) = baseN (k + 1) := rfl
  have hbase_k2 : ΩN (k + 2) = baseN (k + 2) := rfl
  induction hy with
  | old l =>
    have hxb : _ < b := l.trans (ha.trans (hbase_k1 ▸ hb_lo))
    exact ⟨.old hxb, fun _ => hxb⟩
  | c hc =>
    refine ⟨.c hc, fun hlt => ?_⟩
    simp only [List.mem_singleton] at hc
    subst hc
    have hge : ΩN (k + 2) ≤ baseN N := by
      rw [hbase_k2]
      exact baseN_mono (by omega : k + 2 ≤ N)
    exact False.elim (hlt.not_ge hge)
  | add _ _ ihx ihy =>
    refine ⟨.add ihx.1 ihy.1, fun hlt => ?_⟩
    have hx : _ < b := ihx.2 (le_self_add.trans_lt hlt)
    have hy' : _ < b := ihy.2 (le_add_self.trans_lt hlt)
    exact plus hrb.e hx hy'
  | exp _ ihx =>
    refine ⟨.exp ihx.1, fun hlt => ?_⟩
    have hx : _ < b := ihx.2 ((right_le_opow _ one_lt_omega0).trans_lt hlt)
    exact pow hrb.e hx
  | @app f x hf hx ihx =>
    rw [fsN_eq_cons_psiN hk1, List.mem_cons] at hf
    rcases hf with rfl | hrest
    · have hx_cap : x < capN N := genHull_lt_capN (by omega : k < N) ha hx
      obtain ⟨c, hlo, hcb, hrc⟩ := hrb.sub hx_cap ihx.1 hb_lo
      have hpsi_lt : psiN N (k + 1) x < b := (genPsi_le hlo hrc).trans_lt hcb
      exact ⟨.old hpsi_lt, fun _ => hpsi_lt⟩
    · refine ⟨.app hrest ihx.1, fun hlt => ?_⟩
      have hgt : baseN (k + 2) < f x :=
        psiStack_gt_baseN (N := N) (d := N - 1 - (k + 1)) (j := k + 2)
          (by omega) (by omega) hrest x
      exact False.elim (hlt.not_ge (hbase_k2 ▸ hgt.le))

/-- **Step B3 (`StrongExtK` Upgrade `b → ΩN (k + 2)`):** Any `StrongExtK` bound up to a
`capN N`-reflecting ordinal `b ∈ (baseN (k + 1), ΩN (k + 2))` automatically upgrades to
`ΩN (k + 2)` for all `N ≥ 2` and `k + 1 < N`. -/
theorem strongExtK_upgrade_omegaN {N k : ℕ} (hk1 : k + 1 < N) {b : O} {T : Tree (sig (k + 1))}
    (hb_lo : baseN (k + 1) < b) (hrb : GenReflect [baseN N] (fsN N (k + 1)) b (capN N))
    (hT : StrongExtK N k (by omega) b T) :
    StrongExtK N k (by omega) (ΩN (k + 2)) T := by
  have hkN : k < N := by omega
  intro q v G pq d
  have hsub : (extBodiesK N k hkN).R q (bill v b) (pair (readScoped (zeroK k)) G (one T)) :=
    hT pq d
  have hpart : PartK k (extBodiesK N k hkN).r (extBodiesK N k hkN).R
      (pair (readScoped (zeroK k)) G (one T)) q (bill v b) :=
    ⟨_, hsub, fun x _ v hv => ⟨v, hv, (extBodiesK N k hkN).refl x v⟩⟩
  refine (extBodiesK N k hkN).join ⟨q, le_rfl, bill v b, hpart⟩ ?_
  intro a e qa ha_lt z hz hc
  obtain ⟨y, hy_lt, hy_hull, hz_lt⟩ := interpolate_gen hkN e hc (omegaN_pos (k + 2)) v hz
  have hy_b : y < b := (hull_collapse_upgrade hk1 ha_lt hb_lo hrb hy_hull).2 hy_lt
  have hy1_b : y + 1 < b := plus hrb.e hy_b (big hrb.e)
  have hz_bill : z < bill v b :=
    hz_lt.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hy1_b.le))
  exact ⟨q, qa, bill v b, hz_bill, hpart⟩

/-- **Step B3 (`MultiStrongK` Upgrade `b → ΩN (k + 2)`):** Identical upgrade across all stages
`m : ℕ` for `MultiStrongK`. -/
theorem multiStrongK_upgrade_omegaN {N k : ℕ} (hk1 : k + 1 < N) {b : O} {T : Tree (sig (k + 1))}
    (hb_lo : baseN (k + 1) < b) (hrb : GenReflect [baseN N] (fsN N (k + 1)) b (capN N))
    (hT : MultiStrongK N k (by omega) b T) :
    MultiStrongK N k (by omega) (ΩN (k + 2)) T := by
  have hkN : k < N := by omega
  intro m
  have hpart : PartK k (stageT N k hkN m).r (stageT N k hkN m).R (one T) 0 b :=
    ⟨_, hT m, fun x _ v hv => ⟨v, hv, (stageT N k hkN m).refl x v⟩⟩
  refine (stageT N k hkN m).join ⟨0, le_rfl, b, hpart⟩ ?_
  intro a e qa ha_lt z hz hc
  have hz_b : z < b := (hull_collapse_upgrade hk1 ha_lt hb_lo hrb hc).2 hz
  exact ⟨0, qa, b, hz_b, hpart⟩

/-- `stageRel` domination of `nodeF (seedK (k + 1)) .z (pendingK (k + 1) n .z)` by
`pendingK (k + 1) (n + 1) .z` at every level `k` and index `n`. -/
theorem stageRel_nodeF_seedK_pendingK_le_succ (k n : ℕ) (x : Tree (sig k)) :
    stageRel k x (nodeF (seedK (k + 1)) .z (pendingK (k + 1) n .z)) (pendingK (k + 1) (n + 1) .z) := by
  intro ds c q hx hc u hu
  have ⟨hinc, hle⟩ := evalM_evalStage_pendingK_aux (ds := ds) k n hx hc hu
  have h1 : evalM k (evalStage k ds c u (nodeF (seedK (k + 1)) .z (pendingK (k + 1) n .z)) x) ≤
      evalM k (evalStage k ds c u (pendingK (k + 1) n (pendingK (k + 1) n .z)) x) :=
    hle (pendingK (k + 1) n .z)
  have hdy : dy (pendingK (k + 1) n) .z 1 = pendingK (k + 1) n (pendingK (k + 1) n .z) := rfl
  have h2 : evalM k (evalStage k ds c u (pendingK (k + 1) n (pendingK (k + 1) n .z)) x) ≤
      evalM k (evalStage k ds c u (nodeF (pendingK (k + 1) n) .z .z) x) := by
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact hdy ▸ Ordinal.le_iSup
      (fun j => evalM k (evalStage k ds c u (dy (pendingK (k + 1) n) .z (j + 1)) x)) 0
  have h3 : evalM k (evalStage k ds c u (nodeF (pendingK (k + 1) n) .z .z) x) ≤
      evalM k (evalStage k ds c u (muK (k + 1) (pendingK (k + 1) n) .z) x) :=
    evalM_evalStage_nodeF_zero_le_algsK_f ds c u x hinc .z .z
  have hmu : ∀ g, (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (muK (k + 1) g v) x) := by
    intro g hg v
    have hdyg : dy g v 1 = g (g v) := rfl
    have ha : evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (nodeF g .z v) x) := by
      rw [nodeF, evalStage_lim, evalM_lim_tree]
      exact (hg (g v)).trans_le
        (hdyg ▸ Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (dy g v (j + 1)) x)) 0)
    exact ha.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f ds c u x hg v v)
  have h4 : evalM k (evalStage k ds c u (muK (k + 1) (pendingK (k + 1) n) .z) x) + 1 ≤
      evalM k (evalStage k ds c u (pendingK (k + 1) (n + 1) .z) x) :=
    evalM_evalStage_readScoped_ge ds c u x (pendingK (k + 2) n .z) hmu hinc .z
  exact h1.trans (h2.trans (h3.trans ((lt_add_one _).le.trans h4)))

/-- **Step B3 (Tightened `N = 2` Reduction):** Given ANY `capN 2`-reflecting witness
`b₂ ∈ (baseN 1, ΩN 2)` (constructed unconditionally by `top_level_reflect_witness 1`)
and a single level-`1 → 0` bridge `MultiStrongK 2 0 _ b₂ (pendingK 1 n .z)`, the Hull Collapse
Upgrade (`b₂ → ΩN 2`) + `towerK` (`ΩN 2 → ε_ (ΩN 2 + 1) = capN 2`) immediately yield
`StrongExtK 2 0 _ (capN 2) (pendingK 1 (n + 1) .z)` and `index (level 2) < fundamentalGain (n + 3)`. -/
theorem stepB_level2_of_bridge {b₂ : O} {n : ℕ}
    (hb_lo : baseN 1 < b₂) (hrb : GenReflect [baseN 2] (fsN 2 1) b₂ (capN 2))
    (hbridge : MultiStrongK 2 0 (by omega) b₂ (pendingK 1 n .z)) :
    StrongExtK 2 0 (by omega) (capN 2) (pendingK 1 (n + 1) .z) ∧
    index (level 2) < fundamentalGain (n + 3) := by
  have hΩ2 : MultiStrongK 2 0 (by omega) (ΩN 2) (pendingK 1 n .z) :=
    multiStrongK_upgrade_omegaN (N := 2) (k := 0) (by omega) hb_lo hrb hbridge
  have hcap : MultiStrongK 2 0 (by omega) (capN 2) (nodeF (seedK 1) .z (pendingK 1 n .z)) := by
    have heq : capN 2 = Ordinal.nfp (fun x : O => ω ^ x) (ΩN 2 + 1) := by
      simpa [capN, baseN] using epsilon_omegaN_succ_add_one 1
    rw [heq]
    exact towerK hΩ2
  have hstrong : StrongExtK 2 0 (by omega) (capN 2) (pendingK 1 (n + 1) .z) := by
    apply (stageT 2 0 (by omega) 0).project (hcap 0)
    rintro x _ _ rfl
    refine ⟨_, rfl, ?_⟩
    rw [stageT_r]
    exact stageRel_nodeF_seedK_pendingK_le_succ 0 n x
  refine ⟨hstrong, ?_⟩
  have h1 : index (level 2) ≤ psiN 2 0 (capN 2) := index_level_le_psiN (by omega)
  have h2 : psiN 2 0 (capN 2) ≤ evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) :=
    psiN_le_evalM_nodeF_pendingK_ext (N := 2) (n := n + 1) (by omega) hstrong
  have h3 : evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) < evalM 0 (fundamentalTree (n + 3)) :=
    evalM_nodeF_pendingK_lt_fundamentalTree (n + 1)
  have h4 : evalM 0 (fundamentalTree (n + 3)) ≤ fundamentalGain (n + 3) := by
    rw [fundamentalGain_exact]
    exact evalM_zero_le_mass (fundamentalTree (n + 3))
  exact ((h1.trans h2).trans_lt h3).trans_le h4

end StepB3_HullCollapseUpgrade


/-! ### Section 10: Iterated Multi-Level Hull Collapse Upgrade & Uniform `N ≥ 2` Reduction -/

section IteratedHullCollapse

/-- **Iterated Multi-Level Hull Collapse Upgrade:** For every `N ≥ 2`, every `k < j < N`,
every `a < ΩN (k + 1)`, and every `capN N`-reflecting `b ∈ (baseN j, ΩN (j + 1))`, every
`y ∈ GenHull [baseN N] (fsN N k) a` embeds into `GenHull [baseN N] (fsN N j) b` and
satisfies `y < ΩN (j + 1) → y < b`. -/
theorem hull_collapse_upgrade_iter {N : ℕ} :
    ∀ {k j : ℕ}, k < j → j < N → ∀ {a b y : O},
      a < ΩN (k + 1) → baseN j < b →
      GenReflect [baseN N] (fsN N j) b (capN N) →
      GenHull [baseN N] (fsN N k) a y →
      GenHull [baseN N] (fsN N j) b y ∧ (y < ΩN (j + 1) → y < b) := by
  intro k j hkj hjN
  induction hkj with
  | refl =>
    intro a b y ha hb hrb hy
    exact hull_collapse_upgrade hjN ha hb hrb hy
  | @step m hkm ih =>
    intro a b y ha hb hrb hy
    have hmN : m < N := by omega
    have hspec := genPsi_spec m [baseN N] (fsN N m) (capN N) (baseN_lt_omegaN_succ m)
    have hstep1 := ih hmN ha hspec.1 hspec.2.2 hy
    exact hull_collapse_upgrade hjN hspec.2.1 hb hrb hstep1.1

/-- **Iterated Multi-Stage Upgrade (`b → ΩN (j + 1)`):** For every `N ≥ 2`, every `k < j < N`,
and any `capN N`-reflecting `b ∈ (baseN j, ΩN (j + 1))`, `MultiStrongK N k _ b T` upgrades
directly to `MultiStrongK N k _ (ΩN (j + 1)) T`. -/
theorem multiStrongK_upgrade_omegaN_iter {N k j : ℕ} (hkj : k < j) (hjN : j < N)
    {b : O} {T : Tree (sig (k + 1))}
    (hb_lo : baseN j < b) (hrb : GenReflect [baseN N] (fsN N j) b (capN N))
    (hT : MultiStrongK N k (by omega) b T) :
    MultiStrongK N k (by omega) (ΩN (j + 1)) T := by
  have hkN : k < N := by omega
  intro m
  have hpart : PartK k (stageT N k hkN m).r (stageT N k hkN m).R (one T) 0 b :=
    ⟨_, hT m, fun x _ v hv => ⟨v, hv, (stageT N k hkN m).refl x v⟩⟩
  refine (stageT N k hkN m).join ⟨0, le_rfl, b, hpart⟩ ?_
  intro a _ qa ha_lt z hz hc
  have hz_b : z < b := (hull_collapse_upgrade_iter hkj hjN ha_lt hb_lo hrb hc).2 hz
  exact ⟨0, qa, b, hz_b, hpart⟩

/-- **Top-Level Upgrade (`psiN N (N - 1) (capN N) → ΩN N`):** For every `N ≥ 2` and `k < N - 1`,
`MultiStrongK N k _ (psiN N (N - 1) (capN N)) T` upgrades directly to `MultiStrongK N k _ (ΩN N) T`. -/
theorem multiStrongK_upgrade_omegaN_top {N k : ℕ} (hN : 2 ≤ N) (hk : k < N - 1)
    {T : Tree (sig (k + 1))}
    (hT : MultiStrongK N k (by omega) (psiN N (N - 1) (capN N)) T) :
    MultiStrongK N k (by omega) (ΩN N) T := by
  have hspec := genPsi_spec (N - 1) [baseN N] (fsN N (N - 1)) (capN N) (baseN_lt_omegaN_succ (N - 1))
  have hup := multiStrongK_upgrade_omegaN_iter (N := N) (k := k) (j := N - 1)
    hk (by omega) hspec.1 hspec.2.2 hT
  have hN_eq : N - 1 + 1 = N := by omega
  rwa [hN_eq] at hup

/-- Exact equivalence at `N = 2, k = 0`: `MultiStrongK 2 0 _ (ΩN 2) T ↔ MultiStrongK 2 0 _ (psiN 2 1 (capN 2)) T`. -/
theorem multiStrongK_omegaN_two_iff_psiN_capN_two (T : Tree (sig 1)) :
    MultiStrongK 2 0 (by omega) (ΩN 2) T ↔
    MultiStrongK 2 0 (by omega) (psiN 2 1 (capN 2)) T := by
  constructor
  · intro h m
    have hspec := genPsi_spec 1 [baseN 2] (fsN 2 1) (capN 2) (baseN_lt_omegaN_succ 1)
    exact (stageT 2 0 (by omega) m).weaken (h m) le_rfl hspec.2.1.le
  · intro h
    exact multiStrongK_upgrade_omegaN_top (N := 2) (k := 0) (by omega) (by omega) h

/-- **Uniform `N ≥ 2` Step-B Reduction to `psiN N (N - 1) (capN N)`:**
For EVERY `N ≥ 2` and `n : ℕ`, `MultiStrongK N 0 _ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)`
unconditionally yields `StrongExtK N 0 _ (capN N) (pendingK 1 (n + 1) .z)` and
`index (level N) < fundamentalGain (n + 3)`. -/
theorem stepB_levelN_of_top_psiN_bridge {N n : ℕ} (hN : 2 ≤ N)
    (hbridge : MultiStrongK N 0 (by omega) (psiN N (N - 1) (capN N)) (pendingK 1 n .z)) :
    StrongExtK N 0 (by omega) (capN N) (pendingK 1 (n + 1) .z) ∧
    index (level N) < fundamentalGain (n + 3) := by
  have hΩN : MultiStrongK N 0 (by omega) (ΩN N) (pendingK 1 n .z) :=
    multiStrongK_upgrade_omegaN_top hN (by omega) hbridge
  have hcap : MultiStrongK N 0 (by omega) (capN N) (nodeF (seedK 1) .z (pendingK 1 n .z)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have heq : capN (m + 1) = Ordinal.nfp (fun x : O => ω ^ x) (ΩN (m + 1) + 1) := by
      simpa [capN, baseN] using epsilon_omegaN_succ_add_one m
    rw [heq]
    exact towerK hΩN
  have hstrong : StrongExtK N 0 (by omega) (capN N) (pendingK 1 (n + 1) .z) := by
    apply (stageT N 0 (by omega) 0).project (hcap 0)
    rintro x _ _ rfl
    refine ⟨_, rfl, ?_⟩
    rw [stageT_r]
    exact stageRel_nodeF_seedK_pendingK_le_succ 0 n x
  refine ⟨hstrong, ?_⟩
  have h1 : index (level N) ≤ psiN N 0 (capN N) := index_level_le_psiN (by omega)
  have h2 : psiN N 0 (capN N) ≤ evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) :=
    psiN_le_evalM_nodeF_pendingK_ext (N := N) (n := n + 1) (by omega) hstrong
  have h3 : evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) < evalM 0 (fundamentalTree (n + 3)) :=
    evalM_nodeF_pendingK_lt_fundamentalTree (n + 1)
  have h4 : evalM 0 (fundamentalTree (n + 3)) ≤ fundamentalGain (n + 3) := by
    rw [fundamentalGain_exact]
    exact evalM_zero_le_mass (fundamentalTree (n + 3))
  exact ((h1.trans h2).trans_lt h3).trans_le h4

/-- **Full `CONE` Down Reduction to `psiN N (N - 1) (capN N)` Bridge:**
Closes levels `0` and `1` unconditionally and reduces all `N ≥ 2` to the single-ordinal bridge
`MultiStrongK N 0 _ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)`. -/
theorem cone_down_of_top_psiN_bridge
    (hB : ∀ (N : ℕ) (hN : 2 ≤ N), ∃ n : ℕ,
      MultiStrongK N 0 (by omega) (psiN N (N - 1) (capN N)) (pendingK 1 n .z)) :
    ∀ k : ℕ, ∃ m : ℕ, index (level k) < fundamentalGain m := by
  intro k
  match k with
  | 0 =>
    have h01 : index (level 0) < index (level 1) :=
      (Ordinal.typein_lt_typein CutLt).2 (by
        change TLT [.D (.fin 0) [.D (.fin 1) []]] [.D (.fin 0) [.D (.fin 2) []]]
        exact (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inr ⟨rfl,
          (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inl
            ((OrdIdx.fin_lt_fin 1 2).2 (by omega)))))⟩))))
    exact ⟨2, h01.trans index_level_one_lt_fundamentalGain_two⟩
  | 1 =>
    exact ⟨2, index_level_one_lt_fundamentalGain_two⟩
  | N + 2 =>
    obtain ⟨n, hn⟩ := hB (N + 2) (by omega)
    exact ⟨n + 3, (stepB_levelN_of_top_psiN_bridge (by omega) hn).2⟩

end IteratedHullCollapse

/-! ### Section 11: Supremum Strength Functional `strM`, Exact Equivalence, and Structural Laws -/

section SupremumStrength

/-- Every level-`(k + 1)` tree dominates `.z` under `stageRel k`. -/
theorem stageRel_zero_le (k : ℕ) (x : Tree (sig k)) (T : Tree (sig (k + 1))) :
    stageRel k x .z T := by
  intro ds c q hx hc u hu
  induction T with
  | z => exact le_rfl
  | s T ih =>
    exact ih.trans (evalM_evalStage_lt_succ ds hx hc hu T).le
  | lim f ih =>
    rw [evalStage_lim, evalM_lim_tree]
    exact (ih 1).trans (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (f (n + 1)) x)) 0)
  | ask i f ih =>
    by_cases hi : i.val < (sig k).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [evalStage_ask_old]
      cases k with
      | zero => exact absurd j.isLt (by simp [sig])
      | succ k' =>
        rw [evalM_ask_tree]
        have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
        haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
          nonempty_above_evalM j.val 0 h0
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u .z x) ≤
            ⨅ y : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (f (cast (oldSlot_get j).symm (treeToSlot j y.val))) x) :=
          le_ciInf fun y => ih (cast (oldSlot_get j).symm (treeToSlot j y.val))
        exact hinf.trans (Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (f (cast (oldSlot_get j).symm (treeToSlot j y.val))) x))
          ⟨0, h0⟩)
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq
      rw [evalStage_ask_new]
      exact ih (cast (newSlot_get (sig k)).symm x)

/-- Every `T : Tree (sig (k + 1))` unconditionally satisfies `MultiStrongK N k hkN (ΩN (k + 1)) T`. -/
theorem multiStrongK_omegaN_all {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    MultiStrongK N k hkN (ΩN (k + 1)) T := by
  intro m
  apply (stageT N k hkN m).project (startK hkN m)
  rintro x _ v rfl
  refine ⟨.z, rfl, ?_⟩
  rw [stageT_r]
  exact stageRel_zero_le k x v

/-- Supremum multi-stage strength of `T : Tree (sig (k + 1))` below `ΩN (k + 2)`. -/
noncomputable def strM (N k : ℕ) (hkN : k < N) (T : Tree (sig (k + 1))) : O :=
  sSup {γ : O | γ < ΩN (k + 2) ∧ MultiStrongK N k hkN γ T}

theorem strM_le_omegaN {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    strM N k hkN T ≤ ΩN (k + 2) :=
  csSup_le ⟨ΩN (k + 1), omegaN_strictMono (Nat.lt_succ_self (k + 1)), multiStrongK_omegaN_all hkN T⟩
    (fun _ h => h.1.le)

theorem omegaN_succ_le_strM {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    ΩN (k + 1) ≤ strM N k hkN T :=
  le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩
    ⟨omegaN_strictMono (Nat.lt_succ_self (k + 1)), multiStrongK_omegaN_all hkN T⟩

/-- **Supremum Closure of `MultiStrongK`:** Every `T : Tree (sig (k + 1))` attains its own
supremum strength `strM N k hkN T` at every stage `m : ℕ`. -/
theorem multiStrongK_strM {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    MultiStrongK N k hkN (strM N k hkN T) T := by
  intro m
  have hbase : PartK k (stageT N k hkN m).r (stageT N k hkN m).R (one T) 0 (ΩN (k + 1)) :=
    ⟨one T, multiStrongK_omegaN_all hkN T m, fun x _ v hv => ⟨v, hv, (stageT N k hkN m).refl x v⟩⟩
  refine (stageT N k hkN m).join ⟨0, le_rfl, ΩN (k + 1), hbase⟩ ?_
  intro a _ qa _ z hz _
  have hne : {γ : O | γ < ΩN (k + 2) ∧ MultiStrongK N k hkN γ T}.Nonempty :=
    ⟨ΩN (k + 1), omegaN_strictMono (Nat.lt_succ_self (k + 1)), multiStrongK_omegaN_all hkN T⟩
  have hbdd : BddAbove {γ : O | γ < ΩN (k + 2) ∧ MultiStrongK N k hkN γ T} :=
    ⟨ΩN (k + 2), fun _ h => h.1.le⟩
  obtain ⟨γ, ⟨_, hγ⟩, hzγ⟩ := (lt_csSup_iff hbdd hne).mp hz
  exact ⟨0, qa, γ, hzγ, one T, hγ m, fun x _ v hv => ⟨v, hv, (stageT N k hkN m).refl x v⟩⟩

/-- **Exact Characterization of `MultiStrongK` Below `ΩN (k + 2)`:**
For every `γ < ΩN (k + 2)`, `MultiStrongK N k hkN γ T ↔ γ ≤ strM N k hkN T`. -/
theorem multiStrongK_iff_le_strM {N k : ℕ} (hkN : k < N) {γ : O} (hγ : γ < ΩN (k + 2))
    (T : Tree (sig (k + 1))) :
    MultiStrongK N k hkN γ T ↔ γ ≤ strM N k hkN T := by
  constructor
  · intro h
    exact le_csSup ⟨ΩN (k + 2), fun _ h' => h'.1.le⟩ ⟨hγ, h⟩
  · intro hle m
    exact (stageT N k hkN m).weaken (multiStrongK_strM hkN T m) le_rfl hle

/-- Monotonicity of `strM` under universal `stageRel k` domination. -/
theorem strM_mono_stageRel {N k : ℕ} (hkN : k < N) {T₁ T₂ : Tree (sig (k + 1))}
    (h : ∀ x : Tree (sig k), stageRel k x T₁ T₂) :
    strM N k hkN T₁ ≤ strM N k hkN T₂ := by
  have hne : {γ : O | γ < ΩN (k + 2) ∧ MultiStrongK N k hkN γ T₁}.Nonempty :=
    ⟨ΩN (k + 1), omegaN_strictMono (Nat.lt_succ_self (k + 1)), multiStrongK_omegaN_all hkN T₁⟩
  refine csSup_le hne ?_
  rintro γ ⟨hγlt, hγ⟩
  refine le_csSup ⟨ΩN (k + 2), fun _ h' => h'.1.le⟩ ⟨hγlt, fun m => ?_⟩
  apply (stageT N k hkN m).project (hγ m)
  rintro x _ _ rfl
  refine ⟨T₁, rfl, ?_⟩
  rw [stageT_r]
  exact h x

/-- `seedK (k + 1)` boosts `strM` by at least `t ↦ bill t t` whenever `strM N k hkN T < ΩN (k + 2)`. -/
theorem strM_seedK_ge {N k : ℕ} (hkN : k < N) {T : Tree (sig (k + 1))}
    (hlt : strM N k hkN T < ΩN (k + 2)) :
    bill (strM N k hkN T) (strM N k hkN T) ≤ strM N k hkN (seedK (k + 1) T) := by
  have hbill_lt : bill (strM N k hkN T) (strM N k hkN T) < ΩN (k + 2) :=
    omegaN_succ_add hlt (omegaN_succ_pow hlt)
  exact (multiStrongK_iff_le_strM hkN hbill_lt _).mp (boostK (multiStrongK_strM hkN T))

/-- `nodeF (seedK (k + 1)) .z` boosts `strM` to at least `nfp (ω^·) (strM + 1)` whenever
`strM N k hkN T < ΩN (k + 2)`. -/
theorem strM_nodeF_seedK_ge {N k : ℕ} (hkN : k < N) {T : Tree (sig (k + 1))}
    (hlt : strM N k hkN T < ΩN (k + 2)) :
    Ordinal.nfp (fun x : O => ω ^ x) (strM N k hkN T + 1) ≤
      strM N k hkN (nodeF (seedK (k + 1)) .z T) := by
  have hiter : ∀ n : ℕ, (fun x : O => ω ^ x)^[n] (strM N k hkN T + 1) < ΩN (k + 2) := by
    intro n
    induction n with
    | zero => exact omegaN_succ_succ hlt
    | succ n ih => rw [Function.iterate_succ_apply']; exact omegaN_succ_pow ih
  have hnfp_lt : Ordinal.nfp (fun x : O => ω ^ x) (strM N k hkN T + 1) < ΩN (k + 2) := by
    have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 2 : ℕ) : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat]
      exact aleph0_lt_aleph_succ (k + 1)
    exact (Ordinal.nfp_le fun n => Ordinal.le_iSup (fun m => (fun x : O => ω ^ x)^[m] (strM N k hkN T + 1)) n).trans_lt
      (iSup_lt_omegaN_succ hnat hiter)
  exact (multiStrongK_iff_le_strM hkN hnfp_lt _).mp (towerK (multiStrongK_strM hkN T))

end SupremumStrength

/-! ### Section 12: Family-Level `MultiStrongKF`, `boostKF`, `towerKF`, and Level-0 `psiN` Join Criterion -/

section FamilyMultiStrong

/-- Family-level multi-stage strength at level `k < N` and floor `p`. -/
def MultiStrongKF (N k : ℕ) (hkN : k < N) (p α : O) (P : Fam (Tree (sig (k + 1)))) : Prop :=
  ∀ m : ℕ, (stageT N k hkN m).R p α P

/-- Family-level `boostK`: `seedK (k + 1)` boosts `MultiStrongKF p t P` to `bill t t`. -/
theorem boostKF {N k : ℕ} {hkN : k < N} {p t : O} {P : Fam (Tree (sig (k + 1)))}
    (d : MultiStrongKF N k hkN p t P) :
    MultiStrongKF N k hkN p (bill t t) (fun w => ∃ u, P u ∧ w = seedK (k + 1) u) := by
  intro m
  apply (stageT N k hkN m).project (d (m + 1) le_rfl (d m))
  rintro x _ _ ⟨u, hu, rfl⟩
  exact ⟨_, ⟨u, hu, u, hu, rfl⟩, (stageT N k hkN m).refl x _⟩

/-- Family-level `towerK`: `nodeF (seedK (k + 1)) .z` boosts `MultiStrongKF p t P` to
`nfp (ω^·) (t + 1)`. -/
theorem towerKF {N k : ℕ} {hkN : k < N} {p t : O} {P : Fam (Tree (sig (k + 1)))}
    (d : MultiStrongKF N k hkN p t P) :
    MultiStrongKF N k hkN p (Ordinal.nfp (fun x : O => ω ^ x) (t + 1))
      (fun w => ∃ u, P u ∧ w = nodeF (seedK (k + 1)) .z u) := by
  let f : O → O := fun s => bill s s
  have aux (j : ℕ) : MultiStrongKF N k hkN p (f^[j] t)
      (fun w => ∃ u, P u ∧ w = (seedK (k + 1))^[j] u) := by
    induction j with
    | zero =>
      intro m
      apply (stageT N k hkN m).project (d m)
      rintro x _ w ⟨u, hu, rfl⟩
      exact ⟨w, hu, (stageT N k hkN m).refl x _⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      intro m
      apply (stageT N k hkN m).project (boostKF ih m)
      rintro x _ w ⟨u, hu, rfl⟩
      refine ⟨seedK (k + 1) ((seedK (k + 1))^[j] u), ⟨(seedK (k + 1))^[j] u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
      rw [Function.iterate_succ_apply']
      exact (stageT N k hkN m).refl x _
  intro m
  have hsub (n : ℕ) : PartK k (stageT N k hkN m).r (stageT N k hkN m).R
      (fun w => ∃ u, P u ∧ w = nodeF (seedK (k + 1)) .z u) p (f^[2 ^ (n + 1)] t) := by
    refine ⟨_, aux (2 ^ (n + 1)) m, ?_⟩
    rintro x _ _ ⟨u, hu, rfl⟩
    refine ⟨dy (seedK (k + 1)) u (n + 1), ⟨u, hu, rfl⟩, ?_⟩
    rw [stageT_r]
    intro ds c _ _ _ u₀ _
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u₀ (dy (seedK (k + 1)) u (j + 1)) x)) n
  refine (stageT N k hkN m).join ⟨p, le_rfl, _, hsub 0⟩ ?_
  intro a _ pa _ z hz _
  have hinc : StrictMono (fun n : ℕ => f^[n] t) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have hcof : ∃ n : ℕ, z < f^[2 ^ (n + 1)] t := by
    by_contra! hb
    apply hz.not_ge
    apply Ordinal.nfp_le
    intro n
    have hm : (fun x : O => ω ^ x)^[n] (t + 1) ≤ f^[n + 1] t := by
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id_eq, f, bill]
        exact add_le_add le_rfl (by simpa using Order.add_one_le_of_lt (opow_pos t omega0_pos))
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
        exact (opow_le_opow_right omega0_pos ih).trans le_add_self
    have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    exact hm.trans ((hinc.monotone hlt.le).trans (hb n))
  obtain ⟨n, hn⟩ := hcof
  exact ⟨p, pa, _, hn, hsub n⟩

/-- **Level-0 `psiN` Hull Join Criterion (`N = 2, k = 0`):**
To establish `MultiStrongK 2 0 _ (psiN 2 1 α) T`, it suffices to supply an epsilon-number
`PartK` witness `w > psiN 2 1 x` below each `a < ΩN 1` (`E a`) for every `x < α` in
`GenHull [baseN 2] (fsN 2 0) a`. -/
theorem multiStrongK_psiN_join {α : O} {T : Tree (sig 1)}
    (h : ∀ (m : ℕ) (a : O), E a → 0 < a → a < ΩN 1 → ∀ x < α,
      GenHull [baseN 2] (fsN 2 0) a x →
      ∃ q < a, ∃ w, E w ∧ psiN 2 1 x < w ∧
        PartK 0 (stageT 2 0 (by omega) m).r (stageT 2 0 (by omega) m).R (one T) q w) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 α) T := by
  intro m
  have hbase : PartK 0 (stageT 2 0 (by omega) m).r (stageT 2 0 (by omega) m).R (one T) 0 (ΩN 1) :=
    ⟨one T, multiStrongK_omegaN_all (N := 2) (k := 0) (by omega) T m,
      fun x _ v hv => ⟨v, hv, (stageT 2 0 (by omega) m).refl x v⟩⟩
  refine (stageT 2 0 (by omega) m).join ⟨0, le_rfl, ΩN 1, hbase⟩ ?_
  intro a ea qa ha_lt z hz hc
  have hpsi_lt_om2 : psiN 2 1 α < ΩN 2 :=
    (genPsi_spec 1 [baseN 2] (fsN 2 1) α (baseN_lt_omegaN_succ 1)).2.1
  have hrec : ∀ {z : O}, GenHull [baseN 2] (fsN 2 0) a z → z < psiN 2 1 α →
      ∃ q < a, ∃ w, E w ∧ z < w ∧
        PartK 0 (stageT 2 0 (by omega) m).r (stageT 2 0 (by omega) m).R (one T) q w := by
    intro z hc
    induction hc with
    | @old z hz_a =>
      intro _
      exact ⟨0, qa, ΩN 1, omegaN_succ_E 0, hz_a.trans ha_lt, hbase⟩
    | @c c hc =>
      intro hlt
      simp only [List.mem_singleton] at hc
      subst hc
      exact False.elim (hlt.not_ge hpsi_lt_om2.le)
    | @add x y _ _ ihx ihy =>
      intro hlt
      obtain ⟨q₁, hq₁, w₁, ew₁, hxw₁, hp₁⟩ := ihx (le_self_add.trans_lt hlt)
      obtain ⟨q₂, hq₂, w₂, ew₂, hyw₂, hp₂⟩ := ihy (le_add_self.trans_lt hlt)
      rcases le_total w₁ w₂ with h12 | h21
      · refine ⟨max q₁ q₂, max_lt hq₁ hq₂, w₂, ew₂, plus ew₂ (hxw₁.trans_le h12) hyw₂, ?_⟩
        obtain ⟨L, hL, hdrop⟩ := hp₂
        exact ⟨L, (stageT 2 0 (by omega) m).weaken hL (le_max_right ..) le_rfl,
          fun x hx v hv => hdrop ((le_max_right ..).trans hx) hv⟩
      · refine ⟨max q₁ q₂, max_lt hq₁ hq₂, w₁, ew₁, plus ew₁ hxw₁ (hyw₂.trans_le h21), ?_⟩
        obtain ⟨L, hL, hdrop⟩ := hp₁
        exact ⟨L, (stageT 2 0 (by omega) m).weaken hL (le_max_left ..) le_rfl,
          fun x hx v hv => hdrop ((le_max_left ..).trans hx) hv⟩
    | @exp x _ ihx =>
      intro hlt
      obtain ⟨q₁, hq₁, w₁, ew₁, hxw₁, hp₁⟩ := ihx ((right_le_opow _ one_lt_omega0).trans_lt hlt)
      exact ⟨q₁, hq₁, w₁, ew₁, pow ew₁ hxw₁, hp₁⟩
    | @app f x hf hx _ =>
      intro hlt
      have hf_eq : f = psiN 2 1 := by
        have hfs : fsN 2 0 = [psiN 2 1] := rfl
        rw [hfs, List.mem_singleton] at hf
        exact hf
      subst hf_eq
      have hx_lt : x < α := by
        by_contra! hge
        have hspec := genPsi_spec 1 [baseN 2] (fsN 2 1) x (baseN_lt_omegaN_succ 1)
        exact hlt.not_ge (genPsi_le hspec.1 (hspec.2.2.down hge))
      exact h m a ea qa ha_lt x hx_lt hx
  obtain ⟨q, hq, w, _, hzw, hp⟩ := hrec hc hz
  exact ⟨q, hq, w, hzw, hp⟩

end FamilyMultiStrong

/-! ### Section 13: Refutation of Pointwise `.ask`-Diagonalization (Exact Obstruction Theorem) -/

section PointwiseAskObstruction

/-- Explicit counterexample family `g_z : U (sig 0)` demonstrating that `BaseK N 0 0 t` is NOT
preserved under pointwise diagonalization `x ↦ g_x x`: for ANY `h` with `BaseK N 0 0 t (one h)`,
setting `g_z x = if evalM 0 x = evalM 0 z then .s x else h x` satisfies `BaseK N 0 0 t (one (g_z))`
for every `z : Tree (sig 0)`, yet its diagonal `fun x => g_x x` equals `Tree.s` and fails
`BaseK N 0 0 t`. -/
theorem not_baseK_pointwise_diagonal {N : ℕ} {t : O} {h : U (sig 0)}
    (hh : BaseK N 0 0 t (one h)) :
    ∃ g : Tree (sig 0) → U (sig 0),
      (∀ w : Tree (sig 0), BaseK N 0 0 t (one (g w))) ∧
      ¬ BaseK N 0 0 t (one (fun x => g x x)) := by
  classical
  let g : Tree (sig 0) → U (sig 0) :=
    fun w x => if evalM 0 x = evalM 0 w then .s x else h x
  refine ⟨g, ?_, ?_⟩
  · intro w
    constructor
    · rintro _ rfl x _
      dsimp only [g]
      split_ifs
      · rw [evalM_succ_tree]; exact lt_add_one _
      · exact hh.1 rfl (zero_le (a := _))
    · intro a pa ha_lt hcof
      apply hh.2 pa ha_lt
      intro y hya
      by_cases hwa : evalM 0 w + 1 < a
      · obtain ⟨_, rfl, x, hx, hgx⟩ := hcof (max y (evalM 0 w + 1)) (max_lt hya hwa)
        have hne : evalM 0 x ≠ evalM 0 w := by
          intro heq
          have h1 : evalM 0 w + 1 ≤ evalM 0 w := heq ▸ (le_max_right y (evalM 0 w + 1)).trans hx
          exact (lt_add_one (evalM 0 w)).not_ge h1
        have hgeq : g w x = h x := if_neg hne
        exact ⟨h, rfl, x, (le_max_left y (evalM 0 w + 1)).trans hx, hgeq ▸ hgx⟩
      · have hle : a ≤ evalM 0 w + 1 := not_lt.mp hwa
        have hlt_or_eq := lt_or_eq_of_le hle
        rcases hlt_or_eq with hlt_a | rfl
        · have haw : a ≤ evalM 0 w := Order.le_of_lt_add_one hlt_a
          obtain ⟨_, rfl, x, hx, hgx⟩ := hcof y hya
          have hx_lt_gx : evalM 0 x < evalM 0 (g w x) := by
            dsimp only [g]
            split_ifs
            · rw [evalM_succ_tree]; exact lt_add_one _
            · exact hh.1 rfl (zero_le (a := _))
          have hne : evalM 0 x ≠ evalM 0 w := (hx_lt_gx.trans (hgx.trans_le haw)).ne
          have hgeq : g w x = h x := if_neg hne
          exact ⟨h, rfl, x, hx, hgeq ▸ hgx⟩
        · obtain ⟨_, rfl, x, hx, hgx⟩ := hcof (evalM 0 w) (lt_add_one (evalM 0 w))
          have hx_lt_gx : evalM 0 x < evalM 0 (g w x) := by
            dsimp only [g]
            split_ifs
            · rw [evalM_succ_tree]; exact lt_add_one _
            · exact hh.1 rfl (zero_le (a := _))
          have hlt_w : evalM 0 x < evalM 0 w :=
            lt_of_lt_of_le hx_lt_gx (Order.le_of_lt_add_one hgx)
          exact False.elim (hlt_w.not_ge hx)
  · intro hdiag
    have hdiag_eq : (fun x => g x x) = Tree.s := by
      funext x
      dsimp only [g]
      rw [if_pos rfl]
    have hiter : ∀ n : ℕ, evalM 0 ((Tree.s)^[n] .z) = (n : O) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', evalM_succ_tree, ih, Nat.cast_succ]
    have hcof_om : CofK 0 (one (fun x => g x x)) ω := by
      intro y hy
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hy
      refine ⟨fun x => g x x, rfl, (Tree.s)^[n] .z, (hiter n).ge, ?_⟩
      rw [hdiag_eq, evalM_succ_tree, hiter n]
      simpa [Nat.cast_succ] using Ordinal.natCast_lt_omega0 (n + 1)
    have href : GenReflect [baseN N] (fsN N 0) ω t :=
      hdiag.2 omega0_pos (omega0_lt_omegaN_succ 0) hcof_om
    have hE : ω ^ ω = ω := href.e
    have hlt : ω < ω ^ ω := by
      calc ω = ω ^ (1 : O) := (opow_one ω).symm
        _ < ω ^ ω := (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
    exact hlt.ne hE.symm

/-- Corollary instantiated at `h = seedK 0` (rank `0`) for every `N : ℕ`. -/
theorem not_baseK_pointwise_diagonal_seedK (N : ℕ) :
    ∃ g : Tree (sig 0) → U (sig 0),
      (∀ w : Tree (sig 0), BaseK N 0 0 0 (one (g w))) ∧
      ¬ BaseK N 0 0 0 (one (fun x => g x x)) :=
  not_baseK_pointwise_diagonal (seedK_base N 0)

end PointwiseAskObstruction

section SanityChecks

theorem r1_cone_down_bridge_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) := by
  decide

end SanityChecks

#print axioms hull_collapse_upgrade_iter
#print axioms multiStrongK_upgrade_omegaN_iter
#print axioms multiStrongK_upgrade_omegaN_top
#print axioms multiStrongK_omegaN_two_iff_psiN_capN_two
#print axioms stepB_levelN_of_top_psiN_bridge
#print axioms cone_down_of_top_psiN_bridge
#print axioms stageRel_zero_le
#print axioms multiStrongK_omegaN_all
#print axioms strM_le_omegaN
#print axioms omegaN_succ_le_strM
#print axioms multiStrongK_strM
#print axioms multiStrongK_iff_le_strM
#print axioms strM_mono_stageRel
#print axioms strM_seedK_ge
#print axioms strM_nodeF_seedK_ge
#print axioms boostKF
#print axioms towerKF
#print axioms multiStrongK_psiN_join
#print axioms not_baseK_pointwise_diagonal
#print axioms not_baseK_pointwise_diagonal_seedK
#print axioms r1_cone_down_bridge_check

end LogicUnity.CrossRepo.ConeDownCrossLevelBridge

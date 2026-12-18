import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.DotConeCompactRankEndpoint
import LogicUnity.CrossRepo.O14Gain2Exact
import R1Calculator

/-!
# CONE (Down Direction), Step A: Uniform `muK` Ranking at All Levels and `fundamentalTree` Domination

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction:
`∀ n, ∃ m, index (level n) < fundamentalGain m`) by unconditionally closing **Step A** of
`2026-12-18-ConeDownBuchholzInterp.lean` in ZFC (reusing its self-contained Sections 1–4 engine
under namespace `LogicUnity.CrossRepo.ConeDownStepA` so this file compiles standalone against the
repository as it is):

- **Section 5 (Step A1 — Uniform `groveK`, `muK` ranking, and `stemsK` across all `k < N`):**
  Proves `SchemeK N k (groundK N k) (algsK k).f` (`groveK_algsK`),
  `(bodiesK N k hkN).R 0 (ΩN (k + 1)) (one (muK k))` (`muK_rank`), and
  `SchemeK N k (bodiesK N k hkN) (algsK k).b` (`stemsK_algsK`) uniformly for every `N, k : ℕ`.
- **Section 6 (Step A2 — `pendingK` base bounds, `fundamentalTree` domination, and tightened reduction):**
  Proves `evalM k (c u x) + 1 ≤ evalM k (readScoped (zeroK k) c T u x)`, `pendingK_base`,
  `evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) < evalM 0 (pendingK 0 (n + 2) .z) ≤ evalM 0 (fundamentalTree (n + 2))`,
  and reduces full `CONE` Down (`∀ n, ∃ m, index (level n) < fundamentalGain m`) strictly to **Step B**
  alone (`∀ N ≥ 1, ∃ n, StrongK N 0 _ (capN N) (pendingK 1 n .z)`).
- **Section 7:** `R1Calculator` `< ε₀` kernel checks (`by decide`) and `#print axioms`.
-/

namespace LogicUnity.CrossRepo.ConeDownStepA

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

/-! ### Section 7: `R1Calculator` `< ε₀` Sanity Check and `#print axioms` -/

section R1Check

theorem r1_cone_down_step_a_check :
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) := by
  decide

end R1Check

#print axioms evalM_nodeF_zero_le
#print axioms evalM_algsK_f_ge_nodeF_zero
#print axioms groveK_nodeF
#print axioms groveK_algsK
#print axioms muK_rank
#print axioms evalM_nodeB_ge
#print axioms evalM_algsK_b_ge
#print axioms evalM_zeroK_ge
#print axioms evalM_readScoped_ge
#print axioms evalM_pendingK_lt_succ
#print axioms pendingK_base
#print axioms psiN_le_evalM_nodeF_pendingK
#print axioms evalM_nodeF_pendingK_lt_next
#print axioms evalM_nodeF_pendingK_lt_fundamentalTree
#print axioms cone_down_of_strongK_pendingK
#print axioms r1_cone_down_step_a_check

end LogicUnity.CrossRepo.ConeDownStepA

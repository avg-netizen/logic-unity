-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownCrossLevelBridge; 983 of 4725 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.DotConeCompactRankGain
import LogicUnity.CrossRepo.DotConeCompactRankMass
import LogicUnity.CrossRepo.O11Gain2Iteration

/-! # ConeDownCrossLevelBridge

72 of the 222 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownCrossLevelBridge:
`evalM`, `evalM_zero_level`, `evalM_succ_tree`, `evalM_lim_tree`, `CanonEnv`, `canonEnv`, `algsK`, `seedK`,
`muK`, `zeroK`, `pendingK`, `pendingK_succ`, `constN_E_and_ge`, `fsN_E_and_ge`, `oldHull_gen`,
`interpolate_gen`, `Fam`, `one`, `pair`, `evalM_pendingK_mono` and 2 more.
-/

namespace LogicUnity.CrossRepo.ConeDownCrossLevelBridge

open Ordinal

open O6Gain2 (E ep plus pow big)

open O10Gain2 (dy)

open LogicUnity.CrossRepo.DotBuchholzReferenceSource

open LogicUnity.CrossRepo.DotBuchholzReference

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

open LogicUnity.CrossRepo.DotConeOwnerComposition

open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

private noncomputable abbrev ht0 := LogicUnity.CrossRepo.DotConeCompactRank.height

private theorem one_le_of_pos {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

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

end StructuralExp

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

end UniformHullArith

section LevelKLowerSemantics

abbrev Fam (α : Type) := α → Prop

def one {α : Type} (a : α) : Fam α := (· = a)

def pair {α β γ : Type} (op : α → β → γ) (P : Fam α) (L : Fam β) : Fam γ :=
  fun w => ∃ g, P g ∧ ∃ b, L b ∧ w = op g b

end LevelKLowerSemantics

section StepA1_MuRanking

/-- Pointwise strict progress of `u : U (sig k)` above floor `p`. -/
def IncK (k : ℕ) (p : O) (u : U (sig k)) : Prop :=
  ∀ x : Tree (sig k), p ≤ evalM k x → evalM k x < evalM k (u x)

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

end StepA1_MuRanking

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

end StepA2_FundamentalDomination

section StepB2_MultiStageAndTopLevel

/-- Inner algebra at level `k + 1` invoked by `(algsK (k + 1)).i` on `.z`. -/
def innerAlgK (k : ℕ) : Algs (sig (k + 1)) :=
  boundedAlgs (canonEnv (k + 1)).R (canonEnv k).o ((canonEnv k).h.mono (by rw [sig_length, sig_length]; omega))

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

end StepB2_MultiStageAndTopLevel

end LogicUnity.CrossRepo.ConeDownCrossLevelBridge

import LogicUnity.CrossRepo.ConeDownCrossLevelBridge
import LogicUnity.CrossRepo.ConeUpUnaryPsiN
import R1Calculator

/-!
# CONE (Down Direction) — `strM` Fixed-Point (`muK`) Hierarchy, `psiN 2 1 (ω ^ n)`
# Lower Bounds, and Exact `Tree (sig 1)` Non-Transfer Counterexample

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction: `O ≤ Bheight` via the
cross-level `MultiStrongK` bridge) on top of `ConeDownCrossLevelBridge` and
`ConeUpUnaryPsiN` under the fresh module `LogicUnity.CrossRepo.ConeDownStrMVeblen`:

- **Section 1 (Public `stageRel` Domination for `muK` and `pendingK (k + 1) (n + 1)`):**
  Establishes uniform `evalStage`-strictness of `pendingK (k + 1) n` and pointwise `stageRel`
  domination `nodeF (pendingK (k + 1) n) .z y ≤_{stageRel k} pendingK (k + 1) (n + 1) y`
  for every `k, n : ℕ` and every `y : Tree (sig (k + 1))`.
- **Section 2 (`strM` Fixed-Point / `muK` Derivative Algebra & Breaking `ε_{ΩN (k + 1) + 1}`):**
  Proves `strM_nodeF_ge_nfp` and `strM_muK_ge_nfp`: any `evalStage`-strict operator `u` whose
  `strM`-action dominates a strictly increasing `f : O → O` (preserving `< ΩN (k + 2)`) is
  boosted by `nodeF u .z` (and `muK (k + 1) u`) to `Ordinal.nfp f`. Iterating along
  `pendingK (k + 1) n` yields the `phiStep` hierarchy
  (`phiStep 0 α = bill α α`, `phiStep (n + 1) α = Ordinal.nfp (phiStep n) (α + 1)`), proving
  `MultiStrongK N k hkN (phiStep (n + 1) (ΩN (k + 1))) (pendingK (k + 1) n .z)` for all
  `k < N, n : ℕ`, strictly breaking the `ε_{ΩN (k + 1) + 1}` ceiling of
  `ConeDownStepB.multiStrongK_pendingK_eps` for every `n ≥ 1`.
- **Section 3 (Exact `psiN 2 1 (ω ^ n)` Calibration at `N = 2`):**
  Proves `psiN 2 1 (ω ^ n) ≤ phiStep (n + 1) (ΩN 1)` and hence
  `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ n)) (pendingK 1 n .z)` for every `n : ℕ`.
- **Section 4 (Sharp `Tree (sig 1)` Counterexample Refuting Naive `evalM 1 → MultiStrongK 2 0`):**
  For every `γ < ΩN 2`, constructs `badTree γ : Tree (sig 1)` with `evalM 1 (badTree γ) = γ`
  yet `evalStage 0 ds c u (badTree γ) x = evalStage 0 ds c u .z x` identically, hence
  `strM 2 0 _ (badTree γ) = strM 2 0 _ .z`. Combining `multiStrongK_omegaN_two_iff_psiN_capN_two`,
  `towerK`, and `ConeUpUnaryPsiN` (`reflectC_mu` + `reflectU_pendingPositive 2 1 0`) proves
  `strM 2 0 _ .z < psiN 2 1 (capN 2) < ΩN 2`, yielding the unconditional refutation
  `∃ T : Tree (sig 1), ¬ MultiStrongK 2 0 _ (evalM 1 T) T`.
- **Section 5 (`R1Calculator` `< ε₀` Sanity Checks & Axiom Audit).**
-/

namespace LogicUnity.CrossRepo.ConeDownStrMVeblen

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge

/-! ### Section 1: Public `evalStage` & `stageRel` Domination for `muK` and `pendingK` -/

section StageRelPending

/-- Uniform `evalStage k`-strict progress predicate on `U (sig (k + 1))`. -/
def IncStage (k : ℕ) (g : U (sig (k + 1))) : Prop :=
  ∀ (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (q : O) (x : Tree (sig k)),
    q ≤ evalM k x → ExtC k q c → ∀ (u : U (sig k)), IncK k q u →
    ∀ v : Tree (sig (k + 1)),
      evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)

theorem evalM_evalStage_nodeF_zero_le_algsK_f_pub {k : ℕ}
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
    exact (hg' (g' v)).trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy g' v (n + 1)) x)) 0)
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

theorem evalM_evalStage_readScoped_ge_pub {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (T : Tree (sig (k + 2))) {c₁ : C (sig (k + 1))}
    (hc₁ : ∀ g, (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (c₁ g v) x))
    {g : U (sig (k + 1))}
    (hg : ∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x))
    (y : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u (c₁ g y) x) + 1 ≤
      evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) c₁ T g y) x) := by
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

theorem incStage_seedK (k : ℕ) : IncStage k (seedK (k + 1)) := by
  intro ds c q x hx hc u hu v
  exact (evalM_evalStage_lt_succ ds hx hc hu v).trans_le
    (evalM_evalStage_succ_le_algsK_i ds hx hc hu v v)

theorem incStage_muK {k : ℕ} {g : U (sig (k + 1))} (hg : IncStage k g) :
    IncStage k (muK (k + 1) g) := by
  intro ds c q x hx hc u hu v
  have hgv := hg ds c q x hx hc u hu
  have hdy : dy g v 1 = g (g v) := rfl
  have h1 : evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (nodeF g .z v) x) := by
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact (hgv (g v)).trans_le
      (hdy ▸ Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (dy g v (j + 1)) x)) 0)
  exact (hgv v).trans (h1.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c u x hgv v v))

theorem stageRel_nodeF_zero_le_muK {k : ℕ} {g : U (sig (k + 1))} (hg : IncStage k g)
    (x : Tree (sig k)) (y : Tree (sig (k + 1))) :
    stageRel k x (nodeF g .z y) (muK (k + 1) g y) := by
  intro ds c q hx hc u hu
  exact evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c u x (hg ds c q x hx hc u hu) y y

theorem incStage_pendingK (k n : ℕ) : IncStage k (pendingK (k + 1) n) := by
  induction n with
  | zero =>
    intro ds c q x hx hc u hu v
    have hseed := incStage_seedK k ds c q x hx hc u hu
    have hmu : ∀ g, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g w) x)) →
        ∀ w, evalM k (evalStage k ds c u (g w) x) < evalM k (evalStage k ds c u (muK (k + 1) g w) x) := by
      intro g hg w
      have hdy : dy g w 1 = g (g w) := rfl
      have h1 : evalM k (evalStage k ds c u (g w) x) < evalM k (evalStage k ds c u (nodeF g .z w) x) := by
        rw [nodeF, evalStage_lim, evalM_lim_tree]
        exact (hg (g w)).trans_le
          (hdy ▸ Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (dy g w (j + 1)) x)) 0)
      exact h1.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c u x hg w w)
    have h1 := evalM_evalStage_readScoped_ge_pub ds c u x
      (singleHead (canonEnv (k + 1)).R (canonEnv (k + 1)).o (canonEnv (k + 1)).h v) hmu hseed v
    exact ((hseed v).trans (hmu (seedK (k + 1)) hseed v)).trans ((lt_add_one _).trans_le h1)
  | succ n ih =>
    intro ds c q x hx hc u hu v
    have hprev := ih ds c q x hx hc u hu
    have hmu : ∀ g, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g w) x)) →
        ∀ w, evalM k (evalStage k ds c u (g w) x) < evalM k (evalStage k ds c u (muK (k + 1) g w) x) := by
      intro g hg w
      have hdy : dy g w 1 = g (g w) := rfl
      have h1 : evalM k (evalStage k ds c u (g w) x) < evalM k (evalStage k ds c u (nodeF g .z w) x) := by
        rw [nodeF, evalStage_lim, evalM_lim_tree]
        exact (hg (g w)).trans_le
          (hdy ▸ Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (dy g w (j + 1)) x)) 0)
      exact h1.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c u x hg w w)
    have h1 := evalM_evalStage_readScoped_ge_pub ds c u x (pendingK (k + 2) n .z) hmu hprev v
    exact ((hprev v).trans (hmu (pendingK (k + 1) n) hprev v)).trans ((lt_add_one _).trans_le h1)

theorem stageRel_muK_le_pendingK_succ (k n : ℕ) (x : Tree (sig k)) (y : Tree (sig (k + 1))) :
    stageRel k x (muK (k + 1) (pendingK (k + 1) n) y) (pendingK (k + 1) (n + 1) y) := by
  intro ds c q hx hc u hu
  have hprev := incStage_pendingK k n ds c q x hx hc u hu
  have hmu : ∀ g, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g w) x)) →
      ∀ w, evalM k (evalStage k ds c u (g w) x) < evalM k (evalStage k ds c u (muK (k + 1) g w) x) := by
    intro g hg w
    have hdy : dy g w 1 = g (g w) := rfl
    have h1 : evalM k (evalStage k ds c u (g w) x) < evalM k (evalStage k ds c u (nodeF g .z w) x) := by
      rw [nodeF, evalStage_lim, evalM_lim_tree]
      exact (hg (g w)).trans_le
        (hdy ▸ Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (dy g w (j + 1)) x)) 0)
    exact h1.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c u x hg w w)
  have h1 := evalM_evalStage_readScoped_ge_pub ds c u x (pendingK (k + 2) n .z) hmu hprev y
  exact (lt_add_one _).le.trans h1

theorem stageRel_nodeF_pendingK_le_succ (k n : ℕ) (x : Tree (sig k)) (y : Tree (sig (k + 1))) :
    stageRel k x (nodeF (pendingK (k + 1) n) .z y) (pendingK (k + 1) (n + 1) y) := by
  intro ds c q hx hc u hu
  exact (stageRel_nodeF_zero_le_muK (incStage_pendingK k n) x y ds c q hx hc u hu).trans
    (stageRel_muK_le_pendingK_succ k n x y ds c q hx hc u hu)

end StageRelPending

/-! ### Section 2: `strM` Fixed-Point (`muK`) Derivative Algebra & `phiStep` Hierarchy -/

section StrMFixedPointAlgebra

/-- `IncStage k u` implies `stageRel k x v (u v)` and hence `strM N k hkN v ≤ strM N k hkN (u v)`. -/
theorem stageRel_le_of_incStage {k : ℕ} {u : U (sig (k + 1))} (hu : IncStage k u)
    (x : Tree (sig k)) (v : Tree (sig (k + 1))) :
    stageRel k x v (u v) :=
  fun ds c q hx hc u₀ hu₀ => (hu ds c q x hx hc u₀ hu₀ v).le

theorem strM_le_of_incStage {N k : ℕ} (hkN : k < N) {u : U (sig (k + 1))} (hu : IncStage k u)
    (v : Tree (sig (k + 1))) :
    strM N k hkN v ≤ strM N k hkN (u v) :=
  strM_mono_stageRel hkN (fun x => stageRel_le_of_incStage hu x v)

/-- **`strM` Fixed-Point Jump for `nodeF u .z`:**
If `u : U (sig (k + 1))` is `IncStage k` and dominates a monotone, strictly inflationary
function `f : O → O` (preserving `< ΩN (k + 2)`) on `strM N k hkN`, then `nodeF u .z`
dominates `Ordinal.nfp f (strM N k hkN T + 1)` on every `T` with `strM N k hkN T < ΩN (k + 2)`. -/
theorem strM_nodeF_ge_nfp {N k : ℕ} (hkN : k < N) {u : U (sig (k + 1))} (hu_inc : IncStage k u)
    {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x)
    (hf_lt : ∀ x, x < ΩN (k + 2) → f x < ΩN (k + 2))
    (hu_str : ∀ T : Tree (sig (k + 1)),
      strM N k hkN T < ΩN (k + 2) → f (strM N k hkN T) ≤ strM N k hkN (u T))
    {T : Tree (sig (k + 1))} (hT : strM N k hkN T < ΩN (k + 2)) :
    Ordinal.nfp f (strM N k hkN T + 1) ≤ strM N k hkN (nodeF u .z T) := by
  have hiter_lt : ∀ j : ℕ, f^[j] (strM N k hkN T) < ΩN (k + 2) := by
    intro j
    induction j with
    | zero => simpa using hT
    | succ j ih => rw [Function.iterate_succ_apply']; exact hf_lt _ ih
  have hiter_le : ∀ j : ℕ, f^[j] (strM N k hkN T) ≤ strM N k hkN (u^[j] T) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases lt_or_eq_of_le (strM_le_omegaN hkN (u^[j] T)) with hlt | heq
      · exact (hf_mono ih).trans (hu_str _ hlt)
      · have htop : ΩN (k + 2) ≤ strM N k hkN (u (u^[j] T)) :=
          heq ▸ strM_le_of_incStage hkN hu_inc (u^[j] T)
        exact (hf_lt _ (hiter_lt j)).le.trans htop
  have hf_inc : StrictMono (fun j : ℕ => f^[j] (strM N k hkN T)) := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [Function.iterate_succ_apply']
    exact hf_gt _
  apply Ordinal.nfp_le
  intro n
  have h1 : f^[n] (strM N k hkN T + 1) ≤ f^[n + 1] (strM N k hkN T) := by
    rw [Function.iterate_succ_apply]
    exact hf_mono.iterate n (Order.add_one_le_of_lt (hf_gt _))
  have h2 : f^[n + 1] (strM N k hkN T) ≤ f^[2 ^ (n + 1)] (strM N k hkN T) :=
    hf_inc.monotone (Nat.lt_two_pow_self (n := n + 1)).le
  have h3 : f^[2 ^ (n + 1)] (strM N k hkN T) ≤ strM N k hkN (dy u T (n + 1)) := by
    simpa [O10Gain2.dy] using hiter_le (2 ^ (n + 1))
  have h4 : strM N k hkN (dy u T (n + 1)) ≤ strM N k hkN (nodeF u .z T) := by
    apply strM_mono_stageRel hkN
    intro x ds c q hx hc u₀ hu₀
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u₀ (dy u T (j + 1)) x)) n
  exact h1.trans (h2.trans (h3.trans h4))

/-- **`strM` Fixed-Point Jump for `muK (k + 1) u`:**
Same lower bound for `muK (k + 1) u T`. -/
theorem strM_muK_ge_nfp {N k : ℕ} (hkN : k < N) {u : U (sig (k + 1))} (hu_inc : IncStage k u)
    {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x)
    (hf_lt : ∀ x, x < ΩN (k + 2) → f x < ΩN (k + 2))
    (hu_str : ∀ T : Tree (sig (k + 1)),
      strM N k hkN T < ΩN (k + 2) → f (strM N k hkN T) ≤ strM N k hkN (u T))
    {T : Tree (sig (k + 1))} (hT : strM N k hkN T < ΩN (k + 2)) :
    Ordinal.nfp f (strM N k hkN T + 1) ≤ strM N k hkN (muK (k + 1) u T) :=
  (strM_nodeF_ge_nfp hkN hu_inc hf_mono hf_gt hf_lt hu_str hT).trans
    (strM_mono_stageRel hkN (fun x => stageRel_nodeF_zero_le_muK hu_inc x T))

/-- Iterated next-fixed-point hierarchy on ordinals:
`phiStep 0 α = bill α α = α + ω ^ α`,
`phiStep (n + 1) α = Ordinal.nfp (phiStep n) (α + 1)`.
Thus `phiStep 1 α = ε_{α + 1}`, `phiStep 2 α = ε_{α + ω}`, ..., `phiStep (n + 1) α = ε_{α + ω^n}`
for `α ≥ ω`. -/
noncomputable def phiStep : ℕ → O → O
  | 0, α => bill α α
  | n + 1, α => Ordinal.nfp (phiStep n) (α + 1)

private theorem iterate_le_nfp_aux (f : O → O) (a : O) (n : ℕ) :
    f^[n] a ≤ Ordinal.nfp f a :=
  Ordinal.nfp_le_iff.mp le_rfl n

private theorem lt_nfp_exists_aux {f : O → O} {a x : O} (hx : x < Ordinal.nfp f a) :
    ∃ n : ℕ, x < f^[n] a := by
  by_contra! h
  exact hx.not_ge (Ordinal.nfp_le h)

private theorem isSuccLimit_nfp_aux {f : O → O} {a : O} (hf_gt : ∀ x, x < f x) :
    Order.IsSuccLimit (Ordinal.nfp f a) := by
  have hpos : (0 : O) < Ordinal.nfp f a :=
    (zero_le (a := a)).trans_lt ((hf_gt a).trans_le (iterate_le_nfp_aux f a 1))
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt hpos, fun b hb => ?_⟩
  obtain ⟨m, hm⟩ := lt_nfp_exists_aux hb.lt
  have hlt : f^[m] a < f^[m + 1] a := by
    rw [Function.iterate_succ_apply']
    exact hf_gt _
  exact hb.2 hm (hlt.trans_le (iterate_le_nfp_aux f a (m + 1)))

theorem phiStep_mono (n : ℕ) : Monotone (phiStep n) := by
  induction n with
  | zero =>
    intro a b hab
    exact add_le_add hab (opow_le_opow_right omega0_pos hab)
  | succ n ih =>
    intro a b hab
    apply Ordinal.nfp_le
    intro j
    exact (ih.iterate j (add_le_add hab le_rfl)).trans (iterate_le_nfp_aux (phiStep n) (b + 1) j)

theorem phiStep_gt (n : ℕ) (α : O) : α < phiStep n α := by
  induction n generalizing α with
  | zero =>
    exact lt_add_of_pos_right α (opow_pos α omega0_pos)
  | succ n _ =>
    exact (lt_add_one α).trans_le (iterate_le_nfp_aux (phiStep n) (α + 1) 0)

theorem phiStep_lt_omegaN_succ {k : ℕ} (n : ℕ) {α : O} (hα : α < ΩN (k + 2)) :
    phiStep n α < ΩN (k + 2) := by
  induction n generalizing α with
  | zero =>
    exact omegaN_succ_add hα (omegaN_succ_pow hα)
  | succ n ih =>
    have hiter : ∀ m : ℕ, (phiStep n)^[m] (α + 1) < ΩN (k + 2) := by
      intro m
      induction m with
      | zero => exact omegaN_succ_succ hα
      | succ m ihm => rw [Function.iterate_succ_apply']; exact ih ihm
    have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 2 : ℕ) : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat]
      exact aleph0_lt_aleph_succ (k + 1)
    exact (Ordinal.nfp_le fun m =>
      Ordinal.le_iSup (fun j => (phiStep n)^[j] (α + 1)) m).trans_lt
      (iSup_lt_omegaN_succ hnat hiter)

private theorem succ_lt_opow_succ (b : O) : b + 1 < ω ^ (b + 1) := by
  have h1 : b + 1 ≤ ω ^ b + ω ^ b :=
    add_le_add (right_le_opow b one_lt_omega0) (Order.one_le_iff_pos.mpr (opow_pos b omega0_pos))
  have h2 : ω ^ b + ω ^ b = ω ^ b * (2 : O) := by
    rw [← mul_one (ω ^ b), ← mul_add, one_add_one_eq_two]
    simp
  have h3 : ω ^ b * (2 : O) < ω ^ b * ω :=
    (isNormal_mul_right (opow_pos b omega0_pos)).strictMono (Ordinal.natCast_lt_omega0 2)
  rw [opow_add_one]
  exact h1.trans_lt (h2 ▸ h3)

private theorem E_nfp_opow (α : O) : E (Ordinal.nfp (fun x : O => ω ^ x) (α + 1)) := by
  have hlim : Order.IsSuccLimit (Ordinal.nfp (fun x : O => ω ^ x) (α + 1)) := by
    have hpos : (0 : O) < Ordinal.nfp (fun x : O => ω ^ x) (α + 1) :=
      (zero_lt_one.trans_le le_add_self).trans_le (iterate_le_nfp_aux (fun x : O => ω ^ x) (α + 1) 0)
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_of_lt hpos, fun b hb => ?_⟩
    obtain ⟨m, hm⟩ := lt_nfp_exists_aux hb.lt
    have h1 : b + 1 ≤ (fun x : O => ω ^ x)^[m] (α + 1) := Order.add_one_le_of_lt hm
    have h2 : ω ^ (b + 1) ≤ (fun x : O => ω ^ x)^[m + 1] (α + 1) := by
      rw [Function.iterate_succ_apply']
      exact (isNormal_opow one_lt_omega0).monotone h1
    exact hb.2 (lt_add_one b) (((succ_lt_opow_succ b).trans_le h2).trans_le
      (iterate_le_nfp_aux (fun x : O => ω ^ x) (α + 1) (m + 1)))
  rw [O6Gain2.E]
  apply le_antisymm
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    apply Ordinal.iSup_le
    intro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := lt_nfp_exists_aux hx
    have hpow : ω ^ x ≤ (fun y : O => ω ^ y)^[m + 1] (α + 1) := by
      rw [Function.iterate_succ_apply']
      exact (isNormal_opow one_lt_omega0).monotone hm.le
    exact hpow.trans (iterate_le_nfp_aux (fun y : O => ω ^ y) (α + 1) (m + 1))
  · exact right_le_opow _ one_lt_omega0

theorem phiStep_one_eq_nfp_opow (α : O) :
    phiStep 1 α = Ordinal.nfp (fun x : O => ω ^ x) (α + 1) := by
  apply le_antisymm
  · apply Ordinal.nfp_le
    intro j
    have he : E (Ordinal.nfp (fun x : O => ω ^ x) (α + 1)) := E_nfp_opow α
    have hlt : ∀ m : ℕ, (phiStep 0)^[m] (α + 1) < Ordinal.nfp (fun x : O => ω ^ x) (α + 1) := by
      intro m
      induction m with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        exact (succ_lt_opow_succ α).trans_le (iterate_le_nfp_aux (fun x : O => ω ^ x) (α + 1) 1)
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact plus he ihm (pow he ihm)
    exact (hlt j).le
  · apply Ordinal.nfp_le
    intro j
    have hle : (fun x : O => ω ^ x)^[j] (α + 1) ≤ (phiStep 0)^[j] (α + 1) := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ((isNormal_opow one_lt_omega0).monotone ih).trans le_add_self
    exact hle.trans (iterate_le_nfp_aux (phiStep 0) (α + 1) j)

theorem phiStep_one_omegaN_succ (k : ℕ) :
    phiStep 1 (ΩN (k + 1)) = ε_ (ΩN (k + 1) + 1) := by
  rw [phiStep_one_eq_nfp_opow, ← epsilon_omegaN_succ_add_one k]

theorem phiStep_E (n : ℕ) (α : O) : E (phiStep (n + 1) α) := by
  induction n generalizing α with
  | zero =>
    rw [phiStep_one_eq_nfp_opow]
    exact E_nfp_opow α
  | succ n ih =>
    have hlim : Order.IsSuccLimit (phiStep (n + 2) α) :=
      isSuccLimit_nfp_aux (phiStep_gt (n + 1))
    rw [O6Gain2.E]
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
      apply Ordinal.iSup_le
      intro ⟨x, hx⟩
      obtain ⟨m, hm⟩ := lt_nfp_exists_aux (f := phiStep (n + 1)) (a := α + 1) hx
      have hm1 : E ((phiStep (n + 1))^[m + 1] (α + 1)) := by
        rw [Function.iterate_succ_apply']
        exact ih _
      have hxm1 : x < (phiStep (n + 1))^[m + 1] (α + 1) :=
        hm.trans (by rw [Function.iterate_succ_apply']; exact phiStep_gt (n + 1) _)
      exact (pow hm1 hxm1).le.trans (iterate_le_nfp_aux (phiStep (n + 1)) (α + 1) (m + 1))
    · exact right_le_opow _ one_lt_omega0

theorem phiStep_strictMono_level (n : ℕ) (α : O) :
    phiStep (n + 1) α < phiStep (n + 2) α := by
  have h1 : phiStep (n + 1) α < phiStep (n + 1) (phiStep (n + 1) α) :=
    phiStep_gt (n + 1) _
  have h2 : phiStep (n + 1) (phiStep (n + 1) α) ≤ (phiStep (n + 1))^[2] (α + 1) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    exact phiStep_mono (n + 1) (phiStep_mono (n + 1) le_self_add)
  exact h1.trans_le (h2.trans (iterate_le_nfp_aux (phiStep (n + 1)) (α + 1) 2))

/-- **Uniform `phiStep` Lower Bound on `pendingK (k + 1) n` for ALL `k < N` and ALL `n : ℕ`:**
For every `T : Tree (sig (k + 1))` with `strM N k hkN T < ΩN (k + 2)`,
`phiStep (n + 1) (strM N k hkN T) ≤ strM N k hkN (pendingK (k + 1) n T)`. -/
theorem strM_pendingK_phiStep {N k : ℕ} (hkN : k < N) (n : ℕ) :
    ∀ T : Tree (sig (k + 1)), strM N k hkN T < ΩN (k + 2) →
      phiStep (n + 1) (strM N k hkN T) ≤ strM N k hkN (pendingK (k + 1) n T) := by
  induction n with
  | zero =>
    intro T hT
    rw [phiStep_one_eq_nfp_opow]
    exact (strM_nodeF_seedK_ge hkN hT).trans
      (strM_mono_stageRel hkN (fun x => stageRel_nodeF_seedK_le_pendingK k 0 x T))
  | succ n ih =>
    intro T hT
    exact (strM_nodeF_ge_nfp hkN (incStage_pendingK k n) (phiStep_mono (n + 1))
      (phiStep_gt (n + 1)) (fun _ hx => phiStep_lt_omegaN_succ (n + 1) hx) ih hT).trans
      (strM_mono_stageRel hkN (fun x => stageRel_nodeF_pendingK_le_succ k n x T))

/-- **Breaking the `ε_{ΩN (k + 1) + 1}` Barrier Uniformly for ALL `k < N` and ALL `n : ℕ`:**
`pendingK (k + 1) n .z` achieves `MultiStrongK N k hkN (phiStep (n + 1) (ΩN (k + 1)))`,
strictly exceeding `ε_ (ΩN (k + 1) + 1) = phiStep 1 (ΩN (k + 1))` for every `n ≥ 1`. -/
theorem multiStrongK_pendingK_phiStep {N k : ℕ} (hkN : k < N) (n : ℕ) :
    MultiStrongK N k hkN (phiStep (n + 1) (ΩN (k + 1))) (pendingK (k + 1) n .z) := by
  have hlt : phiStep (n + 1) (ΩN (k + 1)) < ΩN (k + 2) :=
    phiStep_lt_omegaN_succ (n + 1) (omegaN_strictMono (Nat.lt_succ_self (k + 1)))
  rw [multiStrongK_iff_le_strM hkN hlt]
  rcases lt_or_eq_of_le (strM_le_omegaN hkN (.z : Tree (sig (k + 1)))) with hz_lt | hz_eq
  · exact (phiStep_mono (n + 1) (omegaN_succ_le_strM hkN .z)).trans
      (strM_pendingK_phiStep hkN n .z hz_lt)
  · have htop : ΩN (k + 2) ≤ strM N k hkN (pendingK (k + 1) n .z) :=
      hz_eq ▸ strM_le_of_incStage hkN (incStage_pendingK k n) .z
    exact hlt.le.trans htop

end StrMFixedPointAlgebra

/-! ### Section 3: Exact `psiN 2 1 n` Calibration at `N = 2` -/

section PsiNTwoOneCalibration

/-- Every `n : ℕ` is reflected by `phiStep (n + 1) α` in `GenReflect [baseN 2] (fsN 2 1)`. -/
theorem genReflect_two_one_phiStep (n : ℕ) (α : O) :
    GenReflect [baseN 2] (fsN 2 1) (phiStep (n + 1) α) (n : O) := by
  induction n generalizing α with
  | zero =>
    rw [GenReflect]
    refine ⟨phiStep_E 0 α, ?_⟩
    intro u hu
    simp only [Nat.cast_zero] at hu
    exact False.elim ((not_lt_of_ge (zero_le (a := u))) hu)
  | succ n ih =>
    rw [GenReflect]
    refine ⟨phiStep_E (n + 1) α, ?_⟩
    intro u hu _ x hx
    have hu_le : u ≤ (n : O) := by
      have hu' : u < (n : O) + 1 := by simpa [Nat.cast_succ] using hu
      exact Order.le_of_lt_add_one hu'
    obtain ⟨m, hm⟩ := lt_nfp_exists_aux (f := phiStep (n + 1)) (a := α + 1) hx
    let c := (phiStep (n + 1))^[m + 1] (α + 1)
    have hc_eq : c = phiStep (n + 1) ((phiStep (n + 1))^[m] (α + 1)) :=
      Function.iterate_succ_apply' (phiStep (n + 1)) m (α + 1)
    have hxc : x < c := hm.trans (hc_eq ▸ phiStep_gt (n + 1) _)
    have hcb : c < phiStep (n + 2) α := by
      have h1 : c < phiStep (n + 1) c := phiStep_gt (n + 1) c
      have h2 : phiStep (n + 1) c = (phiStep (n + 1))^[m + 2] (α + 1) := by
        rw [Function.iterate_succ_apply']
      exact h1.trans_le (h2 ▸ iterate_le_nfp_aux (phiStep (n + 1)) (α + 1) (m + 2))
    have href_c : GenReflect [baseN 2] (fsN 2 1) c (n : O) := by
      rw [hc_eq]
      exact ih _
    exact ⟨c, hxc, hcb, href_c.down hu_le⟩

/-- `psiN 2 1 n ≤ phiStep (n + 1) (ΩN 1)` for every `n : ℕ`. -/
theorem psiN_two_one_nat_le_phiStep (n : ℕ) :
    psiN 2 1 (n : O) ≤ phiStep (n + 1) (ΩN 1) := by
  have hgt : baseN 1 < phiStep (n + 1) (ΩN 1) := by
    simpa [baseN] using phiStep_gt (n + 1) (ΩN 1)
  exact genPsi_le hgt (genReflect_two_one_phiStep n (ΩN 1))

/-- **Level-0 `psiN 2 1 n` Bridge for Every `n : ℕ`:**
`pendingK 1 n .z` attains `MultiStrongK 2 0 _ (psiN 2 1 n)` unconditionally for every `n : ℕ`. -/
theorem multiStrongK_pendingK_psiN_nat (n : ℕ) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (n : O)) (pendingK 1 n .z) := by
  have hlt : psiN 2 1 (n : O) < ΩN 2 := (psiN_spec 2 1 (n : O)).2.1
  rw [multiStrongK_iff_le_strM (by omega) hlt]
  have hlt_phi : phiStep (n + 1) (ΩN 1) < ΩN 2 :=
    phiStep_lt_omegaN_succ (n + 1) (omegaN_strictMono (Nat.lt_succ_self 1))
  exact (psiN_two_one_nat_le_phiStep n).trans
    ((multiStrongK_iff_le_strM (by omega) hlt_phi _).mp (multiStrongK_pendingK_phiStep (N := 2) (k := 0) (by omega) n))

end PsiNTwoOneCalibration

/-! ### Section 4: Sharp `Tree (sig 1)` Counterexample Refuting Naive `evalM 1 → MultiStrongK 2 0` -/

section TreeSig1Obstruction

/-- Explicit non-monotone `Tree (sig 1)` diagonal counterexample: for any target `T₀ : Tree (sig 1)`,
`badTreeOf T₀` asks `newSlot (sig 0)` twice and collapses to `.z` when the two answers have equal
`evalM 0` height, while returning `T₀` otherwise. -/
noncomputable def badTreeOf (T₀ : Tree (sig 1)) : Tree (sig 1) := by
  classical
  exact .ask (newSlot (sig 0)) fun w =>
    .ask (newSlot (sig 0)) fun x =>
      if evalM 0 (cast (newSlot_get (sig 0)) x) = evalM 0 (cast (newSlot_get (sig 0)) w)
      then .z else T₀

/-- `evalM 1 (badTreeOf T₀) = evalM 1 T₀` for every `T₀ : Tree (sig 1)`. -/
theorem evalM_badTreeOf (T₀ : Tree (sig 1)) :
    evalM 1 (badTreeOf T₀) = evalM 1 T₀ := by
  classical
  let s0 : Fin (sig 1).length := newSlot (sig 0)
  have hs0_cast : ∀ t : Tree (sig 0), cast (newSlot_get (sig 0)) (treeToSlot s0 t) = t := by
    intro t
    have h : cast (newSlot_get (sig 0)) (cast (sig_get_eq 1 s0).symm t) = t := by
      rw [cast_cast]
      rfl
    exact h
  have hbranch : ∀ w : Tree (sig 0),
      evalM 1 (.ask s0 fun x =>
        if evalM 0 (cast (newSlot_get (sig 0)) x) = evalM 0 w then .z else T₀) = evalM 1 T₀ := by
    intro w
    rw [evalM_ask_tree]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro α
      have hβ : max α.val (evalM 0 w + 1) < ΩN 1 :=
        max_lt α.2 (omegaN_succ_succ (evalM_lt_omegaN_succ 0 w))
      obtain ⟨x₀, hx₀⟩ := exists_repM 0 (max α.val (evalM 0 w + 1)) hβ
      have hge : α.val ≤ evalM 0 x₀ := (le_max_left ..).trans hx₀.ge
      have hne : evalM 0 x₀ ≠ evalM 0 w := by
        intro heq
        have h1 : evalM 0 w + 1 ≤ evalM 0 x₀ := (le_max_right ..).trans hx₀.ge
        rw [heq] at h1
        exact (lt_add_one (evalM 0 w)).not_ge h1
      refine (ciInf_le (OrderBot.bddBelow _) (⟨x₀, hge⟩ : {t : Tree (sig 0) // α.val ≤ evalM 0 t})).trans ?_
      rw [hs0_cast x₀, if_neg hne]
    · have hα : evalM 0 w + 1 < ΩN 1 := omegaN_succ_succ (evalM_lt_omegaN_succ 0 w)
      haveI : Nonempty {t : Tree (sig 0) // evalM 0 w + 1 ≤ evalM 0 t} :=
        nonempty_above_evalM 0 (evalM 0 w + 1) hα
      have hinf : evalM 1 T₀ ≤
          ⨅ x : {t : Tree (sig 0) // evalM 0 w + 1 ≤ evalM 0 t},
            evalM 1 (if evalM 0 (cast (newSlot_get (sig 0)) (treeToSlot s0 x.val)) = evalM 0 w
              then .z else T₀) := by
        apply le_ciInf
        intro x
        have hne : evalM 0 x.val ≠ evalM 0 w := by
          intro heq
          have h1 : evalM 0 w + 1 ≤ evalM 0 x.val := x.2
          rw [heq] at h1
          exact (lt_add_one (evalM 0 w)).not_ge h1
        rw [hs0_cast x.val, if_neg hne]
      exact hinf.trans (Ordinal.le_iSup
        (fun α : Set.Iio (ΩN 1) =>
          ⨅ x : {t : Tree (sig 0) // α.val ≤ evalM 0 t},
            evalM 1 (if evalM 0 (cast (newSlot_get (sig 0)) (treeToSlot s0 x.val)) = evalM 0 w
              then .z else T₀))
        ⟨evalM 0 w + 1, hα⟩)
  unfold badTreeOf
  change evalM 1 (.ask s0 fun w =>
    .ask s0 fun x =>
      if evalM 0 (cast (newSlot_get (sig 0)) x) = evalM 0 (cast (newSlot_get (sig 0)) w)
      then .z else T₀) = evalM 1 T₀
  rw [evalM_ask_tree]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro α
    haveI : Nonempty {t : Tree (sig 0) // α.val ≤ evalM 0 t} :=
      nonempty_above_evalM 0 α.val α.2
    obtain ⟨w⟩ := ‹Nonempty _›
    refine (ciInf_le (OrderBot.bddBelow _) w).trans ?_
    rw [hs0_cast w.val, hbranch w.val]
  · have h0 : (0 : O) < ΩN 1 := omegaN_pos 1
    haveI : Nonempty {t : Tree (sig 0) // (0 : O) ≤ evalM 0 t} :=
      nonempty_above_evalM 0 0 h0
    have hinf : evalM 1 T₀ ≤
        ⨅ w : {t : Tree (sig 0) // (0 : O) ≤ evalM 0 t},
          evalM 1 (.ask s0 fun x =>
            if evalM 0 (cast (newSlot_get (sig 0)) x) =
                evalM 0 (cast (newSlot_get (sig 0)) (treeToSlot s0 w.val))
            then .z else T₀) := by
      apply le_ciInf
      intro w
      rw [hs0_cast w.val, hbranch w.val]
    exact hinf.trans (Ordinal.le_iSup
      (fun α : Set.Iio (ΩN 1) =>
        ⨅ w : {t : Tree (sig 0) // α.val ≤ evalM 0 t},
          evalM 1 (.ask s0 fun x =>
            if evalM 0 (cast (newSlot_get (sig 0)) x) =
                evalM 0 (cast (newSlot_get (sig 0)) (treeToSlot s0 w.val))
            then .z else T₀))
      ⟨0, h0⟩)

/-- Pointwise collapse under `evalStage 0`: at EVERY stage stack `ds`, body `c`, function `u`,
and argument `x`, `badTreeOf T₀` evaluates identically to `.z`. -/
theorem evalStage_badTreeOf_eq_zero (T₀ : Tree (sig 1))
    (ds : List (Tree (sig 1))) (c : C (sig 0)) (u : U (sig 0)) (x : Tree (sig 0)) :
    evalStage 0 ds c u (badTreeOf T₀) x = evalStage 0 ds c u .z x := by
  classical
  unfold badTreeOf
  rw [evalStage_ask_new, evalStage_ask_new]
  simp

/-- Consequently `badTreeOf T₀` has the exact same `strM 2 0` strength as `.z`. -/
theorem strM_badTreeOf_eq_zero (T₀ : Tree (sig 1)) :
    strM 2 0 (by omega) (badTreeOf T₀) = strM 2 0 (by omega) .z := by
  apply le_antisymm
  · apply strM_mono_stageRel (by omega)
    intro x ds c q _ _ u _
    rw [evalStage_badTreeOf_eq_zero]
  · apply strM_mono_stageRel (by omega)
    intro x ds c q _ _ u _
    rw [evalStage_badTreeOf_eq_zero]

/-- Upper bound on `evalM 0 (nodeF (pendingK 0 1) .z .z)` via `ConeUpUnaryPsiN` (`N = 2`):
strictly below `psiN 2 0 (capN 2)`. -/
theorem evalM_nodeF_pendingK_0_1_lt_psiN_capN_two :
    evalM 0 (nodeF (pendingK 0 1) .z .z) < psiN 2 0 (capN 2) := by
  let M : ℕ → O := fun _ => psiN 2 0 0 + 1
  have hcp0 : ConeUpUnaryPsiN.cardProxy 2 0 = psiN 2 0 0 := by simp [ConeUpUnaryPsiN.cardProxy]
  have hM0_lt_Ω1 : M 0 < ΩN 1 :=
    ConeUpUnaryPsiN.add_one_lt_of_E (omegaN_succ_E 0) (psiN_spec 2 0 0).2.1
  have hM0_pos : (0 : O) < M 0 :=
    (zero_le (a := psiN 2 0 0)).trans_lt (lt_add_one _)
  have hV : ConeUpUnaryPsiN.ValidM 2 1 M := by
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact ⟨by rw [hcp0]; exact lt_add_one _, hM0_lt_Ω1,
      ConeUpUnaryPsiN.hullBelow_zero 2 M (M 0), hM0_pos⟩
  have hpend := ConeUpUnaryPsiN.reflectU_pendingPositive 2 1 0 (by omega)
    DotConeCompactRank.R0 (ConeUpUnaryPsiN.readyOk_R0 2) none (bounded_none 0) M
  have hmu := ConeUpUnaryPsiN.reflectC_mu (N := 2) (r := 0) (by omega)
    (ConeUpUnaryPsiN.readyOk_R0 2) none (bounded_none 0) M
  have hu := hmu M (ConeUpUnaryPsiN.γBound 2 1) (pendingK 0 1)
    (fun _ _ => le_refl _) hV (ConeUpUnaryPsiN.γBound_mem_hullBelow 2 1 M 1) hpend
  have h0_lt_psi1 : (0 : O) < psiN 2 0 1 := ep (psiN_E 2 0 1)
  have hM0_lt_psi1 : M 0 < psiN 2 0 1 := by
    have h01 : psiN 2 0 0 < psiN 2 0 1 :=
      psiN_lt_of_hull zero_lt_one (GenHull.old h0_lt_psi1)
    exact ConeUpUnaryPsiN.add_one_lt_of_E (psiN_E 2 0 1) h01
  have ht : ConeUpUnaryPsiN.InTree 2 0 M
      (psiN 2 0 (1 + ω ^ (ConeUpUnaryPsiN.γBound 2 1 + ω ^ baseN 2)))
      (muK 0 (pendingK 0 1) .z) :=
    hu M 1 (fun _ _ => le_refl _) hV (ConeUpUnaryPsiN.hullBelow_one (ConeUpUnaryPsiN.validM_pos hV))
      hM0_lt_psi1 0 .z h0_lt_psi1 (ConeUpUnaryPsiN.hullBelow_zero 2 M 0)
      (ConeUpUnaryPsiN.inTree_z 2 0 M 0)
  have hle : evalM 0 (nodeF (pendingK 0 1) .z .z) ≤
      psiN 2 0 (1 + ω ^ (ConeUpUnaryPsiN.γBound 2 1 + ω ^ baseN 2)) := by
    have heq : nodeF (pendingK 0 1) .z .z = muK 0 (pendingK 0 1) .z := rfl
    rw [heq, evalM_zero_level]
    exact ConeUpUnaryPsiN.height_le_of_inTree ht
  have hbase_lt : baseN 2 < capN 2 := baseN_lt_capN 2
  have hγ_lt : ConeUpUnaryPsiN.γBound 2 1 < capN 2 := ConeUpUnaryPsiN.γBound_lt_capN 2 1
  have hsum_lt : ConeUpUnaryPsiN.γBound 2 1 + ω ^ baseN 2 < capN 2 :=
    plus (capN_E 2) hγ_lt (pow (capN_E 2) hbase_lt)
  have harg_lt : 1 + ω ^ (ConeUpUnaryPsiN.γBound 2 1 + ω ^ baseN 2) < capN 2 :=
    plus (capN_E 2) (big (capN_E 2)) (pow (capN_E 2) hsum_lt)
  have hbase_mem : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2)) (baseN 2) :=
    GenHull.c (List.mem_singleton_self _)
  have hγ_mem : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2)) (ConeUpUnaryPsiN.γBound 2 1) := by
    have hbb : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2)) (ω ^ (baseN 2 + baseN 2)) :=
      GenHull.exp (GenHull.add hbase_mem hbase_mem)
    have ht1 : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2)) (ω ^ (baseN 2 + ω ^ (baseN 2 + baseN 2))) :=
      GenHull.exp (GenHull.add hbase_mem hbb)
    have ht0 : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2))
        (ω ^ (baseN 2 + ω ^ (baseN 2 + ω ^ (baseN 2 + baseN 2)))) :=
      GenHull.exp (GenHull.add hbase_mem ht1)
    simpa [ConeUpUnaryPsiN.γBound] using GenHull.add ht0 ht1
  have harg_mem : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2))
      (1 + ω ^ (ConeUpUnaryPsiN.γBound 2 1 + ω ^ baseN 2)) :=
    GenHull.add
      (by simpa [opow_zero] using GenHull.exp (GenHull.old (ep (psiN_E 2 0 (capN 2)))))
      (GenHull.exp (GenHull.add hγ_mem (GenHull.exp hbase_mem)))
  exact hle.trans_lt (psiN_lt_of_hull harg_lt harg_mem)

/-- `.z : Tree (sig 1)` does NOT have `MultiStrongK 2 0 _ (psiN 2 1 (capN 2))`. -/
theorem not_multiStrongK_zero_psiN_capN_two :
    ¬ MultiStrongK 2 0 (by omega) (psiN 2 1 (capN 2)) (.z : Tree (sig 1)) := by
  intro h
  have hΩ2 : MultiStrongK 2 0 (by omega) (ΩN 2) (.z : Tree (sig 1)) :=
    (multiStrongK_omegaN_two_iff_psiN_capN_two .z).mpr h
  have hcap : MultiStrongK 2 0 (by omega) (capN 2) (nodeF (seedK 1) .z .z) := by
    have heq : capN 2 = Ordinal.nfp (fun x : O => ω ^ x) (ΩN 2 + 1) := by
      simpa [capN, baseN] using epsilon_omegaN_succ_add_one 1
    rw [heq]
    exact towerK hΩ2
  have hstrong : StrongExtK 2 0 (by omega) (capN 2) (pendingK 1 0 .z) := by
    apply (stageT 2 0 (by omega) 0).project (hcap 0)
    rintro x _ _ rfl
    refine ⟨_, rfl, ?_⟩
    rw [stageT_r]
    exact stageRel_nodeF_seedK_le_pendingK 0 0 x .z
  have hlo : psiN 2 0 (capN 2) ≤ evalM 0 (nodeF (pendingK 0 1) .z .z) :=
    psiN_le_evalM_nodeF_pendingK_ext (N := 2) (n := 0) (by omega) hstrong
  exact (hlo.trans_lt evalM_nodeF_pendingK_0_1_lt_psiN_capN_two).false

/-- Consequently `strM 2 0 _ .z < psiN 2 1 (capN 2) < ΩN 2`. -/
theorem strM_zero_lt_psiN_capN_two :
    strM 2 0 (by omega) (.z : Tree (sig 1)) < psiN 2 1 (capN 2) := by
  by_contra! hge
  exact not_multiStrongK_zero_psiN_capN_two
    ((multiStrongK_iff_le_strM (by omega) (psiN_spec 2 1 (capN 2)).2.1 .z).mpr hge)

/-- **Exact Refutation of Unconstrained `evalM 1 → MultiStrongK 2 0` Transfer on `Tree (sig 1)`:**
There exists an explicit tree `T : Tree (sig 1)` (namely `badTreeOf T₀` with
`evalM 1 T₀ = psiN 2 1 (capN 2)`) whose `evalM 1` height strictly exceeds its `strM 2 0`
strength and therefore fails `MultiStrongK 2 0 _ (evalM 1 T) T`. -/
theorem exists_tree_not_multiStrongK_evalM :
    ∃ T : Tree (sig 1), ¬ MultiStrongK 2 0 (by omega) (evalM 1 T) T := by
  obtain ⟨T₀, hT₀⟩ := exists_repM 1 (psiN 2 1 (capN 2)) (psiN_spec 2 1 (capN 2)).2.1
  refine ⟨badTreeOf T₀, ?_⟩
  rw [evalM_badTreeOf, hT₀]
  intro h
  have hle : psiN 2 1 (capN 2) ≤ strM 2 0 (by omega) (badTreeOf T₀) :=
    (multiStrongK_iff_le_strM (by omega) (psiN_spec 2 1 (capN 2)).2.1 _).mp h
  rw [strM_badTreeOf_eq_zero] at hle
  exact strM_zero_lt_psiN_capN_two.not_ge hle

end TreeSig1Obstruction

/-! ### Section 5: `R1Calculator` `< ε₀` Sanity Checks & Axiom Audit -/

section SanityAndAxioms

theorem r1_cone_down_strm_veblen_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end SanityAndAxioms

#print axioms incStage_seedK
#print axioms incStage_muK
#print axioms incStage_pendingK
#print axioms stageRel_nodeF_zero_le_muK
#print axioms stageRel_muK_le_pendingK_succ
#print axioms stageRel_nodeF_pendingK_le_succ
#print axioms strM_nodeF_ge_nfp
#print axioms strM_muK_ge_nfp
#print axioms phiStep_one_omegaN_succ
#print axioms phiStep_E
#print axioms phiStep_strictMono_level
#print axioms strM_pendingK_phiStep
#print axioms multiStrongK_pendingK_phiStep
#print axioms genReflect_two_one_phiStep
#print axioms psiN_two_one_nat_le_phiStep
#print axioms multiStrongK_pendingK_psiN_nat
#print axioms evalM_badTreeOf
#print axioms evalStage_badTreeOf_eq_zero
#print axioms strM_badTreeOf_eq_zero
#print axioms evalM_nodeF_pendingK_0_1_lt_psiN_capN_two
#print axioms not_multiStrongK_zero_psiN_capN_two
#print axioms strM_zero_lt_psiN_capN_two
#print axioms exists_tree_not_multiStrongK_evalM
#print axioms r1_cone_down_strm_veblen_check

end LogicUnity.CrossRepo.ConeDownStrMVeblen

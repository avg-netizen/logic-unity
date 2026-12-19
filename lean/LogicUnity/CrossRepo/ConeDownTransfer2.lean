import LogicUnity.CrossRepo.ConeDownStrMVeblen
import LogicUnity.CrossRepo.ConeDownOpusObstruction
import R1Calculator

/-!
# CONE Down: Multi-Stage `MultiStrongK` Algebra, `ψ₁(ω · n)` Transfinite Bridge, and Sharp `strM`/`tailStrM` Obstructions

This module advances ROADMAP Active #3 (CONE Down, following `A-R1599` `ConeDownStrMVeblen` and
`A-R1603` `ConeDownOpusObstruction`) along three fronts, all unconditionally in ZFC (standard
axioms only, no `sorry`):

1. **Multi-Stage `MultiStrongK` Algebra (all levels `k < N`, all stages `m`):**
   * `multiStrongK_succ` : `MultiStrongK N k hkN α T → MultiStrongK N k hkN (α + 1) (.s T)`.
   * `multiStrongK_lim_branch` : `MultiStrongK N k hkN α (f (n + 1)) → MultiStrongK N k hkN α (.lim f)`.
   * `multiStrongK_algsK_i` : `MultiStrongK N k hkN α d → MultiStrongK N k hkN β u → MultiStrongK N k hkN (bill α β) ((algsK (k + 1)).i d u)`.
   * `multiStrongK_ask_new_pointwise` & `multiStrongK_ask_new_diag` : multi-stage `.ask (newSlot (sig k))`
     projection and diagonalization (full multi-stage analogue of `strongK_ask_new`).
   * `strM_succ_ge`, `strM_lim_ge`, `strM_algsK_i_ge` : corresponding `strM` algebra laws.

2. **Breaking the Finite-`n` `ψ₁(n)` Barrier via `nodeB`/`zeroK` (`strM` Transfinite Derivative):**
   * `evalM_evalStage_nodeB_zero_le_readScoped` & `stageRel_nodeB_zero_le_pendingK_succ` :
     `readScoped (zeroK (k + 1)) c₁ T g y` dominates `nodeB c₁ .z g y` in `stageRel k` (strengthening
     `ConeDownStrMVeblen.stageRel_muK_le_pendingK_succ` from a single `muK` step to the full
     `nodeB (muK (k + 1)) .z` limit of iterated `muK`s).
   * `phiIter` / `phiLimit` / `phiOmegaIter` : transfinite fixed-point limit `f ↦ ⨆ m, nfp^m f`.
   * `strM_pendingK_phiOmegaIter` & `multiStrongK_pendingK_psiN_omega_mul` :
     `MultiStrongK 2 0 _ (psiN 2 1 (ω * (n : O))) (pendingK 1 n .z)` for all `n : ℕ`.
   * `multiStrongK_pendingK_1_psiN_omega` : `MultiStrongK 2 0 _ (psiN 2 1 ω) (pendingK 1 1 .z)` at
     fixed `n = 1` (breaking the finite-`n` `psiN 2 1 n` ceiling of `ConeDownStrMVeblen`).

3. **Two Exact Obstructions to Naive `TestK 2 1` Reruns with `strM` or `tailStrM`:**
   * `tailStrM_diag_collapse` : even relaxing `p = 0` to `∃ p < ΩN 1`
     (`TailMultiStrongK` / `tailStrM`), pointwise `.ask 0` diagonalization `diagFam T₀ y` has
     `tailStrM T₀ ≤ tailStrM (diagFam T₀ y)` for all `y` yet `tailStrM (.ask 0 F) = tailStrM .z`
     and `strM (.ask 0 F) = strM .z`.
   * `strM_mono_threshold_bound` : even restricting `F : Tree (sig 0) → Tree (sig 1)` to
     `stageRel 0`-monotone functions, the threshold family `threshFam T₀` equals `T₀` on the
     entire tail `threshA0 ≤ evalM 0 t`, yet for EVERY `T₀ : Tree (sig 1)`,
     `psiN 2 0 (strM 2 0 _ (.ask 0 (threshFam T₀))) ≤ threshA0 < psiN 2 0 (capN 2)`.
-/

namespace LogicUnity.CrossRepo.ConeDownTransfer2

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownOpusObstruction

private abbrev O := Ordinal.{0}

/-! ### Section 1: Multi-Stage `MultiStrongK` Algebra (All Levels `k < N`, All Stages `m`) -/

section MultiStageAlgebra

/-- Multi-stage successor rule at every level `k < N`:
`MultiStrongK N k hkN α T → MultiStrongK N k hkN (α + 1) (.s T)`. -/
theorem multiStrongK_succ {N k : ℕ} {hkN : k < N} {α : O} {T : Tree (sig (k + 1))}
    (hT : MultiStrongK N k hkN α T) :
    MultiStrongK N k hkN (α + 1) (.s T) := by
  intro m
  cases m with
  | zero =>
    have hr := riseK (extBodiesK N k hkN) (readScoped (zeroK k)) Tree.s
      (fun x c b n q' hq' u hu => by
        rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [evalM_lim_tree]
        exact Ordinal.le_iSup (fun j => evalM k (dy (fun e => readScoped (zeroK k) e b) c (j + 1) u x)) n)
      (hT 0)
    apply (stageT N k hkN 0).project hr
    rintro x _ _ rfl
    exact ⟨.s T, ⟨T, rfl, rfl⟩, (stageT N k hkN 0).refl x _⟩
  | succ m =>
    have hr := riseK (stageT N k hkN m) (algsK (k + 1)).i Tree.s
      (fun x a b n => by
        rw [stageT_r]
        intro ds c q' hq' hc u hu
        have hsuc : (algsK (k + 1)).i a (.s b) = .lim fun j => dy (fun e => (algsK (k + 1)).i e b) a j := by
          unfold algsK boundedAlgs
          split
          · rfl
          · rename_i j hj
            rw [Ready.alg]; rfl
        rw [hsuc, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM k (evalStage k ds c u (dy (fun e => (algsK (k + 1)).i e b) a (j + 1)) x)) n)
      (hT (m + 1))
    apply (stageT N k hkN (m + 1)).project hr
    rintro x _ _ rfl
    exact ⟨.s T, ⟨T, rfl, rfl⟩, (stageT N k hkN (m + 1)).refl x _⟩

/-- Multi-stage limit branch domination at every level `k < N`. -/
theorem multiStrongK_lim_branch {N k : ℕ} {hkN : k < N} {α : O}
    {f : ℕ → Tree (sig (k + 1))} (n : ℕ) (h : MultiStrongK N k hkN α (f (n + 1))) :
    MultiStrongK N k hkN α (.lim f) := by
  intro m
  apply (stageT N k hkN m).project (h m)
  rintro x _ _ rfl
  refine ⟨f (n + 1), rfl, ?_⟩
  rw [stageT_r]
  intro ds c _ _ _ u _
  rw [evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (f (j + 1)) x)) n

/-- Multi-stage `(algsK (k + 1)).i` billing rule at every level `k < N`:
`MultiStrongK N k hkN α d → MultiStrongK N k hkN β u → MultiStrongK N k hkN (bill α β) ((algsK (k + 1)).i d u)`. -/
theorem multiStrongK_algsK_i {N k : ℕ} {hkN : k < N} {α β : O}
    {d u : Tree (sig (k + 1))}
    (hd : MultiStrongK N k hkN α d) (hu : MultiStrongK N k hkN β u) :
    MultiStrongK N k hkN (bill α β) ((algsK (k + 1)).i d u) := by
  intro m
  apply (stageT N k hkN m).project (hu (m + 1) le_rfl (hd m))
  rintro x _ _ rfl
  exact ⟨_, ⟨d, rfl, u, rfl, rfl⟩, (stageT N k hkN m).refl x _⟩

/-- Pointwise multi-stage `.ask (newSlot (sig k))` projection: if a single tree `u` is
dominated by `f x` at every `x : Tree (sig k)`, then `.ask (newSlot (sig k)) f` inherits
`MultiStrongK` from `u`. -/
theorem multiStrongK_ask_new_pointwise {N k : ℕ} {hkN : k < N} {α : O}
    {u : Tree (sig (k + 1))}
    {f : (sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1))}
    (hu : MultiStrongK N k hkN α u)
    (hdom : ∀ x : Tree (sig k), stageRel k x u (f (cast (newSlot_get (sig k)).symm x))) :
    MultiStrongK N k hkN α (.ask (newSlot (sig k)) f) := by
  intro m
  apply (stageT N k hkN m).project (hu m)
  rintro x _ _ rfl
  refine ⟨u, rfl, ?_⟩
  rw [stageT_r]
  intro ds c q hx hc u₀ hu₀
  rw [evalStage_ask_new]
  exact hdom x ds c q hx hc u₀ hu₀

/-- Full multi-stage `.ask (newSlot (sig k))` diagonalization (multi-stage analogue of
`strongK_ask_new`): if for every stage `m` and every `i < ΩN (k + 1)` there is a family `L m i`
with `(stageT N k hkN m).R i (D + i) (L m i)` covering `f` on `aboveK k i` in `stageRel k`,
then `MultiStrongK N k hkN (D + ΩN (k + 1)) (.ask (newSlot (sig k)) f)`. -/
theorem multiStrongK_ask_new_diag {N k : ℕ} {hkN : k < N} {D : O}
    {f : (sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1))}
    (L : ℕ → O → Fam (Tree (sig (k + 1))))
    (hL : ∀ m (i : O), i < ΩN (k + 1) → (stageT N k hkN m).R i (D + i) (L m i))
    (hcov : ∀ m (i : O), i < ΩN (k + 1) → ∀ x : Tree (sig k), i ≤ evalM k x →
      ∃ u, L m i u ∧ stageRel k x u (f (cast (newSlot_get (sig k)).symm x))) :
    MultiStrongK N k hkN (D + ΩN (k + 1)) (.ask (newSlot (sig k)) f) := by
  intro m
  have sub (i : O) (hi : i < ΩN (k + 1)) :
      PartK k (stageT N k hkN m).r (stageT N k hkN m).R
        (one (.ask (newSlot (sig k)) f)) i (D + i) := by
    refine ⟨L m i, hL m i hi, ?_⟩
    rintro x hx _ rfl
    obtain ⟨u, huL, hrel⟩ := hcov m i hi x hx
    refine ⟨u, huL, ?_⟩
    rw [stageT_r]
    intro ds c q hqx hc u₀ hu₀
    rw [evalStage_ask_new]
    exact hrel ds c q hqx hc u₀ hu₀
  refine (stageT N k hkN m).join ⟨0, le_rfl, D + 0, sub 0 (omegaN_pos (k + 1))⟩ ?_
  intro a e ha0 ha_lt z hz hc
  rcases lt_or_ge z D with hzD | hDz
  · exact ⟨0, ha0, D + 0, by simpa using hzD, sub 0 (omegaN_pos (k + 1))⟩
  · have hrem : z % ΩN (k + 1) < a := mod_omegaN_lt hkN e ha_lt hc
    have hrem1 : z % ΩN (k + 1) + 1 < a := plus e hrem (big e)
    let i : O := z % ΩN (k + 1) + 1
    have hi_lt : i < ΩN (k + 1) := hrem1.trans ha_lt
    refine ⟨i, hrem1, D + i, ?_, sub i hi_lt⟩
    have hle : z ≤ D + z % ΩN (k + 1) := le_add_mod_omegaN hDz hz
    calc z < z + 1 := lt_add_one z
      _ ≤ (D + z % ΩN (k + 1)) + 1 := add_le_add hle le_rfl
      _ = D + i := by rw [add_assoc]

/-- `strM` successor law: if `strM N k hkN T < ΩN (k + 2)`, then `strM N k hkN T + 1 ≤ strM N k hkN (.s T)`. -/
theorem strM_succ_ge {N k : ℕ} (hkN : k < N) {T : Tree (sig (k + 1))}
    (hT : strM N k hkN T < ΩN (k + 2)) :
    strM N k hkN T + 1 ≤ strM N k hkN (.s T) := by
  have h1 : strM N k hkN T + 1 < ΩN (k + 2) :=
    plus (omegaN_succ_E (k + 1)) hT (big (omegaN_succ_E (k + 1)))
  exact (multiStrongK_iff_le_strM hkN h1 (.s T)).mp (multiStrongK_succ (multiStrongK_strM hkN T))

/-- `strM` limit law: `⨆ n, strM N k hkN (f (n + 1)) ≤ strM N k hkN (.lim f)`. -/
theorem strM_lim_ge {N k : ℕ} (hkN : k < N) (f : ℕ → Tree (sig (k + 1))) :
    (⨆ n : ℕ, strM N k hkN (f (n + 1))) ≤ strM N k hkN (.lim f) := by
  refine Ordinal.iSup_le fun n => ?_
  apply strM_mono_stageRel hkN
  intro x ds c _ _ _ u _
  rw [evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (f (j + 1)) x)) n

/-- `strM` binary `(algsK (k + 1)).i` billing law (generalizing `strM_seedK_ge` to arbitrary `d, u`). -/
theorem strM_algsK_i_ge {N k : ℕ} (hkN : k < N) {d u : Tree (sig (k + 1))}
    (hd : strM N k hkN d < ΩN (k + 2)) (hu : strM N k hkN u < ΩN (k + 2)) :
    bill (strM N k hkN d) (strM N k hkN u) ≤ strM N k hkN ((algsK (k + 1)).i d u) := by
  have hbill_lt : bill (strM N k hkN d) (strM N k hkN u) < ΩN (k + 2) :=
    plus (omegaN_succ_E (k + 1)) hd (pow (omegaN_succ_E (k + 1)) hu)
  exact (multiStrongK_iff_le_strM hkN hbill_lt _).mp
    (multiStrongK_algsK_i (multiStrongK_strM hkN d) (multiStrongK_strM hkN u))

end MultiStageAlgebra

/-! ### Section 2: `nodeB`/`zeroK` `stageRel` Domination & Breaking the Finite-`n` `ψ₁(n)` Barrier -/

section NodeBTransfiniteBridge

/-- Helper: `nodeB c₁ t₀` dominates `nodeB c₁ .z` inside `evalM k (evalStage k ds c u · x)`. -/
private theorem evalM_evalStage_nodeB_zero_le_nodeB {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (t₀ : Tree (sig (k + 1))) {c₁ : C (sig (k + 1))}
    (hc₁ : ∀ g, (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (c₁ g v) x))
    {g : U (sig (k + 1))}
    (hg : ∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x))
    (y : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u (nodeB c₁ .z g y) x) ≤
      evalM k (evalStage k ds c u (nodeB c₁ t₀ g y) x) := by
  have hge : ∀ (t' : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
      (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
      ∀ {g' : U (sig (k + 1))},
        (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤
          evalM k (evalStage k ds c u (nodeB c' t' g' v) x) := by
    intro t'
    induction t' with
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
    | s t' iht =>
      intro c' hc' g' hg' v
      have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
          ∀ w, evalM k (evalStage k ds c u (g₁ w) x) < evalM k (evalStage k ds c u (nodeB c' t' g₁ w) x) :=
        fun g₁ hg₁ w => (hc' g₁ hg₁ w).trans ((lt_add_one _).trans_le (iht hc' hg₁ w))
      have hstep := (iht hc' hg' v).trans ((lt_add_one _).le.trans (iht hinc1 hg' v))
      have hdy : dy (fun e => nodeB e t') c' 1 = nodeB (nodeB c' t') t' := rfl
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM k (evalStage k ds c u (dy (fun e => nodeB e t') c' (n + 1) g' v) x)) 0)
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
  induction t₀ generalizing c₁ g y with
  | z => exact le_rfl
  | s t₀ iht =>
    have h1 := iht hc₁ hg y
    have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
        ∀ w, evalM k (evalStage k ds c u (g₁ w) x) < evalM k (evalStage k ds c u (nodeB c₁ t₀ g₁ w) x) :=
      fun g₁ hg₁ w => (hc₁ g₁ hg₁ w).trans ((lt_add_one _).trans_le (hge t₀ hc₁ hg₁ w))
    have h2 : evalM k (evalStage k ds c u (nodeB c₁ t₀ g y) x) ≤
        evalM k (evalStage k ds c u (nodeB (nodeB c₁ t₀) t₀ g y) x) :=
      (lt_add_one _).le.trans (hge t₀ hinc1 hg y)
    have hdy : dy (fun e => nodeB e t₀) c₁ 1 = nodeB (nodeB c₁ t₀) t₀ := rfl
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (h1.trans h2).trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM k (evalStage k ds c u (dy (fun e => nodeB e t₀) c₁ (n + 1) g y) x)) 0)
  | lim f ihf =>
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (ihf 1 hc₁ hg y).trans (Ordinal.le_iSup
      (fun n => evalM k (evalStage k ds c u (nodeB c₁ (f (n + 1)) g y) x)) 0)
  | ask i f ihf =>
    conv_rhs => rw [nodeB]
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
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeB c₁ .z g y) x) ≤
            ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeB c₁ (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) g y) x) :=
          le_ciInf fun z => ihf _ hc₁ hg y
        exact hinf.trans (Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeB c₁ (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) g y) x))
          ⟨0, h0⟩)
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq; rw [evalStage_ask_new]; exact ihf _ hc₁ hg y

/-- Strengthening of `evalM_evalStage_readScoped_ge_pub`: `readScoped (zeroK (k + 1)) c₁ T g y`
dominates the full iterated limit `nodeB c₁ .z g y` in `evalM k (evalStage k ds c u · x)`. -/
theorem evalM_evalStage_nodeB_zero_le_readScoped {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (T : Tree (sig (k + 2))) {c₁ : C (sig (k + 1))}
    (hc₁ : ∀ g, (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (c₁ g v) x))
    {g : U (sig (k + 1))}
    (hg : ∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x))
    (y : Tree (sig (k + 1))) :
    evalM k (evalStage k ds c u (nodeB c₁ .z g y) x) ≤
      evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) c₁ T g y) x) := by
  have hfoldReqB_ge : ∀ (r : Fin (sig (k + 1)).length)
      (H : (sig (k + 1)).get r → C (sig (k + 1)) → C (sig (k + 1)))
      (hH_ge : ∀ z c',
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
    intro r H hH_ge t₀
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
            le_ciInf fun z => hH_ge _ c' hc' g' hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) c' g' v) x))
            ⟨0, h0⟩)
      · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
        subst heq; rw [evalStage_ask_new]; exact hH_ge _ c' hc' g' hg' v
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
  have hfoldReqB_dom : ∀ (r : Fin (sig (k + 1)).length)
      (H : (sig (k + 1)).get r → C (sig (k + 1)) → C (sig (k + 1)))
      (hH_ge : ∀ z c',
        (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
        ∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u (H z c' g' v) x))
      (hH_dom : ∀ z c',
        (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
        ∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (nodeB c' .z g' v) x) ≤ evalM k (evalStage k ds c u (H z c' g' v) x))
      (t₀ : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
      (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
      ∀ {g' : U (sig (k + 1))},
        (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (nodeB c' .z g' v) x) ≤ evalM k (evalStage k ds c u (foldReqB r H c' t₀ g' v) x) := by
    intro r H hH_ge hH_dom t₀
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
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeB c' .z g' v) x) ≤
              ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) c' g' v) x) :=
            le_ciInf fun z => hH_dom _ c' hc' g' hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) c' g' v) x))
            ⟨0, h0⟩)
      · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
        subst heq; rw [evalStage_ask_new]; exact hH_dom _ c' hc' g' hg' v
    | s t₀ iht =>
      intro c' hc' g' hg' v
      have h1 := iht hc' hg' v
      have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
          ∀ w, evalM k (evalStage k ds c u (g₁ w) x) < evalM k (evalStage k ds c u (foldReqB r H c' t₀ g₁ w) x) :=
        fun g₁ hg₁ w => (hc' g₁ hg₁ w).trans ((lt_add_one _).trans_le (hfoldReqB_ge r H hH_ge t₀ hc' hg₁ w))
      have h2 : evalM k (evalStage k ds c u (foldReqB r H c' t₀ g' v) x) ≤
          evalM k (evalStage k ds c u (foldReqB r H (foldReqB r H c' t₀) t₀ g' v) x) :=
        (lt_add_one _).le.trans (hfoldReqB_ge r H hH_ge t₀ hinc1 hg' v)
      have hdy : dy (fun e => foldReqB r H e t₀) c' 1 = foldReqB r H (foldReqB r H c' t₀) t₀ := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (h1.trans h2).trans (hdy ▸ Ordinal.le_iSup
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
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeB c' .z g' v) x) ≤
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
  have hready_both : ∀ {G : Config (sig (k + 1))} (R : Ready G) (r : Fin (sig (k + 1)).length)
      (t₀ : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
      (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
      ∀ {g' : U (sig (k + 1))},
        (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, (evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u ((R.alg r).b c' t₀ g' v) x)) ∧
             (evalM k (evalStage k ds c u (nodeB c' .z g' v) x) ≤ evalM k (evalStage k ds c u ((R.alg r).b c' t₀ g' v) x)) := by
    intro G R r
    induction hrv : r.val using Nat.strong_induction_on generalizing r with
    | h m ihm =>
      intro t₀ c' hc' g' hg' v
      rw [Ready.alg]; simp only [reqAlgs]
      refine ⟨hfoldReqB_ge r _ (fun z c'' hc'' g₁ hg₁ w => ?_) t₀ hc' hg' v,
              hfoldReqB_dom r _ (fun z c'' hc'' g₁ hg₁ w => ?_) (fun z c'' hc'' g₁ hg₁ w => ?_) t₀ hc' hg' v⟩
      · split
        · simp only [nodeAlgs]
          have hcg : ∀ t, evalM k (evalStage k ds c u t x) < evalM k (evalStage k ds c u (c'' g₁ t) x) :=
            fun t => (hg₁ t).trans (hc'' g₁ hg₁ t)
          have hdy : dy c'' g₁ 1 = c'' (c'' g₁) := rfl
          have h1 : evalM k (evalStage k ds c u (c'' g₁ w) x) + 1 ≤
              evalM k (evalStage k ds c u (nodeB c'' .z g₁ w) x) := by
            rw [nodeB, evalStage_lim, evalM_lim_tree]
            exact (Order.add_one_le_of_lt (hc'' (c'' g₁) hcg w)).trans
              (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy c'' g₁ (n + 1) w) x)) 0)
          exact h1.trans (evalM_evalStage_nodeB_zero_le_nodeB ds c u x (R.liftReply r z) hc'' hg₁ w)
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact (ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) hc'' hg₁ w).1
      · split
        · simp only [nodeAlgs]
          have hcg : ∀ t, evalM k (evalStage k ds c u t x) < evalM k (evalStage k ds c u (c'' g₁ t) x) :=
            fun t => (hg₁ t).trans (hc'' g₁ hg₁ t)
          have hdy : dy c'' g₁ 1 = c'' (c'' g₁) := rfl
          have h1 : evalM k (evalStage k ds c u (c'' g₁ w) x) + 1 ≤
              evalM k (evalStage k ds c u (nodeB c'' .z g₁ w) x) := by
            rw [nodeB, evalStage_lim, evalM_lim_tree]
            exact (Order.add_one_le_of_lt (hc'' (c'' g₁) hcg w)).trans
              (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy c'' g₁ (n + 1) w) x)) 0)
          exact h1.trans (evalM_evalStage_nodeB_zero_le_nodeB ds c u x (R.liftReply r z) hc'' hg₁ w)
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact (ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) hc'' hg₁ w).1
      · split
        · simp only [nodeAlgs]
          exact evalM_evalStage_nodeB_zero_le_nodeB ds c u x (R.liftReply r z) hc'' hg₁ w
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact (ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) hc'' hg₁ w).2
  have hzeroK_dom : ∀ {c' : C (sig (k + 1))},
      (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
      ∀ {g' : U (sig (k + 1))},
        (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
        ∀ v, evalM k (evalStage k ds c u (nodeB c' .z g' v) x) ≤
          evalM k (evalStage k ds c u (zeroK (k + 1) c' g' v) x) := by
    intro c' hc' g' hg' v
    unfold zeroK DotConeOwnerComposition.zero boundedAlgs
    split
    · simp only [nodeAlgs]
      exact evalM_evalStage_nodeB_zero_le_nodeB ds c u x v hc' hg' v
    · exact (hready_both _ _ v hc' hg' v).2
  induction T generalizing c₁ g y with
  | z =>
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    exact hzeroK_dom hc₁ hg y
  | s T ihT =>
    have h1 := ihT hc₁ hg y
    have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
        ∀ w, evalM k (evalStage k ds c u (g₁ w) x) <
          evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) c₁ T g₁ w) x) :=
      fun g₁ hg₁ w => (hc₁ g₁ hg₁ w).trans ((lt_add_one _).trans_le
        (evalM_evalStage_readScoped_ge_pub ds c u x T hc₁ hg₁ w))
    have h2 : evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) c₁ T g y) x) ≤
        evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) (readScoped (zeroK (k + 1)) c₁ T) T g y) x) :=
      (lt_add_one _).le.trans (evalM_evalStage_readScoped_ge_pub ds c u x T hinc1 hg y)
    have hdy : dy (fun e => readScoped (zeroK (k + 1)) e T) c₁ 1 =
        readScoped (zeroK (k + 1)) (readScoped (zeroK (k + 1)) c₁ T) T := rfl
    conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only; rw [evalStage_lim, evalM_lim_tree]
    exact (h1.trans h2).trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM k (evalStage k ds c u (dy (fun e => readScoped (zeroK (k + 1)) e T) c₁ (n + 1) g y) x)) 0)
  | lim f ihf =>
    conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only; rw [evalStage_lim, evalM_lim_tree]
    exact (ihf 1 hc₁ hg y).trans (Ordinal.le_iSup
      (fun n => evalM k (evalStage k ds c u (readScoped (zeroK (k + 1)) c₁ (f (n + 1)) g y) x)) 0)
  | ask i f ihf =>
    conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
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
          have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (nodeB c₁ .z g y) x) ≤
              ⨅ z : {t : Tree (sig j'.val) // (0 : O) ≤ evalM j'.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u
                  (readScoped (zeroK (k' + 2)) c₁ (f (cast (oldSlot_get (oldSlot j')).symm (cast (oldSlot_get j').symm (treeToSlot j' z.val)))) g y) x) :=
            le_ciInf fun z => ihf _ hc₁ hg y
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j'.val + 1)) =>
              ⨅ z : {t : Tree (sig j'.val) // β.val ≤ evalM j'.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u
                  (readScoped (zeroK (k' + 2)) c₁ (f (cast (oldSlot_get (oldSlot j')).symm (cast (oldSlot_get j').symm (treeToSlot j' z.val)))) g y) x))
            ⟨0, h0⟩)
      · have heq : j = newSlot (sig k) := eq_newSlot_of_not_old j hj
        subst heq; rw [evalStage_ask_new]; exact ihf _ hc₁ hg y
    · have heq : i = newSlot (sig (k + 1)) := eq_newSlot_of_not_old i hi
      subst heq; rw [ownerEnv_newSlot]; exact ihf _ hc₁ hg y

/-- `stageRel k` domination of `nodeB (muK (k + 1)) .z (pendingK (k + 1) n) y` by
`pendingK (k + 1) (n + 1) y` for every `k, n : ℕ`. -/
theorem stageRel_nodeB_zero_le_pendingK_succ (k n : ℕ) (x : Tree (sig k)) (y : Tree (sig (k + 1))) :
    stageRel k x (nodeB (muK (k + 1)) .z (pendingK (k + 1) n) y) (pendingK (k + 1) (n + 1) y) := by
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
  exact evalM_evalStage_nodeB_zero_le_readScoped ds c u x (pendingK (k + 2) n .z) hmu hprev y

/-- Iterated `nfp` derivative of any function `f : O → O`. -/
noncomputable def phiIter (f : O → O) : ℕ → O → O
  | 0, α => f α
  | m + 1, α => Ordinal.nfp (phiIter f m) (α + 1)

/-- Limit over all finite `nfp`-derivatives of `f`: `phiLimit f α = ⨆ m, phiIter f m α`. -/
noncomputable def phiLimit (f : O → O) (α : O) : O :=
  ⨆ m : ℕ, phiIter f m α

private theorem iterate_le_nfp_local (f : O → O) (a : O) (n : ℕ) :
    f^[n] a ≤ Ordinal.nfp f a :=
  Ordinal.nfp_le_iff.mp le_rfl n

private theorem lt_nfp_exists_local {f : O → O} {a x : O} (hx : x < Ordinal.nfp f a) :
    ∃ n : ℕ, x < f^[n] a := by
  by_contra! h
  exact hx.not_ge (Ordinal.nfp_le h)

private theorem isSuccLimit_nfp_local {f : O → O} {a : O} (hf_gt : ∀ x, x < f x) :
    Order.IsSuccLimit (Ordinal.nfp f a) := by
  have hpos : (0 : O) < Ordinal.nfp f a :=
    (zero_le (a := a)).trans_lt ((hf_gt a).trans_le (iterate_le_nfp_local f a 1))
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt hpos, fun b hb => ?_⟩
  obtain ⟨m, hm⟩ := lt_nfp_exists_local hb.lt
  have hlt : f^[m] a < f^[m + 1] a := by
    rw [Function.iterate_succ_apply']
    exact hf_gt _
  exact hb.2 hm (hlt.trans_le (iterate_le_nfp_local f a (m + 1)))

theorem phiIter_mono {f : O → O} (hf : Monotone f) (m : ℕ) : Monotone (phiIter f m) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    intro a b hab
    refine Ordinal.nfp_le fun n => ?_
    exact (ih.iterate n (add_le_add hab le_rfl)).trans (iterate_le_nfp_local _ _ n)

theorem phiIter_gt {f : O → O} (_hf_mono : Monotone f) (hf_gt : ∀ x, x < f x) (m : ℕ) (α : O) :
    α < phiIter f m α := by
  induction m generalizing α with
  | zero => exact hf_gt α
  | succ m _ =>
    rw [phiIter]
    exact (lt_add_one α).trans_le (by simpa using iterate_le_nfp_local (phiIter f m) (α + 1) 0)

theorem phiIter_lt_omegaN_succ {k : ℕ} {f : O → O}
    (hf_lt : ∀ x, x < ΩN (k + 2) → f x < ΩN (k + 2)) (m : ℕ) {α : O} (hα : α < ΩN (k + 2)) :
    phiIter f m α < ΩN (k + 2) := by
  induction m generalizing α with
  | zero => exact hf_lt α hα
  | succ m ih =>
    have hiter : ∀ j : ℕ, (phiIter f m)^[j] (α + 1) < ΩN (k + 2) := by
      intro j
      induction j with
      | zero => exact omegaN_succ_succ hα
      | succ j ihj => rw [Function.iterate_succ_apply']; exact ih ihj
    have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 2 : ℕ) : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat]
      exact aleph0_lt_aleph_succ (k + 1)
    exact (Ordinal.nfp_le fun j =>
      Ordinal.le_iSup (fun r => (phiIter f m)^[r] (α + 1)) j).trans_lt
      (iSup_lt_omegaN_succ hnat hiter)

theorem phiIter_E {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x)
    (hf_E : ∀ x, E (f x)) (m : ℕ) (α : O) : E (phiIter f m α) := by
  cases m with
  | zero => exact hf_E α
  | succ m =>
    have hlim : Order.IsSuccLimit (phiIter f (m + 1) α) :=
      isSuccLimit_nfp_local (phiIter_gt hf_mono hf_gt m)
    apply le_antisymm _ (right_le_opow _ one_lt_omega0)
    rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
    obtain ⟨j, hj⟩ := lt_nfp_exists_local hx
    have hEj : E ((phiIter f m)^[j + 1] (α + 1)) := by
      rw [Function.iterate_succ_apply']
      exact phiIter_E hf_mono hf_gt hf_E m _
    have hxj : x < (phiIter f m)^[j + 1] (α + 1) :=
      hj.trans (by rw [Function.iterate_succ_apply']; exact phiIter_gt hf_mono hf_gt m _)
    exact (pow hEj hxj).le.trans (iterate_le_nfp_local _ _ (j + 1))

theorem phiIter_strictMono_level {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x)
    (m : ℕ) (α : O) : phiIter f m α < phiIter f (m + 1) α := by
  have h1 : phiIter f m α < phiIter f m (phiIter f m α) := phiIter_gt hf_mono hf_gt m _
  have h2 : phiIter f m (phiIter f m α) ≤ (phiIter f m)^[2] (α + 1) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    exact phiIter_mono hf_mono m (phiIter_mono hf_mono m le_self_add)
  exact h1.trans_le (h2.trans (iterate_le_nfp_local (phiIter f m) (α + 1) 2))

theorem phiLimit_mono {f : O → O} (hf : Monotone f) : Monotone (phiLimit f) := fun _ _ hab =>
  Ordinal.iSup_le fun m => (phiIter_mono hf m hab).trans (Ordinal.le_iSup (fun j => phiIter f j _) m)

theorem phiLimit_gt {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x) (α : O) :
    α < phiLimit f α :=
  (phiIter_gt hf_mono hf_gt 0 α).trans_le (Ordinal.le_iSup (fun m => phiIter f m α) 0)

theorem phiLimit_lt_omegaN_succ {k : ℕ} {f : O → O}
    (hf_lt : ∀ x, x < ΩN (k + 2) → f x < ΩN (k + 2)) {α : O} (hα : α < ΩN (k + 2)) :
    phiLimit f α < ΩN (k + 2) := by
  have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 2 : ℕ) : Ordinal.{0})) := by
    rw [Cardinal.lift_id, Cardinal.mk_nat]
    exact aleph0_lt_aleph_succ (k + 1)
  exact iSup_lt_omegaN_succ hnat (fun m => phiIter_lt_omegaN_succ hf_lt m hα)

theorem phiLimit_E {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x)
    (hf_E : ∀ x, E (f x)) (α : O) : E (phiLimit f α) := by
  have hlim : Order.IsSuccLimit (phiLimit f α) := by
    have hpos : (0 : O) < phiLimit f α :=
      (zero_le (a := α)).trans_lt (phiLimit_gt hf_mono hf_gt α)
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_of_lt hpos, fun b hb => ?_⟩
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hb.lt
    exact hb.2 hm ((phiIter_strictMono_level hf_mono hf_gt m α).trans_le
      (Ordinal.le_iSup (fun j => phiIter f j α) (m + 1)))
  apply le_antisymm _ (right_le_opow _ one_lt_omega0)
  rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
  refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hx
  exact (pow (phiIter_E hf_mono hf_gt hf_E m α) hm).le.trans
    (Ordinal.le_iSup (fun j => phiIter f j α) m)

/-- **`strM` Transfinite Jump for `nodeB (muK (k + 1)) .z`:**
If `u` is `IncStage k` and dominates `f` on `strM N k hkN`, then `nodeB (muK (k + 1)) .z u`
dominates `phiLimit f` on `strM N k hkN`. -/
theorem strM_nodeB_muK_ge_phiLimit {N k : ℕ} (hkN : k < N) {u : U (sig (k + 1))}
    (hu_inc : IncStage k u) {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x)
    (hf_lt : ∀ x, x < ΩN (k + 2) → f x < ΩN (k + 2))
    (hu_str : ∀ T : Tree (sig (k + 1)),
      strM N k hkN T < ΩN (k + 2) → f (strM N k hkN T) ≤ strM N k hkN (u T))
    {T : Tree (sig (k + 1))} (hT : strM N k hkN T < ΩN (k + 2)) :
    phiLimit f (strM N k hkN T) ≤ strM N k hkN (nodeB (muK (k + 1)) .z u T) := by
  have hiter_inc : ∀ j : ℕ, IncStage k ((muK (k + 1))^[j] u) := by
    intro j
    induction j with
    | zero => exact hu_inc
    | succ j ih => rw [Function.iterate_succ_apply']; exact incStage_muK ih
  have hiter_str : ∀ j : ℕ, ∀ W : Tree (sig (k + 1)),
      strM N k hkN W < ΩN (k + 2) →
        phiIter f j (strM N k hkN W) ≤ strM N k hkN ((muK (k + 1))^[j] u W) := by
    intro j
    induction j with
    | zero => exact hu_str
    | succ j ih =>
      intro W hW
      rw [Function.iterate_succ_apply']
      exact strM_muK_ge_nfp hkN (hiter_inc j) (phiIter_mono hf_mono j)
        (phiIter_gt hf_mono hf_gt j) (fun _ hx => phiIter_lt_omegaN_succ hf_lt j hx) ih hW
  have hmono_lvl : StrictMono (fun j : ℕ => phiIter f j (strM N k hkN T)) :=
    strictMono_nat_of_lt_succ fun j => phiIter_strictMono_level hf_mono hf_gt j _
  refine Ordinal.iSup_le fun m => ?_
  have h1 : phiIter f m (strM N k hkN T) ≤ phiIter f (2 ^ (m + 1)) (strM N k hkN T) :=
    hmono_lvl.monotone ((Nat.lt_two_pow_self (n := m)).trans
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))).le
  have h2 : phiIter f (2 ^ (m + 1)) (strM N k hkN T) ≤
      strM N k hkN (dy (muK (k + 1)) u (m + 1) T) := by
    simpa [O10Gain2.dy] using hiter_str (2 ^ (m + 1)) T hT
  have h3 : strM N k hkN (dy (muK (k + 1)) u (m + 1) T) ≤
      strM N k hkN (nodeB (muK (k + 1)) .z u T) := by
    apply strM_mono_stageRel hkN
    intro x ds c _ _ _ u₀ _
    rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u₀ (dy (muK (k + 1)) u (j + 1) T) x)) m
  exact h1.trans (h2.trans h3)

/-- Iterated `phiLimit` hierarchy starting from `phiStep 1`:
`phiOmegaIter 0 = phiStep 1` (reflects `0`), `phiOmegaIter (n + 1) = phiLimit (phiOmegaIter n)`
(reflects `ω * (n + 1)`). -/
noncomputable def phiOmegaIter : ℕ → O → O
  | 0 => phiStep 1
  | n + 1 => phiLimit (phiOmegaIter n)

theorem phiOmegaIter_props (n : ℕ) :
    Monotone (phiOmegaIter n) ∧
    (∀ x, x < phiOmegaIter n x) ∧
    (∀ {k : ℕ} (x : O), x < ΩN (k + 2) → phiOmegaIter n x < ΩN (k + 2)) ∧
    (∀ x, E (phiOmegaIter n x)) := by
  induction n with
  | zero =>
    exact ⟨phiStep_mono 1, phiStep_gt 1, fun x hx => phiStep_lt_omegaN_succ 1 hx, phiStep_E 0⟩
  | succ n ih =>
    rcases ih with ⟨hm, hgt, hlt, hE⟩
    exact ⟨phiLimit_mono hm, phiLimit_gt hm hgt, fun x hx => phiLimit_lt_omegaN_succ hlt hx,
      phiLimit_E hm hgt hE⟩

/-- **Uniform `phiOmegaIter` Lower Bound on `pendingK (k + 1) n` for ALL `k < N` and ALL `n : ℕ`:**
`phiOmegaIter n (strM N k hkN T) ≤ strM N k hkN (pendingK (k + 1) n T)`. -/
theorem strM_pendingK_phiOmegaIter {N k : ℕ} (hkN : k < N) (n : ℕ) :
    ∀ T : Tree (sig (k + 1)), strM N k hkN T < ΩN (k + 2) →
      phiOmegaIter n (strM N k hkN T) ≤ strM N k hkN (pendingK (k + 1) n T) := by
  induction n with
  | zero =>
    intro T hT
    exact strM_pendingK_phiStep hkN 0 T hT
  | succ n ih =>
    intro T hT
    rcases phiOmegaIter_props n with ⟨hm, hgt, hlt, _⟩
    exact (strM_nodeB_muK_ge_phiLimit hkN (incStage_pendingK k n) hm hgt (fun x hx => hlt x hx) ih hT).trans
      (strM_mono_stageRel hkN (fun x => stageRel_nodeB_zero_le_pendingK_succ k n x T))

theorem genReflect_phiIter {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x)
    (hf_E : ∀ x, E (f x)) {β : O}
    (hf_ref : ∀ α, GenReflect [baseN 2] (fsN 2 1) (f α) β) (m : ℕ) (α : O) :
    GenReflect [baseN 2] (fsN 2 1) (phiIter f m α) (β + (m : O)) := by
  induction m generalizing α with
  | zero =>
    simpa [phiIter] using hf_ref α
  | succ m ih =>
    rw [GenReflect]
    refine ⟨phiIter_E hf_mono hf_gt hf_E (m + 1) α, ?_⟩
    intro u hu _ x hx
    have hu_le : u ≤ β + (m : O) := by
      have hu' : u < (β + (m : O)) + 1 := by simpa [Nat.cast_succ, add_assoc] using hu
      exact Order.le_of_lt_add_one hu'
    obtain ⟨j, hj⟩ := lt_nfp_exists_local hx
    let c := (phiIter f m)^[j + 1] (α + 1)
    have hc_eq : c = phiIter f m ((phiIter f m)^[j] (α + 1)) :=
      Function.iterate_succ_apply' (phiIter f m) j (α + 1)
    have hxc : x < c := hj.trans (hc_eq ▸ phiIter_gt hf_mono hf_gt m _)
    have hcb : c < phiIter f (m + 1) α := by
      have h1 : c < phiIter f m c := phiIter_gt hf_mono hf_gt m c
      have h2 : phiIter f m c = (phiIter f m)^[j + 2] (α + 1) := by
        rw [Function.iterate_succ_apply']
      exact h1.trans_le (h2 ▸ iterate_le_nfp_local (phiIter f m) (α + 1) (j + 2))
    exact ⟨c, hxc, hcb, (hc_eq ▸ ih _).down hu_le⟩

theorem genReflect_phiLimit {f : O → O} (hf_mono : Monotone f) (hf_gt : ∀ x, x < f x)
    (hf_E : ∀ x, E (f x)) {β : O}
    (hf_ref : ∀ α, GenReflect [baseN 2] (fsN 2 1) (f α) β) (α : O) :
    GenReflect [baseN 2] (fsN 2 1) (phiLimit f α) (β + ω) := by
  rw [GenReflect]
  refine ⟨phiLimit_E hf_mono hf_gt hf_E α, ?_⟩
  intro u hu _ x hx
  obtain ⟨k, hk⟩ : ∃ k : ℕ, u < β + (k : O) := by
    rcases lt_or_ge u β with huβ | hβu
    · exact ⟨1, huβ.trans (lt_add_of_pos_right β (by simp))⟩
    · have hsub : u - β < ω := by
        by_contra! hge
        exact hu.not_ge (by
          rw [← Ordinal.add_sub_cancel_of_le hβu]
          exact add_le_add le_rfl hge)
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub
      refine ⟨k + 1, ?_⟩
      have heq : β + (k : O) = u := by
        rw [← hk, Ordinal.add_sub_cancel_of_le hβu]
      rw [← heq, Nat.cast_succ, ← add_assoc]
      exact lt_add_one _
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hx
  let r : ℕ := max k m + 1
  have hmono_lvl : StrictMono (fun j : ℕ => phiIter f j α) :=
    strictMono_nat_of_lt_succ fun j => phiIter_strictMono_level hf_mono hf_gt j α
  have hxc : x < phiIter f r α :=
    hm.trans (hmono_lvl (Nat.lt_succ_of_le (le_max_right k m)))
  have hcb : phiIter f r α < phiLimit f α :=
    (phiIter_strictMono_level hf_mono hf_gt r α).trans_le
      (Ordinal.le_iSup (fun j => phiIter f j α) (r + 1))
  have hu_le : u ≤ β + (r : O) :=
    hk.le.trans (add_le_add le_rfl (by exact_mod_cast (le_max_left k m).trans (Nat.le_succ _)))
  exact ⟨phiIter f r α, hxc, hcb, (genReflect_phiIter hf_mono hf_gt hf_E hf_ref r α).down hu_le⟩

theorem genReflect_two_one_phiOmegaIter (n : ℕ) (α : O) :
    GenReflect [baseN 2] (fsN 2 1) (phiOmegaIter n α) (ω * (n : O)) := by
  induction n generalizing α with
  | zero =>
    simpa [phiOmegaIter] using genReflect_two_one_phiStep 0 α
  | succ n ih =>
    rcases phiOmegaIter_props n with ⟨hm, hgt, _, hE⟩
    have hmul : ω * ((n + 1 : ℕ) : O) = ω * (n : O) + ω := by
      rw [Nat.cast_succ, mul_add, mul_one]
    rw [hmul]
    exact genReflect_phiLimit hm hgt hE ih α

/-- **Breaking the Finite-`n` `psiN 2 1 n` Barrier Uniformly for Every `n : ℕ`:**
`pendingK 1 n .z` attains `MultiStrongK 2 0 _ (psiN 2 1 (ω * n))` unconditionally in ZFC. -/
theorem multiStrongK_pendingK_psiN_omega_mul (n : ℕ) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ω * (n : O))) (pendingK 1 n .z) := by
  have hlt : psiN 2 1 (ω * (n : O)) < ΩN 2 := (psiN_spec 2 1 (ω * (n : O))).2.1
  rw [multiStrongK_iff_le_strM (by omega) hlt]
  rcases phiOmegaIter_props n with ⟨hm, hgt, hlt_phi, _⟩
  have hgt_base : baseN 1 < phiOmegaIter n (ΩN 1) := by
    simpa [baseN] using hgt (ΩN 1)
  have hpsi_le : psiN 2 1 (ω * (n : O)) ≤ phiOmegaIter n (ΩN 1) :=
    genPsi_le hgt_base (genReflect_two_one_phiOmegaIter n (ΩN 1))
  rcases lt_or_eq_of_le (strM_le_omegaN (N := 2) (k := 0) (by omega) (.z : Tree (sig 1))) with hz_lt | hz_eq
  · exact hpsi_le.trans ((hm (omegaN_succ_le_strM (N := 2) (k := 0) (by omega) .z)).trans
      (strM_pendingK_phiOmegaIter (N := 2) (k := 0) (by omega) n .z hz_lt))
  · have htop : ΩN 2 ≤ strM 2 0 (by omega) (pendingK 1 n .z) :=
      hz_eq ▸ strM_le_of_incStage (N := 2) (k := 0) (by omega) (incStage_pendingK 0 n) .z
    exact hlt.le.trans htop

/-- **Fixed-`n = 1` Transfinite Strength Breakthrough:**
`pendingK 1 1 .z` alone attains `MultiStrongK 2 0 _ (psiN 2 1 ω)` unconditionally in ZFC,
strictly exceeding every finite `psiN 2 1 n` (`ConeDownStrMVeblen`). -/
theorem multiStrongK_pendingK_1_psiN_omega :
    MultiStrongK 2 0 (by omega) (psiN 2 1 ω) (pendingK 1 1 .z) := by
  simpa using multiStrongK_pendingK_psiN_omega_mul 1

end NodeBTransfiniteBridge

/-! ### Section 3: Exact Obstructions for `tailStrM` and `stageRel`-Monotone `strM` -/

section TailAndThresholdObstructions

/-- Tail multi-stage strength: `MultiStrongK` relaxed from `p = 0` to `∃ p < ΩN (k + 1)`. -/
def TailMultiStrongK (N k : ℕ) (hkN : k < N) (α : O) (T : Tree (sig (k + 1))) : Prop :=
  ∃ p < ΩN (k + 1), ∀ m : ℕ, (stageT N k hkN m).R p α (one T)

/-- Tail strength measure `tailStrM N k hkN T : O`. -/
noncomputable def tailStrM (N k : ℕ) (hkN : k < N) (T : Tree (sig (k + 1))) : O :=
  sSup { α : O | α < ΩN (k + 2) ∧ TailMultiStrongK N k hkN α T }

theorem strM_le_tailStrM {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    strM N k hkN T ≤ tailStrM N k hkN T := by
  refine csSup_le' ?_
  rintro α ⟨hα_lt, hα_ms⟩
  exact le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩ ⟨hα_lt, 0, omegaN_pos (k + 1), hα_ms⟩

theorem tailStrM_le_of_stageRel_tail {N k : ℕ} (hkN : k < N) {T₁ T₂ : Tree (sig (k + 1))}
    {p₀ : O} (hp₀ : p₀ < ΩN (k + 1))
    (hrel : ∀ x : Tree (sig k), p₀ ≤ evalM k x → stageRel k x T₁ T₂) :
    tailStrM N k hkN T₁ ≤ tailStrM N k hkN T₂ := by
  refine csSup_le' ?_
  rintro α ⟨hα_lt, p₁, hp₁, hR⟩
  refine le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩ ⟨hα_lt, max p₀ p₁, max_lt hp₀ hp₁, fun m => ?_⟩
  apply (stageT N k hkN m).project ((stageT N k hkN m).weaken (hR m) (le_max_right p₀ p₁) le_rfl)
  rintro x hx _ rfl
  refine ⟨T₁, rfl, ?_⟩
  rw [stageT_r]
  exact hrel x ((le_max_left p₀ p₁).trans hx)

/-- Helper uncasting the level-0 slot of `sig 1 = extend (sig 0)`. -/
private def uncast0 (w : (extend (sig 0)).get (newSlot (sig 0))) : Tree (sig 0) :=
  cast (newSlot_get (sig 0)) w

private theorem uncast0_cast (x : Tree (sig 0)) :
    uncast0 (cast (newSlot_get (sig 0)).symm x) = x := by
  simp [uncast0]

/-- Diagonal family `diagFam T₀ y` that agrees with `T₀` everywhere except at `evalM 0 x = evalM 0 y`,
where it drops to `.z`. -/
noncomputable def diagFam (T₀ : Tree (sig 1)) (y : Tree (sig 0)) : Tree (sig 1) :=
  .ask (newSlot (sig 0)) fun w =>
    @ite _ (evalM 0 (uncast0 w) = evalM 0 y) (Classical.dec _) .z T₀

/-- **Obstruction 1 (Diagonal Collapse of `tailStrM` and `strM`):**
For EVERY `T₀ : Tree (sig 1)`, every branch `diagFam T₀ y` has `tailStrM` at least `tailStrM T₀`
(and at least `strM T₀`), yet `.ask (newSlot (sig 0)) (fun w => diagFam T₀ (uncast0 w))`
evaluates identically to `.z` at every `x : Tree (sig 0)` and therefore collapses to `tailStrM .z`
(and `strM .z`). -/
theorem tailStrM_diag_collapse (T₀ : Tree (sig 1)) :
    let F : (extend (sig 0)).get (newSlot (sig 0)) → Tree (sig 1) :=
      fun w => diagFam T₀ (uncast0 w)
    (∀ y : Tree (sig 0), tailStrM 2 0 (by omega) T₀ ≤ tailStrM 2 0 (by omega) (diagFam T₀ y)) ∧
    (∀ ds c u x, evalStage 0 ds c u (.ask (newSlot (sig 0)) F) x = evalStage 0 ds c u .z x) ∧
    tailStrM 2 0 (by omega) (.ask (newSlot (sig 0)) F) = tailStrM 2 0 (by omega) .z ∧
    strM 2 0 (by omega) (.ask (newSlot (sig 0)) F) = strM 2 0 (by omega) .z := by
  intro F
  have hbranch : ∀ y : Tree (sig 0),
      tailStrM 2 0 (by omega) T₀ ≤ tailStrM 2 0 (by omega) (diagFam T₀ y) := by
    intro y
    have hp : evalM 0 y + 1 < ΩN 1 :=
      plus (omegaN_succ_E 0) (evalM_lt_omegaN_succ 0 y) (big (omegaN_succ_E 0))
    refine tailStrM_le_of_stageRel_tail (by omega) hp fun x hx => ?_
    intro ds c q _ _ u _
    have hne : evalM 0 x ≠ evalM 0 y := by
      intro heq
      exact (lt_add_one (evalM 0 y)).not_ge (heq ▸ hx)
    rw [diagFam, evalStage_ask_new]
    erw [uncast0_cast]
    rw [if_neg hne]
  have heval : ∀ ds c u x,
      evalStage 0 ds c u (.ask (newSlot (sig 0)) F) x = evalStage 0 ds c u .z x := by
    intro ds c u x
    rw [evalStage_ask_new]
    dsimp only [F]
    erw [uncast0_cast]
    rw [diagFam, evalStage_ask_new]
    erw [uncast0_cast]
    rw [if_pos rfl]
  have htail_eq : tailStrM 2 0 (by omega) (.ask (newSlot (sig 0)) F) =
      tailStrM 2 0 (by omega) .z := by
    apply le_antisymm
    · refine tailStrM_le_of_stageRel_tail (by omega) (omegaN_pos 1) fun x _ => ?_
      intro ds c _ _ _ u _; rw [heval]
    · refine tailStrM_le_of_stageRel_tail (by omega) (omegaN_pos 1) fun x _ => ?_
      intro ds c _ _ _ u _; rw [heval]
  have hstr_eq : strM 2 0 (by omega) (.ask (newSlot (sig 0)) F) =
      strM 2 0 (by omega) .z := by
    apply le_antisymm
    · refine strM_mono_stageRel (by omega) fun x ds c _ _ _ u _ => ?_; rw [heval]
    · refine strM_mono_stageRel (by omega) fun x ds c _ _ _ u _ => ?_; rw [heval]
  exact ⟨hbranch, heval, htail_eq, hstr_eq⟩

/-- Countable closure threshold `threshA0 := evalM 0 (nodeF (zeroK 0 (muK 0) (seedK 0)) .z .z) < ΩN 1`. -/
noncomputable def threshA0 : O :=
  evalM 0 (nodeF (zeroK 0 (muK 0) (seedK 0)) .z .z)

/-- `stageRel 0`-monotone threshold family: `.z` below `threshA0`, and `T₀` from `threshA0` onward. -/
noncomputable def threshFam (T₀ : Tree (sig 1)) : (extend (sig 0)).get (newSlot (sig 0)) → Tree (sig 1) :=
  fun w => @ite _ (evalM 0 (uncast0 w) < threshA0) (Classical.dec _) .z T₀

/-- `threshFam T₀` is `stageRel 0`-monotone in `evalM 0` for every `T₀ : Tree (sig 1)`. -/
theorem threshFam_stageRel_mono (T₀ : Tree (sig 1))
    {t₁ t₂ : Tree (sig 0)} (hle : evalM 0 t₁ ≤ evalM 0 t₂) (x : Tree (sig 0)) :
    stageRel 0 x (threshFam T₀ (cast (newSlot_get (sig 0)).symm t₁))
      (threshFam T₀ (cast (newSlot_get (sig 0)).symm t₂)) := by
  dsimp only [threshFam]
  rw [uncast0_cast, uncast0_cast]
  split_ifs with h1 h2 h2
  · exact fun _ _ _ _ _ _ _ => le_rfl
  · exact stageRel_zero_le 0 x T₀
  · exact False.elim (h1 (lt_of_le_of_lt hle h2))
  · exact fun _ _ _ _ _ _ _ => le_rfl

/-- **Obstruction 2 (Monotone Threshold Ceiling for `strM` at `p = 0`):**
Even restricting to `stageRel 0`-monotone families, `threshFam T₀` equals `T₀` on the entire
tail `threshA0 ≤ evalM 0 t`, yet for EVERY `T₀ : Tree (sig 1)` and EVERY `t : O`:
`StrongExtK 2 0 _ t (.ask (newSlot (sig 0)) (threshFam T₀)) → psiN 2 0 t ≤ threshA0`.
In particular, `psiN 2 0 (strM 2 0 _ (.ask (newSlot (sig 0)) (threshFam T₀))) ≤ threshA0 < psiN 2 0 (capN 2)`,
uniformly independent of `T₀`. -/
theorem strM_mono_threshold_bound (T₀ : Tree (sig 1)) :
    (∀ t : Tree (sig 0), threshA0 ≤ evalM 0 t →
      threshFam T₀ (cast (newSlot_get (sig 0)).symm t) = T₀) ∧
    (∀ t : O, StrongExtK 2 0 (by omega) t (.ask (newSlot (sig 0)) (threshFam T₀)) →
      psiN 2 0 t ≤ threshA0) ∧
    psiN 2 0 (strM 2 0 (by omega) (.ask (newSlot (sig 0)) (threshFam T₀))) ≤ threshA0 ∧
    threshA0 < psiN 2 0 (capN 2) := by
  let T : Tree (sig 1) := .ask (newSlot (sig 0)) (threshFam T₀)
  let g₀ : U (sig 0) := zeroK 0 (muK 0) (seedK 0)
  let g₁ : U (sig 0) := readScoped (zeroK 0) (muK 0) T (seedK 0)
  have htail : ∀ t : Tree (sig 0), threshA0 ≤ evalM 0 t →
      threshFam T₀ (cast (newSlot_get (sig 0)).symm t) = T₀ := by
    intro t ht
    dsimp only [threshFam]
    rw [uncast0_cast, if_neg (not_lt_of_ge ht)]
  have hg0_inc : ∀ x : Tree (sig 0), evalM 0 x < evalM 0 (g₀ x) := by
    intro x
    have h1 := evalM_seedK_gt 0 x
    have h2 : evalM 0 (seedK 0 x) < evalM 0 (muK 0 (seedK 0) x) :=
      incC_muK 0 (seedK 0) (incK_seedK 0) x
    have h3 : evalM 0 (muK 0 (seedK 0) x) + 1 ≤ evalM 0 (g₀ x) :=
      evalM_zeroK_ge (incC_muK 0) (incK_seedK 0) x
    exact (h1.trans h2).trans ((lt_add_one _).trans_le h3)
  have hg0_mono : StrictMono (fun n : ℕ => evalM 0 (g₀^[n] .z)) :=
    strictMono_nat_of_lt_succ fun n => by rw [Function.iterate_succ_apply']; exact hg0_inc _
  have hg0_lt : ∀ n : ℕ, evalM 0 (g₀^[n] .z) < threshA0 := by
    intro n
    rw [threshA0, nodeF, evalM_lim_tree]
    have hlt : n < 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n)).trans
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
    exact (hg0_mono hlt).trans_le (Ordinal.le_iSup (fun j => evalM 0 (dy g₀ .z (j + 1))) n)
  have hg1_eq : ∀ x : Tree (sig 0), evalM 0 x < threshA0 → g₁ x = g₀ x := by
    intro x hx
    change readScoped (zeroK 0) (muK 0) (.ask (newSlot (sig 0)) (threshFam T₀)) (seedK 0) x = g₀ x
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    rw [ownerEnv_newSlot]
    dsimp only [threshFam]
    rw [uncast0_cast, if_pos hx, DotConeOwnerComposition.readScoped.eq_def]
  have hiter_eq : ∀ n : ℕ, g₁^[n] .z = g₀^[n] .z := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hg1_eq _ (hg0_lt n)
  have hnodeF_eq : evalM 0 (nodeF g₁ .z .z) = threshA0 := by
    rw [threshA0, nodeF, nodeF, evalM_lim_tree, evalM_lim_tree]
    congr 1
    funext n
    simp only [O10Gain2.dy, hiter_eq]
    rfl
  have hstrong : ∀ t : O, StrongExtK 2 0 (by omega) t T → psiN 2 0 t ≤ threshA0 := by
    intro t ht
    have hb : (extBodiesK 2 0 (by omega)).R 0 (bill (ΩN 1) t)
        (pair (readScoped (zeroK 0)) (one (muK 0)) (one T)) :=
      ht le_rfl (muK_rank_ext 2 0 (by omega))
    have hg : BaseK 2 0 0 (bill 0 (bill (ΩN 1) t))
        (pair (fun g b => b g) (one (seedK 0))
          (pair (readScoped (zeroK 0)) (one (muK 0)) (one T))) :=
      hb.2 le_rfl (seedK_base 2 0)
    have hmem : pair (fun g b => b g) (one (seedK 0))
        (pair (readScoped (zeroK 0)) (one (muK 0)) (one T)) g₁ :=
      ⟨seedK 0, rfl, readScoped (zeroK 0) (muK 0) T, ⟨muK 0, rfl, T, rfl, rfl⟩, rfl⟩
    have horb := orbitK_nodeF hg hmem (x := .z) (zero_le (a := _))
    rw [hnodeF_eq] at horb
    have hlow : t ≤ bill 0 (bill (ΩN 1) t) :=
      ((right_le_opow _ one_lt_omega0).trans le_add_self).trans
        ((right_le_opow _ one_lt_omega0).trans le_add_self)
    have hpos : baseN 0 < threshA0 := by
      simpa [baseN, evalM_zero_tree] using horb.1
    exact genPsi_le hpos (horb.2.down hlow)
  have hstr_bound : psiN 2 0 (strM 2 0 (by omega) T) ≤ threshA0 :=
    hstrong (strM 2 0 (by omega) T) (multiStrongK_strM (by omega) T 0)
  have ha0_lt : threshA0 < psiN 2 0 (capN 2) := by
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
    have hseed := ConeUpUnaryPsiN.reflectU_seed (N := 2) (r := 0) (by omega)
      (ConeUpUnaryPsiN.readyOk_R0 2) none (bounded_none 0) M
    have hmu := ConeUpUnaryPsiN.reflectC_mu (N := 2) (r := 0) (by omega)
      (ConeUpUnaryPsiN.readyOk_R0 2) none (bounded_none 0) M
    have hbaseH : baseN 2 ∈ ConeUpUnaryPsiN.HullBelow 2 1 M :=
      fun _ _ => GenHull.c (List.mem_singleton_self _)
    have hzero := ConeUpUnaryPsiN.reflectC_zero (N := 2) (r := 0) (by omega)
      (ConeUpUnaryPsiN.readyOk_R0 2) none (bounded_none 0) hbaseH hmu
    have h0_H : (0 : O) ∈ ConeUpUnaryPsiN.HullBelow 2 1 M :=
      fun m hm => GenHull.old (hV m hm).2.2.2
    have hg0_u := hzero M 0 (seedK 0)
      (fun _ _ => le_refl _) hV h0_H hseed
    have hsum_H : (0 : O) + ω ^ (baseN 2 + baseN 2) ∈
        ConeUpUnaryPsiN.HullBelow 2 1 M :=
      fun m hm => GenHull.add (h0_H m hm)
        (GenHull.exp (GenHull.add (hbaseH m hm) (hbaseH m hm)))
    have hu := hmu M ((0 : O) + ω ^ (baseN 2 + baseN 2)) g₀
      (fun _ _ => le_refl _) hV hsum_H hg0_u
    have h0_lt_psi1 : (0 : O) < psiN 2 0 1 := ep (psiN_E 2 0 1)
    have hM0_lt_psi1 : M 0 < psiN 2 0 1 := by
      have h01 : psiN 2 0 0 < psiN 2 0 1 :=
        psiN_lt_of_hull zero_lt_one (GenHull.old h0_lt_psi1)
      exact ConeUpUnaryPsiN.add_one_lt_of_E (psiN_E 2 0 1) h01
    have ht : ConeUpUnaryPsiN.InTree 2 0 M
        (psiN 2 0 (1 + ω ^ (((0 : O) + ω ^ (baseN 2 + baseN 2)) + ω ^ baseN 2)))
        (muK 0 g₀ .z) :=
      hu M 1 (fun _ _ => le_refl _) hV (ConeUpUnaryPsiN.hullBelow_one (ConeUpUnaryPsiN.validM_pos hV))
        hM0_lt_psi1 0 .z h0_lt_psi1 (ConeUpUnaryPsiN.hullBelow_zero 2 M 0)
        (ConeUpUnaryPsiN.inTree_z 2 0 M 0)
    have hle : threshA0 ≤
        psiN 2 0 (1 + ω ^ (((0 : O) + ω ^ (baseN 2 + baseN 2)) + ω ^ baseN 2)) := by
      have heq : nodeF g₀ .z .z = muK 0 g₀ .z := rfl
      rw [threshA0, heq, evalM_zero_level]
      exact ConeUpUnaryPsiN.height_le_of_inTree ht
    have hbase_lt : baseN 2 < capN 2 := baseN_lt_capN 2
    have hbb_lt : ω ^ (baseN 2 + baseN 2) < capN 2 :=
      pow (capN_E 2) (plus (capN_E 2) hbase_lt hbase_lt)
    have hsum_lt : ((0 : O) + ω ^ (baseN 2 + baseN 2)) + ω ^ baseN 2 < capN 2 := by
      simpa using plus (capN_E 2) hbb_lt (pow (capN_E 2) hbase_lt)
    have harg_lt : 1 + ω ^ (((0 : O) + ω ^ (baseN 2 + baseN 2)) + ω ^ baseN 2) < capN 2 :=
      plus (capN_E 2) (big (capN_E 2)) (pow (capN_E 2) hsum_lt)
    have hbase_mem : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2)) (baseN 2) :=
      GenHull.c (List.mem_singleton_self _)
    have h0_mem : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2)) 0 :=
      GenHull.old (ep (psiN_E 2 0 (capN 2)))
    have harg_mem : GenHull [baseN 2] (fsN 2 0) (psiN 2 0 (capN 2))
        (1 + ω ^ (((0 : O) + ω ^ (baseN 2 + baseN 2)) + ω ^ baseN 2)) :=
      GenHull.add
        (by simpa [opow_zero] using GenHull.exp h0_mem)
        (GenHull.exp (GenHull.add (GenHull.add h0_mem (GenHull.exp (GenHull.add hbase_mem hbase_mem)))
          (GenHull.exp hbase_mem)))
    exact hle.trans_lt (psiN_lt_of_hull harg_lt harg_mem)
  exact ⟨htail, hstrong, hstr_bound, ha0_lt⟩

end TailAndThresholdObstructions

/-! ### Section 4: `R1Calculator` Sanity Check & Axiom Audit -/

section SanityAndAxioms

theorem r1_cone_down_transfer2_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end SanityAndAxioms

end LogicUnity.CrossRepo.ConeDownTransfer2

#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.multiStrongK_succ
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.multiStrongK_lim_branch
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.multiStrongK_algsK_i
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.multiStrongK_ask_new_pointwise
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.multiStrongK_ask_new_diag
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.strM_succ_ge
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.strM_lim_ge
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.strM_algsK_i_ge
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.evalM_evalStage_nodeB_zero_le_readScoped
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.stageRel_nodeB_zero_le_pendingK_succ
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.strM_pendingK_phiOmegaIter
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.multiStrongK_pendingK_psiN_omega_mul
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.multiStrongK_pendingK_1_psiN_omega
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.tailStrM_diag_collapse
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.strM_mono_threshold_bound
#print axioms LogicUnity.CrossRepo.ConeDownTransfer2.r1_cone_down_transfer2_check

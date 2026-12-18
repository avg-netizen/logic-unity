import LogicUnity.CrossRepo.ConeDownCrossLevelBridge
import R1Calculator

/-!
# CONE (Down Direction): Family-Uniform `MultiStrongKF` `muK` Tower,
# `psiN N (k + 1) (ΩN (k + 1))` Barrier Crossing, and Exact `Tree (sig (k + 1))` Obstruction

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction:
`∀ k, ∃ m, index (level k) < fundamentalGain m`) on top of
`LogicUnity.CrossRepo.ConeDownCrossLevelBridge` under the fresh module
`LogicUnity.CrossRepo.ConeDownFamilyMuTower`:

- **Section 1 (Exact `Tree (sig (k + 1))` `evalM` vs `strM` Obstruction):**
  Sharpens `not_baseK_pointwise_diagonal` from `U (sig 0)` directly to `Tree (sig (k + 1))` for
  all `N ≥ 1`, `k < N`: for every `γ < ΩN (k + 2)`, constructs an explicit `T : Tree (sig (k + 1))`
  (via a double `.ask (newSlot (sig k))` equality check) with `evalM (k + 1) T = γ`, yet
  `∀ ds c u x, evalStage k ds c u T x = evalStage k ds c u .z x` and `strM N k hkN T = strM N k hkN .z`.
- **Section 2 (`GenHull` Gap, `psiN` Bounds Below `ΩN (k + 2)`, and `genPsi` Hull-Transfer Lemma):**
  Proves the `GenHull [baseN N] (fsN N k) a` dichotomy (`< a` or `≥ ε_ (ΩN (k + 1) + 1)`) for
  `k + 1 < N`, sharp two-sided bounds on `psiN N (k + 1)` below `ε_ (ΩN (k + 1) + 1)`
  (`eps_add_le_psiN`, `psiN_le_eps_opow`, `psiN_omegaN_succ_le_eps_double`), the 5-line general
  `genPsi` hull-transfer lemma (`exists_genHull_lt_of_psiN_lt_genPsi`), and
  `psiN 2 1 (ΩN 2) ≤ Ordinal.veblen 2 (ΩN 1 + 1)`.
- **Section 3 (Family-Uniform `EpsLiftF` / `EpsLift` and `stageRel` Infrastructure):**
  Defines `EpsLiftF` / `EpsLift` on `MultiStrongKF N k hkN`, proves `ε_ (α + 1) = nfp (ω^·) (ε_ α + 1)`,
  the rolling `ω`-iteration lemma (`epsLiftF_roll`), and `stageRel` domination of `muK (k + 1)` by
  `pendingK (k + 1) (n + 1)`.
- **Section 4 (`innerF` Transfinite Lift and `.ask (newSlot)` `MultiStrongKF` Diagonalization):**
  Proves uniformly for all `N ≥ 2`, `k + 1 < N`, and `i < ΩN (k + 1)` that `(innerAlg k).f g (weaken z)`
  lifts `EpsLiftF` by `ω ^ (1 + i)` (`epsLiftF_innerF_weaken`), and diagonalizes `.ask (newSlot (sig k))`
  via the `Cl` closure trick to obtain
  `epsLift_muK_step : EpsLift N k hkN β g → EpsLift N k hkN (β * ΩN (k + 1)) (muK (k + 1) g)`
  for all `β` with `1 ≤ β` and `β < ΩN (k + 1) ^ ω`.
- **Section 5 (Unconditional `ΩN (k + 1) ^ n` Tower for `pendingK (k + 1) n .z` & `N = 2` Corollaries):**
  Proves unconditionally in ZFC for all `N ≥ 2`, `k + 1 < N`, and `n : ℕ`:
  - `MultiStrongK N k hkN (ε_ (ΩN (k + 1) + ΩN (k + 1) ^ n)) (pendingK (k + 1) n .z)`,
  - `MultiStrongK N k hkN (psiN N (k + 1) (ΩN (k + 1))) (pendingK (k + 1) 1 .z)`,
  - `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 1)) (pendingK 1 1 .z)` and
    `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 1 + 1)) (pendingK 1 2 .z)`
  (strictly breaking the `ε_ (ΩN (k + 1) + 1) = psiN N (k + 1) 0` ceiling of `ConeDownStepB` and
  `ConeDownCrossLevelBridge`).
- **Section 6 (`R1Calculator` Checks & `#print axioms`).**
-/

namespace LogicUnity.CrossRepo.ConeDownFamilyMuTower

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

/-! ### Section 1: Exact `Tree (sig (k + 1))` `evalM` vs `strM` Obstruction -/

section TreeObstruction

private theorem nonempty_above_evalM' (k : ℕ) (α : O) (hα : α < ΩN (k + 1)) :
    Nonempty {t : Tree (sig k) // α ≤ evalM k t} := by
  obtain ⟨t, ht⟩ := exists_repM k α hα
  exact ⟨⟨t, ht.ge⟩⟩

private theorem evalM_cast_newSlot_aux (k m : ℕ) (hm : m = k)
    (h1 : Tree (sig m) = (sig (k + 1)).get (newSlot (sig k))) (x : Tree (sig m)) :
    evalM m x = evalM k (cast (newSlot_get (sig k)) (cast h1 x)) := by
  subst hm
  rw [cast_cast]
  rfl

/-- For EVERY `k : ℕ` and EVERY `γ < ΩN (k + 2)`, there is an explicit `T : Tree (sig (k + 1))`
(built via a double `.ask (newSlot (sig k))` equality check) whose ZFC height `evalM (k + 1) T`
equals `γ`, yet `evalStage k ds c u T x = evalStage k ds c u .z x` identically for all
`ds, c, u, x`. -/
theorem exists_evalM_eq_evalStage_eq_zero (k : ℕ) {γ : O} (hγ : γ < ΩN (k + 2)) :
    ∃ T : Tree (sig (k + 1)),
      evalM (k + 1) T = γ ∧
      ∀ (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k)),
        evalStage k ds c u T x = evalStage k ds c u .z x := by
  classical
  obtain ⟨B, hB⟩ := exists_repM (k + 1) γ hγ
  let r : Fin (sig (k + 1)).length := newSlot (sig k)
  let T : Tree (sig (k + 1)) :=
    .ask r fun z => .ask r fun w =>
      if evalM k (cast (newSlot_get (sig k)) w) = evalM k (cast (newSlot_get (sig k)) z)
      then .z else B
  refine ⟨T, ?_, ?_⟩
  · have hr_val : r.val = k := sig_length k
    have hinner : ∀ (z : (sig (k + 1)).get r),
        evalM (k + 1) (.ask r fun w =>
          if evalM k (cast (newSlot_get (sig k)) w) = evalM k (cast (newSlot_get (sig k)) z)
          then .z else B) = γ := by
      intro z
      rw [evalM_ask_tree]
      apply le_antisymm
      · refine Ordinal.iSup_le fun α => ?_
        haveI : Nonempty {t : Tree (sig r.val) // α.val ≤ evalM r.val t} :=
          nonempty_above_evalM' r.val α.val α.2
        obtain ⟨x₀⟩ := ‹Nonempty {t : Tree (sig r.val) // α.val ≤ evalM r.val t}›
        refine (ciInf_le (OrderBot.bddBelow _) x₀).trans ?_
        split_ifs
        · rw [evalM_zero_tree]; exact zero_le (a := γ)
        · exact hB.le
      · let α₀ : O := evalM k (cast (newSlot_get (sig k)) z) + 1
        have hα₀ : α₀ < ΩN (r.val + 1) := by
          rw [hr_val]
          exact omegaN_succ_succ (evalM_lt_omegaN_succ k _)
        refine le_trans ?_ (Ordinal.le_iSup
          (fun α : Set.Iio (ΩN (r.val + 1)) =>
            ⨅ x : {t : Tree (sig r.val) // α.val ≤ evalM r.val t},
              evalM (k + 1) (if evalM k (cast (newSlot_get (sig k)) (treeToSlot r x.val)) =
                evalM k (cast (newSlot_get (sig k)) z) then .z else B))
          ⟨α₀, hα₀⟩)
        haveI : Nonempty {t : Tree (sig r.val) // α₀ ≤ evalM r.val t} :=
          nonempty_above_evalM' r.val α₀ hα₀
        refine le_ciInf fun x => ?_
        have hne : evalM k (cast (newSlot_get (sig k)) (treeToSlot r x.val)) ≠
            evalM k (cast (newSlot_get (sig k)) z) := by
          have hge : α₀ ≤ evalM k (cast (newSlot_get (sig k)) (treeToSlot r x.val)) := by
            have hx := x.2
            have heq : evalM r.val x.val = evalM k (cast (newSlot_get (sig k)) (treeToSlot r x.val)) :=
              evalM_cast_newSlot_aux k r.val hr_val (sig_get_eq (k + 1) r).symm x.val
            exact heq ▸ hx
          exact (lt_of_lt_of_le (lt_add_one _) hge).ne'
        rw [if_neg hne, hB]
    rw [evalM_ask_tree]
    apply le_antisymm
    · refine Ordinal.iSup_le fun α => ?_
      haveI : Nonempty {t : Tree (sig r.val) // α.val ≤ evalM r.val t} :=
        nonempty_above_evalM' r.val α.val α.2
      obtain ⟨x₀⟩ := ‹Nonempty {t : Tree (sig r.val) // α.val ≤ evalM r.val t}›
      exact (ciInf_le (OrderBot.bddBelow _) x₀).trans (hinner _).le
    · have h0 : (0 : O) < ΩN (r.val + 1) := omegaN_pos (r.val + 1)
      refine le_trans ?_ (Ordinal.le_iSup
        (fun α : Set.Iio (ΩN (r.val + 1)) =>
          ⨅ x : {t : Tree (sig r.val) // α.val ≤ evalM r.val t},
            evalM (k + 1) (.ask r fun w =>
              if evalM k (cast (newSlot_get (sig k)) w) =
                evalM k (cast (newSlot_get (sig k)) (treeToSlot r x.val)) then .z else B))
        ⟨0, h0⟩)
      haveI : Nonempty {t : Tree (sig r.val) // (0 : O) ≤ evalM r.val t} :=
        nonempty_above_evalM' r.val 0 h0
      exact le_ciInf fun x => (hinner _).ge
  · intro ds c u x
    dsimp only [T, r]
    rw [evalStage_ask_new, evalStage_ask_new, if_pos rfl]

/-- Direct `strM` corollary: for every `N ≥ 1`, `k < N`, and `γ < ΩN (k + 2)`, there is
`T : Tree (sig (k + 1))` with `evalM (k + 1) T = γ` and `strM N k hkN T = strM N k hkN .z`.
In particular, `evalM (k + 1)` cannot bound `strM N k` on arbitrary `Tree (sig (k + 1))`. -/
theorem exists_evalM_eq_strM_eq_zero {N k : ℕ} (hkN : k < N) {γ : O} (hγ : γ < ΩN (k + 2)) :
    ∃ T : Tree (sig (k + 1)),
      evalM (k + 1) T = γ ∧ strM N k hkN T = strM N k hkN .z := by
  obtain ⟨T, hT, hev⟩ := exists_evalM_eq_evalStage_eq_zero k hγ
  refine ⟨T, hT, le_antisymm ?_ ?_⟩
  · exact strM_mono_stageRel hkN (fun x ds c q _ _ u _ => (congrArg (evalM k) (hev ds c u x)).le)
  · exact strM_mono_stageRel hkN (fun x ds c q _ _ u _ => (congrArg (evalM k) (hev ds c u x)).ge)

end TreeObstruction

/-! ### Section 2: `GenHull` Gap, `psiN` Bounds Below `ΩN (k + 2)`, and `genPsi` Hull-Transfer -/

section HullAndPsiBounds

private theorem iterate_le_nfp (f : O → O) (a : O) (n : ℕ) :
    f^[n] a ≤ Ordinal.nfp f a :=
  le_of_forall_lt fun _ hy => Ordinal.lt_nfp_iff.mpr ⟨n, hy⟩

private theorem isNormal_apply_nfp {f : O → O} (hf : Order.IsNormal f) (a : O) :
    f (Ordinal.nfp f a) = Ordinal.nfp f a := by
  by_cases hstab : ∃ n, f^[n + 1] a ≤ f^[n] a
  · obtain ⟨n, hn⟩ := hstab
    have hfix1 : f (f^[n] a) = f^[n] a :=
      le_antisymm (by rwa [Function.iterate_succ_apply'] at hn) (hf.strictMono.id_le _)
    have hfix : ∀ m, f^[m] (f^[n] a) = f^[n] a := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix1]
    have hmono : ∀ j₁ j₂, j₁ ≤ j₂ → f^[j₁] a ≤ f^[j₂] a := fun j₁ j₂ hle => by
      induction hle with
      | refl => exact le_rfl
      | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hf.strictMono.id_le _)
    have heq : Ordinal.nfp f a = f^[n] a := by
      apply le_antisymm
      · apply Ordinal.nfp_le
        intro m
        rcases le_total m n with hmn | hnm
        · exact hmono m n hmn
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
          rw [add_comm, Function.iterate_add_apply, hfix d]
      · exact iterate_le_nfp f a n
    rw [heq, hfix1]
  · push Not at hstab
    apply le_antisymm
    · refine le_of_forall_lt fun y hy => ?_
      have hlim : Order.IsSuccLimit (Ordinal.nfp f a) := by
        rw [Order.isSuccLimit_iff]
        have hpos : 0 < Ordinal.nfp f a :=
          ((zero_le (a := a)).trans_lt (hstab 0)).trans_le (iterate_le_nfp f a 1)
        refine ⟨fun hmin => not_lt_of_ge (hmin zero_le) hpos, ?_⟩
        intro b hb
        obtain ⟨n, hn⟩ := Ordinal.lt_nfp_iff.mp hb.lt
        exact hb.2 (lt_add_one b)
          (lt_of_le_of_lt (Order.add_one_le_of_lt hn) ((hstab n).trans_le (iterate_le_nfp f a (n + 1))))
      obtain ⟨b, hb_lt, hy_lt⟩ := O11Gain2.pre hf hlim.pos hy
      obtain ⟨n, hn⟩ := Ordinal.lt_nfp_iff.mp (hlim.add_one_lt hb_lt)
      have h1 : y < f (f^[n] a) := (hy_lt (b + 1) (lt_add_one b)).trans (hf.strictMono hn)
      rw [← Function.iterate_succ_apply' f n a] at h1
      exact h1.trans_le (iterate_le_nfp f a (n + 1))
    · exact hf.strictMono.id_le _

private theorem isNormal_apply_deriv {f : O → O} (hf : Order.IsNormal f) (o : O) :
    f (Ordinal.deriv f o) = Ordinal.deriv f o := by
  induction o using Ordinal.limitRecOn with
  | zero =>
    rw [Ordinal.deriv_zero_right]
    exact isNormal_apply_nfp hf 0
  | add_one o _ =>
    rw [← Order.succ_eq_add_one, Ordinal.deriv_succ]
    exact isNormal_apply_nfp hf _
  | limit o lo ih =>
    apply le_antisymm
    · refine le_of_forall_lt fun y hy => ?_
      have hlim : Order.IsSuccLimit (Ordinal.deriv f o) := by
        rw [Order.isSuccLimit_iff]
        have hpos : 0 < Ordinal.deriv f o :=
          (zero_le (a := Ordinal.deriv f 0)).trans_lt ((Ordinal.isNormal_deriv f).strictMono lo.pos)
        refine ⟨fun hmin => not_lt_of_ge (hmin zero_le) hpos, ?_⟩
        intro b hb
        have hlt_sup : b < ⨆ x : Set.Iio o, Ordinal.deriv f x.1 :=
          (Ordinal.deriv_limit f lo) ▸ hb.lt
        obtain ⟨⟨x, hx⟩, hbx⟩ := Ordinal.lt_iSup_iff.mp hlt_sup
        exact hb.2 hbx ((Ordinal.isNormal_deriv f).strictMono hx)
      obtain ⟨b, hb_lt, hy_lt⟩ := O11Gain2.pre hf hlim.pos hy
      obtain ⟨δ, hδ_lt, hb_δ⟩ := O11Gain2.pre (Ordinal.isNormal_deriv f) lo.pos (hlim.add_one_lt hb_lt)
      have h1 : y < f (Ordinal.deriv f (δ + 1)) :=
        (hy_lt (b + 1) (lt_add_one b)).trans (hf.strictMono (hb_δ (δ + 1) (lt_add_one δ)))
      rw [ih (δ + 1) (lo.add_one_lt hδ_lt)] at h1
      exact h1.trans ((Ordinal.isNormal_deriv f).strictMono (lo.add_one_lt hδ_lt))
    · exact hf.strictMono.id_le _

private theorem epsilon_eq_deriv_opow' (o : O) :
    ε_ o = Ordinal.deriv (fun y : O => ω ^ y) o := by
  have h1 : (1 : O) = 0 + 1 := by simp
  change Ordinal.veblen 1 o = Ordinal.deriv (fun y : O => ω ^ y) o
  rw [h1, Ordinal.veblen_add_one]
  congr 1
  funext y
  exact Ordinal.veblen_zero_apply y

theorem epsilon_E (o : O) : E (ε_ o) := by
  rw [epsilon_eq_deriv_opow']
  exact isNormal_apply_deriv (isNormal_opow one_lt_omega0) o

theorem epsilon_add_one_eq_nfp (o : O) :
    ε_ (o + 1) = Ordinal.nfp (fun x : O => ω ^ x) (ε_ o + 1) := by
  rw [epsilon_eq_deriv_opow', ← Order.succ_eq_add_one, Ordinal.deriv_succ,
    ← epsilon_eq_deriv_opow', Order.succ_eq_add_one]

theorem epsilon_strictMono : StrictMono (fun o : O => ε_ o) :=
  (isNormal_veblen 1).strictMono

theorem epsilon_isNormal : Order.IsNormal (fun o : O => ε_ o) :=
  isNormal_veblen 1

theorem le_epsilon_of_E_of_gt {α b : O} (hE : E b) (hgt : ε_ α < b) :
    ε_ (α + 1) ≤ b := by
  rw [epsilon_add_one_eq_nfp]
  apply Ordinal.nfp_le
  intro n
  induction n with
  | zero => exact Order.add_one_le_of_lt hgt
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ω ^ ((fun x : O => ω ^ x)^[n] (ε_ α + 1))
        ≤ ω ^ b := opow_le_opow_right omega0_pos ih
      _ = b := hE

/-- Every element of `GenHull [baseN N] (fsN N k) a` (with `k + 1 < N`, `E a`, `a < ΩN (k + 1)`)
either lies strictly below `a` or is at least `ε_ (ΩN (k + 1) + 1)`. -/
theorem genHull_lt_or_ge_eps {N k : ℕ} (hk1 : k + 1 < N) {a y : O}
    (ea : E a) (hy : GenHull [baseN N] (fsN N k) a y) :
    y < a ∨ ε_ (ΩN (k + 1) + 1) ≤ y := by
  have hbase_ge : ε_ (ΩN (k + 1) + 1) ≤ baseN N := by
    have hlt : ε_ (ΩN (k + 1) + 1) < ΩN (k + 2) := by
      rw [epsilon_omegaN_succ_add_one]
      have hiter : ∀ n : ℕ, (fun x : O => ω ^ x)^[n] (ΩN (k + 1) + 1) < ΩN (k + 2) := by
        intro n
        induction n with
        | zero => exact omegaN_succ_succ (omegaN_strictMono (Nat.lt_succ_self (k + 1)))
        | succ n ih => rw [Function.iterate_succ_apply']; exact omegaN_succ_pow ih
      have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 2 : ℕ) : Ordinal.{0})) := by
        rw [Cardinal.lift_id, Cardinal.mk_nat]
        exact aleph0_lt_aleph_succ (k + 1)
      exact (Ordinal.nfp_le fun n => Ordinal.le_iSup (fun m => (fun x : O => ω ^ x)^[m] (ΩN (k + 1) + 1)) n).trans_lt
        (iSup_lt_omegaN_succ hnat hiter)
    have hle : ΩN (k + 2) ≤ baseN N := baseN_mono (by omega : k + 2 ≤ N)
    exact hlt.le.trans hle
  have hfs_ge : ∀ f ∈ fsN N k, ∀ z : O, ε_ (ΩN (k + 1) + 1) ≤ f z := by
    have hstack : ∀ (d : ℕ), d ≤ N → ∀ f ∈ psiStack N d, ∀ z : O,
        (∀ j, N - d ≤ j → baseN (k + 1) ≤ baseN j) →
        ε_ (ΩN (k + 1) + 1) ≤ f z := by
      intro d hd f hf z hmono
      induction d with
      | zero => simp [psiStack] at hf
      | succ d ih =>
        simp only [psiStack, List.mem_cons] at hf
        rcases hf with rfl | hrest
        · have hspec := genPsi_spec (N - 1 - d) [baseN N] (psiStack N d) z
            (baseN_lt_omegaN_succ (N - 1 - d))
          have hgt : ε_ (ΩN (k + 1)) < genPsi [baseN N] (psiStack N d) z (baseN (N - 1 - d)) := by
            rw [epsilon_omegaN_succ]
            exact (hmono (N - 1 - d) (by omega)).trans_lt hspec.1
          exact le_epsilon_of_E_of_gt hspec.2.2.e hgt
        · exact ih (by omega) hrest (fun j hj => hmono j (by omega))
    intro f hf z
    exact hstack (N - 1 - k) (by omega) f hf z (fun j hj => baseN_mono (by omega))
  induction hy with
  | old l => exact Or.inl l
  | c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    exact Or.inr hbase_ge
  | add _ _ ihx ihy =>
    rcases ihx with hx | hx
    · rcases ihy with hy | hy
      · exact Or.inl (plus ea hx hy)
      · exact Or.inr (hy.trans le_add_self)
    · exact Or.inr (hx.trans le_self_add)
  | exp _ ihx =>
    rcases ihx with hx | hx
    · exact Or.inl (pow ea hx)
    · exact Or.inr (hx.trans (right_le_opow _ one_lt_omega0))
  | app hf _ _ =>
    exact Or.inr (hfs_ge _ hf _)

/-- Lower bound: for all `N ≥ 2`, `k + 1 < N`, and `γ ≤ ε_ (ΩN (k + 1) + 1)`,
`ε_ (ΩN (k + 1) + 1 + γ) ≤ psiN N (k + 1) γ`. -/
theorem eps_add_le_psiN {N k : ℕ} (_hk1 : k + 1 < N) :
    ∀ γ : O, γ ≤ ε_ (ΩN (k + 1) + 1) →
      ε_ (ΩN (k + 1) + 1 + γ) ≤ psiN N (k + 1) γ := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [add_zero]
    have hspec := psiN_spec N (k + 1) 0
    have hgt : ε_ (ΩN (k + 1)) < psiN N (k + 1) 0 := by
      rw [epsilon_omegaN_succ]; exact hspec.1
    exact le_epsilon_of_E_of_gt hspec.2.2.e hgt
  | add_one γ ih =>
    intro hle
    have hγ_lt : γ < ε_ (ΩN (k + 1) + 1) := (lt_add_one γ).trans_le hle
    have h0 : ε_ (ΩN (k + 1) + 1) ≤ psiN N (k + 1) 0 := by
      have hspec := psiN_spec N (k + 1) 0
      exact le_epsilon_of_E_of_gt hspec.2.2.e (by rw [epsilon_omegaN_succ]; exact hspec.1)
    have hmono : psiN N (k + 1) 0 ≤ psiN N (k + 1) (γ + 1) := by
      have hspec := psiN_spec N (k + 1) (γ + 1)
      exact genPsi_le hspec.1 (hspec.2.2.down (zero_le (a := γ + 1)))
    have hγ_hull : GenHull [baseN N] (fsN N (k + 1)) (psiN N (k + 1) (γ + 1)) γ :=
      .old (hγ_lt.trans_le (h0.trans hmono))
    have hlt : psiN N (k + 1) γ < psiN N (k + 1) (γ + 1) :=
      psiN_lt_of_hull (lt_add_one γ) hγ_hull
    have hih : ε_ (ΩN (k + 1) + 1 + γ) ≤ psiN N (k + 1) γ := ih hγ_lt.le
    rw [← add_assoc]
    exact le_epsilon_of_E_of_gt (psiN_E N (k + 1) (γ + 1)) (hih.trans_lt hlt)
  | limit γ lγ ih =>
    intro hle
    have hnorm : Order.IsNormal (fun δ : O => ε_ (ΩN (k + 1) + 1 + δ)) :=
      epsilon_isNormal.comp (isNormal_add_right (ΩN (k + 1) + 1))
    refine le_of_forall_lt fun y hy => ?_
    obtain ⟨δ, hδ_lt, hy_lt⟩ := O11Gain2.pre hnorm lγ.pos hy
    have h1 : ε_ (ΩN (k + 1) + 1 + (δ + 1)) ≤ psiN N (k + 1) (δ + 1) :=
      ih (δ + 1) (lγ.add_one_lt hδ_lt) ((lγ.add_one_lt hδ_lt).le.trans hle)
    have h2 : psiN N (k + 1) (δ + 1) ≤ psiN N (k + 1) γ := by
      have hspec := psiN_spec N (k + 1) γ
      exact genPsi_le hspec.1 (hspec.2.2.down (lγ.add_one_lt hδ_lt).le)
    exact (hy_lt (δ + 1) (lt_add_one δ)).trans_le (h1.trans h2)

/-- Every element of `GenHull [baseN N] (fsN N (k + 1)) b` below `ΩN (k + 2)` lies strictly below `b`
whenever `E b` and `b < ΩN (k + 2)`. -/
theorem genHull_succ_lt_of_lt_omegaN {N k : ℕ} (hk1 : k + 1 < N) {b y : O}
    (eb : E b) (hy : GenHull [baseN N] (fsN N (k + 1)) b y) (hlt : y < ΩN (k + 2)) :
    y < b := by
  have hfs_gt : ∀ f ∈ fsN N (k + 1), ∀ z : O, ΩN (k + 2) ≤ f z := by
    have hstack : ∀ (d : ℕ), d ≤ N → ∀ f ∈ psiStack N d, ∀ z : O,
        (∀ j, N - d ≤ j → baseN (k + 2) ≤ baseN j) →
        ΩN (k + 2) ≤ f z := by
      intro d hd f hf z hmono
      induction d with
      | zero => simp [psiStack] at hf
      | succ d ih =>
        simp only [psiStack, List.mem_cons] at hf
        rcases hf with rfl | hrest
        · have hspec := genPsi_spec (N - 1 - d) [baseN N] (psiStack N d) z
            (baseN_lt_omegaN_succ (N - 1 - d))
          exact ((hmono (N - 1 - d) (by omega)).trans_lt hspec.1).le
        · exact ih (by omega) hrest (fun j hj => hmono j (by omega))
    intro f hf z
    exact hstack (N - 1 - (k + 1)) (by omega) f hf z (fun j hj => baseN_mono (by omega))
  induction hy with
  | old l => exact l
  | c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    have hge : ΩN (k + 2) ≤ baseN N := baseN_mono (by omega : k + 2 ≤ N)
    exact False.elim (hlt.not_ge hge)
  | add _ _ ihx ihy =>
    exact plus eb (ihx (le_self_add.trans_lt hlt)) (ihy (le_add_self.trans_lt hlt))
  | exp _ ihx =>
    exact pow eb (ihx ((right_le_opow _ one_lt_omega0).trans_lt hlt))
  | app hf _ _ =>
    exact False.elim (hlt.not_ge (hfs_gt _ hf _))

/-- Explicit reflection witness for `ε_ (ΩN (k + 1) + δ)` at level `k + 1 < N`:
for any `z < ΩN (k + 2)` and any `δ = γ + ω ^ z`, `ε_ (ΩN (k + 1) + γ + ω ^ z)` reflects `z`
in `GenHull [baseN N] (fsN N (k + 1))`. -/
theorem genReflect_eps_add_opow {N k : ℕ} (_hk1 : k + 1 < N) :
    ∀ z : O, z < ΩN (k + 2) → ∀ γ : O, γ + ω ^ z < ΩN (k + 2) →
      GenReflect [baseN N] (fsN N (k + 1)) (ε_ (ΩN (k + 1) + γ + ω ^ z)) z := by
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hz γ hγz
    rw [GenReflect]
    refine ⟨epsilon_E _, ?_⟩
    intro u huz hu_hull y hy
    have hu_lt_om2 : u < ΩN (k + 2) := huz.trans hz
    rcases eq_zero_or_pos z with rfl | hzpos
    · exact False.elim ((not_lt_of_ge (zero_le (a := u))) huz)
    · have hlim : Order.IsSuccLimit (ω ^ z) := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hzpos.ne'
      have hnorm : Order.IsNormal (fun δ : O => ε_ (ΩN (k + 1) + γ + δ)) :=
        epsilon_isNormal.comp (isNormal_add_right (ΩN (k + 1) + γ))
      obtain ⟨δ₀, hδ₀_lt, hy_lt⟩ := O11Gain2.pre hnorm hlim.pos hy
      let δ : O := δ₀ + 1
      have hδ_lt : δ < ω ^ z := hlim.add_one_lt hδ₀_lt
      have hy_lt' : y < ε_ (ΩN (k + 1) + γ + δ) := hy_lt δ (lt_add_one δ₀)
      have hwu_lt : ω ^ u < ω ^ z := (isNormal_opow one_lt_omega0).strictMono huz
      have hsum_lt : δ + ω ^ u < ω ^ z :=
        Ordinal.isPrincipal_add_omega0_opow z hδ_lt hwu_lt
      let c : O := ε_ (ΩN (k + 1) + (γ + δ) + ω ^ u)
      have hc_gt : y < c := by
        refine hy_lt'.trans (epsilon_strictMono ?_)
        rw [add_assoc (ΩN (k + 1)), add_assoc (ΩN (k + 1))]
        exact (isNormal_add_right (ΩN (k + 1))).strictMono
          (lt_add_of_pos_right _ (opow_pos u omega0_pos))
      have hc_lt : c < ε_ (ΩN (k + 1) + γ + ω ^ z) := by
        refine epsilon_strictMono ?_
        rw [add_assoc (ΩN (k + 1)), add_assoc (ΩN (k + 1))]
        exact (isNormal_add_right (ΩN (k + 1))).strictMono
          (by rw [add_assoc]; exact (isNormal_add_right γ).strictMono hsum_lt)
      have hγδu : (γ + δ) + ω ^ u < ΩN (k + 2) := by
        rw [add_assoc]
        exact ((isNormal_add_right γ).strictMono hsum_lt).trans hγz
      exact ⟨c, hc_gt, hc_lt, ih u huz hu_lt_om2 (γ + δ) hγδu⟩

/-- Upper bound: for all `N ≥ 2`, `k + 1 < N`, and `z < ΩN (k + 2)`,
`psiN N (k + 1) z ≤ ε_ (ΩN (k + 1) + ω ^ z)`. -/
theorem psiN_le_eps_opow {N k : ℕ} (hk1 : k + 1 < N) {z : O} (hz : z < ΩN (k + 2)) :
    psiN N (k + 1) z ≤ ε_ (ΩN (k + 1) + ω ^ z) := by
  have href : GenReflect [baseN N] (fsN N (k + 1)) (ε_ (ΩN (k + 1) + 0 + ω ^ z)) z :=
    genReflect_eps_add_opow hk1 z hz 0 (by simpa using omegaN_succ_pow hz)
  rw [add_zero] at href
  have hlo : baseN (k + 1) < ε_ (ΩN (k + 1) + ω ^ z) := by
    change ΩN (k + 1) < ε_ (ΩN (k + 1) + ω ^ z)
    conv_lhs => rw [← epsilon_omegaN_succ k]
    exact epsilon_strictMono (lt_add_of_pos_right _ (opow_pos z omega0_pos))
  exact genPsi_le hlo href

/-- Exact corollary at `z = ΩN (k + 1)`: `psiN N (k + 1) (ΩN (k + 1)) ≤ ε_ (ΩN (k + 1) + ΩN (k + 1))`. -/
theorem psiN_omegaN_succ_le_eps_double {N k : ℕ} (hk1 : k + 1 < N) :
    psiN N (k + 1) (ΩN (k + 1)) ≤ ε_ (ΩN (k + 1) + ΩN (k + 1)) := by
  have h1 := psiN_le_eps_opow hk1 (omegaN_strictMono (Nat.lt_succ_self (k + 1)))
  rwa [omegaN_succ_E k] at h1

/-- Exact corollary at `z = ΩN (k + 1) + 1`: `psiN N (k + 1) (ΩN (k + 1) + 1) ≤ ε_ (ΩN (k + 1) + ΩN (k + 1) * ω)`. -/
theorem psiN_omegaN_succ_add_one_le {N k : ℕ} (hk1 : k + 1 < N) :
    psiN N (k + 1) (ΩN (k + 1) + 1) ≤ ε_ (ΩN (k + 1) + ΩN (k + 1) * ω) := by
  have h1 := psiN_le_eps_opow hk1 (omegaN_succ_succ (omegaN_strictMono (Nat.lt_succ_self (k + 1))))
  rwa [opow_add_one, omegaN_succ_E k] at h1

/-- **5-Line General `genPsi` Hull-Transfer Lemma:**
For EVERY `N ≥ 2`, `k + 1 < N`, `v < ΩN (k + 2)`, `t : O`, and `x : O`:
if `v < psiN N (k + 1) x < genPsi [baseN N] (fsN N (k + 1)) t v`, then there exists
`z < t` with `z ∈ GenHull [baseN N] (fsN N (k + 1)) (psiN N (k + 1) x)` and `x ≤ z`
(hence `psiN N (k + 1) x ≤ psiN N (k + 1) z`). -/
theorem exists_genHull_lt_of_psiN_lt_genPsi {N k : ℕ} (_hk1 : k + 1 < N) {v t x : O}
    (hv_lt : v < psiN N (k + 1) x)
    (hpsi_lt : psiN N (k + 1) x < genPsi [baseN N] (fsN N (k + 1)) t v) :
    ∃ z < t, GenHull [baseN N] (fsN N (k + 1)) (psiN N (k + 1) x) z ∧
      x ≤ z ∧ psiN N (k + 1) x ≤ psiN N (k + 1) z := by
  have hnot_ref : ¬ GenReflect [baseN N] (fsN N (k + 1)) (psiN N (k + 1) x) t :=
    fun hr => hpsi_lt.not_ge (genPsi_le hv_lt hr)
  have hE : E (psiN N (k + 1) x) := psiN_E N (k + 1) x
  have hsub_fail : ¬ ∀ z < t, GenHull [baseN N] (fsN N (k + 1)) (psiN N (k + 1) x) z →
      ∀ y < psiN N (k + 1) x, ∃ c, y < c ∧ ∃ (_ : c < psiN N (k + 1) x),
        GenReflect [baseN N] (fsN N (k + 1)) c z := by
    intro h
    exact hnot_ref (by rw [GenReflect]; exact ⟨hE, h⟩)
  push Not at hsub_fail
  obtain ⟨z, hzt, hz_hull, y, hy_lt, hy_none⟩ := hsub_fail
  have hxz : x ≤ z := by
    by_contra! hzx
    obtain ⟨c, hyc, hcd, hrc⟩ := (psiN_spec N (k + 1) x).2.2.sub hzx hz_hull hy_lt
    exact hy_none c hyc hcd hrc
  have hmono : psiN N (k + 1) x ≤ psiN N (k + 1) z := by
    have hspec := psiN_spec N (k + 1) z
    exact genPsi_le hspec.1 (hspec.2.2.down hxz)
  exact ⟨z, hzt, hz_hull, hxz, hmono⟩

/-- At `N = 2, k = 1`, `psiN 2 1 (ΩN 2)` is bounded above by the first `ζ`-number above `ΩN 1`,
namely `Ordinal.veblen 2 (ΩN 1 + 1)`. -/
theorem psiN_two_one_omegaN_two_le_zeta :
    psiN 2 1 (ΩN 2) ≤ Ordinal.veblen 2 (ΩN 1 + 1) := by
  let ζ : O := Ordinal.veblen 2 (ΩN 1 + 1)
  have h2eq : (2 : O) = 1 + 1 := by norm_num
  have hζ_eq : ζ = Ordinal.deriv (fun x : O => ε_ x) (ΩN 1 + 1) := by
    change Ordinal.veblen 2 (ΩN 1 + 1) = _
    rw [h2eq, Ordinal.veblen_add_one]
  have hζ_fix : ε_ ζ = ζ := by
    rw [hζ_eq]
    exact isNormal_apply_deriv epsilon_isNormal (ΩN 1 + 1)
  have hζ_E : E ζ := hζ_fix ▸ epsilon_E ζ
  have hζ_gt : baseN 1 < ζ := by
    have h1 : ΩN 1 < ΩN 1 + 1 := lt_add_one _
    have h2 : ΩN 1 + 1 ≤ ζ := (isNormal_veblen 2).strictMono.id_le _
    exact h1.trans_le h2
  have hζ_lt_om2 : ζ < ΩN 2 := by
    have hlt_eps : ∀ x : O, x < ΩN 2 → ε_ x < ΩN 2 := by
      intro x hx
      rw [← epsilon_omegaN_succ 1]
      exact epsilon_strictMono hx
    have hlt_deriv : ∀ a : O, a < ΩN 2 → Ordinal.deriv (fun x : O => ε_ x) a < ΩN 2 := by
      intro a
      induction a using Ordinal.limitRecOn with
      | zero =>
        intro _
        rw [Ordinal.deriv_zero_right]
        have hiter : ∀ n : ℕ, (fun x : O => ε_ x)^[n] 0 < ΩN 2 := by
          intro n
          induction n with
          | zero => exact omegaN_pos 2
          | succ n ih => rw [Function.iterate_succ_apply']; exact hlt_eps _ ih
        have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((2 : ℕ) : Ordinal.{0})) := by
          rw [Cardinal.lift_id, Cardinal.mk_nat]; exact aleph0_lt_aleph_succ 1
        exact (Ordinal.nfp_le fun n => Ordinal.le_iSup (fun m => (fun x : O => ε_ x)^[m] 0) n).trans_lt
          (iSup_lt_omegaN_succ hnat hiter)
      | add_one a ih =>
        intro ha
        have ha' : Ordinal.deriv (fun x : O => ε_ x) a < ΩN 2 := ih ((lt_add_one a).trans ha)
        rw [← Order.succ_eq_add_one, Ordinal.deriv_succ, Order.succ_eq_add_one]
        have hiter : ∀ n : ℕ, (fun x : O => ε_ x)^[n] (Ordinal.deriv (fun x : O => ε_ x) a + 1) < ΩN 2 := by
          intro n
          induction n with
          | zero => exact omegaN_succ_succ ha'
          | succ n ih' => rw [Function.iterate_succ_apply']; exact hlt_eps _ ih'
        have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((2 : ℕ) : Ordinal.{0})) := by
          rw [Cardinal.lift_id, Cardinal.mk_nat]; exact aleph0_lt_aleph_succ 1
        exact (Ordinal.nfp_le fun n => Ordinal.le_iSup (fun m => (fun x : O => ε_ x)^[m] (Ordinal.deriv (fun x : O => ε_ x) a + 1)) n).trans_lt
          (iSup_lt_omegaN_succ hnat hiter)
      | limit a la ih =>
        intro ha
        rw [Ordinal.deriv_limit _ la]
        have hcard : #(Set.Iio a) < Cardinal.lift.{1, 0} (ℵ_ ((2 : ℕ) : Ordinal.{0})) := by
          rw [Cardinal.mk_Iio_ordinal]
          exact Cardinal.lift_lt.mpr (lt_omegaN_iff_card_lt.mp ha)
        exact iSup_lt_omegaN_succ hcard (fun y => ih y.val y.2 (y.2.trans ha))
    rw [hζ_eq]
    exact hlt_deriv (ΩN 1 + 1) (omegaN_succ_succ (omegaN_strictMono (by omega : 1 < 2)))
  have hζ_ref : GenReflect [baseN 2] (fsN 2 1) ζ (ΩN 2) := by
    rw [GenReflect]
    refine ⟨hζ_E, ?_⟩
    intro z hz hz_hull y hy
    have hz_lt_ζ : z < ζ := genHull_succ_lt_of_lt_omegaN (N := 2) (k := 0) (by omega) hζ_E hz_hull hz
    have hγ_lt : max y z + 1 < ζ := plus hζ_E (max_lt hy hz_lt_ζ) (big hζ_E)
    have hwu_lt : ω ^ z < ζ := pow hζ_E hz_lt_ζ
    have hsum_lt : (max y z + 1) + ω ^ z < ζ := plus hζ_E hγ_lt hwu_lt
    have hidx_lt : ΩN 1 + (max y z + 1) + ω ^ z < ζ :=
      plus hζ_E (plus hζ_E hζ_gt hγ_lt) hwu_lt
    let c : O := ε_ (ΩN 1 + (max y z + 1) + ω ^ z)
    have hc_gt : y < c := by
      have h1 : y < ΩN 1 + (max y z + 1) + ω ^ z :=
        ((le_max_left y z).trans_lt (lt_add_one _)).trans_le (le_add_self.trans le_self_add)
      exact h1.trans_le (epsilon_isNormal.strictMono.id_le _)
    have hc_lt : c < ζ := by
      rw [← hζ_fix]
      exact epsilon_strictMono hidx_lt
    have href_c : GenReflect [baseN 2] (fsN 2 1) c z :=
      genReflect_eps_add_opow (N := 2) (k := 0) (by omega) z hz (max y z + 1) (hsum_lt.trans hζ_lt_om2)
    exact ⟨c, hc_gt, hc_lt, href_c⟩
  exact genPsi_le hζ_gt hζ_ref

end HullAndPsiBounds

/-! ### Section 3: Family-Uniform `EpsLiftF`, `StageStrict`, and Base `pendingK (k + 1) 0` Lift -/

section EpsLiftCore

/-- Closure of any `E`-number under ordinal multiplication. -/
private theorem eps_mul_lt {e x y : O} (he : E e) (hx : x < e) (hy : y < e) :
    x * y < e := by
  have h1 : x * y ≤ ω ^ x * ω ^ y :=
    mul_le_mul' (right_le_opow x one_lt_omega0) (right_le_opow y one_lt_omega0)
  rw [← opow_add] at h1
  exact h1.trans_lt (pow he (plus he hx hy))

private theorem omegaN_succ_lt_eps_succ (k : ℕ) :
    ΩN (k + 1) < ε_ (ΩN (k + 1) + 1) := by
  conv_lhs => rw [← epsilon_omegaN_succ k]
  exact epsilon_strictMono (lt_add_one _)

private theorem omegaN_pow_lt_eps_succ (k n : ℕ) :
    ΩN (k + 1) ^ (n : O) < ε_ (ΩN (k + 1) + 1) := by
  induction n with
  | zero =>
    simpa using big (epsilon_E (ΩN (k + 1) + 1))
  | succ n ih =>
    rw [Nat.cast_succ, opow_add_one]
    exact eps_mul_lt (epsilon_E _) ih (omegaN_succ_lt_eps_succ k)

/-- Hull cofinality below `ε_ (α + β * ΩN (k + 1))` for `k + 1 < N`:
every `z < ε_ (α + β * ΩN (k + 1))` in `GenHull [baseN N] (fsN N k) a` (with `E a`, `a < ΩN (k + 1)`)
lies strictly below `ε_ (α + β * ω ^ (1 + i))` for some `i < a`. -/
theorem genHull_lt_eps_mul_omegaN {N k : ℕ} (hk1 : k + 1 < N)
    {a α β z : O} (ea : E a) (ha : a < ΩN (k + 1))
    (hα_lo : ΩN (k + 1) ≤ α) (hα_hi : α < ε_ (ΩN (k + 1) + 1))
    (hβ_lo : 1 ≤ β) (hβ_hi : β < ε_ (ΩN (k + 1) + 1))
    (hz_hull : GenHull [baseN N] (fsN N k) a z)
    (hz_lt : z < ε_ (α + β * ΩN (k + 1))) :
    ∃ i < a, z < ε_ (α + β * ω ^ (1 + i)) := by
  have hsum_lt_etop : α + β * ΩN (k + 1) < ε_ (ΩN (k + 1) + 1) :=
    plus (epsilon_E _) hα_hi (eps_mul_lt (epsilon_E _) hβ_hi (omegaN_succ_lt_eps_succ k))
  have htop_lt_om2 : ε_ (α + β * ΩN (k + 1)) < ΩN (k + 2) := by
    have h1 : ε_ (ΩN (k + 1) + 1) < ΩN (k + 2) := by
      rw [← epsilon_omegaN_succ (k + 1)]
      exact epsilon_strictMono (omegaN_succ_succ (omegaN_strictMono (Nat.lt_succ_self (k + 1))))
    rw [← epsilon_omegaN_succ (k + 1)]
    exact epsilon_strictMono (hsum_lt_etop.trans h1)
  induction hz_hull with
  | @old z hz_a =>
    refine ⟨0, zero_lt_one.trans (big ea), ?_⟩
    have h1 : z < ε_ α :=
      (hz_a.trans ha).trans_le (by rw [← epsilon_omegaN_succ k]; exact epsilon_isNormal.monotone hα_lo)
    have hpos : 0 < β * ω ^ (1 + (0 : O)) :=
      mul_pos (zero_lt_one.trans_le hβ_lo) (opow_pos _ omega0_pos)
    exact h1.trans (epsilon_strictMono (lt_add_of_pos_right α hpos))
  | @c c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    have hge : ΩN (k + 2) ≤ baseN N := baseN_mono (by omega : k + 2 ≤ N)
    exact False.elim (hz_lt.not_ge (htop_lt_om2.le.trans hge))
  | @add x y _ _ ihx ihy =>
    obtain ⟨i₁, hi₁, hx⟩ := ihx (le_self_add.trans_lt hz_lt)
    obtain ⟨i₂, hi₂, hy⟩ := ihy (le_add_self.trans_lt hz_lt)
    refine ⟨max i₁ i₂, max_lt hi₁ hi₂, plus (epsilon_E _) ?_ ?_⟩
    · exact hx.trans_le (epsilon_isNormal.monotone (add_le_add le_rfl
        (mul_le_mul' le_rfl (opow_le_opow_right omega0_pos (add_le_add le_rfl (le_max_left ..))))))
    · exact hy.trans_le (epsilon_isNormal.monotone (add_le_add le_rfl
        (mul_le_mul' le_rfl (opow_le_opow_right omega0_pos (add_le_add le_rfl (le_max_right ..))))))
  | @exp x _ ihx =>
    obtain ⟨i, hi, hx⟩ := ihx ((right_le_opow _ one_lt_omega0).trans_lt hz_lt)
    exact ⟨i, hi, pow (epsilon_E _) hx⟩
  | @app f x hf hx _ =>
    have hfs : fsN N k = psiN N (k + 1) :: fsN N (k + 1) := by
      unfold fsN
      have h1 : N - 1 - k = (N - 1 - (k + 1)) + 1 := by omega
      have h2 : N - 1 - (N - 1 - (k + 1)) = k + 1 := by omega
      rw [h1, psiStack]
      simp only [h2]
      rfl
    rw [hfs, List.mem_cons] at hf
    rcases hf with rfl | hf'
    · have hpsi_top : ε_ (α + β * ΩN (k + 1)) < psiN N (k + 1) (ε_ (ΩN (k + 1) + 1)) := by
        have h1 : α + β * ΩN (k + 1) < ΩN (k + 1) + 1 + ε_ (ΩN (k + 1) + 1) :=
          hsum_lt_etop.trans_le le_add_self
        exact (epsilon_strictMono h1).trans_le (eps_add_le_psiN hk1 _ le_rfl)
      have hx_lt_etop : x < ε_ (ΩN (k + 1) + 1) := by
        by_contra! hge
        have hspec := genPsi_spec (k + 1) [baseN N] (fsN N (k + 1)) x (baseN_lt_omegaN_succ (k + 1))
        have hmono : psiN N (k + 1) (ε_ (ΩN (k + 1) + 1)) ≤ psiN N (k + 1) x :=
          genPsi_le hspec.1 (hspec.2.2.down hge)
        exact (hz_lt.trans hpsi_top).not_ge hmono
      have hx_lt_a : x < a := by
        rcases genHull_lt_or_ge_eps hk1 ea hx with hlt | hge
        · exact hlt
        · exact False.elim (hx_lt_etop.not_ge hge)
      refine ⟨x + 1, plus ea hx_lt_a (big ea), ?_⟩
      have hx_om2 : x < ΩN (k + 2) :=
        (hx_lt_a.trans ha).trans (omegaN_strictMono (Nat.lt_succ_self (k + 1)))
      have hle_psi : psiN N (k + 1) x ≤ ε_ (ΩN (k + 1) + ω ^ x) := psiN_le_eps_opow hk1 hx_om2
      have hpow_lt : ω ^ x < β * ω ^ (1 + (x + 1)) := by
        have hlt1 : x < 1 + (x + 1) := (lt_add_one x).trans_le le_add_self
        have hlt2 : ω ^ x < ω ^ (1 + (x + 1)) := (isNormal_opow one_lt_omega0).strictMono hlt1
        exact hlt2.trans_le (by simpa using mul_le_mul' hβ_lo (le_refl (ω ^ (1 + (x + 1)))))
      have hidx_lt : ΩN (k + 1) + ω ^ x < α + β * ω ^ (1 + (x + 1)) :=
        (add_le_add hα_lo le_rfl).trans_lt ((isNormal_add_right α).strictMono hpow_lt)
      exact hle_psi.trans_lt (epsilon_strictMono hidx_lt)
    · have hge : ΩN (k + 2) ≤ f x := by
        have hstack : ∀ (d : ℕ), d ≤ N → ∀ g ∈ psiStack N d, ∀ y : O,
            (∀ j, N - d ≤ j → baseN (k + 2) ≤ baseN j) →
            ΩN (k + 2) ≤ g y := by
          intro d hd g hg y hmono
          induction d with
          | zero => simp [psiStack] at hg
          | succ d ih =>
            simp only [psiStack, List.mem_cons] at hg
            rcases hg with rfl | hrest
            · have hspec := genPsi_spec (N - 1 - d) [baseN N] (psiStack N d) y
                (baseN_lt_omegaN_succ (N - 1 - d))
              exact ((hmono (N - 1 - d) (by omega)).trans_lt hspec.1).le
            · exact ih (by omega) hrest (fun j hj => hmono j (by omega))
        exact hstack (N - 1 - (k + 1)) (by omega) f hf' x (fun j hj => baseN_mono (by omega))
      exact False.elim (hz_lt.not_ge (htop_lt_om2.le.trans hge))

/-- Family-uniform epsilon-index lift by `+ β` at level `k < N` for all `α ∈ [ΩN (k + 1), ε_ (ΩN (k + 1) + 1))`. -/
def EpsLiftF (N k : ℕ) (hkN : k < N) (β : O) (G : Fam (U (sig (k + 1)))) : Prop :=
  ∀ (p α : O) (P : Fam (Tree (sig (k + 1)))),
    ΩN (k + 1) ≤ α → α < ε_ (ΩN (k + 1) + 1) →
    MultiStrongKF N k hkN p (ε_ α) P →
    MultiStrongKF N k hkN p (ε_ (α + β)) (fun w => ∃ g, G g ∧ ∃ u, P u ∧ w = g u)

/-- Single-operator specialization of `EpsLiftF`. -/
def EpsLift (N k : ℕ) (hkN : k < N) (β : O) (g : U (sig (k + 1))) : Prop :=
  EpsLiftF N k hkN β (one g)

theorem epsLiftF_mono_fam {N k : ℕ} {hkN : k < N} {β : O}
    {G₁ G₂ : Fam (U (sig (k + 1)))}
    (h : EpsLiftF N k hkN β G₁)
    (hdom : ∀ g₂, G₂ g₂ → ∃ g₁, G₁ g₁ ∧ ∀ x v, stageRel k x (g₁ v) (g₂ v)) :
    EpsLiftF N k hkN β G₂ := by
  intro p α P hαlo hαhi hP m
  apply (stageT N k hkN m).project (h p α P hαlo hαhi hP m)
  rintro x _ _ ⟨g₂, hg₂, u, hu, rfl⟩
  obtain ⟨g₁, hg₁, hrel⟩ := hdom g₂ hg₂
  refine ⟨g₁ u, ⟨g₁, hg₁, u, hu, rfl⟩, ?_⟩
  rw [stageT_r]
  exact hrel x u

theorem epsLiftF_weaken_beta {N k : ℕ} {hkN : k < N} {β₁ β₂ : O}
    {G : Fam (U (sig (k + 1)))} (hle : β₁ ≤ β₂)
    (h : EpsLiftF N k hkN β₂ G) :
    EpsLiftF N k hkN β₁ G := by
  intro p α P hαlo hαhi hP m
  exact (stageT N k hkN m).weaken (h p α P hαlo hαhi hP m) le_rfl
    (epsilon_isNormal.monotone (add_le_add le_rfl hle))

/-- Iterating a family `G` with `EpsLiftF β` `j` times yields `MultiStrongKF` at `ε_ (α + β * j)`. -/
theorem multiStrongKF_iterate_of_epsLiftF {N k : ℕ} {hkN : k < N} {β : O}
    {G : Fam (U (sig (k + 1)))} (hβ : β < ε_ (ΩN (k + 1) + 1))
    (hG : EpsLiftF N k hkN β G)
    {p α : O} {P : Fam (Tree (sig (k + 1)))}
    (hαlo : ΩN (k + 1) ≤ α) (hαhi : α < ε_ (ΩN (k + 1) + 1))
    (hP : MultiStrongKF N k hkN p (ε_ α) P) :
    ∀ j : ℕ, MultiStrongKF N k hkN p (ε_ (α + β * (j : O)))
      (fun w => ∃ g, G g ∧ ∃ u, P u ∧ w = g^[j] u) := by
  intro j
  induction j with
  | zero =>
    intro m
    rw [Nat.cast_zero, mul_zero, add_zero]
    apply (stageT N k hkN m).project (hP m)
    rintro x _ w ⟨g, _, u, hu, hw⟩
    rw [Function.iterate_zero, id_eq] at hw
    subst hw
    exact ⟨w, hu, (stageT N k hkN m).refl x w⟩
  | succ j ih =>
    have hj_lo : ΩN (k + 1) ≤ α + β * (j : O) := hαlo.trans le_self_add
    have hj_lt : (j : O) < ε_ (ΩN (k + 1) + 1) :=
      (Ordinal.natCast_lt_omega0 j).trans
        ((omega0_lt_omegaN_succ k).trans (omegaN_succ_lt_eps_succ k))
    have hj_hi : α + β * (j : O) < ε_ (ΩN (k + 1) + 1) :=
      plus (epsilon_E _) hαhi (eps_mul_lt (epsilon_E _) hβ hj_lt)
    have hstep := hG p (α + β * (j : O)) _ hj_lo hj_hi ih
    have heq : α + β * (j : O) + β = α + β * ((j + 1 : ℕ) : O) := by
      rw [Nat.cast_succ, mul_add_one, add_assoc]
    rw [heq] at hstep
    intro m
    apply (stageT N k hkN m).project (hstep m)
    rintro x _ w ⟨g, hg, u, hu, rfl⟩
    refine ⟨g (g^[j] u), ⟨g, hg, g^[j] u, ⟨g, hg, u, hu, rfl⟩, rfl⟩, ?_⟩
    rw [Function.iterate_succ_apply']
    exact (stageT N k hkN m).refl x _

/-- `StageStrict k g`: `g` strictly increases `evalM k ∘ evalStage k` everywhere. -/
def StageStrict (k : ℕ) (g : U (sig (k + 1))) : Prop :=
  ∀ (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (q : O) (x : Tree (sig k)),
    q ≤ evalM k x → ExtC k q c → ∀ (u : U (sig k)), IncK k q u →
      ∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)

/-- Self-contained `evalStage` domination for `nodeF`, `foldReqF`, `algsK`, and `readScoped`. -/
private theorem evalM_evalStage_nodeF_gt {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k)) :
    ∀ t {g : U (sig (k + 1))},
    (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
    ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (nodeF g t v) x) := by
  intro t
  induction t with
  | z =>
    intro g hg v
    have hdy : dy g v 1 = g (g v) := rfl
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact (hg (g v)).trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy g v (n + 1)) x)) 0)
  | s t ih =>
    intro g hg v
    have hdy : dy (fun e => nodeF e t) g 1 = nodeF (nodeF g t) t := rfl
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    have hgt1 : ∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (nodeF g t w) x) :=
      fun w => (hg w).trans (ih hg w)
    have h1 : evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (nodeF (nodeF g t) t v) x) :=
      (ih hg v).trans (ih hgt1 v)
    exact h1.trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy (fun e => nodeF e t) g (n + 1) v) x)) 0)
  | lim f ih =>
    intro g hg v
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hg v).trans_le
      (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (nodeF g (f (n + 1)) v) x)) 0)
  | ask i f ih =>
    intro g hg v
    rw [nodeF]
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
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (g v) x) + 1 ≤
            ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (nodeF g (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x) :=
          le_ciInf fun z => Order.add_one_le_of_lt (ih _ hg v)
        exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (nodeF g (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x))
          ⟨0, h0⟩))
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq
      rw [evalStage_ask_new]
      exact ih _ hg v

private theorem evalM_evalStage_foldReqF_gt {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (r : Fin (sig (k + 1)).length)
    (H : (sig (k + 1)).get r → U (sig (k + 1)) → U (sig (k + 1)))
    (hH : ∀ z {g : U (sig (k + 1))},
      (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (H z g v) x)) :
    ∀ t {g : U (sig (k + 1))},
    (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
    ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (foldReqF r H g t v) x) := by
  intro t
  induction t with
  | z =>
    intro g hg v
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
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (g v) x) + 1 ≤
            ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) g v) x) :=
          le_ciInf fun z => Order.add_one_le_of_lt (hH _ hg v)
        exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) g v) x))
          ⟨0, h0⟩))
    · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
      subst heq
      rw [evalStage_ask_new]
      exact hH _ hg v
  | s t ih =>
    intro g hg v
    have hdy : dy (fun e => foldReqF r H e t) g 1 = foldReqF r H (foldReqF r H g t) t := rfl
    rw [foldReqF, evalStage_lim, evalM_lim_tree]
    have hgt1 : ∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (foldReqF r H g t w) x) :=
      fun w => (hg w).trans (ih hg w)
    have h1 : evalM k (evalStage k ds c u (g v) x) <
        evalM k (evalStage k ds c u (foldReqF r H (foldReqF r H g t) t v) x) :=
      (ih hg v).trans (ih hgt1 v)
    exact h1.trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy (fun e => foldReqF r H e t) g (n + 1) v) x)) 0)
  | lim f ih =>
    intro g hg v
    rw [foldReqF, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hg v).trans_le
      (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (foldReqF r H g (f (n + 1)) v) x)) 0)
  | ask i f ih =>
    intro g hg v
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
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u (g v) x) + 1 ≤
            ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (foldReqF r H g (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x) :=
          le_ciInf fun z => Order.add_one_le_of_lt (ih _ hg v)
        exact (lt_add_one _).trans_le (hinf.trans (Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (foldReqF r H g (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x))
          ⟨0, h0⟩))
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq
      rw [evalStage_ask_new]
      exact ih _ hg v

private theorem evalM_evalStage_ready_alg_f_gt {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    {G : Config (sig (k + 1))} (R : Ready G) (r : Fin (sig (k + 1)).length) :
    ∀ {g : U (sig (k + 1))},
    (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
    ∀ t v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u ((R.alg r).f g t v) x) := by
  induction hrv : r.val using Nat.strong_induction_on generalizing r with
  | h m ihm =>
    intro g hg t v
    rw [Ready.alg]; simp only [reqAlgs]
    refine evalM_evalStage_foldReqF_gt ds c u x r _ (fun z g' hg' w => ?_) t hg v
    split
    · exact evalM_evalStage_nodeF_gt ds c u x (R.liftReply r z) hg' w
    · rename_i j hj
      have hjlt : j < m := hrv ▸ R.wellTyped r j hj
      exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl hg' (R.liftReply r z) w

private theorem evalM_evalStage_algsK_f_gt {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    {g : U (sig (k + 1))}
    (hg : ∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) :
    ∀ t v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u ((algsK (k + 1)).f g t v) x) := by
  intro t v
  unfold algsK boundedAlgs
  split
  · exact evalM_evalStage_nodeF_gt ds c u x t hg v
  · exact evalM_evalStage_ready_alg_f_gt ds c u x (canonEnv (k + 1)).R _ hg t v

private theorem evalM_evalStage_readScoped_ge' {k : ℕ}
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
      have hdy : dy c' g' 1 = c' (c' g') := rfl
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      have hstep : evalM k (evalStage k ds c u (c' g' v) x) <
          evalM k (evalStage k ds c u (c' (c' g') v) x) :=
        hc' (c' g') (fun w => (hg' w).trans (hc' g' hg' w)) v
      exact (Order.add_one_le_of_lt hstep).trans
        (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy c' g' (n + 1) v) x)) 0)
    | s t₀ iht =>
      intro c' hc' g' hg' v
      have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
          ∀ w, evalM k (evalStage k ds c u (g₁ w) x) < evalM k (evalStage k ds c u (nodeB c' t₀ g₁ w) x) :=
        fun g₁ hg₁ w => (hc' g₁ hg₁ w).trans ((lt_add_one _).trans_le (iht hc' hg₁ w))
      have hdy : dy (fun d => nodeB d t₀) c' 1 = nodeB (nodeB c' t₀) t₀ := rfl
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      exact ((iht hc' hg' v).trans ((lt_add_one _).le.trans (iht hinc1 hg' v))).trans
        (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy (fun d => nodeB d t₀) c' (n + 1) g' v) x)) 0)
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
      (H : (sig (k + 1)).get r → C (sig (k + 1)) → C (sig (k + 1))),
      (∀ z {c' : C (sig (k + 1))},
        (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
        ∀ {g' : U (sig (k + 1))},
          (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u (H z c' g' v) x)) →
      ∀ (t₀ : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
        (∀ g', (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (g' v) x) < evalM k (evalStage k ds c u (c' g' v) x)) →
        ∀ {g' : U (sig (k + 1))},
          (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g' v) x)) →
          ∀ v, evalM k (evalStage k ds c u (c' g' v) x) + 1 ≤ evalM k (evalStage k ds c u (foldReqB r H c' t₀ g' v) x) := by
    intro r H hH t₀
    induction t₀ with
    | z =>
      intro c' hc' g' hg' v
      rw [foldReqB]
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
            le_ciInf fun z => hH _ hc' hg' v
          exact hinf.trans (Ordinal.le_iSup
            (fun β : Set.Iio (ΩN (j.val + 1)) =>
              ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c u (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) c' g' v) x))
            ⟨0, h0⟩)
      · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
        subst heq; rw [evalStage_ask_new]; exact hH _ hc' hg' v
    | s t₀ iht =>
      intro c' hc' g' hg' v
      have hinc1 : ∀ g₁, (∀ w, evalM k (evalStage k ds c u w x) < evalM k (evalStage k ds c u (g₁ w) x)) →
          ∀ w, evalM k (evalStage k ds c u (g₁ w) x) < evalM k (evalStage k ds c u (foldReqB r H c' t₀ g₁ w) x) :=
        fun g₁ hg₁ w => (hc' g₁ hg₁ w).trans ((lt_add_one _).trans_le (iht hc' hg₁ w))
      have hdy : dy (fun d => foldReqB r H d t₀) c' 1 = foldReqB r H (foldReqB r H c' t₀) t₀ := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact ((iht hc' hg' v).trans ((lt_add_one _).le.trans (iht hinc1 hg' v))).trans
        (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy (fun d => foldReqB r H d t₀) c' (n + 1) g' v) x)) 0)
    | lim f ihf =>
      intro c' hc' g' hg' v
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 hc' hg' v).trans
        (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (foldReqB r H c' (f (n + 1)) g' v) x)) 0)
    | ask i f ihf =>
      intro c' hc' g' hg' v
      rw [foldReqB]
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

theorem stageStrict_pendingK (k n : ℕ) : StageStrict k (pendingK (k + 1) n) := by
  intro ds c q x hx hc u hu
  have hseed : ∀ v, evalM k (evalStage k ds c u v x) <
      evalM k (evalStage k ds c u (seedK (k + 1) v) x) := fun v =>
    (evalM_evalStage_lt_succ ds hx hc hu v).trans_le
      (evalM_evalStage_succ_le_algsK_i ds hx hc hu v v)
  have hmu : ∀ g, (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (muK (k + 1) g v) x) :=
    fun g hg v => evalM_evalStage_algsK_f_gt ds c u x hg v v
  induction n with
  | zero =>
    intro v
    have h1 := evalM_evalStage_readScoped_ge' ds c u x
      (singleHead (canonEnv (k + 1)).R (canonEnv (k + 1)).o (canonEnv (k + 1)).h v) hmu hseed v
    exact ((hseed v).trans (hmu (seedK (k + 1)) hseed v)).trans ((lt_add_one _).trans_le h1)
  | succ n ih =>
    intro v
    have h1 := evalM_evalStage_readScoped_ge' ds c u x (pendingK (k + 2) n .z) hmu ih v
    exact ((ih v).trans (hmu (pendingK (k + 1) n) ih v)).trans ((lt_add_one _).trans_le h1)

/-- `pendingK (k + 1) (n + 1)` dominates `muK (k + 1) (pendingK (k + 1) n)` under `stageRel k`. -/
theorem stageRel_muK_le_pendingK_succ (k n : ℕ) (x : Tree (sig k)) (y : Tree (sig (k + 1))) :
    stageRel k x (muK (k + 1) (pendingK (k + 1) n) y) (pendingK (k + 1) (n + 1) y) := by
  intro ds c q hx hc u hu
  have hmu : ∀ g, (∀ v, evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)) →
      ∀ v, evalM k (evalStage k ds c u (g v) x) < evalM k (evalStage k ds c u (muK (k + 1) g v) x) :=
    fun g hg v => evalM_evalStage_algsK_f_gt ds c u x hg v v
  have hinc := stageStrict_pendingK k n ds c q x hx hc u hu
  have h1 := evalM_evalStage_readScoped_ge' ds c u x (pendingK (k + 2) n .z) hmu hinc y
  exact (lt_add_one _).le.trans h1

/-- Base `EpsLift` for `pendingK (k + 1) 0`: lifts `ε_ α` to `ε_ (α + 1)` for every `α ∈ [ΩN (k + 1), ε_ (ΩN (k + 1) + 1))`. -/
theorem epsLift_pendingK_zero {N k : ℕ} (hkN : k < N) :
    EpsLift N k hkN 1 (pendingK (k + 1) 0) := by
  intro p α P _ _ hP m
  have ht := towerKF hP m
  rw [← epsilon_add_one_eq_nfp α] at ht
  apply (stageT N k hkN m).project ht
  rintro x _ _ ⟨_, rfl, u, hu, rfl⟩
  refine ⟨nodeF (seedK (k + 1)) .z u, ⟨u, hu, rfl⟩, ?_⟩
  rw [stageT_r]
  exact stageRel_nodeF_seedK_le_pendingK k 0 x u

end EpsLiftCore

/-! ### Section 4: `innerAlg`, Transfinite `AboveF` Lift, `.ask` Diagonalization, and `muK` Step -/

section MuKStep

/-- All operators on `Tree (sig (k + 1))` that pointwise `stageRel k`-dominate some `g ∈ G`. -/
def DomG (k : ℕ) (G : Fam (U (sig (k + 1)))) : Fam (U (sig (k + 1))) :=
  fun h => ∃ g, G g ∧ ∀ x v, stageRel k x (g v) (h v)

private theorem stageRel_trans {k : ℕ} {x : Tree (sig k)} {a b c : Tree (sig (k + 1))}
    (h1 : stageRel k x a b) (h2 : stageRel k x b c) : stageRel k x a c :=
  fun ds c₀ q hx hc u hu => (h1 ds c₀ q hx hc u hu).trans (h2 ds c₀ q hx hc u hu)

private theorem domG_self {k : ℕ} {G : Fam (U (sig (k + 1)))} {g : U (sig (k + 1))}
    (hg : G g) : DomG k G g :=
  ⟨g, hg, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩

private theorem domG_stageStrict {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g) {h : U (sig (k + 1))} (hh : DomG k G h) :
    StageStrict k h := by
  obtain ⟨g, hg, hrel⟩ := hh
  intro ds c q x hx hc u hu v
  exact (hG g hg ds c q x hx hc u hu v).trans_le (hrel x v ds c q hx hc u hu)

private theorem epsLiftF_domG {N k : ℕ} {hkN : k < N} {β : O}
    {G : Fam (U (sig (k + 1)))} (h : EpsLiftF N k hkN β G) :
    EpsLiftF N k hkN β (DomG k G) :=
  epsLiftF_mono_fam h (fun _ hh => hh)

private theorem domG_nodeF {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g) {h : U (sig (k + 1))} (hh : DomG k G h)
    (t : Tree (sig (k + 1))) :
    DomG k G (fun v => nodeF h t v) := by
  obtain ⟨g, hg, hrel⟩ := hh
  refine ⟨g, hg, fun x v => stageRel_trans (hrel x v) ?_⟩
  intro ds c q hx hc u hu
  exact (evalM_evalStage_nodeF_gt ds c u x t
    (domG_stageStrict hG ⟨g, hg, hrel⟩ ds c q x hx hc u hu) v).le

private theorem domG_ready_alg {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g) {Cg : Config (sig (k + 1))} (R : Ready Cg)
    (r : Fin (sig (k + 1)).length) {h : U (sig (k + 1))} (hh : DomG k G h)
    (t : Tree (sig (k + 1))) :
    DomG k G (fun v => (R.alg r).f h t v) := by
  obtain ⟨g, hg, hrel⟩ := hh
  refine ⟨g, hg, fun x v => stageRel_trans (hrel x v) ?_⟩
  intro ds c q hx hc u hu
  exact (evalM_evalStage_ready_alg_f_gt ds c u x R r
    (domG_stageStrict hG ⟨g, hg, hrel⟩ ds c q x hx hc u hu) t v).le

private theorem domG_algsK {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g) {h : U (sig (k + 1))} (hh : DomG k G h)
    (t : Tree (sig (k + 1))) :
    DomG k G (fun v => (algsK (k + 1)).f h t v) := by
  obtain ⟨g, hg, hrel⟩ := hh
  refine ⟨g, hg, fun x v => stageRel_trans (hrel x v) ?_⟩
  intro ds c q hx hc u hu
  exact (evalM_evalStage_algsK_f_gt ds c u x
    (domG_stageStrict hG ⟨g, hg, hrel⟩ ds c q x hx hc u hu) t v).le

/-- The inner algebra invoked by `(algsK (k + 1)).f g .z v` after asking `newSlot (sig k)`. -/
def innerAlg (k : ℕ) : Algs (sig (k + 1)) :=
  match h : (canonEnv (k + 1)).G.form (newSlot (sig k)) with
  | none => nodeAlgs (sig (k + 1))
  | some j =>
    (canonEnv (k + 1)).R.alg
      ⟨j, ((canonEnv (k + 1)).R.wellTyped (newSlot (sig k)) j h).trans (newSlot (sig k)).isLt⟩

private theorem canonEnv_succ_o (k : ℕ) :
    (canonEnv (k + 1)).o = some (sig k).length := rfl

private theorem canonEnv_succ_liftReply_new (k : ℕ) (x : Tree (sig k)) :
    (canonEnv (k + 1)).R.liftReply (newSlot (sig k)) (cast (newSlot_get (sig k)).symm x) =
      weaken x := by
  dsimp only [canonEnv, Ready.push]
  have hnot : ¬ (newSlot (sig k)).val < (sig k).length := Nat.lt_irrefl _
  rw [dif_neg hnot]
  exact congrArg weaken ((cast_cast _ _ x).trans (cast_eq _ x))

private theorem algsK_succ_eq (k : ℕ) :
    algsK (k + 1) = (canonEnv (k + 1)).R.alg (newSlot (sig k)) := by
  unfold algsK boundedAlgs
  simp only [canonEnv, active]
  congr 1

/-- Exact `evalStage` unfolding of `(algsK (k + 1)).f g .z v` at `x : Tree (sig k)`. -/
theorem evalStage_algsK_f_zero (k : ℕ) (ds : List (Tree (sig (k + 1))))
    (c : C (sig k)) (u : U (sig k)) (g : U (sig (k + 1))) (v : Tree (sig (k + 1)))
    (x : Tree (sig k)) :
    evalStage k ds c u ((algsK (k + 1)).f g .z v) x =
      evalStage k ds c u ((innerAlg k).f g (weaken x) v) x := by
  rw [algsK_succ_eq, Ready.alg]
  simp only [reqAlgs, foldReqF]
  rw [evalStage_ask_new, canonEnv_succ_liftReply_new]
  rfl

/-- Exact structural equations for `(innerAlg k).f` on `.s`, `.lim`, and `.ask`. -/
private theorem innerAlg_f_s (k : ℕ) (g : U (sig (k + 1))) (t v : Tree (sig (k + 1))) :
    (innerAlg k).f g (.s t) v = .lim (fun n => dy (fun e => (innerAlg k).f e t) g n v) := by
  unfold innerAlg
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlg_f_lim (k : ℕ) (g : U (sig (k + 1)))
    (f : ℕ → Tree (sig (k + 1))) (v : Tree (sig (k + 1))) :
    (innerAlg k).f g (.lim f) v = .lim (fun n => (innerAlg k).f g (f n) v) := by
  unfold innerAlg
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlg_f_ask (k : ℕ) (g : U (sig (k + 1)))
    (i : Fin (sig (k + 1)).length) (f : (sig (k + 1)).get i → Tree (sig (k + 1)))
    (v : Tree (sig (k + 1))) :
    (innerAlg k).f g (.ask i f) v = .ask i (fun z => (innerAlg k).f g (f z) v) := by
  unfold innerAlg
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem domG_innerAlg {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g) {h : U (sig (k + 1))} (hh : DomG k G h)
    (t : Tree (sig (k + 1))) :
    DomG k G (fun v => (innerAlg k).f h t v) := by
  unfold innerAlg
  split
  · exact domG_nodeF hG hh t
  · exact domG_ready_alg hG (canonEnv (k + 1)).R _ hh t

/-- Base `dy`-selection lemma: for any `h ∈ DomG k G`, `t : Tree (sig (k + 1))`, and `n : ℕ`,
at fixed `(ds, c, u, x, v)`, `nodeF h t v` dominates `dy h' v (n + 1)` for some `h' ∈ DomG k G`. -/
private theorem evalStage_nodeF_ge_dy {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g)
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (n : ℕ) :
    ∀ (t : Tree (sig (k + 1))) {h : U (sig (k + 1))}, DomG k G h → ∀ v,
      ∃ h', DomG k G h' ∧
        evalM k (evalStage k ds c u (dy h' v (n + 1)) x) ≤
          evalM k (evalStage k ds c u (nodeF h t v) x) := by
  intro t
  induction t with
  | z =>
    intro h hh v
    refine ⟨h, hh, ?_⟩
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (dy h v (j + 1)) x)) n
  | s t ih =>
    intro h hh v
    obtain ⟨h', hh', hle⟩ := ih (domG_nodeF hG hh t) v
    refine ⟨h', hh', hle.trans ?_⟩
    have hdy : dy (fun e => nodeF e t) h 1 = nodeF (nodeF h t) t := rfl
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact hdy ▸ Ordinal.le_iSup
      (fun j => evalM k (evalStage k ds c u (dy (fun e => nodeF e t) h (j + 1) v) x)) 0
  | lim f ih =>
    intro h hh v
    obtain ⟨h', hh', hle⟩ := ih 1 hh v
    refine ⟨h', hh', hle.trans ?_⟩
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (nodeF h (f (j + 1)) v) x)) 0
  | ask i f ih =>
    intro h hh v
    rw [nodeF]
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
        let S : Set O := Set.range fun z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} =>
          evalM (k' + 1) (evalStage (k' + 1) ds c u
            (nodeF h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x)
        obtain ⟨z₀, hz₀⟩ := csInf_mem (Set.range_nonempty (f := fun z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} =>
          evalM (k' + 1) (evalStage (k' + 1) ds c u
            (nodeF h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x)))
        obtain ⟨h', hh', hle⟩ := ih (cast (oldSlot_get j).symm (treeToSlot j z₀.val)) hh v
        refine ⟨h', hh', hle.trans ?_⟩
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u
            (nodeF h (f (cast (oldSlot_get j).symm (treeToSlot j z₀.val))) v) x) =
            ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (nodeF h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x) := hz₀
        rw [hinf]
        exact Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (nodeF h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x))
          ⟨0, h0⟩
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq
      rw [evalStage_ask_new]
      exact ih _ hh v

private theorem evalStage_foldReqF_ge_dy {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (n : ℕ) (r : Fin (sig (k + 1)).length)
    (H : (sig (k + 1)).get r → U (sig (k + 1)) → U (sig (k + 1)))
    (hH_dom : ∀ {h}, DomG k G h → ∀ t, DomG k G (fun v => foldReqF r H h t v))
    (hH_base : ∀ z {h}, DomG k G h → ∀ v,
      ∃ h', DomG k G h' ∧
        evalM k (evalStage k ds c u (dy h' v (n + 1)) x) ≤
          evalM k (evalStage k ds c u (H z h v) x)) :
    ∀ (t : Tree (sig (k + 1))) {h : U (sig (k + 1))}, DomG k G h → ∀ v,
      ∃ h', DomG k G h' ∧
        evalM k (evalStage k ds c u (dy h' v (n + 1)) x) ≤
          evalM k (evalStage k ds c u (foldReqF r H h t v) x) := by
  intro t
  induction t with
  | z =>
    intro h hh v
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
        obtain ⟨z₀, hz₀⟩ := csInf_mem (Set.range_nonempty (f := fun z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} =>
          evalM (k' + 1) (evalStage (k' + 1) ds c u
            (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) h v) x)))
        obtain ⟨h', hh', hle⟩ := hH_base (cast (oldSlot_get j).symm (treeToSlot j z₀.val)) hh v
        refine ⟨h', hh', hle.trans ?_⟩
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u
            (H (cast (oldSlot_get j).symm (treeToSlot j z₀.val)) h v) x) =
            ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) h v) x) := hz₀
        rw [hinf]
        exact Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (H (cast (oldSlot_get j).symm (treeToSlot j z.val)) h v) x))
          ⟨0, h0⟩
    · have heq : r = newSlot (sig k) := eq_newSlot_of_not_old r hr
      subst heq
      rw [evalStage_ask_new]
      exact hH_base _ hh v
  | s t ih =>
    intro h hh v
    obtain ⟨h', hh', hle⟩ := ih (hH_dom hh t) v
    refine ⟨h', hh', hle.trans ?_⟩
    have hdy : dy (fun e => foldReqF r H e t) h 1 = foldReqF r H (foldReqF r H h t) t := rfl
    rw [foldReqF, evalStage_lim, evalM_lim_tree]
    exact hdy ▸ Ordinal.le_iSup
      (fun j => evalM k (evalStage k ds c u (dy (fun e => foldReqF r H e t) h (j + 1) v) x)) 0
  | lim f ih =>
    intro h hh v
    obtain ⟨h', hh', hle⟩ := ih 1 hh v
    refine ⟨h', hh', hle.trans ?_⟩
    rw [foldReqF, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (foldReqF r H h (f (j + 1)) v) x)) 0
  | ask i f ih =>
    intro h hh v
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
        obtain ⟨z₀, hz₀⟩ := csInf_mem (Set.range_nonempty (f := fun z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} =>
          evalM (k' + 1) (evalStage (k' + 1) ds c u
            (foldReqF r H h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x)))
        obtain ⟨h', hh', hle⟩ := ih (cast (oldSlot_get j).symm (treeToSlot j z₀.val)) hh v
        refine ⟨h', hh', hle.trans ?_⟩
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u
            (foldReqF r H h (f (cast (oldSlot_get j).symm (treeToSlot j z₀.val))) v) x) =
            ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (foldReqF r H h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x) := hz₀
        rw [hinf]
        exact Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                (foldReqF r H h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x))
          ⟨0, h0⟩
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq
      rw [evalStage_ask_new]
      exact ih _ hh v

private theorem evalStage_ready_alg_ge_dy {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g)
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (n : ℕ) {Cg : Config (sig (k + 1))} (R : Ready Cg) (r : Fin (sig (k + 1)).length) :
    ∀ (t : Tree (sig (k + 1))) {h : U (sig (k + 1))}, DomG k G h → ∀ v,
      ∃ h', DomG k G h' ∧
        evalM k (evalStage k ds c u (dy h' v (n + 1)) x) ≤
          evalM k (evalStage k ds c u ((R.alg r).f h t v) x) := by
  induction hrv : r.val using Nat.strong_induction_on generalizing r with
  | h m ihm =>
    intro t h hh v
    rw [Ready.alg]; simp only [reqAlgs]
    refine evalStage_foldReqF_ge_dy ds c u x n r _
      (fun {h₁} hh₁ t₁ => by
        have hdom := domG_ready_alg hG R r hh₁ t₁
        rwa [Ready.alg] at hdom)
      (fun z {h₁} hh₁ w => ?_) t hh v
    split
    · exact evalStage_nodeF_ge_dy hG ds c u x n (R.liftReply r z) hh₁ w
    · rename_i j hj
      have hjlt : j < m := hrv ▸ R.wellTyped r j hj
      exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) hh₁ w

private theorem evalStage_innerAlg_ge_dy {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g)
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (n : ℕ) (t : Tree (sig (k + 1))) {h : U (sig (k + 1))} (hh : DomG k G h)
    (v : Tree (sig (k + 1))) :
    ∃ h', DomG k G h' ∧
      evalM k (evalStage k ds c u (dy h' v (n + 1)) x) ≤
        evalM k (evalStage k ds c u ((innerAlg k).f h t v) x) := by
  unfold innerAlg
  split
  · exact evalStage_nodeF_ge_dy hG ds c u x n t hh v
  · exact evalStage_ready_alg_ge_dy hG ds c u x n (canonEnv (k + 1)).R _ t hh v

/-- Family of `innerAlg k` instances indexed by level-`k` trees with `i ≤ evalM k t`. -/
def AboveF (k : ℕ) (G : Fam (U (sig (k + 1)))) (i : O) : Fam (U (sig (k + 1))) :=
  fun h => ∃ g, G g ∧ ∃ t : Tree (sig k), i ≤ evalM k t ∧ h = fun v => (innerAlg k).f g (weaken t) v

private theorem aboveF_stageStrict {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g) (i : O) :
    ∀ h, AboveF k G i h → StageStrict k h := by
  rintro _ ⟨g, hg, t, _, rfl⟩
  exact domG_stageStrict hG (domG_innerAlg hG (domG_self hg) (weaken t))

/-- Successor selection lemma: for `j + 1 ≤ evalM k t`, at fixed `(ds, c, u, x, g, v)`,
`(innerAlg k).f g (weaken t) v` dominates `(innerAlg k).f ((innerAlg k).f g (weaken t')) (weaken t') v`
for some `t'` with `j ≤ evalM k t'`. -/
private theorem evalStage_innerAlg_succ_sel {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k))
    (g : U (sig (k + 1))) (v : Tree (sig (k + 1))) (j : O) :
    ∀ (t : Tree (sig k)), j + 1 ≤ evalM k t →
      ∃ t' : Tree (sig k), j ≤ evalM k t' ∧
        evalM k (evalStage k ds c u ((innerAlg k).f ((innerAlg k).f g (weaken t')) (weaken t') v) x) ≤
          evalM k (evalStage k ds c u ((innerAlg k).f g (weaken t) v) x) := by
  intro t
  induction t with
  | z =>
    intro hle
    have h0 : evalM k (.z : Tree (sig k)) = 0 := by simp
    rw [h0] at hle
    exact False.elim ((lt_add_one j).not_ge (le_trans hle (zero_le (a := j))))
  | s t' _ =>
    intro hle
    rw [evalM_succ_tree] at hle
    have hjt : j ≤ evalM k t' := by
      by_contra! hlt
      exact hle.not_gt ((Order.add_one_le_of_lt hlt).trans_lt (lt_add_one j))
    refine ⟨t', hjt, ?_⟩
    change evalM k (evalStage k ds c u ((innerAlg k).f ((innerAlg k).f g (weaken t')) (weaken t') v) x) ≤
      evalM k (evalStage k ds c u ((innerAlg k).f g (.s (weaken t')) v) x)
    rw [innerAlg_f_s, evalStage_lim, evalM_lim_tree]
    exact le_trans (le_of_eq rfl)
      (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy (fun e => (innerAlg k).f e (weaken t')) g (n + 1) v) x)) 0)
  | lim f ih =>
    intro hle
    rw [evalM_lim_tree] at hle
    have hlt : j < ⨆ n, evalM k (f (n + 1)) := (lt_add_one j).trans_le hle
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hlt
    obtain ⟨t', hjt', hle'⟩ := ih (n + 1) (Order.add_one_le_of_lt hn)
    refine ⟨t', hjt', hle'.trans ?_⟩
    change evalM k (evalStage k ds c u ((innerAlg k).f g (weaken (f (n + 1))) v) x) ≤
      evalM k (evalStage k ds c u ((innerAlg k).f g (.lim (fun m => weaken (f m))) v) x)
    rw [innerAlg_f_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun m => evalM k (evalStage k ds c u ((innerAlg k).f g (weaken (f (m + 1))) v) x)) n
  | ask r f ih =>
    intro hle
    cases k with
    | zero => exact absurd r.isLt (by simp [sig])
    | succ k' =>
      rw [evalM_ask_tree] at hle
      have hlt : j < ⨆ γ : Set.Iio (ΩN (r.val + 1)),
          ⨅ y : {t : Tree (sig r.val) // γ.val ≤ evalM r.val t},
            evalM (k' + 1) (f (treeToSlot r y.val)) := (lt_add_one j).trans_le hle
      obtain ⟨γ, hγ⟩ := Ordinal.lt_iSup_iff.mp hlt
      haveI : Nonempty {t : Tree (sig r.val) // γ.val ≤ evalM r.val t} :=
        nonempty_above_evalM r.val γ.val γ.2
      obtain ⟨y₀, hy₀⟩ := csInf_mem (Set.range_nonempty (f := fun y : {t : Tree (sig r.val) // γ.val ≤ evalM r.val t} =>
        evalM (k' + 1) (evalStage (k' + 1) ds c u
          ((innerAlg (k' + 1)).f g (weaken (f (cast (oldSlot_get r) (cast (oldSlot_get r).symm (treeToSlot r y.val))))) v) x)))
      have hy₀_eval : j + 1 ≤ evalM (k' + 1) (f (treeToSlot r y₀.val)) := by
        have h1 : j < evalM (k' + 1) (f (treeToSlot r y₀.val)) :=
          hγ.trans_le (ciInf_le (OrderBot.bddBelow _) y₀)
        exact Order.add_one_le_of_lt h1
      obtain ⟨t', hjt', hle'⟩ := ih (treeToSlot r y₀.val) hy₀_eval
      refine ⟨t', hjt', hle'.trans ?_⟩
      change evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlg (k' + 1)).f g (weaken (f (treeToSlot r y₀.val))) v) x) ≤
        evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlg (k' + 1)).f g
          (.ask (oldSlot r) (fun z => weaken (f (cast (oldSlot_get r) z)))) v) x)
      rw [innerAlg_f_ask, evalStage_ask_old, evalM_ask_tree]
      have hcast_eq : cast (oldSlot_get r) (cast (oldSlot_get r).symm (treeToSlot r y₀.val)) =
          treeToSlot r y₀.val :=
        (cast_cast _ _ _).trans (cast_eq _ _)
      rw [← hcast_eq]
      have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u
          ((innerAlg (k' + 1)).f g (weaken (f (cast (oldSlot_get r) (cast (oldSlot_get r).symm (treeToSlot r y₀.val))))) v) x) =
          ⨅ y : {t : Tree (sig r.val) // γ.val ≤ evalM r.val t},
            evalM (k' + 1) (evalStage (k' + 1) ds c u
              ((innerAlg (k' + 1)).f g (weaken (f (cast (oldSlot_get r) (cast (oldSlot_get r).symm (treeToSlot r y.val))))) v) x) :=
        hy₀
      rw [hinf]
      exact Ordinal.le_iSup
        (fun β : Set.Iio (ΩN (r.val + 1)) =>
          ⨅ y : {t : Tree (sig r.val) // β.val ≤ evalM r.val t},
            evalM (k' + 1) (evalStage (k' + 1) ds c u
              ((innerAlg (k' + 1)).f g (weaken (f (cast (oldSlot_get r) (cast (oldSlot_get r).symm (treeToSlot r y.val))))) v) x))
        γ

private theorem dy_eq_iterate' {α : Type} (f : α → α) :
    ∀ (n : ℕ) (x : α), dy f x n = f^[2 ^ n] x
  | 0, x => by simp [dy]
  | n + 1, x => by
    simp only [dy]

/-- **Transfinite `AboveF` Lift for `innerAlg k` (all `i < ΩN (k + 1)`):**
If `G` satisfies `EpsLiftF β` (`1 ≤ β < ε_ (ΩN (k + 1) + 1)`) and every `g ∈ G` is `StageStrict`,
then `AboveF k G i` satisfies `EpsLiftF (β * ω ^ (1 + i))`. -/
theorem epsLiftF_innerAlg_above {N k : ℕ} (hkN : k < N) :
    ∀ (i : O), i < ΩN (k + 1) →
      ∀ (G : Fam (U (sig (k + 1)))), (∀ g, G g → StageStrict k g) →
      ∀ (β : O), 1 ≤ β → β < ε_ (ΩN (k + 1) + 1) →
      EpsLiftF N k hkN β G →
      EpsLiftF N k hkN (β * ω ^ (1 + i)) (AboveF k G i) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero =>
    intro _ G hG_strict β hβlo hβhi hG p α P hαlo hαhi hP m
    rw [add_zero, opow_one]
    have hD : EpsLiftF N k hkN β (DomG k G) := epsLiftF_domG hG
    have hiter := multiStrongKF_iterate_of_epsLiftF hβhi hD hαlo hαhi hP
    refine stageT_cofinal_join hkN m
      (w := fun n => ε_ (α + β * ((2 ^ (n + 1) : ℕ) : O)))
      (H := fun n => fun w => ∃ h, DomG k G h ∧ ∃ u, P u ∧ w = h^[2 ^ (n + 1)] u)
      (fun n => hiter (2 ^ (n + 1)) m) ?_ ?_
    · intro a _ _ _ z hz _
      have hβpos : 0 < β := zero_lt_one.trans_le hβlo
      have hlim : Order.IsSuccLimit (β * ω) :=
        Ordinal.isSuccLimit_mul_right hβpos Ordinal.isSuccLimit_omega0
      have hnorm : Order.IsNormal (fun δ : O => ε_ (α + δ)) :=
        epsilon_isNormal.comp (isNormal_add_right α)
      obtain ⟨δ, hδ_lt, hz_lt⟩ := O11Gain2.pre hnorm hlim.pos hz
      have hδ_lt' : δ < ⨆ n : ℕ, β * (n : O) := by
        rwa [← Ordinal.mul_iSup, Ordinal.iSup_natCast]
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hδ_lt'
      refine ⟨n, (hz_lt (δ + 1) (lt_add_one δ)).trans_le (epsilon_isNormal.monotone ?_)⟩
      have hle_n : δ + 1 ≤ β * ((2 ^ (n + 1) : ℕ) : O) := by
        have h1 : (n : O) < ((2 ^ (n + 1) : ℕ) : O) :=
          Nat.cast_lt.mpr (lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self)
        exact (Order.add_one_le_of_lt hn).trans (mul_le_mul' le_rfl h1.le)
      exact add_le_add le_rfl hle_n
    · intro x ds _ c q _ _ _ u₀ _ w hw n
      rcases hw with ⟨_, ⟨g, hg, t, _, rfl⟩, u, hu, rfl⟩
      obtain ⟨h', hh', hle⟩ := evalStage_innerAlg_ge_dy hG_strict ds c u₀ x n (weaken t) (domG_self hg) u
      refine ⟨dy h' u (n + 1), ⟨h', hh', u, hu, ?_⟩, hle⟩
      exact dy_eq_iterate' h' (n + 1) u
  | add_one j ih =>
    intro hj1 G hG_strict β hβlo hβhi hG p α P hαlo hαhi hP m
    have hj_lt : j < ΩN (k + 1) := (lt_add_one j).trans hj1
    have hG1 : EpsLiftF N k hkN (β * ω ^ (1 + j)) (AboveF k G j) :=
      ih hj_lt G hG_strict β hβlo hβhi hG
    have hβ1_lo : 1 ≤ β * ω ^ (1 + j) :=
      (le_mul_of_one_le_right (zero_le (a := β))
        (by simpa using Order.add_one_le_of_lt (opow_pos (1 + j) omega0_pos))).trans' hβlo
    have h1j_lt : 1 + j < ε_ (ΩN (k + 1) + 1) :=
      plus (epsilon_E _) (big (epsilon_E _)) (hj_lt.trans (omegaN_succ_lt_eps_succ k))
    have hβ1_hi : β * ω ^ (1 + j) < ε_ (ΩN (k + 1) + 1) :=
      eps_mul_lt (epsilon_E _) hβhi (pow (epsilon_E _) h1j_lt)
    have hG2 : EpsLiftF N k hkN (β * ω ^ (1 + j) * ω ^ (1 + j)) (AboveF k (AboveF k G j) j) :=
      ih hj_lt (AboveF k G j) (aboveF_stageStrict hG_strict j) (β * ω ^ (1 + j)) hβ1_lo hβ1_hi hG1
    have hpow_le : β * ω ^ (1 + (j + 1)) ≤ β * ω ^ (1 + j) * ω ^ (1 + j) := by
      rw [mul_assoc, ← opow_add]
      refine mul_le_mul' le_rfl (opow_le_opow_right omega0_pos ?_)
      rw [← add_assoc]
      exact add_le_add le_rfl le_self_add
    have hG2' : EpsLiftF N k hkN (β * ω ^ (1 + (j + 1))) (AboveF k (AboveF k G j) j) :=
      epsLiftF_weaken_beta hpow_le hG2
    refine stageT_cofinal_join hkN m
      (w := fun _ => ε_ (α + β * ω ^ (1 + (j + 1))))
      (H := fun _ => fun w => ∃ h, AboveF k (AboveF k G j) j h ∧ ∃ u, P u ∧ w = h u)
      (fun _ => hG2' p α P hαlo hαhi hP m)
      (fun _ _ _ _ _ hz _ => ⟨0, hz⟩) ?_
    intro x ds _ c q _ _ _ u₀ _ w hw _
    rcases hw with ⟨_, ⟨g, hg, t, ht, rfl⟩, u, hu, rfl⟩
    obtain ⟨t', hjt', hle⟩ := evalStage_innerAlg_succ_sel ds c u₀ x g u j t ht
    exact ⟨(innerAlg k).f ((innerAlg k).f g (weaken t')) (weaken t') u,
      ⟨fun v => (innerAlg k).f ((innerAlg k).f g (weaken t')) (weaken t') v,
        ⟨fun v => (innerAlg k).f g (weaken t') v, ⟨g, hg, t', hjt', rfl⟩, t', hjt', rfl⟩,
        u, hu, rfl⟩,
      hle⟩
  | limit l ll ih =>
    intro hl G hG_strict β hβlo hβhi hG p α P hαlo hαhi hP m
    have hsub (j : O) (hj : j < l) :
        PartK k (stageT N k hkN m).r (stageT N k hkN m).R
          (fun w => ∃ h, AboveF k G l h ∧ ∃ u, P u ∧ w = h u)
          p (ε_ (α + β * ω ^ (1 + j))) := by
      refine ⟨_, ih j hj (hj.trans hl) G hG_strict β hβlo hβhi hG p α P hαlo hαhi hP m, ?_⟩
      rintro x _ w ⟨_, ⟨g, hg, t, ht, rfl⟩, u, hu, rfl⟩
      exact ⟨(innerAlg k).f g (weaken t) u,
        ⟨fun v => (innerAlg k).f g (weaken t) v, ⟨g, hg, t, hj.le.trans ht, rfl⟩, u, hu, rfl⟩,
        (stageT N k hkN m).refl x _⟩
    refine (stageT N k hkN m).join ⟨p, le_rfl, _, hsub 0 ll.pos⟩ ?_
    intro a _ pa _ z hz _
    have hnorm : Order.IsNormal (fun j : O => ε_ (α + β * ω ^ (1 + j))) :=
      epsilon_isNormal.comp ((isNormal_add_right α).comp
        ((Ordinal.isNormal_mul_right (zero_lt_one.trans_le hβlo)).comp
          ((isNormal_opow one_lt_omega0).comp (isNormal_add_right 1))))
    obtain ⟨j, hj_lt, hz_lt⟩ := O11Gain2.pre hnorm ll.pos hz
    exact ⟨p, pa, _, hz_lt (j + 1) (lt_add_one j), hsub (j + 1) (ll.add_one_lt hj_lt)⟩

/-- **`.ask (newSlot (sig k))` Diagonalization Step:**
For `k + 1 < N` and any `StageStrict` family `G` with `EpsLiftF β G` (`1 ≤ β < ε_ (ΩN (k + 1) + 1)`),
`{(algsK (k + 1)).f g .z | g ∈ G}` satisfies `EpsLiftF (β * ΩN (k + 1))`. -/
theorem epsLiftF_algsK_zero {N k : ℕ} (hk1 : k + 1 < N) {β : O}
    (hβlo : 1 ≤ β) (hβhi : β < ε_ (ΩN (k + 1) + 1))
    {G : Fam (U (sig (k + 1)))} (hG_strict : ∀ g, G g → StageStrict k g)
    (hG : EpsLiftF N k (by omega) β G) :
    EpsLiftF N k (by omega) (β * ΩN (k + 1))
      (fun h => ∃ g, G g ∧ h = fun v => (algsK (k + 1)).f g .z v) := by
  have hkN : k < N := by omega
  intro p α P hαlo hαhi hP m
  have hsub (q : O) (hpq : p ≤ q) (hqlt : q < ΩN (k + 1)) :
      PartK k (stageT N k hkN m).r (stageT N k hkN m).R
        (fun w => ∃ h, (∃ g, G g ∧ h = fun v => (algsK (k + 1)).f g .z v) ∧ ∃ u, P u ∧ w = h u)
        q (ε_ (α + β * ω ^ (1 + q))) := by
    have hPq : MultiStrongKF N k hkN q (ε_ α) P :=
      fun m' => (stageT N k hkN m').weaken (hP m') hpq le_rfl
    have hab := epsLiftF_innerAlg_above hkN q hqlt G hG_strict β hβlo hβhi hG q α P hαlo hαhi hPq m
    refine ⟨_, hab, ?_⟩
    rintro x hx _ ⟨_, ⟨g, hg, rfl⟩, u, hu, rfl⟩
    refine ⟨(innerAlg k).f g (weaken x) u,
      ⟨fun v => (innerAlg k).f g (weaken x) v, ⟨g, hg, x, hx, rfl⟩, u, hu, rfl⟩, ?_⟩
    rw [stageT_r]
    intro ds c _ _ _ u₀ _
    rw [evalStage_algsK_f_zero]
  have hbase : ∃ b ≤ p, ∃ w, PartK k (stageT N k hkN m).r (stageT N k hkN m).R
      (fun w => ∃ h, (∃ g, G g ∧ h = fun v => (algsK (k + 1)).f g .z v) ∧ ∃ u, P u ∧ w = h u) b w := by
    refine ⟨p, le_rfl, ε_ (α + β * ω ^ (1 + (0 : O))), ?_⟩
    have hab0 := epsLiftF_innerAlg_above hkN 0 (omegaN_pos (k + 1)) G hG_strict β hβlo hβhi hG
      p α P hαlo hαhi hP m
    refine ⟨_, hab0, ?_⟩
    rintro x _ _ ⟨_, ⟨g, hg, rfl⟩, u, hu, rfl⟩
    refine ⟨(innerAlg k).f g (weaken x) u,
      ⟨fun v => (innerAlg k).f g (weaken x) v, ⟨g, hg, x, zero_le (a := evalM k x), rfl⟩, u, hu, rfl⟩, ?_⟩
    rw [stageT_r]
    intro ds c _ _ _ u₀ _
    rw [evalStage_algsK_f_zero]
  refine (stageT N k hkN m).join hbase ?_
  intro a ea pa ha z hz hz_hull
  obtain ⟨i, hia, hzi⟩ := genHull_lt_eps_mul_omegaN hk1 ea ha hαlo hαhi hβlo hβhi hz_hull hz
  let q : O := max p i
  have hqa : q < a := max_lt pa hia
  have hqlt : q < ΩN (k + 1) := hqa.trans ha
  have hzi' : z < ε_ (α + β * ω ^ (1 + q)) :=
    hzi.trans_le (epsilon_isNormal.monotone (add_le_add le_rfl
      (mul_le_mul' le_rfl (opow_le_opow_right omega0_pos (add_le_add le_rfl (le_max_right p i))))))
  exact ⟨q, hqa, _, hzi', hsub q (le_max_left p i) hqlt⟩

/-- `t`-elimination via `DomG k G`: at fixed `(ds, c, u, x, v)`, `(algsK (k + 1)).f h t v`
dominates `(algsK (k + 1)).f h' .z v` for some `h' ∈ DomG k G`. -/
private theorem evalStage_algsK_f_ge_domG_zero {k : ℕ} {G : Fam (U (sig (k + 1)))}
    (hG : ∀ g, G g → StageStrict k g)
    (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (u : U (sig k)) (x : Tree (sig k)) :
    ∀ (t : Tree (sig (k + 1))) {h : U (sig (k + 1))}, DomG k G h → ∀ v,
      ∃ h', DomG k G h' ∧
        evalM k (evalStage k ds c u ((algsK (k + 1)).f h' .z v) x) ≤
          evalM k (evalStage k ds c u ((algsK (k + 1)).f h t v) x) := by
  have hf_s : ∀ h t v, (algsK (k + 1)).f h (.s t) v =
      .lim (fun n => dy (fun e => (algsK (k + 1)).f e t) h n v) := by
    intro h t v
    rw [algsK_succ_eq, Ready.alg]; rfl
  have hf_lim : ∀ h f v, (algsK (k + 1)).f h (.lim f) v =
      .lim (fun n => (algsK (k + 1)).f h (f n) v) := by
    intro h f v
    rw [algsK_succ_eq, Ready.alg]; rfl
  have hf_ask : ∀ h i f v, (algsK (k + 1)).f h (.ask i f) v =
      .ask i (fun z => (algsK (k + 1)).f h (f z) v) := by
    intro h i f v
    rw [algsK_succ_eq, Ready.alg]; rfl
  intro t
  induction t with
  | z =>
    intro h hh v
    exact ⟨h, hh, le_rfl⟩
  | s t ih =>
    intro h hh v
    obtain ⟨h', hh', hle⟩ := ih (domG_algsK hG hh t) v
    refine ⟨h', hh', hle.trans ?_⟩
    rw [hf_s, evalStage_lim, evalM_lim_tree]
    exact le_trans (le_of_eq rfl)
      (Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u (dy (fun e => (algsK (k + 1)).f e t) h (n + 1) v) x)) 0)
  | lim f ih =>
    intro h hh v
    obtain ⟨h', hh', hle⟩ := ih 1 hh v
    refine ⟨h', hh', hle.trans ?_⟩
    rw [hf_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun n => evalM k (evalStage k ds c u ((algsK (k + 1)).f h (f (n + 1)) v) x)) 0
  | ask i f ih =>
    intro h hh v
    rw [hf_ask]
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
        obtain ⟨z₀, hz₀⟩ := csInf_mem (Set.range_nonempty (f := fun z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} =>
          evalM (k' + 1) (evalStage (k' + 1) ds c u
            ((algsK (k' + 2)).f h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x)))
        obtain ⟨h', hh', hle⟩ := ih (cast (oldSlot_get j).symm (treeToSlot j z₀.val)) hh v
        refine ⟨h', hh', hle.trans ?_⟩
        have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u
            ((algsK (k' + 2)).f h (f (cast (oldSlot_get j).symm (treeToSlot j z₀.val))) v) x) =
            ⨅ z : {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                ((algsK (k' + 2)).f h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x) := hz₀
        rw [hinf]
        exact Ordinal.le_iSup
          (fun β : Set.Iio (ΩN (j.val + 1)) =>
            ⨅ z : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c u
                ((algsK (k' + 2)).f h (f (cast (oldSlot_get j).symm (treeToSlot j z.val))) v) x))
          ⟨0, h0⟩
    · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
      subst heq
      rw [evalStage_ask_new]
      exact ih _ hh v

/-- **`muK` Multiplicative Lift Theorem (All `N ≥ 2`, `k + 1 < N`):**
If `g : U (sig (k + 1))` is `StageStrict k g` and satisfies `EpsLift β g`
(`1 ≤ β < ε_ (ΩN (k + 1) + 1)`), then `muK (k + 1) g` satisfies `EpsLift (β * ΩN (k + 1))`. -/
theorem epsLift_muK_step {N k : ℕ} (hk1 : k + 1 < N) {β : O}
    (hβlo : 1 ≤ β) (hβhi : β < ε_ (ΩN (k + 1) + 1))
    {g : U (sig (k + 1))} (hg_strict : StageStrict k g)
    (hg : EpsLift N k (by omega) β g) :
    EpsLift N k (by omega) (β * ΩN (k + 1)) (muK (k + 1) g) := by
  have hkN : k < N := by omega
  have hD_strict : ∀ h, DomG k (one g) h → StageStrict k h :=
    fun _ hh => domG_stageStrict (by rintro _ rfl; exact hg_strict) hh
  have hD_lift : EpsLiftF N k hkN β (DomG k (one g)) := epsLiftF_domG hg
  have hZ := epsLiftF_algsK_zero hk1 hβlo hβhi hD_strict hD_lift
  intro p α P hαlo hαhi hP m
  refine stageT_cofinal_join hkN m
    (w := fun _ => ε_ (α + β * ΩN (k + 1)))
    (H := fun _ => fun w => ∃ h, (∃ h', DomG k (one g) h' ∧ h = fun v => (algsK (k + 1)).f h' .z v) ∧
      ∃ u, P u ∧ w = h u)
    (fun _ => hZ p α P hαlo hαhi hP m)
    (fun _ _ _ _ _ hz _ => ⟨0, hz⟩) ?_
  intro x ds _ c q _ _ _ u₀ _ w hw _
  rcases hw with ⟨_, rfl, u, hu, rfl⟩
  obtain ⟨h', hh', hle⟩ := evalStage_algsK_f_ge_domG_zero (by rintro _ rfl; exact hg_strict) ds c u₀ x u
    (domG_self (G := one g) rfl) u
  exact ⟨(algsK (k + 1)).f h' .z u,
    ⟨fun v => (algsK (k + 1)).f h' .z v, ⟨h', hh', rfl⟩, u, hu, rfl⟩,
    hle⟩

end MuKStep

/-! ### Section 5: Unconditional `pendingK (k + 1) n` Tower and `psiN` Breakthroughs -/

section PendingKTower

/-- **Main Uniform `EpsLift` Tower Theorem (All `N ≥ 2`, `k + 1 < N`, `n : ℕ`):**
`pendingK (k + 1) n` lifts `ε_ α` to `ε_ (α + ΩN (k + 1) ^ n)` uniformly across families
for all `α ∈ [ΩN (k + 1), ε_ (ΩN (k + 1) + 1))`. -/
theorem epsLift_pendingK {N k : ℕ} (hk1 : k + 1 < N) (n : ℕ) :
    EpsLift N k (by omega) (ΩN (k + 1) ^ (n : O)) (pendingK (k + 1) n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, opow_zero]
    exact epsLift_pendingK_zero (by omega)
  | succ n ih =>
    have h1_le : 1 ≤ ΩN (k + 1) ^ (n : O) := by
      simpa using Order.add_one_le_of_lt (opow_pos (n : O) (omegaN_pos (k + 1)))
    have hlt_etop : ΩN (k + 1) ^ (n : O) < ε_ (ΩN (k + 1) + 1) :=
      omegaN_pow_lt_eps_succ k n
    have hmu := epsLift_muK_step hk1 h1_le hlt_etop (stageStrict_pendingK k n) ih
    rw [← opow_add_one, ← Nat.cast_succ] at hmu
    refine epsLiftF_mono_fam hmu ?_
    rintro _ rfl
    exact ⟨muK (k + 1) (pendingK (k + 1) n), rfl, fun x v => stageRel_muK_le_pendingK_succ k n x v⟩

/-- **Unconditional Multi-Stage Strength Tower (All `N ≥ 2`, `k + 1 < N`, `n : ℕ`):**
`pendingK (k + 1) n .z` has multi-stage strength `ε_ (ΩN (k + 1) + ΩN (k + 1) ^ n)` at level `k`. -/
theorem multiStrongK_pendingK_opow {N k : ℕ} (hk1 : k + 1 < N) (n : ℕ) :
    MultiStrongK N k (by omega) (ε_ (ΩN (k + 1) + ΩN (k + 1) ^ (n : O))) (pendingK (k + 1) n .z) := by
  have hkN : k < N := by omega
  have hP0 : MultiStrongKF N k hkN 0 (ε_ (ΩN (k + 1))) (one .z) := by
    rw [epsilon_omegaN_succ k]
    exact startK hkN
  have h := epsLift_pendingK hk1 n 0 (ΩN (k + 1)) (one .z) le_rfl (omegaN_succ_lt_eps_succ k) hP0
  intro m
  apply (stageT N k hkN m).project (h m)
  rintro x _ _ rfl
  exact ⟨pendingK (k + 1) n .z, ⟨pendingK (k + 1) n, rfl, .z, rfl, rfl⟩,
    (stageT N k hkN m).refl x _⟩

/-- **Ceiling Breakthrough (`psiN N (k + 1) (ΩN (k + 1))`):**
For EVERY `N ≥ 2` and `k + 1 < N`, `pendingK (k + 1) 1 .z` attains multi-stage strength
`psiN N (k + 1) (ΩN (k + 1))` (strictly above `ε_ (ΩN (k + 1) + 1) = psiN N (k + 1) 0`). -/
theorem multiStrongK_pendingK_one_psiN_omegaN {N k : ℕ} (hk1 : k + 1 < N) :
    MultiStrongK N k (by omega) (psiN N (k + 1) (ΩN (k + 1))) (pendingK (k + 1) 1 .z) := by
  have h1 := multiStrongK_pendingK_opow hk1 1
  rw [Nat.cast_one, opow_one] at h1
  intro m
  exact (stageT N k (by omega) m).weaken (h1 m) le_rfl (psiN_omegaN_succ_le_eps_double hk1)

/-- **Second Ceiling Breakthrough (`psiN N (k + 1) (ΩN (k + 1) + 1)`):**
For EVERY `N ≥ 2` and `k + 1 < N`, `pendingK (k + 1) 2 .z` attains multi-stage strength
`psiN N (k + 1) (ΩN (k + 1) + 1)`. -/
theorem multiStrongK_pendingK_two_psiN_omegaN_add_one {N k : ℕ} (hk1 : k + 1 < N) :
    MultiStrongK N k (by omega) (psiN N (k + 1) (ΩN (k + 1) + 1)) (pendingK (k + 1) 2 .z) := by
  have h2 := multiStrongK_pendingK_opow hk1 2
  have hle : psiN N (k + 1) (ΩN (k + 1) + 1) ≤ ε_ (ΩN (k + 1) + ΩN (k + 1) ^ ((2 : ℕ) : O)) := by
    refine (psiN_omegaN_succ_add_one_le hk1).trans (epsilon_isNormal.monotone (add_le_add le_rfl ?_))
    have h2eq : ((2 : ℕ) : O) = 1 + 1 := by norm_num
    rw [h2eq, opow_add_one, opow_one]
    exact mul_le_mul' le_rfl (omega0_lt_omegaN_succ k).le
  intro m
  exact (stageT N k (by omega) m).weaken (h2 m) le_rfl hle

/-- Specialization to `N = 2, k = 0`: `pendingK 1 1 .z` attains `psiN 2 1 (ΩN 1)`. -/
theorem multiStrongK_two_zero_psiN_omegaN_one :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ΩN 1)) (pendingK 1 1 .z) :=
  multiStrongK_pendingK_one_psiN_omegaN (N := 2) (k := 0) (by omega)

/-- Specialization to `N = 2, k = 0`: `pendingK 1 2 .z` attains `psiN 2 1 (ΩN 1 + 1)`. -/
theorem multiStrongK_two_zero_psiN_omegaN_one_add_one :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ΩN 1 + 1)) (pendingK 1 2 .z) :=
  multiStrongK_pendingK_two_psiN_omegaN_add_one (N := 2) (k := 0) (by omega)

/-- Concrete `evalM` lower bound for `N = 2, k = 0`:
`psiN 2 0 (ε_ (ΩN 1 + ΩN 1 ^ n)) ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z)` for every `n : ℕ`. -/
theorem psiN_two_zero_eps_opow_le_evalM (n : ℕ) :
    psiN 2 0 (ε_ (ΩN 1 + ΩN 1 ^ (n : O))) ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) :=
  psiN_le_evalM_nodeF_pendingK_ext (N := 2) (n := n) (by omega)
    (strongExtK_of_multiStrongK (multiStrongK_pendingK_opow (N := 2) (k := 0) (by omega) n))

/-- Concrete `evalM` lower bound at `psiN 2 1 (ΩN 1)`:
`psiN 2 0 (psiN 2 1 (ΩN 1)) ≤ evalM 0 (nodeF (pendingK 0 2) .z .z)`. -/
theorem psiN_two_zero_psiN_omegaN_one_le_evalM :
    psiN 2 0 (psiN 2 1 (ΩN 1)) ≤ evalM 0 (nodeF (pendingK 0 2) .z .z) :=
  psiN_le_evalM_nodeF_pendingK_ext (N := 2) (n := 1) (by omega)
    (strongExtK_of_multiStrongK multiStrongK_two_zero_psiN_omegaN_one)

end PendingKTower

/-! ### Section 6: `R1Calculator` Checks Below `ε₀` and Axiom Audit -/

section SanityChecks

theorem r1_cone_down_family_mu_checks :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint (ONote.ofNat 2) = ONote.ofNat 2 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) := by
  decide

end SanityChecks

#print axioms exists_evalM_eq_evalStage_eq_zero
#print axioms exists_evalM_eq_strM_eq_zero
#print axioms genHull_lt_or_ge_eps
#print axioms eps_add_le_psiN
#print axioms psiN_le_eps_opow
#print axioms exists_genHull_lt_of_psiN_lt_genPsi
#print axioms psiN_two_one_omegaN_two_le_zeta
#print axioms epsLift_muK_step
#print axioms epsLift_pendingK
#print axioms multiStrongK_pendingK_opow
#print axioms multiStrongK_pendingK_one_psiN_omegaN
#print axioms multiStrongK_pendingK_two_psiN_omegaN_add_one
#print axioms multiStrongK_two_zero_psiN_omegaN_one
#print axioms multiStrongK_two_zero_psiN_omegaN_one_add_one
#print axioms psiN_two_zero_eps_opow_le_evalM
#print axioms psiN_two_zero_psiN_omegaN_one_le_evalM
#print axioms r1_cone_down_family_mu_checks

end LogicUnity.CrossRepo.ConeDownFamilyMuTower

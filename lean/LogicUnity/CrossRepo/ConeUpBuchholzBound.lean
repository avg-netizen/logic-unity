import LogicUnity.CrossRepo.ConeBuchholzExactLevels
import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.BOFixedPoint
import R1Calculator

/-!
# CONE Up: Unconditional ZFC Proof of `Bheight ≤ O` via Direct Buchholz `bPsi` Collapsing

Closes the `CONE Up` half (`DotConeCompactRank.Bheight ≤ DotBuchholzReference.O`) of
`ROADMAP.md` Active Target 3 (`CONE`, FIRST PRIORITY) unconditionally in ZFC by proving a
direct uniform Buchholz `bPsi` collapsing upper bound on every `DotConeCompactRank.compactTree n`
and `DotConeCompactRank.fundamentalTree m`, and combining it with
`ConeBuchholzExactLevels.index_level_eq_bPsi`:

1. **Section 1**: Buchholz `bCl`/`bPsi` arithmetic, epsilon-number theorem
   (`bPsi_E_of_add_omegaN_le`), exact exponential formula (`bPsi_add_eq_mul_opow`,
   `bPsi_top_eq_mul_opow`), closure of `bCl` under `ω ^ ·` below `ΩN M`
   (`bCl_opow_of_lt_omegaN`), `FloorOk` / `ReflectB` predicates, and the Buchholz witness lemma
   (`exists_lt_bPsi_of_lt`).
2. **Section 2**: Scope-indexed `InTree` bound for `DotConeOwnerComposition.Tree (sig r)` with
   Buchholz cap vectors `α : ℕ → O`, `HullBelow`, `ValidA`, `weaken`, and `ReadyOk`.
3. **Section 3**: Uniform Buchholz reflection closure of `nodeAlgs`, `reqAlgs`, `Ready.alg`,
   `boundedAlgs`, `seed`, `mu`, `zero`, `readScoped`, `singleHead`, and `singleton`.
4. **Section 4**: Unconditional uniform upper bounds
   - `compactTree_succ_height_lt_bPsi`: `height (compactTree (n + 1)) < bPsi (n + 2) (capN (n + 2)) 0`,
   - `fundamentalTree_height_lt_index_level`: `height (fundamentalTree m) < index (level (2 ^ (m + 1) + 1))`,
   - `Bheight_le_O`: `DotConeCompactRank.Bheight ≤ DotBuchholzReference.O`,
   - `hasRankRaw_bo_O_of_O_le_Bheight`: `O ≤ Bheight → HasRankRaw Named.bo O`.
5. **Section 5**: `R1Calculator` `by decide` checks below `ε₀` and `#print axioms` audit.
-/

namespace LogicUnity.CrossRepo.ConeUpBuchholzBound

open Ordinal Order
open O6Gain2 (E ep)
open O10Gain2 (dy)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
  (ΩN baseN capN omegaN_strictMono omegaN_pos omegaN_zero omegaN_one
   omega0_lt_omegaN_succ baseN_lt_omegaN_succ baseN_strictMono baseN_mono
   omegaN_succ_add omegaN_succ_pow omegaN_succ_succ omegaN_succ_E
   capN_E baseN_lt_capN E_isPrincipal_add)
open LogicUnity.CrossRepo.ConeBuchholzExactLevels
  (ΩB omegaB_pos omegaB_strictMono omegaB_mono omegaB_lt_omegaN_succ omegaN_succ_le_omegaB
   bCl bPsi bCl_old bCl_zero bCl_add bCl_psi bCl_rec
   bPsi_not_mem_bCl bCl_of_lt_bPsi bPsi_le_of_not_mem omegaB_le_bPsi bPsi_pos
   bPsi_lt_omegaN_succ bCl_mono_alpha bCl_mono_v bPsi_mono_alpha bPsi_isPrincipal_add
   bCl_inter_lt_eq bPsi_strictMono_normal bPsi_top_le_opow capN_isPrincipal_add capN_pos
   bPsi_lt_capN IsPrincList princList_sum_lt mem_le_list_sum isPrincipal_add_eq_opow
   exists_princ_decomp princ_decomp_unique princ_add_absorb bCl_principal_mem
   bPsi_eq_iff_of_normal bPsi_mem_bCl_imp index_level_eq_bPsi O_eq_iSup_bPsi)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.DotConeCompactRank
open LogicUnity.CrossRepo.DotBuchholzReference (level index level_sup)
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}

/-! ### Section 1: Buchholz `bCl`/`bPsi` Arithmetic, `ω^·` Closure, `E`, and `ReflectB` -/

section BuchholzArithmetic

private theorem add_le_add_l (c : O) {a b : O} (h : a ≤ b) : c + a ≤ c + b :=
  (Ordinal.isNormal_add_right c).monotone h

private theorem add_lt_add_l (c : O) {a b : O} (h : a < b) : c + a < c + b :=
  (Ordinal.isNormal_add_right c).strictMono h

private theorem mul_lt_mul_l {c a b : O} (hc : 0 < c) (h : a < b) : c * a < c * b :=
  (Ordinal.isNormal_mul_right hc).strictMono h

private theorem opow_add_one (a b : O) : a ^ (b + 1) = a ^ b * a := by
  rw [opow_add, opow_one]

private theorem add_mul_nat_lt_opow (a α b' b : O) (n : ℕ) (hb : b' < b) :
    a + ω ^ (α + b') * (n : O) < a + ω ^ (α + b) := by
  have h1 : ω ^ (α + b') * (n : O) < ω ^ (α + b') * ω :=
    mul_lt_mul_l (opow_pos _ omega0_pos) (Ordinal.natCast_lt_omega0 n)
  have h2 : ω ^ (α + b') * ω = ω ^ (α + b' + 1) := (opow_add_one ω (α + b')).symm
  have h3 : α + b' + 1 ≤ α + b := by
    rw [add_assoc]
    exact add_le_add_l α (Order.succ_le_of_lt hb)
  have h4 : ω ^ (α + b' + 1) ≤ ω ^ (α + b) :=
    (isNormal_opow one_lt_omega0).monotone h3
  exact add_lt_add_l a (h1.trans_le (h2.le.trans h4))

private theorem one_lt_of_E {b : O} (hb : E b) : (1 : O) < b := by
  rw [← hb, ← opow_zero (ω : O)]
  exact (isNormal_opow one_lt_omega0).strictMono (ep hb)

private theorem add_one_lt_of_E {a b : O} (hb : E b) (hab : a < b) : a + 1 < b :=
  E_isPrincipal_add hb hab (one_lt_of_E hb)

private theorem opow_lt_of_E {a b : O} (hb : E b) (hab : a < b) : ω ^ a < b := by
  rw [← hb]
  exact (isNormal_opow one_lt_omega0).strictMono hab

private theorem omegaN_succ_le_baseN {r j : ℕ} (hj : j < r) : ΩN (j + 1) ≤ baseN r := by
  cases r with
  | zero => omega
  | succ r' =>
    change ΩN (j + 1) ≤ ΩN (r' + 1)
    exact omegaN_strictMono.monotone (by omega)

private theorem one_le_omega0_opow (y : O) : (1 : O) ≤ ω ^ y := by
  simpa [opow_zero] using (isNormal_opow one_lt_omega0).monotone (zero_le : (0 : O) ≤ y)

theorem omegaB_isPrincipal_add (k : ℕ) : Ordinal.IsPrincipal (· + ·) (ΩB k) := by
  cases k with
  | zero =>
    change Ordinal.IsPrincipal (· + ·) (1 : O)
    rw [← opow_zero (ω : O)]
    exact Ordinal.isPrincipal_add_omega0_opow 0
  | succ k =>
    change Ordinal.IsPrincipal (· + ·) (ΩN (k + 1))
    rw [← omegaN_succ_E k]
    exact Ordinal.isPrincipal_add_omega0_opow (ΩN (k + 1))

theorem bPsi_zero_eq_omegaB (M : ℕ) (v : Fin (M + 1)) : bPsi M 0 v = ΩB v.val := by
  apply le_antisymm
  · apply bPsi_le_of_not_mem
    intro hmem
    have hlt : ∀ x, bCl M 0 v x → x < ΩB v.val := fun x hx =>
      bCl_rec (M := M) (α := 0) (v := v) (P := fun x => x < ΩB v.val)
        (fun h => h)
        (fun _ _ ihx ihy => omegaB_isPrincipal_add v.val ihx ihy)
        (fun hlt _ _ _ => False.elim (not_lt_zero hlt))
        hx
    exact (hlt _ hmem).false
  · exact omegaB_le_bPsi M 0 v

theorem bCl_one {M : ℕ} {α : O} (hα : 0 < α) (v : Fin (M + 1)) : bCl M α v 1 := by
  have h1 : bPsi M 0 ⟨0, Nat.zero_lt_succ M⟩ = 1 := bPsi_zero_eq_omegaB M ⟨0, Nat.zero_lt_succ M⟩
  rw [← h1]
  exact bCl_psi hα bCl_zero bCl_zero

theorem bCl_natCast {M : ℕ} {α : O} (hα : 0 < α) (v : Fin (M + 1)) : ∀ n : ℕ, bCl M α v (n : O)
  | 0 => by simpa using bCl_zero (M := M) (α := α) (v := v)
  | n + 1 => by
    rw [Nat.cast_succ]
    exact bCl_add (bCl_natCast hα v n) (bCl_one hα v)

theorem bCl_mul_nat {M : ℕ} {α : O} {v : Fin (M + 1)} {x : O} (hx : bCl M α v x) :
    ∀ n : ℕ, bCl M α v (x * (n : O))
  | 0 => by simpa using bCl_zero (M := M) (α := α) (v := v)
  | n + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact bCl_add (bCl_mul_nat hx n) hx

theorem bCl_omegaB {M : ℕ} {α : O} (hα : 0 < α) (v u : Fin (M + 1)) :
    bCl M α v (ΩB u.val) := by
  rw [← bPsi_zero_eq_omegaB M u]
  exact bCl_psi hα bCl_zero bCl_zero

theorem bCl_baseN {M : ℕ} {α : O} (hα : 0 < α) (v : Fin (M + 1)) {k : ℕ} (hk : k ≤ M) :
    bCl M α v (baseN k) := by
  cases k with
  | zero => exact bCl_zero
  | succ k =>
    change bCl M α v (ΩB (k + 1))
    exact bCl_omegaB hα v ⟨k + 1, Nat.lt_succ_of_le hk⟩

theorem bCl_list_sum {M : ℕ} {α : O} {v : Fin (M + 1)} {ps : List O}
    (hps : ∀ p ∈ ps, bCl M α v p) : bCl M α v ps.sum := by
  induction ps with
  | nil => simpa using bCl_zero (M := M) (α := α) (v := v)
  | cons p ps ih =>
    simp only [List.sum_cons]
    exact bCl_add (hps p List.mem_cons_self) (ih fun q hq => hps q (List.mem_cons_of_mem p hq))

/-- Any positive additively principal element `p ∈ bCl M α v` with `ΩB v ≤ p` is a `bPsi` value. -/
theorem bCl_principal_eq_bPsi {M : ℕ} {α : O} {v : Fin (M + 1)} {p : O}
    (hp_mem : bCl M α v p) (hp_princ : Ordinal.IsPrincipal (· + ·) p)
    (hp_ge : ΩB v.val ≤ p) :
    ∃ (u : Fin (M + 1)) (β : O), β < α ∧ bCl M α v β ∧ bCl M β u β ∧ p = bPsi M β u := by
  have haux : ∀ x, bCl M α v x → x = p →
      ∃ (u : Fin (M + 1)) (β : O), β < α ∧ bCl M α v β ∧ bCl M β u β ∧ p = bPsi M β u := by
    intro x hx
    refine bCl_rec (M := M) (α := α) (v := v)
      (P := fun x => x = p →
        ∃ (u : Fin (M + 1)) (β : O), β < α ∧ bCl M α v β ∧ bCl M β u β ∧ p = bPsi M β u)
      ?_ ?_ ?_ hx
    · intro x hx heq
      rw [heq] at hx
      exact False.elim (hp_ge.not_gt hx)
    · intro x y _ _ ihx ihy heq
      have hxle : x ≤ p := heq ▸ le_self_add
      have hyle : y ≤ p := heq ▸ le_add_self
      rcases hxle.lt_or_eq with hxlt | hxeq
      · rcases hyle.lt_or_eq with hylt | hyeq
        · exact False.elim ((hp_princ hxlt hylt).ne heq)
        · exact ihy hyeq
      · exact ihx hxeq
    · intro u β hβα hβv hβu _ heq
      exact ⟨u, β, hβα, hβv, hβu, heq.symm⟩
  exact haux p hp_mem rfl

theorem isPrincipal_add_mul_opow {p : O} (hp_pos : 0 < p) (hp : Ordinal.IsPrincipal (· + ·) p)
    (y : O) : Ordinal.IsPrincipal (· + ·) (p * ω ^ y) := by
  rw [isPrincipal_add_eq_opow hp_pos hp, ← Ordinal.opow_add]
  exact Ordinal.isPrincipal_add_omega0_opow _

/-- Unconditional upper bound: `bPsi M (β₀ + y) v ≤ bPsi M β₀ v * ω ^ y`. -/
theorem bPsi_add_le_mul_opow (M : ℕ) (v : Fin (M + 1)) (β₀ y : O) :
    bPsi M (β₀ + y) v ≤ bPsi M β₀ v * ω ^ y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases eq_or_lt_of_le (zero_le (a := y)) with rfl | hypos
    · simp
    · by_cases hlt : bPsi M β₀ v * ω ^ y < ΩN (v.val + 1)
      · apply bPsi_le_of_not_mem
        intro hmem
        have hlt_all : ∀ x, bCl M (β₀ + y) v x → x < ΩN (v.val + 1) → x < bPsi M β₀ v * ω ^ y := by
          intro x hx
          refine bCl_rec (M := M) (α := β₀ + y) (v := v)
            (P := fun x => x < ΩN (v.val + 1) → x < bPsi M β₀ v * ω ^ y) ?_ ?_ ?_ hx
          · intro x hx _
            have h1 : x < bPsi M β₀ v := hx.trans_le (omegaB_le_bPsi M β₀ v)
            have h2 : bPsi M β₀ v ≤ bPsi M β₀ v * ω ^ y := by
              simpa [mul_one] using mul_le_mul_right (one_le_omega0_opow y) (bPsi M β₀ v)
            exact h1.trans_le h2
          · intro x z _ _ ihx ihz hxz
            exact isPrincipal_add_mul_opow (bPsi_pos M β₀ v) (bPsi_isPrincipal_add M β₀ v) y
              (ihx (le_self_add.trans_lt hxz)) (ihz (le_add_self.trans_lt hxz))
          · intro u γ hγ _ _ _ hlt_psi
            have huv : u.val ≤ v.val := by
              by_contra hgt
              push Not at hgt
              exact ((omegaN_succ_le_omegaB hgt).trans (omegaB_le_bPsi M γ u)).not_gt hlt_psi
            rcases huv.lt_or_eq with hlt_uv | heq_uv
            · have h1 : bPsi M γ u < ΩN (u.val + 1) := bPsi_lt_omegaN_succ M γ u
              have h2 : ΩN (u.val + 1) ≤ bPsi M β₀ v :=
                (omegaN_succ_le_omegaB hlt_uv).trans (omegaB_le_bPsi M β₀ v)
              have h3 : bPsi M β₀ v ≤ bPsi M β₀ v * ω ^ y := by
                simpa [mul_one] using mul_le_mul_right (one_le_omega0_opow y) (bPsi M β₀ v)
              exact h1.trans_le (h2.trans h3)
            · have hu_eq : u = v := Fin.ext heq_uv
              subst hu_eq
              have h1lt : (1 : O) < ω ^ y := by
                rw [← opow_zero (ω : O)]
                exact (isNormal_opow one_lt_omega0).strictMono hypos
              by_cases hγβ : γ < β₀
              · calc bPsi M γ u ≤ bPsi M β₀ u := bPsi_mono_alpha hγβ.le u
                  _ = bPsi M β₀ u * 1 := (mul_one _).symm
                  _ < bPsi M β₀ u * ω ^ y := mul_lt_mul_l (bPsi_pos M β₀ u) h1lt
              · push Not at hγβ
                set z := γ - β₀
                have hγeq : β₀ + z = γ := Ordinal.add_sub_cancel_of_le hγβ
                have hzy : z < y := by
                  rw [← add_lt_add_iff_left β₀, hγeq]; exact hγ
                calc bPsi M γ u = bPsi M (β₀ + z) u := by rw [hγeq]
                  _ ≤ bPsi M β₀ u * ω ^ z := ih z hzy
                  _ < bPsi M β₀ u * ω ^ y :=
                    mul_lt_mul_l (bPsi_pos M β₀ u) ((isNormal_opow one_lt_omega0).strictMono hzy)
        exact (hlt_all _ hmem hlt).false
      · push Not at hlt
        exact (bPsi_lt_omegaN_succ M (β₀ + y) v).le.trans hlt

/-- Exact exponential identity for `bPsi M (β₀ + y) v` when `β₀` is normal and `z < f z` below `y`. -/
theorem bPsi_add_eq_mul_opow {M : ℕ} {v : Fin (M + 1)} {β₀ y : O}
    (hβ₀ : bCl M β₀ v β₀) (hlt : ∀ z < y, z < bPsi M (β₀ + z) v) :
    bPsi M (β₀ + y) v = bPsi M β₀ v * ω ^ y := by
  apply le_antisymm (bPsi_add_le_mul_opow M v β₀ y)
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit y with rfl | ⟨z, rfl⟩ | hlim
    · simp
    · have hzy : z < Order.succ z := Order.lt_succ z
      have hz_lt : z < bPsi M (β₀ + z) v := hlt z hzy
      have hβz_mem : bCl M (β₀ + z) v (β₀ + z) :=
        bCl_add (bCl_mono_alpha le_self_add hβ₀) (bCl_of_lt_bPsi hz_lt)
      have hsucc_eq : β₀ + Order.succ z = (β₀ + z) + 1 := by
        rw [Order.succ_eq_add_one, add_assoc]
      have hstep : bPsi M (β₀ + z) v * ω ≤ bPsi M (β₀ + Order.succ z) v := by
        have hlt_succ : β₀ + z < β₀ + Order.succ z := add_lt_add_l β₀ hzy
        have hmem_psi : bCl M (β₀ + Order.succ z) v (bPsi M (β₀ + z) v) :=
          bCl_psi hlt_succ (bCl_mono_alpha hlt_succ.le hβz_mem) hβz_mem
        have hmul_lt : ∀ n : ℕ, bPsi M (β₀ + z) v * (n : O) < bPsi M (β₀ + Order.succ z) v := by
          intro n
          have hmem_n : bCl M (β₀ + Order.succ z) v (bPsi M (β₀ + z) v * (n : O)) :=
            bCl_mul_nat hmem_psi n
          have hlt_om : bPsi M (β₀ + z) v * (n : O) < ΩN (v.val + 1) := by
            clear hmem_n
            have h1 : bPsi M (β₀ + z) v < ΩN (v.val + 1) := bPsi_lt_omegaN_succ M (β₀ + z) v
            induction n with
            | zero => simpa using omegaN_pos (v.val + 1)
            | succ k ihk =>
              rw [Nat.cast_succ, mul_add_one]
              exact omegaN_succ_add ihk h1
          exact bCl_inter_lt_eq hmem_n hlt_om
        rw [← Ordinal.iSup_natCast]
        rw [Order.IsNormal.map_iSup (Ordinal.isNormal_mul_right (bPsi_pos M (β₀ + z) v))
          Ordinal.bddAbove_of_small]
        exact Ordinal.iSup_le fun n => (hmul_lt n).le
      have hih := ih z hzy (fun w hw => hlt w (hw.trans hzy))
      calc bPsi M β₀ v * ω ^ Order.succ z
          = bPsi M β₀ v * (ω ^ z * ω) := by rw [Order.succ_eq_add_one, opow_add_one]
        _ = (bPsi M β₀ v * ω ^ z) * ω := (mul_assoc ..).symm
        _ ≤ bPsi M (β₀ + z) v * ω := mul_le_mul_left hih ω
        _ ≤ bPsi M (β₀ + Order.succ z) v := hstep
    · have hnorm := (Ordinal.isNormal_mul_right (bPsi_pos M β₀ v)).comp
        (isNormal_opow one_lt_omega0)
      haveI : Nonempty (Set.Iio y) := ⟨⟨0, hlim.bot_lt⟩⟩
      change ((fun x => bPsi M β₀ v * x) ∘ fun x => ω ^ x) y ≤ _
      rw [hnorm.apply_of_isSuccLimit hlim]
      exact ciSup_le fun ⟨z, hz⟩ =>
        (ih z hz (fun w hw => hlt w (hw.trans hz))).trans
          (bPsi_mono_alpha (add_le_add_l β₀ hz.le) v)

/-- Top-level exponential formula: for `M ≥ 1` and `γ < ΩN M`, `bPsi M γ M = ΩN M * ω ^ γ`. -/
theorem bPsi_top_eq_mul_opow {M : ℕ} (hM : 1 ≤ M) {γ : O} (hγ : γ < ΩN M) :
    bPsi M γ ⟨M, Nat.lt_succ_self M⟩ = ΩN M * ω ^ γ := by
  have hΩB : ΩB M = ΩN M := by
    cases M with
    | zero => omega
    | succ m => rfl
  have h0 := bPsi_add_eq_mul_opow (M := M) (v := ⟨M, Nat.lt_succ_self M⟩) (β₀ := 0) (y := γ)
    bCl_zero (fun z hz => (hz.trans hγ).trans_le (hΩB ▸ omegaB_le_bPsi M (0 + z) ⟨M, Nat.lt_succ_self M⟩))
  simpa [bPsi_zero_eq_omegaB, hΩB] using h0

/-- Epsilon-number theorem for `bPsi`: if `0 < α` and `∀ β < α, β + ΩN (v + 1) ≤ α`, then
`E (bPsi M α v)`. -/
theorem bPsi_E_of_add_omegaN_le {M : ℕ} {α : O} {v : Fin (M + 1)}
    (hαpos : 0 < α) (hα : ∀ β < α, β + ΩN (v.val + 1) ≤ α) :
    E (bPsi M α v) := by
  set b := bPsi M α v
  have hΩBlt : ΩB v.val < b :=
    bPsi_zero_eq_omegaB M v ▸ bPsi_strictMono_normal hαpos bCl_zero bCl_zero
  have h1lt : (1 : O) < b := (Order.one_le_iff_pos.mpr (omegaB_pos v.val)).trans_lt hΩBlt
  apply le_antisymm _ (Ordinal.right_le_opow b one_lt_omega0)
  have hpow_lt : ∀ x < b, ω ^ x < b := by
    intro x hxb
    by_cases hxΩ : x < ΩB v.val
    · cases hv : v.val with
      | zero =>
        have hx0 : x = 0 := by simpa [ΩB, hv] using hxΩ
        rw [hx0, opow_zero]; exact h1lt
      | succ k =>
        have hxk : x < ΩN (k + 1) := by simpa [ΩB, hv] using hxΩ
        have hpow : ω ^ x < ΩN (k + 1) := omegaN_succ_pow hxk
        exact hpow.trans (by simpa [ΩB, hv] using hΩBlt)
    · push Not at hxΩ
      have hxpos : 0 < x := (omegaB_pos v.val).trans_le hxΩ
      set p := ω ^ Ordinal.log ω x
      have hp_pos : 0 < p := opow_pos _ omega0_pos
      have hp_princ : Ordinal.IsPrincipal (· + ·) p := isPrincipal_add_omega0_opow _
      have hp_le : p ≤ x := Ordinal.opow_log_le_self ω hxpos.ne'
      have hx_lt_pω : x < p * ω := by
        rw [← opow_one (ω : O), ← opow_add]
        exact Ordinal.lt_opow_succ_log_self one_lt_omega0 x
      have hp_ge_ΩB : ΩB v.val ≤ p := by
        rw [isPrincipal_add_eq_opow (omegaB_pos v.val) (omegaB_isPrincipal_add v.val)]
        exact Ordinal.opow_le_opow_right omega0_pos (Ordinal.log_mono_right ω hxΩ)
      have hp_mem : bCl M α v p := by
        obtain ⟨ps, hps, hsum⟩ := exists_princ_decomp x
        cases ps with
        | nil => simp at hsum; exact False.elim (hxpos.ne' hsum.symm)
        | cons q qs =>
          have hq_eq : q = p := by
            have hq_le : q ≤ x := hsum ▸ le_self_add
            have hq_pos := (hps.1 q List.mem_cons_self).1
            have hq_pr := (hps.1 q List.mem_cons_self).2
            apply le_antisymm
            · rw [isPrincipal_add_eq_opow hq_pos hq_pr]
              exact Ordinal.opow_le_opow_right omega0_pos (Ordinal.log_mono_right ω hq_le)
            · by_contra hgt
              push Not at hgt
              have hall : ∀ r ∈ q :: qs, r < p := by
                intro r hr
                rcases List.mem_cons.mp hr with rfl | hqs
                · exact hgt
                · exact ((List.pairwise_cons.mp hps.2).1 r hqs).trans_lt hgt
              exact (princList_sum_lt hp_pos hp_princ hall).not_ge (hsum.symm ▸ hp_le)
          rw [← hq_eq]
          exact bCl_principal_mem (bCl_of_lt_bPsi hxb) hps hsum q List.mem_cons_self
      obtain ⟨u, β₁, hβ₁α, hβ₁v, hβ₁u, hp_eq⟩ := bCl_principal_eq_bPsi hp_mem hp_princ hp_ge_ΩB
      have huv : u = v := by
        apply Fin.ext
        rcases lt_trichotomy u.val v.val with hlt | heq | hgt
        · exact False.elim (((bPsi_lt_omegaN_succ M β₁ u).trans_le
            (omegaN_succ_le_omegaB hlt)).not_ge (hp_eq ▸ hp_ge_ΩB))
        · exact heq
        · have h1 : ΩN (v.val + 1) ≤ p :=
            (omegaN_succ_le_omegaB hgt).trans (hp_eq ▸ omegaB_le_bPsi M β₁ u)
          exact False.elim ((hp_le.trans_lt (hxb.trans (bPsi_lt_omegaN_succ M α v))).not_ge h1)
      subst huv
      have hlt_f : ∀ z ≤ x + 1, z < bPsi M (β₁ + z) u := by
        intro z hz
        rcases eq_or_lt_of_le (zero_le (a := z)) with rfl | hzpos
        · simpa using bPsi_pos M β₁ u
        · have h1le : (1 : O) ≤ z := Order.one_le_iff_pos.mpr hzpos
          have hf1 : p * ω ≤ bPsi M (β₁ + 1) u := by
            have heq1 := bPsi_add_eq_mul_opow (M := M) (v := u) (β₀ := β₁) (y := 1) hβ₁u
              (fun w hw => by
                have hw0 : w = 0 := by simpa using hw
                rw [hw0, add_zero]; exact bPsi_pos M β₁ u)
            rw [heq1, hp_eq, opow_one]
          have h1lt_pω : (1 : O) < p * ω := by
            calc (1 : O) < ω := one_lt_omega0
              _ = 1 * ω := (one_mul _).symm
              _ ≤ p * ω := mul_le_mul_left (Order.one_le_iff_pos.mpr hp_pos) ω
          have hx1 : x + 1 < p * ω := by
            simpa [opow_one] using isPrincipal_add_mul_opow hp_pos hp_princ 1
              (by simpa [opow_one] using hx_lt_pω) (by simpa [opow_one] using h1lt_pω)
          exact (hz.trans_lt hx1).trans_le (hf1.trans (bPsi_mono_alpha (add_le_add_l β₁ h1le) u))
      have hf_eq : bPsi M (β₁ + (x + 1)) u = p * ω ^ (x + 1) := by
        rw [hp_eq]
        exact bPsi_add_eq_mul_opow hβ₁u (fun z hz => hlt_f z hz.le)
      have hx1_lt_b : x + 1 < b := bPsi_isPrincipal_add M α u hxb h1lt
      have hβx1_lt : β₁ + (x + 1) < α :=
        (add_lt_add_l β₁ (hx1_lt_b.trans (bPsi_lt_omegaN_succ M α u))).trans_le (hα β₁ hβ₁α)
      have hβx1_mem : bCl M α u (β₁ + (x + 1)) :=
        bCl_add hβ₁v (bCl_of_lt_bPsi hx1_lt_b)
      have hβx1_self : bCl M (β₁ + (x + 1)) u (β₁ + (x + 1)) :=
        bCl_add (bCl_mono_alpha le_self_add hβ₁u) (bCl_of_lt_bPsi (hlt_f (x + 1) le_rfl))
      have hf_lt_b : bPsi M (β₁ + (x + 1)) u < b :=
        bPsi_strictMono_normal hβx1_lt hβx1_mem hβx1_self
      calc ω ^ x = 1 * ω ^ x := (one_mul _).symm
        _ ≤ p * ω ^ x := mul_le_mul_left (Order.one_le_iff_pos.mpr hp_pos) (ω ^ x)
        _ < p * ω ^ (x + 1) :=
          mul_lt_mul_l hp_pos ((isNormal_opow one_lt_omega0).strictMono (lt_add_one x))
        _ = bPsi M (β₁ + (x + 1)) u := hf_eq.symm
        _ < b := hf_lt_b
  have hlim : Order.IsSuccLimit b :=
    ⟨fun h => (bPsi_pos M α v).not_ge (h (zero_le : (0 : O) ≤ b)),
     fun a ha => ha.2 (lt_add_one a) (bPsi_isPrincipal_add M α v ha.lt h1lt)⟩
  haveI : Nonempty (Set.Iio b) := ⟨⟨0, bPsi_pos M α v⟩⟩
  rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
  exact ciSup_le fun ⟨x, hx⟩ => (hpow_lt x hx).le

/-- Closure of `bCl M α v` under `x ↦ ω ^ x` for all `x < ΩN M` when `M ≥ 1` and
`∀ β < α, β + ΩN M ≤ α`. -/
theorem bCl_opow_of_lt_omegaN {M : ℕ} (hM : 1 ≤ M) {α : O} {v : Fin (M + 1)} {x : O}
    (hαpos : 0 < α) (hα : ∀ β < α, β + ΩN M ≤ α)
    (hx : bCl M α v x) (hxlt : x < ΩN M) :
    bCl M α v (ω ^ x) := by
  by_cases hxΩ : x < ΩB v.val
  · cases hv : v.val with
    | zero =>
      have hx0 : x = 0 := by simpa [ΩB, hv] using hxΩ
      rw [hx0, opow_zero]; exact bCl_one hαpos v
    | succ k =>
      have hxk : x < ΩN (k + 1) := by simpa [ΩB, hv] using hxΩ
      have hpow : ω ^ x < ΩB v.val := by simpa [ΩB, hv] using omegaN_succ_pow hxk
      exact bCl_old hpow
  · push Not at hxΩ
    by_cases hEx : ω ^ x = x
    · rwa [hEx]
    · have hx_lt_pow : x < ω ^ x :=
        lt_of_le_of_ne (Ordinal.right_le_opow x one_lt_omega0) (Ne.symm hEx)
      have hxpos : 0 < x := (omegaB_pos v.val).trans_le hxΩ
      obtain ⟨ps, hps, hsum⟩ := exists_princ_decomp x
      cases ps with
      | nil => simp at hsum; exact False.elim (hxpos.ne' hsum.symm)
      | cons p qs =>
        have hp_pos := (hps.1 p List.mem_cons_self).1
        have hp_princ := (hps.1 p List.mem_cons_self).2
        have hp_mem : bCl M α v p := bCl_principal_mem hx hps hsum p List.mem_cons_self
        have hqs_mem : bCl M α v qs.sum :=
          bCl_list_sum fun q hq => bCl_principal_mem hx hps hsum q (List.mem_cons_of_mem p hq)
        have hp_le_x : p ≤ x := hsum ▸ le_self_add
        have hp_ge_ΩB : ΩB v.val ≤ p := by
          by_contra hgt
          push Not at hgt
          have hall : ∀ r ∈ p :: qs, r < ΩB v.val := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hqs
            · exact hgt
            · exact ((List.pairwise_cons.mp hps.2).1 r hqs).trans_lt hgt
          exact (princList_sum_lt (omegaB_pos v.val) (omegaB_isPrincipal_add v.val) hall).not_ge
            (hsum.symm ▸ hxΩ)
        obtain ⟨u, β₁, hβ₁α, hβ₁v, hβ₁u, hp_eq⟩ := bCl_principal_eq_bPsi hp_mem hp_princ hp_ge_ΩB
        have hu_lt_M : u.val < M := by
          by_contra hge
          push Not at hge
          have huM : u.val = M := le_antisymm (Nat.lt_succ_iff.mp u.isLt) hge
          have hΩBM : ΩB M = ΩN M := by
            cases M with
            | zero => omega
            | succ m => rfl
          have h1 : ΩN M ≤ p := hΩBM ▸ huM ▸ (hp_eq ▸ omegaB_le_bPsi M β₁ u)
          exact (hp_le_x.trans_lt hxlt).not_ge h1
        have hx_lt_pω : x < p * ω := by
          have hqs_lt : ∀ r ∈ qs, r ≤ p := (List.pairwise_cons.mp hps.2).1
          have hlen : (p :: qs).sum ≤ p * ((qs.length + 1 : ℕ) : O) := by
            clear hsum hp_ge_ΩB hp_mem hqs_mem hp_le_x hp_eq hβ₁α hβ₁v hβ₁u hu_lt_M
            induction qs with
            | nil => simp
            | cons q qs ih =>
              simp only [List.sum_cons, List.length_cons, Nat.cast_succ, mul_add_one]
              have hq_le : q ≤ p := hqs_lt q List.mem_cons_self
              have hih := ih
                ⟨fun r hr => hps.1 r (by
                  rcases List.mem_cons.mp hr with rfl | h1
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem p (List.mem_cons_of_mem q h1)),
                 List.pairwise_cons.mpr ⟨fun r hr => hqs_lt r (List.mem_cons_of_mem q hr),
                   (List.pairwise_cons.mp (List.pairwise_cons.mp hps.2).2).2⟩⟩
                (fun r hr => hqs_lt r (List.mem_cons_of_mem q hr))
              calc p + (q + qs.sum) = (p + q) + qs.sum := (add_assoc ..).symm
                _ ≤ (p + p) + qs.sum := add_le_add (add_le_add_l p hq_le) le_rfl
                _ = p + (p + qs.sum) := add_assoc ..
                _ ≤ p + p * ((qs.length + 1 : ℕ) : O) := add_le_add_l p hih
                _ = p * ((qs.length + 1 : ℕ) : O) + p := by
                  have hL : p + p * ((qs.length + 1 : ℕ) : O) = p * (1 + ((qs.length + 1 : ℕ) : O)) := by
                    rw [mul_add, mul_one]
                  have hR : p * ((qs.length + 1 : ℕ) : O) + p = p * (((qs.length + 1 : ℕ) : O) + 1) := by
                    rw [mul_add, mul_one]
                  rw [hL, hR]; congr 1; norm_cast; omega
                _ = p * (qs.length : O) + p + p := by rw [Nat.cast_succ, mul_add_one]
          calc x = (p :: qs).sum := hsum.symm
            _ ≤ p * ((qs.length + 1 : ℕ) : O) := hlen
            _ < p * ω := mul_lt_mul_l hp_pos (Ordinal.natCast_lt_omega0 _)
        have hlt_f : ∀ y < p * ω, ∀ z ≤ y, z < bPsi M (β₁ + z) u := by
          intro y hy z hz
          rcases eq_or_lt_of_le (zero_le (a := z)) with rfl | hzpos
          · simpa using bPsi_pos M β₁ u
          · have h1le : (1 : O) ≤ z := Order.one_le_iff_pos.mpr hzpos
            have hf1 : p * ω ≤ bPsi M (β₁ + 1) u := by
              have heq1 := bPsi_add_eq_mul_opow (M := M) (v := u) (β₀ := β₁) (y := 1) hβ₁u
                (fun w hw => by
                  have hw0 : w = 0 := by simpa using hw
                  rw [hw0, add_zero]; exact bPsi_pos M β₁ u)
              rw [heq1, hp_eq, opow_one]
            exact (hz.trans_lt hy).trans_le (hf1.trans (bPsi_mono_alpha (add_le_add_l β₁ h1le) u))
        have hpow_step : ∀ y < p * ω, bCl M α v y → y < ΩN M →
            bCl M α v (p * ω ^ y) := by
          intro y hy_lt hy_mem hy_Ω
          have heq : bPsi M (β₁ + y) u = p * ω ^ y := by
            rw [hp_eq]
            exact bPsi_add_eq_mul_opow hβ₁u (fun z hz => hlt_f y hy_lt z hz.le)
          rw [← heq]
          have hβy_lt : β₁ + y < α := (add_lt_add_l β₁ hy_Ω).trans_le (hα β₁ hβ₁α)
          have hβy_mem : bCl M α v (β₁ + y) := bCl_add hβ₁v hy_mem
          have hβy_self : bCl M (β₁ + y) u (β₁ + y) :=
            bCl_add (bCl_mono_alpha le_self_add hβ₁u) (bCl_of_lt_bPsi (hlt_f y hy_lt y le_rfl))
          exact bCl_psi hβy_lt hβy_mem hβy_self
        by_cases hEp : E p
        · have hx_eq : x = p + qs.sum := by simpa [List.sum_cons] using hsum.symm
          have hpow_eq : ω ^ x = p * ω ^ qs.sum := by
            rw [hx_eq, opow_add, hEp]
          rw [hpow_eq]
          have hqs_le_x : qs.sum ≤ x := hx_eq ▸ le_add_self
          have hqs_lt_pω : qs.sum < p * ω := hqs_le_x.trans_lt hx_lt_pω
          have hqs_lt_Ω : qs.sum < ΩN M := hqs_le_x.trans_lt hxlt
          exact hpow_step qs.sum hqs_lt_pω hqs_mem hqs_lt_Ω
        · have hlog_lt : Ordinal.log ω p < p :=
            lt_of_le_of_ne (Ordinal.log_le_self ω p) fun h => by
              have : ω ^ p = p := by
                conv_lhs => rw [← h]
                exact (isPrincipal_add_eq_opow hp_pos hp_princ).symm
              exact hEp this
          have hlog_add_x : Ordinal.log ω p + x = x := by
            have hx_eq : x = p + qs.sum := by simpa [List.sum_cons] using hsum.symm
            rw [hx_eq, ← add_assoc, princ_add_absorb hp_princ hlog_lt]
          have hpow_eq : ω ^ x = p * ω ^ x := by
            conv_lhs => rw [← hlog_add_x]
            rw [opow_add, ← isPrincipal_add_eq_opow hp_pos hp_princ]
          rw [hpow_eq]
          exact hpow_step x hx_lt_pω hx hxlt

/-- Floor condition for Buchholz cap `β` in an `N`-cardinal system (`M = N + 1`). -/
def FloorOk (N : ℕ) (β : O) : Prop :=
  0 < β ∧ ∀ δ < β, δ + ΩN (N + 1) ≤ β

/-- Buchholz reflection condition: `β` has room for `ΩN (N + 1) * ω ^ (1 + γ)` above every `δ < β`. -/
def ReflectB (N : ℕ) (β γ : O) : Prop :=
  0 < β ∧ ∀ δ < β, δ + ΩN (N + 1) * ω ^ (1 + γ) ≤ β

theorem ReflectB.floor {N : ℕ} {β γ : O} (h : ReflectB N β γ) : FloorOk N β := by
  refine ⟨h.1, fun δ hδ => ?_⟩
  have h1 : ΩN (N + 1) ≤ ΩN (N + 1) * ω ^ (1 + γ) := by
    simpa [mul_one] using mul_le_mul_right (one_le_omega0_opow (1 + γ)) (ΩN (N + 1))
  exact (add_le_add_l δ h1).trans (h.2 δ hδ)

theorem ReflectB.down {N : ℕ} {β γ₁ γ₂ : O} (h : ReflectB N β γ₂) (hle : γ₁ ≤ γ₂) :
    ReflectB N β γ₁ :=
  ⟨h.1, fun δ hδ =>
    (add_le_add_l δ (mul_le_mul_right ((isNormal_opow one_lt_omega0).monotone (add_le_add_l 1 hle)) _)).trans
      (h.2 δ hδ)⟩

theorem FloorOk.e {N r : ℕ} (hr : r < N + 1) {β : O} (h : FloorOk N β) :
    E (bPsi (N + 1) β ⟨r, Nat.lt_succ_of_lt hr⟩) := by
  refine bPsi_E_of_add_omegaN_le h.1 fun δ hδ => ?_
  have hle : ΩN (r + 1) ≤ ΩN (N + 1) := omegaN_strictMono.monotone (by omega)
  exact (add_le_add_l δ hle).trans (h.2 δ hδ)

theorem ReflectB.e {N r : ℕ} (hr : r < N + 1) {β γ : O} (h : ReflectB N β γ) :
    E (bPsi (N + 1) β ⟨r, Nat.lt_succ_of_lt hr⟩) :=
  h.floor.e hr

theorem FloorOk.opow_mem {N r : ℕ} (hr : r < N + 1) {β x : O} (h : FloorOk N β)
    (hx : bCl (N + 1) β ⟨r, Nat.lt_succ_of_lt hr⟩ x) (hxlt : x < ΩN (N + 1)) :
    bCl (N + 1) β ⟨r, Nat.lt_succ_of_lt hr⟩ (ω ^ x) :=
  bCl_opow_of_lt_omegaN (Nat.succ_le_succ (Nat.zero_le N)) h.1 h.2 hx hxlt

theorem FloorOk.add_omegaN (N : ℕ) (β₀ : O) : FloorOk N (β₀ + ΩN (N + 1)) := by
  have hpos : 0 < ΩN (N + 1) := omegaN_pos (N + 1)
  have hprinc : Ordinal.IsPrincipal (· + ·) (ΩN (N + 1)) := by
    rw [← omegaN_succ_E N]; exact Ordinal.isPrincipal_add_omega0_opow _
  refine ⟨hpos.trans_le le_add_self, fun δ hδ => ?_⟩
  by_cases h : δ < β₀
  · exact add_le_add h.le le_rfl
  · push Not at h
    set η := δ - β₀
    have hδη : β₀ + η = δ := Ordinal.add_sub_cancel_of_le h
    have hηlt : η < ΩN (N + 1) := by
      rw [← add_lt_add_iff_left β₀, hδη]; exact hδ
    rw [← hδη, add_assoc, princ_add_absorb hprinc hηlt]

theorem ReflectB.add_mul_opow (N : ℕ) (β₀ γ : O) :
    ReflectB N (β₀ + ΩN (N + 1) * ω ^ (1 + γ)) γ := by
  have hpos : 0 < ΩN (N + 1) * ω ^ (1 + γ) :=
    mul_pos (omegaN_pos (N + 1)) (opow_pos _ omega0_pos)
  have hprinc : Ordinal.IsPrincipal (· + ·) (ΩN (N + 1) * ω ^ (1 + γ)) :=
    isPrincipal_add_mul_opow (omegaN_pos (N + 1))
      (by rw [← omegaN_succ_E N]; exact Ordinal.isPrincipal_add_omega0_opow _) (1 + γ)
  refine ⟨hpos.trans_le le_add_self, fun δ hδ => ?_⟩
  by_cases h : δ < β₀
  · exact add_le_add h.le le_rfl
  · push Not at h
    set η := δ - β₀
    have hδη : β₀ + η = δ := Ordinal.add_sub_cancel_of_le h
    have hηlt : η < ΩN (N + 1) * ω ^ (1 + γ) := by
      rw [← add_lt_add_iff_left β₀, hδη]; exact hδ
    rw [← hδη, add_assoc, princ_add_absorb hprinc hηlt]

theorem ReflectB.add_omegaN_lt {N : ℕ} {β γ δ : O} (h : ReflectB N β γ) (hδ : δ < β) :
    δ + ΩN (N + 1) < β := by
  have h0lt : (0 : O) < 1 + γ := zero_lt_one.trans_le le_self_add
  have h1 : (1 : O) < ω ^ (1 + γ) := by
    have := (isNormal_opow one_lt_omega0).strictMono h0lt
    rwa [opow_zero] at this
  have hlt : ΩN (N + 1) < ΩN (N + 1) * ω ^ (1 + γ) := by
    simpa [mul_one] using mul_lt_mul_l (omegaN_pos (N + 1)) h1
  exact (add_lt_add_l δ hlt).trans_le (h.2 δ hδ)

theorem ReflectB.add_one_lt {N : ℕ} {β γ δ : O} (h : ReflectB N β γ) (hδ : δ < β) :
    δ + 1 < β := by
  have h1 : (1 : O) < ΩN (N + 1) := one_lt_omega0.trans (omega0_lt_omegaN_succ N)
  exact (add_lt_add_l δ h1).trans (h.add_omegaN_lt hδ)

/-- Witness lemma: any `a < bPsi (N + 1) β r` lying in `bCl (N + 1) (α m) m` for all `m < r`
is already bounded by `bPsi (N + 1) δ_a r` for some normal `δ_a < β` in all lower hulls. -/
theorem exists_lt_bPsi_of_lt {N r : ℕ} (hr : r < N + 1) {α : ℕ → O} {β γ a : O}
    (hαpos : ∀ m < r, 0 < α m)
    (hR : ReflectB N β γ)
    (ha : a < bPsi (N + 1) β ⟨r, Nat.lt_succ_of_lt hr⟩)
    (haH : ∀ m (hm : m < r), bCl (N + 1) (α m) ⟨m, by omega⟩ a) :
    ∃ δ < β,
      a < bPsi (N + 1) δ ⟨r, Nat.lt_succ_of_lt hr⟩ ∧
      bCl (N + 1) δ ⟨r, Nat.lt_succ_of_lt hr⟩ δ ∧
      ∀ m (hm : m < r), bCl (N + 1) (α m) ⟨m, by omega⟩ δ := by
  let rv : Fin (N + 2) := ⟨r, Nat.lt_succ_of_lt hr⟩
  obtain ⟨ps, hps, hsum⟩ := exists_princ_decomp a
  have hlist : ∀ l : List O,
      (∀ p ∈ l, p ∈ ps) →
      ∃ δ < β,
        (∀ p ∈ l, bCl (N + 1) δ rv p) ∧
        bCl (N + 1) δ rv δ ∧
        ∀ m (hm : m < r), bCl (N + 1) (α m) ⟨m, by omega⟩ δ := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨0, hR.1, (fun _ h => nomatch h), bCl_zero, (fun _ _ => bCl_zero)⟩
    | cons p l ih =>
      intro hl
      obtain ⟨δ₁, hδ₁β, hδ₁l, hδ₁self, hδ₁m⟩ :=
        ih fun q hq => hl q (List.mem_cons_of_mem p hq)
      have hp_in : p ∈ ps := hl p List.mem_cons_self
      by_cases hpΩ : p < ΩB r
      · refine ⟨δ₁, hδ₁β, fun q hq => ?_, hδ₁self, hδ₁m⟩
        rcases List.mem_cons.mp hq with rfl | hql
        · exact bCl_old hpΩ
        · exact hδ₁l q hql
      · push Not at hpΩ
        have hp_mem : bCl (N + 1) β rv p :=
          bCl_principal_mem (bCl_of_lt_bPsi ha) hps hsum p hp_in
        obtain ⟨u, η, hηβ, _, hηu, hp_eq⟩ :=
          bCl_principal_eq_bPsi hp_mem (hps.1 p hp_in).2 hpΩ
        have huv : u = rv := by
          apply Fin.ext
          rcases lt_trichotomy u.val r with hlt | heq | hgt
          · exact False.elim (((bPsi_lt_omegaN_succ (N + 1) η u).trans_le
              (omegaN_succ_le_omegaB hlt)).not_ge (hp_eq ▸ hpΩ))
          · exact heq
          · have h1 : ΩN (r + 1) ≤ p :=
              (omegaN_succ_le_omegaB hgt).trans (hp_eq ▸ omegaB_le_bPsi (N + 1) η u)
            have h2 : p < ΩN (r + 1) :=
              (mem_le_list_sum hp_in).trans_lt (hsum.symm ▸ ha.trans (bPsi_lt_omegaN_succ (N + 1) β rv))
            exact False.elim (h2.not_ge h1)
        subst huv
        have hηm : ∀ m (hm : m < r), bCl (N + 1) (α m) ⟨m, by omega⟩ η := by
          intro m hm
          have hpm : bCl (N + 1) (α m) ⟨m, by omega⟩ p :=
            bCl_principal_mem (haH m hm) hps hsum p hp_in
          rw [hp_eq] at hpm
          exact (bPsi_mem_bCl_imp (Fin.le_iff_val_le_val.mpr hm.le) hηu hpm).2
        set δ := max δ₁ (η + 1)
        have hδβ : δ < β := max_lt hδ₁β (hR.add_one_lt hηβ)
        have hδpos : 0 < δ := (zero_lt_one.trans_le le_add_self).trans_le (le_max_right ..)
        refine ⟨δ, hδβ, fun q hq => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hql
          · rw [hp_eq]
            have hηlt : η < δ := (lt_add_one η).trans_le (le_max_right ..)
            exact bCl_psi hηlt (bCl_mono_alpha hηlt.le hηu) hηu
          · exact bCl_mono_alpha (le_max_left ..) (hδ₁l q hql)
        · rcases le_total δ₁ (η + 1) with hle | hle
          · rw [show δ = η + 1 from max_eq_right hle]
            exact bCl_add (bCl_mono_alpha (lt_add_one η).le hηu) (bCl_one (zero_lt_one.trans_le le_add_self) rv)
          · rw [show δ = δ₁ from max_eq_left hle]
            exact hδ₁self
        · intro m hm
          rcases le_total δ₁ (η + 1) with hle | hle
          · rw [show δ = η + 1 from max_eq_right hle]
            exact bCl_add (hηm m hm) (bCl_one (hαpos m hm) ⟨m, by omega⟩)
          · rw [show δ = δ₁ from max_eq_left hle]
            exact hδ₁m m hm
  obtain ⟨δ, hδβ, hδps, hδself, hδm⟩ := hlist ps (fun _ h => h)
  have ha_mem : bCl (N + 1) δ rv a := hsum ▸ bCl_list_sum hδps
  have ha_lt_δ : a < bPsi (N + 1) δ rv :=
    bCl_inter_lt_eq ha_mem (ha.trans (bPsi_lt_omegaN_succ (N + 1) β rv))
  exact ⟨δ, hδβ, ha_lt_δ, hδself, hδm⟩

end BuchholzArithmetic


/-! ### Section 2: Scope-Indexed `InTree` Bounds, `HullBelow`, `ValidA`, `weaken`, and `ReadyOk` -/

section TreeBounds

theorem bCl_mul_omega0_opow_of_floorOk {N : ℕ} {η γ : O} {v : Fin (N + 2)}
    (hF : FloorOk N η) (hγlt : γ < ΩN (N + 1)) (hγmem : bCl (N + 1) η v γ) :
    bCl (N + 1) η v (ΩN (N + 1) * ω ^ (1 + γ)) := by
  have h1γ_lt : 1 + γ < ΩN (N + 1) :=
    E_isPrincipal_add (omegaN_succ_E N) (one_lt_of_E (omegaN_succ_E N)) hγlt
  have h1γ_lt_η : 1 + γ < η := h1γ_lt.trans_le (by simpa using hF.2 0 hF.1)
  have h1γ_mem : bCl (N + 1) η v (1 + γ) := bCl_add (bCl_one hF.1 v) hγmem
  have h1γ_self : bCl (N + 1) (1 + γ) ⟨N + 1, by omega⟩ (1 + γ) :=
    bCl_old (by simpa [ΩB] using h1γ_lt)
  have heq : bPsi (N + 1) (1 + γ) ⟨N + 1, by omega⟩ = ΩN (N + 1) * ω ^ (1 + γ) :=
    bPsi_top_eq_mul_opow (Nat.succ_le_succ (Nat.zero_le N)) h1γ_lt
  rw [← heq]
  exact bCl_psi h1γ_lt_η h1γ_mem h1γ_self

theorem sig_len (r : ℕ) : (sig r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [sig, extend, ih]

theorem sig_get : ∀ (r : ℕ) (j : Fin (sig r).length), (sig r).get j = Tree (sig j.val)
  | 0, j => Fin.elim0 j
  | r + 1, j => by
    by_cases h : j.val < (sig r).length
    · have hj : j = oldSlot ⟨j.val, h⟩ := Fin.ext rfl
      rw [hj]
      change (extend (sig r)).get (oldSlot ⟨j.val, h⟩) = _
      rw [oldSlot_get]
      exact sig_get r ⟨j.val, h⟩
    · have hj : j = newSlot (sig r) := eq_newSlot_of_not_old j h
      rw [hj]
      change (extend (sig r)).get (newSlot (sig r)) = Tree (sig (newSlot (sig r)).val)
      rw [newSlot_get]
      have hlen : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
      rw [hlen]

/-- Intersection of all Buchholz hulls `bCl (N + 1) (α m) m` for `m < r` below `ΩN (N + 1)`. -/
def HullBelow (N r : ℕ) (α : ℕ → O) : Set O :=
  {u : O | u < ΩN (N + 1) ∧ ∀ m, m < r → ∀ (hmN : m < N + 2), bCl (N + 1) (α m) ⟨m, hmN⟩ u}

theorem hullBelow_mono {N r : ℕ} {α₁ α₂ : ℕ → O} (hα : ∀ m < r, α₁ m ≤ α₂ m) :
    HullBelow N r α₁ ⊆ HullBelow N r α₂ :=
  fun _ hu => ⟨hu.1, fun m hm hmN => bCl_mono_alpha (hα m hm) (hu.2 m hm hmN)⟩

theorem hullBelow_antitone {N r₁ r₂ : ℕ} {α : ℕ → O} (hr : r₁ ≤ r₂) :
    HullBelow N r₂ α ⊆ HullBelow N r₁ α :=
  fun _ hu => ⟨hu.1, fun m hm hmN => hu.2 m (hm.trans_le hr) hmN⟩

theorem hullBelow_congr {N r : ℕ} {α₁ α₂ : ℕ → O} (hα : ∀ m < r, α₁ m = α₂ m) :
    HullBelow N r α₁ = HullBelow N r α₂ := by
  ext u
  constructor
  · intro hu; exact ⟨hu.1, fun m hm hmN => by rw [← hα m hm]; exact hu.2 m hm hmN⟩
  · intro hu; exact ⟨hu.1, fun m hm hmN => by rw [hα m hm]; exact hu.2 m hm hmN⟩

theorem hullBelow_zero {N : ℕ} {α : ℕ → O} {u : O} (hu : u < ΩN (N + 1)) :
    u ∈ HullBelow N 0 α :=
  ⟨hu, fun _ hm => False.elim (Nat.not_lt_zero _ hm)⟩

theorem hullBelow_zero_mem (N r : ℕ) (α : ℕ → O) : (0 : O) ∈ HullBelow N r α :=
  ⟨omegaN_pos (N + 1), fun _ _ _ => bCl_zero⟩

theorem hullBelow_one {N r : ℕ} {α : ℕ → O} (hpos : ∀ m < r, 0 < α m) :
    (1 : O) ∈ HullBelow N r α :=
  ⟨one_lt_of_E (omegaN_succ_E N), fun m hm hmN => bCl_one (hpos m hm) ⟨m, hmN⟩⟩

theorem hullBelow_baseN {N r k : ℕ} (hk : k ≤ N) {α : ℕ → O} (hpos : ∀ m < r, 0 < α m) :
    baseN k ∈ HullBelow N r α :=
  ⟨(baseN_mono hk).trans_lt (baseN_lt_omegaN_succ N),
   fun m hm hmN => bCl_baseN (hpos m hm) ⟨m, hmN⟩ (by omega)⟩

theorem hullBelow_add {N r : ℕ} {α : ℕ → O} {x y : O}
    (hx : x ∈ HullBelow N r α) (hy : y ∈ HullBelow N r α) :
    x + y ∈ HullBelow N r α :=
  ⟨omegaN_succ_add hx.1 hy.1, fun m hm hmN => bCl_add (hx.2 m hm hmN) (hy.2 m hm hmN)⟩

theorem hullBelow_exp {N r : ℕ} (hr : r ≤ N + 1) {α : ℕ → O}
    (hF : ∀ m < r, FloorOk N (α m)) {x : O} (hx : x ∈ HullBelow N r α) :
    ω ^ x ∈ HullBelow N r α :=
  ⟨omegaN_succ_pow hx.1, fun m hm hmN =>
    (hF m hm).opow_mem (by omega) (hx.2 m hm hmN) hx.1⟩

theorem hullBelow_natCast {N r : ℕ} {α : ℕ → O} (hpos : ∀ m < r, 0 < α m) (n : ℕ) :
    (n : O) ∈ HullBelow N r α :=
  ⟨(Ordinal.natCast_lt_omega0 n).trans (omega0_lt_omegaN_succ N),
   fun m hm hmN => bCl_natCast (hpos m hm) ⟨m, hmN⟩ n⟩

theorem hullBelow_mul_nat {N r : ℕ} {α : ℕ → O} {x : O}
    (hx : x ∈ HullBelow N r α) (n : ℕ) :
    x * (n : O) ∈ HullBelow N r α := by
  have hlt : x * (n : O) < ΩN (N + 1) := by
    induction n with
    | zero => simpa using omegaN_pos (N + 1)
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one]
      exact omegaN_succ_add ih hx.1
  exact ⟨hlt, fun m hm hmN => bCl_mul_nat (hx.2 m hm hmN) n⟩

theorem hullBelow_succ_of_lt {N r : ℕ} (hr : r < N + 1) {α : ℕ → O} {x : O}
    (hx : x ∈ HullBelow N r α) (hlt : x < bPsi (N + 1) (α r) ⟨r, Nat.lt_succ_of_lt hr⟩) :
    x ∈ HullBelow N (r + 1) α := by
  refine ⟨hx.1, fun m hm hmN => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt' | rfl
  · exact hx.2 m hlt' hmN
  · exact bCl_of_lt_bPsi hlt

/-- Admissibility of a Buchholz cap vector `α : ℕ → O` up to level `r ≤ N + 1`. -/
def ValidA (N r : ℕ) (α : ℕ → O) : Prop :=
  ∀ k, k < r → ∀ (hkN : k < N + 2),
    FloorOk N (α k) ∧
    bCl (N + 1) (α k) ⟨k, hkN⟩ (α k) ∧
    ∀ m, m < k → ∀ (hmN : m < N + 2),
      α k < α m ∧ bCl (N + 1) (α m) ⟨m, hmN⟩ (α k)

theorem ValidA.floor {N r : ℕ} (hr : r ≤ N + 1) {α : ℕ → O} (hV : ValidA N r α) :
    ∀ k < r, FloorOk N (α k) :=
  fun k hk => (hV k hk (by omega)).1

theorem ValidA.pos {N r : ℕ} (hr : r ≤ N + 1) {α : ℕ → O} (hV : ValidA N r α) :
    ∀ k < r, 0 < α k :=
  fun k hk => (hV.floor hr k hk).1

theorem ValidA.baseN_lt_bPsi {N r : ℕ} (hr : r ≤ N + 1) {α : ℕ → O} (hV : ValidA N r α)
    {k : ℕ} (hk : k < r) :
    baseN k < bPsi (N + 1) (α k) ⟨k, by omega⟩ := by
  have hF := hV.floor hr k hk
  have hE := hF.e (r := k) (by omega)
  cases k with
  | zero => exact ep hE
  | succ k' =>
    have h0lt : (0 : O) < α (k' + 1) := hF.1
    have hzero : bPsi (N + 1) 0 ⟨k' + 1, by omega⟩ = ΩB (k' + 1) := bPsi_zero_eq_omegaB ..
    have hlt := bPsi_strictMono_normal h0lt
      (bCl_zero (M := N + 1) (α := α (k' + 1)) (v := ⟨k' + 1, by omega⟩))
      (bCl_zero (M := N + 1) (α := 0) (v := ⟨k' + 1, by omega⟩))
    simpa [baseN, ΩB, hzero] using hlt

theorem ValidA.anti {N r : ℕ} (hr : r ≤ N + 1) {α : ℕ → O} (hV : ValidA N r α)
    {m k : ℕ} (hmk : m ≤ k) (hk : k < r) : α k ≤ α m := by
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · exact le_rfl
  · exact ((hV k hk (by omega)).2.2 m hlt (by omega)).1.le

theorem validA_mono_r {N r₁ r₂ : ℕ} {α : ℕ → O} (hr : r₁ ≤ r₂) (hV : ValidA N r₂ α) :
    ValidA N r₁ α :=
  fun k hk hkN => hV k (hk.trans_le hr) hkN

theorem validA_update_top {N r : ℕ} {α : ℕ → O} {c : O} (hr : r < N + 1)
    (hV : ValidA N r α) (hcF : FloorOk N c)
    (hcSelf : bCl (N + 1) c ⟨r, Nat.lt_succ_of_lt hr⟩ c)
    (hcLow : ∀ m, m < r → ∀ (hmN : m < N + 2), c < α m ∧ bCl (N + 1) (α m) ⟨m, hmN⟩ c) :
    ValidA N (r + 1) (Function.update α r c) := by
  intro k hk hkN
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · have hne : k ≠ r := Nat.ne_of_lt hlt
    rw [Function.update_of_ne hne]
    refine ⟨(hV k hlt hkN).1, (hV k hlt hkN).2.1, fun m hm hmN => ?_⟩
    rw [Function.update_of_ne (Nat.ne_of_lt (hm.trans hlt))]
    exact (hV k hlt hkN).2.2 m hm hmN
  · rw [Function.update_self]
    refine ⟨hcF, hcSelf, fun m hm hmN => ?_⟩
    rw [Function.update_of_ne (Nat.ne_of_lt hm)]
    exact hcLow m hm hmN

/-- Lift an updated lower cap vector `α''` by preserving `α' r` at index `r` (requires `α' r < α'' m`
for `m < r`, which follows automatically from `α' m ≤ α'' m` and `α' r < α' m`). -/
theorem validA_keep_top {N r : ℕ} (hr : r < N + 1) {α' α'' : ℕ → O}
    (hα' : ∀ m < r, α' m ≤ α'' m)
    (hV' : ValidA N (r + 1) α')
    (hV'' : ValidA N r α'') :
    let α2 := Function.update α'' r (α' r)
    (∀ m < r, α2 m = α'' m) ∧
    (∀ m < r + 1, α' m ≤ α2 m) ∧
    ValidA N (r + 1) α2 ∧
    α2 r = α' r := by
  have hVr := hV' r (Nat.lt_succ_self r) (Nat.lt_succ_of_lt hr)
  refine ⟨?_, ?_, validA_update_top hr hV'' hVr.1 hVr.2.1 (fun m hm hmN =>
    ⟨(hVr.2.2 m hm hmN).1.trans_le (hα' m hm),
     bCl_mono_alpha (hα' m hm) (hVr.2.2 m hm hmN).2⟩), Function.update_self r (α' r) α''⟩
  · intro m hm; exact Function.update_of_ne (Nat.ne_of_lt hm) (α' r) α''
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]; exact hα' m hlt
    · rw [Function.update_self]

/-- Bump `α` at index `r` above any `a < bPsi (N + 1) β r` while staying strictly below `β`. -/
theorem validA_bump {N r : ℕ} (hr : r < N + 1) {α : ℕ → O} {β γ a : O}
    (hV : ValidA N (r + 1) α)
    (hαβ : α r < β) (hβm : ∀ m < r, β < α m)
    (hR : ReflectB N β γ)
    (haB : a < bPsi (N + 1) β ⟨r, Nat.lt_succ_of_lt hr⟩)
    (haH : a ∈ HullBelow N r α) :
    ∃ c : O,
      let α2 := Function.update α r c
      (∀ m < r + 1, α m ≤ α2 m) ∧
      ValidA N (r + 1) α2 ∧
      α2 r < β ∧
      a < bPsi (N + 1) (α2 r) ⟨r, Nat.lt_succ_of_lt hr⟩ := by
  have hVr := hV r (Nat.lt_succ_self r) (Nat.lt_succ_of_lt hr)
  have hαpos : ∀ m < r, 0 < α m := fun m hm => (hV m (Nat.lt_succ_of_lt hm) (by omega)).1.1
  obtain ⟨δ, hδβ, haδ, hδself, hδm⟩ :=
    exists_lt_bPsi_of_lt hr hαpos hR haB (fun m hm => haH.2 m hm (by omega))
  set d := δ + ΩN (N + 1)
  have hdβ : d < β := hR.add_omegaN_lt hδβ
  have hdF : FloorOk N d := FloorOk.add_omegaN N δ
  have hΩ_self : bCl (N + 1) d ⟨r, Nat.lt_succ_of_lt hr⟩ (ΩN (N + 1)) :=
    bCl_baseN hdF.1 ⟨r, Nat.lt_succ_of_lt hr⟩ (le_refl (N + 1))
  have hdSelf : bCl (N + 1) d ⟨r, Nat.lt_succ_of_lt hr⟩ d :=
    bCl_add (bCl_mono_alpha le_self_add hδself) hΩ_self
  have hdLow : ∀ m, m < r → ∀ (hmN : m < N + 2), d < α m ∧ bCl (N + 1) (α m) ⟨m, hmN⟩ d :=
    fun m hm hmN =>
      ⟨hdβ.trans (hβm m hm),
       bCl_add (hδm m hm) (bCl_baseN (hαpos m hm) ⟨m, hmN⟩ (le_refl (N + 1)))⟩
  set c := max (α r) d
  have hcβ : c < β := max_lt hαβ hdβ
  have hcF : FloorOk N c := by
    rcases le_total (α r) d with hle | hle
    · rw [show c = d from max_eq_right hle]; exact hdF
    · rw [show c = α r from max_eq_left hle]; exact hVr.1
  have hcSelf : bCl (N + 1) c ⟨r, Nat.lt_succ_of_lt hr⟩ c := by
    rcases le_total (α r) d with hle | hle
    · rw [show c = d from max_eq_right hle]; exact hdSelf
    · rw [show c = α r from max_eq_left hle]; exact hVr.2.1
  have hcLow : ∀ m (hm : m < r) (hmN : m < N + 2), c < α m ∧ bCl (N + 1) (α m) ⟨m, hmN⟩ c := by
    intro m hm hmN
    rcases le_total (α r) d with hle | hle
    · rw [show c = d from max_eq_right hle]; exact hdLow m hm hmN
    · rw [show c = α r from max_eq_left hle]; exact hVr.2.2 m hm hmN
  refine ⟨c, ?_, validA_update_top hr (validA_mono_r (Nat.le_succ r) hV) hcF hcSelf hcLow, ?_, ?_⟩
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
    · rw [Function.update_self]; exact le_max_left ..
  · rw [Function.update_self]; exact hcβ
  · rw [Function.update_self]
    exact haδ.trans_le (bPsi_mono_alpha (le_self_add.trans (le_max_right ..)) _)

/-- Structural step for `InTree` at a fixed scope depth `r`. -/
def InTreeAux (N r : ℕ)
    (sub : ∀ j < r, (ℕ → O) → O → Tree (sig j) → Prop)
    (α : ℕ → O) (a : O) : Tree (sig r) → Prop
  | .z => True
  | .s t => ∃ b ∈ HullBelow N r α, b < a ∧ InTreeAux N r sub α b t
  | .lim f => ∀ n, InTreeAux N r sub α a (f n)
  | .ask j f =>
      ∀ (α' : ℕ → O), (∀ m < r, α m ≤ α' m) → ValidA N r α' →
        ∀ (x : Tree (sig j.val)),
          (∃ (hjN : j.val < N + 2) (b : O),
            b < bPsi (N + 1) (α' j.val) ⟨j.val, hjN⟩ ∧
            sub j.val (Nat.lt_of_lt_of_eq j.isLt (sig_len r)) α' b x) →
          InTreeAux N r sub α' a (f (cast (sig_get r j).symm x))

/-- Scope-indexed ordinal bound on `Tree (sig r)` with Kripke-monotone Buchholz cap vector `α`. -/
def InTree (N : ℕ) (r : ℕ) : (ℕ → O) → O → Tree (sig r) → Prop :=
  InTreeAux N r (fun j _ => InTree N j)
termination_by r

theorem inTree_z (N r : ℕ) (α : ℕ → O) (a : O) : InTree N r α a .z := by
  rw [InTree]; trivial

theorem inTree_s_iff {N r : ℕ} {α : ℕ → O} {a : O} {t : Tree (sig r)} :
    InTree N r α a (.s t) ↔ ∃ b ∈ HullBelow N r α, b < a ∧ InTree N r α b t := by
  rw [InTree]; rfl

theorem inTree_lim_iff {N r : ℕ} {α : ℕ → O} {a : O} {f : ℕ → Tree (sig r)} :
    InTree N r α a (.lim f) ↔ ∀ n, InTree N r α a (f n) := by
  rw [InTree]; rfl

theorem inTree_ask_iff {N r : ℕ} {α : ℕ → O} {a : O}
    {j : Fin (sig r).length} {f : (sig r).get j → Tree (sig r)} :
    InTree N r α a (.ask j f) ↔
      ∀ (α' : ℕ → O), (∀ m < r, α m ≤ α' m) → ValidA N r α' →
        ∀ (x : Tree (sig j.val)),
          (∃ (hjN : j.val < N + 2) (b : O),
            b < bPsi (N + 1) (α' j.val) ⟨j.val, hjN⟩ ∧ InTree N j.val α' b x) →
          InTree N r α' a (f (cast (sig_get r j).symm x)) := by
  rw [InTree]; rfl

theorem InTree.mono_ord {N r : ℕ} {α : ℕ → O} {a₁ a₂ : O} {t : Tree (sig r)}
    (ha : a₁ ≤ a₂) (ht : InTree N r α a₁ t) : InTree N r α a₂ t := by
  induction t generalizing a₁ a₂ α with
  | z => exact inTree_z N r α a₂
  | s t ih =>
    rw [inTree_s_iff] at ht ⊢
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hbH, hba.trans_le ha, hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht ⊢
    exact fun n => ih n ha (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht ⊢
    intro α' hα' hV x hx
    exact ih _ ha (ht α' hα' hV x hx)

theorem InTree.mono_A {N r : ℕ} {α₁ α₂ : ℕ → O} {a : O} {t : Tree (sig r)}
    (hα : ∀ m < r, α₁ m ≤ α₂ m) (ht : InTree N r α₁ a t) : InTree N r α₂ a t := by
  induction t generalizing α₁ α₂ a with
  | z => exact inTree_z N r α₂ a
  | s t ih =>
    rw [inTree_s_iff] at ht ⊢
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hullBelow_mono hα hbH, hba, ih hα hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht ⊢
    exact fun n => ih n hα (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht ⊢
    intro α' hα' hV x hx
    exact ht α' (fun m hm => (hα m hm).trans (hα' m hm)) hV x hx

theorem InTree.congr_A {N r : ℕ} {α₁ α₂ : ℕ → O} {a : O} {t : Tree (sig r)}
    (hα : ∀ m < r, α₁ m = α₂ m) : InTree N r α₁ a t ↔ InTree N r α₂ a t :=
  ⟨InTree.mono_A fun m hm => (hα m hm).le, InTree.mono_A fun m hm => (hα m hm).ge⟩

theorem height_le_of_inTree {N : ℕ} {α : ℕ → O} {a : O} {t : Tree (sig 0)}
    (ht : InTree N 0 α a t) : DotConeCompactRank.height t ≤ a := by
  induction t generalizing a with
  | z => simp [DotConeCompactRank.height]
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b, _, hba, hbt⟩ := ht
    change DotConeCompactRank.height t + 1 ≤ a
    exact Order.succ_le_of_lt ((ih hbt).trans_lt hba)
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change (⨆ n, DotConeCompactRank.height (f (n + 1))) ≤ a
    exact Ordinal.iSup_le fun n => ih (n + 1) (ht (n + 1))
  | ask j _ => exact Fin.elim0 j

theorem InTree.cast_r {N r₁ r₂ : ℕ} {α : ℕ → O} {b : O} (h : r₁ = r₂)
    {x : Tree (sig r₁)} (hx : InTree N r₁ α b x) :
    InTree N r₂ α b (cast (by rw [h]) x) := by
  subst h; exact hx

theorem InTree.weaken {N r : ℕ} (hr : r < N + 1) {α : ℕ → O} {a : O} {t : Tree (sig r)}
    (ha : a ≤ bPsi (N + 1) (α r) ⟨r, Nat.lt_succ_of_lt hr⟩) (ht : InTree N r α a t) :
    InTree N (r + 1) α a (DotConeOwnerComposition.weaken t) := by
  induction t generalizing α a with
  | z => exact inTree_z N (r + 1) α a
  | s t ih =>
    rw [inTree_s_iff] at ht
    change InTree N (r + 1) α a (.s (DotConeOwnerComposition.weaken t))
    rw [inTree_s_iff]
    obtain ⟨b, hbH, hba, hbt⟩ := ht
    exact ⟨b, hullBelow_succ_of_lt hr hbH (hba.trans_le ha), hba, ih (hba.le.trans ha) hbt⟩
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N (r + 1) α a (.lim fun n => DotConeOwnerComposition.weaken (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n ha (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N (r + 1) α a (.ask (oldSlot j) fun y =>
      DotConeOwnerComposition.weaken (f (cast (oldSlot_get j) y)))
    rw [inTree_ask_iff]
    intro α' hα' hV x hx
    have hα'r : ∀ m < r, α m ≤ α' m := fun m hm => hα' m (Nat.lt_succ_of_lt hm)
    have ha' : a ≤ bPsi (N + 1) (α' r) ⟨r, Nat.lt_succ_of_lt hr⟩ :=
      ha.trans (bPsi_mono_alpha (hα' r (Nat.lt_succ_self r)) _)
    have hfx : InTree N r α' a (f (cast (sig_get r j).symm x)) :=
      ht α' hα'r (validA_mono_r (Nat.le_succ r) hV) x hx
    have hres := ih _ ha' hfx
    have hcast :
        cast (oldSlot_get j) (cast (sig_get (r + 1) (oldSlot j)).symm x) =
        cast (sig_get r j).symm x :=
      cast_cast _ _ x
    exact hcast.symm ▸ hres

/-- Reply-lifting invariant for `Ready G` over `sig r` (`r ≤ N + 1`). -/
def ReadyOk (N r : ℕ) {G : Config (sig r)} (R : Ready G) : Prop :=
  ∀ (α : ℕ → O) (j : Fin (sig r).length) (hjN : j.val < N + 2)
    (x : Tree (sig j.val)) (b : O),
    ValidA N r α →
    b < bPsi (N + 1) (α j.val) ⟨j.val, hjN⟩ →
    InTree N j.val α b x →
    InTree N r α b (R.liftReply j (cast (sig_get r j).symm x))

theorem readyOk_R0 (N : ℕ) : ReadyOk N 0 R0 :=
  fun _ j => Fin.elim0 j

theorem ReadyOk.push {N r : ℕ} (hr : r < N + 1) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    ReadyOk N (r + 1) (R.push o ho) := by
  intro α i hiN x b hV hb hx
  by_cases hi : i.val < (sig r).length
  · have hir : i.val < r := Nat.lt_of_lt_of_eq hi (sig_len r)
    have hbΩ : b < ΩN (i.val + 1) := hb.trans (bPsi_lt_omegaN_succ (N + 1) (α i.val) ⟨i.val, hiN⟩)
    have hbBr : b ≤ bPsi (N + 1) (α r) ⟨r, Nat.lt_succ_of_lt hr⟩ :=
      ((hbΩ.trans_le (omegaN_succ_le_baseN hir)).trans
        (hV.baseN_lt_bPsi (Nat.succ_le_of_lt hr) (Nat.lt_succ_self r))).le
    have hsub := hR α ⟨i.val, hi⟩ hiN x b (validA_mono_r (Nat.le_succ r) hV) hb hx
    have hweak := hsub.weaken hr hbBr
    have hcast :
        cast (castSlotOld i hi) (cast (sig_get (r + 1) i).symm x) =
        cast (sig_get r ⟨i.val, hi⟩).symm x := by
      rw [cast_cast]
    change InTree N (r + 1) α b
      (if h : i.val < (sig r).length then
        DotConeOwnerComposition.weaken (R.liftReply ⟨i.val, h⟩ (cast (castSlotOld i h) (cast (sig_get (r + 1) i).symm x)))
      else
        DotConeOwnerComposition.weaken (cast (castSlotNew i h) (cast (sig_get (r + 1) i).symm x)))
    rw [dif_pos hi, hcast]
    exact hweak
  · have heq : i = newSlot (sig r) := eq_newSlot_of_not_old i hi
    subst heq
    have hval : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
    have hbBr : b ≤ bPsi (N + 1) (α r) ⟨r, Nat.lt_succ_of_lt hr⟩ := by
      have hfin : (⟨(newSlot (sig r)).val, hiN⟩ : Fin (N + 2)) = ⟨r, Nat.lt_succ_of_lt hr⟩ :=
        Fin.ext hval
      have hb' : b < bPsi (N + 1) (α r) ⟨r, Nat.lt_succ_of_lt hr⟩ := by
        rw [← hfin]
        simpa only [hval] using hb
      exact hb'.le
    change InTree N (r + 1) α b
      (if h : (newSlot (sig r)).val < (sig r).length then
        DotConeOwnerComposition.weaken (R.liftReply ⟨(newSlot (sig r)).val, h⟩ (cast (castSlotOld (newSlot (sig r)) h) (cast (sig_get (r + 1) (newSlot (sig r))).symm x)))
      else
        DotConeOwnerComposition.weaken (cast (castSlotNew (newSlot (sig r)) h) (cast (sig_get (r + 1) (newSlot (sig r))).symm x)))
    rw [dif_neg hi]
    have hcast :
        cast (castSlotNew (newSlot (sig r)) hi) (cast (sig_get (r + 1) (newSlot (sig r))).symm x) =
        cast (by rw [hval]) x := by
      rw [cast_cast]
    rw [hcast]
    exact (hx.cast_r hval).weaken hr hbBr

end TreeBounds


/-! ### Section 3: Uniform Buchholz Reflection Closure of `Algs`, `seed`, `mu`, `zero`, `readScoped`, and `singleton` -/

section OperatorBounds

/-- `u : U (sig r)` is bounded by Buchholz `γ`-reflection at level `r < N`, Kripke-monotone in `α`. -/
def ReflectU (N r : ℕ) (hr : r < N) (α : ℕ → O) (γ : O) (u : U (sig r)) : Prop :=
  ∀ (α' : ℕ → O) (β : O),
    (∀ m < r + 1, α m ≤ α' m) →
    ValidA N (r + 1) α' →
    α' r < β →
    (∀ m < r, β < α' m) →
    ReflectB N β γ →
    ∀ (a : O) (v : Tree (sig r)),
      a < bPsi (N + 1) β ⟨r, by omega⟩ →
      a ∈ HullBelow N r α' →
      InTree N r α' a v →
      InTree N r α' (bPsi (N + 1) β ⟨r, by omega⟩) (u v)

theorem ReflectU.mono_A {N r : ℕ} {hr : r < N} {α₁ α₂ : ℕ → O} {γ : O} {u : U (sig r)}
    (hα : ∀ m < r + 1, α₁ m ≤ α₂ m) (hu : ReflectU N r hr α₁ γ u) :
    ReflectU N r hr α₂ γ u :=
  fun α' β hα' => hu α' β (fun m hm => (hα m hm).trans (hα' m hm))

theorem ReflectU.mono_γ {N r : ℕ} {hr : r < N} {α : ℕ → O} {γ₁ γ₂ : O} {u : U (sig r)}
    (hγ : γ₁ ≤ γ₂) (hu : ReflectU N r hr α γ₁ u) :
    ReflectU N r hr α γ₂ u :=
  fun α' β hα' hV hαβ hβm hR => hu α' β hα' hV hαβ hβm (hR.down hγ)

/-- `c : C (sig r)` shifts Buchholz reflection strength by `ω ^ δ`, Kripke-monotone in `α`. -/
def ReflectC (N r : ℕ) (hr : r < N) (α : ℕ → O) (δ : O) (c : C (sig r)) : Prop :=
  ∀ (α' : ℕ → O) (γ : O) (u : U (sig r)),
    (∀ m < r + 1, α m ≤ α' m) →
    ValidA N (r + 1) α' →
    γ ∈ HullBelow N (r + 1) α' →
    ReflectU N r hr α' γ u →
    ReflectU N r hr α' (γ + ω ^ δ) (c u)

theorem ReflectC.mono_A {N r : ℕ} {hr : r < N} {α₁ α₂ : ℕ → O} {δ : O} {c : C (sig r)}
    (hα : ∀ m < r + 1, α₁ m ≤ α₂ m) (hc : ReflectC N r hr α₁ δ c) :
    ReflectC N r hr α₂ δ c :=
  fun α' γ u hα' => hc α' γ u (fun m hm => (hα m hm).trans (hα' m hm))

theorem ReflectC.mono_δ {N r : ℕ} {hr : r < N} {α : ℕ → O} {δ₁ δ₂ : O} {c : C (sig r)}
    (hδ : δ₁ ≤ δ₂) (hc : ReflectC N r hr α δ₁ c) :
    ReflectC N r hr α δ₂ c :=
  fun α' γ u hα' hV hγ hu =>
    (hc α' γ u hα' hV hγ hu).mono_γ
      (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hδ))

/-- Iterating a `γ`-reflecting operator `u` `k` times stays below `bPsi (N + 1) β r` for any
`(γ + 1)`-reflecting cap `β`. -/
private theorem reflectU_iter {N r : ℕ} (hr : r < N) {α : ℕ → O} {γ : O} {u : U (sig r)}
    (hγH : γ ∈ HullBelow N (r + 1) α)
    (hu : ReflectU N r hr α γ u) :
    ReflectU N r hr α (γ + 1) (fun v => .lim (dy u v)) := by
  intro α' β hα' hV' hαβ hβm hR a v haB haH hv
  rw [inTree_lim_iff]
  intro n
  have hγ' : γ ∈ HullBelow N (r + 1) α' := hullBelow_mono hα' hγH
  have hαpos : ∀ m < r, 0 < α' m := fun m hm => (hV' m (Nat.lt_succ_of_lt hm) (by omega)).1.1
  have hVr := hV' r (Nat.lt_succ_self r) (by omega)
  have hiter : ∀ k : ℕ, ∃ a_k : O,
      a_k < bPsi (N + 1) β ⟨r, by omega⟩ ∧
      a_k ∈ HullBelow N r α' ∧
      InTree N r α' a_k (u^[k] v) := by
    intro k
    induction k with
    | zero => exact ⟨a, haB, haH, hv⟩
    | succ k ih =>
      obtain ⟨ak, hakB, hakH, hakt⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨δ, hδβ, hakδ, hδself, hδm⟩ :=
        exists_lt_bPsi_of_lt (by omega) hαpos hR hakB (fun m hm => hakH.2 m hm (by omega))
      set δ' := max δ (α' r) + 1
      have hδ'β : δ' < β := hR.add_one_lt (max_lt hδβ hαβ)
      have hδ'pos : 0 < δ' := zero_lt_one.trans_le le_add_self
      have hδ'self : bCl (N + 1) δ' ⟨r, by omega⟩ δ' := by
        have h1 : bCl (N + 1) δ' ⟨r, by omega⟩ (max δ (α' r)) := by
          rcases le_total δ (α' r) with hle | hle
          · rw [max_eq_right hle]
            exact bCl_mono_alpha ((le_max_right ..).trans (lt_add_one _).le) hVr.2.1
          · rw [max_eq_left hle]
            exact bCl_mono_alpha ((le_max_left ..).trans (lt_add_one _).le) hδself
        exact bCl_add h1 (bCl_one hδ'pos ⟨r, by omega⟩)
      have hδ'm : ∀ m (hm : m < r) (hmN : m < N + 2), bCl (N + 1) (α' m) ⟨m, hmN⟩ δ' := by
        intro m hm hmN
        have h1 : bCl (N + 1) (α' m) ⟨m, hmN⟩ (max δ (α' r)) := by
          rcases le_total δ (α' r) with hle | hle
          · rw [max_eq_right hle]; exact (hVr.2.2 m hm hmN).2
          · rw [max_eq_left hle]; exact hδm m hm
        exact bCl_add h1 (bCl_one (hαpos m hm) ⟨m, hmN⟩)
      set step := ΩN (N + 1) * ω ^ (1 + γ)
      set β' := δ' + step
      have hstep_lt : step < ΩN (N + 1) * ω ^ (1 + (γ + 1)) := by
        have hexp : (1 : O) + γ < 1 + (γ + 1) := by
          rw [← add_assoc]; exact lt_add_one (1 + γ)
        exact mul_lt_mul_l (omegaN_pos (N + 1)) ((isNormal_opow one_lt_omega0).strictMono hexp)
      have hβ'β : β' < β := (add_lt_add_l δ' hstep_lt).trans_le (hR.2 δ' hδ'β)
      have hα'β' : α' r < β' :=
        ((le_max_right δ (α' r)).trans_lt (lt_add_one _)).trans_le le_self_add
      have hβ'm : ∀ m < r, β' < α' m := fun m hm => hβ'β.trans (hβm m hm)
      have hRβ' : ReflectB N β' γ := ReflectB.add_mul_opow N δ' γ
      have hγ_β' : bCl (N + 1) β' ⟨r, by omega⟩ γ :=
        bCl_mono_alpha hα'β'.le (hγ'.2 r (Nat.lt_succ_self r) (by omega))
      have hβ'self : bCl (N + 1) β' ⟨r, by omega⟩ β' :=
        bCl_add (bCl_mono_alpha le_self_add hδ'self)
          (bCl_mul_omega0_opow_of_floorOk hRβ'.floor hγ'.1 hγ_β')
      have hβ'm_cl : ∀ m (hm : m < r) (hmN : m < N + 2), bCl (N + 1) (α' m) ⟨m, hmN⟩ β' :=
        fun m hm hmN =>
          bCl_add (hδ'm m hm hmN)
            (bCl_mul_omega0_opow_of_floorOk (hV' m (Nat.lt_succ_of_lt hm) hmN).1 hγ'.1
              (hγ'.2 m (Nat.lt_succ_of_lt hm) hmN))
      have hakβ' : ak < bPsi (N + 1) β' ⟨r, by omega⟩ :=
        hakδ.trans_le (bPsi_mono_alpha
          (((le_max_left δ (α' r)).trans (lt_add_one _).le).trans le_self_add) _)
      have ha_next_lt : bPsi (N + 1) β' ⟨r, by omega⟩ < bPsi (N + 1) β ⟨r, by omega⟩ :=
        bPsi_strictMono_normal hβ'β (bCl_mono_alpha hβ'β.le hβ'self) hβ'self
      have ha_next_H : bPsi (N + 1) β' ⟨r, by omega⟩ ∈ HullBelow N r α' := by
        refine ⟨(bPsi_lt_omegaN_succ (N + 1) β' ⟨r, by omega⟩).trans_le
          (omegaN_strictMono.monotone (by dsimp; omega)), fun m hm hmN => ?_⟩
        exact bCl_psi (hβ'm m hm) (hβ'm_cl m hm hmN) hβ'self
      have hnextT : InTree N r α' (bPsi (N + 1) β' ⟨r, by omega⟩) (u (u^[k] v)) :=
        hu α' β' hα' hV' hα'β' hβ'm hRβ' ak (u^[k] v) hakβ' hakH hakt
      exact ⟨bPsi (N + 1) β' ⟨r, by omega⟩, ha_next_lt, ha_next_H, hnextT⟩
  obtain ⟨ak, hakB, _, ht'⟩ := hiter (2 ^ n)
  exact ht'.mono_ord hakB.le

/-- Iterating a `ReflectC` operator `c` `k` times shifts reflection by `ω ^ (δ + 1)`. -/
private theorem reflectC_iter {N r : ℕ} {hr : r < N} {α : ℕ → O} {δ : O} {c : C (sig r)}
    (hδH : δ ∈ HullBelow N (r + 1) α)
    (hc : ReflectC N r hr α δ c) :
    ReflectC N r hr α (δ + 1) (fun u v => .lim fun n => dy c u n v) := by
  intro α' γ u hα' hV' hγH hu
  have hδ' : δ ∈ HullBelow N (r + 1) α' := hullBelow_mono hα' hδH
  have hstep : ∀ k : ℕ, ReflectU N r hr α' (γ + ω ^ δ * (k : O)) (c^[k] u) := by
    intro k
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
      have hkH : γ + ω ^ δ * (k : O) ∈ HullBelow N (r + 1) α' :=
        hullBelow_add hγH
          (hullBelow_mul_nat (hullBelow_exp (by omega) (hV'.floor (by omega)) hδ') k)
      exact hc α' (γ + ω ^ δ * (k : O)) (c^[k] u) hα' hV' hkH ih
  intro α'' β hα'' hV'' hαβ hβm hR a v haB haH hv
  rw [inTree_lim_iff]
  intro n
  have hlt : γ + ω ^ δ * ((2 ^ n : ℕ) : O) < γ + ω ^ (δ + 1) := by
    have h1 : ω ^ δ * ((2 ^ n : ℕ) : O) < ω ^ δ * ω :=
      mul_lt_mul_l (opow_pos _ omega0_pos) (Ordinal.natCast_lt_omega0 (2 ^ n))
    rw [opow_add_one]
    exact add_lt_add_l γ h1
  exact hstep (2 ^ n) α'' β hα'' hV'' hαβ hβm (hR.down hlt.le) a v haB haH hv

/-- Safety invariant for the items component `A.i` (valid for all `r ≤ N`). -/
def SafeI (N r : ℕ) (α0 : O) (A : Algs (sig r)) : Prop :=
  ∀ (α : ℕ → O) (a b : O) (d t : Tree (sig r)),
    ValidA N r α → a ∈ HullBelow N r α →
    InTree N r α a d → InTree N r α b t →
    InTree N r α (a + ω ^ (α0 + b)) (A.i d t)

theorem SafeI.mono_α {N r : ℕ} {α₁ α₂ : O} {A : Algs (sig r)}
    (hα : α₁ ≤ α₂) (hA : SafeI N r α₁ A) : SafeI N r α₂ A :=
  fun α a b d t hV haH hd ht =>
    (hA α a b d t hV haH hd ht).mono_ord
      (add_le_add_l a ((isNormal_opow one_lt_omega0).monotone (add_le_add hα le_rfl)))

theorem safeI_nodeAlgs (N r : ℕ) (hr : r ≤ N) : SafeI N r 0 (nodeAlgs (sig r)) := by
  intro α a b d t hV haH hd ht
  induction t generalizing α a b d with
  | z =>
    change InTree N r α (a + ω ^ (0 + b)) (.s d)
    rw [inTree_s_iff]
    refine ⟨a, haH, ?_, hd⟩
    simpa using add_lt_add_l a (opow_pos (0 + b) omega0_pos)
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
    change InTree N r α (a + ω ^ (0 + b)) (.lim (dy (fun u => nodeI u t) d))
    rw [inTree_lim_iff]
    intro n
    have hiter : ∀ k : ℕ,
        InTree N r α (a + ω ^ (0 + b') * (k : O)) ((fun u => nodeI u t)^[k] d) := by
      intro k
      induction k with
      | zero => simpa using hd
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : a + ω ^ (0 + b') * (k : O) ∈ HullBelow N r α :=
          hullBelow_add haH
            (hullBelow_mul_nat
              (hullBelow_exp (by omega) (hV.floor (by omega))
                (hullBelow_add (hullBelow_zero_mem N r α) hb'H)) k)
        exact ih α (a + ω ^ (0 + b') * (k : O)) b' _ hV hkH ihk hbt
    exact (hiter (2 ^ n)).mono_ord (add_mul_nat_lt_opow a 0 b' b (2 ^ n) hb'b).le
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N r α (a + ω ^ (0 + b)) (.lim fun n => nodeI d (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n α a b d hV haH hd (ht n)
  | ask j f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N r α (a + ω ^ (0 + b)) (.ask j fun x => nodeI d (f x))
    rw [inTree_ask_iff]
    intro α' hα' hV' x hx
    exact ih _ α' a b d hV' (hullBelow_mono hα' haH) (hd.mono_A hα') (ht α' hα' hV' x hx)

theorem safeI_reqAlgs {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) {α0 : O} {A : Algs (sig r)}
    (hα0 : α0 < ΩN (j.val + 1)) (hA : SafeI N r α0 A) :
    SafeI N r (ΩN (j.val + 1)) (reqAlgs j (R.liftReply j) A) := by
  have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
  have hjN : j.val + 1 ≤ N := by omega
  intro α a b d t hV haH hd ht
  induction t generalizing α a b d with
  | z =>
    change InTree N r α (a + ω ^ (ΩN (j.val + 1) + b)) (.ask j fun x => A.i d (R.liftReply j x))
    rw [inTree_ask_iff]
    intro α' hα' hV' x hx
    obtain ⟨hjN', bx, hbx, hbxT⟩ := hx
    have hbxΩ : bx < ΩN (j.val + 1) :=
      hbx.trans (bPsi_lt_omegaN_succ (N + 1) (α' j.val) ⟨j.val, hjN'⟩)
    have hlift : InTree N r α' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
      hR α' j hjN' x bx hV' hbx hbxT
    have hres := hA α' a bx d _ hV' (hullBelow_mono hα' haH) (hd.mono_A hα') hlift
    have hlt : α0 + bx < ΩN (j.val + 1) := omegaN_succ_add hα0 hbxΩ
    have hpow : ω ^ (α0 + bx) ≤ ω ^ (ΩN (j.val + 1) + b) :=
      (isNormal_opow one_lt_omega0).monotone (hlt.le.trans le_self_add)
    exact hres.mono_ord (add_le_add_l a hpow)
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
    change InTree N r α (a + ω ^ (ΩN (j.val + 1) + b))
      (.lim (dy (fun u => foldReqI j (fun x d => A.i d (R.liftReply j x)) u t) d))
    rw [inTree_lim_iff]
    intro n
    have hΩH : ΩN (j.val + 1) ∈ HullBelow N r α :=
      hullBelow_baseN hjN (hV.pos (by omega))
    have hiter : ∀ k : ℕ,
        InTree N r α (a + ω ^ (ΩN (j.val + 1) + b') * (k : O))
          ((fun u => foldReqI j (fun x d => A.i d (R.liftReply j x)) u t)^[k] d) := by
      intro k
      induction k with
      | zero => simpa using hd
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : a + ω ^ (ΩN (j.val + 1) + b') * (k : O) ∈ HullBelow N r α :=
          hullBelow_add haH
            (hullBelow_mul_nat
              (hullBelow_exp (by omega) (hV.floor (by omega)) (hullBelow_add hΩH hb'H)) k)
        exact ih α (a + ω ^ (ΩN (j.val + 1) + b') * (k : O)) b' _ hV hkH ihk hbt
    exact (hiter (2 ^ n)).mono_ord (add_mul_nat_lt_opow a (ΩN (j.val + 1)) b' b (2 ^ n) hb'b).le
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    change InTree N r α (a + ω ^ (ΩN (j.val + 1) + b))
      (.lim fun n => foldReqI j (fun x d => A.i d (R.liftReply j x)) d (f n))
    rw [inTree_lim_iff]
    exact fun n => ih n α a b d hV haH hd (ht n)
  | ask j' f ih =>
    rw [inTree_ask_iff] at ht
    change InTree N r α (a + ω ^ (ΩN (j.val + 1) + b))
      (.ask j' fun x => foldReqI j (fun x d => A.i d (R.liftReply j x)) d (f x))
    rw [inTree_ask_iff]
    intro α' hα' hV' x hx
    exact ih _ α' a b d hV' (hullBelow_mono hα' haH) (hd.mono_A hα') (ht α' hα' hV' x hx)

theorem safeI_alg {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) :
    SafeI N r (ΩN (j.val + 1)) (R.alg j) := by
  induction hn : j.val using Nat.strong_induction_on generalizing j with
  | h k ih =>
    subst hn
    rw [Ready.alg]
    split
    · exact safeI_reqAlgs hrN hR j (omegaN_pos _) (safeI_nodeAlgs N r hrN)
    · next j' hj' =>
      have hlt : j' < j.val := R.wellTyped j j' hj'
      have hsub := ih j' hlt ⟨j', hlt.trans j.isLt⟩ rfl
      exact safeI_reqAlgs hrN hR j (omegaN_strictMono (Nat.succ_lt_succ hlt)) hsub

theorem safeI_boundedAlgs {N r : ℕ} (hrN : r ≤ N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    SafeI N r (baseN r) (boundedAlgs R o ho) := by
  unfold boundedAlgs
  cases o with
  | none => exact (safeI_nodeAlgs N r hrN).mono_α zero_le
  | some j =>
    have hj : j < (sig r).length := ho j rfl
    have hjr : j < r := Nat.lt_of_lt_of_eq hj (sig_len r)
    exact (safeI_alg hrN hR ⟨j, hj⟩).mono_α (omegaN_succ_le_baseN hjr)

/-- Safety invariant for the forest/body components `A.f` and `A.b` (for `r < N`). -/
structure SafeFB (N r : ℕ) (hr : r < N) (α0 : O) (A : Algs (sig r)) : Prop where
  f_ok : ∀ (α : ℕ → O) (γ b : O) (u : U (sig r)) (t : Tree (sig r)),
    ValidA N (r + 1) α →
    γ ∈ HullBelow N (r + 1) α → b ≤ bPsi (N + 1) (α r) ⟨r, by omega⟩ →
    ReflectU N r hr α γ u → InTree N r α b t →
    ReflectU N r hr α (γ + ω ^ (α0 + b)) (A.f u t)
  b_ok : ∀ (α : ℕ → O) (δ b : O) (c : C (sig r)) (t : Tree (sig r)),
    ValidA N (r + 1) α →
    δ ∈ HullBelow N (r + 1) α → b ≤ bPsi (N + 1) (α r) ⟨r, by omega⟩ →
    ReflectC N r hr α δ c → InTree N r α b t →
    ReflectC N r hr α (δ + ω ^ (α0 + b)) (A.b c t)

theorem SafeFB.mono_α {N r : ℕ} {hr : r < N} {α₁ α₂ : O} {A : Algs (sig r)}
    (hα : α₁ ≤ α₂) (hA : SafeFB N r hr α₁ A) : SafeFB N r hr α₂ A where
  f_ok α γ b u t hV hγH hbM hu ht :=
    (hA.f_ok α γ b u t hV hγH hbM hu ht).mono_γ
      (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add hα le_rfl)))
  b_ok α δ b c t hV hδH hbM hc ht :=
    (hA.b_ok α δ b c t hV hδH hbM hc ht).mono_δ
      (add_le_add_l δ ((isNormal_opow one_lt_omega0).monotone (add_le_add hα le_rfl)))

theorem safeFB_nodeAlgs {N r : ℕ} (hr : r < N) : SafeFB N r hr 0 (nodeAlgs (sig r)) where
  f_ok := by
    intro α γ b u t hV hγH hbM hu ht
    induction t generalizing α γ b u with
    | z =>
      have h1 : γ + 1 ≤ γ + ω ^ (0 + b) :=
        add_le_add_l γ (one_le_omega0_opow (0 + b))
      exact (reflectU_iter hr hγH hu).mono_γ h1
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ bPsi (N + 1) (α r) ⟨r, by omega⟩ := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) α :=
        hullBelow_succ_of_lt (by omega) hb'H (hb'b.trans_le hbM)
      have hiter : ∀ k : ℕ,
          ReflectU N r hr α (γ + ω ^ (0 + b') * (k : O)) ((fun e => nodeF e t)^[k] u) := by
        intro k
        induction k with
        | zero => simpa using hu
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : γ + ω ^ (0 + b') * (k : O) ∈ HullBelow N (r + 1) α :=
            hullBelow_add hγH
              (hullBelow_mul_nat
                (hullBelow_exp (by omega) (hV.floor (by omega))
                  (hullBelow_add (hullBelow_zero_mem N (r + 1) α) hb'H1)) k)
          exact ih α (γ + ω ^ (0 + b') * (k : O)) b' _ hV hkH hb'M ihk hbt
      intro α' β hα' hV' hαβ hβm hR a v haB haH hv
      change InTree N r α' (bPsi (N + 1) β ⟨r, by omega⟩) (.lim fun n => dy (fun e => nodeF e t) u n v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow γ 0 b' b (2 ^ n) hb'b
      exact hiter (2 ^ n) α' β hα' hV' hαβ hβm (hR.down hlt.le) a v haB haH hv
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro α' β hα' hV' hαβ hβm hR a v haB haH hv
      change InTree N r α' (bPsi (N + 1) β ⟨r, by omega⟩) (.lim fun n => nodeF u (f n) v)
      rw [inTree_lim_iff]
      exact fun n => ih n α γ b u hV hγH hbM hu (ht n) α' β hα' hV' hαβ hβm hR a v haB haH hv
    | ask j f ih =>
      rw [inTree_ask_iff] at ht
      intro α' β hα' hV' hαβ hβm hR a v haB haH hv
      change InTree N r α' (bPsi (N + 1) β ⟨r, by omega⟩) (.ask j fun x => nodeF u (f x) v)
      rw [inTree_ask_iff]
      intro α'' hα'' hV'' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validA_keep_top (by omega) hα'' hV' hV''
      let α2 := Function.update α'' r (α' r)
      have hα2 : ∀ m < r + 1, α m ≤ α2 m := fun m hm => (hα' m hm).trans (hle2 m hm)
      have hfx : InTree N r α2 b (f (cast (sig_get r j).symm x)) :=
        (InTree.congr_A hcongr).mpr
          (ht α'' (fun m hm => (hα' m (Nat.lt_succ_of_lt hm)).trans (hα'' m hm)) hV'' x hx)
      have hbM2 : b ≤ bPsi (N + 1) (α2 r) ⟨r, by omega⟩ :=
        hbM.trans (bPsi_mono_alpha (hα2 r (Nat.lt_succ_self r)) _)
      have hβm2 : ∀ m < r, β < α2 m := fun m hm => by
        dsimp [α2]; rw [hcongr m hm]; exact (hβm m hm).trans_le (hα'' m hm)
      have hres := ih _ α2 γ b u hV2 (hullBelow_mono hα2 hγH) hbM2
        (hu.mono_A hα2) hfx α2 β (fun _ _ => le_refl _)
        hV2 (by dsimp [α2]; rw [htop2]; exact hαβ) hβm2 hR a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hα'' haH)
        ((InTree.congr_A hcongr).mpr (hv.mono_A hα''))
      exact (InTree.congr_A hcongr).mp hres
  b_ok := by
    intro α δ b c t hV hδH hbM hc ht
    induction t generalizing α δ b c with
    | z =>
      have h1 : δ + 1 ≤ δ + ω ^ (0 + b) :=
        add_le_add_l δ (one_le_omega0_opow (0 + b))
      exact (reflectC_iter hδH hc).mono_δ h1
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ bPsi (N + 1) (α r) ⟨r, by omega⟩ := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) α :=
        hullBelow_succ_of_lt (by omega) hb'H (hb'b.trans_le hbM)
      have hiter : ∀ k : ℕ,
          ReflectC N r hr α (δ + ω ^ (0 + b') * (k : O)) ((fun e => nodeB e t)^[k] c) := by
        intro k
        induction k with
        | zero => simpa using hc
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : δ + ω ^ (0 + b') * (k : O) ∈ HullBelow N (r + 1) α :=
            hullBelow_add hδH
              (hullBelow_mul_nat
                (hullBelow_exp (by omega) (hV.floor (by omega))
                  (hullBelow_add (hullBelow_zero_mem N (r + 1) α) hb'H1)) k)
          exact ih α (δ + ω ^ (0 + b') * (k : O)) b' _ hV hkH hb'M ihk hbt
      intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR a v haB haH hv
      change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩)
        (.lim fun n => dy (fun e => nodeB e t) c n u v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow δ 0 b' b (2 ^ n) hb'b
      have hR' : ReflectB N β (γ + ω ^ (δ + ω ^ (0 + b') * ((2 ^ n : ℕ) : O))) :=
        hR.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le))
      exact hiter (2 ^ n) α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR a v haB haH hv
      change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩) (.lim fun n => nodeB c (f n) u v)
      rw [inTree_lim_iff]
      exact fun n => ih n α δ b c hV hδH hbM hc (ht n) α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR a v haB haH hv
    | ask j f ih =>
      rw [inTree_ask_iff] at ht
      intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR a v haB haH hv
      change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩) (.ask j fun x => nodeB c (f x) u v)
      rw [inTree_ask_iff]
      intro α''' hα''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validA_keep_top (by omega) hα''' hV'' hV'''
      let α2 := Function.update α''' r (α'' r)
      have hα2' : ∀ m < r + 1, α' m ≤ α2 m := fun m hm => (hα'' m hm).trans (hle2 m hm)
      have hα2 : ∀ m < r + 1, α m ≤ α2 m := fun m hm => (hα' m hm).trans (hα2' m hm)
      have hfx : InTree N r α2 b (f (cast (sig_get r j).symm x)) :=
        (InTree.congr_A hcongr).mpr
          (ht α''' (fun m hm => ((hα' m (Nat.lt_succ_of_lt hm)).trans (hα'' m (Nat.lt_succ_of_lt hm))).trans (hα''' m hm)) hV''' x hx)
      have hbM2 : b ≤ bPsi (N + 1) (α2 r) ⟨r, by omega⟩ :=
        hbM.trans (bPsi_mono_alpha (hα2 r (Nat.lt_succ_self r)) _)
      have hβm2 : ∀ m < r, β < α2 m := fun m hm => by
        dsimp [α2]; rw [hcongr m hm]; exact (hβm m hm).trans_le (hα''' m hm)
      have hres := ih _ α2 δ b c hV2 (hullBelow_mono hα2 hδH) hbM2
        (hc.mono_A hα2) hfx α2 γ u
        (fun _ _ => le_refl _) hV2 (hullBelow_mono hα2' hγH) (hu.mono_A hα2')
        α2 β (fun _ _ => le_refl _) hV2
        (by dsimp [α2]; rw [htop2]; exact hαβ) hβm2 hR a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hα''' haH)
        ((InTree.congr_A hcongr).mpr (hv.mono_A hα'''))
      exact (InTree.congr_A hcongr).mp hres

theorem safeFB_reqAlgs {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) {α0 : O} {A : Algs (sig r)}
    (hα0 : α0 < ΩN (j.val + 1)) (hA : SafeFB N r hr α0 A) :
    SafeFB N r hr (ΩN (j.val + 1)) (reqAlgs j (R.liftReply j) A) := by
  have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
  have hjN : j.val + 1 ≤ N := by omega
  refine ⟨?_, ?_⟩
  · -- f_ok
    intro α γ b u t hV hγH hbM hu ht
    induction t generalizing α γ b u with
    | z =>
      intro α' β hα' hV' hαβ hβm hR' a v haB haH hv
      change InTree N r α' (bPsi (N + 1) β ⟨r, by omega⟩) (.ask j fun x => A.f u (R.liftReply j x) v)
      rw [inTree_ask_iff]
      intro α'' hα'' hV'' x hx
      obtain ⟨hjN', bx, hbx, hbxT⟩ := hx
      have hbxΩ : bx < ΩN (j.val + 1) :=
        hbx.trans (bPsi_lt_omegaN_succ (N + 1) (α'' j.val) ⟨j.val, hjN'⟩)
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validA_keep_top (by omega) hα'' hV' hV''
      let α2 := Function.update α'' r (α' r)
      have hα2 : ∀ m < r + 1, α m ≤ α2 m := fun m hm => (hα' m hm).trans (hle2 m hm)
      have hlift : InTree N r α'' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
        hR α'' j hjN' x bx hV'' hbx hbxT
      have hbxM2 : bx ≤ bPsi (N + 1) (α2 r) ⟨r, by omega⟩ :=
        ((hbxΩ.trans_le (omegaN_succ_le_baseN hjr)).trans
          (hV2.baseN_lt_bPsi (by omega) (Nat.lt_succ_self r))).le
      have hf := hA.f_ok α2 γ bx u _ hV2
        (hullBelow_mono hα2 hγH) hbxM2 (hu.mono_A hα2) ((InTree.congr_A hcongr).mpr hlift)
      have hpow : ω ^ (α0 + bx) ≤ ω ^ (ΩN (j.val + 1) + b) :=
        (isNormal_opow one_lt_omega0).monotone ((omegaN_succ_add hα0 hbxΩ).le.trans le_self_add)
      have hβm2 : ∀ m < r, β < α2 m := fun m hm => by
        dsimp [α2]; rw [hcongr m hm]; exact (hβm m hm).trans_le (hα'' m hm)
      have hres := hf α2 β (fun _ _ => le_refl _) hV2
        (by dsimp [α2]; rw [htop2]; exact hαβ) hβm2 (hR'.down (add_le_add_l γ hpow)) a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hα'' haH)
        ((InTree.congr_A hcongr).mpr (hv.mono_A hα''))
      exact (InTree.congr_A hcongr).mp hres
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ bPsi (N + 1) (α r) ⟨r, by omega⟩ := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) α :=
        hullBelow_succ_of_lt (by omega) hb'H (hb'b.trans_le hbM)
      have hΩH : ΩN (j.val + 1) ∈ HullBelow N (r + 1) α :=
        hullBelow_baseN hjN (hV.pos (by omega))
      have hiter : ∀ k : ℕ,
          ReflectU N r hr α (γ + ω ^ (ΩN (j.val + 1) + b') * (k : O))
            ((fun e => foldReqF j (fun x u => A.f u (R.liftReply j x)) e t)^[k] u) := by
        intro k
        induction k with
        | zero => simpa using hu
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : γ + ω ^ (ΩN (j.val + 1) + b') * (k : O) ∈ HullBelow N (r + 1) α :=
            hullBelow_add hγH
              (hullBelow_mul_nat
                (hullBelow_exp (by omega) (hV.floor (by omega)) (hullBelow_add hΩH hb'H1)) k)
          exact ih α (γ + ω ^ (ΩN (j.val + 1) + b') * (k : O)) b' _ hV hkH hb'M ihk hbt
      intro α' β hα' hV' hαβ hβm hR' a v haB haH hv
      change InTree N r α' (bPsi (N + 1) β ⟨r, by omega⟩)
        (.lim fun n => dy (fun e => foldReqF j (fun x u => A.f u (R.liftReply j x)) e t) u n v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow γ (ΩN (j.val + 1)) b' b (2 ^ n) hb'b
      exact hiter (2 ^ n) α' β hα' hV' hαβ hβm (hR'.down hlt.le) a v haB haH hv
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro α' β hα' hV' hαβ hβm hR' a v haB haH hv
      change InTree N r α' (bPsi (N + 1) β ⟨r, by omega⟩)
        (.lim fun n => foldReqF j (fun x u => A.f u (R.liftReply j x)) u (f n) v)
      rw [inTree_lim_iff]
      exact fun n => ih n α γ b u hV hγH hbM hu (ht n) α' β hα' hV' hαβ hβm hR' a v haB haH hv
    | ask j' f ih =>
      rw [inTree_ask_iff] at ht
      intro α' β hα' hV' hαβ hβm hR' a v haB haH hv
      change InTree N r α' (bPsi (N + 1) β ⟨r, by omega⟩)
        (.ask j' fun x => foldReqF j (fun x u => A.f u (R.liftReply j x)) u (f x) v)
      rw [inTree_ask_iff]
      intro α'' hα'' hV'' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validA_keep_top (by omega) hα'' hV' hV''
      let α2 := Function.update α'' r (α' r)
      have hα2 : ∀ m < r + 1, α m ≤ α2 m := fun m hm => (hα' m hm).trans (hle2 m hm)
      have hfx : InTree N r α2 b (f (cast (sig_get r j').symm x)) :=
        (InTree.congr_A hcongr).mpr
          (ht α'' (fun m hm => (hα' m (Nat.lt_succ_of_lt hm)).trans (hα'' m hm)) hV'' x hx)
      have hbM2 : b ≤ bPsi (N + 1) (α2 r) ⟨r, by omega⟩ :=
        hbM.trans (bPsi_mono_alpha (hα2 r (Nat.lt_succ_self r)) _)
      have hβm2 : ∀ m < r, β < α2 m := fun m hm => by
        dsimp [α2]; rw [hcongr m hm]; exact (hβm m hm).trans_le (hα'' m hm)
      have hres := ih _ α2 γ b u hV2 (hullBelow_mono hα2 hγH) hbM2
        (hu.mono_A hα2) hfx α2 β (fun _ _ => le_refl _)
        hV2 (by dsimp [α2]; rw [htop2]; exact hαβ) hβm2 hR' a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hα'' haH)
        ((InTree.congr_A hcongr).mpr (hv.mono_A hα''))
      exact (InTree.congr_A hcongr).mp hres
  · -- b_ok
    intro α δ b c t hV hδH hbM hc ht
    induction t generalizing α δ b c with
    | z =>
      intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
      change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩) (.ask j fun x => A.b c (R.liftReply j x) u v)
      rw [inTree_ask_iff]
      intro α''' hα''' hV''' x hx
      obtain ⟨hjN', bx, hbx, hbxT⟩ := hx
      have hbxΩ : bx < ΩN (j.val + 1) :=
        hbx.trans (bPsi_lt_omegaN_succ (N + 1) (α''' j.val) ⟨j.val, hjN'⟩)
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validA_keep_top (by omega) hα''' hV'' hV'''
      let α2 := Function.update α''' r (α'' r)
      have hα2' : ∀ m < r + 1, α' m ≤ α2 m := fun m hm => (hα'' m hm).trans (hle2 m hm)
      have hα2 : ∀ m < r + 1, α m ≤ α2 m := fun m hm => (hα' m hm).trans (hα2' m hm)
      have hlift : InTree N r α''' bx (R.liftReply j (cast (sig_get r j).symm x)) :=
        hR α''' j hjN' x bx hV''' hbx hbxT
      have hbxM2 : bx ≤ bPsi (N + 1) (α2 r) ⟨r, by omega⟩ :=
        ((hbxΩ.trans_le (omegaN_succ_le_baseN hjr)).trans
          (hV2.baseN_lt_bPsi (by omega) (Nat.lt_succ_self r))).le
      have hb := hA.b_ok α2 δ bx c _ hV2
        (hullBelow_mono hα2 hδH) hbxM2 (hc.mono_A hα2) ((InTree.congr_A hcongr).mpr hlift)
      have hpow : ω ^ (α0 + bx) ≤ ω ^ (ΩN (j.val + 1) + b) :=
        (isNormal_opow one_lt_omega0).monotone ((omegaN_succ_add hα0 hbxΩ).le.trans le_self_add)
      have hR2 : ReflectB N β (γ + ω ^ (δ + ω ^ (α0 + bx))) :=
        hR'.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add_l δ hpow)))
      have hβm2 : ∀ m < r, β < α2 m := fun m hm => by
        dsimp [α2]; rw [hcongr m hm]; exact (hβm m hm).trans_le (hα''' m hm)
      have hres := hb α2 γ u (fun _ _ => le_refl _) hV2
        (hullBelow_mono hα2' hγH) (hu.mono_A hα2')
        α2 β (fun _ _ => le_refl _) hV2
        (by dsimp [α2]; rw [htop2]; exact hαβ) hβm2 hR2 a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hα''' haH)
        ((InTree.congr_A hcongr).mpr (hv.mono_A hα'''))
      exact (InTree.congr_A hcongr).mp hres
    | s t ih =>
      rw [inTree_s_iff] at ht
      obtain ⟨b', hb'H, hb'b, hbt⟩ := ht
      have hb'M : b' ≤ bPsi (N + 1) (α r) ⟨r, by omega⟩ := hb'b.le.trans hbM
      have hb'H1 : b' ∈ HullBelow N (r + 1) α :=
        hullBelow_succ_of_lt (by omega) hb'H (hb'b.trans_le hbM)
      have hΩH : ΩN (j.val + 1) ∈ HullBelow N (r + 1) α :=
        hullBelow_baseN hjN (hV.pos (by omega))
      have hiter : ∀ k : ℕ,
          ReflectC N r hr α (δ + ω ^ (ΩN (j.val + 1) + b') * (k : O))
            ((fun e => foldReqB j (fun x c => A.b c (R.liftReply j x)) e t)^[k] c) := by
        intro k
        induction k with
        | zero => simpa using hc
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
          have hkH : δ + ω ^ (ΩN (j.val + 1) + b') * (k : O) ∈ HullBelow N (r + 1) α :=
            hullBelow_add hδH
              (hullBelow_mul_nat
                (hullBelow_exp (by omega) (hV.floor (by omega)) (hullBelow_add hΩH hb'H1)) k)
          exact ih α (δ + ω ^ (ΩN (j.val + 1) + b') * (k : O)) b' _ hV hkH hb'M ihk hbt
      intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
      change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩)
        (.lim fun n => dy (fun e => foldReqB j (fun x c => A.b c (R.liftReply j x)) e t) c n u v)
      rw [inTree_lim_iff]
      intro n
      have hlt := add_mul_nat_lt_opow δ (ΩN (j.val + 1)) b' b (2 ^ n) hb'b
      have hR2 : ReflectB N β (γ + ω ^ (δ + ω ^ (ΩN (j.val + 1) + b') * ((2 ^ n : ℕ) : O))) :=
        hR'.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le))
      exact hiter (2 ^ n) α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR2 a v haB haH hv
    | lim f ih =>
      rw [inTree_lim_iff] at ht
      intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
      change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩)
        (.lim fun n => foldReqB j (fun x c => A.b c (R.liftReply j x)) c (f n) u v)
      rw [inTree_lim_iff]
      exact fun n => ih n α δ b c hV hδH hbM hc (ht n) α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
    | ask j' f ih =>
      rw [inTree_ask_iff] at ht
      intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
      change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩)
        (.ask j' fun x => foldReqB j (fun x c => A.b c (R.liftReply j x)) c (f x) u v)
      rw [inTree_ask_iff]
      intro α''' hα''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validA_keep_top (by omega) hα''' hV'' hV'''
      let α2 := Function.update α''' r (α'' r)
      have hα2' : ∀ m < r + 1, α' m ≤ α2 m := fun m hm => (hα'' m hm).trans (hle2 m hm)
      have hα2 : ∀ m < r + 1, α m ≤ α2 m := fun m hm => (hα' m hm).trans (hα2' m hm)
      have hfx : InTree N r α2 b (f (cast (sig_get r j').symm x)) :=
        (InTree.congr_A hcongr).mpr
          (ht α''' (fun m hm => ((hα' m (Nat.lt_succ_of_lt hm)).trans (hα'' m (Nat.lt_succ_of_lt hm))).trans (hα''' m hm)) hV''' x hx)
      have hbM2 : b ≤ bPsi (N + 1) (α2 r) ⟨r, by omega⟩ :=
        hbM.trans (bPsi_mono_alpha (hα2 r (Nat.lt_succ_self r)) _)
      have hβm2 : ∀ m < r, β < α2 m := fun m hm => by
        dsimp [α2]; rw [hcongr m hm]; exact (hβm m hm).trans_le (hα''' m hm)
      have hres := ih _ α2 δ b c hV2 (hullBelow_mono hα2 hδH) hbM2
        (hc.mono_A hα2) hfx α2 γ u
        (fun _ _ => le_refl _) hV2 (hullBelow_mono hα2' hγH) (hu.mono_A hα2')
        α2 β (fun _ _ => le_refl _) hV2
        (by dsimp [α2]; rw [htop2]; exact hαβ) hβm2 hR' a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hα''' haH)
        ((InTree.congr_A hcongr).mpr (hv.mono_A hα'''))
      exact (InTree.congr_A hcongr).mp hres

theorem safeFB_alg {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (j : Fin (sig r).length) :
    SafeFB N r hr (ΩN (j.val + 1)) (R.alg j) := by
  induction hn : j.val using Nat.strong_induction_on generalizing j with
  | h k ih =>
    subst hn
    rw [Ready.alg]
    split
    · exact safeFB_reqAlgs hr hR j (omegaN_pos _) (safeFB_nodeAlgs hr)
    · next j' hj' =>
      have hlt : j' < j.val := R.wellTyped j j' hj'
      have hsub := ih j' hlt ⟨j', hlt.trans j.isLt⟩ rfl
      exact safeFB_reqAlgs hr hR j (omegaN_strictMono (Nat.succ_lt_succ hlt)) hsub

theorem safeFB_boundedAlgs {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o) :
    SafeFB N r hr (baseN r) (boundedAlgs R o ho) := by
  unfold boundedAlgs
  cases o with
  | none => exact (safeFB_nodeAlgs hr).mono_α zero_le
  | some j =>
    have hj : j < (sig r).length := ho j rfl
    have hjr : j < r := Nat.lt_of_lt_of_eq hj (sig_len r)
    exact (safeFB_alg hr hR ⟨j, hj⟩).mono_α (omegaN_succ_le_baseN hjr)

theorem reflectU_seed {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (α : ℕ → O) :
    ReflectU N r hr α 0 (seed R o ho) := by
  intro α' β _ hV' hαβ _ hR' a v haB haH hv
  have hres := safeI_boundedAlgs (Nat.le_of_lt hr) hR o ho α' a a v v
    (validA_mono_r (Nat.le_succ r) hV') haH hv hv
  have hbaseB : baseN r < bPsi (N + 1) β ⟨r, by omega⟩ :=
    (hV'.baseN_lt_bPsi (by omega) (Nat.lt_succ_self r)).trans_le (bPsi_mono_alpha hαβ.le _)
  have hE : E (bPsi (N + 1) β ⟨r, by omega⟩) := hR'.e (by omega)
  have hsumB : baseN r + a < bPsi (N + 1) β ⟨r, by omega⟩ := E_isPrincipal_add hE hbaseB haB
  have hpowB : ω ^ (baseN r + a) < bPsi (N + 1) β ⟨r, by omega⟩ := opow_lt_of_E hE hsumB
  have hlt : a + ω ^ (baseN r + a) < bPsi (N + 1) β ⟨r, by omega⟩ := E_isPrincipal_add hE haB hpowB
  exact hres.mono_ord hlt.le

theorem reflectC_mu {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (α : ℕ → O) :
    ReflectC N r hr α (ΩN (r + 1)) (mu R o ho) := by
  intro α' γ u _ _ hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
  obtain ⟨c, hle2, hV2, hα2β, haB2⟩ := validA_bump (by omega) hV'' hαβ hβm hR' haB haH
  let α2 := Function.update α'' r c
  have hcongr : ∀ m < r, α2 m = α'' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hα2' : ∀ m < r + 1, α' m ≤ α2 m :=
    fun m hm => (hα'' m hm).trans (hle2 m hm)
  have hf := (safeFB_boundedAlgs hr hR o ho).f_ok α2 γ a u v hV2
    (hullBelow_mono hα2' hγH) haB2.le (hu.mono_A hα2')
    ((InTree.congr_A hcongr).mpr hv)
  have haΩ : a < ΩN (r + 1) := haB.trans (bPsi_lt_omegaN_succ (N + 1) β ⟨r, by omega⟩)
  have hpow : ω ^ (baseN r + a) < ΩN (r + 1) :=
    omegaN_succ_pow (omegaN_succ_add (baseN_lt_omegaN_succ r) haΩ)
  have hpow' : ω ^ (baseN r + a) ≤ ω ^ ΩN (r + 1) := by
    rw [omegaN_succ_E r]; exact hpow.le
  have hβm2 : ∀ m < r, β < α2 m := fun m hm => by rw [hcongr m hm]; exact hβm m hm
  have hres := hf α2 β (fun _ _ => le_refl _)
    hV2 hα2β hβm2 (hR'.down (add_le_add_l γ hpow')) a v haB
    (by rw [hullBelow_congr hcongr]; exact haH)
    ((InTree.congr_A hcongr).mpr hv)
  exact (InTree.congr_A hcongr).mp hres

theorem reflectC_zero {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {α : ℕ → O} {δ : O} {c : C (sig r)}
    (hδH : δ ∈ HullBelow N (r + 1) α)
    (hc : ReflectC N r hr α δ c) :
    ReflectC N r hr α (δ + ΩN (r + 1)) (zero R o ho c) := by
  intro α' γ u hα' _ hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
  obtain ⟨c0, hle2, hV2, hα2β, haB2⟩ := validA_bump (by omega) hV'' hαβ hβm hR' haB haH
  let α2 := Function.update α'' r c0
  have hcongr : ∀ m < r, α2 m = α'' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hα2' : ∀ m < r + 1, α' m ≤ α2 m :=
    fun m hm => (hα'' m hm).trans (hle2 m hm)
  have hα2 : ∀ m < r + 1, α m ≤ α2 m :=
    fun m hm => (hα' m hm).trans (hα2' m hm)
  have hb := (safeFB_boundedAlgs hr hR o ho).b_ok α2 δ a c v hV2
    (hullBelow_mono hα2 hδH) haB2.le (hc.mono_A hα2)
    ((InTree.congr_A hcongr).mpr hv)
  have haΩ : a < ΩN (r + 1) := haB.trans (bPsi_lt_omegaN_succ (N + 1) β ⟨r, by omega⟩)
  have hpow : ω ^ (baseN r + a) < ΩN (r + 1) :=
    omegaN_succ_pow (omegaN_succ_add (baseN_lt_omegaN_succ r) haΩ)
  have hR2 : ReflectB N β (γ + ω ^ (δ + ω ^ (baseN r + a))) :=
    hR'.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone (add_le_add_l δ hpow.le)))
  have hβm2 : ∀ m < r, β < α2 m := fun m hm => by rw [hcongr m hm]; exact hβm m hm
  have hres := hb α2 γ u
    (fun _ _ => le_refl _) hV2 (hullBelow_mono hα2' hγH) (hu.mono_A hα2')
    α2 β (fun _ _ => le_refl _)
    hV2 hα2β hβm2 hR2 a v haB
    (by rw [hullBelow_congr hcongr]; exact haH)
    ((InTree.congr_A hcongr).mpr hv)
  exact (InTree.congr_A hcongr).mp hres

/-- Scoped reading theorem: `readScoped (zero R o ho) c t` shifts `ReflectC` by `ω ^ (ΩN (r + 1) + e)`
whenever `t : Tree (sig (r + 1))` satisfies `InTree N (r + 1) α e t`. -/
theorem reflectC_readScoped {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {α : ℕ → O} {δ e : O} {c : C (sig r)} {t : Tree (sig (r + 1))}
    (hδH : δ ∈ HullBelow N (r + 1) α)
    (hc : ReflectC N r hr α δ c)
    (ht : InTree N (r + 1) α e t) :
    ReflectC N r hr α (δ + ω ^ (ΩN (r + 1) + e)) (readScoped (zero R o ho) c t) := by
  induction t generalizing α δ e c with
  | z =>
    have hle : δ + ΩN (r + 1) ≤ δ + ω ^ (ΩN (r + 1) + e) := by
      refine add_le_add_l δ ?_
      calc ΩN (r + 1) = ω ^ ΩN (r + 1) := (omegaN_succ_E r).symm
        _ ≤ ω ^ (ΩN (r + 1) + e) := (isNormal_opow one_lt_omega0).monotone le_self_add
    exact (reflectC_zero hr hR o ho hδH hc).mono_δ hle
  | s t ih =>
    rw [inTree_s_iff] at ht
    obtain ⟨e', he'H, he'e, hte'⟩ := ht
    intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
    have hΩH : ΩN (r + 1) ∈ HullBelow N (r + 1) α' :=
      hullBelow_baseN hr (hV'.pos (by omega))
    have hδ' : δ ∈ HullBelow N (r + 1) α' := hullBelow_mono hα' hδH
    have he'' : e' ∈ HullBelow N (r + 1) α' := hullBelow_mono hα' he'H
    have hte'' : InTree N (r + 1) α' e' t := hte'.mono_A hα'
    have hiter : ∀ k : ℕ,
        ReflectC N r hr α' (δ + ω ^ (ΩN (r + 1) + e') * (k : O))
          ((fun d => readScoped (zero R o ho) d t)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc.mono_A hα'
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
        have hkH : δ + ω ^ (ΩN (r + 1) + e') * (k : O) ∈ HullBelow N (r + 1) α' :=
          hullBelow_add hδ'
            (hullBelow_mul_nat
              (hullBelow_exp (by omega) (hV'.floor (by omega)) (hullBelow_add hΩH he'')) k)
        exact ih hkH ihk hte''
    change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩)
      (.lim fun n => dy (fun d => readScoped (zero R o ho) d t) c n u v)
    rw [inTree_lim_iff]
    intro n
    have hlt := add_mul_nat_lt_opow δ (ΩN (r + 1)) e' e (2 ^ n) he'e
    have hR2 : ReflectB N β (γ + ω ^ (δ + ω ^ (ΩN (r + 1) + e') * ((2 ^ n : ℕ) : O))) :=
      hR'.down (add_le_add_l γ ((isNormal_opow one_lt_omega0).monotone hlt.le))
    exact hiter (2 ^ n) α' γ u (fun _ _ => le_refl _) hV' hγH hu α'' β hα'' hV'' hαβ hβm hR2 a v haB haH hv
  | lim f ih =>
    rw [inTree_lim_iff] at ht
    intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
    change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩)
      (.lim fun n => readScoped (zero R o ho) c (f n) u v)
    rw [inTree_lim_iff]
    exact fun n => ih n hδH hc (ht n) α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
  | ask i f ih =>
    rw [inTree_ask_iff] at ht
    intro α' γ u hα' hV' hγH hu α'' β hα'' hV'' hαβ hβm hR' a v haB haH hv
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    by_cases hi : i.val < (sig r).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig r).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      have hjr : j.val < r := Nat.lt_of_lt_of_eq j.isLt (sig_len r)
      rw [ownerEnv_oldSlot]
      change InTree N r α'' (bPsi (N + 1) β ⟨r, by omega⟩)
        (.ask j fun b => readScoped (zero R o ho) c (f (cast (oldSlot_get j).symm b)) u v)
      rw [inTree_ask_iff]
      intro α''' hα''' hV''' x hx
      obtain ⟨hcongr, hle2, hV2, htop2⟩ := validA_keep_top (by omega) hα''' hV'' hV'''
      let α2 := Function.update α''' r (α'' r)
      have hα2' : ∀ m < r + 1, α' m ≤ α2 m := fun m hm => (hα'' m hm).trans (hle2 m hm)
      have hα2 : ∀ m < r + 1, α m ≤ α2 m := fun m hm => (hα' m hm).trans (hα2' m hm)
      obtain ⟨hjN', bx, hbx, hbxT⟩ := hx
      have hbx2 : bx < bPsi (N + 1) (α2 j.val) ⟨j.val, hjN'⟩ := by
        change bx < bPsi (N + 1) (Function.update α''' r (α'' r) j.val) ⟨j.val, hjN'⟩
        rw [Function.update_of_ne (Nat.ne_of_lt hjr)]
        exact hbx
      have hbxT2 : InTree N j.val α2 bx x :=
        (InTree.congr_A fun m hm => hcongr m (hm.trans hjr)).mpr hbxT
      have hfx : InTree N (r + 1) α2 e
          (f (cast (sig_get (r + 1) (oldSlot j)).symm x)) :=
        ht α2 hα2 hV2 x ⟨hjN', bx, hbx2, hbxT2⟩
      have hcast :
          cast (oldSlot_get j).symm (cast (sig_get r j).symm x) =
          cast (sig_get (r + 1) (oldSlot j)).symm x :=
        cast_cast _ _ x
      have hβm2 : ∀ m < r, β < α2 m := fun m hm => by
        dsimp [α2]; rw [hcongr m hm]; exact (hβm m hm).trans_le (hα''' m hm)
      have hres := ih _ (hullBelow_mono hα2 hδH) (hc.mono_A hα2) hfx
        α2 γ u (fun _ _ => le_refl _) hV2
        (hullBelow_mono hα2' hγH) (hu.mono_A hα2')
        α2 β (fun _ _ => le_refl _) hV2
        (by dsimp [α2]; rw [htop2]; exact hαβ) hβm2 hR' a v haB
        (by rw [hullBelow_congr hcongr]; exact hullBelow_mono hα''' haH)
        ((InTree.congr_A hcongr).mpr (hv.mono_A hα'''))
      exact hcast.symm ▸ (InTree.congr_A hcongr).mp hres
    · have heq : i = newSlot (sig r) := eq_newSlot_of_not_old i hi
      subst heq
      rw [ownerEnv_newSlot]
      obtain ⟨c0, hle2, hV2, hα2β, haB2⟩ := validA_bump (by omega) hV'' hαβ hβm hR' haB haH
      let α2 := Function.update α'' r c0
      have hcongr : ∀ m < r, α2 m = α'' m :=
        fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
      have hα2' : ∀ m < r + 1, α' m ≤ α2 m :=
        fun m hm => (hα'' m hm).trans (hle2 m hm)
      have hα2 : ∀ m < r + 1, α m ≤ α2 m :=
        fun m hm => (hα' m hm).trans (hα2' m hm)
      have hval : (newSlot (sig r)).val = r := by simp [newSlot, sig_len]
      have hv_cast : InTree N (newSlot (sig r)).val α2 a (cast (by rw [hval]) v) :=
        ((InTree.congr_A hcongr).mpr hv).cast_r hval.symm
      have haB2' : a < bPsi (N + 1) (α2 (newSlot (sig r)).val) ⟨(newSlot (sig r)).val, by omega⟩ := by
        have hfin : (⟨(newSlot (sig r)).val, by omega⟩ : Fin (N + 2)) = ⟨r, by omega⟩ :=
          Fin.ext hval
        rw [hfin, hval]; exact haB2
      have hfx : InTree N (r + 1) α2 e
          (f (cast (sig_get (r + 1) (newSlot (sig r))).symm (cast (by rw [hval]) v))) :=
        ht α2 hα2 hV2 (cast (by rw [hval]) v) ⟨by omega, a, haB2', hv_cast⟩
      have hcast :
          cast (sig_get (r + 1) (newSlot (sig r))).symm (cast (by rw [hval]) v) =
          cast (newSlot_get (sig r)).symm v :=
        cast_cast _ _ v
      rw [hcast] at hfx
      have hβm2 : ∀ m < r, β < α2 m := fun m hm => by rw [hcongr m hm]; exact hβm m hm
      have hres := ih _ (hullBelow_mono hα2 hδH) (hc.mono_A hα2) hfx
        α2 γ u (fun _ _ => le_refl _) hV2
        (hullBelow_mono hα2' hγH) (hu.mono_A hα2')
        α2 β (fun _ _ => le_refl _)
        hV2 hα2β hβm2 hR' a v haB
        (by rw [hullBelow_congr hcongr]; exact haH)
        ((InTree.congr_A hcongr).mpr hv)
      exact (InTree.congr_A hcongr).mp hres

theorem inTree_singleHead {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    {α : ℕ → O} {a : O} {v : Tree (sig r)}
    (hV : ValidA N (r + 1) α) (haM : a ≤ bPsi (N + 1) (α r) ⟨r, by omega⟩)
    (hv : InTree N r α a v) :
    InTree N (r + 1) α (ω ^ (baseN (r + 1) + a)) (singleHead R o ho v) := by
  have hR' : ReadyOk N (r + 1) (R.push o ho) := hR.push (by omega) o ho
  have ho' : Bounded (sig (r + 1)).length o := ho.mono (by simp [sig, extend])
  have hres := safeI_boundedAlgs (Nat.succ_le_of_lt hr) hR' o ho' α 0 a .z
    (DotConeOwnerComposition.weaken v) hV (hullBelow_zero_mem N (r + 1) α)
    (inTree_z N (r + 1) α 0) (hv.weaken (by omega) haM)
  rw [zero_add] at hres
  exact hres

theorem reflectU_singleton {N r : ℕ} (hr : r < N) {G : Config (sig r)} {R : Ready G}
    (hR : ReadyOk N r R) (o : DotConeForest.Form) (ho : Bounded (sig r).length o)
    (α : ℕ → O) :
    ReflectU N r hr α (ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)))) (singleton R o ho) := by
  intro α' β _ hV' hαβ hβm hR' a v haB haH hv
  obtain ⟨c0, hle2, hV2, hα2β, haB2⟩ := validA_bump (by omega) hV' hαβ hβm hR' haB haH
  let α2 := Function.update α' r c0
  have hcongr : ∀ m < r, α2 m = α' m :=
    fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
  have hv2 : InTree N r α2 a v := (InTree.congr_A hcongr).mpr hv
  have hhead : InTree N (r + 1) α2 (ω ^ (baseN (r + 1) + a)) (singleHead R o ho v) :=
    inTree_singleHead hr hR o ho hV2 haB2.le hv2
  have hmu : ReflectC N r hr α2 (ΩN (r + 1)) (mu R o ho) := reflectC_mu hr hR o ho α2
  have hread := reflectC_readScoped hr hR o ho (hullBelow_baseN hr (hV2.pos (by omega))) hmu hhead
  have hseed : ReflectU N r hr α2 0 (seed R o ho) := reflectU_seed hr hR o ho α2
  have hu := hread α2 0 (seed R o ho) (fun _ _ => le_refl _) hV2 (hullBelow_zero_mem N (r + 1) α2) hseed
  have hr1N : baseN (r + 1) ≤ baseN N := baseN_mono hr
  have haΩ : a < ΩN (r + 1) := haB.trans (bPsi_lt_omegaN_succ (N + 1) β ⟨r, by omega⟩)
  have haN : a ≤ baseN N := haΩ.le.trans hr1N
  have hle :
      0 + ω ^ (ΩN (r + 1) + ω ^ (ΩN (r + 1) + ω ^ (baseN (r + 1) + a))) ≤
      ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N))) := by
    rw [zero_add]
    refine (isNormal_opow one_lt_omega0).monotone ?_
    refine add_le_add hr1N ?_
    refine (isNormal_opow one_lt_omega0).monotone ?_
    refine add_le_add hr1N ?_
    exact (isNormal_opow one_lt_omega0).monotone (add_le_add hr1N haN)
  have hβm2 : ∀ m < r, β < α2 m := fun m hm => by rw [hcongr m hm]; exact hβm m hm
  have hres := hu α2 β (fun _ _ => le_refl _) hV2 hα2β hβm2 (hR'.down hle) a v haB
    (by rw [hullBelow_congr hcongr]; exact haH) hv2
  exact (InTree.congr_A hcongr).mp hres

end OperatorBounds


/-! ### Section 4: Uniform Buchholz Upper Bounds on `pendingPositive`, `compactTree`, `fundamentalTree`, and `Bheight ≤ O` -/

section UniformBounds

/-- Closed-form ordinal bound `γBound N n < ΩN (N + 1)` for `pendingPositive n` inside the
`(N + 1)`-cardinal Buchholz system. Built solely from `baseN N`, `+`, and `ω^(_)`. -/
noncomputable def γBound (N : ℕ) : ℕ → O
  | 0 => ω ^ (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)))
  | n + 1 => γBound N n + ω ^ (baseN N + ω ^ (baseN N + baseN N))

theorem γBound_lt_omegaN_succ (N : ℕ) : ∀ n, γBound N n < ΩN (N + 1)
  | 0 => by
    have hE := omegaN_succ_E N
    have hb : baseN N < ΩN (N + 1) := baseN_lt_omegaN_succ N
    have h1 := E_isPrincipal_add hE hb hb
    have h2 := opow_lt_of_E hE h1
    have h3 := E_isPrincipal_add hE hb h2
    have h4 := opow_lt_of_E hE h3
    have h5 := E_isPrincipal_add hE hb h4
    exact opow_lt_of_E hE h5
  | n + 1 => by
    have hE := omegaN_succ_E N
    have hb : baseN N < ΩN (N + 1) := baseN_lt_omegaN_succ N
    have h1 := E_isPrincipal_add hE hb hb
    have h2 := opow_lt_of_E hE h1
    have h3 := E_isPrincipal_add hE hb h2
    have h4 := opow_lt_of_E hE h3
    exact E_isPrincipal_add hE (γBound_lt_omegaN_succ N n) h4

theorem γBound_mem_bCl {N : ℕ} {η : O} {v : Fin (N + 2)} (hF : FloorOk N η) :
    ∀ n, bCl (N + 1) η v (γBound N n)
  | 0 => by
    have hE := omegaN_succ_E N
    have hb_lt : baseN N < ΩN (N + 1) := baseN_lt_omegaN_succ N
    have hb : bCl (N + 1) η v (baseN N) := bCl_baseN hF.1 v (Nat.le_succ N)
    have h1 : bCl (N + 1) η v (baseN N + baseN N) := bCl_add hb hb
    have h1_lt : baseN N + baseN N < ΩN (N + 1) := E_isPrincipal_add hE hb_lt hb_lt
    have h2 : bCl (N + 1) η v (ω ^ (baseN N + baseN N)) :=
      bCl_opow_of_lt_omegaN (Nat.succ_le_succ (Nat.zero_le N)) hF.1 hF.2 h1 h1_lt
    have h2_lt : ω ^ (baseN N + baseN N) < ΩN (N + 1) := opow_lt_of_E hE h1_lt
    have h3 : bCl (N + 1) η v (baseN N + ω ^ (baseN N + baseN N)) := bCl_add hb h2
    have h3_lt : baseN N + ω ^ (baseN N + baseN N) < ΩN (N + 1) := E_isPrincipal_add hE hb_lt h2_lt
    have h4 : bCl (N + 1) η v (ω ^ (baseN N + ω ^ (baseN N + baseN N))) :=
      bCl_opow_of_lt_omegaN (Nat.succ_le_succ (Nat.zero_le N)) hF.1 hF.2 h3 h3_lt
    have h4_lt : ω ^ (baseN N + ω ^ (baseN N + baseN N)) < ΩN (N + 1) := opow_lt_of_E hE h3_lt
    have h5 : bCl (N + 1) η v (baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N))) := bCl_add hb h4
    have h5_lt : baseN N + ω ^ (baseN N + ω ^ (baseN N + baseN N)) < ΩN (N + 1) :=
      E_isPrincipal_add hE hb_lt h4_lt
    exact bCl_opow_of_lt_omegaN (Nat.succ_le_succ (Nat.zero_le N)) hF.1 hF.2 h5 h5_lt
  | n + 1 => by
    have hE := omegaN_succ_E N
    have hb_lt : baseN N < ΩN (N + 1) := baseN_lt_omegaN_succ N
    have hb : bCl (N + 1) η v (baseN N) := bCl_baseN hF.1 v (Nat.le_succ N)
    have h1 : bCl (N + 1) η v (baseN N + baseN N) := bCl_add hb hb
    have h1_lt : baseN N + baseN N < ΩN (N + 1) := E_isPrincipal_add hE hb_lt hb_lt
    have h2 : bCl (N + 1) η v (ω ^ (baseN N + baseN N)) :=
      bCl_opow_of_lt_omegaN (Nat.succ_le_succ (Nat.zero_le N)) hF.1 hF.2 h1 h1_lt
    have h2_lt : ω ^ (baseN N + baseN N) < ΩN (N + 1) := opow_lt_of_E hE h1_lt
    have h3 : bCl (N + 1) η v (baseN N + ω ^ (baseN N + baseN N)) := bCl_add hb h2
    have h3_lt : baseN N + ω ^ (baseN N + baseN N) < ΩN (N + 1) := E_isPrincipal_add hE hb_lt h2_lt
    have h4 : bCl (N + 1) η v (ω ^ (baseN N + ω ^ (baseN N + baseN N))) :=
      bCl_opow_of_lt_omegaN (Nat.succ_le_succ (Nat.zero_le N)) hF.1 hF.2 h3 h3_lt
    exact bCl_add (γBound_mem_bCl hF n) h4

theorem γBound_mem_hullBelow {N k : ℕ} (hk : k ≤ N + 1) {α : ℕ → O} (hV : ValidA N k α) (n : ℕ) :
    γBound N n ∈ HullBelow N k α :=
  ⟨γBound_lt_omegaN_succ N n, fun m hm _ => γBound_mem_bCl (hV.floor hk m hm) n⟩

theorem γBound_add_one_lt_succ (N n : ℕ) : γBound N n + 1 < γBound N (n + 1) := by
  change γBound N n + 1 < γBound N n + ω ^ (baseN N + ω ^ (baseN N + baseN N))
  refine add_lt_add_l (γBound N n) ?_
  simp

/-- Floor cap at recursion depth `n`: `ΩN (N + 1) * ω ^ (1 + γBound N n)`. -/
noncomputable def floorN (N n : ℕ) : O :=
  ΩN (N + 1) * ω ^ (1 + γBound N n)

theorem floorN_floorOk (N n : ℕ) : FloorOk N (floorN N n) := by
  simpa [floorN, zero_add] using (ReflectB.add_mul_opow N 0 (γBound N n)).floor

theorem floorN_mem_bCl {N : ℕ} {η : O} {v : Fin (N + 2)} (hF : FloorOk N η) (n : ℕ) :
    bCl (N + 1) η v (floorN N n) :=
  bCl_mul_omega0_opow_of_floorOk hF (γBound_lt_omegaN_succ N n) (γBound_mem_bCl hF n)

theorem floorN_add_self_lt_succ (N n : ℕ) :
    floorN N n + floorN N n < floorN N (n + 1) := by
  unfold floorN
  have h1 : ΩN (N + 1) * ω ^ (1 + γBound N n) + ΩN (N + 1) * ω ^ (1 + γBound N n) =
      ΩN (N + 1) * ω ^ (1 + γBound N n) * (2 : O) := by
    rw [show (2 : O) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
  have h2 : ΩN (N + 1) * ω ^ (1 + γBound N n) * (2 : O) <
      ΩN (N + 1) * ω ^ (1 + γBound N n) * ω :=
    mul_lt_mul_l (mul_pos (omegaN_pos (N + 1)) (opow_pos _ omega0_pos))
      (Ordinal.natCast_lt_omega0 2)
  have h3 : ΩN (N + 1) * ω ^ (1 + γBound N n) * ω =
      ΩN (N + 1) * ω ^ (1 + γBound N n + 1) := by
    rw [mul_assoc, ← opow_add_one]
  have h4 : 1 + γBound N n + 1 ≤ 1 + γBound N (n + 1) := by
    rw [add_assoc]
    exact add_le_add_l 1 (γBound_add_one_lt_succ N n).le
  have h5 : ΩN (N + 1) * ω ^ (1 + γBound N n + 1) ≤
      ΩN (N + 1) * ω ^ (1 + γBound N (n + 1)) :=
    mul_le_mul_right ((isNormal_opow one_lt_omega0).monotone h4) (ΩN (N + 1))
  exact h1.le.trans_lt (h2.trans_le (h3.le.trans h5))

theorem floorN_lt_succ (N n : ℕ) : floorN N n < floorN N (n + 1) :=
  (lt_add_of_pos_right (floorN N n) (floorN_floorOk N n).1).trans (floorN_add_self_lt_succ N n)

private theorem mul_lt_of_E {a b c : O} (hc : E c) (ha : a < c) (hb : b < c) : a * b < c := by
  have h1 : a ≤ ω ^ a := Ordinal.right_le_opow a one_lt_omega0
  have h2 : b ≤ ω ^ b := Ordinal.right_le_opow b one_lt_omega0
  have h3 : a * b ≤ ω ^ (a + b) := by
    rw [opow_add]
    exact (mul_le_mul_left h1 b).trans (mul_le_mul_right h2 (ω ^ a))
  exact h3.trans_lt (opow_lt_of_E hc (E_isPrincipal_add hc ha hb))

theorem floorN_add_self_lt_capN (N n : ℕ) :
    floorN N n + floorN N n < capN (N + 1) := by
  have hE : E (capN (N + 1)) := capN_E (N + 1)
  have hΩlt : ΩN (N + 1) < capN (N + 1) := by
    simpa [baseN] using baseN_lt_capN (N + 1)
  have h1γ : 1 + γBound N n < capN (N + 1) :=
    (E_isPrincipal_add (omegaN_succ_E N) (one_lt_of_E (omegaN_succ_E N))
      (γBound_lt_omegaN_succ N n)).trans hΩlt
  have hfl : floorN N n < capN (N + 1) :=
    mul_lt_of_E hE hΩlt (opow_lt_of_E hE h1γ)
  exact E_isPrincipal_add hE hfl hfl

/-- Main inductive Buchholz reflection bound on `pendingPositive n` for all `r + n < N`
when `floorN N n ≤ α r`. -/
theorem reflectU_pendingPositive (N : ℕ) :
    ∀ (n r : ℕ) (hrn : r + n < N),
    ∀ {G : Config (sig r)} (R : Ready G), ReadyOk N r R →
    ∀ (o : DotConeForest.Form) (ho : Bounded (sig r).length o) (α : ℕ → O),
      floorN N n ≤ α r →
      ReflectU N r (by omega) α (γBound N n) (pendingPositive n R o ho)
  | 0, r, hrN, _, R, hR, o, ho, α, _ =>
    reflectU_singleton (by omega) hR o ho α
  | n + 1, r, hrnN, G, R, hR, o, ho, α, hfloor => by
    have hrN : r < N := by omega
    have hr1nN : (r + 1) + n < N := by omega
    have hr1N : r + 1 < N := by omega
    have hr2N : r + 2 ≤ N := by omega
    have ih_cur : ReflectU N r hrN α (γBound N n) (pendingPositive n R o ho) :=
      reflectU_pendingPositive N n r (by omega) R hR o ho α
        ((floorN_lt_succ N n).le.trans hfloor)
    intro α' β hα' hV' hαβ hβm hR' a v haB haH hv
    have hfloor' : floorN N (n + 1) ≤ α' r := hfloor.trans (hα' r (Nat.lt_succ_self r))
    -- Construct valid cap vector α1 extending α' at r + 1 with floorN N n, and cap β1 = floorN N n + floorN N n
    let α1 := Function.update α' (r + 1) (floorN N n)
    have hcongr1 : ∀ m < r + 1, α1 m = α' m :=
      fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _
    have hV1 : ValidA N (r + 2) α1 := by
      refine validA_update_top (by omega) hV' (floorN_floorOk N n)
        (floorN_mem_bCl (floorN_floorOk N n) n) fun m hm hmN => ?_
      have hα'rm : α' r ≤ α' m := hV'.anti (by omega) (Nat.lt_succ_iff.mp hm) (Nat.lt_succ_self r)
      exact ⟨(floorN_lt_succ N n).trans_le (hfloor'.trans hα'rm),
        floorN_mem_bCl (hV'.floor (by omega) m hm) n⟩
    set β1 := floorN N n + floorN N n
    have hα1β1 : α1 (r + 1) < β1 := by
      change Function.update α' (r + 1) (floorN N n) (r + 1) < floorN N n + floorN N n
      rw [Function.update_self]
      exact lt_add_of_pos_right _ (floorN_floorOk N n).1
    have hβ1m : ∀ m < r + 1, β1 < α1 m := by
      intro m hm
      rw [hcongr1 m hm]
      have hα'rm : α' r ≤ α' m := hV'.anti (by omega) (Nat.lt_succ_iff.mp hm) (Nat.lt_succ_self r)
      exact (floorN_add_self_lt_succ N n).trans_le (hfloor'.trans hα'rm)
    have hRβ1 : ReflectB N β1 (γBound N n) := ReflectB.add_mul_opow N (floorN N n) (γBound N n)
    have hfloor1 : floorN N n ≤ α1 (r + 1) := by
      change floorN N n ≤ Function.update α' (r + 1) (floorN N n) (r + 1)
      rw [Function.update_self]
    have ih_push : ReflectU N (r + 1) hr1N α1 (γBound N n)
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o)) :=
      reflectU_pendingPositive N n (r + 1) hr1nN (R.push o ho) (hR.push (by omega) o ho)
        (active G o) (active_bounded G o) α1 hfloor1
    set B1 := bPsi (N + 1) β1 ⟨r + 1, by omega⟩
    have h0B1 : (0 : O) < B1 := bPsi_pos ..
    have ht1 : InTree N (r + 1) α1 B1
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o) .z) :=
      ih_push α1 β1 (fun _ _ => le_refl _) hV1 hα1β1 hβ1m hRβ1 0 .z h0B1
        (hullBelow_zero_mem N (r + 1) α1) (inTree_z N (r + 1) α1 0)
    have ht' : InTree N (r + 1) α' B1
        (pendingPositive n (R.push o ho) (active G o) (active_bounded G o) .z) :=
      (InTree.congr_A hcongr1).mp ht1
    have hmu : ReflectC N r hrN α' (ΩN (r + 1)) (mu R o ho) := reflectC_mu hrN hR o ho α'
    have hread := reflectC_readScoped hrN hR o ho (hullBelow_baseN hrN (hV'.pos (by omega))) hmu ht'
    have hu := hread α' (γBound N n) (pendingPositive n R o ho) (fun _ _ => le_refl _) hV'
      (γBound_mem_hullBelow (by omega) hV' n) (ih_cur.mono_A hα')
    have hB1Ω : B1 < ΩN (r + 2) := bPsi_lt_omegaN_succ (N + 1) β1 ⟨r + 1, by omega⟩
    have hB1N : B1 ≤ baseN N := hB1Ω.le.trans (baseN_mono hr2N)
    have hr1le : ΩN (r + 1) ≤ baseN N := baseN_mono hrN
    have hle :
        γBound N n + ω ^ (ΩN (r + 1) + ω ^ (ΩN (r + 1) + B1)) ≤ γBound N (n + 1) := by
      change γBound N n + ω ^ (ΩN (r + 1) + ω ^ (ΩN (r + 1) + B1)) ≤
        γBound N n + ω ^ (baseN N + ω ^ (baseN N + baseN N))
      refine add_le_add_l (γBound N n) ((isNormal_opow one_lt_omega0).monotone ?_)
      exact add_le_add hr1le ((isNormal_opow one_lt_omega0).monotone (add_le_add hr1le hB1N))
    exact hu α' β (fun _ _ => le_refl _) hV' hαβ hβm (hR'.down hle) a v haB haH hv

/-- **Unconditional ZFC Buchholz Upper Bound on `compactTree (n + 1)`**:
`height (compactTree (n + 1)) < bPsi (n + 2) (capN (n + 2)) 0`. -/
theorem compactTree_succ_height_lt_bPsi (n : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.compactTree (n + 1)) <
      bPsi (n + 2) (capN (n + 2)) ⟨0, Nat.zero_lt_succ _⟩ := by
  let N := n + 1
  let α : ℕ → O := fun _ => floorN N n
  have hV : ValidA N 1 α := by
    intro k hk hkN
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact ⟨floorN_floorOk N n, floorN_mem_bCl (floorN_floorOk N n) n,
      fun m hm => False.elim (Nat.not_lt_zero m hm)⟩
  have href := reflectU_pendingPositive N n 0 (by omega) R0 (readyOk_R0 N)
    none (bounded_none 0) α le_rfl
  set β := floorN N n + floorN N n
  have hαβ : α 0 < β := lt_add_of_pos_right _ (floorN_floorOk N n).1
  have hβm : ∀ m < 0, β < α m := fun _ hm => False.elim (Nat.not_lt_zero _ hm)
  have hRβ : ReflectB N β (γBound N n) := ReflectB.add_mul_opow N (floorN N n) (γBound N n)
  have ht : InTree N 0 α (bPsi (N + 1) β ⟨0, by omega⟩) (DotConeCompactRank.compactTree (n + 1)) :=
    href α β (fun _ _ => le_refl _) hV hαβ hβm hRβ 0 .z (bPsi_pos ..)
      (hullBelow_zero_mem N 0 α) (inTree_z N 0 α 0)
  have hle : DotConeCompactRank.height (DotConeCompactRank.compactTree (n + 1)) ≤
      bPsi (N + 1) β ⟨0, by omega⟩ :=
    height_le_of_inTree ht
  have hβ_lt : β < capN (N + 1) := floorN_add_self_lt_capN N n
  have hβ_self : bCl (N + 1) β ⟨0, by omega⟩ β :=
    bCl_add (floorN_mem_bCl hRβ.floor n) (floorN_mem_bCl hRβ.floor n)
  exact hle.trans_lt (bPsi_strictMono_normal hβ_lt (bCl_mono_alpha hβ_lt.le hβ_self) hβ_self)

/-- **Exact Level Bound on `compactTree (n + 1)`**:
`height (compactTree (n + 1)) < index (level (n + 2))`. -/
theorem compactTree_succ_height_lt_index_level (n : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.compactTree (n + 1)) <
      index (level (n + 2)) := by
  rw [index_level_eq_bPsi (n + 2)]
  exact compactTree_succ_height_lt_bPsi n

/-- Base case `compactTree 0`: exact height `1`, strictly below `index (level 1)`. -/
theorem compactTree_zero_height :
    DotConeCompactRank.height (DotConeCompactRank.compactTree 0) = 1 := by
  simp [DotConeCompactRank.compactTree, pendingExact, seed, boundedAlgs, nodeAlgs, nodeI,
    DotConeCompactRank.height]

theorem compactTree_zero_height_lt_index_level :
    DotConeCompactRank.height (DotConeCompactRank.compactTree 0) < index (level 1) := by
  rw [compactTree_zero_height, index_level_eq_bPsi 1]
  have hF : FloorOk 0 (capN 1) := ⟨capN_pos 1, fun δ hδ =>
    (E_isPrincipal_add (capN_E 1) hδ (by simpa [baseN] using baseN_lt_capN 1)).le⟩
  exact one_lt_of_E (hF.e (r := 0) (by omega))

/-- Uniform Buchholz-level upper bound on every `DotConeCompactRank.compactTree n`. -/
theorem compactTree_height_lt_index_level (n : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.compactTree n) <
      index (level (n + 1)) := by
  cases n with
  | zero => exact compactTree_zero_height_lt_index_level
  | succ n => exact compactTree_succ_height_lt_index_level n

/-- Uniform Buchholz-level upper bound on every fundamental tree `DotConeCompactRank.fundamentalTree m`. -/
theorem fundamentalTree_height_lt_index_level (m : ℕ) :
    DotConeCompactRank.height (DotConeCompactRank.fundamentalTree m) <
      index (level (2 ^ (m + 1) + 1)) := by
  unfold DotConeCompactRank.fundamentalTree
  have hpos : 0 < 2 ^ (m + 1) := Nat.pos_of_ne_zero (by positivity)
  have hsub : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
  have hlt := compactTree_succ_height_lt_index_level (2 ^ (m + 1) - 1)
  have harg : 2 ^ (m + 1) - 1 + 2 = 2 ^ (m + 1) + 1 := by omega
  rwa [hsub, harg] at hlt

/-- **CONE Up (Unconditional ZFC)**: `DotConeCompactRank.Bheight ≤ DotBuchholzReference.O`. -/
theorem Bheight_le_O : DotConeCompactRank.Bheight ≤ DotBuchholzReference.O := by
  unfold DotConeCompactRank.Bheight
  refine Ordinal.iSup_le fun m => ?_
  exact (fundamentalTree_height_lt_index_level m).le.trans (Ordinal.typein_lt_type _ _).le

/-- Combined with `BOFixedPoint.bo_iff_height`, `HasRankRaw Named.bo O` now reduces solely to
the lower bound `CONE Down` (`DotBuchholzReference.O ≤ DotConeCompactRank.Bheight`). -/
theorem hasRankRaw_bo_O_of_O_le_Bheight
    (hLower : DotBuchholzReference.O ≤ DotConeCompactRank.Bheight) :
    HasRankRaw Named.bo DotBuchholzReference.O :=
  BOFixedPoint.bo_iff_height.mpr (le_antisymm Bheight_le_O hLower)

end UniformBounds

/-! ### Section 5: `R1Calculator` Check Below `ε₀` & Axiom Audit -/

theorem r1_endpoint_one :
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 := by
  decide

#print axioms compactTree_zero_height
#print axioms compactTree_succ_height_lt_bPsi
#print axioms compactTree_succ_height_lt_index_level
#print axioms compactTree_height_lt_index_level
#print axioms fundamentalTree_height_lt_index_level
#print axioms Bheight_le_O
#print axioms hasRankRaw_bo_O_of_O_le_Bheight
#print axioms r1_endpoint_one

end LogicUnity.CrossRepo.ConeUpBuchholzBound

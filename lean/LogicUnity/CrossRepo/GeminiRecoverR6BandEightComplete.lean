import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge
import LogicUnity.CrossRepo.GeminiRecoverTwoPoints

/-!
# RECOVER: Unconditional Stage-8 Rigidity on the `[σ, γ 3)` (`R6`) Band

Advances Row 12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER` in `ROADMAP.md`) at stage
`n = 8` (`256` numerals, strict ceiling `γ 8`) by settling the entire `[σ, γ 3)` (`R6`) band
unconditionally across arbitrary limit ranks `o, o'` (in arbitrary universes `u, v`) and
arbitrary unrelated strong movers `z : Self ho`, `z' : Self ho'`:

1. **Universal Supremum Equivariance & the `τ = sup_{y < γ 2} z(y)` Threshold**:
   - `act_sup_of_strict_sup`, `act_mu_eq_mu_app`, `tau z < γ 4`,
   - `act_num_sixteen_lt_act_num_fifteen_tau : ∀ w < γ 6, 16(w) < 15(tau z)`,
   - `act_num_fifteen_tau_lt_act_num_two_mu3 : 15(tau z) < 2(mu3 z)`,
   - `act_num_eighteen_lt_act_z_sigma : ∀ x < γ 3, 18(x) < z(sigma z)`.
2. **Pure-Kernel Verified `A_8` (`N = 256`, `a ≥ 1`) and `A_9` (`N = 512`, `a ≥ 1`) Tables**:
   - `a8_table_ok : checkTable 256 1 a8Tbl = true := by decide`,
   - `a9_low_ok : checkTableHalf 256 1 a8Tbl a9LowTbl = true := by decide` (using `value_half_row`
     and `value_upper_half`),
   - yielding exact equality `act (app (num a) (num b)) x = act (num (a8 a b)) x` strictly below
     `γ 8`, and exact `act_z_gamma_three : z(γ 3) = γ 8` from `value 512 1 8 = 256`.
3. **Unconditional Stage-8 `[σ, γ 3)` (`R6`) Atlas Rigidity**:
   - Every `x ∈ [sigma z, γ 3)` realizes the exact same 17-rank, 89-live-letter stage-8 signature
     `sigOfRank 8 rk8_R6`: `sig_eight_eq_rk8_R6` (167 dead numerals `≥ γ 8`).
   - `r6BandAtlas_eight_eq_singleton : R6BandAtlas z 8 = {sigOfRank 8 rk8_R6}`.
   - `r6BandAtlas_eight_eq : R6BandAtlas z 8 = R6BandAtlas z' 8`.
   - `not_separating_in_R6_stage_eight`: no stage-8 separating point can lie in `[sigma z, γ 3)`.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open AppDyadicCritical hiding sig
open RoadRecover DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullOrbitAgeIff
open GeminiRecoverUnrelatedMovers2 hiding Letters Signature sig output Atlas
open GeminiRecoverAtlasBridge
open scoped Classical

universe u v

/-! ## Section 1. Universal Supremum Equivariance and Shifted Thresholds -/

section SupremumEquivariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "H" => horizon ho

private noncomputable abbrev k0 (g : Self ho) : Set.Iio o := (Alg).crit g
private noncomputable abbrev k1 (g : Self ho) : Set.Iio o := (Alg).act g (k0 g)
private noncomputable abbrev k2 (g : Self ho) : Set.Iio o := (Alg).act g (k1 g)

private theorem form_sup_upper :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ i : Space o, belongs (y ()) i → objMem i (p 1) →
        ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem w (p 2)) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 1))
  apply Form.exObj
  apply Form.conj (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2))

private theorem form_sup_cofinal :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ u : Space o, belongs (y ()) u → objMem u (p 2) →
        ∃ i : Space o, belongs (y ()) i ∧ objMem i (p 1) ∧
          ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem u w) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
  apply Form.exObj
  apply Form.conj (Form.hold () (Sum.inr ()))
  apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1)))
  apply Form.exObj
  apply Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())

/-- **Universal Supremum Equivariance**:
    if `s = sup_{y < b} h(y)` strictly, then `g(s) = sup_{w < g(b)} (app g h)(w)` strictly. -/
theorem act_sup_of_strict_sup (g h : Self ho) {b s : Set.Iio o}
    (hupper : ∀ y : Set.Iio o, y < b → (Alg).act h y < s)
    (hcof : ∀ u : Set.Iio o, u < s → ∃ y : Set.Iio o, y < b ∧ u < (Alg).act h y) :
    (∀ w : Set.Iio o, w < (Alg).act g b → (Alg).act ((Alg).app g h) w < (Alg).act g s) ∧
    (∀ u : Set.Iio o, u < (Alg).act g s →
      ∃ w : Set.Iio o, w < (Alg).act g b ∧ u < (Alg).act ((Alg).app g h) w) := by
  obtain ⟨a, ha⟩ := Horizon.code h.val b
  have hrep := Horizon.represented g.val h.val b a ha
  have hgb : g.val.val (levels o b) = levels o ((Alg).act g b) := (Horizon.point_index g.val b).symm
  have hgs : g.val.val (levels o s) = levels o ((Alg).act g s) := (Horizon.point_index g.val s).symm
  have h1base : ∀ i : Space o, belongs (hierarchy o) i → objMem i (levels o b) →
      ∃ w : Space o, Hierarchy.read a i = w ∧ objMem w (levels o s) := by
    intro i hi hib
    obtain ⟨y, rfl⟩ := in_hierarchy.mp hi
    have hyb : y < b := level_lt.mp hib
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) := by
      have hr := ha (levels o y) hib
      exact hr.trans (Horizon.point_index h.val y).symm
    exact ⟨levels o ((Alg).act h y), hread, level_lt.mpr (hupper y hyb)⟩
  have h2base : ∀ u : Space o, belongs (hierarchy o) u → objMem u (levels o s) →
      ∃ i : Space o, belongs (hierarchy o) i ∧ objMem i (levels o b) ∧
        ∃ w : Space o, Hierarchy.read a i = w ∧ objMem u w := by
    intro u hu hus
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hu
    obtain ⟨y, hyb, hξy⟩ := hcof ξ (level_lt.mp hus)
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) := by
      have hr := ha (levels o y) (level_lt.mpr hyb)
      exact hr.trans (Horizon.point_index h.val y).symm
    exact ⟨levels o y, in_hierarchy.mpr ⟨y, rfl⟩, level_lt.mpr hyb,
      levels o ((Alg).act h y), hread, level_lt.mpr hξy⟩
  have h1t := (Strong.form g.prop form_sup_upper ![a, levels o b, levels o s]).mp h1base
  have h2t := (Strong.form g.prop form_sup_cofinal ![a, levels o b, levels o s]).mp h2base
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1t h2t
  constructor
  · intro w hw
    have hmem : objMem (levels o w) (g.val.val (levels o b)) := by rw [hgb]; exact level_lt.mpr hw
    obtain ⟨v, hvread, hvlt⟩ := h1t (levels o w) (in_hierarchy.mpr ⟨w, rfl⟩) hmem
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) := by
      have hr := hrep (levels o w) (level_lt.mpr hw)
      exact hr.trans (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw, hgs] at hvlt
    exact level_lt.mp hvlt
  · intro u hu
    have hmem : objMem (levels o u) (g.val.val (levels o s)) := by rw [hgs]; exact level_lt.mpr hu
    obtain ⟨i, hi, hib, v, hvread, huv⟩ := h2t (levels o u) (in_hierarchy.mpr ⟨u, rfl⟩) hmem
    obtain ⟨w, rfl⟩ := in_hierarchy.mp hi
    rw [hgb] at hib
    have hwb : w < (Alg).act g b := level_lt.mp hib
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) := by
      have hr := hrep (levels o w) (level_lt.mpr hwb)
      exact hr.trans (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw] at huv
    exact ⟨w, hwb, level_lt.mp huv⟩

/-- **Exact `mu`-equivariance**: `g(mu h) = mu (app g h)` for all strong movers `g, h`. -/
theorem act_mu_eq_mu_app (g h : Self ho) :
    (Alg).act g (mu h) = mu ((Alg).app g h) := by
  have hk1 : (Alg).act g (k1 h) = k1 ((Alg).app g h) := by
    change (Alg).act g ((Alg).act h ((Alg).crit h)) =
      (Alg).act ((Alg).app g h) ((Alg).crit ((Alg).app g h))
    rw [(Alg).crit_app, (Alg).act_app]
  obtain ⟨hup, hcof⟩ := act_sup_of_strict_sup g h (b := k1 h) (s := mu h)
    (fun y hy => act_z_lt_mu h hy)
    (fun u hu => lt_mu_exists h hu)
  rw [hk1] at hup hcof
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨w, hw, hlt'⟩ := hcof (mu ((Alg).app g h)) hlt
    exact hlt'.not_ge (act_z_le_mu ((Alg).app g h) hw)
  · by_contra! hlt
    obtain ⟨w, hw, hlt'⟩ := lt_mu_exists ((Alg).app g h) hlt
    exact hlt'.not_ge (hup w hw).le

theorem act_num_three_mu (z : Self ho) :
    (Alg).act (num (Alg) z 3) (mu z) = mu4 z :=
  act_mu_eq_mu_app (num (Alg) z 3) z

noncomputable abbrev mu3 (z : Self ho) : Set.Iio o := mu (num (Alg) z 3)

theorem act_num_two_mu (z : Self ho) :
    (Alg).act (num (Alg) z 2) (mu z) = mu3 z :=
  act_mu_eq_mu_app (num (Alg) z 2) z

noncomputable abbrev mu16 (z : Self ho) : Set.Iio o := mu (num (Alg) z 16)

/-- Exact identity `15(mu z) = mu (num z 16)`. -/
theorem act_num_fifteen_mu (z : Self ho) :
    (Alg).act (num (Alg) z 15) (mu z) = mu16 z :=
  act_mu_eq_mu_app (num (Alg) z 15) z

theorem mu4_lt_mu3 (z : Self ho) : mu4 z < mu3 z := by
  rw [← act_num_three_mu z]
  have hc2 : (Alg).crit (num (Alg) z 2) = k1 z := by
    change (Alg).crit ((Alg).app z z) = (Alg).act z ((Alg).crit z)
    exact (Alg).crit_app z z
  have hc3 : (Alg).crit (num (Alg) z 3) = k0 z := by
    change (Alg).crit ((Alg).app (num (Alg) z 2) z) = k0 z
    rw [(Alg).crit_app]
    exact (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
  have hk1 : (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) = k2 z := by
    rw [hc3]
    change (Alg).act ((Alg).app (num (Alg) z 2) z) (k0 z) = k2 z
    have hfix : (Alg).act (num (Alg) z 2) (k0 z) = k0 z :=
      (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
    conv_lhs => rw [← hfix]
    rw [(Alg).act_app]
    change (Alg).act ((Alg).app z z) ((Alg).act z (k0 z)) = k2 z
    rw [(Alg).act_app]
  exact act_z_lt_mu (num (Alg) z 3) (show mu z < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) by
    rw [hk1]; exact mu_lt_k2 z)

theorem mu3_lt_act_z_mu (z : Self ho) : mu3 z < (Alg).act z (mu z) := by
  rw [← act_num_two_mu z]
  refine (self_app_lt_iff_not_mem_range z (mu z)).mpr ?_
  rintro ⟨u, hu⟩
  by_cases h : u < k1 z
  · exact (act_z_lt_mu z h).ne hu
  · push Not at h
    have hge : k2 z ≤ (Alg).act z u := ((Alg).act_strictMono z).monotone h
    rw [hu] at hge
    exact (mu_lt_k2 z).not_ge hge

theorem act_num_three_lt_act_num_two_sigma (z : Self ho) {w : Set.Iio o} (hw : w < mu3 z) :
    (Alg).act (num (Alg) z 3) w < (Alg).act (num (Alg) z 2) (sigma z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup (num (Alg) z 2) z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  rw [act_num_two_mu z] at hup
  exact hup w hw

theorem act_num_two_lt_act_z_sigma (z : Self ho) {w : Set.Iio o} (hw : w < (Alg).act z (mu z)) :
    (Alg).act (num (Alg) z 2) w < (Alg).act z (sigma z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup z z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  exact hup w hw

/-- `15(sigma z)` strictly dominates `16(w)` for every `w < mu (num z 16)`. -/
theorem act_num_sixteen_lt_act_num_fifteen_sigma (z : Self ho) {w : Set.Iio o} (hw : w < mu16 z) :
    (Alg).act (num (Alg) z 16) w < (Alg).act (num (Alg) z 15) (sigma z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup (num (Alg) z 15) z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  rw [act_num_fifteen_mu z] at hup
  exact hup w hw

/-- Exact left-distributivity shift: `15 · num z k = num (num z 16) k` for all `k ≥ 1`. -/
theorem app_num_fifteen_num (z : Self ho) :
    ∀ k, 1 ≤ k → (Alg).app (num (Alg) z 15) (num (Alg) z k) = num (Alg) (num (Alg) z 16) k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (Alg).app (num (Alg) z 15) ((Alg).app (num (Alg) z (k + 1)) z) =
        (Alg).app (num (Alg) (num (Alg) z 16) (k + 1)) (num (Alg) z 16)
      rw [(Alg).ld, ih (by omega)]
      rfl

/-- Exact critical shift: `15(γ m) = gamma (num z 16) m` for every `m : ℕ`. -/
theorem act_num_fifteen_gamma (z : Self ho) (m : ℕ) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z m) = gamma (Alg) (num (Alg) z 16) m := by
  change (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z (2 ^ m))) =
    (Alg).crit (num (Alg) (num (Alg) z 16) (2 ^ m))
  rw [← (Alg).crit_app, app_num_fifteen_num z (2 ^ m) (Nat.one_le_two_pow)]

end SupremumEquivariance

/-! ## Section 2. Pure-Kernel Verified Laver Tables `A_8` (`N = 256`) and `A_9` (`N = 512`) -/

section LaverTablesA8A9

private theorem firstHit_eq_two_pow {n a p : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) : ∃ t ≤ n, p = 2 ^ t := by
  have hdvd : p ∣ 2 ^ n := (topColumn_iff_periods_dvd (2 ^ n)).mp (dyadic_top n) a p ha haN hp
  exact (Nat.dvd_prime_pow Nat.prime_two).mp hdvd

private theorem firstHit_le_sub {N a p : ℕ} (ha : 0 < a) (haN : a < N)
    (hp : FirstHit N a p) : p ≤ N - a := by
  have hpN : p ≤ N := hp.2.1
  have h1 : ∀ b, 1 ≤ b → b ≤ p → a + b ≤ value N a b := by
    intro b hb1 hbp
    induction b with
    | zero => omega
    | succ b ih =>
      cases b with
      | zero => rw [(value_source N).first ha haN]
      | succ b =>
        have hv := value_range ha haN.le (show 0 < b + 1 by omega) (by omega)
        have hltN : value N a (b + 1) < N := hp.2.2.2 (b + 1) (by omega) (by omega)
        have hstep : value N a (b + 1) < value N a (b + 2) := by
          conv_rhs => rw [(value_source N).next ha haN (by omega) (by omega)]
          exact (value_range hv.1 hv.2.1 (by omega) (by omega)).2.2 hltN
        have hih := ih (by omega) (by omega)
        change a + (b + 2) ≤ value N a (b + 2)
        omega
  have htop := h1 p hp.1 le_rfl
  rw [hp.2.2.1] at htop
  omega

private theorem value_add_period {N a p b : ℕ} (ha : 0 < a) (haN : a < N)
    (hp : FirstHit N a p) (hb : 0 < b) (hbp : b + p ≤ N) :
    value N a (b + p) = value N a b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero =>
      rw [show 1 + p = p + 1 by omega, (value_source N).next ha haN hp.1 (by omega),
        hp.2.2.1, (value_source N).top (by omega) (by omega), (value_source N).first ha haN]
    | succ b =>
      rw [show (b + 2) + p = ((b + 1) + p) + 1 by omega,
        (value_source N).next ha haN (by omega) (by omega),
        ih (by omega) (by omega),
        ← (value_source N).next ha haN (by omega) (by omega)]

private theorem value_add_mul_period {N a p k b : ℕ} (ha : 0 < a) (haN : a < N)
    (hp : FirstHit N a p) (hb : 0 < b) (hkb : b + k * p ≤ N) :
    value N a (b + k * p) = value N a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * p = k * p + p := by ring
    rw [show b + (k + 1) * p = (b + k * p) + p by omega,
      value_add_period ha haN hp (by omega) (by omega),
      ih (by omega)]

private theorem value_half_row {n b : ℕ} (hn : 1 ≤ n) (hb1 : 1 ≤ b) (hb_le : b ≤ 2 ^ (n - 1)) :
    value (2 ^ n) (2 ^ (n - 1)) b = 2 ^ (n - 1) + b := by
  set H := 2 ^ (n - 1)
  have hN : 2 ^ n = 2 * H := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hH_pos : 0 < H := Nat.two_pow_pos _
  have hH_lt : H < 2 ^ n := by omega
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => exact (value_source (2 ^ n)).first hH_pos hH_lt
    | succ b =>
      rw [(value_source (2 ^ n)).next hH_pos hH_lt (by omega) (by omega),
        ih (by omega) (by omega)]
      set c := H + (b + 1)
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 ^ n := by omega
      obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) hc_pos hc_lt.le
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hp
      have hp_le : 2 ^ t ≤ 2 ^ n - c := firstHit_le_sub hc_pos hc_lt hp
      have ht_lt : t < n - 1 := by
        by_contra! hge
        have hle : H ≤ 2 ^ t := pow_le_pow_right₀ (by decide) hge
        omega
      have hp_dvd_H : 2 ^ t ∣ H := pow_dvd_pow 2 ht_lt.le
      obtain ⟨k, hk⟩ := hp_dvd_H
      have harg : H + 1 = 1 + k * 2 ^ t := by rw [hk, Nat.mul_comm]; omega
      rw [harg, value_add_mul_period hc_pos hc_lt hp (by omega) (by omega),
        (value_source (2 ^ n)).first hc_pos hc_lt]
      change H + (b + 1) + 1 = H + (b + 2)
      omega

private theorem value_upper_half {n a b : ℕ} (ha1 : 1 ≤ a) (haN : a < 2 ^ n)
    (hb1 : 1 ≤ b) (hb2N : b ≤ 2 ^ (n + 1)) :
    value (2 ^ (n + 1)) (2 ^ n + a) b = 2 ^ n + value (2 ^ n) a ((b - 1) % 2 ^ n + 1) := by
  set N := 2 ^ n
  have h2N : 2 ^ (n + 1) = 2 * N := by rw [pow_succ, Nat.mul_comm]
  have hN_pos : 0 < N := Nat.two_pow_pos n
  suffices h : ∀ d a, N - a = d → 1 ≤ a → a < N →
      ∀ b, 1 ≤ b → b ≤ 2 ^ (n + 1) →
        value (2 ^ (n + 1)) (N + a) b = N + value N a ((b - 1) % N + 1) from
    h (N - a) a rfl ha1 haN b hb1 hb2N
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd ha1 haN b hb1 hb2N
    induction b with
    | zero => omega
    | succ k ihb =>
      cases k with
      | zero =>
        rw [(value_source (2 ^ (n + 1))).first (by omega) (by omega)]
        simp only [Nat.sub_self, Nat.zero_mod, zero_add]
        rw [(value_source N).first ha1 haN]
        omega
      | succ k =>
        rw [(value_source (2 ^ (n + 1))).next (by omega) (by omega) (by omega) (by omega),
          ihb (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
        set r := k % N + 1
        have hr1 : 1 ≤ r := by omega
        have hrN : r ≤ N := by
          have := Nat.mod_lt k hN_pos; omega
        have hv_rng := value_range ha1 haN.le hr1 hrN
        set v := value N a r
        rcases eq_or_lt_of_le hv_rng.2.1 with hv_eq | hv_lt
        · have hNv : N + v = 2 ^ (n + 1) := by omega
          rw [hNv, (value_source (2 ^ (n + 1))).top (by omega) (by omega)]
          rcases eq_or_lt_of_le hrN with hr_eq | hr_lt
          · have hmod : (k + 1) % N = 0 := by
              have hdiv := Nat.div_add_mod k N
              have hk : k + 1 = N * (k / N + 1) := by
                have : k % N = N - 1 := by omega
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [hk, Nat.mul_mod_right]
            simp only [hmod, zero_add]
            rw [(value_source N).first ha1 haN]; omega
          · have hmod : (k + 1) % N = r := by
              have hdiv := Nat.div_add_mod k N
              have hk : k + 1 = r + N * (k / N) := by omega
              rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
            simp only [hmod]
            rw [(value_source N).next ha1 haN hr1 hr_lt]
            change N + a + 1 = N + value N v (a + 1)
            rw [hv_eq, (value_source N).top (by omega) (by omega)]
            omega
        · have hv_gt : a < v := hv_rng.2.2 haN
          rw [ih (N - v) (by omega) v rfl hv_rng.1 hv_lt (N + a + 1) (by omega) (by omega)]
          have hmod_arg : (N + a + 1 - 1) % N + 1 = a + 1 := by
            rw [show N + a + 1 - 1 = a + N * 1 by omega, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt haN]
          rw [hmod_arg]
          rcases eq_or_lt_of_le hrN with hr_eq | hr_lt
          · exfalso
            obtain ⟨p, hp⟩ := firstHit_any_row (N := N) ha1 haN.le
            have hp_dvd : p ∣ N := (topColumn_iff_periods_dvd N).mp (dyadic_top n) a p ha1 haN.le hp
            have htop : value N a N = N :=
              (hit_iff_dvd ha1 haN.le hp hN_pos le_rfl).mpr hp_dvd
            have hv_eq : v = N := by dsimp [v]; rw [hr_eq]; exact htop
            omega
          · have hmod : (k + 1) % N = r := by
              have hdiv := Nat.div_add_mod k N
              have hk : k + 1 = r + N * (k / N) := by omega
              rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
            simp only [hmod]
            rw [(value_source N).next ha1 haN hr1 hr_lt]

private inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α
  deriving Inhabited

private def BTree.get {α : Type} [Inhabited α] : BTree α → ℕ → α
  | .leaf, _ => default
  | .node v l r, n =>
    if n == 0 then v
    else if n % 2 == 0 then l.get (n / 2)
    else r.get (n / 2)

private def allRange (lo count : ℕ) (f : ℕ → Bool) : Bool :=
  match count with
  | 0 => true
  | k + 1 => f lo && allRange (lo + 1) k f

private theorem allRange_spec {lo count : ℕ} {f : ℕ → Bool}
    (h : allRange lo count f = true) :
    ∀ x, lo ≤ x → x < lo + count → f x = true := by
  induction count generalizing lo with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro x h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih h.2 x (by omega) (by omega)

private def checkRow (N : ℕ) (lookup : ℕ → ℕ → ℕ) (a : ℕ) (rp : BTree ℕ × ℕ) : Bool :=
  let row := rp.1
  let p := rp.2
  decide (0 < p ∧ p ≤ N) &&
  (row.get 0 == a + 1) &&
  (row.get (p - 1) == N) &&
  allRange 0 (p - 1) (fun k =>
    let v := row.get k
    decide (a < v ∧ v < N) && (row.get (k + 1) == lookup v (a + 1)))

private theorem checkRow_spec {N a : ℕ} {lookup : ℕ → ℕ → ℕ} {row : BTree ℕ} {p : ℕ}
    (ha : 0 < a) (haN : a < N)
    (hchk : checkRow N lookup a (row, p) = true)
    (hlookup : ∀ v, a < v → v < N → lookup v (a + 1) = value N v (a + 1)) :
    0 < p ∧ ∀ b, 1 ≤ b → b ≤ N → row.get ((b - 1) % p) = value N a b := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hp0, _⟩, h0⟩, hlast⟩, hstep⟩
  refine ⟨hp0, ?_⟩
  intro b hb1 hbN
  induction b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self, Nat.zero_mod]
      rw [h0, (value_source N).first ha haN]
    | succ k =>
      rw [(value_source N).next ha haN (by omega) (by omega), ← ih (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      set r := k % p
      have hr_lt : r < p := Nat.mod_lt k hp0
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with hr1_lt | hr1_eq
      · have hmod : (k + 1) % p = r + 1 := by
          have hdiv := Nat.div_add_mod k p
          have hk : k + 1 = (r + 1) + p * (k / p) := by omega
          rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
        have hs := allRange_spec hstep r (by omega) (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
        rw [hmod, hs.2, hlookup (row.get r) hs.1.1 hs.1.2]
      · have hr_eq : r = p - 1 := by omega
        have hmod : (k + 1) % p = 0 := by
          have hdiv := Nat.div_add_mod k p
          have hk : k + 1 = p * (k / p + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [hk, Nat.mul_mod_right]
        rw [hmod, hr_eq, hlast, (value_source N).top (by omega) (by omega), h0]

private def tblLookup (N : ℕ) (t : BTree (BTree ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if a == N then b
  else
    let rp := t.get a
    if rp.2 == 0 then 0
    else rp.1.get ((b - 1) % rp.2)

private def checkTable (N lo : ℕ) (t : BTree (BTree ℕ × ℕ)) : Bool :=
  allRange lo (N - lo) (fun a => checkRow N (tblLookup N t) a (t.get a))

private theorem checkTable_spec {N lo : ℕ} {t : BTree (BTree ℕ × ℕ)} (hlo : 0 < lo)
    (hchk : checkTable N lo t = true) :
    ∀ a, lo ≤ a → a < N → ∀ b, 1 ≤ b → b ≤ N → tblLookup N t a b = value N a b := by
  suffices h : ∀ d a, N - a = d → lo ≤ a → a < N →
      ∀ b, 1 ≤ b → b ≤ N → tblLookup N t a b = value N a b from
    fun a h1 h2 => h (N - a) a rfl h1 h2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd h1 h2
    have hrow : checkRow N (tblLookup N t) a (t.get a) = true :=
      allRange_spec hchk a h1 (by omega)
    have hspec := checkRow_spec (by omega) h2 hrow (fun v hv1 hv2 =>
      ih (N - v) (by omega) v rfl (by omega) hv2 (a + 1) (by omega) (by omega))
    intro b hb1 hbN
    unfold tblLookup
    have hne : (a == N) = false := beq_false_of_ne (by omega)
    have hpne : ((t.get a).2 == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, hpne, Bool.false_eq_true, ↓reduceIte]
    exact hspec.2 b hb1 hbN

private def tblLookupHalf (N : ℕ) (tFull tLow : BTree (BTree ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if a == 2 * N then b
  else if N < a then N + tblLookup N tFull (a - N) ((b - 1) % N + 1)
  else if a == N then N + ((b - 1) % N + 1)
  else
    let rp := tLow.get a
    if rp.2 == 0 then 0
    else rp.1.get ((b - 1) % rp.2)

private def checkTableHalf (N lo : ℕ) (tFull tLow : BTree (BTree ℕ × ℕ)) : Bool :=
  allRange lo (N - lo) (fun a => checkRow (2 * N) (tblLookupHalf N tFull tLow) a (tLow.get a))

private theorem checkTableHalf_spec {n lo : ℕ} {tFull tLow : BTree (BTree ℕ × ℕ)}
    (hlo : 0 < lo)
    (hfull : ∀ a, 1 ≤ a → a < 2 ^ n → ∀ b, 1 ≤ b → b ≤ 2 ^ n →
      tblLookup (2 ^ n) tFull a b = value (2 ^ n) a b)
    (hchk : checkTableHalf (2 ^ n) lo tFull tLow = true) :
    ∀ a, lo ≤ a → a < 2 ^ n → ∀ b, 1 ≤ b → b ≤ 2 ^ (n + 1) →
      tblLookupHalf (2 ^ n) tFull tLow a b = value (2 ^ (n + 1)) a b := by
  set N := 2 ^ n
  have h2N : 2 * N = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
  have hN_pos : 0 < N := Nat.two_pow_pos n
  suffices h : ∀ d a, N - a = d → lo ≤ a → a < N →
      ∀ b, 1 ≤ b → b ≤ 2 * N → tblLookupHalf N tFull tLow a b = value (2 * N) a b by
    intro a h1 h2 b hb1 hb2
    rw [← h2N]
    exact h (N - a) a rfl h1 h2 b hb1 (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd h1 h2
    have hrow : checkRow (2 * N) (tblLookupHalf N tFull tLow) a (tLow.get a) = true :=
      allRange_spec hchk a h1 (by omega)
    have hspec := checkRow_spec (by omega) (by omega : a < 2 * N) hrow (fun v hv1 hv2 => by
      rcases lt_trichotomy v N with hv_lt | rfl | hv_gt
      · exact ih (N - v) (by omega) v rfl (by omega) hv_lt (a + 1) (by omega) (by omega)
      · unfold tblLookupHalf
        have hne1 : (N == 2 * N) = false := beq_false_of_ne (by omega)
        have hlt1 : ¬(N < N) := lt_irrefl N
        have heq1 : (N == N) = true := beq_self_eq_true N
        simp only [hne1, hlt1, heq1, Bool.false_eq_true, ↓reduceIte]
        have hmod : (a + 1 - 1) % N + 1 = a + 1 := by
          simp only [Nat.add_sub_cancel]
          rw [Nat.mod_eq_of_lt h2]
        rw [hmod, h2N]
        have hh := value_half_row (n := n + 1) (by omega) (b := a + 1) (by omega) (by
          simp only [Nat.add_sub_cancel]; omega)
        simpa only [Nat.add_sub_cancel] using hh.symm
      · unfold tblLookupHalf
        have hne1 : (v == 2 * N) = false := beq_false_of_ne (by omega)
        simp only [hne1, hv_gt, Bool.false_eq_true, ↓reduceIte]
        have hmod_le : (a + 1 - 1) % N + 1 ≤ N := by
          have := Nat.mod_lt (a + 1 - 1) hN_pos; omega
        rw [hfull (v - N) (by omega) (by omega) ((a + 1 - 1) % N + 1) (by omega) hmod_le, h2N]
        have hu := value_upper_half (n := n) (a := v - N) (b := a + 1)
          (by omega) (by omega) (by omega) (by omega)
        rw [Nat.add_sub_of_le hv_gt.le] at hu
        exact hu.symm)
    intro b hb1 hb2N
    unfold tblLookupHalf
    have hne1 : (a == 2 * N) = false := beq_false_of_ne (by omega)
    have hlt1 : ¬(N < a) := by omega
    have hne2 : (a == N) = false := beq_false_of_ne (by omega)
    have hpne : ((tLow.get a).2 == 0) = false := beq_false_of_ne (by omega)
    simp only [hne1, hlt1, hne2, hpne, Bool.false_eq_true, ↓reduceIte]
    exact hspec.2 b hb1 hb2N

private def a8Tbl : BTree (BTree ℕ × ℕ) :=
  (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 129 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 193 .leaf .leaf)) (.node 161 .leaf (.node 225 .leaf .leaf))) (.node 145 (.node 0 .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf)))) (.node 137 (.node 0 (.node 0 .leaf (.node 201 .leaf .leaf)) (.node 169 .leaf (.node 233 .leaf .leaf))) (.node 153 (.node 0 .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf))))) (.node 133 (.node 0 (.node 0 (.node 0 .leaf (.node 197 .leaf .leaf)) (.node 165 .leaf (.node 229 .leaf .leaf))) (.node 149 (.node 0 .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf)))) (.node 141 (.node 0 (.node 0 .leaf (.node 205 .leaf .leaf)) (.node 173 .leaf (.node 237 .leaf .leaf))) (.node 157 (.node 0 .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf)))))) (.node 131 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 195 .leaf .leaf)) (.node 163 .leaf (.node 227 .leaf .leaf))) (.node 147 (.node 0 .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf)))) (.node 139 (.node 0 (.node 0 .leaf (.node 203 .leaf .leaf)) (.node 171 .leaf (.node 235 .leaf .leaf))) (.node 155 (.node 0 .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf))))) (.node 135 (.node 0 (.node 0 (.node 0 .leaf (.node 199 .leaf .leaf)) (.node 167 .leaf (.node 231 .leaf .leaf))) (.node 151 (.node 0 .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf)))) (.node 143 (.node 0 (.node 0 .leaf (.node 207 .leaf .leaf)) (.node 175 .leaf (.node 239 .leaf .leaf))) (.node 159 (.node 0 .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))))))) (.node 130 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 194 .leaf .leaf)) (.node 162 .leaf (.node 226 .leaf .leaf))) (.node 146 (.node 0 .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf)))) (.node 138 (.node 0 (.node 0 .leaf (.node 202 .leaf .leaf)) (.node 170 .leaf (.node 234 .leaf .leaf))) (.node 154 (.node 0 .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf))))) (.node 134 (.node 0 (.node 0 (.node 0 .leaf (.node 198 .leaf .leaf)) (.node 166 .leaf (.node 230 .leaf .leaf))) (.node 150 (.node 0 .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf)))) (.node 142 (.node 0 (.node 0 .leaf (.node 206 .leaf .leaf)) (.node 174 .leaf (.node 238 .leaf .leaf))) (.node 158 (.node 0 .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf)))))) (.node 132 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 196 .leaf .leaf)) (.node 164 .leaf (.node 228 .leaf .leaf))) (.node 148 (.node 0 .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf)))) (.node 140 (.node 0 (.node 0 .leaf (.node 204 .leaf .leaf)) (.node 172 .leaf (.node 236 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))))) (.node 136 (.node 0 (.node 0 (.node 0 .leaf (.node 200 .leaf .leaf)) (.node 168 .leaf (.node 232 .leaf .leaf))) (.node 152 (.node 0 .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf)))) (.node 144 (.node 0 (.node 0 .leaf (.node 208 .leaf .leaf)) (.node 176 .leaf (.node 240 .leaf .leaf))) (.node 160 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))))))), 128) .leaf .leaf)) (.node ((.node 65 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 193 .leaf .leaf)) (.node 97 .leaf (.node 225 .leaf .leaf))) (.node 81 (.node 0 .leaf (.node 209 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf)))) (.node 73 (.node 0 (.node 0 .leaf (.node 201 .leaf .leaf)) (.node 105 .leaf (.node 233 .leaf .leaf))) (.node 89 (.node 0 .leaf (.node 217 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf))))) (.node 69 (.node 0 (.node 0 (.node 0 .leaf (.node 197 .leaf .leaf)) (.node 101 .leaf (.node 229 .leaf .leaf))) (.node 85 (.node 0 .leaf (.node 213 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf)))) (.node 77 (.node 0 (.node 0 .leaf (.node 205 .leaf .leaf)) (.node 109 .leaf (.node 237 .leaf .leaf))) (.node 93 (.node 0 .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf)))))) (.node 67 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 195 .leaf .leaf)) (.node 99 .leaf (.node 227 .leaf .leaf))) (.node 83 (.node 0 .leaf (.node 211 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf)))) (.node 75 (.node 0 (.node 0 .leaf (.node 203 .leaf .leaf)) (.node 107 .leaf (.node 235 .leaf .leaf))) (.node 91 (.node 0 .leaf (.node 219 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf))))) (.node 71 (.node 0 (.node 0 (.node 0 .leaf (.node 199 .leaf .leaf)) (.node 103 .leaf (.node 231 .leaf .leaf))) (.node 87 (.node 0 .leaf (.node 215 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf)))) (.node 79 (.node 0 (.node 0 .leaf (.node 207 .leaf .leaf)) (.node 111 .leaf (.node 239 .leaf .leaf))) (.node 95 (.node 0 .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))))))) (.node 66 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 194 .leaf .leaf)) (.node 98 .leaf (.node 226 .leaf .leaf))) (.node 82 (.node 0 .leaf (.node 210 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf)))) (.node 74 (.node 0 (.node 0 .leaf (.node 202 .leaf .leaf)) (.node 106 .leaf (.node 234 .leaf .leaf))) (.node 90 (.node 0 .leaf (.node 218 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf))))) (.node 70 (.node 0 (.node 0 (.node 0 .leaf (.node 198 .leaf .leaf)) (.node 102 .leaf (.node 230 .leaf .leaf))) (.node 86 (.node 0 .leaf (.node 214 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf)))) (.node 78 (.node 0 (.node 0 .leaf (.node 206 .leaf .leaf)) (.node 110 .leaf (.node 238 .leaf .leaf))) (.node 94 (.node 0 .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf)))))) (.node 68 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 196 .leaf .leaf)) (.node 100 .leaf (.node 228 .leaf .leaf))) (.node 84 (.node 0 .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf)))) (.node 76 (.node 0 (.node 0 .leaf (.node 204 .leaf .leaf)) (.node 108 .leaf (.node 236 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))))) (.node 72 (.node 0 (.node 0 (.node 0 .leaf (.node 200 .leaf .leaf)) (.node 104 .leaf (.node 232 .leaf .leaf))) (.node 88 (.node 0 .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf)))) (.node 80 (.node 0 (.node 0 .leaf (.node 208 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))))))), 128) .leaf (.node ((.node 193 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 225 .leaf .leaf)) (.node 209 .leaf (.node 241 .leaf .leaf))) (.node 201 (.node 0 .leaf (.node 233 .leaf .leaf)) (.node 217 .leaf (.node 249 .leaf .leaf)))) (.node 197 (.node 0 (.node 0 .leaf (.node 229 .leaf .leaf)) (.node 213 .leaf (.node 245 .leaf .leaf))) (.node 205 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))))) (.node 195 (.node 0 (.node 0 (.node 0 .leaf (.node 227 .leaf .leaf)) (.node 211 .leaf (.node 243 .leaf .leaf))) (.node 203 (.node 0 .leaf (.node 235 .leaf .leaf)) (.node 219 .leaf (.node 251 .leaf .leaf)))) (.node 199 (.node 0 (.node 0 .leaf (.node 231 .leaf .leaf)) (.node 215 .leaf (.node 247 .leaf .leaf))) (.node 207 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))))) (.node 194 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 226 .leaf .leaf)) (.node 210 .leaf (.node 242 .leaf .leaf))) (.node 202 (.node 0 .leaf (.node 234 .leaf .leaf)) (.node 218 .leaf (.node 250 .leaf .leaf)))) (.node 198 (.node 0 (.node 0 .leaf (.node 230 .leaf .leaf)) (.node 214 .leaf (.node 246 .leaf .leaf))) (.node 206 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))))) (.node 196 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 204 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 200 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf))) (.node ((.node 33 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 225 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 41 (.node 0 .leaf (.node 233 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 37 (.node 0 (.node 0 .leaf (.node 229 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 45 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 35 (.node 0 (.node 0 (.node 0 .leaf (.node 227 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 43 (.node 0 .leaf (.node 235 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 39 (.node 0 (.node 0 .leaf (.node 231 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 47 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 34 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 226 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 42 (.node 0 .leaf (.node 234 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 38 (.node 0 (.node 0 .leaf (.node 230 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 46 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 36 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 44 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 40 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 48 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) (.node (.leaf, 0) .leaf (.node ((.node 161 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 225 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 169 (.node 0 .leaf (.node 233 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 165 (.node 0 (.node 0 .leaf (.node 229 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 173 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 163 (.node 0 (.node 0 (.node 0 .leaf (.node 227 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 171 (.node 0 .leaf (.node 235 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 167 (.node 0 (.node 0 .leaf (.node 231 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 175 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 162 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 226 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 170 (.node 0 .leaf (.node 234 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 166 (.node 0 (.node 0 .leaf (.node 230 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 174 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 164 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 168 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 97 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 225 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 105 (.node 0 .leaf (.node 233 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 101 (.node 0 (.node 0 .leaf (.node 229 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 109 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 99 (.node 0 (.node 0 (.node 0 .leaf (.node 227 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 107 (.node 0 .leaf (.node 235 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 103 (.node 0 (.node 0 .leaf (.node 231 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 111 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 98 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 226 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 106 (.node 0 .leaf (.node 234 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 102 (.node 0 (.node 0 .leaf (.node 230 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 110 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 100 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 104 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf (.node ((.node 225 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 241 .leaf .leaf)) (.node 233 .leaf (.node 249 .leaf .leaf))) (.node 229 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf)))) (.node 227 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 235 .leaf (.node 251 .leaf .leaf))) (.node 231 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))))) (.node 226 (.node 0 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 234 .leaf (.node 250 .leaf .leaf))) (.node 230 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf)))) (.node 228 (.node 0 (.node 0 .leaf (.node 244 .leaf .leaf)) (.node 236 .leaf (.node 252 .leaf .leaf))) (.node 232 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf)))) (.node ((.node 17 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 25 (.node 0 .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 21 (.node 0 (.node 0 .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 29 (.node 0 .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 19 (.node 0 (.node 0 (.node 0 .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 27 (.node 0 .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 23 (.node 0 (.node 0 .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 31 (.node 0 .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 18 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 26 (.node 0 .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 22 (.node 0 (.node 0 .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 30 (.node 0 .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 20 (.node 0 (.node 0 (.node 0 .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 28 (.node 0 .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 24 (.node 0 (.node 0 .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 32 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 145 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 153 (.node 0 .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 149 (.node 0 (.node 0 .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 157 (.node 0 .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 147 (.node 0 (.node 0 (.node 0 .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 155 (.node 0 .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 151 (.node 0 (.node 0 .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 159 (.node 0 .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 146 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 154 (.node 0 .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 150 (.node 0 (.node 0 .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 158 (.node 0 .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 148 (.node 0 (.node 0 (.node 0 .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 152 (.node 0 (.node 0 .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 160 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 81 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 209 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 89 (.node 0 .leaf (.node 217 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 85 (.node 0 (.node 0 .leaf (.node 213 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 93 (.node 0 .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 83 (.node 0 (.node 0 (.node 0 .leaf (.node 211 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 91 (.node 0 .leaf (.node 219 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 87 (.node 0 (.node 0 .leaf (.node 215 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 95 (.node 0 .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 82 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 210 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 90 (.node 0 .leaf (.node 218 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 86 (.node 0 (.node 0 .leaf (.node 214 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 94 (.node 0 .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 84 (.node 0 (.node 0 (.node 0 .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 88 (.node 0 (.node 0 .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf (.node ((.node 209 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 241 .leaf .leaf)) (.node 217 .leaf (.node 249 .leaf .leaf))) (.node 213 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf)))) (.node 211 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 219 .leaf (.node 251 .leaf .leaf))) (.node 215 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))))) (.node 210 (.node 0 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 218 .leaf (.node 250 .leaf .leaf))) (.node 214 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf)))) (.node 212 (.node 0 (.node 0 .leaf (.node 244 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf))) (.node 216 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf))) (.node ((.node 49 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 177 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 57 (.node 0 .leaf (.node 185 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 53 (.node 0 (.node 0 .leaf (.node 181 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 61 (.node 0 .leaf (.node 189 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 51 (.node 0 (.node 0 (.node 0 .leaf (.node 179 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 59 (.node 0 .leaf (.node 187 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 55 (.node 0 (.node 0 .leaf (.node 183 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 63 (.node 0 .leaf (.node 191 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 50 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 178 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 58 (.node 0 .leaf (.node 186 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 54 (.node 0 (.node 0 .leaf (.node 182 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 62 (.node 0 .leaf (.node 190 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 52 (.node 0 (.node 0 (.node 0 .leaf (.node 180 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 60 (.node 0 .leaf (.node 188 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 56 (.node 0 (.node 0 .leaf (.node 184 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 64 (.node 0 .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) (.node (.leaf, 0) .leaf (.node ((.node 177 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 241 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf))) (.node 181 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf)))) (.node 179 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf))) (.node 183 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))))) (.node 178 (.node 0 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf))) (.node 182 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf)))) (.node 180 (.node 0 (.node 0 .leaf (.node 244 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 184 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf)) (.node ((.node 113 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 241 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf))) (.node 117 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf)))) (.node 115 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf))) (.node 119 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))))) (.node 114 (.node 0 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf))) (.node 118 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf)))) (.node 116 (.node 0 (.node 0 .leaf (.node 244 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 120 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf (.node ((.node 241 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 245 .leaf (.node 253 .leaf .leaf))) (.node 243 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 247 .leaf (.node 255 .leaf .leaf)))) (.node 242 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 246 .leaf (.node 254 .leaf .leaf))) (.node 244 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))))) (.node ((.node 9 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 11 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 10 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 12 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 137 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 139 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 138 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 140 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 73 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 75 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 74 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 76 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 201 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 203 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 202 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 204 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 41 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 43 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 42 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 44 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 169 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 171 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 170 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 105 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 107 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 106 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 233 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 235 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 234 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 236 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 25 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 27 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 26 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 28 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 153 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 155 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 154 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 89 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 91 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 90 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 217 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 219 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 218 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 57 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 59 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 58 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 60 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 185 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 187 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 186 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 121 (.node 0 (.node 0 (.node 0 .leaf (.node 249 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 123 (.node 0 .leaf (.node 251 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 122 (.node 0 (.node 0 .leaf (.node 250 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 249 (.node 0 (.node 0 .leaf (.node 253 .leaf .leaf)) (.node 251 .leaf (.node 255 .leaf .leaf))) (.node 250 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))))) (.node ((.node 5 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 7 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 6 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 8 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 133 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 135 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 134 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 136 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 69 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 71 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 70 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 72 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 197 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 199 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 198 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 200 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 37 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 39 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 38 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 40 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 165 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 167 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 166 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 168 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 101 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 103 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 102 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 104 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 229 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 231 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 230 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 232 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 21 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 23 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 22 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 24 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 149 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 151 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 150 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 152 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 85 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 87 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 86 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 88 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 213 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 215 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 214 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 216 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 53 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 55 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 54 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 56 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 181 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 183 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 182 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 184 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 117 (.node 0 (.node 0 (.node 0 .leaf (.node 245 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 119 (.node 0 .leaf (.node 247 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 118 (.node 0 (.node 0 .leaf (.node 246 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 120 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 245 (.node 0 (.node 0 .leaf (.node 253 .leaf .leaf)) (.node 247 .leaf (.node 255 .leaf .leaf))) (.node 246 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))))) (.node ((.node 13 (.node 0 (.node 0 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 15 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 14 (.node 0 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 141 (.node 0 (.node 0 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 143 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 142 (.node 0 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 77 (.node 0 (.node 0 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 79 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 78 (.node 0 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 205 (.node 0 (.node 0 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 207 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 206 (.node 0 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 45 (.node 0 (.node 0 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 47 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 46 (.node 0 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 48 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 173 (.node 0 (.node 0 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 175 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 174 (.node 0 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 109 (.node 0 (.node 0 (.node 0 .leaf (.node 237 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 111 (.node 0 .leaf (.node 239 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 110 (.node 0 (.node 0 .leaf (.node 238 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 237 (.node 0 (.node 0 .leaf (.node 253 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))) (.node 238 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 29 (.node 0 (.node 0 (.node 0 .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 31 (.node 0 .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 30 (.node 0 (.node 0 .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 32 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 157 (.node 0 (.node 0 (.node 0 .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 159 (.node 0 .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 158 (.node 0 (.node 0 .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 160 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 93 (.node 0 (.node 0 (.node 0 .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 95 (.node 0 .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 94 (.node 0 (.node 0 .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 221 (.node 0 (.node 0 .leaf (.node 253 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))) (.node 222 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 61 (.node 0 (.node 0 (.node 0 .leaf (.node 189 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 63 (.node 0 .leaf (.node 191 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 62 (.node 0 (.node 0 .leaf (.node 190 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 64 (.node 0 .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 189 (.node 0 (.node 0 .leaf (.node 253 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))) (.node 190 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 125 (.node 0 (.node 0 .leaf (.node 253 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))) (.node 126 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 253 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 254 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))))) (.node ((.node 3 (.node 0 (.node 0 (.node 0 .leaf (.node 195 .leaf .leaf)) (.node 51 .leaf (.node 243 .leaf .leaf))) (.node 15 (.node 0 .leaf (.node 207 .leaf .leaf)) (.node 63 .leaf (.node 255 .leaf .leaf)))) (.node 12 (.node 0 (.node 0 .leaf (.node 204 .leaf .leaf)) (.node 60 .leaf (.node 252 .leaf .leaf))) (.node 48 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 131 (.node 0 (.node 0 (.node 0 .leaf (.node 195 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 143 (.node 0 .leaf (.node 207 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 140 (.node 0 (.node 0 .leaf (.node 204 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 67 (.node 0 (.node 0 (.node 0 .leaf (.node 195 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 79 (.node 0 .leaf (.node 207 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 76 (.node 0 (.node 0 .leaf (.node 204 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 195 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 207 .leaf (.node 255 .leaf .leaf))) (.node 204 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 35 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 47 .leaf (.node 255 .leaf .leaf))) (.node 44 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node (.leaf, 0) .leaf (.node ((.node 163 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 175 .leaf (.node 255 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 99 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 111 .leaf (.node 255 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 227 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))) (.node 236 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 19 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 31 .leaf (.node 255 .leaf .leaf))) (.node 28 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 147 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 159 .leaf (.node 255 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 83 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 95 .leaf (.node 255 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 211 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 51 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 63 .leaf (.node 255 .leaf .leaf))) (.node 60 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) (.node (.leaf, 0) .leaf (.node ((.node 179 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 115 (.node 0 (.node 0 .leaf (.node 243 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 243 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 11 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 139 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 75 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 203 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 43 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 171 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 107 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 235 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 27 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 155 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 91 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 219 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 59 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 187 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 123 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 251 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 7 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 135 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 71 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 199 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 39 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 167 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 103 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 231 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 23 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 151 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 87 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 215 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 55 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 183 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 119 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 247 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 15 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 143 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 79 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 207 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 47 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 175 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 111 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 239 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 31 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 159 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 95 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 223 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 63 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 191 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 127 (.node 0 .leaf (.node 255 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 255 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))))))) (.node ((.node 2 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 14 .leaf (.node 254 .leaf .leaf))) (.node 12 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 130 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 142 .leaf (.node 254 .leaf .leaf))) (.node 140 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 66 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 78 .leaf (.node 254 .leaf .leaf))) (.node 76 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 194 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 206 .leaf (.node 254 .leaf .leaf))) (.node 204 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 34 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 46 .leaf (.node 254 .leaf .leaf))) (.node 44 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node (.leaf, 0) .leaf (.node ((.node 162 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 174 .leaf (.node 254 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 98 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 110 .leaf (.node 254 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 226 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 236 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 18 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 30 .leaf (.node 254 .leaf .leaf))) (.node 28 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 146 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 158 .leaf (.node 254 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 82 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 94 .leaf (.node 254 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 210 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 50 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 62 .leaf (.node 254 .leaf .leaf))) (.node 60 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) (.node (.leaf, 0) .leaf (.node ((.node 178 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 114 (.node 0 (.node 0 .leaf (.node 242 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 242 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 10 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 138 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 74 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 202 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 42 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 170 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 106 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 234 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 26 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 154 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 90 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 218 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 58 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 186 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 122 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 250 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 6 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 134 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 70 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 198 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 38 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 166 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 102 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 230 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 22 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 150 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 86 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 214 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 54 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 182 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 118 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 246 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 14 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 142 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 78 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 206 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 46 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 174 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 110 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 238 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 30 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 158 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 94 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 222 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 62 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 190 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 126 (.node 0 .leaf (.node 254 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 254 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))))))) (.node ((.node 4 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 12 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 8 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 132 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 140 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 136 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 68 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 76 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 72 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 196 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 204 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 200 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 36 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 44 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 40 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 48 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 164 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 168 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 100 (.node 0 (.node 0 (.node 0 .leaf (.node 228 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 236 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 104 (.node 0 (.node 0 .leaf (.node 232 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 228 (.node 0 (.node 0 .leaf (.node 244 .leaf .leaf)) (.node 236 .leaf (.node 252 .leaf .leaf))) (.node 232 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 20 (.node 0 (.node 0 (.node 0 .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 28 (.node 0 .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 24 (.node 0 (.node 0 .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 32 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 148 (.node 0 (.node 0 (.node 0 .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 152 (.node 0 (.node 0 .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 160 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 84 (.node 0 (.node 0 (.node 0 .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 88 (.node 0 (.node 0 .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 212 (.node 0 (.node 0 .leaf (.node 244 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf))) (.node 216 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 52 (.node 0 (.node 0 (.node 0 .leaf (.node 180 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 60 (.node 0 .leaf (.node 188 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 56 (.node 0 (.node 0 .leaf (.node 184 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 64 (.node 0 .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 180 (.node 0 (.node 0 .leaf (.node 244 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 184 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 116 (.node 0 (.node 0 .leaf (.node 244 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 120 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 244 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 12 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 140 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 76 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 204 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 44 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 172 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 108 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 236 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 28 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 156 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 92 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 220 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 60 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 188 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 124 (.node 0 .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 252 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))))) (.node ((.node 8 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 136 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 72 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 200 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 40 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 168 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 104 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 232 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 24 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 152 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 88 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 216 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 56 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 184 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 120 (.node 0 .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 248 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))))) (.node ((.node 16 (.node 0 (.node 0 (.node 0 .leaf (.node 144 .leaf .leaf)) (.node 80 .leaf (.node 208 .leaf .leaf))) (.node 48 (.node 0 .leaf (.node 176 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf)))) (.node 32 (.node 0 (.node 0 .leaf (.node 160 .leaf .leaf)) (.node 96 .leaf (.node 224 .leaf .leaf))) (.node 64 (.node 0 .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 144 (.node 0 (.node 0 .leaf (.node 208 .leaf .leaf)) (.node 176 .leaf (.node 240 .leaf .leaf))) (.node 160 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 80 (.node 0 (.node 0 .leaf (.node 208 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 208 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 48 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 176 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 112 (.node 0 .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 240 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))) (.node ((.node 32 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 160 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 96 (.node 0 .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 224 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))) (.node ((.node 64 (.node 0 .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 192 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)) (.node ((.node 128 .leaf (.node 256 .leaf .leaf)), 2) .leaf (.node ((.node 256 .leaf .leaf), 1) .leaf .leaf)))))))))

private def a9LowTbl : BTree (BTree ℕ × ℕ) :=
  (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 129 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 385 .leaf .leaf)) (.node 193 .leaf (.node 449 .leaf .leaf))) (.node 161 (.node 0 .leaf (.node 417 .leaf .leaf)) (.node 225 .leaf (.node 481 .leaf .leaf)))) (.node 145 (.node 0 (.node 0 .leaf (.node 401 .leaf .leaf)) (.node 209 .leaf (.node 465 .leaf .leaf))) (.node 177 (.node 0 .leaf (.node 433 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))))) (.node 137 (.node 0 (.node 0 (.node 0 .leaf (.node 393 .leaf .leaf)) (.node 201 .leaf (.node 457 .leaf .leaf))) (.node 169 (.node 0 .leaf (.node 425 .leaf .leaf)) (.node 233 .leaf (.node 489 .leaf .leaf)))) (.node 153 (.node 0 (.node 0 .leaf (.node 409 .leaf .leaf)) (.node 217 .leaf (.node 473 .leaf .leaf))) (.node 185 (.node 0 .leaf (.node 441 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))))) (.node 133 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 389 .leaf .leaf)) (.node 197 .leaf (.node 453 .leaf .leaf))) (.node 165 (.node 0 .leaf (.node 421 .leaf .leaf)) (.node 229 .leaf (.node 485 .leaf .leaf)))) (.node 149 (.node 0 (.node 0 .leaf (.node 405 .leaf .leaf)) (.node 213 .leaf (.node 469 .leaf .leaf))) (.node 181 (.node 0 .leaf (.node 437 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))))) (.node 141 (.node 0 (.node 0 (.node 0 .leaf (.node 397 .leaf .leaf)) (.node 205 .leaf (.node 461 .leaf .leaf))) (.node 173 (.node 0 .leaf (.node 429 .leaf .leaf)) (.node 237 .leaf (.node 493 .leaf .leaf)))) (.node 157 (.node 0 (.node 0 .leaf (.node 413 .leaf .leaf)) (.node 221 .leaf (.node 477 .leaf .leaf))) (.node 189 (.node 0 .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))))) (.node 131 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 387 .leaf .leaf)) (.node 195 .leaf (.node 451 .leaf .leaf))) (.node 163 (.node 0 .leaf (.node 419 .leaf .leaf)) (.node 227 .leaf (.node 483 .leaf .leaf)))) (.node 147 (.node 0 (.node 0 .leaf (.node 403 .leaf .leaf)) (.node 211 .leaf (.node 467 .leaf .leaf))) (.node 179 (.node 0 .leaf (.node 435 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))))) (.node 139 (.node 0 (.node 0 (.node 0 .leaf (.node 395 .leaf .leaf)) (.node 203 .leaf (.node 459 .leaf .leaf))) (.node 171 (.node 0 .leaf (.node 427 .leaf .leaf)) (.node 235 .leaf (.node 491 .leaf .leaf)))) (.node 155 (.node 0 (.node 0 .leaf (.node 411 .leaf .leaf)) (.node 219 .leaf (.node 475 .leaf .leaf))) (.node 187 (.node 0 .leaf (.node 443 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))))) (.node 135 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 391 .leaf .leaf)) (.node 199 .leaf (.node 455 .leaf .leaf))) (.node 167 (.node 0 .leaf (.node 423 .leaf .leaf)) (.node 231 .leaf (.node 487 .leaf .leaf)))) (.node 151 (.node 0 (.node 0 .leaf (.node 407 .leaf .leaf)) (.node 215 .leaf (.node 471 .leaf .leaf))) (.node 183 (.node 0 .leaf (.node 439 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))))) (.node 143 (.node 0 (.node 0 (.node 0 .leaf (.node 399 .leaf .leaf)) (.node 207 .leaf (.node 463 .leaf .leaf))) (.node 175 (.node 0 .leaf (.node 431 .leaf .leaf)) (.node 239 .leaf (.node 495 .leaf .leaf)))) (.node 159 (.node 0 (.node 0 .leaf (.node 415 .leaf .leaf)) (.node 223 .leaf (.node 479 .leaf .leaf))) (.node 191 (.node 0 .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))))) (.node 130 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 386 .leaf .leaf)) (.node 194 .leaf (.node 450 .leaf .leaf))) (.node 162 (.node 0 .leaf (.node 418 .leaf .leaf)) (.node 226 .leaf (.node 482 .leaf .leaf)))) (.node 146 (.node 0 (.node 0 .leaf (.node 402 .leaf .leaf)) (.node 210 .leaf (.node 466 .leaf .leaf))) (.node 178 (.node 0 .leaf (.node 434 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))))) (.node 138 (.node 0 (.node 0 (.node 0 .leaf (.node 394 .leaf .leaf)) (.node 202 .leaf (.node 458 .leaf .leaf))) (.node 170 (.node 0 .leaf (.node 426 .leaf .leaf)) (.node 234 .leaf (.node 490 .leaf .leaf)))) (.node 154 (.node 0 (.node 0 .leaf (.node 410 .leaf .leaf)) (.node 218 .leaf (.node 474 .leaf .leaf))) (.node 186 (.node 0 .leaf (.node 442 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))))) (.node 134 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 390 .leaf .leaf)) (.node 198 .leaf (.node 454 .leaf .leaf))) (.node 166 (.node 0 .leaf (.node 422 .leaf .leaf)) (.node 230 .leaf (.node 486 .leaf .leaf)))) (.node 150 (.node 0 (.node 0 .leaf (.node 406 .leaf .leaf)) (.node 214 .leaf (.node 470 .leaf .leaf))) (.node 182 (.node 0 .leaf (.node 438 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))))) (.node 142 (.node 0 (.node 0 (.node 0 .leaf (.node 398 .leaf .leaf)) (.node 206 .leaf (.node 462 .leaf .leaf))) (.node 174 (.node 0 .leaf (.node 430 .leaf .leaf)) (.node 238 .leaf (.node 494 .leaf .leaf)))) (.node 158 (.node 0 (.node 0 .leaf (.node 414 .leaf .leaf)) (.node 222 .leaf (.node 478 .leaf .leaf))) (.node 190 (.node 0 .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))))) (.node 132 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 388 .leaf .leaf)) (.node 196 .leaf (.node 452 .leaf .leaf))) (.node 164 (.node 0 .leaf (.node 420 .leaf .leaf)) (.node 228 .leaf (.node 484 .leaf .leaf)))) (.node 148 (.node 0 (.node 0 .leaf (.node 404 .leaf .leaf)) (.node 212 .leaf (.node 468 .leaf .leaf))) (.node 180 (.node 0 .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))))) (.node 140 (.node 0 (.node 0 (.node 0 .leaf (.node 396 .leaf .leaf)) (.node 204 .leaf (.node 460 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 428 .leaf .leaf)) (.node 236 .leaf (.node 492 .leaf .leaf)))) (.node 156 (.node 0 (.node 0 .leaf (.node 412 .leaf .leaf)) (.node 220 .leaf (.node 476 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))))) (.node 136 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 392 .leaf .leaf)) (.node 200 .leaf (.node 456 .leaf .leaf))) (.node 168 (.node 0 .leaf (.node 424 .leaf .leaf)) (.node 232 .leaf (.node 488 .leaf .leaf)))) (.node 152 (.node 0 (.node 0 .leaf (.node 408 .leaf .leaf)) (.node 216 .leaf (.node 472 .leaf .leaf))) (.node 184 (.node 0 .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))))) (.node 144 (.node 0 (.node 0 (.node 0 .leaf (.node 400 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 432 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf)))) (.node 160 (.node 0 (.node 0 .leaf (.node 416 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))))), 256) .leaf .leaf)) (.node ((.node 65 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 321 .leaf .leaf)) (.node 193 .leaf (.node 449 .leaf .leaf))) (.node 97 (.node 0 .leaf (.node 353 .leaf .leaf)) (.node 225 .leaf (.node 481 .leaf .leaf)))) (.node 81 (.node 0 (.node 0 .leaf (.node 337 .leaf .leaf)) (.node 209 .leaf (.node 465 .leaf .leaf))) (.node 113 (.node 0 .leaf (.node 369 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))))) (.node 73 (.node 0 (.node 0 (.node 0 .leaf (.node 329 .leaf .leaf)) (.node 201 .leaf (.node 457 .leaf .leaf))) (.node 105 (.node 0 .leaf (.node 361 .leaf .leaf)) (.node 233 .leaf (.node 489 .leaf .leaf)))) (.node 89 (.node 0 (.node 0 .leaf (.node 345 .leaf .leaf)) (.node 217 .leaf (.node 473 .leaf .leaf))) (.node 121 (.node 0 .leaf (.node 377 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))))) (.node 69 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 325 .leaf .leaf)) (.node 197 .leaf (.node 453 .leaf .leaf))) (.node 101 (.node 0 .leaf (.node 357 .leaf .leaf)) (.node 229 .leaf (.node 485 .leaf .leaf)))) (.node 85 (.node 0 (.node 0 .leaf (.node 341 .leaf .leaf)) (.node 213 .leaf (.node 469 .leaf .leaf))) (.node 117 (.node 0 .leaf (.node 373 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))))) (.node 77 (.node 0 (.node 0 (.node 0 .leaf (.node 333 .leaf .leaf)) (.node 205 .leaf (.node 461 .leaf .leaf))) (.node 109 (.node 0 .leaf (.node 365 .leaf .leaf)) (.node 237 .leaf (.node 493 .leaf .leaf)))) (.node 93 (.node 0 (.node 0 .leaf (.node 349 .leaf .leaf)) (.node 221 .leaf (.node 477 .leaf .leaf))) (.node 125 (.node 0 .leaf (.node 381 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))))) (.node 67 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 323 .leaf .leaf)) (.node 195 .leaf (.node 451 .leaf .leaf))) (.node 99 (.node 0 .leaf (.node 355 .leaf .leaf)) (.node 227 .leaf (.node 483 .leaf .leaf)))) (.node 83 (.node 0 (.node 0 .leaf (.node 339 .leaf .leaf)) (.node 211 .leaf (.node 467 .leaf .leaf))) (.node 115 (.node 0 .leaf (.node 371 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))))) (.node 75 (.node 0 (.node 0 (.node 0 .leaf (.node 331 .leaf .leaf)) (.node 203 .leaf (.node 459 .leaf .leaf))) (.node 107 (.node 0 .leaf (.node 363 .leaf .leaf)) (.node 235 .leaf (.node 491 .leaf .leaf)))) (.node 91 (.node 0 (.node 0 .leaf (.node 347 .leaf .leaf)) (.node 219 .leaf (.node 475 .leaf .leaf))) (.node 123 (.node 0 .leaf (.node 379 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))))) (.node 71 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 327 .leaf .leaf)) (.node 199 .leaf (.node 455 .leaf .leaf))) (.node 103 (.node 0 .leaf (.node 359 .leaf .leaf)) (.node 231 .leaf (.node 487 .leaf .leaf)))) (.node 87 (.node 0 (.node 0 .leaf (.node 343 .leaf .leaf)) (.node 215 .leaf (.node 471 .leaf .leaf))) (.node 119 (.node 0 .leaf (.node 375 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))))) (.node 79 (.node 0 (.node 0 (.node 0 .leaf (.node 335 .leaf .leaf)) (.node 207 .leaf (.node 463 .leaf .leaf))) (.node 111 (.node 0 .leaf (.node 367 .leaf .leaf)) (.node 239 .leaf (.node 495 .leaf .leaf)))) (.node 95 (.node 0 (.node 0 .leaf (.node 351 .leaf .leaf)) (.node 223 .leaf (.node 479 .leaf .leaf))) (.node 127 (.node 0 .leaf (.node 383 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))))) (.node 66 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 322 .leaf .leaf)) (.node 194 .leaf (.node 450 .leaf .leaf))) (.node 98 (.node 0 .leaf (.node 354 .leaf .leaf)) (.node 226 .leaf (.node 482 .leaf .leaf)))) (.node 82 (.node 0 (.node 0 .leaf (.node 338 .leaf .leaf)) (.node 210 .leaf (.node 466 .leaf .leaf))) (.node 114 (.node 0 .leaf (.node 370 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))))) (.node 74 (.node 0 (.node 0 (.node 0 .leaf (.node 330 .leaf .leaf)) (.node 202 .leaf (.node 458 .leaf .leaf))) (.node 106 (.node 0 .leaf (.node 362 .leaf .leaf)) (.node 234 .leaf (.node 490 .leaf .leaf)))) (.node 90 (.node 0 (.node 0 .leaf (.node 346 .leaf .leaf)) (.node 218 .leaf (.node 474 .leaf .leaf))) (.node 122 (.node 0 .leaf (.node 378 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))))) (.node 70 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 326 .leaf .leaf)) (.node 198 .leaf (.node 454 .leaf .leaf))) (.node 102 (.node 0 .leaf (.node 358 .leaf .leaf)) (.node 230 .leaf (.node 486 .leaf .leaf)))) (.node 86 (.node 0 (.node 0 .leaf (.node 342 .leaf .leaf)) (.node 214 .leaf (.node 470 .leaf .leaf))) (.node 118 (.node 0 .leaf (.node 374 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))))) (.node 78 (.node 0 (.node 0 (.node 0 .leaf (.node 334 .leaf .leaf)) (.node 206 .leaf (.node 462 .leaf .leaf))) (.node 110 (.node 0 .leaf (.node 366 .leaf .leaf)) (.node 238 .leaf (.node 494 .leaf .leaf)))) (.node 94 (.node 0 (.node 0 .leaf (.node 350 .leaf .leaf)) (.node 222 .leaf (.node 478 .leaf .leaf))) (.node 126 (.node 0 .leaf (.node 382 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))))) (.node 68 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 324 .leaf .leaf)) (.node 196 .leaf (.node 452 .leaf .leaf))) (.node 100 (.node 0 .leaf (.node 356 .leaf .leaf)) (.node 228 .leaf (.node 484 .leaf .leaf)))) (.node 84 (.node 0 (.node 0 .leaf (.node 340 .leaf .leaf)) (.node 212 .leaf (.node 468 .leaf .leaf))) (.node 116 (.node 0 .leaf (.node 372 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))))) (.node 76 (.node 0 (.node 0 (.node 0 .leaf (.node 332 .leaf .leaf)) (.node 204 .leaf (.node 460 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 364 .leaf .leaf)) (.node 236 .leaf (.node 492 .leaf .leaf)))) (.node 92 (.node 0 (.node 0 .leaf (.node 348 .leaf .leaf)) (.node 220 .leaf (.node 476 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 380 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))))) (.node 72 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 328 .leaf .leaf)) (.node 200 .leaf (.node 456 .leaf .leaf))) (.node 104 (.node 0 .leaf (.node 360 .leaf .leaf)) (.node 232 .leaf (.node 488 .leaf .leaf)))) (.node 88 (.node 0 (.node 0 .leaf (.node 344 .leaf .leaf)) (.node 216 .leaf (.node 472 .leaf .leaf))) (.node 120 (.node 0 .leaf (.node 376 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))))) (.node 80 (.node 0 (.node 0 (.node 0 .leaf (.node 336 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 368 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf)))) (.node 96 (.node 0 (.node 0 .leaf (.node 352 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))))), 256) .leaf (.node ((.node 193 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 449 .leaf .leaf)) (.node 225 .leaf (.node 481 .leaf .leaf))) (.node 209 (.node 0 .leaf (.node 465 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf)))) (.node 201 (.node 0 (.node 0 .leaf (.node 457 .leaf .leaf)) (.node 233 .leaf (.node 489 .leaf .leaf))) (.node 217 (.node 0 .leaf (.node 473 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))))) (.node 197 (.node 0 (.node 0 (.node 0 .leaf (.node 453 .leaf .leaf)) (.node 229 .leaf (.node 485 .leaf .leaf))) (.node 213 (.node 0 .leaf (.node 469 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf)))) (.node 205 (.node 0 (.node 0 .leaf (.node 461 .leaf .leaf)) (.node 237 .leaf (.node 493 .leaf .leaf))) (.node 221 (.node 0 .leaf (.node 477 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))))) (.node 195 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 451 .leaf .leaf)) (.node 227 .leaf (.node 483 .leaf .leaf))) (.node 211 (.node 0 .leaf (.node 467 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf)))) (.node 203 (.node 0 (.node 0 .leaf (.node 459 .leaf .leaf)) (.node 235 .leaf (.node 491 .leaf .leaf))) (.node 219 (.node 0 .leaf (.node 475 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))))) (.node 199 (.node 0 (.node 0 (.node 0 .leaf (.node 455 .leaf .leaf)) (.node 231 .leaf (.node 487 .leaf .leaf))) (.node 215 (.node 0 .leaf (.node 471 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf)))) (.node 207 (.node 0 (.node 0 .leaf (.node 463 .leaf .leaf)) (.node 239 .leaf (.node 495 .leaf .leaf))) (.node 223 (.node 0 .leaf (.node 479 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))))) (.node 194 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 450 .leaf .leaf)) (.node 226 .leaf (.node 482 .leaf .leaf))) (.node 210 (.node 0 .leaf (.node 466 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf)))) (.node 202 (.node 0 (.node 0 .leaf (.node 458 .leaf .leaf)) (.node 234 .leaf (.node 490 .leaf .leaf))) (.node 218 (.node 0 .leaf (.node 474 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))))) (.node 198 (.node 0 (.node 0 (.node 0 .leaf (.node 454 .leaf .leaf)) (.node 230 .leaf (.node 486 .leaf .leaf))) (.node 214 (.node 0 .leaf (.node 470 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf)))) (.node 206 (.node 0 (.node 0 .leaf (.node 462 .leaf .leaf)) (.node 238 .leaf (.node 494 .leaf .leaf))) (.node 222 (.node 0 .leaf (.node 478 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))))) (.node 196 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 452 .leaf .leaf)) (.node 228 .leaf (.node 484 .leaf .leaf))) (.node 212 (.node 0 .leaf (.node 468 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf)))) (.node 204 (.node 0 (.node 0 .leaf (.node 460 .leaf .leaf)) (.node 236 .leaf (.node 492 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 476 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))))) (.node 200 (.node 0 (.node 0 (.node 0 .leaf (.node 456 .leaf .leaf)) (.node 232 .leaf (.node 488 .leaf .leaf))) (.node 216 (.node 0 .leaf (.node 472 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf)))) (.node 208 (.node 0 (.node 0 .leaf (.node 464 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))) (.node 224 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))))), 128) .leaf .leaf))) (.node ((.node 33 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 289 .leaf .leaf)) (.node 225 .leaf (.node 481 .leaf .leaf))) (.node 177 (.node 0 .leaf (.node 433 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf)))) (.node 41 (.node 0 (.node 0 .leaf (.node 297 .leaf .leaf)) (.node 233 .leaf (.node 489 .leaf .leaf))) (.node 185 (.node 0 .leaf (.node 441 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))))) (.node 37 (.node 0 (.node 0 (.node 0 .leaf (.node 293 .leaf .leaf)) (.node 229 .leaf (.node 485 .leaf .leaf))) (.node 181 (.node 0 .leaf (.node 437 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf)))) (.node 45 (.node 0 (.node 0 .leaf (.node 301 .leaf .leaf)) (.node 237 .leaf (.node 493 .leaf .leaf))) (.node 189 (.node 0 .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))))) (.node 35 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 291 .leaf .leaf)) (.node 227 .leaf (.node 483 .leaf .leaf))) (.node 179 (.node 0 .leaf (.node 435 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf)))) (.node 43 (.node 0 (.node 0 .leaf (.node 299 .leaf .leaf)) (.node 235 .leaf (.node 491 .leaf .leaf))) (.node 187 (.node 0 .leaf (.node 443 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))))) (.node 39 (.node 0 (.node 0 (.node 0 .leaf (.node 295 .leaf .leaf)) (.node 231 .leaf (.node 487 .leaf .leaf))) (.node 183 (.node 0 .leaf (.node 439 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf)))) (.node 47 (.node 0 (.node 0 .leaf (.node 303 .leaf .leaf)) (.node 239 .leaf (.node 495 .leaf .leaf))) (.node 191 (.node 0 .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))))) (.node 34 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 290 .leaf .leaf)) (.node 226 .leaf (.node 482 .leaf .leaf))) (.node 178 (.node 0 .leaf (.node 434 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf)))) (.node 42 (.node 0 (.node 0 .leaf (.node 298 .leaf .leaf)) (.node 234 .leaf (.node 490 .leaf .leaf))) (.node 186 (.node 0 .leaf (.node 442 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))))) (.node 38 (.node 0 (.node 0 (.node 0 .leaf (.node 294 .leaf .leaf)) (.node 230 .leaf (.node 486 .leaf .leaf))) (.node 182 (.node 0 .leaf (.node 438 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf)))) (.node 46 (.node 0 (.node 0 .leaf (.node 302 .leaf .leaf)) (.node 238 .leaf (.node 494 .leaf .leaf))) (.node 190 (.node 0 .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))))) (.node 36 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 292 .leaf .leaf)) (.node 228 .leaf (.node 484 .leaf .leaf))) (.node 180 (.node 0 .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf)))) (.node 44 (.node 0 (.node 0 .leaf (.node 300 .leaf .leaf)) (.node 236 .leaf (.node 492 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))))) (.node 40 (.node 0 (.node 0 (.node 0 .leaf (.node 296 .leaf .leaf)) (.node 232 .leaf (.node 488 .leaf .leaf))) (.node 184 (.node 0 .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf)))) (.node 48 (.node 0 (.node 0 .leaf (.node 304 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))))), 128) (.node (.leaf, 0) .leaf (.node ((.node 161 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 481 .leaf .leaf)) (.node 433 .leaf (.node 497 .leaf .leaf))) (.node 169 (.node 0 .leaf (.node 489 .leaf .leaf)) (.node 441 .leaf (.node 505 .leaf .leaf)))) (.node 165 (.node 0 (.node 0 .leaf (.node 485 .leaf .leaf)) (.node 437 .leaf (.node 501 .leaf .leaf))) (.node 173 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))))) (.node 163 (.node 0 (.node 0 (.node 0 .leaf (.node 483 .leaf .leaf)) (.node 435 .leaf (.node 499 .leaf .leaf))) (.node 171 (.node 0 .leaf (.node 491 .leaf .leaf)) (.node 443 .leaf (.node 507 .leaf .leaf)))) (.node 167 (.node 0 (.node 0 .leaf (.node 487 .leaf .leaf)) (.node 439 .leaf (.node 503 .leaf .leaf))) (.node 175 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))))) (.node 162 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 482 .leaf .leaf)) (.node 434 .leaf (.node 498 .leaf .leaf))) (.node 170 (.node 0 .leaf (.node 490 .leaf .leaf)) (.node 442 .leaf (.node 506 .leaf .leaf)))) (.node 166 (.node 0 (.node 0 .leaf (.node 486 .leaf .leaf)) (.node 438 .leaf (.node 502 .leaf .leaf))) (.node 174 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))))) (.node 164 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 168 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 97 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 481 .leaf .leaf)) (.node 369 .leaf (.node 497 .leaf .leaf))) (.node 105 (.node 0 .leaf (.node 489 .leaf .leaf)) (.node 377 .leaf (.node 505 .leaf .leaf)))) (.node 101 (.node 0 (.node 0 .leaf (.node 485 .leaf .leaf)) (.node 373 .leaf (.node 501 .leaf .leaf))) (.node 109 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))))) (.node 99 (.node 0 (.node 0 (.node 0 .leaf (.node 483 .leaf .leaf)) (.node 371 .leaf (.node 499 .leaf .leaf))) (.node 107 (.node 0 .leaf (.node 491 .leaf .leaf)) (.node 379 .leaf (.node 507 .leaf .leaf)))) (.node 103 (.node 0 (.node 0 .leaf (.node 487 .leaf .leaf)) (.node 375 .leaf (.node 503 .leaf .leaf))) (.node 111 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))))) (.node 98 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 482 .leaf .leaf)) (.node 370 .leaf (.node 498 .leaf .leaf))) (.node 106 (.node 0 .leaf (.node 490 .leaf .leaf)) (.node 378 .leaf (.node 506 .leaf .leaf)))) (.node 102 (.node 0 (.node 0 .leaf (.node 486 .leaf .leaf)) (.node 374 .leaf (.node 502 .leaf .leaf))) (.node 110 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))))) (.node 100 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 104 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf (.node ((.node 225 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 481 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))) (.node 233 (.node 0 .leaf (.node 489 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))) (.node 229 (.node 0 (.node 0 .leaf (.node 485 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))) (.node 237 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))) (.node 227 (.node 0 (.node 0 (.node 0 .leaf (.node 483 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 235 (.node 0 .leaf (.node 491 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))) (.node 231 (.node 0 (.node 0 .leaf (.node 487 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))) (.node 239 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))) (.node 226 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 482 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 234 (.node 0 .leaf (.node 490 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))) (.node 230 (.node 0 (.node 0 .leaf (.node 486 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))) (.node 238 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))) (.node 228 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 236 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 232 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 240 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf)))) (.node ((.node 17 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 273 .leaf .leaf)) (.node 209 .leaf (.node 465 .leaf .leaf))) (.node 177 (.node 0 .leaf (.node 433 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf)))) (.node 25 (.node 0 (.node 0 .leaf (.node 281 .leaf .leaf)) (.node 217 .leaf (.node 473 .leaf .leaf))) (.node 185 (.node 0 .leaf (.node 441 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))))) (.node 21 (.node 0 (.node 0 (.node 0 .leaf (.node 277 .leaf .leaf)) (.node 213 .leaf (.node 469 .leaf .leaf))) (.node 181 (.node 0 .leaf (.node 437 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf)))) (.node 29 (.node 0 (.node 0 .leaf (.node 285 .leaf .leaf)) (.node 221 .leaf (.node 477 .leaf .leaf))) (.node 189 (.node 0 .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))))) (.node 19 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 275 .leaf .leaf)) (.node 211 .leaf (.node 467 .leaf .leaf))) (.node 179 (.node 0 .leaf (.node 435 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf)))) (.node 27 (.node 0 (.node 0 .leaf (.node 283 .leaf .leaf)) (.node 219 .leaf (.node 475 .leaf .leaf))) (.node 187 (.node 0 .leaf (.node 443 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))))) (.node 23 (.node 0 (.node 0 (.node 0 .leaf (.node 279 .leaf .leaf)) (.node 215 .leaf (.node 471 .leaf .leaf))) (.node 183 (.node 0 .leaf (.node 439 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf)))) (.node 31 (.node 0 (.node 0 .leaf (.node 287 .leaf .leaf)) (.node 223 .leaf (.node 479 .leaf .leaf))) (.node 191 (.node 0 .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))))) (.node 18 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 274 .leaf .leaf)) (.node 210 .leaf (.node 466 .leaf .leaf))) (.node 178 (.node 0 .leaf (.node 434 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf)))) (.node 26 (.node 0 (.node 0 .leaf (.node 282 .leaf .leaf)) (.node 218 .leaf (.node 474 .leaf .leaf))) (.node 186 (.node 0 .leaf (.node 442 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))))) (.node 22 (.node 0 (.node 0 (.node 0 .leaf (.node 278 .leaf .leaf)) (.node 214 .leaf (.node 470 .leaf .leaf))) (.node 182 (.node 0 .leaf (.node 438 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf)))) (.node 30 (.node 0 (.node 0 .leaf (.node 286 .leaf .leaf)) (.node 222 .leaf (.node 478 .leaf .leaf))) (.node 190 (.node 0 .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))))) (.node 20 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 276 .leaf .leaf)) (.node 212 .leaf (.node 468 .leaf .leaf))) (.node 180 (.node 0 .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf)))) (.node 28 (.node 0 (.node 0 .leaf (.node 284 .leaf .leaf)) (.node 220 .leaf (.node 476 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))))) (.node 24 (.node 0 (.node 0 (.node 0 .leaf (.node 280 .leaf .leaf)) (.node 216 .leaf (.node 472 .leaf .leaf))) (.node 184 (.node 0 .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf)))) (.node 32 (.node 0 (.node 0 .leaf (.node 288 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))))), 128) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 145 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 465 .leaf .leaf)) (.node 433 .leaf (.node 497 .leaf .leaf))) (.node 153 (.node 0 .leaf (.node 473 .leaf .leaf)) (.node 441 .leaf (.node 505 .leaf .leaf)))) (.node 149 (.node 0 (.node 0 .leaf (.node 469 .leaf .leaf)) (.node 437 .leaf (.node 501 .leaf .leaf))) (.node 157 (.node 0 .leaf (.node 477 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))))) (.node 147 (.node 0 (.node 0 (.node 0 .leaf (.node 467 .leaf .leaf)) (.node 435 .leaf (.node 499 .leaf .leaf))) (.node 155 (.node 0 .leaf (.node 475 .leaf .leaf)) (.node 443 .leaf (.node 507 .leaf .leaf)))) (.node 151 (.node 0 (.node 0 .leaf (.node 471 .leaf .leaf)) (.node 439 .leaf (.node 503 .leaf .leaf))) (.node 159 (.node 0 .leaf (.node 479 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))))) (.node 146 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 466 .leaf .leaf)) (.node 434 .leaf (.node 498 .leaf .leaf))) (.node 154 (.node 0 .leaf (.node 474 .leaf .leaf)) (.node 442 .leaf (.node 506 .leaf .leaf)))) (.node 150 (.node 0 (.node 0 .leaf (.node 470 .leaf .leaf)) (.node 438 .leaf (.node 502 .leaf .leaf))) (.node 158 (.node 0 .leaf (.node 478 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))))) (.node 148 (.node 0 (.node 0 (.node 0 .leaf (.node 468 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 476 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 152 (.node 0 (.node 0 .leaf (.node 472 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 160 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 81 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 465 .leaf .leaf)) (.node 369 .leaf (.node 497 .leaf .leaf))) (.node 89 (.node 0 .leaf (.node 473 .leaf .leaf)) (.node 377 .leaf (.node 505 .leaf .leaf)))) (.node 85 (.node 0 (.node 0 .leaf (.node 469 .leaf .leaf)) (.node 373 .leaf (.node 501 .leaf .leaf))) (.node 93 (.node 0 .leaf (.node 477 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))))) (.node 83 (.node 0 (.node 0 (.node 0 .leaf (.node 467 .leaf .leaf)) (.node 371 .leaf (.node 499 .leaf .leaf))) (.node 91 (.node 0 .leaf (.node 475 .leaf .leaf)) (.node 379 .leaf (.node 507 .leaf .leaf)))) (.node 87 (.node 0 (.node 0 .leaf (.node 471 .leaf .leaf)) (.node 375 .leaf (.node 503 .leaf .leaf))) (.node 95 (.node 0 .leaf (.node 479 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))))) (.node 82 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 466 .leaf .leaf)) (.node 370 .leaf (.node 498 .leaf .leaf))) (.node 90 (.node 0 .leaf (.node 474 .leaf .leaf)) (.node 378 .leaf (.node 506 .leaf .leaf)))) (.node 86 (.node 0 (.node 0 .leaf (.node 470 .leaf .leaf)) (.node 374 .leaf (.node 502 .leaf .leaf))) (.node 94 (.node 0 .leaf (.node 478 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))))) (.node 84 (.node 0 (.node 0 (.node 0 .leaf (.node 468 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 476 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 88 (.node 0 (.node 0 .leaf (.node 472 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf (.node ((.node 209 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 465 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))) (.node 217 (.node 0 .leaf (.node 473 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))) (.node 213 (.node 0 (.node 0 .leaf (.node 469 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))) (.node 221 (.node 0 .leaf (.node 477 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))) (.node 211 (.node 0 (.node 0 (.node 0 .leaf (.node 467 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 219 (.node 0 .leaf (.node 475 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))) (.node 215 (.node 0 (.node 0 .leaf (.node 471 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))) (.node 223 (.node 0 .leaf (.node 479 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))) (.node 210 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 466 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 218 (.node 0 .leaf (.node 474 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))) (.node 214 (.node 0 (.node 0 .leaf (.node 470 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))) (.node 222 (.node 0 .leaf (.node 478 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))) (.node 212 (.node 0 (.node 0 (.node 0 .leaf (.node 468 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 476 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 216 (.node 0 (.node 0 .leaf (.node 472 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 224 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf))) (.node ((.node 49 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 305 .leaf .leaf)) (.node 177 .leaf (.node 433 .leaf .leaf))) (.node 113 (.node 0 .leaf (.node 369 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf)))) (.node 57 (.node 0 (.node 0 .leaf (.node 313 .leaf .leaf)) (.node 185 .leaf (.node 441 .leaf .leaf))) (.node 121 (.node 0 .leaf (.node 377 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))))) (.node 53 (.node 0 (.node 0 (.node 0 .leaf (.node 309 .leaf .leaf)) (.node 181 .leaf (.node 437 .leaf .leaf))) (.node 117 (.node 0 .leaf (.node 373 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf)))) (.node 61 (.node 0 (.node 0 .leaf (.node 317 .leaf .leaf)) (.node 189 .leaf (.node 445 .leaf .leaf))) (.node 125 (.node 0 .leaf (.node 381 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))))) (.node 51 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 307 .leaf .leaf)) (.node 179 .leaf (.node 435 .leaf .leaf))) (.node 115 (.node 0 .leaf (.node 371 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf)))) (.node 59 (.node 0 (.node 0 .leaf (.node 315 .leaf .leaf)) (.node 187 .leaf (.node 443 .leaf .leaf))) (.node 123 (.node 0 .leaf (.node 379 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))))) (.node 55 (.node 0 (.node 0 (.node 0 .leaf (.node 311 .leaf .leaf)) (.node 183 .leaf (.node 439 .leaf .leaf))) (.node 119 (.node 0 .leaf (.node 375 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf)))) (.node 63 (.node 0 (.node 0 .leaf (.node 319 .leaf .leaf)) (.node 191 .leaf (.node 447 .leaf .leaf))) (.node 127 (.node 0 .leaf (.node 383 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))))) (.node 50 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 306 .leaf .leaf)) (.node 178 .leaf (.node 434 .leaf .leaf))) (.node 114 (.node 0 .leaf (.node 370 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf)))) (.node 58 (.node 0 (.node 0 .leaf (.node 314 .leaf .leaf)) (.node 186 .leaf (.node 442 .leaf .leaf))) (.node 122 (.node 0 .leaf (.node 378 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))))) (.node 54 (.node 0 (.node 0 (.node 0 .leaf (.node 310 .leaf .leaf)) (.node 182 .leaf (.node 438 .leaf .leaf))) (.node 118 (.node 0 .leaf (.node 374 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf)))) (.node 62 (.node 0 (.node 0 .leaf (.node 318 .leaf .leaf)) (.node 190 .leaf (.node 446 .leaf .leaf))) (.node 126 (.node 0 .leaf (.node 382 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))))) (.node 52 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 308 .leaf .leaf)) (.node 180 .leaf (.node 436 .leaf .leaf))) (.node 116 (.node 0 .leaf (.node 372 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf)))) (.node 60 (.node 0 (.node 0 .leaf (.node 316 .leaf .leaf)) (.node 188 .leaf (.node 444 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 380 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))))) (.node 56 (.node 0 (.node 0 (.node 0 .leaf (.node 312 .leaf .leaf)) (.node 184 .leaf (.node 440 .leaf .leaf))) (.node 120 (.node 0 .leaf (.node 376 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf)))) (.node 64 (.node 0 (.node 0 .leaf (.node 320 .leaf .leaf)) (.node 192 .leaf (.node 448 .leaf .leaf))) (.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))))), 128) (.node (.leaf, 0) .leaf (.node ((.node 177 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 433 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))) (.node 185 (.node 0 .leaf (.node 441 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))) (.node 181 (.node 0 (.node 0 .leaf (.node 437 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))) (.node 189 (.node 0 .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))) (.node 179 (.node 0 (.node 0 (.node 0 .leaf (.node 435 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 187 (.node 0 .leaf (.node 443 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))) (.node 183 (.node 0 (.node 0 .leaf (.node 439 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))) (.node 191 (.node 0 .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))) (.node 178 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 434 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 186 (.node 0 .leaf (.node 442 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))) (.node 182 (.node 0 (.node 0 .leaf (.node 438 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))) (.node 190 (.node 0 .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))) (.node 180 (.node 0 (.node 0 (.node 0 .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 184 (.node 0 (.node 0 .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 113 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 369 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))) (.node 121 (.node 0 .leaf (.node 377 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))) (.node 117 (.node 0 (.node 0 .leaf (.node 373 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))) (.node 125 (.node 0 .leaf (.node 381 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))) (.node 115 (.node 0 (.node 0 (.node 0 .leaf (.node 371 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 123 (.node 0 .leaf (.node 379 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))) (.node 119 (.node 0 (.node 0 .leaf (.node 375 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))) (.node 127 (.node 0 .leaf (.node 383 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))) (.node 114 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 370 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 122 (.node 0 .leaf (.node 378 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))) (.node 118 (.node 0 (.node 0 .leaf (.node 374 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))) (.node 126 (.node 0 .leaf (.node 382 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))) (.node 116 (.node 0 (.node 0 (.node 0 .leaf (.node 372 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 380 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 120 (.node 0 (.node 0 .leaf (.node 376 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf (.node ((.node 241 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 497 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))) (.node 245 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))) (.node 243 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))) (.node 247 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))) (.node 242 (.node 0 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))) (.node 246 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))) (.node 244 (.node 0 (.node 0 .leaf (.node 500 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 248 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))), 32) .leaf .leaf))))) (.node ((.node 9 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 11 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 10 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 12 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 137 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 139 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 138 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 140 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 73 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 75 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 74 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 76 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 201 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 203 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 202 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 204 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 41 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 43 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 42 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 44 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 169 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 171 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 170 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 105 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 107 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 106 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 233 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 235 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 234 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 236 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 25 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 27 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 26 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 28 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 153 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 155 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 154 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 89 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 91 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 90 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 217 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 219 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 218 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 57 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 59 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 58 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 60 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 185 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 187 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 186 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 121 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 123 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 122 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 249 (.node 0 (.node 0 (.node 0 .leaf (.node 505 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 251 (.node 0 .leaf (.node 507 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 250 (.node 0 (.node 0 .leaf (.node 506 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 252 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))))) (.node ((.node 5 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 7 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 6 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 8 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 133 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 135 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 134 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 136 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 69 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 71 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 70 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 72 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 197 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 199 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 198 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 200 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 37 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 39 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 38 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 40 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 165 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 167 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 166 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 168 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 101 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 103 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 102 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 104 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 229 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 231 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 230 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 232 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 21 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 23 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 22 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 24 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 149 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 151 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 150 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 152 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 85 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 87 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 86 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 88 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 213 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 215 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 214 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 216 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 53 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 55 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 54 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 56 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 181 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 183 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 182 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 184 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 117 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 119 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 118 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 120 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 245 (.node 0 (.node 0 (.node 0 .leaf (.node 501 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 247 (.node 0 .leaf (.node 503 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 246 (.node 0 (.node 0 .leaf (.node 502 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 248 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))))) (.node ((.node 13 (.node 0 (.node 0 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 271 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 14 (.node 0 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 464 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 141 (.node 0 (.node 0 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 143 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 142 (.node 0 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 464 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 77 (.node 0 (.node 0 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 79 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 78 (.node 0 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 464 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 205 (.node 0 (.node 0 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 207 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 206 (.node 0 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 464 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 45 (.node 0 (.node 0 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 47 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 46 (.node 0 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 304 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 173 (.node 0 (.node 0 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 175 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 174 (.node 0 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 109 (.node 0 (.node 0 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 111 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 110 (.node 0 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 237 (.node 0 (.node 0 (.node 0 .leaf (.node 493 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 239 (.node 0 .leaf (.node 495 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 238 (.node 0 (.node 0 .leaf (.node 494 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 240 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 29 (.node 0 (.node 0 (.node 0 .leaf (.node 477 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 31 (.node 0 .leaf (.node 479 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 30 (.node 0 (.node 0 .leaf (.node 478 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 288 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 157 (.node 0 (.node 0 (.node 0 .leaf (.node 477 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 159 (.node 0 .leaf (.node 479 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 158 (.node 0 (.node 0 .leaf (.node 478 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 160 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 93 (.node 0 (.node 0 (.node 0 .leaf (.node 477 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 95 (.node 0 .leaf (.node 479 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 94 (.node 0 (.node 0 .leaf (.node 478 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 221 (.node 0 (.node 0 (.node 0 .leaf (.node 477 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 223 (.node 0 .leaf (.node 479 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 222 (.node 0 (.node 0 .leaf (.node 478 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 224 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 61 (.node 0 (.node 0 (.node 0 .leaf (.node 445 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 63 (.node 0 .leaf (.node 447 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 62 (.node 0 (.node 0 .leaf (.node 446 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 320 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 189 (.node 0 (.node 0 (.node 0 .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 191 (.node 0 .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 190 (.node 0 (.node 0 .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 125 (.node 0 (.node 0 (.node 0 .leaf (.node 381 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 127 (.node 0 .leaf (.node 383 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 126 (.node 0 (.node 0 .leaf (.node 382 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 253 (.node 0 (.node 0 .leaf (.node 509 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))) (.node 254 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))))))) (.node ((.node 3 (.node 0 (.node 0 (.node 0 .leaf (.node 451 .leaf .leaf)) (.node 307 .leaf (.node 499 .leaf .leaf))) (.node 271 (.node 0 .leaf (.node 463 .leaf .leaf)) (.node 319 .leaf (.node 511 .leaf .leaf)))) (.node 12 (.node 0 (.node 0 .leaf (.node 460 .leaf .leaf)) (.node 316 .leaf (.node 508 .leaf .leaf))) (.node 304 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 131 (.node 0 (.node 0 (.node 0 .leaf (.node 451 .leaf .leaf)) (.node 179 .leaf (.node 499 .leaf .leaf))) (.node 143 (.node 0 .leaf (.node 463 .leaf .leaf)) (.node 191 .leaf (.node 511 .leaf .leaf)))) (.node 140 (.node 0 (.node 0 .leaf (.node 460 .leaf .leaf)) (.node 188 .leaf (.node 508 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 67 (.node 0 (.node 0 (.node 0 .leaf (.node 451 .leaf .leaf)) (.node 115 .leaf (.node 499 .leaf .leaf))) (.node 79 (.node 0 .leaf (.node 463 .leaf .leaf)) (.node 127 .leaf (.node 511 .leaf .leaf)))) (.node 76 (.node 0 (.node 0 .leaf (.node 460 .leaf .leaf)) (.node 124 .leaf (.node 508 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 195 (.node 0 (.node 0 (.node 0 .leaf (.node 451 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 207 (.node 0 .leaf (.node 463 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 204 (.node 0 (.node 0 .leaf (.node 460 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 240 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 35 (.node 0 (.node 0 (.node 0 .leaf (.node 291 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 47 (.node 0 .leaf (.node 303 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 44 (.node 0 (.node 0 .leaf (.node 300 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 240 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 163 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 175 .leaf (.node 511 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 99 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 111 .leaf (.node 511 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 227 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 239 .leaf (.node 511 .leaf .leaf))) (.node 236 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 19 (.node 0 (.node 0 (.node 0 .leaf (.node 275 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 31 (.node 0 .leaf (.node 287 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 28 (.node 0 (.node 0 .leaf (.node 284 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 224 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 147 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 159 .leaf (.node 511 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 83 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 95 .leaf (.node 511 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 211 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 223 .leaf (.node 511 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 51 (.node 0 (.node 0 (.node 0 .leaf (.node 307 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 63 (.node 0 .leaf (.node 319 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 60 (.node 0 (.node 0 .leaf (.node 316 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 179 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 191 .leaf (.node 511 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 115 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 127 .leaf (.node 511 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 243 (.node 0 (.node 0 .leaf (.node 499 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))) (.node 252 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))))) (.node ((.node 11 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 139 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 75 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 203 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 43 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 171 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 107 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 235 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 27 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 155 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 91 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 219 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 59 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 187 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 123 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 251 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 7 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 135 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 71 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 199 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 39 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 167 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 103 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 231 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 23 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 151 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 87 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 215 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 55 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 183 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 119 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 247 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 15 (.node 0 (.node 0 .leaf (.node 271 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))) (.node 240 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 143 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 79 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 207 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 47 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 175 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 111 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 239 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 31 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 159 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 95 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 223 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 63 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 191 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 127 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 255 (.node 0 .leaf (.node 511 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))))))) (.node ((.node 2 (.node 0 (.node 0 (.node 0 .leaf (.node 258 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 14 (.node 0 .leaf (.node 270 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))) (.node 12 (.node 0 (.node 0 .leaf (.node 268 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 240 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 130 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 142 .leaf (.node 510 .leaf .leaf))) (.node 140 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 66 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 78 .leaf (.node 510 .leaf .leaf))) (.node 76 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 194 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 206 .leaf (.node 510 .leaf .leaf))) (.node 204 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 34 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 46 .leaf (.node 510 .leaf .leaf))) (.node 44 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) (.node (.leaf, 0) .leaf (.node ((.node 162 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 174 .leaf (.node 510 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 98 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 110 .leaf (.node 510 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 226 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 238 .leaf (.node 510 .leaf .leaf))) (.node 236 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 18 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 30 .leaf (.node 510 .leaf .leaf))) (.node 28 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 146 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 158 .leaf (.node 510 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 82 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 94 .leaf (.node 510 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 210 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 222 .leaf (.node 510 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 50 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 62 .leaf (.node 510 .leaf .leaf))) (.node 60 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf)))), 8) (.node (.leaf, 0) .leaf (.node ((.node 178 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 190 .leaf (.node 510 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 114 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 126 .leaf (.node 510 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 242 (.node 0 (.node 0 .leaf (.node 498 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 252 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))))) (.node ((.node 10 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 138 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 74 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 202 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 42 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 170 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 106 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 234 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 26 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 154 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 90 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 218 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 58 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 186 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 122 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 250 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 6 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 134 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 70 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 198 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 38 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 166 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 102 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 230 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 22 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 150 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 86 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 214 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 54 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 182 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 118 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 246 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 14 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 142 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 78 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 206 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 46 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 174 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 110 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 238 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 30 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 158 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 94 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 222 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 62 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 190 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 126 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 254 (.node 0 .leaf (.node 510 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))))))) (.node ((.node 4 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 468 .leaf (.node 500 .leaf .leaf))) (.node 12 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 476 .leaf (.node 508 .leaf .leaf)))) (.node 8 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 472 .leaf (.node 504 .leaf .leaf))) (.node 464 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 132 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 468 .leaf (.node 500 .leaf .leaf))) (.node 140 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 476 .leaf (.node 508 .leaf .leaf)))) (.node 136 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 472 .leaf (.node 504 .leaf .leaf))) (.node 464 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 68 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 468 .leaf (.node 500 .leaf .leaf))) (.node 76 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 476 .leaf (.node 508 .leaf .leaf)))) (.node 72 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 472 .leaf (.node 504 .leaf .leaf))) (.node 464 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 196 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 468 .leaf (.node 500 .leaf .leaf))) (.node 204 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 476 .leaf (.node 508 .leaf .leaf)))) (.node 200 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 472 .leaf (.node 504 .leaf .leaf))) (.node 464 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 36 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 44 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 40 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 304 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 164 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 172 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 168 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 100 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 108 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 104 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 228 (.node 0 (.node 0 (.node 0 .leaf (.node 484 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 236 (.node 0 .leaf (.node 492 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 232 (.node 0 (.node 0 .leaf (.node 488 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 240 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 20 (.node 0 (.node 0 (.node 0 .leaf (.node 468 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 28 (.node 0 .leaf (.node 476 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 24 (.node 0 (.node 0 .leaf (.node 472 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 288 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 148 (.node 0 (.node 0 (.node 0 .leaf (.node 468 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 156 (.node 0 .leaf (.node 476 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 152 (.node 0 (.node 0 .leaf (.node 472 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 160 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 84 (.node 0 (.node 0 (.node 0 .leaf (.node 468 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 92 (.node 0 .leaf (.node 476 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 88 (.node 0 (.node 0 .leaf (.node 472 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 212 (.node 0 (.node 0 (.node 0 .leaf (.node 468 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 220 (.node 0 .leaf (.node 476 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 216 (.node 0 (.node 0 .leaf (.node 472 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 224 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 52 (.node 0 (.node 0 (.node 0 .leaf (.node 436 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 60 (.node 0 .leaf (.node 444 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 56 (.node 0 (.node 0 .leaf (.node 440 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 320 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) (.node (.leaf, 0) .leaf (.node ((.node 180 (.node 0 (.node 0 (.node 0 .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 188 (.node 0 .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 184 (.node 0 (.node 0 .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 116 (.node 0 (.node 0 (.node 0 .leaf (.node 372 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 124 (.node 0 .leaf (.node 380 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 120 (.node 0 (.node 0 .leaf (.node 376 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 244 (.node 0 (.node 0 .leaf (.node 500 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 248 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))))) (.node ((.node 12 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 140 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 76 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 204 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 44 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 172 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 108 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 236 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 28 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 156 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 92 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 220 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 60 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 188 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 124 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 252 (.node 0 .leaf (.node 508 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 8 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 136 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 72 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 200 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 40 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 168 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 104 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 232 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 24 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 152 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 88 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 216 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 56 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) (.node (.leaf, 0) .leaf (.node ((.node 184 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 120 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 248 (.node 0 .leaf (.node 504 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 16 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 272 .leaf .leaf)) (.node 144 .leaf (.node 400 .leaf .leaf))) (.node 80 (.node 0 .leaf (.node 336 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf)))) (.node 48 (.node 0 (.node 0 .leaf (.node 304 .leaf .leaf)) (.node 176 .leaf (.node 432 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 368 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))))) (.node 32 (.node 0 (.node 0 (.node 0 .leaf (.node 288 .leaf .leaf)) (.node 160 .leaf (.node 416 .leaf .leaf))) (.node 96 (.node 0 .leaf (.node 352 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf)))) (.node 64 (.node 0 (.node 0 .leaf (.node 320 .leaf .leaf)) (.node 192 .leaf (.node 448 .leaf .leaf))) (.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))), 32) (.node (.leaf, 0) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 144 (.node 0 (.node 0 (.node 0 .leaf (.node 400 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf))) (.node 176 (.node 0 .leaf (.node 432 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf)))) (.node 160 (.node 0 (.node 0 .leaf (.node 416 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 80 (.node 0 (.node 0 (.node 0 .leaf (.node 336 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf))) (.node 112 (.node 0 .leaf (.node 368 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf)))) (.node 96 (.node 0 (.node 0 .leaf (.node 352 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 208 (.node 0 (.node 0 .leaf (.node 464 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))) (.node 224 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 48 (.node 0 (.node 0 .leaf (.node 304 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) (.node (.leaf, 0) .leaf (.node ((.node 176 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 112 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 240 (.node 0 .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 32 (.node 0 (.node 0 .leaf (.node 288 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) (.node (.leaf, 0) (.node (.leaf, 0) .leaf (.node ((.node 160 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 96 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 224 (.node 0 .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 64 (.node 0 (.node 0 .leaf (.node 320 .leaf .leaf)) (.node 192 .leaf (.node 448 .leaf .leaf))) (.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) (.node (.leaf, 0) .leaf (.node ((.node 192 (.node 0 .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 128 (.node 0 .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 256 .leaf (.node 512 .leaf .leaf)), 2) .leaf .leaf)))))))))

private theorem a8_table_ok : checkTable 256 1 a8Tbl = true := by decide

private theorem a9_low_ok : checkTableHalf 256 1 a8Tbl a9LowTbl = true := by decide

private theorem a8_lookup_eq :
    ∀ a, 1 ≤ a → a < 256 → ∀ b, 1 ≤ b → b ≤ 256 →
      tblLookup 256 a8Tbl a b = value 256 a b :=
  checkTable_spec (by omega) a8_table_ok

private theorem a8_val {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256) :
    value 256 a b = tblLookup 256 a8Tbl a b := by
  rcases eq_or_lt_of_le ha2 with rfl | hlt
  · rw [(value_source 256).top hb1 hb2]; simp [tblLookup]
  · exact (a8_lookup_eq a ha1 hlt b hb1 hb2).symm

private theorem a9_val {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a < 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 512) :
    value 512 a b = tblLookupHalf 256 a8Tbl a9LowTbl a b :=
  (checkTableHalf_spec (n := 8) (lo := 1) (by omega) a8_lookup_eq a9_low_ok a ha1 ha2 b hb1 hb2).symm

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

/-- Local congruence for `A_8` products below any ceiling `γ < γ 8`. -/
private theorem agree_a8_lt (z : Self ho) {γ : Set.Iio o} (hγ : γ < gamma (Alg) z 8)
    {a b c : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = c) :
    RealizeAbstractRestriction.Agree (Alg) γ
      ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  have hhigh : γ < (Alg).crit (num (Alg) z 256) := by
    simpa [RealizeAbstractTables.gamma] using hγ
  have hv : value 256 a b = c := (a8_val ha1 ha2 hb1 hb2).trans heq
  have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
  rwa [hv] at hag

private theorem crit_num_ge_of_dvd (z : Self ho) {k m : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m) :
    gamma (Alg) z k ≤ (Alg).crit (num (Alg) z m) := by
  by_contra! hlt
  have hres : PositiveResidue (2 ^ k) m = 2 ^ k :=
    (positiveResidue_top_iff (Nat.two_pow_pos k) hm).mpr hdvd
  have heq : evalL k (shiftWord (m - 1)) = evalL k (shiftWord (2 ^ k - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm,
      Nat.sub_add_cancel (Nat.two_pow_pos k), hres,
      positiveResidue_identity (Nat.two_pow_pos k) le_rfl]
  have hc := (RealizeAbstractTables.equal (Alg) z k hlt heq).crit (.inl le_rfl)
  exact hlt.ne hc

private theorem crit_num_eq_gamma_of_a8 (z : Self ho) {m k : ℕ} (hm0 : 0 < m)
    (hdvd : 2 ^ k ∣ m) (hndvd : ¬ 2 ^ (k + 1) ∣ m) :
    (Alg).crit (num (Alg) z m) = gamma (Alg) z k := by
  have hge := crit_num_ge_of_dvd z hm0 hdvd
  refine le_antisymm ?_ hge
  by_contra! hlt
  have hres : PositiveResidue (2 ^ (k + 1)) m = 2 ^ k := by
    obtain ⟨q, rfl⟩ := hdvd
    have hodd : q % 2 = 1 := by
      by_contra h
      have : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨r, rfl⟩ := this
      exact hndvd ⟨r, by rw [pow_succ]; ring⟩
    have hq_ex : ∃ q2, q = 2 * q2 + 1 := ⟨q / 2, by omega⟩
    obtain ⟨q2, rfl⟩ := hq_ex
    have hpos2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hsub : 2 ^ k * (2 * q2 + 1) - 1 = 2 ^ (k + 1) * q2 + (2 ^ k - 1) := by
      have : 2 ^ k * (2 * q2 + 1) = 2 ^ (k + 1) * q2 + 2 ^ k := by
        rw [mul_add, mul_one, pow_succ]; ring
      omega
    have hlt2k : 2 ^ k - 1 < 2 ^ (k + 1) := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)
      omega
    simp only [PositiveResidue, hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2k]
    omega
  have heq : evalL (k + 1) (shiftWord (m - 1)) = evalL (k + 1) (shiftWord (2 ^ k - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm0,
      Nat.sub_add_cancel (Nat.two_pow_pos k), hres,
      positiveResidue_identity (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) (by omega))]
  have hlt1 : gamma (Alg) z k < gamma (Alg) z (k + 1) :=
    RealizeAbstractTables.strict (Alg) z (Nat.lt_succ_self k)
  have hc := (RealizeAbstractTables.equal (Alg) z (k + 1) hlt1 heq).crit (.inr le_rfl)
  exact hlt.ne' hc

private theorem act_num_gamma_eq_of_a8 (z : Self ho) {a k c r : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hk : 2 ^ k ≤ 256) (hr : r < 8)
    (hc0 : 0 < c) (hdvd : 2 ^ r ∣ c) (hndvd : ¬ 2 ^ (r + 1) ∣ c)
    (hval : tblLookup 256 a8Tbl a (2 ^ k) = c) :
    (Alg).act (num (Alg) z a) (gamma (Alg) z k) = gamma (Alg) z r := by
  have hcr : (Alg).crit (num (Alg) z c) = gamma (Alg) z r :=
    crit_num_eq_gamma_of_a8 z hc0 hdvd hndvd
  have hlt : gamma (Alg) z r < gamma (Alg) z 8 := RealizeAbstractTables.strict (Alg) z hr
  have hag := agree_a8_lt z hlt ha1 ha2 (Nat.two_pow_pos k) hk hval
  have heq : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z (2 ^ k))) =
      (Alg).crit (num (Alg) z c) := hag.crit (.inr hcr.le)
  rw [(Alg).crit_app] at heq
  exact heq.trans hcr

/-- Local congruence for `A_8` products at the inclusive ceiling `γ 7`. -/
private theorem agree_mul_seven (z : Self ho) {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = c) :
    RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 7)
      ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  have hv : value 256 a b = c := (a8_val ha1 ha2 hb1 hb2).trans heq
  rw [← hv]
  have hhigh : gamma (Alg) z 7 < (Alg).crit (num (Alg) z 256) := by
    change gamma (Alg) z 7 < gamma (Alg) z 8
    exact RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide)
  exact RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2

/-- Exact action equality for `A_8` products whenever either side lies strictly below `γ 8`. -/
private theorem act_app_eq_of_a8_lt_gamma_eight (z : Self ho) {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = c) (x : Set.Iio o)
    (hlt : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x < gamma (Alg) z 8 ∨
           (Alg).act (num (Alg) z c) x < gamma (Alg) z 8) :
    (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x = (Alg).act (num (Alg) z c) x := by
  have hv : value 256 a b = c := (a8_val ha1 ha2 hb1 hb2).trans heq
  rcases hlt with h1 | h2
  · have hhigh : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x <
        (Alg).crit (num (Alg) z 256) := h1
    have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
    rw [hv] at hag
    exact hag.act x (.inl le_rfl)
  · have hhigh : (Alg).act (num (Alg) z c) x < (Alg).crit (num (Alg) z 256) := h2
    have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
    rw [hv] at hag
    exact hag.act x (.inr le_rfl)

/-- If `a *_8 b = 256`, then `a(crit b) ≥ γ 8`. -/
private theorem act_crit_ge_gamma_eight_of_a8_top (z : Self ho) {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = 256) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z a) ((Alg).crit (num (Alg) z b)) := by
  by_contra! hlt
  have hhigh : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z b)) <
      (Alg).crit (num (Alg) z 256) := by
    rwa [(Alg).crit_app]
  have hv : value 256 a b = 256 := (a8_val ha1 ha2 hb1 hb2).trans heq
  have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
  rw [hv] at hag
  exact hhigh.ne (hag.crit (.inl le_rfl))

/-- Exact `A_9` identity `1 *_9 8 = 256` yields `z(γ 3) = γ 8` unconditionally. -/
theorem act_z_gamma_three (z : Self ho) :
    (Alg).act z (gamma (Alg) z 3) = gamma (Alg) z 8 := by
  have hv : value 512 1 8 = 256 := by
    rw [a9_val (by omega) (by omega) (by omega) (by omega)]
    decide
  have hhigh : gamma (Alg) z 8 < (Alg).crit (num (Alg) z 512) := by
    change gamma (Alg) z 8 < gamma (Alg) z 9
    exact RealizeAbstractTables.strict (Alg) z (show 8 < 9 by decide)
  have hag := RealizeAbstractTables.table_mul (Alg) z 512 hhigh 1 8
    (by omega) (by omega) (by omega) (by omega)
  rw [hv] at hag
  change (Alg).act (num (Alg) z 1) ((Alg).crit (num (Alg) z 8)) = (Alg).crit (num (Alg) z 256)
  rw [← (Alg).crit_app]
  exact hag.crit (.inr le_rfl)

end LaverTablesA8A9

set_option maxHeartbeats 200000

/-! ## Section 3. Multiple-Fixing, Critical Shifts, and Stage-8 Threshold Laws -/

section StageEightThresholds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem a8_mul16_step_ok :
    allRange 1 15 (fun q => tblLookup 256 a8Tbl (16 * q) 16 == 16 * (q + 1)) = true := by
  decide

private theorem a8_mul16_add_ok :
    allRange 1 15 (fun q =>
      allRange 1 15 (fun r => tblLookup 256 a8Tbl (16 * q) r == 16 * q + r)) = true := by
  decide

private theorem a8_mul64_step_ok :
    allRange 1 3 (fun q => tblLookup 256 a8Tbl (64 * q) 64 == 64 * (q + 1)) = true := by
  decide

private theorem a8_mul64_add32_ok :
    allRange 1 3 (fun q => tblLookup 256 a8Tbl (64 * q) 32 == 64 * q + 32) = true := by
  decide

private theorem a8_mul32_add_ok :
    allRange 1 7 (fun q =>
      (tblLookup 256 a8Tbl (32 * q) 3 == 32 * q + 3) &&
      (tblLookup 256 a8Tbl (32 * q) 12 == 32 * q + 12)) = true := by
  decide

private theorem a8_mul64_add_ok :
    allRange 1 3 (fun q =>
      (tblLookup 256 a8Tbl (64 * q) 2 == 64 * q + 2) &&
      (tblLookup 256 a8Tbl (64 * q) 19 == 64 * q + 19) &&
      (tblLookup 256 a8Tbl (64 * q) 28 == 64 * q + 28) &&
      (tblLookup 256 a8Tbl (64 * q) 18 == 64 * q + 18) &&
      (tblLookup 256 a8Tbl (64 * q) 34 == 64 * q + 34) &&
      (tblLookup 256 a8Tbl (64 * q) 50 == 64 * q + 50)) = true := by
  decide

private theorem a8_mul16_128_top_ok :
    allRange 1 14 (fun q => tblLookup 256 a8Tbl (16 * q) 128 == 256) = true := by
  decide

private theorem a8_mul64_128_top_ok :
    allRange 1 3 (fun q => tblLookup 256 a8Tbl (64 * q) 128 == 256) = true := by
  decide

/-- Every multiple `16 * q` (`1 ≤ q ≤ 16`) fixes every `y < γ 4`. -/
private theorem act_mul16_of_lt_gamma_four (z : Self ho) :
    ∀ q, 1 ≤ q → q ≤ 16 → ∀ y : Set.Iio o, y < gamma (Alg) z 4 →
      (Alg).act (num (Alg) z (16 * q)) y = y := by
  intro q hq1 hq16 y hy
  have hy8 : y < gamma (Alg) z 8 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 8 by decide))
  have h16 : (Alg).act (num (Alg) z 16) y = y := (Alg).crit_fix (num (Alg) z 16) y hy
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact h16
    | succ k =>
      have hk := ih (by omega) (by omega)
      have hstep : tblLookup 256 a8Tbl (16 * (k + 1)) 16 = 16 * (k + 2) := by
        simpa using allRange_spec a8_mul16_step_ok (k + 1) (by omega) (by omega)
      have happ : (Alg).act ((Alg).app (num (Alg) z (16 * (k + 1))) (num (Alg) z 16)) y = y := by
        conv_lhs => rw [← hk]
        rw [(Alg).act_app, h16, hk]
      have hlt : (Alg).act ((Alg).app (num (Alg) z (16 * (k + 1))) (num (Alg) z 16)) y < gamma (Alg) z 8 := by
        rw [happ]; exact hy8
      rw [← act_app_eq_of_a8_lt_gamma_eight z (by omega) (by omega) (by omega) (by omega) hstep y (.inl hlt),
        happ]

/-- Every multiple `8 * k` (`1 ≤ k ≤ 32`) fixes every `y < γ 3`. -/
private theorem act_mul8_of_lt_gamma_three (z : Self ho) :
    ∀ k, 1 ≤ k → k ≤ 32 → ∀ y : Set.Iio o, y < gamma (Alg) z 3 →
      (Alg).act (num (Alg) z (8 * k)) y = y := by
  intro k hk1 hk32 y hy
  have hy4 : y < gamma (Alg) z 4 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 4 by decide))
  have hy8 : y < gamma (Alg) z 8 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 8 by decide))
  have h8 : (Alg).act (num (Alg) z 8) y = y := (Alg).crit_fix (num (Alg) z 8) y hy
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hmul : 8 * (q + q) = 16 * q := by omega
    rw [hmul]
    exact act_mul16_of_lt_gamma_four z q (by omega) (by omega) y hy4
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simpa using h8
    · have hmul : 8 * (2 * q + 1) = 16 * q + 8 := by omega
      rw [hmul]
      have h16q : (Alg).act (num (Alg) z (16 * q)) y = y :=
        act_mul16_of_lt_gamma_four z q (by omega) (by omega) y hy4
      have hstep : tblLookup 256 a8Tbl (16 * q) 8 = 16 * q + 8 := by
        have h1 := allRange_spec a8_mul16_add_ok q (by omega) (by omega)
        simpa using allRange_spec h1 8 (by omega) (by omega)
      have happ : (Alg).act ((Alg).app (num (Alg) z (16 * q)) (num (Alg) z 8)) y = y := by
        conv_lhs => rw [← h16q]
        rw [(Alg).act_app, h8, h16q]
      have hlt : (Alg).act ((Alg).app (num (Alg) z (16 * q)) (num (Alg) z 8)) y < gamma (Alg) z 8 := by
        rw [happ]; exact hy8
      rw [← act_app_eq_of_a8_lt_gamma_eight z (by omega) (by omega) (by omega) (by omega) hstep y (.inl hlt),
        happ]

/-- Every multiple `64 * q` (`1 ≤ q ≤ 4`) fixes every `y < γ 6`. -/
private theorem act_mul64_of_lt_gamma_six (z : Self ho) :
    ∀ q, 1 ≤ q → q ≤ 4 → ∀ y : Set.Iio o, y < gamma (Alg) z 6 →
      (Alg).act (num (Alg) z (64 * q)) y = y := by
  intro q hq1 hq4 y hy
  have hy8 : y < gamma (Alg) z 8 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide))
  have h64 : (Alg).act (num (Alg) z 64) y = y := (Alg).crit_fix (num (Alg) z 64) y hy
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact h64
    | succ k =>
      have hk := ih (by omega) (by omega)
      have hstep : tblLookup 256 a8Tbl (64 * (k + 1)) 64 = 64 * (k + 2) := by
        simpa using allRange_spec a8_mul64_step_ok (k + 1) (by omega) (by omega)
      have happ : (Alg).act ((Alg).app (num (Alg) z (64 * (k + 1))) (num (Alg) z 64)) y = y := by
        conv_lhs => rw [← hk]
        rw [(Alg).act_app, h64, hk]
      have hlt : (Alg).act ((Alg).app (num (Alg) z (64 * (k + 1))) (num (Alg) z 64)) y < gamma (Alg) z 8 := by
        rw [happ]; exact hy8
      rw [← act_app_eq_of_a8_lt_gamma_eight z (by omega) (by omega) (by omega) (by omega) hstep y (.inl hlt),
        happ]

/-- Every multiple `32 * k` (`1 ≤ k ≤ 8`) fixes every `y < γ 5`. -/
private theorem act_mul32_of_lt_gamma_five (z : Self ho) :
    ∀ k, 1 ≤ k → k ≤ 8 → ∀ y : Set.Iio o, y < gamma (Alg) z 5 →
      (Alg).act (num (Alg) z (32 * k)) y = y := by
  intro k hk1 hk8 y hy
  have hy6 : y < gamma (Alg) z 6 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide))
  have hy8 : y < gamma (Alg) z 8 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
  have h32 : (Alg).act (num (Alg) z 32) y = y := (Alg).crit_fix (num (Alg) z 32) y hy
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hmul : 32 * (q + q) = 64 * q := by omega
    rw [hmul]
    exact act_mul64_of_lt_gamma_six z q (by omega) (by omega) y hy6
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simpa using h32
    · have hmul : 32 * (2 * q + 1) = 64 * q + 32 := by omega
      rw [hmul]
      have h64q : (Alg).act (num (Alg) z (64 * q)) y = y :=
        act_mul64_of_lt_gamma_six z q (by omega) (by omega) y hy6
      have hstep : tblLookup 256 a8Tbl (64 * q) 32 = 64 * q + 32 := by
        simpa using allRange_spec a8_mul64_add32_ok q (by omega) (by omega)
      have happ : (Alg).act ((Alg).app (num (Alg) z (64 * q)) (num (Alg) z 32)) y = y := by
        conv_lhs => rw [← h64q]
        rw [(Alg).act_app, h32, h64q]
      have hlt : (Alg).act ((Alg).app (num (Alg) z (64 * q)) (num (Alg) z 32)) y < gamma (Alg) z 8 := by
        rw [happ]; exact hy8
      rw [← act_app_eq_of_a8_lt_gamma_eight z (by omega) (by omega) (by omega) (by omega) hstep y (.inl hlt),
        happ]

private theorem crit_eq_of_fix_and_move {g : Self ho} {c : Set.Iio o}
    (hfix : ∀ y : Set.Iio o, y < c → (Alg).act g y = y)
    (hmove : c < (Alg).act g c) :
    (Alg).crit g = c := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    exact hmove.ne' ((Alg).crit_fix g c hlt)
  · by_contra! hlt
    have hgt : (Alg).crit g < (Alg).act g ((Alg).crit g) := (Alg).crit_lt g
    exact hgt.ne (hfix ((Alg).crit g) hlt).symm

private theorem crit_num_240 (z : Self ho) :
    (Alg).crit (num (Alg) z 240) = gamma (Alg) z 4 := by
  refine crit_eq_of_fix_and_move (fun y hy => act_mul16_of_lt_gamma_four z 15 (by omega) (by omega) y hy) ?_
  have hge := act_crit_ge_gamma_eight_of_a8_top z (a := 240) (b := 16)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  exact (RealizeAbstractTables.strict (Alg) z (show 4 < 8 by decide)).trans_le hge

private theorem crit_num_224 (z : Self ho) :
    (Alg).crit (num (Alg) z 224) = gamma (Alg) z 5 := by
  refine crit_eq_of_fix_and_move (fun y hy => act_mul32_of_lt_gamma_five z 7 (by omega) (by omega) y hy) ?_
  have hge := act_crit_ge_gamma_eight_of_a8_top z (a := 224) (b := 32)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  exact (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide)).trans_le hge

private theorem crit_num_192 (z : Self ho) :
    (Alg).crit (num (Alg) z 192) = gamma (Alg) z 6 := by
  refine crit_eq_of_fix_and_move (fun y hy => act_mul64_of_lt_gamma_six z 3 (by omega) (by omega) y hy) ?_
  have hge := act_crit_ge_gamma_eight_of_a8_top z (a := 192) (b := 64)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  exact (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide)).trans_le hge

private theorem crit_num_48 (z : Self ho) :
    (Alg).crit (num (Alg) z 48) = gamma (Alg) z 4 :=
  crit_num_eq_gamma_of_a8 z (by omega) (by decide) (by decide)

private theorem crit_num_12 (z : Self ho) :
    (Alg).crit (num (Alg) z 12) = gamma (Alg) z 2 :=
  crit_num_eq_gamma_of_a8 z (by omega) (by decide) (by decide)

private theorem act_z_gamma_two (z : Self ho) :
    (Alg).act z (gamma (Alg) z 2) = gamma (Alg) z 4 :=
  act_num_gamma_eq_of_a8 z (a := 1) (k := 2) (c := 240) (r := 4)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem k2_eq_gamma_two (z : Self ho) :
    k2 z = gamma (Alg) z 2 := by
  change (Alg).act z ((Alg).act z ((Alg).crit z)) = gamma (Alg) z 2
  have hc2 : (Alg).crit (num (Alg) z 2) = (Alg).act z ((Alg).crit z) := (Alg).crit_app z z
  have hfix : (Alg).act (num (Alg) z 2) ((Alg).crit z) = (Alg).crit z :=
    (Alg).crit_fix (num (Alg) z 2) ((Alg).crit z) (by rw [hc2]; exact (Alg).crit_lt z)
  have hc4 : gamma (Alg) z 2 = (Alg).act (num (Alg) z 3) ((Alg).crit z) :=
    (Alg).crit_app (num (Alg) z 3) z
  rw [hc4]
  change _ = (Alg).act ((Alg).app (num (Alg) z 2) z) ((Alg).crit z)
  conv_rhs => rw [← hfix]
  rw [(Alg).act_app]
  change _ = (Alg).act ((Alg).app z z) ((Alg).act z ((Alg).crit z))
  rw [(Alg).act_app]

private theorem act_num_three_k1 (z : Self ho) :
    (Alg).act (num (Alg) z 3) ((Alg).act z ((Alg).crit z)) = gamma (Alg) z 3 := by
  have hc2 : (Alg).act z ((Alg).crit z) = gamma (Alg) z 1 := ((Alg).crit_app z z).symm
  rw [hc2]
  exact act_num_gamma_eq_of_a8 z (a := 3) (k := 1) (c := 8) (r := 3)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem bounded_z_below_gamma_four (z : Self ho) :
    ∃ t : Set.Iio o, t < gamma (Alg) z 4 ∧ ∀ y : Set.Iio o, y < gamma (Alg) z 2 → (Alg).act z y ≤ t := by
  have h := bounded_below_crit (num (Alg) z (2 ^ 4))
    (RealizeAbstractTables.strict (Alg) z (show 2 < 4 by decide))
    (fun u => (Alg).act z ⟨u.val, (show u.val < (gamma (Alg) z 2).val from u.prop).trans (gamma (Alg) z 2).prop⟩)
    (fun u => by
      have hlt : (⟨u.val, (show u.val < (gamma (Alg) z 2).val from u.prop).trans (gamma (Alg) z 2).prop⟩ : Set.Iio o) <
          gamma (Alg) z 2 := u.prop
      calc (Alg).act z _ < (Alg).act z (gamma (Alg) z 2) := (Alg).act_strictMono z hlt
        _ = gamma (Alg) z 4 := act_z_gamma_two z)
  obtain ⟨t, ht4, hbound⟩ := h
  exact ⟨t, ht4, fun y hy => hbound ⟨y.val, hy⟩⟩

/-- The strict supremum `tau z := sup_{y < γ 2} z(y) < γ 4`. -/
noncomputable def tau (z : Self ho) : Set.Iio o :=
  WellFounded.min wellFounded_lt
    {t : Set.Iio o | t < gamma (Alg) z 4 ∧ ∀ y : Set.Iio o, y < gamma (Alg) z 2 → (Alg).act z y ≤ t}
    (bounded_z_below_gamma_four z)

theorem tau_lt_gamma_four (z : Self ho) : tau z < gamma (Alg) z 4 :=
  (WellFounded.min_mem wellFounded_lt _ (bounded_z_below_gamma_four z)).1

theorem act_z_le_tau (z : Self ho) {y : Set.Iio o} (hy : y < gamma (Alg) z 2) :
    (Alg).act z y ≤ tau z :=
  (WellFounded.min_mem wellFounded_lt _ (bounded_z_below_gamma_four z)).2 y hy

theorem lt_tau_exists (z : Self ho) {u : Set.Iio o} (hu : u < tau z) :
    ∃ y : Set.Iio o, y < gamma (Alg) z 2 ∧ u < (Alg).act z y := by
  by_contra! hall
  exact (WellFounded.min_le wellFounded_lt
    (s := {t : Set.Iio o | t < gamma (Alg) z 4 ∧ ∀ y : Set.Iio o, y < gamma (Alg) z 2 → (Alg).act z y ≤ t})
    ⟨hu.trans (tau_lt_gamma_four z), hall⟩).not_gt hu

theorem act_z_lt_tau (z : Self ho) {y : Set.Iio o} (hy : y < gamma (Alg) z 2) :
    (Alg).act z y < tau z := by
  have hlim : IsSuccPrelimit (gamma (Alg) z 2).val := gamma_prelimit z 2
  have hsucc : y.val + 1 < (gamma (Alg) z 2).val := by
    have := hlim.succ_lt (show y.val < (gamma (Alg) z 2).val from hy)
    simpa [Order.succ_eq_add_one] using this
  have hy' : (⟨y.val + 1, hsucc.trans (gamma (Alg) z 2).prop⟩ : Set.Iio o) < gamma (Alg) z 2 := hsucc
  have hyy' : y < (⟨y.val + 1, hsucc.trans (gamma (Alg) z 2).prop⟩ : Set.Iio o) :=
    Order.lt_succ y.val
  exact ((Alg).act_strictMono z hyy').trans_le (act_z_le_tau z hy')

private theorem act_num_two_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 2) (gamma (Alg) z 2) = gamma (Alg) z 4 :=
  act_num_gamma_eq_of_a8 z (a := 2) (k := 2) (c := 48) (r := 4)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_four_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) = gamma (Alg) z 3 :=
  act_num_gamma_eq_of_a8 z (a := 4) (k := 2) (c := 8) (r := 3)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_eight_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 8) (gamma (Alg) z 3) = gamma (Alg) z 4 :=
  act_num_gamma_eq_of_a8 z (a := 8) (k := 3) (c := 240) (r := 4)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_four_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 3) = gamma (Alg) z 4 :=
  act_num_gamma_eq_of_a8 z (a := 4) (k := 3) (c := 240) (r := 4)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_three_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 3) = gamma (Alg) z 5 :=
  act_num_gamma_eq_of_a8 z (a := 3) (k := 3) (c := 224) (r := 5)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_two_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 2) (gamma (Alg) z 3) = gamma (Alg) z 6 :=
  act_num_gamma_eq_of_a8 z (a := 2) (k := 3) (c := 192) (r := 6)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_fifteen_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z 2) = gamma (Alg) z 6 :=
  act_num_gamma_eq_of_a8 z (a := 15) (k := 2) (c := 64) (r := 6)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

theorem act_num_fifteen_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z 3) = gamma (Alg) z 7 :=
  act_num_gamma_eq_of_a8 z (a := 15) (k := 3) (c := 128) (r := 7)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_sixteen_gamma_four (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 4) = gamma (Alg) z 5 :=
  act_num_gamma_eq_of_a8 z (a := 16) (k := 4) (c := 32) (r := 5)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_sixteen_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 5) = gamma (Alg) z 6 :=
  act_num_gamma_eq_of_a8 z (a := 16) (k := 5) (c := 192) (r := 6)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_thirtytwo_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 32) (gamma (Alg) z 5) = gamma (Alg) z 6 := by
  have h16 := act_num_sixteen_gamma_four z
  have h16_5 := act_num_sixteen_gamma_five z
  have hlt : (Alg).act ((Alg).app (num (Alg) z 16) (num (Alg) z 16)) (gamma (Alg) z 5) < gamma (Alg) z 8 := by
    rw [← h16, (Alg).act_app, h16, h16_5]
    exact RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide)
  have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 16) (b := 16) (c := 32)
    (by omega) (by omega) (by omega) (by omega) (by decide) (gamma (Alg) z 5) (.inl hlt)
  rw [← heq, ← h16, (Alg).act_app, h16, h16_5]

private theorem act_num_forty_eight_gamma_four (z : Self ho) :
    (Alg).act (num (Alg) z 48) (gamma (Alg) z 4) = gamma (Alg) z 6 :=
  act_num_gamma_eq_of_a8 z (a := 48) (k := 4) (c := 64) (r := 6)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_sixty_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 60) (gamma (Alg) z 2) = gamma (Alg) z 6 :=
  act_num_gamma_eq_of_a8 z (a := 60) (k := 2) (c := 64) (r := 6)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem act_num_sixtyfour_gamma_six (z : Self ho) :
    (Alg).act (num (Alg) z 64) (gamma (Alg) z 6) = gamma (Alg) z 7 :=
  act_num_gamma_eq_of_a8 z (a := 64) (k := 6) (c := 128) (r := 7)
    (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)

private theorem mu16_lt_gamma_six (z : Self ho) : mu16 z < gamma (Alg) z 6 := by
  have hk2 : k2 (num (Alg) z 16) = gamma (Alg) z 6 := by
    change (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) (gamma (Alg) z 4)) = gamma (Alg) z 6
    rw [act_num_sixteen_gamma_four z, act_num_sixteen_gamma_five z]
  rw [← hk2]
  exact mu_lt_k2 (num (Alg) z 16)

private theorem act_num_three_mu4_eq_mu16 (z : Self ho) :
    (Alg).act (num (Alg) z 3) (mu4 z) = mu16 z := by
  have h15lt : (Alg).act (num (Alg) z 15) (mu z) < gamma (Alg) z 8 := by
    rw [act_num_fifteen_mu z]
    exact (mu16_lt_gamma_six z).trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide))
  have h12fix : (Alg).act (num (Alg) z 12) (mu z) = mu z := by
    refine (Alg).crit_fix (num (Alg) z 12) (mu z) ?_
    rw [crit_num_12 z, ← k2_eq_gamma_two z]
    exact mu_lt_k2 z
  have h15eq : (Alg).act (num (Alg) z 15) (mu z) = (Alg).act (num (Alg) z 12) (mu4 z) := by
    have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 12) (b := 3) (c := 15)
      (by omega) (by omega) (by omega) (by omega) (by decide) (mu z) (.inr h15lt)
    rw [← heq]
    conv_lhs => rw [← h12fix]
    rw [(Alg).act_app, act_num_three_mu z]
  have h12lt : (Alg).act (num (Alg) z 12) (mu4 z) < gamma (Alg) z 8 := by
    rw [← h15eq]; exact h15lt
  have h12eq : (Alg).act (num (Alg) z 12) (mu4 z) =
      (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) (mu4 z) :=
    (act_app_eq_of_a8_lt_gamma_eight z (a := 3) (b := 3) (c := 12)
      (by omega) (by omega) (by omega) (by omega) (by decide) (mu4 z) (.inr h12lt)).symm
  have h3eq : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) (mu4 z) =
      (Alg).act (num (Alg) z 3) (mu4 z) :=
    (self_app_eq_iff_mem_range (num (Alg) z 3) (mu4 z)).mpr ⟨mu z, act_num_three_mu z⟩
  rw [← act_num_fifteen_mu z, h15eq, h12eq, h3eq]

private theorem mu16_lt_act_num_two_sigma (z : Self ho) :
    mu16 z < (Alg).act (num (Alg) z 2) (sigma z) := by
  rw [← act_num_three_mu4_eq_mu16 z]
  exact act_num_three_lt_act_num_two_sigma z (mu4_lt_mu3 z)

private theorem gamma_three_lt_mu4 (z : Self ho) : gamma (Alg) z 3 < mu4 z := by
  have hk1 : k1 (num (Alg) z 4) = gamma (Alg) z 3 := by
    change (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) = gamma (Alg) z 3
    exact act_num_four_gamma_two z
  rw [← hk1]
  exact k1_lt_mu (num (Alg) z 4)

/-- Unconditional stage-7/8 jump of `z`: `γ 7 < z(sigma z)`. -/
theorem gamma_seven_lt_act_z_sigma (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act z (sigma z) := by
  have hle : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 2) (mu4 z) := by
    by_contra! hlt
    have hlt8 : (Alg).act (num (Alg) z 2) (mu4 z) < gamma (Alg) z 8 :=
      hlt.trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide))
    have happ : (Alg).act ((Alg).app (num (Alg) z 2) (num (Alg) z 3)) (mu3 z) =
        (Alg).act (num (Alg) z 2) (mu4 z) := by
      rw [← act_num_two_mu z, (Alg).act_app, act_num_three_mu z]
    have h15eq := act_app_eq_of_a8_lt_gamma_eight z (a := 2) (b := 3) (c := 15)
      (by omega) (by omega) (by omega) (by omega) (by decide) (mu3 z) (.inl (by rwa [happ]))
    rw [happ] at h15eq
    have hlt15 : (Alg).act (num (Alg) z 15) (mu3 z) < gamma (Alg) z 7 := by
      rw [← h15eq]; exact hlt
    have hgt15 : gamma (Alg) z 7 < (Alg).act (num (Alg) z 15) (mu3 z) := by
      rw [← act_num_fifteen_gamma_three z]
      exact (Alg).act_strictMono (num (Alg) z 15) ((gamma_three_lt_mu4 z).trans (mu4_lt_mu3 z))
    exact hlt15.not_gt hgt15
  have h2mu4_lt_2mu3 : (Alg).act (num (Alg) z 2) (mu4 z) < (Alg).act (num (Alg) z 2) (mu3 z) :=
    (Alg).act_strictMono (num (Alg) z 2) (mu4_lt_mu3 z)
  have h2mu3_lt_zsig : (Alg).act (num (Alg) z 2) (mu3 z) < (Alg).act z (sigma z) :=
    act_num_two_lt_act_z_sigma z (mu3_lt_act_z_mu z)
  exact hle.trans_lt (h2mu4_lt_2mu3.trans h2mu3_lt_zsig)

/-- No point of `[sigma z, γ 3)` lies in `range (num z 3)`. -/
theorem not_mem_range_num_three_of_ge_sigma (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    x ∉ Set.range ((Alg).act (num (Alg) z 3)) := by
  rintro ⟨u, hu⟩
  have hu_lt : u < (Alg).act z ((Alg).crit z) := by
    by_contra! hge
    have h1 : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) u := by
      rw [← act_num_three_k1 z]
      exact ((Alg).act_strictMono (num (Alg) z 3)).monotone hge
    rw [hu] at h1
    exact hhi.not_ge h1
  have h2fix : (Alg).act (num (Alg) z 2) u = u := by
    refine (Alg).crit_fix (num (Alg) z 2) u ?_
    change u < (Alg).crit ((Alg).app z z)
    rwa [(Alg).crit_app]
  have h3u : (Alg).act (num (Alg) z 3) u = (Alg).act z ((Alg).act z u) := by
    change (Alg).act ((Alg).app (num (Alg) z 2) z) u = _
    conv_lhs => rw [← h2fix]
    rw [(Alg).act_app]
    exact (self_app_eq_iff_mem_range z ((Alg).act z u)).mpr ⟨u, rfl⟩
  have hlt_sig : x < sigma z := by
    rw [← hu, h3u]
    exact act_z_lt_sigma z (act_z_lt_mu z hu_lt)
  exact hlt_sig.not_ge hlo

/-- Strict separation `12(x) < 3(x)` throughout `[sigma z, γ 3)`. -/
theorem act_num_twelve_lt_act_num_three (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x := by
  have h3lt : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 3) hhi
  have h3lt8 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 8 :=
    h3lt.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
  have hlt : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x <
      (Alg).act (num (Alg) z 3) x :=
    (self_app_lt_iff_not_mem_range (num (Alg) z 3) x).mpr
      (not_mem_range_num_three_of_ge_sigma z hlo hhi)
  have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 3) (b := 3) (c := 12)
    (by omega) (by omega) (by omega) (by omega) (by decide) x (.inl (hlt.trans h3lt8))
  rwa [← heq]

/-- **Stage-8 Crown-Jewel Supremum Bound 1**: `16(w) < 15(tau z)` for every `w < γ 6`. -/
theorem act_num_sixteen_lt_act_num_fifteen_tau (z : Self ho) {w : Set.Iio o}
    (hw : w < gamma (Alg) z 6) :
    (Alg).act (num (Alg) z 16) w < (Alg).act (num (Alg) z 15) (tau z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup (num (Alg) z 15) z (b := gamma (Alg) z 2) (s := tau z)
    (fun y hy => act_z_lt_tau z hy)
    (fun u hu => lt_tau_exists z hu)
  rw [act_num_fifteen_gamma_two z] at hup
  exact hup w hw

/-- **Stage-8 Crown-Jewel Supremum Bound 2**: `15(tau z) < 2(mu3 z)`. -/
theorem act_num_fifteen_tau_lt_act_num_two_mu3 (z : Self ho) :
    (Alg).act (num (Alg) z 15) (tau z) < (Alg).act (num (Alg) z 2) (mu3 z) := by
  have hk1_3 : (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) = gamma (Alg) z 2 := by
    have hc2 : (Alg).crit (num (Alg) z 2) = k1 z := (Alg).crit_app z z
    have hc3 : (Alg).crit (num (Alg) z 3) = k0 z := by
      change (Alg).crit ((Alg).app (num (Alg) z 2) z) = k0 z
      rw [(Alg).crit_app]
      exact (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
    rw [hc3]
    change (Alg).act ((Alg).app (num (Alg) z 2) z) (k0 z) = gamma (Alg) z 2
    have hfix : (Alg).act (num (Alg) z 2) (k0 z) = k0 z :=
      (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
    conv_lhs => rw [← hfix]
    rw [(Alg).act_app]
    change (Alg).act ((Alg).app z z) ((Alg).act z (k0 z)) = gamma (Alg) z 2
    rw [(Alg).act_app, ← k2_eq_gamma_two z]
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup (num (Alg) z 2) (num (Alg) z 3)
    (b := gamma (Alg) z 2) (s := mu3 z)
    (fun y hy => act_z_lt_mu (num (Alg) z 3)
      (show y < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) from by rwa [hk1_3]))
    (fun u hu => by
      obtain ⟨y, hy, huy⟩ := lt_mu_exists (num (Alg) z 3) hu
      have hy' : y < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) := hy
      rw [hk1_3] at hy'
      exact ⟨y, hy', huy⟩)
  rw [act_num_two_gamma_two z] at hup
  have hlt := hup (tau z) (tau_lt_gamma_four z)
  have h2mu3_lt8 : (Alg).act (num (Alg) z 2) (mu3 z) < gamma (Alg) z 8 := by
    have h1 := act_num_two_lt_act_z_sigma z (mu3_lt_act_z_mu z)
    have h2 : (Alg).act z (sigma z) < gamma (Alg) z 8 := by
      rw [← act_z_gamma_three z]
      exact (Alg).act_strictMono z (sigma_lt_gamma_three z)
    exact h1.trans h2
  have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 2) (b := 3) (c := 15)
    (by omega) (by omega) (by omega) (by omega) (by decide) (tau z) (.inl (hlt.trans h2mu3_lt8))
  rwa [← heq]

/-- **Stage-8 Crown-Jewel Separation**: `18(x) < z(sigma z)` for every `x < γ 3`. -/
theorem act_num_eighteen_lt_act_z_sigma (z : Self ho) {x : Set.Iio o}
    (hhi : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 18) x < (Alg).act z (sigma z) := by
  have hx4 : x < gamma (Alg) z 4 := hhi.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 4 by decide))
  have h2x_lt6 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 6 := by
    rw [← act_num_two_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 2) hhi
  have h16_2x_lt : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 2) x) < (Alg).act z (sigma z) :=
    (act_num_sixteen_lt_act_num_fifteen_tau z h2x_lt6).trans
      ((act_num_fifteen_tau_lt_act_num_two_mu3 z).trans
        (act_num_two_lt_act_z_sigma z (mu3_lt_act_z_mu z)))
  have hzsig_lt8 : (Alg).act z (sigma z) < gamma (Alg) z 8 := by
    rw [← act_z_gamma_three z]
    exact (Alg).act_strictMono z (sigma_lt_gamma_three z)
  have h16x : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix (num (Alg) z 16) x hx4
  have happ : (Alg).act ((Alg).app (num (Alg) z 16) (num (Alg) z 2)) x =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 2) x) := by
    conv_lhs => rw [← h16x]
    rw [(Alg).act_app]
  have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 16) (b := 2) (c := 18)
    (by omega) (by omega) (by omega) (by omega) (by decide) x (.inl (by rw [happ]; exact h16_2x_lt.trans hzsig_lt8))
  rw [← heq, happ]
  exact h16_2x_lt

end StageEightThresholds

/-! ## Section 4. Master Reduction on `[σ, γ 3)` and Unconditional Stage-8 `R6` Rigidity -/

section R6BandEight

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

/-- Canonical 17-rank, 89-live-letter stage-8 rank map on `[σ, γ 3)` (`R6`). -/
def rk8_R6 (a : Letters 8) : Option ℕ :=
  let m := a.val + 1
  if m % 8 == 0 then some 0
  else if m % 16 == 4 then some 1
  else if m % 32 == 12 then some 2
  else if m % 32 == 3 then some 3
  else if m % 64 == 28 then some 4
  else if m % 64 == 19 then some 5
  else if m % 64 == 2 then some 6
  else if m == 60 || m == 188 then some 7
  else if m == 51 || m == 179 then some 8
  else if m == 15 || m == 143 then some 9
  else if m == 124 then some 10
  else if m == 115 then some 11
  else if m == 79 then some 12
  else if m == 50 then some 13
  else if m == 34 then some 14
  else if m == 18 then some 15
  else if m == 1 then some 16
  else none

private def isR6Special8 (m : ℕ) : Bool :=
  (m % 8 == 0) || (m % 16 == 4) || (m % 32 == 12) || (m % 32 == 3) ||
  (m % 64 == 28) || (m % 64 == 19) || (m % 64 == 2) ||
  (m == 60) || (m == 188) || (m == 51) || (m == 179) || (m == 15) || (m == 143) ||
  (m == 124) || (m == 115) || (m == 79) || (m == 50) || (m == 34) || (m == 18) || (m == 1) ||
  ((m % 16 == 1) && decide (m ≤ 225)) ||
  (((m % 64 == 18) || (m % 64 == 34) || (m % 64 == 50)) && decide (64 ≤ m ∧ m ≤ 226))

private theorem a8_dead4_of_not_special :
    allRange 1 256 (fun m => isR6Special8 m || (tblLookup 256 a8Tbl m 4 == 256)) = true := by
  decide

private theorem sig_eq_sigOfRank_eight (z : Self ho) (K : ℕ) (x : Set.Iio o) (v : ℕ → Set.Iio o)
    (rk : Letters 8 → Option ℕ)
    (hv_mono : ∀ i j, i < j → j < K → v i < v j)
    (hv_lt : ∀ i, i < K → v i < gamma (Alg) z 8)
    (hmatch : ∀ a : Letters 8, match rk a with
      | none => gamma (Alg) z 8 ≤ output z 8 a x
      | some r => r < K ∧ output z 8 a x = v r) :
    sig z 8 x = sigOfRank 8 rk := by
  have hv_lt_iff : ∀ i j, i < K → j < K → (v i < v j ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact (lt_irrefl _ h).elim
      · exact ((hv_mono j i hji hi).trans h |> lt_irrefl _).elim
    · intro hij; exact hv_mono i j hij hj
  ext a b
  · simp only [sig, sigOfRank]
    have ha := hmatch a
    cases hr : rk a with
    | none => rw [hr] at ha; simp [ha.not_gt]
    | some r => rw [hr] at ha; simp [ha.2, hv_lt r ha.1]
  · simp only [sig, sigOfRank]
    have ha := hmatch a; have hb := hmatch b
    cases hra : rk a with
    | none => rw [hra] at ha; simp [ha.not_gt]
    | some r1 =>
      rw [hra] at ha
      cases hrb : rk b with
      | none => rw [hrb] at hb; simp [hb.not_gt]
      | some r2 =>
        rw [hrb] at hb
        simp only [ha.2, hb.2, hv_lt r1 ha.1, hv_lt r2 hb.1, and_true]
        by_cases hlt : r1 < r2
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).mpr hlt]
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).not.mpr hlt]

/-- Master reduction on `x < γ 4`: for `1 ≤ a ≤ 256`, `1 ≤ b ≤ 256`, `1 ≤ c ≤ 256`,
    if `a *_8 b = c` and `a(x) = x`, then `c(x) = a(b(x))` whenever either side is `< γ 8`. -/
private theorem act_eq_of_a8_fix (z : Self ho) {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = c) {x : Set.Iio o}
    (hfix : (Alg).act (num (Alg) z a) x = x)
    (hlt : (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) < gamma (Alg) z 8 ∨
           (Alg).act (num (Alg) z c) x < gamma (Alg) z 8) :
    (Alg).act (num (Alg) z c) x = (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
  have happ : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    rw [(Alg).act_app]
  rw [← happ]
  exact (act_app_eq_of_a8_lt_gamma_eight z ha1 ha2 hb1 hb2 heq x (by rwa [happ])).symm

private theorem act_ge_gamma_eight_of_a8_fix (z : Self ho) {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = c) {x : Set.Iio o}
    (hfix : (Alg).act (num (Alg) z a) x = x)
    (hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x)) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z c) x := by
  by_contra! hlt
  have h1 := act_eq_of_a8_fix z ha1 ha2 hb1 hb2 heq hfix (.inr hlt)
  rw [h1] at hlt
  exact hge.not_gt hlt

set_option maxHeartbeats 800000 in
/-- **Unconditional Stage-8 Signature Collapse on `[σ, γ 3)` (`R6`)**:
    every point `x ∈ [sigma z, γ 3)` has the exact canonical stage-8 signature `sigOfRank 8 rk8_R6`. -/
theorem sig_eight_eq_rk8_R6 (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    sig z 8 x = sigOfRank 8 rk8_R6 := by
  have hg2_lt_x : gamma (Alg) z 2 < x := by
    rw [← k2_eq_gamma_two z]
    exact (k2_lt_sigma z).trans_le hlo
  have hx4 : x < gamma (Alg) z 4 := hhi.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 4 by decide))
  have hx5 : x < gamma (Alg) z 5 := hhi.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 5 by decide))
  have hx6 : x < gamma (Alg) z 6 := hhi.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 6 by decide))
  have hx7 : x < gamma (Alg) z 7 := hhi.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 7 by decide))
  have hx8 : x < gamma (Alg) z 8 := hhi.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 8 by decide))
  -- Key live values v 0 .. v 16
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 4) x
    | 2 => (Alg).act (num (Alg) z 12) x
    | 3 => (Alg).act (num (Alg) z 3) x
    | 4 => (Alg).act (num (Alg) z 28) x
    | 5 => (Alg).act (num (Alg) z 19) x
    | 6 => (Alg).act (num (Alg) z 2) x
    | 7 => (Alg).act (num (Alg) z 60) x
    | 8 => (Alg).act (num (Alg) z 51) x
    | 9 => (Alg).act (num (Alg) z 15) x
    | 10 => (Alg).act (num (Alg) z 124) x
    | 11 => (Alg).act (num (Alg) z 115) x
    | 12 => (Alg).act (num (Alg) z 79) x
    | 13 => (Alg).act (num (Alg) z 50) x
    | 14 => (Alg).act (num (Alg) z 34) x
    | 15 => (Alg).act (num (Alg) z 18) x
    | _ => (Alg).act z x
  -- Establish the strict 17-step chain v 0 < v 1 < ... < v 16 < γ 8
  have h4_gt_g3 : gamma (Alg) z 3 < (Alg).act (num (Alg) z 4) x := by
    rw [← act_num_four_gamma_two z]
    exact (Alg).act_strictMono (num (Alg) z 4) hg2_lt_x
  have h4_lt_mu4 : (Alg).act (num (Alg) z 4) x < mu4 z := by
    have hk1 : x < (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) := by
      change x < (Alg).act (num (Alg) z 4) (gamma (Alg) z 2)
      rwa [act_num_four_gamma_two z]
    exact act_z_lt_mu (num (Alg) z 4) hk1
  have h4_lt_g4 : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 4 := by
    rw [← act_num_four_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 4) hhi
  have h3_lt_g5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 3) hhi
  have h12_lt_3 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x :=
    act_num_twelve_lt_act_num_three z hlo hhi
  have h12_lt_g5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := h12_lt_3.trans h3_lt_g5
  have h12_eq_8_4 : (Alg).act (num (Alg) z 12) x =
      (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) x) :=
    act_eq_of_a8_fix z (a := 8) (b := 4) (c := 12) (by omega) (by omega) (by omega) (by omega)
      (by decide) ((Alg).crit_fix (num (Alg) z 8) x hhi)
      (.inr (h12_lt_g5.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))))
  have h12_gt_g4 : gamma (Alg) z 4 < (Alg).act (num (Alg) z 12) x := by
    rw [h12_eq_8_4, ← act_num_eight_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 8) h4_gt_g3
  have h16_12_lt_g6 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x) < gamma (Alg) z 6 := by
    rw [← act_num_sixteen_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 16) h12_lt_g5
  have h16_3_lt_g6 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x) < gamma (Alg) z 6 := by
    rw [← act_num_sixteen_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 16) h3_lt_g5
  have h28_eq : (Alg).act (num (Alg) z 28) x =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x) :=
    act_eq_of_a8_fix z (a := 16) (b := 12) (c := 28) (by omega) (by omega) (by omega) (by omega)
      (by decide) ((Alg).crit_fix (num (Alg) z 16) x hx4)
      (.inl (h16_12_lt_g6.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide))))
  have h19_eq : (Alg).act (num (Alg) z 19) x =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x) :=
    act_eq_of_a8_fix z (a := 16) (b := 3) (c := 19) (by omega) (by omega) (by omega) (by omega)
      (by decide) ((Alg).crit_fix (num (Alg) z 16) x hx4)
      (.inl (h16_3_lt_g6.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide))))
  have h28_gt_g5 : gamma (Alg) z 5 < (Alg).act (num (Alg) z 28) x := by
    rw [h28_eq, ← act_num_sixteen_gamma_four z]
    exact (Alg).act_strictMono (num (Alg) z 16) h12_gt_g4
  have h28_lt_19 : (Alg).act (num (Alg) z 28) x < (Alg).act (num (Alg) z 19) x := by
    rw [h28_eq, h19_eq]
    exact (Alg).act_strictMono (num (Alg) z 16) h12_lt_3
  have h19_lt_mu16 : (Alg).act (num (Alg) z 19) x < mu16 z := by
    rw [h19_eq]
    have hk1 : (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) := by
      change (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 16) (gamma (Alg) z 4)
      rwa [act_num_sixteen_gamma_four z]
    exact act_z_lt_mu (num (Alg) z 16) hk1
  have h28_lt_g6 : (Alg).act (num (Alg) z 28) x < gamma (Alg) z 6 := by rw [h28_eq]; exact h16_12_lt_g6
  have h19_lt_g6 : (Alg).act (num (Alg) z 19) x < gamma (Alg) z 6 := by rw [h19_eq]; exact h16_3_lt_g6
  have hmu16_lt_2x : mu16 z < (Alg).act (num (Alg) z 2) x :=
    (mu16_lt_act_num_two_sigma z).trans_le (((Alg).act_strictMono (num (Alg) z 2)).monotone hlo)
  have h2x_lt_g6 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 6 := by
    rw [← act_num_two_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 2) hhi
  have h15_lt_g7 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 7 := by
    rw [← act_num_fifteen_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 15) hhi
  have h16_19_lt_15 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 19) x) <
      (Alg).act (num (Alg) z 15) x :=
    (act_num_sixteen_lt_act_num_fifteen_sigma z h19_lt_mu16).trans_le
      (((Alg).act_strictMono (num (Alg) z 15)).monotone hlo)
  have h16_28_lt_16_19 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 28) x) <
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 19) x) :=
    (Alg).act_strictMono (num (Alg) z 16) h28_lt_19
  -- Show 60(x) = 16(28(x)) and 51(x) = 16(19(x)) via 48 *_8 12 = 60, 48 *_8 3 = 51, 32 *_8 16 = 48
  have h48_eq_16_16 : ∀ y : Set.Iio o, y < gamma (Alg) z 5 →
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) y) < gamma (Alg) z 8 →
      (Alg).act (num (Alg) z 48) y = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) y) := by
    intro y hy5 hlt8
    have h32y : (Alg).act (num (Alg) z 32) y = y := (Alg).crit_fix (num (Alg) z 32) y hy5
    have h16y_eq : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 16) y) =
        (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) y) := by
      have happ : (Alg).act ((Alg).app (num (Alg) z 16) (num (Alg) z 16)) ((Alg).act (num (Alg) z 16) y) =
          (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) y) :=
        (Alg).act_app (num (Alg) z 16) (num (Alg) z 16) y
      rw [← happ]
      exact (act_app_eq_of_a8_lt_gamma_eight z (a := 16) (b := 16) (c := 32)
        (by omega) (by omega) (by omega) (by omega) (by decide) ((Alg).act (num (Alg) z 16) y)
        (.inl (by rwa [happ]))).symm
    have h48_32 := act_eq_of_a8_fix z (a := 32) (b := 16) (c := 48)
      (by omega) (by omega) (by omega) (by omega) (by decide) h32y
      (.inl (by rwa [h16y_eq]))
    rw [h48_32, h16y_eq]
  have h48x : (Alg).act (num (Alg) z 48) x = x :=
    act_mul16_of_lt_gamma_four z 3 (by omega) (by omega) x hx4
  have h60_eq : (Alg).act (num (Alg) z 60) x =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 28) x) := by
    have hlt8 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x)) <
        gamma (Alg) z 8 := by
      rw [← h28_eq]
      exact (h16_28_lt_16_19.trans (h16_19_lt_15.trans h15_lt_g7)).trans
        (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide))
    have h48 := h48_eq_16_16 ((Alg).act (num (Alg) z 12) x) h12_lt_g5 hlt8
    rw [← h28_eq] at h48 hlt8
    have h60 := act_eq_of_a8_fix z (a := 48) (b := 12) (c := 60)
      (by omega) (by omega) (by omega) (by omega) (by decide) h48x (.inl (by rwa [h48]))
    rw [h60, h48]
  have h51_eq : (Alg).act (num (Alg) z 51) x =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 19) x) := by
    have hlt8 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x)) <
        gamma (Alg) z 8 := by
      rw [← h19_eq]
      exact (h16_19_lt_15.trans h15_lt_g7).trans
        (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide))
    have h48 := h48_eq_16_16 ((Alg).act (num (Alg) z 3) x) h3_lt_g5 hlt8
    rw [← h19_eq] at h48 hlt8
    have h51 := act_eq_of_a8_fix z (a := 48) (b := 3) (c := 51)
      (by omega) (by omega) (by omega) (by omega) (by decide) h48x (.inl (by rwa [h48]))
    rw [h51, h48]
  have h60_gt_g6 : gamma (Alg) z 6 < (Alg).act (num (Alg) z 60) x := by
    rw [← act_num_sixty_gamma_two z]
    exact (Alg).act_strictMono (num (Alg) z 60) hg2_lt_x
  have h60_lt_51 : (Alg).act (num (Alg) z 60) x < (Alg).act (num (Alg) z 51) x := by
    rw [h60_eq, h51_eq]; exact h16_28_lt_16_19
  have h51_lt_15 : (Alg).act (num (Alg) z 51) x < (Alg).act (num (Alg) z 15) x := by
    rw [h51_eq]; exact h16_19_lt_15
  have h60_lt_g7 : (Alg).act (num (Alg) z 60) x < gamma (Alg) z 7 :=
    h60_lt_51.trans (h51_lt_15.trans h15_lt_g7)
  have h51_lt_g7 : (Alg).act (num (Alg) z 51) x < gamma (Alg) z 7 := h51_lt_15.trans h15_lt_g7
  -- Stage-8 top chain: 15(x) < γ 7 < 124(x) < 115(x) < 79(x) < 50(x) < 34(x) < 18(x) < z(x) < γ 8
  have hz_lt_g8 : (Alg).act z x < gamma (Alg) z 8 := by
    rw [← act_z_gamma_three z]
    exact (Alg).act_strictMono z hhi
  have h18_lt_z : (Alg).act (num (Alg) z 18) x < (Alg).act z x :=
    (act_num_eighteen_lt_act_z_sigma z hhi).trans_le (((Alg).act_strictMono z).monotone hlo)
  have h18_lt_g8 : (Alg).act (num (Alg) z 18) x < gamma (Alg) z 8 := h18_lt_z.trans hz_lt_g8
  have h18_eq : (Alg).act (num (Alg) z 18) x =
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 2) x) :=
    act_eq_of_a8_fix z (a := 16) (b := 2) (c := 18) (by omega) (by omega) (by omega) (by omega)
      (by decide) ((Alg).crit_fix (num (Alg) z 16) x hx4) (.inr h18_lt_g8)
  -- 34(x) < 18(x): 2(x) ∉ range (num 16) since mu16 z < 2(x) < γ 6 = k2 (num 16)
  have h2x_not_range16 : (Alg).act (num (Alg) z 2) x ∉ Set.range ((Alg).act (num (Alg) z 16)) := by
    rintro ⟨u, hu⟩
    by_cases h : u < k1 (num (Alg) z 16)
    · exact ((act_z_lt_mu (num (Alg) z 16) h).trans hmu16_lt_2x).ne hu
    · push Not at h
      have hge : gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 16) u := by
        have hk2 : k2 (num (Alg) z 16) = gamma (Alg) z 6 := by
          change (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) (gamma (Alg) z 4)) = gamma (Alg) z 6
          rw [act_num_sixteen_gamma_four z, act_num_sixteen_gamma_five z]
        rw [← hk2]
        exact ((Alg).act_strictMono (num (Alg) z 16)).monotone h
      rw [hu] at hge
      exact h2x_lt_g6.not_ge hge
  have h32_2x_lt_18 : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 2) x) <
      (Alg).act (num (Alg) z 18) x := by
    have hlt : (Alg).act ((Alg).app (num (Alg) z 16) (num (Alg) z 16)) ((Alg).act (num (Alg) z 2) x) <
        (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 2) x) :=
      (self_app_lt_iff_not_mem_range (num (Alg) z 16) ((Alg).act (num (Alg) z 2) x)).mpr h2x_not_range16
    rw [← h18_eq] at hlt
    have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 16) (b := 16) (c := 32)
      (by omega) (by omega) (by omega) (by omega) (by decide) ((Alg).act (num (Alg) z 2) x)
      (.inl (hlt.trans h18_lt_g8))
    rwa [← heq]
  have h34_eq : (Alg).act (num (Alg) z 34) x =
      (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 2) x) :=
    act_eq_of_a8_fix z (a := 32) (b := 2) (c := 34) (by omega) (by omega) (by omega) (by omega)
      (by decide) ((Alg).crit_fix (num (Alg) z 32) x hx5) (.inl (h32_2x_lt_18.trans h18_lt_g8))
  have h34_lt_18 : (Alg).act (num (Alg) z 34) x < (Alg).act (num (Alg) z 18) x := by
    rw [h34_eq]; exact h32_2x_lt_18
  have h34_lt_g8 : (Alg).act (num (Alg) z 34) x < gamma (Alg) z 8 := h34_lt_18.trans h18_lt_g8
  -- 50(x) < 34(x): via h3 := app (num 32) (num 16), k1 h3 = γ 6, mu h3 = 32(mu16 z) < 32(2(x)) = 34(x)
  have h48_2x_lt_34 : (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z 2) x) <
      (Alg).act (num (Alg) z 34) x := by
    let h3 := (Alg).app (num (Alg) z 32) (num (Alg) z 16)
    have hcrit3 : (Alg).crit h3 = gamma (Alg) z 4 := by
      rw [(Alg).crit_app]
      have h16 : (Alg).crit (num (Alg) z 16) = gamma (Alg) z 4 :=
        crit_num_eq_gamma_of_a8 z (by omega) (by decide) (by decide)
      have h32 : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 :=
        crit_num_eq_gamma_of_a8 z (by omega) (by decide) (by decide)
      rw [h16]
      exact (Alg).crit_fix (num (Alg) z 32) (gamma (Alg) z 4)
        (by rw [h32]; exact RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide))
    have hk1_3 : k1 h3 = gamma (Alg) z 6 := by
      change (Alg).act h3 ((Alg).crit h3) = gamma (Alg) z 6
      rw [hcrit3]
      have h32 : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 :=
        crit_num_eq_gamma_of_a8 z (by omega) (by decide) (by decide)
      have hfix : (Alg).act (num (Alg) z 32) (gamma (Alg) z 4) = gamma (Alg) z 4 :=
        (Alg).crit_fix (num (Alg) z 32) (gamma (Alg) z 4)
          (by rw [h32]; exact RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide))
      change (Alg).act ((Alg).app (num (Alg) z 32) (num (Alg) z 16)) (gamma (Alg) z 4) = gamma (Alg) z 6
      conv_lhs => rw [← hfix]
      rw [(Alg).act_app, act_num_sixteen_gamma_four z, act_num_thirtytwo_gamma_five z]
    have hlt_mu : (Alg).act h3 ((Alg).act (num (Alg) z 2) x) < mu h3 :=
      act_z_lt_mu h3 (show (Alg).act (num (Alg) z 2) x < k1 h3 from by rw [hk1_3]; exact h2x_lt_g6)
    have hmu_eq : mu h3 = (Alg).act (num (Alg) z 32) (mu16 z) :=
      (act_mu_eq_mu_app (num (Alg) z 32) (num (Alg) z 16)).symm
    have hlt_34 : (Alg).act h3 ((Alg).act (num (Alg) z 2) x) < (Alg).act (num (Alg) z 34) x := by
      rw [hmu_eq] at hlt_mu
      rw [h34_eq]
      exact hlt_mu.trans ((Alg).act_strictMono (num (Alg) z 32) hmu16_lt_2x)
    have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 32) (b := 16) (c := 48)
      (by omega) (by omega) (by omega) (by omega) (by decide) ((Alg).act (num (Alg) z 2) x)
      (.inl (hlt_34.trans h34_lt_g8))
    rwa [← heq]
  have h50_eq : (Alg).act (num (Alg) z 50) x =
      (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z 2) x) :=
    act_eq_of_a8_fix z (a := 48) (b := 2) (c := 50) (by omega) (by omega) (by omega) (by omega)
      (by decide) h48x (.inl (h48_2x_lt_34.trans h34_lt_g8))
  have h50_lt_34 : (Alg).act (num (Alg) z 50) x < (Alg).act (num (Alg) z 34) x := by
    rw [h50_eq]; exact h48_2x_lt_34
  have h50_lt_g8 : (Alg).act (num (Alg) z 50) x < gamma (Alg) z 8 := h50_lt_34.trans h34_lt_g8
  -- 79(x) < 50(x): via h4 := app (num 48) (num 16), k1 h4 = γ 7, mu h4 = 48(mu16 z) < 48(2(x)) = 50(x)
  have h64_15_lt_50 : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 15) x) <
      (Alg).act (num (Alg) z 50) x := by
    let h4 := (Alg).app (num (Alg) z 48) (num (Alg) z 16)
    have hcrit4 : (Alg).crit h4 = gamma (Alg) z 6 := by
      rw [(Alg).crit_app]
      exact act_num_forty_eight_gamma_four z
    have hk1_4 : k1 h4 = gamma (Alg) z 7 := by
      change (Alg).act h4 ((Alg).crit h4) = gamma (Alg) z 7
      rw [hcrit4]
      have h64_6 := act_num_sixtyfour_gamma_six z
      have hlt : (Alg).act (num (Alg) z 64) (gamma (Alg) z 6) < gamma (Alg) z 8 := by
        rw [h64_6]; exact RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide)
      rw [act_app_eq_of_a8_lt_gamma_eight z (a := 48) (b := 16) (c := 64)
        (by omega) (by omega) (by omega) (by omega) (by decide) (gamma (Alg) z 6) (.inr hlt)]
      exact h64_6
    have hlt_mu : (Alg).act h4 ((Alg).act (num (Alg) z 15) x) < mu h4 :=
      act_z_lt_mu h4 (show (Alg).act (num (Alg) z 15) x < k1 h4 from by rw [hk1_4]; exact h15_lt_g7)
    have hmu_eq : mu h4 = (Alg).act (num (Alg) z 48) (mu16 z) :=
      (act_mu_eq_mu_app (num (Alg) z 48) (num (Alg) z 16)).symm
    have hlt_50 : (Alg).act h4 ((Alg).act (num (Alg) z 15) x) < (Alg).act (num (Alg) z 50) x := by
      rw [hmu_eq] at hlt_mu
      rw [h50_eq]
      exact hlt_mu.trans ((Alg).act_strictMono (num (Alg) z 48) hmu16_lt_2x)
    have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 48) (b := 16) (c := 64)
      (by omega) (by omega) (by omega) (by omega) (by decide) ((Alg).act (num (Alg) z 15) x)
      (.inl (hlt_50.trans h50_lt_g8))
    rwa [← heq]
  have h64x : (Alg).act (num (Alg) z 64) x = x := (Alg).crit_fix (num (Alg) z 64) x hx6
  have h79_eq : (Alg).act (num (Alg) z 79) x =
      (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 15) x) :=
    act_eq_of_a8_fix z (a := 64) (b := 15) (c := 79) (by omega) (by omega) (by omega) (by omega)
      (by decide) h64x (.inl (h64_15_lt_50.trans h50_lt_g8))
  have h79_lt_50 : (Alg).act (num (Alg) z 79) x < (Alg).act (num (Alg) z 50) x := by
    rw [h79_eq]; exact h64_15_lt_50
  have h79_lt_g8 : (Alg).act (num (Alg) z 79) x < gamma (Alg) z 8 := h79_lt_50.trans h50_lt_g8
  have h64_51_lt_79 : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 51) x) <
      (Alg).act (num (Alg) z 79) x := by
    rw [h79_eq]; exact (Alg).act_strictMono (num (Alg) z 64) h51_lt_15
  have h115_eq : (Alg).act (num (Alg) z 115) x =
      (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 51) x) :=
    act_eq_of_a8_fix z (a := 64) (b := 51) (c := 115) (by omega) (by omega) (by omega) (by omega)
      (by decide) h64x (.inl (h64_51_lt_79.trans h79_lt_g8))
  have h115_lt_79 : (Alg).act (num (Alg) z 115) x < (Alg).act (num (Alg) z 79) x := by
    rw [h115_eq]; exact h64_51_lt_79
  have h115_lt_g8 : (Alg).act (num (Alg) z 115) x < gamma (Alg) z 8 := h115_lt_79.trans h79_lt_g8
  have h64_60_lt_115 : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 60) x) <
      (Alg).act (num (Alg) z 115) x := by
    rw [h115_eq]; exact (Alg).act_strictMono (num (Alg) z 64) h60_lt_51
  have h124_eq : (Alg).act (num (Alg) z 124) x =
      (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 60) x) :=
    act_eq_of_a8_fix z (a := 64) (b := 60) (c := 124) (by omega) (by omega) (by omega) (by omega)
      (by decide) h64x (.inl (h64_60_lt_115.trans h115_lt_g8))
  have h124_lt_115 : (Alg).act (num (Alg) z 124) x < (Alg).act (num (Alg) z 115) x := by
    rw [h124_eq]; exact h64_60_lt_115
  have h124_gt_g7 : gamma (Alg) z 7 < (Alg).act (num (Alg) z 124) x := by
    rw [h124_eq, ← act_num_sixtyfour_gamma_six z]
    exact (Alg).act_strictMono (num (Alg) z 64) h60_gt_g6
  -- Assemble the 16 adjacent strict inequalities v i < v (i + 1)
  have hstep : ∀ i, i < 16 → v i < v (i + 1) := by
    intro i hi
    interval_cases i
    · exact hhi.trans h4_gt_g3
    · exact h4_lt_g4.trans h12_gt_g4
    · exact h12_lt_3
    · exact h3_lt_g5.trans h28_gt_g5
    · exact h28_lt_19
    · exact h19_lt_mu16.trans hmu16_lt_2x
    · exact h2x_lt_g6.trans h60_gt_g6
    · exact h60_lt_51
    · exact h51_lt_15
    · exact h15_lt_g7.trans h124_gt_g7
    · exact h124_lt_115
    · exact h115_lt_79
    · exact h79_lt_50
    · exact h50_lt_34
    · exact h34_lt_18
    · exact h18_lt_z
  have hv_mono : ∀ i j, i < j → j < 17 → v i < v j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact hstep i (by omega)
      · exact (ih hlt (by omega)).trans (hstep k (by omega))
  have hv_lt : ∀ i, i < 17 → v i < gamma (Alg) z 8 := by
    intro i hi
    rcases eq_or_lt_of_le (show i ≤ 16 by omega) with rfl | hlt
    · exact hz_lt_g8
    · exact (hv_mono i 16 hlt (by omega)).trans hz_lt_g8
  -- Helper: dead at γ 2
  have hdead4 : ∀ a : Letters 8, tblLookup 256 a8Tbl (a.val + 1) 4 = 256 →
      gamma (Alg) z 8 ≤ output z 8 a x := by
    intro a htop
    have hout : output z 8 a x = (Alg).act (num (Alg) z (a.val + 1)) x := rfl
    rw [hout]
    have hge := act_crit_ge_gamma_eight_of_a8_top z (a := a.val + 1) (b := 4)
      (by omega) (by omega) (by omega) (by omega) htop
    exact hge.trans (((Alg).act_strictMono (num (Alg) z (a.val + 1))).monotone hg2_lt_x.le)
  -- Apply sig_eq_sigOfRank_eight
  refine sig_eq_sigOfRank_eight z 17 x v rk8_R6 hv_mono hv_lt ?_
  intro a
  set m := a.val + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hm256 : m ≤ 256 := by omega
  have hout : output z 8 a x = (Alg).act (num (Alg) z m) x := rfl
  -- Branch cleanly on the 17 live classes, 2 non-trivial dead families, and the 145 dead-at-γ2 letters
  by_cases h8 : m % 8 = 0
  · have hrk : rk8_R6 a = some 0 := by simp [rk8_R6, ← hm, h8]
    rw [hrk]; refine ⟨by omega, ?_⟩
    rw [hout, show m = 8 * (m / 8) by omega]
    exact act_mul8_of_lt_gamma_three z (m / 8) (by omega) (by omega) x hhi
  · by_cases h16_4 : m % 16 = 4
    · have hrk : rk8_R6 a = some 1 := by simp [rk8_R6, ← hm, h8, h16_4]
      rw [hrk]; refine ⟨by omega, ?_⟩
      rw [hout]
      rcases Nat.eq_zero_or_pos (m / 16) with hq0 | hqpos
      · have : m = 4 := by omega
        rw [this]; rfl
      · have hm_eq : m = 16 * (m / 16) + 4 := by omega
        have hstep16 : tblLookup 256 a8Tbl (16 * (m / 16)) 4 = 16 * (m / 16) + 4 := by
          have h1 := allRange_spec a8_mul16_add_ok (m / 16) (by omega) (by omega)
          simpa using allRange_spec h1 4 (by omega) (by omega)
        have hfix_x := act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) x hx4
        have hfix_4 := act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega)
          ((Alg).act (num (Alg) z 4) x) h4_lt_g4
        rw [hm_eq, act_eq_of_a8_fix z (by omega) (by omega) (by omega) (by omega) hstep16 hfix_x
          (.inl (by rw [hfix_4]; exact h4_lt_g4.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 8 by decide)))),
          hfix_4]; rfl
    · by_cases h32_12 : m % 32 = 12
      · have hrk : rk8_R6 a = some 2 := by simp [rk8_R6, ← hm, h8, h16_4, h32_12]
        rw [hrk]; refine ⟨by omega, ?_⟩
        rw [hout]
        rcases Nat.eq_zero_or_pos (m / 32) with hq0 | hqpos
        · have : m = 12 := by omega
          rw [this]; rfl
        · have hm_eq : m = 32 * (m / 32) + 12 := by omega
          have hstep32 : tblLookup 256 a8Tbl (32 * (m / 32)) 12 = 32 * (m / 32) + 12 := by
            have h1 := allRange_spec a8_mul32_add_ok (m / 32) (by omega) (by omega)
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            exact h1.2
          have hfix_x := act_mul32_of_lt_gamma_five z (m / 32) (by omega) (by omega) x hx5
          have hfix_12 := act_mul32_of_lt_gamma_five z (m / 32) (by omega) (by omega)
            ((Alg).act (num (Alg) z 12) x) h12_lt_g5
          rw [hm_eq, act_eq_of_a8_fix z (by omega) (by omega) (by omega) (by omega) hstep32 hfix_x
            (.inl (by rw [hfix_12]; exact h12_lt_g5.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide)))),
            hfix_12]; rfl
      · by_cases h32_3 : m % 32 = 3
        · have hrk : rk8_R6 a = some 3 := by simp [rk8_R6, ← hm, h8, h16_4, h32_3]
          rw [hrk]; refine ⟨by omega, ?_⟩
          rw [hout]
          rcases Nat.eq_zero_or_pos (m / 32) with hq0 | hqpos
          · have : m = 3 := by omega
            rw [this]; rfl
          · have hm_eq : m = 32 * (m / 32) + 3 := by omega
            have hstep32 : tblLookup 256 a8Tbl (32 * (m / 32)) 3 = 32 * (m / 32) + 3 := by
              have h1 := allRange_spec a8_mul32_add_ok (m / 32) (by omega) (by omega)
              simp only [Bool.and_eq_true, beq_iff_eq] at h1
              exact h1.1
            have hfix_x := act_mul32_of_lt_gamma_five z (m / 32) (by omega) (by omega) x hx5
            have hfix_3 := act_mul32_of_lt_gamma_five z (m / 32) (by omega) (by omega)
              ((Alg).act (num (Alg) z 3) x) h3_lt_g5
            rw [hm_eq, act_eq_of_a8_fix z (by omega) (by omega) (by omega) (by omega) hstep32 hfix_x
              (.inl (by rw [hfix_3]; exact h3_lt_g5.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide)))),
              hfix_3]; rfl
        · by_cases h64_28 : m % 64 = 28
          · have hrk : rk8_R6 a = some 4 := by simp [rk8_R6, ← hm, h8, h16_4, h32_12, h32_3, h64_28]
            rw [hrk]; refine ⟨by omega, ?_⟩
            rw [hout]
            rcases Nat.eq_zero_or_pos (m / 64) with hq0 | hqpos
            · have : m = 28 := by omega
              rw [this]; rfl
            · have hm_eq : m = 64 * (m / 64) + 28 := by omega
              have hstep64 : tblLookup 256 a8Tbl (64 * (m / 64)) 28 = 64 * (m / 64) + 28 := by
                have h1 := allRange_spec a8_mul64_add_ok (m / 64) (by omega) (by omega)
                simp only [Bool.and_eq_true, beq_iff_eq] at h1
                exact h1.1.1.1.2
              have hfix_x := act_mul64_of_lt_gamma_six z (m / 64) (by omega) (by omega) x hx6
              have hfix_28 := act_mul64_of_lt_gamma_six z (m / 64) (by omega) (by omega)
                ((Alg).act (num (Alg) z 28) x) h28_lt_g6
              rw [hm_eq, act_eq_of_a8_fix z (by omega) (by omega) (by omega) (by omega) hstep64 hfix_x
                (.inl (by rw [hfix_28]; exact h28_lt_g6.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide)))),
                hfix_28]; rfl
          · by_cases h64_19 : m % 64 = 19
            · have hrk : rk8_R6 a = some 5 := by simp [rk8_R6, ← hm, h8, h16_4, h32_12, h32_3, h64_19]
              rw [hrk]; refine ⟨by omega, ?_⟩
              rw [hout]
              rcases Nat.eq_zero_or_pos (m / 64) with hq0 | hqpos
              · have : m = 19 := by omega
                rw [this]; rfl
              · have hm_eq : m = 64 * (m / 64) + 19 := by omega
                have hstep64 : tblLookup 256 a8Tbl (64 * (m / 64)) 19 = 64 * (m / 64) + 19 := by
                  have h1 := allRange_spec a8_mul64_add_ok (m / 64) (by omega) (by omega)
                  simp only [Bool.and_eq_true, beq_iff_eq] at h1
                  exact h1.1.1.1.1.2
                have hfix_x := act_mul64_of_lt_gamma_six z (m / 64) (by omega) (by omega) x hx6
                have hfix_19 := act_mul64_of_lt_gamma_six z (m / 64) (by omega) (by omega)
                  ((Alg).act (num (Alg) z 19) x) h19_lt_g6
                rw [hm_eq, act_eq_of_a8_fix z (by omega) (by omega) (by omega) (by omega) hstep64 hfix_x
                  (.inl (by rw [hfix_19]; exact h19_lt_g6.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide)))),
                  hfix_19]; rfl
            · by_cases h64_2 : m % 64 = 2
              · have hrk : rk8_R6 a = some 6 := by simp [rk8_R6, ← hm, h8, h16_4, h32_12, h32_3, h64_2]
                rw [hrk]; refine ⟨by omega, ?_⟩
                rw [hout]
                rcases Nat.eq_zero_or_pos (m / 64) with hq0 | hqpos
                · have : m = 2 := by omega
                  rw [this]; rfl
                · have hm_eq : m = 64 * (m / 64) + 2 := by omega
                  have hstep64 : tblLookup 256 a8Tbl (64 * (m / 64)) 2 = 64 * (m / 64) + 2 := by
                    have h1 := allRange_spec a8_mul64_add_ok (m / 64) (by omega) (by omega)
                    simp only [Bool.and_eq_true, beq_iff_eq] at h1
                    exact h1.1.1.1.1.1
                  have hfix_x := act_mul64_of_lt_gamma_six z (m / 64) (by omega) (by omega) x hx6
                  have hfix_2 := act_mul64_of_lt_gamma_six z (m / 64) (by omega) (by omega)
                    ((Alg).act (num (Alg) z 2) x) h2x_lt_g6
                  rw [hm_eq, act_eq_of_a8_fix z (by omega) (by omega) (by omega) (by omega) hstep64 hfix_x
                    (.inl (by rw [hfix_2]; exact h2x_lt_g6.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide)))),
                    hfix_2]; rfl
              · by_cases h60 : m = 60 ∨ m = 188
                · have hrk : rk8_R6 a = some 7 := by
                    rcases h60 with h60 | h60 <;> simp [rk8_R6, ← hm, h60]
                  rw [hrk]; refine ⟨by omega, ?_⟩
                  rw [hout]
                  rcases h60 with h60 | h60
                  · rw [h60]; rfl
                  · rw [h60]
                    have hfix_x := (Alg).crit_fix (num (Alg) z 128) x hx7
                    have hfix_60 := (Alg).crit_fix (num (Alg) z 128) ((Alg).act (num (Alg) z 60) x) h60_lt_g7
                    rw [act_eq_of_a8_fix z (a := 128) (b := 60) (c := 188)
                      (by omega) (by omega) (by omega) (by omega) (by decide) hfix_x
                      (.inl (by rw [hfix_60]; exact h60_lt_g7.trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide)))),
                      hfix_60]; rfl
                · by_cases h51 : m = 51 ∨ m = 179
                  · have hrk : rk8_R6 a = some 8 := by
                      rcases h51 with h51 | h51 <;> simp [rk8_R6, ← hm, h51]
                    rw [hrk]; refine ⟨by omega, ?_⟩
                    rw [hout]
                    rcases h51 with h51 | h51
                    · rw [h51]; rfl
                    · rw [h51]
                      have hfix_x := (Alg).crit_fix (num (Alg) z 128) x hx7
                      have hfix_51 := (Alg).crit_fix (num (Alg) z 128) ((Alg).act (num (Alg) z 51) x) h51_lt_g7
                      rw [act_eq_of_a8_fix z (a := 128) (b := 51) (c := 179)
                        (by omega) (by omega) (by omega) (by omega) (by decide) hfix_x
                        (.inl (by rw [hfix_51]; exact h51_lt_g7.trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide)))),
                        hfix_51]; rfl
                  · by_cases h15 : m = 15 ∨ m = 143
                    · have hrk : rk8_R6 a = some 9 := by
                        rcases h15 with h15 | h15 <;> simp [rk8_R6, ← hm, h15]
                      rw [hrk]; refine ⟨by omega, ?_⟩
                      rw [hout]
                      rcases h15 with h15 | h15
                      · rw [h15]; rfl
                      · rw [h15]
                        have hfix_x := (Alg).crit_fix (num (Alg) z 128) x hx7
                        have hfix_15 := (Alg).crit_fix (num (Alg) z 128) ((Alg).act (num (Alg) z 15) x) h15_lt_g7
                        rw [act_eq_of_a8_fix z (a := 128) (b := 15) (c := 143)
                          (by omega) (by omega) (by omega) (by omega) (by decide) hfix_x
                          (.inl (by rw [hfix_15]; exact h15_lt_g7.trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide)))),
                          hfix_15]; rfl
                    · by_cases h124 : m = 124
                      · have hrk : rk8_R6 a = some 10 := by simp [rk8_R6, ← hm, h124]
                        rw [hrk]; exact ⟨by omega, by rw [hout, h124]; rfl⟩
                      · by_cases h115 : m = 115
                        · have hrk : rk8_R6 a = some 11 := by simp [rk8_R6, ← hm, h115]
                          rw [hrk]; exact ⟨by omega, by rw [hout, h115]; rfl⟩
                        · by_cases h79 : m = 79
                          · have hrk : rk8_R6 a = some 12 := by simp [rk8_R6, ← hm, h79]
                            rw [hrk]; exact ⟨by omega, by rw [hout, h79]; rfl⟩
                          · by_cases h50 : m = 50
                            · have hrk : rk8_R6 a = some 13 := by simp [rk8_R6, ← hm, h50]
                              rw [hrk]; exact ⟨by omega, by rw [hout, h50]; rfl⟩
                            · by_cases h34 : m = 34
                              · have hrk : rk8_R6 a = some 14 := by simp [rk8_R6, ← hm, h34]
                                rw [hrk]; exact ⟨by omega, by rw [hout, h34]; rfl⟩
                              · by_cases h18 : m = 18
                                · have hrk : rk8_R6 a = some 15 := by simp [rk8_R6, ← hm, h18]
                                  rw [hrk]; exact ⟨by omega, by rw [hout, h18]; rfl⟩
                                · by_cases h1 : m = 1
                                  · have hrk : rk8_R6 a = some 16 := by simp [rk8_R6, ← hm, h1]
                                    rw [hrk]; exact ⟨by omega, by rw [hout, h1]; rfl⟩
                                  · -- Remaining letters all have rk8_R6 a = none
                                    have hrk : rk8_R6 a = none := by
                                      push Not at h60 h51 h15
                                      simp [rk8_R6, ← hm, h8, h16_4, h32_12, h32_3, h64_28, h64_19, h64_2,
                                        h60.1, h60.2, h51.1, h51.2, h15.1, h15.2, h124, h115, h79, h50, h34, h18, h1]
                                    rw [hrk]
                                    by_cases h16_1 : m % 16 = 1 ∧ m ≤ 225
                                    · -- Dead family 1: m = 16q + 1 (1 ≤ q ≤ 14)
                                      have hq1 : 1 ≤ m / 16 := by omega
                                      have hq14 : m / 16 ≤ 14 := by omega
                                      have hm_eq : m = 16 * (m / 16) + 1 := by omega
                                      have hstep : tblLookup 256 a8Tbl (16 * (m / 16)) 1 = 16 * (m / 16) + 1 := by
                                        have h1 := allRange_spec a8_mul16_add_ok (m / 16) (by omega) (by omega)
                                        simpa using allRange_spec h1 1 (by omega) (by omega)
                                      have htop : tblLookup 256 a8Tbl (16 * (m / 16)) 128 = 256 := by
                                        simpa using allRange_spec a8_mul16_128_top_ok (m / 16) (by omega) (by omega)
                                      have hfix_x := act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) x hx4
                                      have hge_g7 : gamma (Alg) z 7 < (Alg).act z x :=
                                        (gamma_seven_lt_act_z_sigma z).trans_le (((Alg).act_strictMono z).monotone hlo)
                                      have hge8 : gamma (Alg) z 8 ≤
                                          (Alg).act (num (Alg) z (16 * (m / 16))) ((Alg).act (num (Alg) z 1) x) := by
                                        have hcrit := act_crit_ge_gamma_eight_of_a8_top z
                                          (a := 16 * (m / 16)) (b := 128) (by omega) (by omega) (by omega) (by omega) htop
                                        exact hcrit.trans (((Alg).act_strictMono (num (Alg) z (16 * (m / 16)))).monotone hge_g7.le)
                                      rw [hout, hm_eq]
                                      exact act_ge_gamma_eight_of_a8_fix z (by omega) (by omega) (by omega) (by omega)
                                        hstep hfix_x hge8
                                    · by_cases h64_dead : (m % 64 = 18 ∨ m % 64 = 34 ∨ m % 64 = 50) ∧ 64 ≤ m ∧ m ≤ 226
                                      · -- Dead family 2: m = 64q + r (q ∈ {1,2,3}, r ∈ {18,34,50}, m ≤ 226)
                                        have hq1 : 1 ≤ m / 64 := by omega
                                        have hq3 : m / 64 ≤ 3 := by omega
                                        have hfix_x := act_mul64_of_lt_gamma_six z (m / 64) (by omega) (by omega) x hx6
                                        have htop : tblLookup 256 a8Tbl (64 * (m / 64)) 128 = 256 := by
                                          simpa using allRange_spec a8_mul64_128_top_ok (m / 64) (by omega) (by omega)
                                        have hcrit := act_crit_ge_gamma_eight_of_a8_top z
                                          (a := 64 * (m / 64)) (b := 128) (by omega) (by omega) (by omega) (by omega) htop
                                        have h50_gt_g7 : gamma (Alg) z 7 < (Alg).act (num (Alg) z 50) x :=
                                          h124_gt_g7.trans (h124_lt_115.trans (h115_lt_79.trans h79_lt_50))
                                        have h34_gt_g7 : gamma (Alg) z 7 < (Alg).act (num (Alg) z 34) x :=
                                          h50_gt_g7.trans h50_lt_34
                                        have h18_gt_g7 : gamma (Alg) z 7 < (Alg).act (num (Alg) z 18) x :=
                                          h34_gt_g7.trans h34_lt_18
                                        rcases h64_dead.1 with hr18 | hr34 | hr50
                                        · have hm_eq : m = 64 * (m / 64) + 18 := by omega
                                          have hstep : tblLookup 256 a8Tbl (64 * (m / 64)) 18 = 64 * (m / 64) + 18 := by
                                            have h1 := allRange_spec a8_mul64_add_ok (m / 64) (by omega) (by omega)
                                            simp only [Bool.and_eq_true, beq_iff_eq] at h1
                                            exact h1.1.1.2
                                          rw [hout, hm_eq]
                                          exact act_ge_gamma_eight_of_a8_fix z (by omega) (by omega) (by omega) (by omega)
                                            hstep hfix_x (hcrit.trans (((Alg).act_strictMono _).monotone h18_gt_g7.le))
                                        · have hm_eq : m = 64 * (m / 64) + 34 := by omega
                                          have hstep : tblLookup 256 a8Tbl (64 * (m / 64)) 34 = 64 * (m / 64) + 34 := by
                                            have h1 := allRange_spec a8_mul64_add_ok (m / 64) (by omega) (by omega)
                                            simp only [Bool.and_eq_true, beq_iff_eq] at h1
                                            exact h1.1.2
                                          rw [hout, hm_eq]
                                          exact act_ge_gamma_eight_of_a8_fix z (by omega) (by omega) (by omega) (by omega)
                                            hstep hfix_x (hcrit.trans (((Alg).act_strictMono _).monotone h34_gt_g7.le))
                                        · have hm_eq : m = 64 * (m / 64) + 50 := by omega
                                          have hstep : tblLookup 256 a8Tbl (64 * (m / 64)) 50 = 64 * (m / 64) + 50 := by
                                            have h1 := allRange_spec a8_mul64_add_ok (m / 64) (by omega) (by omega)
                                            simp only [Bool.and_eq_true, beq_iff_eq] at h1
                                            exact h1.2
                                          rw [hout, hm_eq]
                                          exact act_ge_gamma_eight_of_a8_fix z (by omega) (by omega) (by omega) (by omega)
                                            hstep hfix_x (hcrit.trans (((Alg).act_strictMono _).monotone h50_gt_g7.le))
                                      · -- All remaining 145 letters satisfy m *_8 4 = 256
                                        have hns : isR6Special8 m = false := by
                                          push Not at h60 h51 h15
                                          simp only [isR6Special8, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                                            beq_eq_false_iff_ne, decide_eq_false_iff_not]
                                          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h8, h16_4⟩, h32_12⟩, h32_3⟩, h64_28⟩, h64_19⟩,
                                            h64_2⟩, h60.1⟩, h60.2⟩, h51.1⟩, h51.2⟩, h15.1⟩, h15.2⟩, h124⟩, h115⟩,
                                            h79⟩, h50⟩, h34⟩, h18⟩, h1⟩, ?_⟩, ?_⟩
                                          · by_cases hc : m % 16 = 1
                                            · exact .inr (fun hle => h16_1 ⟨hc, hle⟩)
                                            · exact .inl hc
                                          · by_cases hc : m % 64 = 18 ∨ m % 64 = 34 ∨ m % 64 = 50
                                            · exact .inr (fun hb => h64_dead ⟨hc, hb⟩)
                                            · push Not at hc
                                              exact .inl ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩
                                        have hchk := allRange_spec a8_dead4_of_not_special m hm1 (by omega)
                                        simp only [hns, Bool.false_or, beq_iff_eq] at hchk
                                        exact hdead4 a hchk

/-- The stage-`n` signature atlas restricted to the `[sigma z, γ 3)` (`R6`) band. -/
def R6BandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (n : ℕ) :
    Set (Signature n) :=
  {s | ∃ x : Set.Iio o, sigma z ≤ x ∧ x < gamma (universeAlgebra ho) z 3 ∧ sig z n x = s}

/-- **Exact Stage-8 `R6` Band Classification**:
    `R6BandAtlas z 8` is unconditionally the singleton `{sigOfRank 8 rk8_R6}`. -/
theorem r6BandAtlas_eight_eq_singleton (z : Self ho) :
    R6BandAtlas z 8 = {sigOfRank 8 rk8_R6} := by
  ext s
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    exact sig_eight_eq_rk8_R6 z hlo hhi
  · rintro rfl
    exact ⟨sigma z, le_rfl, sigma_lt_gamma_three z,
      sig_eight_eq_rk8_R6 z le_rfl (sigma_lt_gamma_three z)⟩

/-- **Unconditional Cross-Rank Stage-8 `R6` Band Atlas Invariance**:
    for any two limit ordinals `o, o'` (across arbitrary universes `u, v`) and any two strong
    movers `z : Self ho`, `z' : Self ho'`, `R6BandAtlas z 8 = R6BandAtlas z' 8`. -/
theorem r6BandAtlas_eight_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R6BandAtlas z 8 = R6BandAtlas z' 8 := by
  rw [r6BandAtlas_eight_eq_singleton z, r6BandAtlas_eight_eq_singleton z']

/-- **No Stage-8 Separating Point in `[σ, γ 3)`**:
    if `sig z 8 x ∉ Atlas z' 8`, then `x` cannot lie in `[sigma z, γ 3)`. -/
theorem not_separating_in_R6_stage_eight {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 8 x ∉ Atlas z' 8) :
    ¬ (sigma z ≤ x ∧ x < gamma (universeAlgebra ho) z 3) := by
  rintro ⟨hlo, hhi⟩
  apply hx
  refine ⟨sigma z', ?_⟩
  rw [sig_eight_eq_rk8_R6 z' le_rfl (sigma_lt_gamma_three z'),
      sig_eight_eq_rk8_R6 z hlo hhi]

end R6BandEight

#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_sup_of_strict_sup
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_mu_eq_mu_app
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_z_gamma_three
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_num_sixteen_lt_act_num_fifteen_tau
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_num_fifteen_tau_lt_act_num_two_mu3
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.act_num_eighteen_lt_act_z_sigma
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.sig_eight_eq_rk8_R6
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.r6BandAtlas_eight_eq_singleton
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.r6BandAtlas_eight_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverR6BandEightComplete.not_separating_in_R6_stage_eight

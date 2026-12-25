import LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2
import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

/-!
# RECOVER: General Mersenne-Shift Orbit Embedding and Stage-8 `[mu z, γ 2)` Atlas Rigidity

Proves an all-`n` Mersenne-shift orbit embedding law and unconditional (zero `Leveled`,
zero `native_decide`, zero `sorry`) stage-8 (`n = 8`) orbit-atlas rigidity on `[mu z, γ 2)`:

1. **General Mersenne-Shift Orbit Embedding (`act_num_mersenne_shift_eq`)**:
   Whenever `value (2^n) (2^k - 1) r = r * 2^k` and `value (2^n) (r * 2^k) (2^k - 1) = r * 2^k + (2^k - 1)`,
   any `x < crit (num (r * 2^k))` with `(2^k - 1)(r(x)) < γ n` satisfies
   `(r * 2^k + (2^k - 1))(x) = (2^k - 1)(r(x))`.
   At `k = 4` (`2^4 - 1 = 15`), this embeds the entire lower `R4` chain `x < 3(x) < 2(x) < 1(x) < γ 4`
   strictly into `15(x) < 63(x) < 47(x) < 31(x) < μ(15) = 14(μ) ≤ 14(x) < 14(γ 2) = γ 8`.
2. **Stage-8 `[mu z, γ 2)` Atlas Rigidity (`sig8_R4`, `r4BandAtlas_eight_eq_singleton`,
   `r4BandAtlas_eight_eq`, `separating_not_mem_r4_eight`)**:
   For every limit ordinal `o`, every strong mover `z : Self ho`, and every `x ∈ [mu z, γ 2)`:
   `sig z 8 x = sigOfRank 8 rk8_R4`, a fixed mover- and rank-independent signature with
   9 strictly ordered live levels (`120` live numerals, `136` dead numerals `≥ γ 8`).
   Hence `R4BandAtlas z 8 = R4BandAtlas z' 8` across all limit ranks and strong movers, and
   no stage-8 separating point can lie in `[mu z, γ 2)`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverMuBandEight

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open RealizeAbstractRestriction
open AppDyadicCritical hiding sig
open RoadRecover DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas
open GeminiRecoverUnrelatedMovers2 hiding Letters Signature sig output Atlas sigOfRank
open scoped Classical

universe u v

/-! ## Section 1. Universal Supremum, `mu`-Shift, Quarter-Row, Upper-Half, and Mersenne-Shift Laws -/

section MuShiftLaws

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

/-- Elementary embeddings preserve strict suprema of bounded sets of ordinals. -/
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
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) :=
      (ha (levels o y) hib).trans (Horizon.point_index h.val y).symm
    exact ⟨levels o ((Alg).act h y), hread, level_lt.mpr (hupper y hyb)⟩
  have h2base : ∀ u : Space o, belongs (hierarchy o) u → objMem u (levels o s) →
      ∃ i : Space o, belongs (hierarchy o) i ∧ objMem i (levels o b) ∧
        ∃ w : Space o, Hierarchy.read a i = w ∧ objMem u w := by
    intro u hu hus
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hu
    obtain ⟨y, hyb, hξy⟩ := hcof ξ (level_lt.mp hus)
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) :=
      (ha (levels o y) (level_lt.mpr hyb)).trans (Horizon.point_index h.val y).symm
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
        levels o ((Alg).act ((Alg).app g h) w) :=
      (hrep (levels o w) (level_lt.mpr hw)).trans
        (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw, hgs] at hvlt
    exact level_lt.mp hvlt
  · intro u hu
    have hmem : objMem (levels o u) (g.val.val (levels o s)) := by rw [hgs]; exact level_lt.mpr hu
    obtain ⟨i, hi, hib, v, hvread, huv⟩ := h2t (levels o u) (in_hierarchy.mpr ⟨u, rfl⟩) hmem
    obtain ⟨w, rfl⟩ := in_hierarchy.mp hi
    rw [hgb] at hib
    have hwb : w < (Alg).act g b := level_lt.mp hib
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) :=
      (hrep (levels o w) (level_lt.mpr hwb)).trans
        (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw] at huv
    exact ⟨w, hwb, level_lt.mp huv⟩

/-- Exact `mu`-equivariance: `g(mu h) = mu (app g h)` for all strong movers `g, h`. -/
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

/-- Universal numeral `mu`-shift law: `(num a)(mu z) = mu (num (a + 1))` for all `a ≥ 1`. -/
theorem act_num_mu_eq_mu_succ (z : Self ho) {a : ℕ} (ha : 0 < a) :
    (Alg).act (num (Alg) z a) (mu z) = mu (num (Alg) z (a + 1)) := by
  rw [act_mu_eq_mu_app (num (Alg) z a) z, ← RealizeAbstractTables.succ (Alg) z ha]

/-- Universal lower bound from `mu`-shift: any `y` below `(num (a + 1))(crit (num (a + 1)))`
    satisfies `(num (a + 1))(y) < (num a)(mu z)`. -/
theorem act_num_mu_gt_of_lt_crit_image (z : Self ho) {a : ℕ} (ha : 0 < a) {y : Set.Iio o}
    (hy : y < (Alg).act (num (Alg) z (a + 1)) ((Alg).crit (num (Alg) z (a + 1)))) :
    (Alg).act (num (Alg) z (a + 1)) y < (Alg).act (num (Alg) z a) (mu z) := by
  rw [act_num_mu_eq_mu_succ z ha]
  exact act_z_lt_mu (num (Alg) z (a + 1)) hy

end MuShiftLaws

section FiniteLaverAndAbstractLaws

private theorem firstHit_eq_two_pow {n a p : ℕ} (ha : 0 < a) (ha_le : a ≤ 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) : ∃ t ≤ n, p = 2 ^ t := by
  have hdvd : p ∣ 2 ^ n := (topColumn_iff_periods_dvd (2 ^ n)).mp (dyadic_top n) a p ha ha_le hp
  exact (Nat.dvd_prime_pow Nat.prime_two).mp hdvd

private theorem firstHit_le_sub {N a p : ℕ} (ha : 0 < a) (ha_lt : a < N)
    (hp : FirstHit N a p) : p ≤ N - a := by
  have hpN : p ≤ N := hp.2.1
  have h1 : ∀ b, 1 ≤ b → b ≤ p → a + b ≤ value N a b := by
    intro b hb1 hbp
    induction b with
    | zero => omega
    | succ b ih =>
      cases b with
      | zero => rw [(value_source N).first ha ha_lt]
      | succ b =>
        have hstep : value N a (b + 1) < value N a (b + 2) := by
          have hv := value_range ha ha_lt.le (show 0 < b + 1 by omega) (by omega)
          have hltN : value N a (b + 1) < N := hp.2.2.2 (b + 1) (by omega) (by omega)
          conv_rhs => rw [(value_source N).next ha ha_lt (by omega) (by omega)]
          exact (value_range hv.1 hv.2.1 (by omega) (by omega)).2.2 hltN
        have hih := ih (by omega) (by omega)
        change a + (b + 2) ≤ value N a (b + 2)
        omega
  have htop := h1 p hp.1 le_rfl
  rw [hp.2.2.1] at htop
  omega

/-- Exact quarter-row formula in `A_{k+2}`: for `1 ≤ r ≤ 2^k`,
    `value (2^(k+2)) (2^k) r = 2^k + r`. -/
theorem value_quarter_row {k r : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k) :
    value (2 ^ (k + 2)) (2 ^ k) r = 2 ^ k + r := by
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  have ha_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha_lt : 2 ^ k < 2 ^ (k + 2) := by omega
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact (value_source (2 ^ (k + 2))).first ha_pos ha_lt
    | succ r =>
      rw [(value_source (2 ^ (k + 2))).next ha_pos ha_lt (by omega) (by omega),
        ih (by omega) (by omega)]
      set c := 2 ^ k + (r + 1)
      have hc_pos : 0 < c := by omega
      have hc_lt1 : c < 2 ^ (k + 1) := by omega
      have hc_lt : c < 2 ^ (k + 2) := by omega
      obtain ⟨p1, hp1⟩ := firstHit_any_row (N := 2 ^ (k + 1)) hc_pos hc_lt1.le
      obtain ⟨t1, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt1.le hp1
      have hp1_le : 2 ^ t1 ≤ 2 ^ (k + 1) - c := firstHit_le_sub hc_pos hc_lt1 hp1
      have ht1_lt : t1 < k := by
        by_contra! hge
        have h1 : 2 ^ k ≤ 2 ^ t1 := pow_le_pow_right₀ (by decide) hge
        omega
      obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ (k + 2)) hc_pos hc_lt.le
      have heval1 : evalL (k + 1) (shiftWord (c - 1)) = c := by
        rw [shiftWord_eval, Nat.sub_add_cancel hc_pos]
        exact positiveResidue_identity hc_pos hc_lt1.le
      have heval2 : evalL (k + 2) (shiftWord (c - 1)) = c := by
        rw [shiftWord_eval, Nat.sub_add_cancel hc_pos]
        exact positiveResidue_identity hc_pos hc_lt.le
      have hnext : p ≤ 2 * 2 ^ t1 := by
        have hp' : FirstHit (2 ^ ((k + 1) + 1)) (evalL ((k + 1) + 1) (shiftWord (c - 1))) p := by
          rw [heval2]; exact hp
        have hp1' : FirstHit (2 ^ (k + 1)) (evalL (k + 1) (shiftWord (c - 1))) (2 ^ t1) := by
          rw [heval1]; exact hp1
        exact period_next hp1' hp'
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hp
      have ht_le : t ≤ k := by
        have h2 : 2 ^ t ≤ 2 ^ (t1 + 1) := by rw [pow_succ, Nat.mul_comm]; exact hnext
        have hle1 : t ≤ t1 + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
        omega
      have hdvd : 2 ^ t ∣ 2 ^ k := Nat.pow_dvd_pow 2 ht_le
      have hmod : value (2 ^ (k + 2)) c (2 ^ k + 1) = value (2 ^ (k + 2)) c 1 := by
        have hpm := (value_source (2 ^ (k + 2))).period_mod hc_pos hc_lt hp.1 hp.2.2.1
          (by omega : 0 < 2 ^ k + 1) (by omega : 2 ^ k + 1 ≤ 2 ^ (k + 2))
        have hz : (2 ^ k + 1 - 1) % 2 ^ t + 1 = 1 := by
          simp [Nat.dvd_iff_mod_eq_zero.mp hdvd]
        rw [hpm, hz]
      rw [hmod, (value_source (2 ^ (k + 2))).first hc_pos hc_lt]
      omega

/-- Exact half-row formula in `A_{n+1}`: for `1 ≤ b ≤ 2^n`,
    `value (2^(n+1)) (2^n) b = 2^n + b`. -/
theorem value_half_row {n b : ℕ} (hb1 : 1 ≤ b) (hbN : b ≤ 2 ^ n) :
    value (2 ^ (n + 1)) (2 ^ n) b = 2 ^ n + b := by
  set H := 2 ^ n
  have h2H : 2 ^ (n + 1) = 2 * H := by rw [pow_succ, Nat.mul_comm]
  have hH_pos : 0 < H := Nat.two_pow_pos n
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => exact (value_source (2 ^ (n + 1))).first hH_pos (by omega)
    | succ b =>
      rw [(value_source (2 ^ (n + 1))).next hH_pos (by omega) (by omega) (by omega),
        ih (by omega) (by omega)]
      set c := H + (b + 1)
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 ^ (n + 1) := by omega
      obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ (n + 1)) hc_pos hc_lt.le
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hp
      have hp_le : 2 ^ t ≤ 2 ^ (n + 1) - c := firstHit_le_sub hc_pos hc_lt hp
      have ht_le : t ≤ n := by
        by_contra! hgt
        have h1 : 2 ^ (n + 1) ≤ 2 ^ t := pow_le_pow_right₀ (by decide) hgt
        omega
      have hdvd : 2 ^ t ∣ H := Nat.pow_dvd_pow 2 ht_le
      have hpm := (value_source (2 ^ (n + 1))).period_mod hc_pos hc_lt hp.1 hp.2.2.1
        (by omega : 0 < H + 1) (by omega : H + 1 ≤ 2 ^ (n + 1))
      have hz : (H + 1 - 1) % 2 ^ t + 1 = 1 := by
        simp [Nat.dvd_iff_mod_eq_zero.mp hdvd]
      rw [hpm, hz, (value_source (2 ^ (n + 1))).first hc_pos hc_lt]
      change H + (b + 1) + 1 = H + (b + 2)
      omega

/-- **All-`n` Upper-Half Isomorphism**: for `1 ≤ a < 2^n` and `1 ≤ b ≤ 2^(n+1)`,
    `value (2^(n+1)) (2^n + a) b = 2^n + value (2^n) a ((b - 1) % 2^n + 1)`. -/
theorem value_upper_half {n a b : ℕ} (ha1 : 1 ≤ a) (haN : a < 2 ^ n)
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

section AbstractProps

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
variable (E : EmbeddingAlgebra α) (j : E.A)

private theorem act_num_mod_eq {d m r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr : r ≤ 2 ^ d)
    (hres : PositiveResidue (2 ^ d) m = r) {x : α}
    (hlt : E.act (num E j r) x < gamma E j d ∨ E.act (num E j m) x < gamma E j d) :
    E.act (num E j m) x = E.act (num E j r) x := by
  have heq : evalL d (shiftWord (m - 1)) = evalL d (shiftWord (r - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm, Nat.sub_add_cancel hr0,
      hres, positiveResidue_identity hr0 hr]
  rcases hlt with h | h
  · exact (RealizeAbstractTables.equal E j d h heq).act x (.inr le_rfl)
  · exact (RealizeAbstractTables.equal E j d h heq).act x (.inl le_rfl)

private theorem crit_num_ge_of_dvd {k m : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m) :
    gamma E j k ≤ E.crit (num E j m) := by
  by_contra! hlt
  have hres : PositiveResidue (2 ^ k) m = 2 ^ k :=
    (positiveResidue_top_iff (Nat.two_pow_pos k) hm).mpr hdvd
  have heq : evalL k (shiftWord (m - 1)) = evalL k (shiftWord (2 ^ k - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm,
      Nat.sub_add_cancel (Nat.two_pow_pos k), hres,
      positiveResidue_identity (Nat.two_pow_pos k) le_rfl]
  have hc := (RealizeAbstractTables.equal E j k hlt heq).crit (.inl le_rfl)
  exact hlt.ne hc

private theorem act_num_fix_of_dvd {d m : ℕ} (hm : 0 < m) (hdvd : 2 ^ d ∣ m)
    {x : α} (hx : x < gamma E j d) :
    E.act (num E j m) x = x :=
  E.crit_fix _ x (hx.trans_le (crit_num_ge_of_dvd E j hm hdvd))

/-- Quarter-row composition law: for `x < γ k`, `1 ≤ r ≤ 2^k`, and `m ≤ k + 2`,
    `γ m ≤ (num r)(x)` implies `γ m ≤ (num (2^k + r))(x)`. -/
theorem act_num_two_pow_add_ge {k r m : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k) (hm : m ≤ k + 2)
    {x : α} (hx : x < gamma E j k) (hge : gamma E j m ≤ E.act (num E j r) x) :
    gamma E j m ≤ E.act (num E j (2 ^ k + r)) x := by
  have ha_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by decide) (by omega)
  have hval : value (2 ^ (k + 2)) (2 ^ k) r = 2 ^ k + r := value_quarter_row hr hr_le
  have hfix : E.act (num E j (2 ^ k)) x = x := E.crit_fix _ x hx
  have hcomp : E.act (E.app (num E j (2 ^ k)) (num E j r)) x =
      E.act (num E j (2 ^ k)) (E.act (num E j r) x) := by
    conv_lhs => rw [← hfix]
    exact E.act_app _ _ x
  by_contra! hlt
  have hlt_k2 : E.act (num E j (2 ^ k + r)) x < gamma E j (k + 2) := by
    rcases eq_or_lt_of_le hm with rfl | hmlt
    · exact hlt
    · exact hlt.trans (RealizeAbstractTables.strict E j hmlt)
  have hag := table_mul E j (2 ^ (k + 2)) hlt_k2 (2 ^ k) r ha_pos hpow hr (hr_le.trans hpow)
  rw [hval] at hag
  have heq := (hag.act x (.inr le_rfl)).symm.trans hcomp
  have hge' : gamma E j m ≤ E.act (num E j (2 ^ k)) (E.act (num E j r) x) :=
    hge.trans (E.act_strictMono (num E j (2 ^ k))).le_apply
  exact hlt.not_ge (heq ▸ hge')

/-- Quarter-row collapse below `γ k`: for `x < γ k`, `1 ≤ r ≤ 2^k`,
    if `(num r)(x) < γ k`, then `(num (2^k + r))(x) = (num r)(x)`. -/
theorem act_num_two_pow_add_eq {k r : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k)
    {x : α} (hx : x < gamma E j k) (hry : E.act (num E j r) x < gamma E j k) :
    E.act (num E j (2 ^ k + r)) x = E.act (num E j r) x := by
  have ha_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by decide) (by omega)
  have hval : value (2 ^ (k + 2)) (2 ^ k) r = 2 ^ k + r := value_quarter_row hr hr_le
  have hfix : E.act (num E j (2 ^ k)) x = x := E.crit_fix _ x hx
  have hfix_r : E.act (num E j (2 ^ k)) (E.act (num E j r) x) = E.act (num E j r) x :=
    E.crit_fix _ _ hry
  have hcomp : E.act (E.app (num E j (2 ^ k)) (num E j r)) x = E.act (num E j r) x := by
    conv_lhs => rw [← hfix]
    rw [E.act_app, hfix_r]
  have hlt : E.act (E.app (num E j (2 ^ k)) (num E j r)) x < gamma E j (k + 2) := by
    rw [hcomp]
    exact hry.trans (RealizeAbstractTables.strict E j (by omega : k < k + 2))
  have hag := table_mul E j (2 ^ (k + 2)) hlt (2 ^ k) r ha_pos hpow hr (hr_le.trans hpow)
  rw [hval] at hag
  exact (hag.act x (.inl le_rfl)).symm.trans hcomp

/-- **General All-`n` Mersenne-Shift Orbit Embedding Law**:
    Whenever `u = 2^k - 1` and `s = r * 2^k` satisfy `value (2^n) u r = s` and
    `value (2^n) s u = s + u` in `A_n`, any `x < crit (num s)` with `u(r(x)) < γ n`
    satisfies `(s + u)(x) = u(r(x))`. -/
theorem act_num_mersenne_shift_eq {n k r : ℕ}
    (hk : 1 ≤ k) (hr0 : 0 < r) (huN : 2 ^ k - 1 ≤ 2 ^ n) (hrN : r ≤ 2 ^ n)
    (hsN : r * 2 ^ k ≤ 2 ^ n)
    (h1 : value (2 ^ n) (2 ^ k - 1) r = r * 2 ^ k)
    (h2 : value (2 ^ n) (r * 2 ^ k) (2 ^ k - 1) = r * 2 ^ k + (2 ^ k - 1))
    {x : α} (hx : x < E.crit (num E j (r * 2 ^ k)))
    (hlt : E.act (num E j (2 ^ k - 1)) (E.act (num E j r) x) < gamma E j n) :
    E.act (num E j (r * 2 ^ k + (2 ^ k - 1))) x =
      E.act (num E j (2 ^ k - 1)) (E.act (num E j r) x) := by
  set u := 2 ^ k - 1
  set s := r * 2 ^ k
  have hu0 : 0 < u := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by decide) hk
    omega
  have hs0 : 0 < s := Nat.mul_pos hr0 (Nat.two_pow_pos k)
  have hstep1 : E.act (num E j s) (E.act (num E j u) x) =
      E.act (num E j u) (E.act (num E j r) x) := by
    have hact : E.act (E.app (num E j u) (num E j r)) (E.act (num E j u) x) =
        E.act (num E j u) (E.act (num E j r) x) := E.act_app _ _ x
    have hag1 := table_mul E j (2 ^ n) (hact ▸ hlt) u r hu0 huN hr0 hrN
    rw [h1] at hag1
    exact (hag1.act (E.act (num E j u) x) (.inl le_rfl)).symm.trans hact
  have hfix : E.act (num E j s) x = x := E.crit_fix _ x hx
  have hstep2 : E.act (E.app (num E j s) (num E j u)) x =
      E.act (num E j s) (E.act (num E j u) x) := by
    conv_lhs => rw [← hfix]
    exact E.act_app _ _ x
  have hlt2 : E.act (E.app (num E j s) (num E j u)) x < gamma E j n := by
    rw [hstep2, hstep1]; exact hlt
  have hag2 := table_mul E j (2 ^ n) hlt2 s u hs0 hsN hu0 huN
  rw [h2] at hag2
  exact (hag2.act x (.inl le_rfl)).symm.trans (hstep2.trans hstep1)

end AbstractProps

end FiniteLaverAndAbstractLaws

/-! ## Section 2. Pure-Kernel Verification of `A_8` (`1..255`) and `A_9` (`14..255`) -/

section VerifiedA8A9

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
      ∀ b, 1 ≤ b → b ≤ 2 ^ (n + 1) →
        tblLookupHalf N tFull tLow a b = value (2 ^ (n + 1)) a b from
    fun a h1 h2 => h (N - a) a rfl h1 h2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd h1 h2
    have hrow : checkRow (2 * N) (tblLookupHalf N tFull tLow) a (tLow.get a) = true :=
      allRange_spec hchk a h1 (by omega)
    rw [h2N] at hrow
    have hspec := checkRow_spec (by omega) (by omega : a < 2 ^ (n + 1)) hrow (fun v hv1 hv2 => by
      by_cases hvN : N < v
      · unfold tblLookupHalf
        have hne1 : (v == 2 * N) = false := beq_false_of_ne (by omega)
        simp only [hne1, Bool.false_eq_true, ↓reduceIte, hvN]
        rw [hfull (v - N) (by omega) (by omega) ((a + 1 - 1) % N + 1)
          (by omega) (by rw [Nat.add_sub_cancel]; have := Nat.mod_lt a hN_pos; omega)]
        have hup := value_upper_half (n := n) (a := v - N) (b := a + 1)
          (by omega) (by omega) (by omega) (by omega)
        rw [show N + (v - N) = v by omega] at hup
        exact hup.symm
      · by_cases hveq : v = N
        · subst hveq
          unfold tblLookupHalf
          have hne1 : (N == 2 * N) = false := beq_false_of_ne (by omega)
          have hlt1 : ¬(N < N) := lt_irrefl N
          simp only [hne1, Bool.false_eq_true, ↓reduceIte, hlt1, beq_self_eq_true]
          have ha_lt : a + 1 ≤ N := by omega
          have hmod : (a + 1 - 1) % N + 1 = a + 1 := by
            rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega : a < N)]
          rw [hmod, value_half_row (n := n) (b := a + 1) (by omega) ha_lt]
        · exact ih (N - v) (by omega) v rfl (by omega) (by omega) (a + 1) (by omega) (by omega))
    intro b hb1 hb2N
    unfold tblLookupHalf
    have hne1 : (a == 2 * N) = false := beq_false_of_ne (by omega)
    have hlt1 : ¬(N < a) := by omega
    have hne2 : (a == N) = false := beq_false_of_ne (by omega)
    have hpne : ((tLow.get a).2 == 0) = false := beq_false_of_ne (by omega)
    simp only [hne1, hlt1, hne2, hpne, Bool.false_eq_true, ↓reduceIte]
    exact hspec.2 b hb1 hb2N

private def a8Tbl : BTree (BTree ℕ × ℕ) :=
  (.node default (.node default (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 129 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 193 .leaf .leaf)) (.node 161 .leaf (.node 225 .leaf .leaf))) (.node 145 (.node default .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf)))) (.node 137 (.node default (.node default .leaf (.node 201 .leaf .leaf)) (.node 169 .leaf (.node 233 .leaf .leaf))) (.node 153 (.node default .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf))))) (.node 133 (.node default (.node default (.node default .leaf (.node 197 .leaf .leaf)) (.node 165 .leaf (.node 229 .leaf .leaf))) (.node 149 (.node default .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf)))) (.node 141 (.node default (.node default .leaf (.node 205 .leaf .leaf)) (.node 173 .leaf (.node 237 .leaf .leaf))) (.node 157 (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf)))))) (.node 131 (.node default (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 163 .leaf (.node 227 .leaf .leaf))) (.node 147 (.node default .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf)))) (.node 139 (.node default (.node default .leaf (.node 203 .leaf .leaf)) (.node 171 .leaf (.node 235 .leaf .leaf))) (.node 155 (.node default .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf))))) (.node 135 (.node default (.node default (.node default .leaf (.node 199 .leaf .leaf)) (.node 167 .leaf (.node 231 .leaf .leaf))) (.node 151 (.node default .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf)))) (.node 143 (.node default (.node default .leaf (.node 207 .leaf .leaf)) (.node 175 .leaf (.node 239 .leaf .leaf))) (.node 159 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))))))) (.node 130 (.node default (.node default (.node default (.node default (.node default .leaf (.node 194 .leaf .leaf)) (.node 162 .leaf (.node 226 .leaf .leaf))) (.node 146 (.node default .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf)))) (.node 138 (.node default (.node default .leaf (.node 202 .leaf .leaf)) (.node 170 .leaf (.node 234 .leaf .leaf))) (.node 154 (.node default .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf))))) (.node 134 (.node default (.node default (.node default .leaf (.node 198 .leaf .leaf)) (.node 166 .leaf (.node 230 .leaf .leaf))) (.node 150 (.node default .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf)))) (.node 142 (.node default (.node default .leaf (.node 206 .leaf .leaf)) (.node 174 .leaf (.node 238 .leaf .leaf))) (.node 158 (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf)))))) (.node 132 (.node default (.node default (.node default (.node default .leaf (.node 196 .leaf .leaf)) (.node 164 .leaf (.node 228 .leaf .leaf))) (.node 148 (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf)))) (.node 140 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 172 .leaf (.node 236 .leaf .leaf))) (.node 156 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))))) (.node 136 (.node default (.node default (.node default .leaf (.node 200 .leaf .leaf)) (.node 168 .leaf (.node 232 .leaf .leaf))) (.node 152 (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf)))) (.node 144 (.node default (.node default .leaf (.node 208 .leaf .leaf)) (.node 176 .leaf (.node 240 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))))))), 128) .leaf .leaf)) (.node ((.node 65 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 193 .leaf .leaf)) (.node 97 .leaf (.node 225 .leaf .leaf))) (.node 81 (.node default .leaf (.node 209 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf)))) (.node 73 (.node default (.node default .leaf (.node 201 .leaf .leaf)) (.node 105 .leaf (.node 233 .leaf .leaf))) (.node 89 (.node default .leaf (.node 217 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf))))) (.node 69 (.node default (.node default (.node default .leaf (.node 197 .leaf .leaf)) (.node 101 .leaf (.node 229 .leaf .leaf))) (.node 85 (.node default .leaf (.node 213 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf)))) (.node 77 (.node default (.node default .leaf (.node 205 .leaf .leaf)) (.node 109 .leaf (.node 237 .leaf .leaf))) (.node 93 (.node default .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf)))))) (.node 67 (.node default (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 99 .leaf (.node 227 .leaf .leaf))) (.node 83 (.node default .leaf (.node 211 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf)))) (.node 75 (.node default (.node default .leaf (.node 203 .leaf .leaf)) (.node 107 .leaf (.node 235 .leaf .leaf))) (.node 91 (.node default .leaf (.node 219 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf))))) (.node 71 (.node default (.node default (.node default .leaf (.node 199 .leaf .leaf)) (.node 103 .leaf (.node 231 .leaf .leaf))) (.node 87 (.node default .leaf (.node 215 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf)))) (.node 79 (.node default (.node default .leaf (.node 207 .leaf .leaf)) (.node 111 .leaf (.node 239 .leaf .leaf))) (.node 95 (.node default .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))))))) (.node 66 (.node default (.node default (.node default (.node default (.node default .leaf (.node 194 .leaf .leaf)) (.node 98 .leaf (.node 226 .leaf .leaf))) (.node 82 (.node default .leaf (.node 210 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf)))) (.node 74 (.node default (.node default .leaf (.node 202 .leaf .leaf)) (.node 106 .leaf (.node 234 .leaf .leaf))) (.node 90 (.node default .leaf (.node 218 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf))))) (.node 70 (.node default (.node default (.node default .leaf (.node 198 .leaf .leaf)) (.node 102 .leaf (.node 230 .leaf .leaf))) (.node 86 (.node default .leaf (.node 214 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf)))) (.node 78 (.node default (.node default .leaf (.node 206 .leaf .leaf)) (.node 110 .leaf (.node 238 .leaf .leaf))) (.node 94 (.node default .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf)))))) (.node 68 (.node default (.node default (.node default (.node default .leaf (.node 196 .leaf .leaf)) (.node 100 .leaf (.node 228 .leaf .leaf))) (.node 84 (.node default .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf)))) (.node 76 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 108 .leaf (.node 236 .leaf .leaf))) (.node 92 (.node default .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))))) (.node 72 (.node default (.node default (.node default .leaf (.node 200 .leaf .leaf)) (.node 104 .leaf (.node 232 .leaf .leaf))) (.node 88 (.node default .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf)))) (.node 80 (.node default (.node default .leaf (.node 208 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))))))), 128) .leaf (.node ((.node 193 (.node default (.node default (.node default (.node default (.node default .leaf (.node 225 .leaf .leaf)) (.node 209 .leaf (.node 241 .leaf .leaf))) (.node 201 (.node default .leaf (.node 233 .leaf .leaf)) (.node 217 .leaf (.node 249 .leaf .leaf)))) (.node 197 (.node default (.node default .leaf (.node 229 .leaf .leaf)) (.node 213 .leaf (.node 245 .leaf .leaf))) (.node 205 (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))))) (.node 195 (.node default (.node default (.node default .leaf (.node 227 .leaf .leaf)) (.node 211 .leaf (.node 243 .leaf .leaf))) (.node 203 (.node default .leaf (.node 235 .leaf .leaf)) (.node 219 .leaf (.node 251 .leaf .leaf)))) (.node 199 (.node default (.node default .leaf (.node 231 .leaf .leaf)) (.node 215 .leaf (.node 247 .leaf .leaf))) (.node 207 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))))) (.node 194 (.node default (.node default (.node default (.node default .leaf (.node 226 .leaf .leaf)) (.node 210 .leaf (.node 242 .leaf .leaf))) (.node 202 (.node default .leaf (.node 234 .leaf .leaf)) (.node 218 .leaf (.node 250 .leaf .leaf)))) (.node 198 (.node default (.node default .leaf (.node 230 .leaf .leaf)) (.node 214 .leaf (.node 246 .leaf .leaf))) (.node 206 (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))))) (.node 196 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 204 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 200 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf))) (.node ((.node 33 (.node default (.node default (.node default (.node default (.node default .leaf (.node 225 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 41 (.node default .leaf (.node 233 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 37 (.node default (.node default .leaf (.node 229 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 45 (.node default .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 35 (.node default (.node default (.node default .leaf (.node 227 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 43 (.node default .leaf (.node 235 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 39 (.node default (.node default .leaf (.node 231 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 47 (.node default .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 34 (.node default (.node default (.node default (.node default .leaf (.node 226 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 42 (.node default .leaf (.node 234 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 38 (.node default (.node default .leaf (.node 230 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 46 (.node default .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 36 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 44 (.node default .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 40 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) (.node default .leaf (.node ((.node 161 (.node default (.node default (.node default (.node default (.node default .leaf (.node 225 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 169 (.node default .leaf (.node 233 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 165 (.node default (.node default .leaf (.node 229 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 173 (.node default .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 163 (.node default (.node default (.node default .leaf (.node 227 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 171 (.node default .leaf (.node 235 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 167 (.node default (.node default .leaf (.node 231 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 175 (.node default .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 162 (.node default (.node default (.node default (.node default .leaf (.node 226 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 170 (.node default .leaf (.node 234 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 166 (.node default (.node default .leaf (.node 230 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 174 (.node default .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 164 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 172 (.node default .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 168 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 97 (.node default (.node default (.node default (.node default (.node default .leaf (.node 225 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 105 (.node default .leaf (.node 233 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 101 (.node default (.node default .leaf (.node 229 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 109 (.node default .leaf (.node 237 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 99 (.node default (.node default (.node default .leaf (.node 227 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 107 (.node default .leaf (.node 235 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 103 (.node default (.node default .leaf (.node 231 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 111 (.node default .leaf (.node 239 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 98 (.node default (.node default (.node default (.node default .leaf (.node 226 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 106 (.node default .leaf (.node 234 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 102 (.node default (.node default .leaf (.node 230 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 110 (.node default .leaf (.node 238 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 100 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 108 (.node default .leaf (.node 236 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 104 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf (.node ((.node 225 (.node default (.node default (.node default (.node default .leaf (.node 241 .leaf .leaf)) (.node 233 .leaf (.node 249 .leaf .leaf))) (.node 229 (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf)))) (.node 227 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 235 .leaf (.node 251 .leaf .leaf))) (.node 231 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))))) (.node 226 (.node default (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 234 .leaf (.node 250 .leaf .leaf))) (.node 230 (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf)))) (.node 228 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 236 .leaf (.node 252 .leaf .leaf))) (.node 232 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf)))) (.node ((.node 17 (.node default (.node default (.node default (.node default (.node default .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 25 (.node default .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 21 (.node default (.node default .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 29 (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 19 (.node default (.node default (.node default .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 27 (.node default .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 23 (.node default (.node default .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 31 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 18 (.node default (.node default (.node default (.node default .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 26 (.node default .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 22 (.node default (.node default .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 30 (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 20 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 28 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 24 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 32 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) (.node default (.node default .leaf (.node ((.node 145 (.node default (.node default (.node default (.node default (.node default .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 153 (.node default .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 149 (.node default (.node default .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 157 (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 147 (.node default (.node default (.node default .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 155 (.node default .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 151 (.node default (.node default .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 159 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 146 (.node default (.node default (.node default (.node default .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 154 (.node default .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 150 (.node default (.node default .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 158 (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 148 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 156 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 152 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 81 (.node default (.node default (.node default (.node default (.node default .leaf (.node 209 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 89 (.node default .leaf (.node 217 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 85 (.node default (.node default .leaf (.node 213 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 93 (.node default .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 83 (.node default (.node default (.node default .leaf (.node 211 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 91 (.node default .leaf (.node 219 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 87 (.node default (.node default .leaf (.node 215 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 95 (.node default .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 82 (.node default (.node default (.node default (.node default .leaf (.node 210 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 90 (.node default .leaf (.node 218 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 86 (.node default (.node default .leaf (.node 214 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 94 (.node default .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 84 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 92 (.node default .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 88 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf (.node ((.node 209 (.node default (.node default (.node default (.node default .leaf (.node 241 .leaf .leaf)) (.node 217 .leaf (.node 249 .leaf .leaf))) (.node 213 (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf)))) (.node 211 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 219 .leaf (.node 251 .leaf .leaf))) (.node 215 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))))) (.node 210 (.node default (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 218 .leaf (.node 250 .leaf .leaf))) (.node 214 (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf)))) (.node 212 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf))) (.node 216 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf))) (.node ((.node 49 (.node default (.node default (.node default (.node default (.node default .leaf (.node 177 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 57 (.node default .leaf (.node 185 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 53 (.node default (.node default .leaf (.node 181 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 61 (.node default .leaf (.node 189 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 51 (.node default (.node default (.node default .leaf (.node 179 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 59 (.node default .leaf (.node 187 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 55 (.node default (.node default .leaf (.node 183 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 63 (.node default .leaf (.node 191 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 50 (.node default (.node default (.node default (.node default .leaf (.node 178 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 58 (.node default .leaf (.node 186 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 54 (.node default (.node default .leaf (.node 182 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 62 (.node default .leaf (.node 190 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 52 (.node default (.node default (.node default .leaf (.node 180 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 60 (.node default .leaf (.node 188 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 56 (.node default (.node default .leaf (.node 184 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) (.node default .leaf (.node ((.node 177 (.node default (.node default (.node default (.node default .leaf (.node 241 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf))) (.node 181 (.node default .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf)))) (.node 179 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf))) (.node 183 (.node default .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))))) (.node 178 (.node default (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf))) (.node 182 (.node default .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf)))) (.node 180 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 184 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf)) (.node ((.node 113 (.node default (.node default (.node default (.node default .leaf (.node 241 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf))) (.node 117 (.node default .leaf (.node 245 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf)))) (.node 115 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf))) (.node 119 (.node default .leaf (.node 247 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))))) (.node 114 (.node default (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf))) (.node 118 (.node default .leaf (.node 246 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf)))) (.node 116 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 120 (.node default .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf (.node ((.node 241 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 245 .leaf (.node 253 .leaf .leaf))) (.node 243 (.node default .leaf (.node 251 .leaf .leaf)) (.node 247 .leaf (.node 255 .leaf .leaf)))) (.node 242 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 246 .leaf (.node 254 .leaf .leaf))) (.node 244 (.node default .leaf (.node 252 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))))) (.node ((.node 9 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 11 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 10 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 12 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default .leaf (.node ((.node 137 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 139 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 138 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 140 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 73 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 75 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 74 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 76 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 201 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 203 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 202 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 204 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 41 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 43 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 42 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 44 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 169 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 171 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 170 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 172 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 105 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 107 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 106 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 108 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 233 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 235 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 234 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 236 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 25 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 27 (.node default .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 26 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 28 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 153 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 155 (.node default .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 154 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 156 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 89 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 91 (.node default .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 90 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 92 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 217 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 219 (.node default .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 218 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 220 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 57 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 59 (.node default .leaf (.node 251 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 58 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 60 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 185 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 187 (.node default .leaf (.node 251 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 186 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 188 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 121 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 123 (.node default .leaf (.node 251 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 122 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 124 (.node default .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 249 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 251 .leaf (.node 255 .leaf .leaf))) (.node 250 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))))) (.node ((.node 5 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 7 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 6 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 8 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default (.node default .leaf (.node ((.node 133 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 135 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 134 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 136 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 69 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 71 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 70 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 72 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 197 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 199 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 198 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 200 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 37 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 39 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 38 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 40 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 165 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 167 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 166 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 168 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 101 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 103 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 102 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 104 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 229 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 231 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 230 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 232 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 21 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 23 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 22 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 24 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 149 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 151 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 150 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 152 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 85 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 87 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 86 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 88 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 213 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 215 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 214 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 216 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 53 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 55 (.node default .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 54 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 56 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 181 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 183 (.node default .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 182 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 184 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 117 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 119 (.node default .leaf (.node 247 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 118 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 120 (.node default .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 245 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 247 .leaf (.node 255 .leaf .leaf))) (.node 246 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))))) (.node ((.node 13 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 15 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 14 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default .leaf (.node ((.node 141 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 143 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 142 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 77 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 79 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 78 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 205 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 207 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 206 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 45 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 47 (.node default .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 46 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 173 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 175 (.node default .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 174 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 109 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 111 (.node default .leaf (.node 239 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 110 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 237 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))) (.node 238 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 29 (.node default (.node default (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 31 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 30 (.node default (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 32 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 157 (.node default (.node default (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 159 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 158 (.node default (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 93 (.node default (.node default (.node default .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 95 (.node default .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 94 (.node default (.node default .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 221 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))) (.node 222 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 61 (.node default (.node default (.node default .leaf (.node 189 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 63 (.node default .leaf (.node 191 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 62 (.node default (.node default .leaf (.node 190 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 189 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))) (.node 190 (.node default .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 125 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))) (.node 126 (.node default .leaf (.node 254 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 253 (.node default .leaf (.node 255 .leaf .leaf)) (.node 254 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))))) (.node ((.node 3 (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 51 .leaf (.node 243 .leaf .leaf))) (.node 15 (.node default .leaf (.node 207 .leaf .leaf)) (.node 63 .leaf (.node 255 .leaf .leaf)))) (.node 12 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 60 .leaf (.node 252 .leaf .leaf))) (.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 131 (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 143 (.node default .leaf (.node 207 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 140 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 67 (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 79 (.node default .leaf (.node 207 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 76 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 195 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 207 .leaf (.node 255 .leaf .leaf))) (.node 204 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 35 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 47 .leaf (.node 255 .leaf .leaf))) (.node 44 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 163 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 175 .leaf (.node 255 .leaf .leaf))) (.node 172 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 99 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 111 .leaf (.node 255 .leaf .leaf))) (.node 108 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 227 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))) (.node 236 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 19 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 31 .leaf (.node 255 .leaf .leaf))) (.node 28 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) (.node default (.node default .leaf (.node ((.node 147 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 159 .leaf (.node 255 .leaf .leaf))) (.node 156 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 83 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 95 .leaf (.node 255 .leaf .leaf))) (.node 92 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 211 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))) (.node 220 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 51 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 63 .leaf (.node 255 .leaf .leaf))) (.node 60 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 179 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))) (.node 188 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 115 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))) (.node 124 (.node default .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 243 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 11 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 139 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 75 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 203 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 43 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 171 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 107 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 235 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 27 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 155 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 91 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 219 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 59 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 187 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 123 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 251 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 7 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default (.node default .leaf (.node ((.node 135 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 71 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 199 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 39 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 167 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 103 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 231 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 23 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 151 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 87 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 215 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 55 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 183 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 119 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 247 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 15 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 143 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 79 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 207 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 47 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 175 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 111 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 239 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 31 (.node default .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 159 (.node default .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 95 (.node default .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 223 (.node default .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 63 (.node default .leaf (.node 255 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 191 (.node default .leaf (.node 255 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 127 (.node default .leaf (.node 255 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 255 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))))))) (.node ((.node 2 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 14 .leaf (.node 254 .leaf .leaf))) (.node 12 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 130 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 142 .leaf (.node 254 .leaf .leaf))) (.node 140 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 66 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 78 .leaf (.node 254 .leaf .leaf))) (.node 76 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 194 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 206 .leaf (.node 254 .leaf .leaf))) (.node 204 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 34 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 46 .leaf (.node 254 .leaf .leaf))) (.node 44 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 162 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 174 .leaf (.node 254 .leaf .leaf))) (.node 172 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 98 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 110 .leaf (.node 254 .leaf .leaf))) (.node 108 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 226 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 236 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 18 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 30 .leaf (.node 254 .leaf .leaf))) (.node 28 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) (.node default (.node default .leaf (.node ((.node 146 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 158 .leaf (.node 254 .leaf .leaf))) (.node 156 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 82 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 94 .leaf (.node 254 .leaf .leaf))) (.node 92 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 210 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 220 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 50 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 62 .leaf (.node 254 .leaf .leaf))) (.node 60 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 178 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 188 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 114 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 124 (.node default .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 242 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 10 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 138 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 74 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 202 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 42 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 170 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 106 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 234 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 26 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 154 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 90 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 218 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 58 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 186 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 122 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 250 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 6 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default (.node default .leaf (.node ((.node 134 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 70 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 198 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 38 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 166 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 102 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 230 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 22 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 150 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 86 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 214 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 54 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 182 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 118 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 246 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 14 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 142 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 78 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 206 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 46 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 174 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 110 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 238 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 30 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 158 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 94 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 222 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 62 (.node default .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 190 (.node default .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 126 (.node default .leaf (.node 254 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 254 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))))))) (.node ((.node 4 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 12 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 8 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 132 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 140 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 136 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 68 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 76 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 72 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 196 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 204 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 200 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 36 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 44 (.node default .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 40 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 164 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 172 (.node default .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 168 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 100 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 108 (.node default .leaf (.node 236 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 104 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 228 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 236 .leaf (.node 252 .leaf .leaf))) (.node 232 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 20 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 28 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 24 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 32 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 148 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 156 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 152 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 84 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 92 (.node default .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 88 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 212 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf))) (.node 216 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 52 (.node default (.node default (.node default .leaf (.node 180 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 60 (.node default .leaf (.node 188 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 56 (.node default (.node default .leaf (.node 184 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 180 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 184 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 116 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 120 (.node default .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 244 (.node default .leaf (.node 252 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 12 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 140 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 76 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 204 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 44 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 172 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 108 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 236 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 28 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 156 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 92 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 220 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 60 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 188 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 124 (.node default .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 252 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))))) (.node ((.node 8 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default (.node default .leaf (.node ((.node 136 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 72 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 200 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 40 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 168 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 104 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 232 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 24 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 152 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 88 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 216 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 56 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 184 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 120 (.node default .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 248 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))))) (.node ((.node 16 (.node default (.node default (.node default .leaf (.node 144 .leaf .leaf)) (.node 80 .leaf (.node 208 .leaf .leaf))) (.node 48 (.node default .leaf (.node 176 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf)))) (.node 32 (.node default (.node default .leaf (.node 160 .leaf .leaf)) (.node 96 .leaf (.node 224 .leaf .leaf))) (.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default .leaf (.node ((.node 144 (.node default (.node default .leaf (.node 208 .leaf .leaf)) (.node 176 .leaf (.node 240 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 80 (.node default (.node default .leaf (.node 208 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 240 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))) (.node ((.node 32 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 224 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))) (.node ((.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 192 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)) (.node ((.node 128 .leaf (.node 256 .leaf .leaf)), 2) .leaf (.node ((.node 256 .leaf .leaf), 1) .leaf .leaf)))))))))

private def a9LowTbl : BTree (BTree ℕ × ℕ) :=
  (.node default (.node default (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 129 (.node default (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 385 .leaf .leaf)) (.node 193 .leaf (.node 449 .leaf .leaf))) (.node 161 (.node default .leaf (.node 417 .leaf .leaf)) (.node 225 .leaf (.node 481 .leaf .leaf)))) (.node 145 (.node default (.node default .leaf (.node 401 .leaf .leaf)) (.node 209 .leaf (.node 465 .leaf .leaf))) (.node 177 (.node default .leaf (.node 433 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))))) (.node 137 (.node default (.node default (.node default .leaf (.node 393 .leaf .leaf)) (.node 201 .leaf (.node 457 .leaf .leaf))) (.node 169 (.node default .leaf (.node 425 .leaf .leaf)) (.node 233 .leaf (.node 489 .leaf .leaf)))) (.node 153 (.node default (.node default .leaf (.node 409 .leaf .leaf)) (.node 217 .leaf (.node 473 .leaf .leaf))) (.node 185 (.node default .leaf (.node 441 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))))) (.node 133 (.node default (.node default (.node default (.node default .leaf (.node 389 .leaf .leaf)) (.node 197 .leaf (.node 453 .leaf .leaf))) (.node 165 (.node default .leaf (.node 421 .leaf .leaf)) (.node 229 .leaf (.node 485 .leaf .leaf)))) (.node 149 (.node default (.node default .leaf (.node 405 .leaf .leaf)) (.node 213 .leaf (.node 469 .leaf .leaf))) (.node 181 (.node default .leaf (.node 437 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))))) (.node 141 (.node default (.node default (.node default .leaf (.node 397 .leaf .leaf)) (.node 205 .leaf (.node 461 .leaf .leaf))) (.node 173 (.node default .leaf (.node 429 .leaf .leaf)) (.node 237 .leaf (.node 493 .leaf .leaf)))) (.node 157 (.node default (.node default .leaf (.node 413 .leaf .leaf)) (.node 221 .leaf (.node 477 .leaf .leaf))) (.node 189 (.node default .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))))) (.node 131 (.node default (.node default (.node default (.node default (.node default .leaf (.node 387 .leaf .leaf)) (.node 195 .leaf (.node 451 .leaf .leaf))) (.node 163 (.node default .leaf (.node 419 .leaf .leaf)) (.node 227 .leaf (.node 483 .leaf .leaf)))) (.node 147 (.node default (.node default .leaf (.node 403 .leaf .leaf)) (.node 211 .leaf (.node 467 .leaf .leaf))) (.node 179 (.node default .leaf (.node 435 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))))) (.node 139 (.node default (.node default (.node default .leaf (.node 395 .leaf .leaf)) (.node 203 .leaf (.node 459 .leaf .leaf))) (.node 171 (.node default .leaf (.node 427 .leaf .leaf)) (.node 235 .leaf (.node 491 .leaf .leaf)))) (.node 155 (.node default (.node default .leaf (.node 411 .leaf .leaf)) (.node 219 .leaf (.node 475 .leaf .leaf))) (.node 187 (.node default .leaf (.node 443 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))))) (.node 135 (.node default (.node default (.node default (.node default .leaf (.node 391 .leaf .leaf)) (.node 199 .leaf (.node 455 .leaf .leaf))) (.node 167 (.node default .leaf (.node 423 .leaf .leaf)) (.node 231 .leaf (.node 487 .leaf .leaf)))) (.node 151 (.node default (.node default .leaf (.node 407 .leaf .leaf)) (.node 215 .leaf (.node 471 .leaf .leaf))) (.node 183 (.node default .leaf (.node 439 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))))) (.node 143 (.node default (.node default (.node default .leaf (.node 399 .leaf .leaf)) (.node 207 .leaf (.node 463 .leaf .leaf))) (.node 175 (.node default .leaf (.node 431 .leaf .leaf)) (.node 239 .leaf (.node 495 .leaf .leaf)))) (.node 159 (.node default (.node default .leaf (.node 415 .leaf .leaf)) (.node 223 .leaf (.node 479 .leaf .leaf))) (.node 191 (.node default .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))))) (.node 130 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 386 .leaf .leaf)) (.node 194 .leaf (.node 450 .leaf .leaf))) (.node 162 (.node default .leaf (.node 418 .leaf .leaf)) (.node 226 .leaf (.node 482 .leaf .leaf)))) (.node 146 (.node default (.node default .leaf (.node 402 .leaf .leaf)) (.node 210 .leaf (.node 466 .leaf .leaf))) (.node 178 (.node default .leaf (.node 434 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))))) (.node 138 (.node default (.node default (.node default .leaf (.node 394 .leaf .leaf)) (.node 202 .leaf (.node 458 .leaf .leaf))) (.node 170 (.node default .leaf (.node 426 .leaf .leaf)) (.node 234 .leaf (.node 490 .leaf .leaf)))) (.node 154 (.node default (.node default .leaf (.node 410 .leaf .leaf)) (.node 218 .leaf (.node 474 .leaf .leaf))) (.node 186 (.node default .leaf (.node 442 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))))) (.node 134 (.node default (.node default (.node default (.node default .leaf (.node 390 .leaf .leaf)) (.node 198 .leaf (.node 454 .leaf .leaf))) (.node 166 (.node default .leaf (.node 422 .leaf .leaf)) (.node 230 .leaf (.node 486 .leaf .leaf)))) (.node 150 (.node default (.node default .leaf (.node 406 .leaf .leaf)) (.node 214 .leaf (.node 470 .leaf .leaf))) (.node 182 (.node default .leaf (.node 438 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))))) (.node 142 (.node default (.node default (.node default .leaf (.node 398 .leaf .leaf)) (.node 206 .leaf (.node 462 .leaf .leaf))) (.node 174 (.node default .leaf (.node 430 .leaf .leaf)) (.node 238 .leaf (.node 494 .leaf .leaf)))) (.node 158 (.node default (.node default .leaf (.node 414 .leaf .leaf)) (.node 222 .leaf (.node 478 .leaf .leaf))) (.node 190 (.node default .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))))) (.node 132 (.node default (.node default (.node default (.node default (.node default .leaf (.node 388 .leaf .leaf)) (.node 196 .leaf (.node 452 .leaf .leaf))) (.node 164 (.node default .leaf (.node 420 .leaf .leaf)) (.node 228 .leaf (.node 484 .leaf .leaf)))) (.node 148 (.node default (.node default .leaf (.node 404 .leaf .leaf)) (.node 212 .leaf (.node 468 .leaf .leaf))) (.node 180 (.node default .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))))) (.node 140 (.node default (.node default (.node default .leaf (.node 396 .leaf .leaf)) (.node 204 .leaf (.node 460 .leaf .leaf))) (.node 172 (.node default .leaf (.node 428 .leaf .leaf)) (.node 236 .leaf (.node 492 .leaf .leaf)))) (.node 156 (.node default (.node default .leaf (.node 412 .leaf .leaf)) (.node 220 .leaf (.node 476 .leaf .leaf))) (.node 188 (.node default .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))))) (.node 136 (.node default (.node default (.node default (.node default .leaf (.node 392 .leaf .leaf)) (.node 200 .leaf (.node 456 .leaf .leaf))) (.node 168 (.node default .leaf (.node 424 .leaf .leaf)) (.node 232 .leaf (.node 488 .leaf .leaf)))) (.node 152 (.node default (.node default .leaf (.node 408 .leaf .leaf)) (.node 216 .leaf (.node 472 .leaf .leaf))) (.node 184 (.node default .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))))) (.node 144 (.node default (.node default (.node default .leaf (.node 400 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf))) (.node 176 (.node default .leaf (.node 432 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf)))) (.node 160 (.node default (.node default .leaf (.node 416 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))))), 256) .leaf .leaf)) (.node ((.node 65 (.node default (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 321 .leaf .leaf)) (.node 193 .leaf (.node 449 .leaf .leaf))) (.node 97 (.node default .leaf (.node 353 .leaf .leaf)) (.node 225 .leaf (.node 481 .leaf .leaf)))) (.node 81 (.node default (.node default .leaf (.node 337 .leaf .leaf)) (.node 209 .leaf (.node 465 .leaf .leaf))) (.node 113 (.node default .leaf (.node 369 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))))) (.node 73 (.node default (.node default (.node default .leaf (.node 329 .leaf .leaf)) (.node 201 .leaf (.node 457 .leaf .leaf))) (.node 105 (.node default .leaf (.node 361 .leaf .leaf)) (.node 233 .leaf (.node 489 .leaf .leaf)))) (.node 89 (.node default (.node default .leaf (.node 345 .leaf .leaf)) (.node 217 .leaf (.node 473 .leaf .leaf))) (.node 121 (.node default .leaf (.node 377 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))))) (.node 69 (.node default (.node default (.node default (.node default .leaf (.node 325 .leaf .leaf)) (.node 197 .leaf (.node 453 .leaf .leaf))) (.node 101 (.node default .leaf (.node 357 .leaf .leaf)) (.node 229 .leaf (.node 485 .leaf .leaf)))) (.node 85 (.node default (.node default .leaf (.node 341 .leaf .leaf)) (.node 213 .leaf (.node 469 .leaf .leaf))) (.node 117 (.node default .leaf (.node 373 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))))) (.node 77 (.node default (.node default (.node default .leaf (.node 333 .leaf .leaf)) (.node 205 .leaf (.node 461 .leaf .leaf))) (.node 109 (.node default .leaf (.node 365 .leaf .leaf)) (.node 237 .leaf (.node 493 .leaf .leaf)))) (.node 93 (.node default (.node default .leaf (.node 349 .leaf .leaf)) (.node 221 .leaf (.node 477 .leaf .leaf))) (.node 125 (.node default .leaf (.node 381 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))))) (.node 67 (.node default (.node default (.node default (.node default (.node default .leaf (.node 323 .leaf .leaf)) (.node 195 .leaf (.node 451 .leaf .leaf))) (.node 99 (.node default .leaf (.node 355 .leaf .leaf)) (.node 227 .leaf (.node 483 .leaf .leaf)))) (.node 83 (.node default (.node default .leaf (.node 339 .leaf .leaf)) (.node 211 .leaf (.node 467 .leaf .leaf))) (.node 115 (.node default .leaf (.node 371 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))))) (.node 75 (.node default (.node default (.node default .leaf (.node 331 .leaf .leaf)) (.node 203 .leaf (.node 459 .leaf .leaf))) (.node 107 (.node default .leaf (.node 363 .leaf .leaf)) (.node 235 .leaf (.node 491 .leaf .leaf)))) (.node 91 (.node default (.node default .leaf (.node 347 .leaf .leaf)) (.node 219 .leaf (.node 475 .leaf .leaf))) (.node 123 (.node default .leaf (.node 379 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))))) (.node 71 (.node default (.node default (.node default (.node default .leaf (.node 327 .leaf .leaf)) (.node 199 .leaf (.node 455 .leaf .leaf))) (.node 103 (.node default .leaf (.node 359 .leaf .leaf)) (.node 231 .leaf (.node 487 .leaf .leaf)))) (.node 87 (.node default (.node default .leaf (.node 343 .leaf .leaf)) (.node 215 .leaf (.node 471 .leaf .leaf))) (.node 119 (.node default .leaf (.node 375 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))))) (.node 79 (.node default (.node default (.node default .leaf (.node 335 .leaf .leaf)) (.node 207 .leaf (.node 463 .leaf .leaf))) (.node 111 (.node default .leaf (.node 367 .leaf .leaf)) (.node 239 .leaf (.node 495 .leaf .leaf)))) (.node 95 (.node default (.node default .leaf (.node 351 .leaf .leaf)) (.node 223 .leaf (.node 479 .leaf .leaf))) (.node 127 (.node default .leaf (.node 383 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))))) (.node 66 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 322 .leaf .leaf)) (.node 194 .leaf (.node 450 .leaf .leaf))) (.node 98 (.node default .leaf (.node 354 .leaf .leaf)) (.node 226 .leaf (.node 482 .leaf .leaf)))) (.node 82 (.node default (.node default .leaf (.node 338 .leaf .leaf)) (.node 210 .leaf (.node 466 .leaf .leaf))) (.node 114 (.node default .leaf (.node 370 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))))) (.node 74 (.node default (.node default (.node default .leaf (.node 330 .leaf .leaf)) (.node 202 .leaf (.node 458 .leaf .leaf))) (.node 106 (.node default .leaf (.node 362 .leaf .leaf)) (.node 234 .leaf (.node 490 .leaf .leaf)))) (.node 90 (.node default (.node default .leaf (.node 346 .leaf .leaf)) (.node 218 .leaf (.node 474 .leaf .leaf))) (.node 122 (.node default .leaf (.node 378 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))))) (.node 70 (.node default (.node default (.node default (.node default .leaf (.node 326 .leaf .leaf)) (.node 198 .leaf (.node 454 .leaf .leaf))) (.node 102 (.node default .leaf (.node 358 .leaf .leaf)) (.node 230 .leaf (.node 486 .leaf .leaf)))) (.node 86 (.node default (.node default .leaf (.node 342 .leaf .leaf)) (.node 214 .leaf (.node 470 .leaf .leaf))) (.node 118 (.node default .leaf (.node 374 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))))) (.node 78 (.node default (.node default (.node default .leaf (.node 334 .leaf .leaf)) (.node 206 .leaf (.node 462 .leaf .leaf))) (.node 110 (.node default .leaf (.node 366 .leaf .leaf)) (.node 238 .leaf (.node 494 .leaf .leaf)))) (.node 94 (.node default (.node default .leaf (.node 350 .leaf .leaf)) (.node 222 .leaf (.node 478 .leaf .leaf))) (.node 126 (.node default .leaf (.node 382 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))))) (.node 68 (.node default (.node default (.node default (.node default (.node default .leaf (.node 324 .leaf .leaf)) (.node 196 .leaf (.node 452 .leaf .leaf))) (.node 100 (.node default .leaf (.node 356 .leaf .leaf)) (.node 228 .leaf (.node 484 .leaf .leaf)))) (.node 84 (.node default (.node default .leaf (.node 340 .leaf .leaf)) (.node 212 .leaf (.node 468 .leaf .leaf))) (.node 116 (.node default .leaf (.node 372 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))))) (.node 76 (.node default (.node default (.node default .leaf (.node 332 .leaf .leaf)) (.node 204 .leaf (.node 460 .leaf .leaf))) (.node 108 (.node default .leaf (.node 364 .leaf .leaf)) (.node 236 .leaf (.node 492 .leaf .leaf)))) (.node 92 (.node default (.node default .leaf (.node 348 .leaf .leaf)) (.node 220 .leaf (.node 476 .leaf .leaf))) (.node 124 (.node default .leaf (.node 380 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))))) (.node 72 (.node default (.node default (.node default (.node default .leaf (.node 328 .leaf .leaf)) (.node 200 .leaf (.node 456 .leaf .leaf))) (.node 104 (.node default .leaf (.node 360 .leaf .leaf)) (.node 232 .leaf (.node 488 .leaf .leaf)))) (.node 88 (.node default (.node default .leaf (.node 344 .leaf .leaf)) (.node 216 .leaf (.node 472 .leaf .leaf))) (.node 120 (.node default .leaf (.node 376 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))))) (.node 80 (.node default (.node default (.node default .leaf (.node 336 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf))) (.node 112 (.node default .leaf (.node 368 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf)))) (.node 96 (.node default (.node default .leaf (.node 352 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))))), 256) .leaf (.node ((.node 193 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 449 .leaf .leaf)) (.node 225 .leaf (.node 481 .leaf .leaf))) (.node 209 (.node default .leaf (.node 465 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf)))) (.node 201 (.node default (.node default .leaf (.node 457 .leaf .leaf)) (.node 233 .leaf (.node 489 .leaf .leaf))) (.node 217 (.node default .leaf (.node 473 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))))) (.node 197 (.node default (.node default (.node default .leaf (.node 453 .leaf .leaf)) (.node 229 .leaf (.node 485 .leaf .leaf))) (.node 213 (.node default .leaf (.node 469 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf)))) (.node 205 (.node default (.node default .leaf (.node 461 .leaf .leaf)) (.node 237 .leaf (.node 493 .leaf .leaf))) (.node 221 (.node default .leaf (.node 477 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))))) (.node 195 (.node default (.node default (.node default (.node default .leaf (.node 451 .leaf .leaf)) (.node 227 .leaf (.node 483 .leaf .leaf))) (.node 211 (.node default .leaf (.node 467 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf)))) (.node 203 (.node default (.node default .leaf (.node 459 .leaf .leaf)) (.node 235 .leaf (.node 491 .leaf .leaf))) (.node 219 (.node default .leaf (.node 475 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))))) (.node 199 (.node default (.node default (.node default .leaf (.node 455 .leaf .leaf)) (.node 231 .leaf (.node 487 .leaf .leaf))) (.node 215 (.node default .leaf (.node 471 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf)))) (.node 207 (.node default (.node default .leaf (.node 463 .leaf .leaf)) (.node 239 .leaf (.node 495 .leaf .leaf))) (.node 223 (.node default .leaf (.node 479 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))))) (.node 194 (.node default (.node default (.node default (.node default (.node default .leaf (.node 450 .leaf .leaf)) (.node 226 .leaf (.node 482 .leaf .leaf))) (.node 210 (.node default .leaf (.node 466 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf)))) (.node 202 (.node default (.node default .leaf (.node 458 .leaf .leaf)) (.node 234 .leaf (.node 490 .leaf .leaf))) (.node 218 (.node default .leaf (.node 474 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))))) (.node 198 (.node default (.node default (.node default .leaf (.node 454 .leaf .leaf)) (.node 230 .leaf (.node 486 .leaf .leaf))) (.node 214 (.node default .leaf (.node 470 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf)))) (.node 206 (.node default (.node default .leaf (.node 462 .leaf .leaf)) (.node 238 .leaf (.node 494 .leaf .leaf))) (.node 222 (.node default .leaf (.node 478 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))))) (.node 196 (.node default (.node default (.node default (.node default .leaf (.node 452 .leaf .leaf)) (.node 228 .leaf (.node 484 .leaf .leaf))) (.node 212 (.node default .leaf (.node 468 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf)))) (.node 204 (.node default (.node default .leaf (.node 460 .leaf .leaf)) (.node 236 .leaf (.node 492 .leaf .leaf))) (.node 220 (.node default .leaf (.node 476 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))))) (.node 200 (.node default (.node default (.node default .leaf (.node 456 .leaf .leaf)) (.node 232 .leaf (.node 488 .leaf .leaf))) (.node 216 (.node default .leaf (.node 472 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf)))) (.node 208 (.node default (.node default .leaf (.node 464 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))) (.node 224 (.node default .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))))), 128) .leaf .leaf))) (.node ((.node 33 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 289 .leaf .leaf)) (.node 225 .leaf (.node 481 .leaf .leaf))) (.node 177 (.node default .leaf (.node 433 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf)))) (.node 41 (.node default (.node default .leaf (.node 297 .leaf .leaf)) (.node 233 .leaf (.node 489 .leaf .leaf))) (.node 185 (.node default .leaf (.node 441 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))))) (.node 37 (.node default (.node default (.node default .leaf (.node 293 .leaf .leaf)) (.node 229 .leaf (.node 485 .leaf .leaf))) (.node 181 (.node default .leaf (.node 437 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf)))) (.node 45 (.node default (.node default .leaf (.node 301 .leaf .leaf)) (.node 237 .leaf (.node 493 .leaf .leaf))) (.node 189 (.node default .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))))) (.node 35 (.node default (.node default (.node default (.node default .leaf (.node 291 .leaf .leaf)) (.node 227 .leaf (.node 483 .leaf .leaf))) (.node 179 (.node default .leaf (.node 435 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf)))) (.node 43 (.node default (.node default .leaf (.node 299 .leaf .leaf)) (.node 235 .leaf (.node 491 .leaf .leaf))) (.node 187 (.node default .leaf (.node 443 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))))) (.node 39 (.node default (.node default (.node default .leaf (.node 295 .leaf .leaf)) (.node 231 .leaf (.node 487 .leaf .leaf))) (.node 183 (.node default .leaf (.node 439 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf)))) (.node 47 (.node default (.node default .leaf (.node 303 .leaf .leaf)) (.node 239 .leaf (.node 495 .leaf .leaf))) (.node 191 (.node default .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))))) (.node 34 (.node default (.node default (.node default (.node default (.node default .leaf (.node 290 .leaf .leaf)) (.node 226 .leaf (.node 482 .leaf .leaf))) (.node 178 (.node default .leaf (.node 434 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf)))) (.node 42 (.node default (.node default .leaf (.node 298 .leaf .leaf)) (.node 234 .leaf (.node 490 .leaf .leaf))) (.node 186 (.node default .leaf (.node 442 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))))) (.node 38 (.node default (.node default (.node default .leaf (.node 294 .leaf .leaf)) (.node 230 .leaf (.node 486 .leaf .leaf))) (.node 182 (.node default .leaf (.node 438 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf)))) (.node 46 (.node default (.node default .leaf (.node 302 .leaf .leaf)) (.node 238 .leaf (.node 494 .leaf .leaf))) (.node 190 (.node default .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))))) (.node 36 (.node default (.node default (.node default (.node default .leaf (.node 292 .leaf .leaf)) (.node 228 .leaf (.node 484 .leaf .leaf))) (.node 180 (.node default .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf)))) (.node 44 (.node default (.node default .leaf (.node 300 .leaf .leaf)) (.node 236 .leaf (.node 492 .leaf .leaf))) (.node 188 (.node default .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))))) (.node 40 (.node default (.node default (.node default .leaf (.node 296 .leaf .leaf)) (.node 232 .leaf (.node 488 .leaf .leaf))) (.node 184 (.node default .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf)))) (.node 48 (.node default (.node default .leaf (.node 304 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))))), 128) (.node default .leaf (.node ((.node 161 (.node default (.node default (.node default (.node default (.node default .leaf (.node 481 .leaf .leaf)) (.node 433 .leaf (.node 497 .leaf .leaf))) (.node 169 (.node default .leaf (.node 489 .leaf .leaf)) (.node 441 .leaf (.node 505 .leaf .leaf)))) (.node 165 (.node default (.node default .leaf (.node 485 .leaf .leaf)) (.node 437 .leaf (.node 501 .leaf .leaf))) (.node 173 (.node default .leaf (.node 493 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))))) (.node 163 (.node default (.node default (.node default .leaf (.node 483 .leaf .leaf)) (.node 435 .leaf (.node 499 .leaf .leaf))) (.node 171 (.node default .leaf (.node 491 .leaf .leaf)) (.node 443 .leaf (.node 507 .leaf .leaf)))) (.node 167 (.node default (.node default .leaf (.node 487 .leaf .leaf)) (.node 439 .leaf (.node 503 .leaf .leaf))) (.node 175 (.node default .leaf (.node 495 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))))) (.node 162 (.node default (.node default (.node default (.node default .leaf (.node 482 .leaf .leaf)) (.node 434 .leaf (.node 498 .leaf .leaf))) (.node 170 (.node default .leaf (.node 490 .leaf .leaf)) (.node 442 .leaf (.node 506 .leaf .leaf)))) (.node 166 (.node default (.node default .leaf (.node 486 .leaf .leaf)) (.node 438 .leaf (.node 502 .leaf .leaf))) (.node 174 (.node default .leaf (.node 494 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))))) (.node 164 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 172 (.node default .leaf (.node 492 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 168 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 176 (.node default .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 97 (.node default (.node default (.node default (.node default (.node default .leaf (.node 481 .leaf .leaf)) (.node 369 .leaf (.node 497 .leaf .leaf))) (.node 105 (.node default .leaf (.node 489 .leaf .leaf)) (.node 377 .leaf (.node 505 .leaf .leaf)))) (.node 101 (.node default (.node default .leaf (.node 485 .leaf .leaf)) (.node 373 .leaf (.node 501 .leaf .leaf))) (.node 109 (.node default .leaf (.node 493 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))))) (.node 99 (.node default (.node default (.node default .leaf (.node 483 .leaf .leaf)) (.node 371 .leaf (.node 499 .leaf .leaf))) (.node 107 (.node default .leaf (.node 491 .leaf .leaf)) (.node 379 .leaf (.node 507 .leaf .leaf)))) (.node 103 (.node default (.node default .leaf (.node 487 .leaf .leaf)) (.node 375 .leaf (.node 503 .leaf .leaf))) (.node 111 (.node default .leaf (.node 495 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))))) (.node 98 (.node default (.node default (.node default (.node default .leaf (.node 482 .leaf .leaf)) (.node 370 .leaf (.node 498 .leaf .leaf))) (.node 106 (.node default .leaf (.node 490 .leaf .leaf)) (.node 378 .leaf (.node 506 .leaf .leaf)))) (.node 102 (.node default (.node default .leaf (.node 486 .leaf .leaf)) (.node 374 .leaf (.node 502 .leaf .leaf))) (.node 110 (.node default .leaf (.node 494 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))))) (.node 100 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 108 (.node default .leaf (.node 492 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 104 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 112 (.node default .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf (.node ((.node 225 (.node default (.node default (.node default (.node default (.node default .leaf (.node 481 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))) (.node 233 (.node default .leaf (.node 489 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))) (.node 229 (.node default (.node default .leaf (.node 485 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))) (.node 237 (.node default .leaf (.node 493 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))) (.node 227 (.node default (.node default (.node default .leaf (.node 483 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 235 (.node default .leaf (.node 491 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))) (.node 231 (.node default (.node default .leaf (.node 487 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))) (.node 239 (.node default .leaf (.node 495 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))) (.node 226 (.node default (.node default (.node default (.node default .leaf (.node 482 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 234 (.node default .leaf (.node 490 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))) (.node 230 (.node default (.node default .leaf (.node 486 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))) (.node 238 (.node default .leaf (.node 494 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))) (.node 228 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 236 (.node default .leaf (.node 492 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 232 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 240 (.node default .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf)))) (.node ((.node 17 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 273 .leaf .leaf)) (.node 209 .leaf (.node 465 .leaf .leaf))) (.node 177 (.node default .leaf (.node 433 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf)))) (.node 25 (.node default (.node default .leaf (.node 281 .leaf .leaf)) (.node 217 .leaf (.node 473 .leaf .leaf))) (.node 185 (.node default .leaf (.node 441 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))))) (.node 21 (.node default (.node default (.node default .leaf (.node 277 .leaf .leaf)) (.node 213 .leaf (.node 469 .leaf .leaf))) (.node 181 (.node default .leaf (.node 437 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf)))) (.node 29 (.node default (.node default .leaf (.node 285 .leaf .leaf)) (.node 221 .leaf (.node 477 .leaf .leaf))) (.node 189 (.node default .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))))) (.node 19 (.node default (.node default (.node default (.node default .leaf (.node 275 .leaf .leaf)) (.node 211 .leaf (.node 467 .leaf .leaf))) (.node 179 (.node default .leaf (.node 435 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf)))) (.node 27 (.node default (.node default .leaf (.node 283 .leaf .leaf)) (.node 219 .leaf (.node 475 .leaf .leaf))) (.node 187 (.node default .leaf (.node 443 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))))) (.node 23 (.node default (.node default (.node default .leaf (.node 279 .leaf .leaf)) (.node 215 .leaf (.node 471 .leaf .leaf))) (.node 183 (.node default .leaf (.node 439 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf)))) (.node 31 (.node default (.node default .leaf (.node 287 .leaf .leaf)) (.node 223 .leaf (.node 479 .leaf .leaf))) (.node 191 (.node default .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))))) (.node 18 (.node default (.node default (.node default (.node default (.node default .leaf (.node 274 .leaf .leaf)) (.node 210 .leaf (.node 466 .leaf .leaf))) (.node 178 (.node default .leaf (.node 434 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf)))) (.node 26 (.node default (.node default .leaf (.node 282 .leaf .leaf)) (.node 218 .leaf (.node 474 .leaf .leaf))) (.node 186 (.node default .leaf (.node 442 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))))) (.node 22 (.node default (.node default (.node default .leaf (.node 278 .leaf .leaf)) (.node 214 .leaf (.node 470 .leaf .leaf))) (.node 182 (.node default .leaf (.node 438 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf)))) (.node 30 (.node default (.node default .leaf (.node 286 .leaf .leaf)) (.node 222 .leaf (.node 478 .leaf .leaf))) (.node 190 (.node default .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))))) (.node 20 (.node default (.node default (.node default (.node default .leaf (.node 276 .leaf .leaf)) (.node 212 .leaf (.node 468 .leaf .leaf))) (.node 180 (.node default .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf)))) (.node 28 (.node default (.node default .leaf (.node 284 .leaf .leaf)) (.node 220 .leaf (.node 476 .leaf .leaf))) (.node 188 (.node default .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))))) (.node 24 (.node default (.node default (.node default .leaf (.node 280 .leaf .leaf)) (.node 216 .leaf (.node 472 .leaf .leaf))) (.node 184 (.node default .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf)))) (.node 32 (.node default (.node default .leaf (.node 288 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))))), 128) (.node default (.node default .leaf (.node ((.node 145 (.node default (.node default (.node default (.node default (.node default .leaf (.node 465 .leaf .leaf)) (.node 433 .leaf (.node 497 .leaf .leaf))) (.node 153 (.node default .leaf (.node 473 .leaf .leaf)) (.node 441 .leaf (.node 505 .leaf .leaf)))) (.node 149 (.node default (.node default .leaf (.node 469 .leaf .leaf)) (.node 437 .leaf (.node 501 .leaf .leaf))) (.node 157 (.node default .leaf (.node 477 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))))) (.node 147 (.node default (.node default (.node default .leaf (.node 467 .leaf .leaf)) (.node 435 .leaf (.node 499 .leaf .leaf))) (.node 155 (.node default .leaf (.node 475 .leaf .leaf)) (.node 443 .leaf (.node 507 .leaf .leaf)))) (.node 151 (.node default (.node default .leaf (.node 471 .leaf .leaf)) (.node 439 .leaf (.node 503 .leaf .leaf))) (.node 159 (.node default .leaf (.node 479 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))))) (.node 146 (.node default (.node default (.node default (.node default .leaf (.node 466 .leaf .leaf)) (.node 434 .leaf (.node 498 .leaf .leaf))) (.node 154 (.node default .leaf (.node 474 .leaf .leaf)) (.node 442 .leaf (.node 506 .leaf .leaf)))) (.node 150 (.node default (.node default .leaf (.node 470 .leaf .leaf)) (.node 438 .leaf (.node 502 .leaf .leaf))) (.node 158 (.node default .leaf (.node 478 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))))) (.node 148 (.node default (.node default (.node default .leaf (.node 468 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 156 (.node default .leaf (.node 476 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 152 (.node default (.node default .leaf (.node 472 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 160 (.node default .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 81 (.node default (.node default (.node default (.node default (.node default .leaf (.node 465 .leaf .leaf)) (.node 369 .leaf (.node 497 .leaf .leaf))) (.node 89 (.node default .leaf (.node 473 .leaf .leaf)) (.node 377 .leaf (.node 505 .leaf .leaf)))) (.node 85 (.node default (.node default .leaf (.node 469 .leaf .leaf)) (.node 373 .leaf (.node 501 .leaf .leaf))) (.node 93 (.node default .leaf (.node 477 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))))) (.node 83 (.node default (.node default (.node default .leaf (.node 467 .leaf .leaf)) (.node 371 .leaf (.node 499 .leaf .leaf))) (.node 91 (.node default .leaf (.node 475 .leaf .leaf)) (.node 379 .leaf (.node 507 .leaf .leaf)))) (.node 87 (.node default (.node default .leaf (.node 471 .leaf .leaf)) (.node 375 .leaf (.node 503 .leaf .leaf))) (.node 95 (.node default .leaf (.node 479 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))))) (.node 82 (.node default (.node default (.node default (.node default .leaf (.node 466 .leaf .leaf)) (.node 370 .leaf (.node 498 .leaf .leaf))) (.node 90 (.node default .leaf (.node 474 .leaf .leaf)) (.node 378 .leaf (.node 506 .leaf .leaf)))) (.node 86 (.node default (.node default .leaf (.node 470 .leaf .leaf)) (.node 374 .leaf (.node 502 .leaf .leaf))) (.node 94 (.node default .leaf (.node 478 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))))) (.node 84 (.node default (.node default (.node default .leaf (.node 468 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 92 (.node default .leaf (.node 476 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 88 (.node default (.node default .leaf (.node 472 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 96 (.node default .leaf (.node 480 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf (.node ((.node 209 (.node default (.node default (.node default (.node default (.node default .leaf (.node 465 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))) (.node 217 (.node default .leaf (.node 473 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))) (.node 213 (.node default (.node default .leaf (.node 469 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))) (.node 221 (.node default .leaf (.node 477 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))) (.node 211 (.node default (.node default (.node default .leaf (.node 467 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 219 (.node default .leaf (.node 475 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))) (.node 215 (.node default (.node default .leaf (.node 471 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))) (.node 223 (.node default .leaf (.node 479 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))) (.node 210 (.node default (.node default (.node default (.node default .leaf (.node 466 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 218 (.node default .leaf (.node 474 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))) (.node 214 (.node default (.node default .leaf (.node 470 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))) (.node 222 (.node default .leaf (.node 478 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))) (.node 212 (.node default (.node default (.node default .leaf (.node 468 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 220 (.node default .leaf (.node 476 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 216 (.node default (.node default .leaf (.node 472 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 224 (.node default .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf))) (.node ((.node 49 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 305 .leaf .leaf)) (.node 177 .leaf (.node 433 .leaf .leaf))) (.node 113 (.node default .leaf (.node 369 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf)))) (.node 57 (.node default (.node default .leaf (.node 313 .leaf .leaf)) (.node 185 .leaf (.node 441 .leaf .leaf))) (.node 121 (.node default .leaf (.node 377 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))))) (.node 53 (.node default (.node default (.node default .leaf (.node 309 .leaf .leaf)) (.node 181 .leaf (.node 437 .leaf .leaf))) (.node 117 (.node default .leaf (.node 373 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf)))) (.node 61 (.node default (.node default .leaf (.node 317 .leaf .leaf)) (.node 189 .leaf (.node 445 .leaf .leaf))) (.node 125 (.node default .leaf (.node 381 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))))) (.node 51 (.node default (.node default (.node default (.node default .leaf (.node 307 .leaf .leaf)) (.node 179 .leaf (.node 435 .leaf .leaf))) (.node 115 (.node default .leaf (.node 371 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf)))) (.node 59 (.node default (.node default .leaf (.node 315 .leaf .leaf)) (.node 187 .leaf (.node 443 .leaf .leaf))) (.node 123 (.node default .leaf (.node 379 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))))) (.node 55 (.node default (.node default (.node default .leaf (.node 311 .leaf .leaf)) (.node 183 .leaf (.node 439 .leaf .leaf))) (.node 119 (.node default .leaf (.node 375 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf)))) (.node 63 (.node default (.node default .leaf (.node 319 .leaf .leaf)) (.node 191 .leaf (.node 447 .leaf .leaf))) (.node 127 (.node default .leaf (.node 383 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))))) (.node 50 (.node default (.node default (.node default (.node default (.node default .leaf (.node 306 .leaf .leaf)) (.node 178 .leaf (.node 434 .leaf .leaf))) (.node 114 (.node default .leaf (.node 370 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf)))) (.node 58 (.node default (.node default .leaf (.node 314 .leaf .leaf)) (.node 186 .leaf (.node 442 .leaf .leaf))) (.node 122 (.node default .leaf (.node 378 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))))) (.node 54 (.node default (.node default (.node default .leaf (.node 310 .leaf .leaf)) (.node 182 .leaf (.node 438 .leaf .leaf))) (.node 118 (.node default .leaf (.node 374 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf)))) (.node 62 (.node default (.node default .leaf (.node 318 .leaf .leaf)) (.node 190 .leaf (.node 446 .leaf .leaf))) (.node 126 (.node default .leaf (.node 382 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))))) (.node 52 (.node default (.node default (.node default (.node default .leaf (.node 308 .leaf .leaf)) (.node 180 .leaf (.node 436 .leaf .leaf))) (.node 116 (.node default .leaf (.node 372 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf)))) (.node 60 (.node default (.node default .leaf (.node 316 .leaf .leaf)) (.node 188 .leaf (.node 444 .leaf .leaf))) (.node 124 (.node default .leaf (.node 380 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))))) (.node 56 (.node default (.node default (.node default .leaf (.node 312 .leaf .leaf)) (.node 184 .leaf (.node 440 .leaf .leaf))) (.node 120 (.node default .leaf (.node 376 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf)))) (.node 64 (.node default (.node default .leaf (.node 320 .leaf .leaf)) (.node 192 .leaf (.node 448 .leaf .leaf))) (.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))))), 128) (.node default .leaf (.node ((.node 177 (.node default (.node default (.node default (.node default (.node default .leaf (.node 433 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))) (.node 185 (.node default .leaf (.node 441 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))) (.node 181 (.node default (.node default .leaf (.node 437 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))) (.node 189 (.node default .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))) (.node 179 (.node default (.node default (.node default .leaf (.node 435 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 187 (.node default .leaf (.node 443 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))) (.node 183 (.node default (.node default .leaf (.node 439 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))) (.node 191 (.node default .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))) (.node 178 (.node default (.node default (.node default (.node default .leaf (.node 434 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 186 (.node default .leaf (.node 442 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))) (.node 182 (.node default (.node default .leaf (.node 438 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))) (.node 190 (.node default .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))) (.node 180 (.node default (.node default (.node default .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 188 (.node default .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 184 (.node default (.node default .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 113 (.node default (.node default (.node default (.node default (.node default .leaf (.node 369 .leaf .leaf)) (.node 241 .leaf (.node 497 .leaf .leaf))) (.node 121 (.node default .leaf (.node 377 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf)))) (.node 117 (.node default (.node default .leaf (.node 373 .leaf .leaf)) (.node 245 .leaf (.node 501 .leaf .leaf))) (.node 125 (.node default .leaf (.node 381 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))))) (.node 115 (.node default (.node default (.node default .leaf (.node 371 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 123 (.node default .leaf (.node 379 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf)))) (.node 119 (.node default (.node default .leaf (.node 375 .leaf .leaf)) (.node 247 .leaf (.node 503 .leaf .leaf))) (.node 127 (.node default .leaf (.node 383 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))))) (.node 114 (.node default (.node default (.node default (.node default .leaf (.node 370 .leaf .leaf)) (.node 242 .leaf (.node 498 .leaf .leaf))) (.node 122 (.node default .leaf (.node 378 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf)))) (.node 118 (.node default (.node default .leaf (.node 374 .leaf .leaf)) (.node 246 .leaf (.node 502 .leaf .leaf))) (.node 126 (.node default .leaf (.node 382 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))))) (.node 116 (.node default (.node default (.node default .leaf (.node 372 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 124 (.node default .leaf (.node 380 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 120 (.node default (.node default .leaf (.node 376 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))))), 64) .leaf (.node ((.node 241 (.node default (.node default (.node default (.node default .leaf (.node 497 .leaf .leaf)) (.node 249 .leaf (.node 505 .leaf .leaf))) (.node 245 (.node default .leaf (.node 501 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf)))) (.node 243 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 251 .leaf (.node 507 .leaf .leaf))) (.node 247 (.node default .leaf (.node 503 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))))) (.node 242 (.node default (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 250 .leaf (.node 506 .leaf .leaf))) (.node 246 (.node default .leaf (.node 502 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf)))) (.node 244 (.node default (.node default .leaf (.node 500 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 248 (.node default .leaf (.node 504 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))), 32) .leaf .leaf))))) (.node default (.node default (.node default (.node default .leaf (.node ((.node 137 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 139 (.node default .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 138 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 140 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 73 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 75 (.node default .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 74 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 76 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 201 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 203 (.node default .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 202 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 204 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 41 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 43 (.node default .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 42 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 44 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 169 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 171 (.node default .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 170 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 172 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 105 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 107 (.node default .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 106 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 108 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 233 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 235 (.node default .leaf (.node 507 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 234 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 236 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 25 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 27 (.node default .leaf (.node 507 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 26 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 28 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 153 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 155 (.node default .leaf (.node 507 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 154 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 156 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 89 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 91 (.node default .leaf (.node 507 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 90 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 92 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 217 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 219 (.node default .leaf (.node 507 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 218 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 220 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 57 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 59 (.node default .leaf (.node 507 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 58 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 60 (.node default .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 185 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 187 (.node default .leaf (.node 507 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 186 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 188 (.node default .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 121 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 123 (.node default .leaf (.node 507 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 122 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 124 (.node default .leaf (.node 508 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 249 (.node default (.node default (.node default .leaf (.node 505 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 251 (.node default .leaf (.node 507 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 250 (.node default (.node default .leaf (.node 506 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 252 (.node default .leaf (.node 508 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))))) (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 133 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 135 (.node default .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 134 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 136 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 69 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 71 (.node default .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 70 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 72 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 197 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 199 (.node default .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 198 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 200 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 37 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 39 (.node default .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 38 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 40 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 165 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 167 (.node default .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 166 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 168 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 101 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 103 (.node default .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 102 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 104 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 229 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 493 .leaf (.node 509 .leaf .leaf))) (.node 231 (.node default .leaf (.node 503 .leaf .leaf)) (.node 495 .leaf (.node 511 .leaf .leaf)))) (.node 230 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 494 .leaf (.node 510 .leaf .leaf))) (.node 232 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 21 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 23 (.node default .leaf (.node 503 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 22 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 24 (.node default .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 149 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 151 (.node default .leaf (.node 503 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 150 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 152 (.node default .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 85 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 87 (.node default .leaf (.node 503 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 86 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 88 (.node default .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 213 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 215 (.node default .leaf (.node 503 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 214 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 216 (.node default .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 53 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 55 (.node default .leaf (.node 503 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 54 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 56 (.node default .leaf (.node 504 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 181 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 183 (.node default .leaf (.node 503 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 182 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 184 (.node default .leaf (.node 504 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 117 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 119 (.node default .leaf (.node 503 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 118 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 120 (.node default .leaf (.node 504 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 245 (.node default (.node default (.node default .leaf (.node 501 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 247 (.node default .leaf (.node 503 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 246 (.node default (.node default .leaf (.node 502 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 248 (.node default .leaf (.node 504 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))))) (.node default (.node default (.node default (.node default .leaf (.node ((.node 141 (.node default (.node default (.node default .leaf (.node 493 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 143 (.node default .leaf (.node 495 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 142 (.node default (.node default .leaf (.node 494 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 464 (.node default .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 77 (.node default (.node default (.node default .leaf (.node 493 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 79 (.node default .leaf (.node 495 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 78 (.node default (.node default .leaf (.node 494 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 464 (.node default .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 205 (.node default (.node default (.node default .leaf (.node 493 .leaf .leaf)) (.node 477 .leaf (.node 509 .leaf .leaf))) (.node 207 (.node default .leaf (.node 495 .leaf .leaf)) (.node 479 .leaf (.node 511 .leaf .leaf)))) (.node 206 (.node default (.node default .leaf (.node 494 .leaf .leaf)) (.node 478 .leaf (.node 510 .leaf .leaf))) (.node 464 (.node default .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 45 (.node default (.node default (.node default .leaf (.node 493 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 47 (.node default .leaf (.node 495 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 46 (.node default (.node default .leaf (.node 494 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 304 (.node default .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 173 (.node default (.node default (.node default .leaf (.node 493 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 175 (.node default .leaf (.node 495 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 174 (.node default (.node default .leaf (.node 494 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 176 (.node default .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 109 (.node default (.node default (.node default .leaf (.node 493 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 111 (.node default .leaf (.node 495 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 110 (.node default (.node default .leaf (.node 494 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 112 (.node default .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 237 (.node default (.node default (.node default .leaf (.node 493 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 239 (.node default .leaf (.node 495 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 238 (.node default (.node default .leaf (.node 494 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 240 (.node default .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 29 (.node default (.node default (.node default .leaf (.node 477 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 31 (.node default .leaf (.node 479 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 30 (.node default (.node default .leaf (.node 478 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 288 (.node default .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 157 (.node default (.node default (.node default .leaf (.node 477 .leaf .leaf)) (.node 445 .leaf (.node 509 .leaf .leaf))) (.node 159 (.node default .leaf (.node 479 .leaf .leaf)) (.node 447 .leaf (.node 511 .leaf .leaf)))) (.node 158 (.node default (.node default .leaf (.node 478 .leaf .leaf)) (.node 446 .leaf (.node 510 .leaf .leaf))) (.node 160 (.node default .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 93 (.node default (.node default (.node default .leaf (.node 477 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 95 (.node default .leaf (.node 479 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 94 (.node default (.node default .leaf (.node 478 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 96 (.node default .leaf (.node 480 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 221 (.node default (.node default (.node default .leaf (.node 477 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 223 (.node default .leaf (.node 479 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 222 (.node default (.node default .leaf (.node 478 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 224 (.node default .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 61 (.node default (.node default (.node default .leaf (.node 445 .leaf .leaf)) (.node 381 .leaf (.node 509 .leaf .leaf))) (.node 63 (.node default .leaf (.node 447 .leaf .leaf)) (.node 383 .leaf (.node 511 .leaf .leaf)))) (.node 62 (.node default (.node default .leaf (.node 446 .leaf .leaf)) (.node 382 .leaf (.node 510 .leaf .leaf))) (.node 320 (.node default .leaf (.node 448 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 189 (.node default (.node default (.node default .leaf (.node 445 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 191 (.node default .leaf (.node 447 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 190 (.node default (.node default .leaf (.node 446 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 125 (.node default (.node default (.node default .leaf (.node 381 .leaf .leaf)) (.node 253 .leaf (.node 509 .leaf .leaf))) (.node 127 (.node default .leaf (.node 383 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 126 (.node default (.node default .leaf (.node 382 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 253 (.node default (.node default .leaf (.node 509 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))) (.node 254 (.node default .leaf (.node 510 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))))))) (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 131 (.node default (.node default (.node default .leaf (.node 451 .leaf .leaf)) (.node 179 .leaf (.node 499 .leaf .leaf))) (.node 143 (.node default .leaf (.node 463 .leaf .leaf)) (.node 191 .leaf (.node 511 .leaf .leaf)))) (.node 140 (.node default (.node default .leaf (.node 460 .leaf .leaf)) (.node 188 .leaf (.node 508 .leaf .leaf))) (.node 176 (.node default .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 67 (.node default (.node default (.node default .leaf (.node 451 .leaf .leaf)) (.node 115 .leaf (.node 499 .leaf .leaf))) (.node 79 (.node default .leaf (.node 463 .leaf .leaf)) (.node 127 .leaf (.node 511 .leaf .leaf)))) (.node 76 (.node default (.node default .leaf (.node 460 .leaf .leaf)) (.node 124 .leaf (.node 508 .leaf .leaf))) (.node 112 (.node default .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 195 (.node default (.node default (.node default .leaf (.node 451 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 207 (.node default .leaf (.node 463 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 204 (.node default (.node default .leaf (.node 460 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 240 (.node default .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 35 (.node default (.node default (.node default .leaf (.node 291 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 47 (.node default .leaf (.node 303 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 44 (.node default (.node default .leaf (.node 300 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 240 (.node default .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 163 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 175 .leaf (.node 511 .leaf .leaf))) (.node 172 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 99 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 111 .leaf (.node 511 .leaf .leaf))) (.node 108 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 227 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 239 .leaf (.node 511 .leaf .leaf))) (.node 236 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 19 (.node default (.node default (.node default .leaf (.node 275 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 31 (.node default .leaf (.node 287 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 28 (.node default (.node default .leaf (.node 284 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 224 (.node default .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 147 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 159 .leaf (.node 511 .leaf .leaf))) (.node 156 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 83 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 95 .leaf (.node 511 .leaf .leaf))) (.node 92 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 211 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 223 .leaf (.node 511 .leaf .leaf))) (.node 220 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 51 (.node default (.node default (.node default .leaf (.node 307 .leaf .leaf)) (.node 243 .leaf (.node 499 .leaf .leaf))) (.node 63 (.node default .leaf (.node 319 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf)))) (.node 60 (.node default (.node default .leaf (.node 316 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 179 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 191 .leaf (.node 511 .leaf .leaf))) (.node 188 (.node default .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 115 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 127 .leaf (.node 511 .leaf .leaf))) (.node 124 (.node default .leaf (.node 508 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 243 (.node default (.node default .leaf (.node 499 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))) (.node 252 (.node default .leaf (.node 508 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))))) (.node default (.node default (.node default (.node default .leaf (.node ((.node 139 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 75 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 203 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 43 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 171 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 107 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 235 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 27 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 155 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 91 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 219 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 59 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 187 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 123 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 251 (.node default .leaf (.node 511 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))))) (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 135 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 71 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 199 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 39 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 167 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 103 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 231 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 23 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 151 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 87 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 215 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 55 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 183 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 119 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 247 (.node default .leaf (.node 511 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 15 (.node default (.node default .leaf (.node 271 .leaf .leaf)) (.node 255 .leaf (.node 511 .leaf .leaf))) (.node 240 (.node default .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) (.node default (.node default (.node default .leaf (.node ((.node 143 (.node default .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 79 (.node default .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 207 (.node default .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 47 (.node default .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 175 (.node default .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 111 (.node default .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 239 (.node default .leaf (.node 511 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 31 (.node default .leaf (.node 511 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 159 (.node default .leaf (.node 511 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 95 (.node default .leaf (.node 511 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 223 (.node default .leaf (.node 511 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 63 (.node default .leaf (.node 511 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 191 (.node default .leaf (.node 511 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 127 (.node default .leaf (.node 511 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 255 (.node default .leaf (.node 511 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))))))) (.node default (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 130 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 142 .leaf (.node 510 .leaf .leaf))) (.node 140 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 66 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 78 .leaf (.node 510 .leaf .leaf))) (.node 76 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 194 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 206 .leaf (.node 510 .leaf .leaf))) (.node 204 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 34 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 46 .leaf (.node 510 .leaf .leaf))) (.node 44 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 162 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 174 .leaf (.node 510 .leaf .leaf))) (.node 172 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 98 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 110 .leaf (.node 510 .leaf .leaf))) (.node 108 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 226 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 238 .leaf (.node 510 .leaf .leaf))) (.node 236 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 18 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 30 .leaf (.node 510 .leaf .leaf))) (.node 28 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) (.node default (.node default .leaf (.node ((.node 146 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 158 .leaf (.node 510 .leaf .leaf))) (.node 156 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 82 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 94 .leaf (.node 510 .leaf .leaf))) (.node 92 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 210 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 222 .leaf (.node 510 .leaf .leaf))) (.node 220 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 50 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 62 .leaf (.node 510 .leaf .leaf))) (.node 60 (.node default .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 178 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 190 .leaf (.node 510 .leaf .leaf))) (.node 188 (.node default .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 114 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 126 .leaf (.node 510 .leaf .leaf))) (.node 124 (.node default .leaf (.node 508 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf)))), 8) .leaf (.node ((.node 242 (.node default (.node default .leaf (.node 498 .leaf .leaf)) (.node 254 .leaf (.node 510 .leaf .leaf))) (.node 252 (.node default .leaf (.node 508 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))))) (.node default (.node default (.node default (.node default .leaf (.node ((.node 138 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 74 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 202 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 42 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 170 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 106 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 234 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 26 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 154 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 90 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 218 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 58 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 186 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 122 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 250 (.node default .leaf (.node 510 .leaf .leaf)) (.node 508 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))))) (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 134 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 70 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 198 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 38 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 166 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 102 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 230 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 22 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 150 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 86 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 214 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 54 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 182 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 118 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 246 (.node default .leaf (.node 510 .leaf .leaf)) (.node 504 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))))) (.node default (.node default (.node default (.node default .leaf (.node ((.node 142 (.node default .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 78 (.node default .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 206 (.node default .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 46 (.node default .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 174 (.node default .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 110 (.node default .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 238 (.node default .leaf (.node 510 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 30 (.node default .leaf (.node 510 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 158 (.node default .leaf (.node 510 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 94 (.node default .leaf (.node 510 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 222 (.node default .leaf (.node 510 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 62 (.node default .leaf (.node 510 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 190 (.node default .leaf (.node 510 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 126 (.node default .leaf (.node 510 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 254 (.node default .leaf (.node 510 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))))))) (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 132 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 468 .leaf (.node 500 .leaf .leaf))) (.node 140 (.node default .leaf (.node 492 .leaf .leaf)) (.node 476 .leaf (.node 508 .leaf .leaf)))) (.node 136 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 472 .leaf (.node 504 .leaf .leaf))) (.node 464 (.node default .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 68 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 468 .leaf (.node 500 .leaf .leaf))) (.node 76 (.node default .leaf (.node 492 .leaf .leaf)) (.node 476 .leaf (.node 508 .leaf .leaf)))) (.node 72 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 472 .leaf (.node 504 .leaf .leaf))) (.node 464 (.node default .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 196 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 468 .leaf (.node 500 .leaf .leaf))) (.node 204 (.node default .leaf (.node 492 .leaf .leaf)) (.node 476 .leaf (.node 508 .leaf .leaf)))) (.node 200 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 472 .leaf (.node 504 .leaf .leaf))) (.node 464 (.node default .leaf (.node 496 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 36 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 44 (.node default .leaf (.node 492 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 40 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 304 (.node default .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 164 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 172 (.node default .leaf (.node 492 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 168 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 176 (.node default .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 100 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 108 (.node default .leaf (.node 492 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 104 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 112 (.node default .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 228 (.node default (.node default (.node default .leaf (.node 484 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 236 (.node default .leaf (.node 492 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 232 (.node default (.node default .leaf (.node 488 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 240 (.node default .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 20 (.node default (.node default (.node default .leaf (.node 468 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 28 (.node default .leaf (.node 476 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 24 (.node default (.node default .leaf (.node 472 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 288 (.node default .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 148 (.node default (.node default (.node default .leaf (.node 468 .leaf .leaf)) (.node 436 .leaf (.node 500 .leaf .leaf))) (.node 156 (.node default .leaf (.node 476 .leaf .leaf)) (.node 444 .leaf (.node 508 .leaf .leaf)))) (.node 152 (.node default (.node default .leaf (.node 472 .leaf .leaf)) (.node 440 .leaf (.node 504 .leaf .leaf))) (.node 160 (.node default .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 84 (.node default (.node default (.node default .leaf (.node 468 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 92 (.node default .leaf (.node 476 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 88 (.node default (.node default .leaf (.node 472 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 96 (.node default .leaf (.node 480 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 212 (.node default (.node default (.node default .leaf (.node 468 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 220 (.node default .leaf (.node 476 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 216 (.node default (.node default .leaf (.node 472 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 224 (.node default .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 52 (.node default (.node default (.node default .leaf (.node 436 .leaf .leaf)) (.node 372 .leaf (.node 500 .leaf .leaf))) (.node 60 (.node default .leaf (.node 444 .leaf .leaf)) (.node 380 .leaf (.node 508 .leaf .leaf)))) (.node 56 (.node default (.node default .leaf (.node 440 .leaf .leaf)) (.node 376 .leaf (.node 504 .leaf .leaf))) (.node 320 (.node default .leaf (.node 448 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 180 (.node default (.node default (.node default .leaf (.node 436 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 188 (.node default .leaf (.node 444 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 184 (.node default (.node default .leaf (.node 440 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 116 (.node default (.node default (.node default .leaf (.node 372 .leaf .leaf)) (.node 244 .leaf (.node 500 .leaf .leaf))) (.node 124 (.node default .leaf (.node 380 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf)))) (.node 120 (.node default (.node default .leaf (.node 376 .leaf .leaf)) (.node 248 .leaf (.node 504 .leaf .leaf))) (.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 244 (.node default (.node default .leaf (.node 500 .leaf .leaf)) (.node 252 .leaf (.node 508 .leaf .leaf))) (.node 248 (.node default .leaf (.node 504 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))))) (.node default (.node default (.node default (.node default .leaf (.node ((.node 140 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 76 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 204 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 44 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 172 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 108 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 236 (.node default .leaf (.node 508 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 28 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 156 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 92 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 220 (.node default .leaf (.node 508 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 60 (.node default .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 188 (.node default .leaf (.node 508 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 124 (.node default .leaf (.node 508 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 252 (.node default .leaf (.node 508 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))))) (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 136 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 72 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 200 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 40 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 168 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 104 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 232 (.node default .leaf (.node 504 .leaf .leaf)) (.node 496 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 24 (.node default .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 152 (.node default .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 88 (.node default .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 216 (.node default .leaf (.node 504 .leaf .leaf)) (.node 480 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 56 (.node default .leaf (.node 504 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 184 (.node default .leaf (.node 504 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 120 (.node default .leaf (.node 504 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 248 (.node default .leaf (.node 504 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 16 (.node default (.node default (.node default (.node default .leaf (.node 272 .leaf .leaf)) (.node 144 .leaf (.node 400 .leaf .leaf))) (.node 80 (.node default .leaf (.node 336 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf)))) (.node 48 (.node default (.node default .leaf (.node 304 .leaf .leaf)) (.node 176 .leaf (.node 432 .leaf .leaf))) (.node 112 (.node default .leaf (.node 368 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))))) (.node 32 (.node default (.node default (.node default .leaf (.node 288 .leaf .leaf)) (.node 160 .leaf (.node 416 .leaf .leaf))) (.node 96 (.node default .leaf (.node 352 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf)))) (.node 64 (.node default (.node default .leaf (.node 320 .leaf .leaf)) (.node 192 .leaf (.node 448 .leaf .leaf))) (.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))))), 32) (.node default (.node default (.node default .leaf (.node ((.node 144 (.node default (.node default (.node default .leaf (.node 400 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf))) (.node 176 (.node default .leaf (.node 432 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf)))) (.node 160 (.node default (.node default .leaf (.node 416 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 80 (.node default (.node default (.node default .leaf (.node 336 .leaf .leaf)) (.node 208 .leaf (.node 464 .leaf .leaf))) (.node 112 (.node default .leaf (.node 368 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf)))) (.node 96 (.node default (.node default .leaf (.node 352 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))))), 16) .leaf (.node ((.node 208 (.node default (.node default .leaf (.node 464 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))) (.node 224 (.node default .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 48 (.node default (.node default .leaf (.node 304 .leaf .leaf)) (.node 240 .leaf (.node 496 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 176 (.node default .leaf (.node 496 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 112 (.node default .leaf (.node 496 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 240 (.node default .leaf (.node 496 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 32 (.node default (.node default .leaf (.node 288 .leaf .leaf)) (.node 224 .leaf (.node 480 .leaf .leaf))) (.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) (.node default (.node default .leaf (.node ((.node 160 (.node default .leaf (.node 480 .leaf .leaf)) (.node 448 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 96 (.node default .leaf (.node 480 .leaf .leaf)) (.node 384 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 224 (.node default .leaf (.node 480 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 64 (.node default (.node default .leaf (.node 320 .leaf .leaf)) (.node 192 .leaf (.node 448 .leaf .leaf))) (.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 192 (.node default .leaf (.node 448 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 128 (.node default .leaf (.node 384 .leaf .leaf)) (.node 256 .leaf (.node 512 .leaf .leaf))), 4) .leaf (.node ((.node 256 .leaf (.node 512 .leaf .leaf)), 2) .leaf .leaf)))))))))
set_option maxRecDepth 8192 in
private theorem a8_ok : checkTable 256 1 a8Tbl = true := by decide

set_option maxRecDepth 8192 in
private theorem a9_ok : checkTableHalf 256 14 a8Tbl a9LowTbl = true := by decide

private def a8 (a b : ℕ) : ℕ := tblLookup 256 a8Tbl a b

private theorem a8_eq_value :
    ∀ a b, 1 ≤ a → a ≤ 256 → 1 ≤ b → b ≤ 256 → a8 a b = value 256 a b := by
  intro a b ha1 ha256 hb1 hb256
  rcases eq_or_lt_of_le ha256 with rfl | halt
  · unfold a8 tblLookup
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ((value_source 256).top hb1 hb256).symm
  · exact checkTable_spec (N := 256) (lo := 1) (t := a8Tbl) (by decide) a8_ok a ha1 halt b hb1 hb256

private theorem value_512_14_4 : value 512 14 4 = 256 := by
  have hspec := checkTableHalf_spec (n := 8) (lo := 14) (tFull := a8Tbl) (tLow := a9LowTbl)
    (by decide)
    (fun a h1 h2 b h3 h4 => a8_eq_value a b h1 h2.le h3 h4)
    a9_ok 14 (by decide) (by decide) 4 (by decide) (by decide)
  have heval : tblLookupHalf 256 a8Tbl a9LowTbl 14 4 = 256 := by decide
  exact hspec.symm.trans heval

end VerifiedA8A9

/-! ## Section 3. `A_8` Realization Helpers and Stage-8 Dead-Numeral Bounds on `[mu z, γ 2)` -/

section A8Helpers

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem agree_a8_lt (z : Self ho) {γ : Set.Iio o} (hγ : γ < gamma (Alg) z 8)
    {a b c : ℕ} (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256)
    (hval : a8 a b = c) :
    Agree (Alg) γ ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  have hhigh : γ < (Alg).crit (num (Alg) z 256) := by
    simpa [RealizeAbstractTables.gamma] using hγ
  have hag := table_mul (Alg) z 256 hhigh a b ha0 ha hb0 hb
  rwa [← a8_eq_value a b ha0 ha hb0 hb, hval] at hag

private theorem crit_num_eq_gamma_of_a8 (z : Self ho) {m k : ℕ} (hm0 : 0 < m)
    (hdvd : 2 ^ k ∣ m) (hndvd : ¬ 2 ^ (k + 1) ∣ m) :
    (Alg).crit (num (Alg) z m) = gamma (Alg) z k := by
  have hge := crit_num_ge_of_dvd (Alg) z hm0 hdvd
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
    (ha0 : 0 < a) (ha : a ≤ 256) (hk : 2 ^ k ≤ 256) (hr : r < 8)
    (hc0 : 0 < c) (hdvd : 2 ^ r ∣ c) (hndvd : ¬ 2 ^ (r + 1) ∣ c)
    (hval : a8 a (2 ^ k) = c) :
    (Alg).act (num (Alg) z a) (gamma (Alg) z k) = gamma (Alg) z r := by
  have hcr : (Alg).crit (num (Alg) z c) = gamma (Alg) z r :=
    crit_num_eq_gamma_of_a8 z hc0 hdvd hndvd
  have hlt : gamma (Alg) z r < gamma (Alg) z 8 := RealizeAbstractTables.strict (Alg) z hr
  have hag := agree_a8_lt z hlt ha0 ha (Nat.two_pow_pos k) hk hval
  have heq : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z (2 ^ k))) =
      (Alg).crit (num (Alg) z c) := hag.crit (.inr hcr.le)
  rw [(Alg).crit_app] at heq
  exact heq.trans hcr

private theorem act_num_gamma_ge_eight_of_a8 (z : Self ho) {a k : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 256) (hk : 2 ^ k ≤ 256) (hval : a8 a (2 ^ k) = 256) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z a) (gamma (Alg) z k) := by
  by_contra! hlt
  have hag := agree_a8_lt z hlt ha0 ha (Nat.two_pow_pos k) hk hval
  have heq : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z (2 ^ k))) =
      (Alg).crit (num (Alg) z 256) := by
    apply hag.crit (.inl ?_)
    rw [(Alg).crit_app]
    exact le_rfl
  rw [(Alg).crit_app] at heq
  have h256 : (Alg).crit (num (Alg) z 256) = gamma (Alg) z 8 := rfl
  rw [h256] at heq
  exact hlt.ne heq

private theorem act_num_ge_eight_of_a8_comp (z : Self ho) {a b c : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256)
    (hval : a8 a b = c) {x : Set.Iio o}
    (hx : x < (Alg).crit (num (Alg) z a))
    (hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x)) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z c) x := by
  by_contra! hlt
  have hag := agree_a8_lt z hlt ha0 ha hb0 hb hval
  have hfix : (Alg).act (num (Alg) z a) x = x := (Alg).crit_fix _ _ hx
  have hcomp : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ x
  have heq := hag.act x (.inr le_rfl)
  rw [hcomp] at heq
  exact hlt.not_ge (heq ▸ hge)

/-- Exact `A_9` bound: `14(γ 2) = γ 8`. -/
private theorem act_num_fourteen_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 14) (gamma (Alg) z 2) = gamma (Alg) z 8 := by
  have hlt : gamma (Alg) z 8 < (Alg).crit (num (Alg) z 512) := by
    change gamma (Alg) z 8 < gamma (Alg) z 9
    exact RealizeAbstractTables.strict (Alg) z (by decide : 8 < 9)
  have hag := table_mul (Alg) z 512 hlt 14 4 (by decide) (by decide) (by decide) (by decide)
  rw [value_512_14_4] at hag
  have h256 : (Alg).crit (num (Alg) z 256) = gamma (Alg) z 8 := rfl
  have heq := hag.crit (.inr h256.le)
  rw [(Alg).crit_app] at heq
  exact heq.trans h256

/-- If `f` and `g` agree below every `y < b` and `b ≤ mu f`, then `b ≤ mu g`. -/
private theorem le_mu_of_agree {f g : Self ho} {b : Set.Iio o}
    (hag : ∀ y, y < b → Agree (Alg) y f g) (hbf : b ≤ mu f) :
    b ≤ mu g := by
  by_contra! hlt
  have h := hag (mu g) hlt
  have hcrit_lt : (Alg).crit g < mu g := ((Alg).crit_lt g).trans (k1_lt_mu g)
  have hcrit_eq : (Alg).crit f = (Alg).crit g := h.crit (.inr hcrit_lt.le)
  have hk1_lt : (Alg).act g ((Alg).crit g) < mu g := k1_lt_mu g
  have hk1_eq : (Alg).act f ((Alg).crit f) = (Alg).act g ((Alg).crit g) := by
    rw [hcrit_eq]
    exact h.act ((Alg).crit g) (.inr hk1_lt.le)
  have hle : mu f ≤ mu g := by
    by_contra! hmug_lt
    obtain ⟨y, hy, hlt'⟩ := lt_mu_exists f hmug_lt
    have hy' : y < (Alg).act g ((Alg).crit g) := hk1_eq ▸ hy
    have hgy_lt : (Alg).act g y < mu g := act_z_lt_mu g hy'
    have hfy_eq : (Alg).act f y = (Alg).act g y := h.act y (.inr hgy_lt.le)
    rw [hfy_eq] at hlt'
    exact hlt'.not_ge hgy_lt.le
  exact hlt.not_ge (hbf.trans hle)

end A8Helpers

section Stage8MuLowerBounds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem k1_eq_gamma_one (z : Self ho) : k1 z = gamma (Alg) z 1 := by
  have hk0 : (Alg).crit z = gamma (Alg) z 0 := by
    simp [RealizeAbstractTables.gamma, RealizeAbstractTables.one]
  change (Alg).act z ((Alg).crit z) = gamma (Alg) z 1
  rw [hk0, ← RealizeAbstractTables.one (Alg) z]
  exact act_num_gamma_eq_of_a8 z (a := 1) (k := 0) (c := 2) (r := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem k2_eq_gamma_two (z : Self ho) : k2 z = gamma (Alg) z 2 := by
  change (Alg).act z (k1 z) = gamma (Alg) z 2
  rw [k1_eq_gamma_one z, ← RealizeAbstractTables.one (Alg) z]
  exact act_num_gamma_eq_of_a8 z (a := 1) (k := 1) (c := 12) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem mu_lt_gamma_two (z : Self ho) : mu z < gamma (Alg) z 2 := by
  rw [← k2_eq_gamma_two z]
  exact mu_lt_k2 z

private theorem gamma_one_lt_mu (z : Self ho) : gamma (Alg) z 1 < mu z := by
  rw [← k1_eq_gamma_one z]
  exact k1_lt_mu z

private theorem gamma_zero_lt_mu (z : Self ho) : gamma (Alg) z 0 < mu z := by
  exact (RealizeAbstractTables.strict (Alg) z (by decide : 0 < 1)).trans (gamma_one_lt_mu z)

private theorem three_lt_two_of_mem_r4 (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < gamma (Alg) z 2) :
    (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 2) x := by
  have hhi' : x < k2 z := by rwa [k2_eq_gamma_two z]
  rw [RealizeAbstractTables.succ (Alg) z (by decide : 0 < 2), act_app_lt_act_iff,
    adj_z_eq_k1_of_mem_Ico z hlo hhi']
  change x < (Alg).act (num (Alg) z 2) (k1 z)
  rw [k1_eq_gamma_one z]
  have h2k1 : (Alg).act (num (Alg) z 2) (gamma (Alg) z 1) = gamma (Alg) z 2 :=
    act_num_gamma_eq_of_a8 z (a := 2) (k := 1) (c := 12) (r := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [h2k1]

private theorem two_lt_one_of_mem_r4 (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < gamma (Alg) z 2) :
    (Alg).act (num (Alg) z 2) x < (Alg).act (num (Alg) z 1) x := by
  rw [RealizeAbstractTables.one (Alg) z]
  change (Alg).act ((Alg).app z z) x < (Alg).act z x
  rw [self_app_lt_iff_not_mem_range]
  rintro ⟨y, hy⟩
  by_cases hylt : y < k1 z
  · exact (act_z_lt_mu z hylt).not_ge (hy.symm ▸ hlo)
  · push Not at hylt
    have hle : k2 z ≤ (Alg).act z y := ((Alg).act_strictMono z).monotone hylt
    rw [hy, k2_eq_gamma_two z] at hle
    exact hhi.not_ge hle

private theorem one_lt_gamma_four_of_mem_r4 (z : Self ho) {x : Set.Iio o}
    (hhi : x < gamma (Alg) z 2) :
    (Alg).act (num (Alg) z 1) x < gamma (Alg) z 4 := by
  have h12 : (Alg).act (num (Alg) z 1) (gamma (Alg) z 2) = gamma (Alg) z 4 :=
    act_num_gamma_eq_of_a8 z (a := 1) (k := 2) (c := 240) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h12 ▸ (Alg).act_strictMono (num (Alg) z 1) hhi

/-- Helper: if `g = num (a + 1)` has `g(crit g) = γ r` and `g(γ k) ≥ γ 8` with `k < r`,
    then `γ 8 < (num a)(mu z)`. -/
private theorem dead_mu_of_crit_image (z : Self ho) {a k r : ℕ} (ha : 0 < a) (hkr : k < r)
    (hcrit : (Alg).act (num (Alg) z (a + 1)) ((Alg).crit (num (Alg) z (a + 1))) = gamma (Alg) z r)
    (hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z (a + 1)) (gamma (Alg) z k)) :
    gamma (Alg) z 8 < (Alg).act (num (Alg) z a) (mu z) := by
  have hlt : gamma (Alg) z k < (Alg).act (num (Alg) z (a + 1)) ((Alg).crit (num (Alg) z (a + 1))) := by
    rw [hcrit]
    exact RealizeAbstractTables.strict (Alg) z hkr
  exact hge.trans_lt (act_num_mu_gt_of_lt_crit_image z ha hlt)

/-- Base case `m = 5`: `γ 8 < 5(mu z)`. -/
private theorem dead_mu_5 (z : Self ho) :
    gamma (Alg) z 8 < (Alg).act (num (Alg) z 5) (mu z) := by
  have hc6 : (Alg).crit (num (Alg) z 6) = gamma (Alg) z 1 :=
    crit_num_eq_gamma_of_a8 z (m := 6) (k := 1) (by decide) (by decide) (by decide)
  have himg : (Alg).act (num (Alg) z 6) ((Alg).crit (num (Alg) z 6)) = gamma (Alg) z 3 := by
    rw [hc6]
    exact act_num_gamma_eq_of_a8 z (a := 6) (k := 1) (c := 248) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 6) (gamma (Alg) z 2) :=
    act_num_gamma_ge_eight_of_a8 z (a := 6) (k := 2) (by decide) (by decide) (by decide) (by decide)
  exact dead_mu_of_crit_image z (a := 5) (k := 2) (r := 3) (by decide) (by decide) himg hge

/-- Base case `m = 6`: `γ 8 < 6(mu z)`. -/
private theorem dead_mu_6 (z : Self ho) :
    gamma (Alg) z 8 < (Alg).act (num (Alg) z 6) (mu z) := by
  have hc7 : (Alg).crit (num (Alg) z 7) = gamma (Alg) z 0 :=
    crit_num_eq_gamma_of_a8 z (m := 7) (k := 0) (by decide) (by decide) (by decide)
  have himg : (Alg).act (num (Alg) z 7) ((Alg).crit (num (Alg) z 7)) = gamma (Alg) z 3 := by
    rw [hc7]
    exact act_num_gamma_eq_of_a8 z (a := 7) (k := 0) (c := 8) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 7) (gamma (Alg) z 2) :=
    act_num_gamma_ge_eight_of_a8 z (a := 7) (k := 2) (by decide) (by decide) (by decide) (by decide)
  exact dead_mu_of_crit_image z (a := 6) (k := 2) (r := 3) (by decide) (by decide) himg hge

/-- Base case `m = 13`: `γ 8 < 13(mu z)`. -/
private theorem dead_mu_13 (z : Self ho) :
    gamma (Alg) z 8 < (Alg).act (num (Alg) z 13) (mu z) := by
  have hc14 : (Alg).crit (num (Alg) z 14) = gamma (Alg) z 1 :=
    crit_num_eq_gamma_of_a8 z (m := 14) (k := 1) (by decide) (by decide) (by decide)
  have himg : (Alg).act (num (Alg) z 14) ((Alg).crit (num (Alg) z 14)) = gamma (Alg) z 4 := by
    rw [hc14]
    exact act_num_gamma_eq_of_a8 z (a := 14) (k := 1) (c := 240) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 14) (gamma (Alg) z 2) :=
    act_num_gamma_ge_eight_of_a8 z (a := 14) (k := 2) (by decide) (by decide) (by decide) (by decide)
  exact dead_mu_of_crit_image z (a := 13) (k := 2) (r := 4) (by decide) (by decide) himg hge

/-- Base case `m = 11`: `γ 8 ≤ 11(mu z) = mu (num 12)`, via `num (num 2) (1..8)` in `A_8`:
    `2 → 12 → 14 → 240 → 242 → 252 → 254 → 256`, and `gamma_three_lt_app_mu`. -/
private theorem dead_mu_11 (z : Self ho) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 11) (mu z) := by
  let g2 := num (Alg) z 2
  have hstep : ∀ (k a b : ℕ), 0 < k → 0 < a → a ≤ 256 → a8 a 2 = b →
      (∀ y, y < gamma (Alg) z 8 → Agree (Alg) y (num (Alg) g2 k) (num (Alg) z a)) →
      ∀ y, y < gamma (Alg) z 8 → Agree (Alg) y (num (Alg) g2 (k + 1)) (num (Alg) z b) := by
    intro k a b hk ha0 ha256 hab hprev y hy
    rw [RealizeAbstractTables.succ (Alg) g2 hk]
    have h1 := hprev y hy
    have h2 := agree_a8_lt z hy ha0 ha256 (by decide) (by decide) hab
    exact (Agree.app h1 (Agree.refl y g2)).trans h2
  have hag1 : ∀ y, y < gamma (Alg) z 8 → Agree (Alg) y (num (Alg) g2 1) (num (Alg) z 2) := by
    intro y _; rw [RealizeAbstractTables.one (Alg) g2]; exact Agree.refl y g2
  have hag2 := hstep 1 2 12 (by decide) (by decide) (by decide) (by decide) hag1
  have hag3 := hstep 2 12 14 (by decide) (by decide) (by decide) (by decide) hag2
  have hag4 := hstep 3 14 240 (by decide) (by decide) (by decide) (by decide) hag3
  have hag5 := hstep 4 240 242 (by decide) (by decide) (by decide) (by decide) hag4
  have hag6 := hstep 5 242 252 (by decide) (by decide) (by decide) (by decide) hag5
  have hag7 := hstep 6 252 254 (by decide) (by decide) (by decide) (by decide) hag6
  have hag8 := hstep 7 254 256 (by decide) (by decide) (by decide) (by decide) hag7
  have hcrit3 : gamma (Alg) z 8 ≤ gamma (Alg) g2 3 := by
    by_contra! hlt
    have h8 := hag8 (gamma (Alg) g2 3) hlt
    have heq := h8.crit (.inl le_rfl)
    have h256 : (Alg).crit (num (Alg) z 256) = gamma (Alg) z 8 := rfl
    exact hlt.ne (heq.trans h256)
  have hlt_app : gamma (Alg) g2 3 < (Alg).act (num (Alg) g2 2) (mu g2) :=
    gamma_three_lt_app_mu g2
  have hlt_mu1 : (Alg).act (num (Alg) g2 2) (mu g2) < mu (num (Alg) g2 2) := by
    have hnum2 : num (Alg) g2 2 = (Alg).app g2 g2 := by
      rw [RealizeAbstractTables.succ (Alg) g2 (by decide : 0 < 1), RealizeAbstractTables.one (Alg) g2]
    have hk1_eq : (Alg).act (num (Alg) g2 2) ((Alg).crit (num (Alg) g2 2)) = k2 g2 := by
      rw [hnum2]
      change (Alg).act ((Alg).app g2 g2) ((Alg).crit ((Alg).app g2 g2)) =
        (Alg).act g2 ((Alg).act g2 ((Alg).crit g2))
      rw [(Alg).crit_app, (Alg).act_app]
    exact act_z_lt_mu (num (Alg) g2 2) (by
      change mu g2 < (Alg).act (num (Alg) g2 2) ((Alg).crit (num (Alg) g2 2))
      rw [hk1_eq]; exact mu_lt_k2 g2)
  have hge_mu1 : gamma (Alg) z 8 ≤ mu (num (Alg) g2 2) :=
    (hcrit3.trans_lt (hlt_app.trans hlt_mu1)).le
  rw [act_num_mu_eq_mu_succ z (a := 11) (by decide)]
  exact le_mu_of_agree hag2 hge_mu1

/-- Helper: `γ 8 ≤ 8(3(mu z))`, directly from `A_8(8, 3) = 11` and `γ 8 ≤ 11(mu z)`. -/
private theorem dead_8_3_mu (z : Self ho) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 3) (mu z)) := by
  have hc8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 :=
    crit_num_eq_gamma_of_a8 z (m := 8) (k := 3) (by decide) (by decide) (by decide)
  have hmu8 : mu z < (Alg).crit (num (Alg) z 8) := by
    rw [hc8]
    exact (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 3))
  by_contra! hlt
  have hag := agree_a8_lt z hlt (a := 8) (b := 3) (c := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfix : (Alg).act (num (Alg) z 8) (mu z) = mu z := (Alg).crit_fix _ _ hmu8
  have hcomp : (Alg).act ((Alg).app (num (Alg) z 8) (num (Alg) z 3)) (mu z) =
      (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 3) (mu z)) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ (mu z)
  have heq := hag.act (mu z) (.inl (by rw [hcomp]))
  rw [hcomp] at heq
  exact (dead_mu_11 z).not_gt (heq ▸ hlt)

/-- Base case `m = 10` (corollary of `m = 11`): `γ 8 ≤ 10(mu z)`. -/
private theorem dead_mu_10 (z : Self ho) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 10) (mu z) := by
  have hc8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 :=
    crit_num_eq_gamma_of_a8 z (m := 8) (k := 3) (by decide) (by decide) (by decide)
  have hmu8 : mu z < (Alg).crit (num (Alg) z 8) := by
    rw [hc8]
    exact (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 3))
  have h32 : (Alg).act (num (Alg) z 3) (mu z) < (Alg).act (num (Alg) z 2) (mu z) :=
    three_lt_two_of_mem_r4 z le_rfl (mu_lt_gamma_two z)
  have h82 : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 2) (mu z)) :=
    (dead_8_3_mu z).trans (((Alg).act_strictMono (num (Alg) z 8)) h32).le
  exact act_num_ge_eight_of_a8_comp z (a := 8) (b := 2) (c := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) hmu8 h82

/-- Base case `m = 9` (corollary of `m = 11`): `γ 8 ≤ 9(mu z)`. -/
private theorem dead_mu_9 (z : Self ho) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 9) (mu z) := by
  have hc8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 :=
    crit_num_eq_gamma_of_a8 z (m := 8) (k := 3) (by decide) (by decide) (by decide)
  have hmu8 : mu z < (Alg).crit (num (Alg) z 8) := by
    rw [hc8]
    exact (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 3))
  have h31 : (Alg).act (num (Alg) z 3) (mu z) < (Alg).act (num (Alg) z 1) (mu z) :=
    (three_lt_two_of_mem_r4 z le_rfl (mu_lt_gamma_two z)).trans
      (two_lt_one_of_mem_r4 z le_rfl (mu_lt_gamma_two z))
  have h81 : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 1) (mu z)) :=
    (dead_8_3_mu z).trans (((Alg).act_strictMono (num (Alg) z 8)) h31).le
  exact act_num_ge_eight_of_a8_comp z (a := 8) (b := 1) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) hmu8 h81

/-- Base case `m = 7` (corollary of `m = 11`): `γ 8 ≤ 8(3(mu z)) < mu(num 8) = 7(mu z)`. -/
private theorem dead_mu_7 (z : Self ho) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z 7) (mu z) := by
  have hc8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 :=
    crit_num_eq_gamma_of_a8 z (m := 8) (k := 3) (by decide) (by decide) (by decide)
  have himg8 : (Alg).act (num (Alg) z 8) ((Alg).crit (num (Alg) z 8)) = gamma (Alg) z 4 := by
    rw [hc8]
    exact act_num_gamma_eq_of_a8 z (a := 8) (k := 3) (c := 240) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_lt_g4 : (Alg).act (num (Alg) z 3) (mu z) < gamma (Alg) z 4 :=
    ((three_lt_two_of_mem_r4 z le_rfl (mu_lt_gamma_two z)).trans
      (two_lt_one_of_mem_r4 z le_rfl (mu_lt_gamma_two z))).trans
      (one_lt_gamma_four_of_mem_r4 z (mu_lt_gamma_two z))
  have hlt : (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 3) (mu z)) <
      (Alg).act (num (Alg) z 7) (mu z) :=
    act_num_mu_gt_of_lt_crit_image z (a := 7) (by decide) (himg8.symm ▸ h3_lt_g4)
  exact (dead_8_3_mu z).trans hlt.le

/-- `γ 7 < 14(mu z)` (used to kill `30, 46, 62` and `78, 142, 206`). -/
private theorem fourteen_mu_gt_gamma_seven (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z 14) (mu z) := by
  have hc15 : (Alg).crit (num (Alg) z 15) = gamma (Alg) z 0 :=
    crit_num_eq_gamma_of_a8 z (m := 15) (k := 0) (by decide) (by decide) (by decide)
  have himg15 : (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z 15)) = gamma (Alg) z 4 := by
    rw [hc15]
    exact act_num_gamma_eq_of_a8 z (a := 15) (k := 0) (c := 16) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15_3 : (Alg).act (num (Alg) z 15) (gamma (Alg) z 3) = gamma (Alg) z 7 :=
    act_num_gamma_eq_of_a8 z (a := 15) (k := 3) (c := 128) (r := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlt : gamma (Alg) z 3 < (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z 15)) := by
    rw [himg15]; exact RealizeAbstractTables.strict (Alg) z (by decide : 3 < 4)
  exact h15_3 ▸ act_num_mu_gt_of_lt_crit_image z (a := 14) (by decide) hlt

/-- Dead base numerals in `{1..15}`: `5, 6, 7, 9, 10, 11, 13`. -/
private theorem dead_mu_base (z : Self ho) {r : ℕ}
    (hr : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z r) (mu z) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dead_mu_5 z).le
  · exact (dead_mu_6 z).le
  · exact dead_mu_7 z
  · exact dead_mu_9 z
  · exact dead_mu_10 z
  · exact dead_mu_11 z
  · exact (dead_mu_13 z).le

/-- Helper for `s ∈ {16, 32, 48}`: `mu z < crit (num s)`. -/
private theorem mu_lt_crit_mult16 (z : Self ho) {s : ℕ} (hs : s = 16 ∨ s = 32 ∨ s = 48) :
    mu z < (Alg).crit (num (Alg) z s) := by
  have hdvd : 2 ^ 4 ∣ s := by rcases hs with rfl | rfl | rfl <;> decide
  have hs0 : 0 < s := by rcases hs with rfl | rfl | rfl <;> decide
  exact ((mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 4))).trans_le
    (crit_num_ge_of_dvd (Alg) z hs0 hdvd)

/-- All dead numerals in `{1..64}` (excluding `4 ∣ m`, `m % 16 ∈ {1,2,3}`, and `{14,15,31,47,63}`). -/
private theorem dead_mu_le_64 (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm64 : m ≤ 64)
    (h4 : ¬ 4 ∣ m) (h1 : m % 16 ≠ 1) (h2 : m % 16 ≠ 2) (h3 : m % 16 ≠ 3)
    (h14 : m ≠ 14) (h15 : m ≠ 15) (h31 : m ≠ 31) (h47 : m ≠ 47) (h63 : m ≠ 63) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z m) (mu z) := by
  by_cases hm16 : m ≤ 16
  · have hcases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 13 := by omega
    exact dead_mu_base z hcases
  · set s := (m / 16) * 16
    set r := m % 16
    have hs : s = 16 ∨ s = 32 ∨ s = 48 := by omega
    have hrm : s + r = m := by omega
    have hmus : mu z < (Alg).crit (num (Alg) z s) := mu_lt_crit_mult16 z hs
    by_cases hr14 : r = 14
    · have ha8_sr : a8 s 14 = m := by
        rw [← hrm, hr14]
        rcases hs with h | h | h <;> rw [h] <;> decide
      have hs_g7 : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z s) (gamma (Alg) z 7) := by
        have hval : a8 s (2 ^ 7) = 256 := by rcases hs with h | h | h <;> rw [h] <;> decide
        exact act_num_gamma_ge_eight_of_a8 z (a := s) (k := 7) (by omega) (by omega) (by decide) hval
      have hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z s) ((Alg).act (num (Alg) z 14) (mu z)) :=
        hs_g7.trans (((Alg).act_strictMono (num (Alg) z s)) (fourteen_mu_gt_gamma_seven z)).le
      exact act_num_ge_eight_of_a8_comp z (a := s) (b := 14) (c := m)
        (by omega) (by omega) (by decide) (by decide) ha8_sr hmus hge
    · have hr_cases : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by omega
      have ha8_sr : a8 s r = m := by
        rw [← hrm]
        rcases hs with h | h | h <;> rw [h] <;>
          (rcases hr_cases with hr | hr | hr | hr | hr | hr | hr <;> rw [hr] <;> decide)
      have hr_dead := dead_mu_base z hr_cases
      have hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z s) ((Alg).act (num (Alg) z r) (mu z)) :=
        hr_dead.trans ((Alg).act_strictMono (num (Alg) z s)).le_apply
      exact act_num_ge_eight_of_a8_comp z (a := s) (b := r) (c := m)
        (by omega) (by omega) (by omega) (by omega) ha8_sr hmus hge

/-- Mersenne-shift evaluations on `[mu z, γ 2)` at `k = 4` (`u = 15`):
    `31(x) = 15(1(x))`, `47(x) = 15(2(x))`, `63(x) = 15(3(x))`. -/
private theorem act_num_fifteen_shift_eq (z : Self ho) {r : ℕ} (hr : r = 1 ∨ r = 2 ∨ r = 3)
    {x : Set.Iio o} (hlo : mu z ≤ x) (hhi : x < gamma (Alg) z 2) :
    (Alg).act (num (Alg) z (r * 16 + 15)) x =
      (Alg).act (num (Alg) z 15) ((Alg).act (num (Alg) z r) x) := by
  have hr0 : 0 < r := by rcases hr with rfl | rfl | rfl <;> decide
  have hr_lt_g4 : (Alg).act (num (Alg) z r) x < gamma (Alg) z 4 := by
    rcases hr with rfl | rfl | rfl
    · exact one_lt_gamma_four_of_mem_r4 z hhi
    · exact (two_lt_one_of_mem_r4 z hlo hhi).trans (one_lt_gamma_four_of_mem_r4 z hhi)
    · exact ((three_lt_two_of_mem_r4 z hlo hhi).trans (two_lt_one_of_mem_r4 z hlo hhi)).trans
        (one_lt_gamma_four_of_mem_r4 z hhi)
  have hc15 : (Alg).crit (num (Alg) z 15) = gamma (Alg) z 0 :=
    crit_num_eq_gamma_of_a8 z (m := 15) (k := 0) (by decide) (by decide) (by decide)
  have himg15 : (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z 15)) = gamma (Alg) z 4 := by
    rw [hc15]
    exact act_num_gamma_eq_of_a8 z (a := 15) (k := 0) (c := 16) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15r_lt_14mu : (Alg).act (num (Alg) z 15) ((Alg).act (num (Alg) z r) x) <
      (Alg).act (num (Alg) z 14) (mu z) :=
    act_num_mu_gt_of_lt_crit_image z (a := 14) (by decide) (himg15.symm ▸ hr_lt_g4)
  have h14mu_lt_g8 : (Alg).act (num (Alg) z 14) (mu z) < gamma (Alg) z 8 :=
    act_num_fourteen_gamma_two z ▸ (Alg).act_strictMono (num (Alg) z 14) (mu_lt_gamma_two z)
  have hlt : (Alg).act (num (Alg) z (2 ^ 4 - 1)) ((Alg).act (num (Alg) z r) x) < gamma (Alg) z 8 :=
    h15r_lt_14mu.trans h14mu_lt_g8
  have h1 : value (2 ^ 8) (2 ^ 4 - 1) r = r * 2 ^ 4 := by
    have ha8 : a8 15 r = r * 16 := by rcases hr with rfl | rfl | rfl <;> decide
    exact (a8_eq_value 15 r (by decide) (by decide) (by omega) (by omega)).symm.trans ha8
  have h2 : value (2 ^ 8) (r * 2 ^ 4) (2 ^ 4 - 1) = r * 2 ^ 4 + (2 ^ 4 - 1) := by
    have ha8 : a8 (r * 16) 15 = r * 16 + 15 := by rcases hr with rfl | rfl | rfl <;> decide
    exact (a8_eq_value (r * 16) 15 (by omega) (by omega) (by decide) (by decide)).symm.trans ha8
  have hxs : x < (Alg).crit (num (Alg) z (r * 2 ^ 4)) := by
    have hdvd : 2 ^ 4 ∣ r * 2 ^ 4 := dvd_mul_left _ _
    exact (hhi.trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 4))).trans_le
      (crit_num_ge_of_dvd (Alg) z (by omega) hdvd)
  exact act_num_mersenne_shift_eq (Alg) z (n := 8) (k := 4) (r := r)
    (by decide) hr0 (by decide) (by omega) (by omega) h1 h2 hxs hlt

/-- `γ 7 < r(mu z)` for `r ∈ {14, 31, 47, 63}`. -/
private theorem gt_gamma_seven_mu_14_31_47_63 (z : Self ho) {r : ℕ}
    (hr : r = 14 ∨ r = 31 ∨ r = 47 ∨ r = 63) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z r) (mu z) := by
  have h15_3 : (Alg).act (num (Alg) z 15) (gamma (Alg) z 3) = gamma (Alg) z 7 :=
    act_num_gamma_eq_of_a8 z (a := 15) (k := 3) (c := 128) (r := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_1 : (Alg).act (num (Alg) z 3) (gamma (Alg) z 1) = gamma (Alg) z 3 :=
    act_num_gamma_eq_of_a8 z (a := 3) (k := 1) (c := 8) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hg3_lt_3mu : gamma (Alg) z 3 < (Alg).act (num (Alg) z 3) (mu z) :=
    h3_1 ▸ (Alg).act_strictMono (num (Alg) z 3) (gamma_one_lt_mu z)
  have h32 : (Alg).act (num (Alg) z 3) (mu z) < (Alg).act (num (Alg) z 2) (mu z) :=
    three_lt_two_of_mem_r4 z le_rfl (mu_lt_gamma_two z)
  have h21 : (Alg).act (num (Alg) z 2) (mu z) < (Alg).act (num (Alg) z 1) (mu z) :=
    two_lt_one_of_mem_r4 z le_rfl (mu_lt_gamma_two z)
  rcases hr with rfl | rfl | rfl | rfl
  · exact fourteen_mu_gt_gamma_seven z
  · rw [show (31 : ℕ) = 1 * 16 + 15 by decide,
      act_num_fifteen_shift_eq z (r := 1) (.inl rfl) le_rfl (mu_lt_gamma_two z)]
    exact h15_3 ▸ (Alg).act_strictMono (num (Alg) z 15) (hg3_lt_3mu.trans (h32.trans h21))
  · rw [show (47 : ℕ) = 2 * 16 + 15 by decide,
      act_num_fifteen_shift_eq z (r := 2) (.inr (.inl rfl)) le_rfl (mu_lt_gamma_two z)]
    exact h15_3 ▸ (Alg).act_strictMono (num (Alg) z 15) (hg3_lt_3mu.trans h32)
  · rw [show (63 : ℕ) = 3 * 16 + 15 by decide,
      act_num_fifteen_shift_eq z (r := 3) (.inr (.inr rfl)) le_rfl (mu_lt_gamma_two z)]
    exact h15_3 ▸ (Alg).act_strictMono (num (Alg) z 15) hg3_lt_3mu

/-- All 136 dead stage-8 numerals satisfy `γ 8 ≤ (num m)(mu z)`. -/
theorem dead_mu_eight (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm256 : m ≤ 256)
    (h4 : ¬ 4 ∣ m) (h1 : m % 16 ≠ 1) (h2 : m % 16 ≠ 2) (h3 : m % 16 ≠ 3)
    (h15 : m % 64 ≠ 15) (h14 : m ≠ 14) (h31 : m ≠ 31) (h47 : m ≠ 47) (h63 : m ≠ 63) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z m) (mu z) := by
  by_cases hle64 : m ≤ 64
  · exact dead_mu_le_64 z hm0 hle64 h4 h1 h2 h3 h14 (by omega) h31 h47 h63
  · set s := (m / 64) * 64
    set r := m % 64
    have hs : s = 64 ∨ s = 128 ∨ s = 192 := by omega
    have hrm : s + r = m := by omega
    by_cases hr_spec : r = 14 ∨ r = 31 ∨ r = 47 ∨ r = 63
    · have ha8_sr : a8 s r = m := by
        rw [← hrm]
        rcases hs with h | h | h <;> rw [h] <;>
          (rcases hr_spec with hr | hr | hr | hr <;> rw [hr] <;> decide)
      have hs_g7 : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z s) (gamma (Alg) z 7) := by
        have hval : a8 s (2 ^ 7) = 256 := by rcases hs with h | h | h <;> rw [h] <;> decide
        exact act_num_gamma_ge_eight_of_a8 z (a := s) (k := 7) (by omega) (by omega) (by decide) hval
      have hmus : mu z < (Alg).crit (num (Alg) z s) := by
        have hdvd : 2 ^ 6 ∣ s := by rcases hs with h | h | h <;> rw [h] <;> decide
        exact ((mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 6))).trans_le
          (crit_num_ge_of_dvd (Alg) z (by omega) hdvd)
      have hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z s) ((Alg).act (num (Alg) z r) (mu z)) :=
        hs_g7.trans (((Alg).act_strictMono (num (Alg) z s)) (gt_gamma_seven_mu_14_31_47_63 z hr_spec)).le
      exact act_num_ge_eight_of_a8_comp z (a := s) (b := r) (c := m)
        (by omega) (by omega) (by omega) (by omega) ha8_sr hmus hge
    · have hr_dead : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z r) (mu z) :=
        dead_mu_le_64 z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      have hmu6 : mu z < gamma (Alg) z 6 :=
        (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 6))
      have hmu7 : mu z < gamma (Alg) z 7 :=
        (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 7))
      rcases hs with hs64 | hs128 | hs192
      · have h64 : 2 ^ 6 + r = m := by omega
        rw [← h64]
        exact act_num_two_pow_add_ge (Alg) z (k := 6) (r := r) (m := 8)
          (by omega) (by omega) (by decide) hmu6 hr_dead
      · have h128 : 2 ^ 7 + r = m := by omega
        rw [← h128]
        exact act_num_two_pow_add_ge (Alg) z (k := 7) (r := r) (m := 8)
          (by omega) (by omega) (by decide) hmu7 hr_dead
      · have h64r : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z (2 ^ 6 + r)) (mu z) :=
          act_num_two_pow_add_ge (Alg) z (k := 6) (r := r) (m := 8)
            (by omega) (by omega) (by decide) hmu6 hr_dead
        have h192 : 2 ^ 7 + (2 ^ 6 + r) = m := by omega
        rw [← h192]
        exact act_num_two_pow_add_ge (Alg) z (k := 7) (r := 2 ^ 6 + r) (m := 8)
          (by omega) (by omega) (by decide) hmu7 h64r

end Stage8MuLowerBounds

/-! ## Section 4. Stage-8 `[mu z, γ 2)` Orbit Signature and Atlas Rigidity -/

section Stage8R4BandAtlas

/-- Canonical rank map for the stage-8 (`n = 8`) orbit signature on `[mu z, γ 2)`:
    - `0`: `4 ∣ m` (`x`, 64 numerals),
    - `1`: `m % 16 = 3` (`3(x)`, 16 numerals),
    - `2`: `m % 16 = 2` (`2(x)`, 16 numerals),
    - `3`: `m % 16 = 1` (`1(x)`, 16 numerals),
    - `4`: `m % 64 = 15` (`15(x)`, 4 numerals: `15, 79, 143, 207`),
    - `5`: `m = 63` (`15(3(x))`, 1 numeral),
    - `6`: `m = 47` (`15(2(x))`, 1 numeral),
    - `7`: `m = 31` (`15(1(x))`, 1 numeral),
    - `8`: `m = 14` (`14(x)`, 1 numeral),
    - `none`: remaining 136 numerals (`≥ γ 8`). -/
def rk8_R4 (a : Letters 8) : Option ℕ :=
  let m := a.val + 1
  if 4 ∣ m then some 0
  else if m % 16 = 3 then some 1
  else if m % 16 = 2 then some 2
  else if m % 16 = 1 then some 3
  else if m % 64 = 15 then some 4
  else if m = 63 then some 5
  else if m = 47 then some 6
  else if m = 31 then some 7
  else if m = 14 then some 8
  else none

/-- Canonical signature built from a rank map `rk : Letters n → Option ℕ`. -/
def sigOfRank (n : ℕ) (rk : Letters n → Option ℕ) : Signature n :=
  (fun a => (rk a).isSome,
   fun a b => match rk a, rk b with
     | some r1, some r2 => decide (r1 < r2)
     | _, _ => false)

private theorem sig_eq_sigOfRank {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n K : ℕ) (x : Set.Iio o) (v : ℕ → Set.Iio o)
    (rk : Letters n → Option ℕ)
    (hv_mono : ∀ i j, i < j → j < K → v i < v j)
    (hv_lt : ∀ i, i < K → v i < gamma (universeAlgebra ho) z n)
    (hmatch : ∀ a : Letters n, match rk a with
      | none => gamma (universeAlgebra ho) z n ≤ output z n a x
      | some r => r < K ∧ output z n a x = v r) :
    sig z n x = sigOfRank n rk := by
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

/-- The `[mu z, γ 2)` band slice of the stage-`n` orbit atlas of `z`. -/
def R4BandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) : Set (Signature n) :=
  {s | ∃ x : Set.Iio o, mu z ≤ x ∧ x < gamma (universeAlgebra ho) z 2 ∧ sig z n x = s}

/-- Every point `x ∈ [mu z, γ 2)` has the same mover- and rank-independent stage-8 signature
    `sigOfRank 8 rk8_R4`. -/
theorem sig8_R4 {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < gamma (universeAlgebra ho) z 2) :
    sig z 8 x = sigOfRank 8 rk8_R4 := by
  let Alg := universeAlgebra ho
  let v : ℕ → Set.Iio o
    | 0 => x
    | 1 => Alg.act (num Alg z 3) x
    | 2 => Alg.act (num Alg z 2) x
    | 3 => Alg.act (num Alg z 1) x
    | 4 => Alg.act (num Alg z 15) x
    | 5 => Alg.act (num Alg z 15) (Alg.act (num Alg z 3) x)
    | 6 => Alg.act (num Alg z 15) (Alg.act (num Alg z 2) x)
    | 7 => Alg.act (num Alg z 15) (Alg.act (num Alg z 1) x)
    | _ => Alg.act (num Alg z 14) x
  have hx0 : gamma Alg z 0 < x := (gamma_zero_lt_mu z).trans_le hlo
  have hv01 : x < Alg.act (num Alg z 3) x := by
    have h30 : Alg.act (num Alg z 3) (gamma Alg z 0) = gamma Alg z 2 :=
      act_num_gamma_eq_of_a8 z (a := 3) (k := 0) (c := 4) (r := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hhi.trans (h30 ▸ (Alg.act_strictMono (num Alg z 3)) hx0)
  have hv12 : Alg.act (num Alg z 3) x < Alg.act (num Alg z 2) x :=
    three_lt_two_of_mem_r4 z hlo hhi
  have hv23 : Alg.act (num Alg z 2) x < Alg.act (num Alg z 1) x :=
    two_lt_one_of_mem_r4 z hlo hhi
  have hv3_lt_g4 : Alg.act (num Alg z 1) x < gamma Alg z 4 :=
    one_lt_gamma_four_of_mem_r4 z hhi
  have hg4_lt_v4 : gamma Alg z 4 < Alg.act (num Alg z 15) x := by
    have h15_0 : Alg.act (num Alg z 15) (gamma Alg z 0) = gamma Alg z 4 :=
      act_num_gamma_eq_of_a8 z (a := 15) (k := 0) (c := 16) (r := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h15_0 ▸ (Alg.act_strictMono (num Alg z 15)) hx0
  have hv4_lt_g6 : Alg.act (num Alg z 15) x < gamma Alg z 6 := by
    have h15_2 : Alg.act (num Alg z 15) (gamma Alg z 2) = gamma Alg z 6 :=
      act_num_gamma_eq_of_a8 z (a := 15) (k := 2) (c := 64) (r := 6)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h15_2 ▸ (Alg.act_strictMono (num Alg z 15)) hhi
  have hv34 : Alg.act (num Alg z 1) x < Alg.act (num Alg z 15) x :=
    hv3_lt_g4.trans hg4_lt_v4
  have hv45 : Alg.act (num Alg z 15) x < Alg.act (num Alg z 15) (Alg.act (num Alg z 3) x) :=
    (Alg.act_strictMono (num Alg z 15)) hv01
  have hv56 : Alg.act (num Alg z 15) (Alg.act (num Alg z 3) x) <
      Alg.act (num Alg z 15) (Alg.act (num Alg z 2) x) :=
    (Alg.act_strictMono (num Alg z 15)) hv12
  have hv67 : Alg.act (num Alg z 15) (Alg.act (num Alg z 2) x) <
      Alg.act (num Alg z 15) (Alg.act (num Alg z 1) x) :=
    (Alg.act_strictMono (num Alg z 15)) hv23
  have hv78 : Alg.act (num Alg z 15) (Alg.act (num Alg z 1) x) < Alg.act (num Alg z 14) x := by
    have hc15 : Alg.crit (num Alg z 15) = gamma Alg z 0 :=
      crit_num_eq_gamma_of_a8 z (m := 15) (k := 0) (by decide) (by decide) (by decide)
    have himg15 : Alg.act (num Alg z 15) (Alg.crit (num Alg z 15)) = gamma Alg z 4 := by
      rw [hc15]
      exact act_num_gamma_eq_of_a8 z (a := 15) (k := 0) (c := 16) (r := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hlt_mu : Alg.act (num Alg z 15) (Alg.act (num Alg z 1) x) <
        Alg.act (num Alg z 14) (mu z) :=
      act_num_mu_gt_of_lt_crit_image z (a := 14) (by decide) (himg15.symm ▸ hv3_lt_g4)
    exact hlt_mu.trans_le ((Alg.act_strictMono (num Alg z 14)).monotone hlo)
  have hv8_lt_g8 : Alg.act (num Alg z 14) x < gamma Alg z 8 :=
    act_num_fourteen_gamma_two z ▸ (Alg.act_strictMono (num Alg z 14)) hhi
  have hstep : ∀ i, i < 8 → v i < v (i + 1) := by
    intro i hi
    interval_cases i
    · exact hv01
    · exact hv12
    · exact hv23
    · exact hv34
    · exact hv45
    · exact hv56
    · exact hv67
    · exact hv78
  have hv_mono : ∀ i j, i < j → j < 9 → v i < v j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih hlt (by omega)).trans (hstep j (by omega))
      · exact hstep i (by omega)
  have hv_lt : ∀ i, i < 9 → v i < gamma Alg z 8 := by
    intro i hi
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · exact hv8_lt_g8
    · exact (hv_mono i 8 hlt (by decide)).trans hv8_lt_g8
  refine sig_eq_sigOfRank z 8 9 x v rk8_R4 hv_mono hv_lt ?_
  intro a
  set m := a.val + 1
  have hm0 : 0 < m := by omega
  have hm256 : m ≤ 256 := by
    have := a.isLt
    change a.val < 256 at this
    omega
  change match rk8_R4 a with
    | none => gamma Alg z 8 ≤ Alg.act (num Alg z m) x
    | some r => r < 9 ∧ Alg.act (num Alg z m) x = v r
  unfold rk8_R4
  dsimp only
  split_ifs with h4 h3 h2 h1 h15 h63 h47 h31 h14
  · exact ⟨by decide, act_num_fix_of_dvd Alg z hm0 h4 hhi⟩
  · refine ⟨by decide, ?_⟩
    have hres : PositiveResidue (2 ^ 4) m = 3 := by
      have : (m - 1) % 16 = 2 := by omega
      simp [PositiveResidue, this]
    exact act_num_mod_eq Alg z (d := 4) (m := m) (r := 3) hm0 (by decide) (by decide) hres
      (.inl (hv12.trans (hv23.trans hv3_lt_g4)))
  · refine ⟨by decide, ?_⟩
    have hres : PositiveResidue (2 ^ 4) m = 2 := by
      have : (m - 1) % 16 = 1 := by omega
      simp [PositiveResidue, this]
    exact act_num_mod_eq Alg z (d := 4) (m := m) (r := 2) hm0 (by decide) (by decide) hres
      (.inl (hv23.trans hv3_lt_g4))
  · refine ⟨by decide, ?_⟩
    have hres : PositiveResidue (2 ^ 4) m = 1 := by
      have : (m - 1) % 16 = 0 := by omega
      simp [PositiveResidue, this]
    exact act_num_mod_eq Alg z (d := 4) (m := m) (r := 1) hm0 (by decide) (by decide) hres
      (.inl hv3_lt_g4)
  · refine ⟨by decide, ?_⟩
    have hx6 : x < gamma Alg z 6 :=
      hhi.trans (RealizeAbstractTables.strict Alg z (by decide : 2 < 6))
    have hx7 : x < gamma Alg z 7 :=
      hhi.trans (RealizeAbstractTables.strict Alg z (by decide : 2 < 7))
    have hv4_lt_g7 : Alg.act (num Alg z 15) x < gamma Alg z 7 :=
      hv4_lt_g6.trans (RealizeAbstractTables.strict Alg z (by decide : 6 < 7))
    have hcases : m = 15 ∨ m = 79 ∨ m = 143 ∨ m = 207 := by omega
    rcases hcases with hm | hm | hm | hm
    · rw [hm]; rfl
    · rw [hm, show (79 : ℕ) = 2 ^ 6 + 15 by decide]
      exact act_num_two_pow_add_eq Alg z (k := 6) (r := 15) (by decide) (by decide) hx6 hv4_lt_g6
    · rw [hm, show (143 : ℕ) = 2 ^ 7 + 15 by decide]
      exact act_num_two_pow_add_eq Alg z (k := 7) (r := 15) (by decide) (by decide) hx7 hv4_lt_g7
    · rw [hm, show (207 : ℕ) = 2 ^ 7 + (2 ^ 6 + 15) by decide]
      have h79 : Alg.act (num Alg z (2 ^ 6 + 15)) x = Alg.act (num Alg z 15) x :=
        act_num_two_pow_add_eq Alg z (k := 6) (r := 15) (by decide) (by decide) hx6 hv4_lt_g6
      have h79_lt : Alg.act (num Alg z (2 ^ 6 + 15)) x < gamma Alg z 7 := h79 ▸ hv4_lt_g7
      exact (act_num_two_pow_add_eq Alg z (k := 7) (r := 2 ^ 6 + 15)
        (by decide) (by decide) hx7 h79_lt).trans h79
  · refine ⟨by decide, ?_⟩
    have hm63 : m = 63 := h63
    rw [hm63, show (63 : ℕ) = 3 * 16 + 15 by decide]
    exact act_num_fifteen_shift_eq z (r := 3) (.inr (.inr rfl)) hlo hhi
  · refine ⟨by decide, ?_⟩
    have hm47 : m = 47 := h47
    rw [hm47, show (47 : ℕ) = 2 * 16 + 15 by decide]
    exact act_num_fifteen_shift_eq z (r := 2) (.inr (.inl rfl)) hlo hhi
  · refine ⟨by decide, ?_⟩
    have hm31 : m = 31 := h31
    rw [hm31, show (31 : ℕ) = 1 * 16 + 15 by decide]
    exact act_num_fifteen_shift_eq z (r := 1) (.inl rfl) hlo hhi
  · refine ⟨by decide, ?_⟩
    have hm14 : m = 14 := h14
    rw [hm14]; rfl
  · exact (dead_mu_eight z hm0 hm256 h4 h1 h2 h3 h15 h14 h31 h47 h63).trans
      ((Alg.act_strictMono (num Alg z m)).monotone hlo)

/-- **Stage-8 `[mu z, γ 2)` Band Atlas Rigidity (Singleton)**:
    For every limit ordinal `o` and strong mover `z : Self ho`,
    `R4BandAtlas z 8 = {sigOfRank 8 rk8_R4}`. -/
theorem r4BandAtlas_eight_eq_singleton {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) :
    R4BandAtlas z 8 = {sigOfRank 8 rk8_R4} := by
  ext s
  simp only [R4BandAtlas, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    exact sig8_R4 z hlo hhi
  · rintro rfl
    exact ⟨mu z, le_rfl, mu_lt_gamma_two z, sig8_R4 z le_rfl (mu_lt_gamma_two z)⟩

/-- **Stage-8 `[mu z, γ 2)` Band Atlas Independence Across Movers and Limit Ranks**:
    For any two limit ordinals `o, o'` and strong movers `z : Self ho`, `z' : Self ho'`,
    `R4BandAtlas z 8 = R4BandAtlas z' 8`. -/
theorem r4BandAtlas_eight_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R4BandAtlas z 8 = R4BandAtlas z' 8 := by
  rw [r4BandAtlas_eight_eq_singleton z, r4BandAtlas_eight_eq_singleton z']

/-- **Stage-8 Separating-Point Exclusion for `[mu z, γ 2)`**:
    If `sig z 8 x ∉ Atlas z' 8`, then `x ∉ [mu z, γ 2)`. -/
theorem separating_not_mem_r4_eight {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hsep : sig z 8 x ∉ Atlas z' 8) :
    ¬ (mu z ≤ x ∧ x < gamma (universeAlgebra ho) z 2) := by
  rintro ⟨hlo, hhi⟩
  apply hsep
  refine ⟨mu z', ?_⟩
  rw [sig8_R4 z' le_rfl (mu_lt_gamma_two z'), ← sig8_R4 z hlo hhi]

end Stage8R4BandAtlas

#print axioms act_num_mersenne_shift_eq
#print axioms dead_mu_eight
#print axioms sig8_R4
#print axioms r4BandAtlas_eight_eq_singleton
#print axioms r4BandAtlas_eight_eq
#print axioms separating_not_mem_r4_eight

end LogicUnity.CrossRepo.GeminiRecoverMuBandEight

import LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2
import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

/-!
# RECOVER: Universal `mu`-Shift Laws and Stage-7 `[mu z, γ 2)` Atlas Rigidity

Proves unconditional (zero `Leveled`, zero finite-table hypotheses) general `mu`-shift
lower-bound laws for strong movers at arbitrary limit ranks `o`, and applies them to
classify the stage-7 (`n = 7`) orbit atlas on the band `[mu z, γ 2)` (`R4BandAtlas z 7`):

1. **Universal `mu`-Shift Law (`act_mu_eq_mu_app`, `act_num_mu_eq_mu_succ`)**:
   For every limit ordinal `o`, strong movers `g, h : Self ho`, and `a ≥ 1`:
   - `g(mu h) = mu (app g h)`,
   - `(num a)(mu z) = mu (num (a + 1))`,
   - whenever `y < (num (a + 1))(crit (num (a + 1)))`, `(num (a + 1))(y) < (num a)(mu z)`.
2. **All-`n` Quarter-Row Law (`value_quarter_row`, `act_num_two_pow_add_ge`)**:
   For every `k` and `1 ≤ r ≤ 2^k`, `value (2^(k + 2)) (2^k) r = 2^k + r`, so for `x < γ k`
   and `m ≤ k + 2`, `γ m ≤ (num r)(x)` propagates to `γ m ≤ (num (2^k + r))(x)`.
3. **Deep Stage-7 `mu`-Lower Bounds (`mu_twelve_gt_gamma_seven`, `mu_thirtytwo_gt_gamma_seven`)**:
   Applying `gamma_three_lt_app_mu` to the shifted movers `num 2` and `num 16` yields
   `γ 7 < mu (num 12) = 11(mu z) < 7(mu z)` and `γ 7 < mu (num 32) = 31(mu z)`.
4. **Stage-7 `[mu z, γ 2)` Atlas Rigidity (`sig7_R4`, `r4BandAtlas_seven_eq`, `separating_not_mem_r4_seven`)**:
   For every `x ∈ [mu z, γ 2)`, `sig z 7 x = sigOfRank 7 rk7_R4` (a single fixed,
   mover- and rank-independent signature). Hence `R4BandAtlas z 7 = R4BandAtlas z' 7`
   for all limit ranks `o, o'` and all strong movers `z : Self ho`, `z' : Self ho'`,
   and no stage-7 separating point `x` with `sig z 7 x ∉ Atlas z' 7` can lie in `[mu z, γ 2)`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverMuBandSeven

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

/-! ## Section 1. Universal Supremum & `mu`-Shift Laws -/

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

/-! ## Section 2. Finite Laver Quarter-Row Law & Residue Collapse -/

section QuarterRowAndResidue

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

section AbstractProps

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
variable (E : EmbeddingAlgebra α) (j : E.A)

/-- Residue-class collapse: if `m` and `r` have the same positive residue mod `2^d` and
    either output lies below `gamma E j d`, then `(num m)(x) = (num r)(x)`. -/
theorem act_num_mod_eq {d m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hr_le : r ≤ 2 ^ d)
    (hres : PositiveResidue (2 ^ d) m = r) {x : α}
    (hlt : E.act (num E j r) x < gamma E j d ∨ E.act (num E j m) x < gamma E j d) :
    E.act (num E j m) x = E.act (num E j r) x := by
  have heq : evalL d (shiftWord (m - 1)) = evalL d (shiftWord (r - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm, Nat.sub_add_cancel hr,
      hres, positiveResidue_identity hr hr_le]
  rcases hlt with hlt | hlt
  · exact (RealizeAbstractTables.equal E j d hlt heq).act x (.inr le_rfl)
  · exact (RealizeAbstractTables.equal E j d hlt heq).act x (.inl le_rfl)

/-- If `2^k ∣ m` (`m > 0`), then `gamma E j k ≤ E.crit (num E j m)`. -/
theorem crit_num_ge_of_dvd {k m : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m) :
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

/-- If `2^k ∣ m` (`m > 0`) and `x < gamma E j k`, then `num E j m` fixes `x`. -/
theorem act_num_fix_of_dvd {k m : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m) {x : α}
    (hx : x < gamma E j k) :
    E.act (num E j m) x = x :=
  E.crit_fix _ x (hx.trans_le (crit_num_ge_of_dvd E j hm hdvd))

/-- Quarter-row composition law: for `1 ≤ r ≤ 2^k` and `x < gamma E j k`, if either
    `(num (2^k + r))(x) < gamma E j (k + 2)` or `(num (2^k))((num r)(x)) < gamma E j (k + 2)`,
    then `(num (2^k + r))(x) = (num (2^k))((num r)(x))`. -/
theorem act_num_two_pow_add_eq {k r : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k) {x : α}
    (hx : x < gamma E j k)
    (hsmall : E.act (num E j (2 ^ k + r)) x < gamma E j (k + 2) ∨
              E.act (num E j (2 ^ k)) (E.act (num E j r) x) < gamma E j (k + 2)) :
    E.act (num E j (2 ^ k + r)) x = E.act (num E j (2 ^ k)) (E.act (num E j r) x) := by
  have ha_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by decide) (by omega)
  have hval := value_quarter_row hr hr_le
  have hfix : E.act (num E j (2 ^ k)) x = x := E.crit_fix _ x hx
  have hcomp : E.act (E.app (num E j (2 ^ k)) (num E j r)) x =
      E.act (num E j (2 ^ k)) (E.act (num E j r) x) := by
    conv_lhs => rw [← hfix]
    exact E.act_app _ _ x
  rcases hsmall with hlt | hlt
  · have hag := table_mul E j (2 ^ (k + 2)) hlt (2 ^ k) r ha_pos hpow hr (hr_le.trans hpow)
    rw [hval] at hag
    exact ((hag.act x (.inr le_rfl)).symm).trans hcomp
  · have hlt' : E.act (E.app (num E j (2 ^ k)) (num E j r)) x < gamma E j (k + 2) := by
      rwa [hcomp]
    have hag := table_mul E j (2 ^ (k + 2)) hlt' (2 ^ k) r ha_pos hpow hr (hr_le.trans hpow)
    rw [hval] at hag
    exact ((hag.act x (.inl le_rfl)).symm).trans hcomp

/-- Quarter-row lower-bound propagation: for `1 ≤ r ≤ 2^k`, `x < gamma E j k`, and `m ≤ k + 2`,
    `gamma E j m ≤ (num r)(x)` implies `gamma E j m ≤ (num (2^k + r))(x)`. -/
theorem act_num_two_pow_add_ge {k r m : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k) (hm : m ≤ k + 2)
    {x : α} (hx : x < gamma E j k) (hge : gamma E j m ≤ E.act (num E j r) x) :
    gamma E j m ≤ E.act (num E j (2 ^ k + r)) x := by
  by_contra! hlt
  have hlt2 : E.act (num E j (2 ^ k + r)) x < gamma E j (k + 2) := by
    rcases eq_or_lt_of_le hm with rfl | hmlt
    · exact hlt
    · exact hlt.trans (RealizeAbstractTables.strict E j hmlt)
  have heq := act_num_two_pow_add_eq E j hr hr_le hx (.inl hlt2)
  have hle : E.act (num E j r) x ≤ E.act (num E j (2 ^ k)) (E.act (num E j r) x) :=
    (E.act_strictMono _).le_apply
  rw [← heq] at hle
  exact hlt.not_ge (hge.trans hle)

end AbstractProps

end QuarterRowAndResidue

/-! ## Section 3. Verified 7th Laver Table `A_7` (`N = 128`) and Exact `γ 7`-Agreement -/

section VerifiedA7

private def a7Row : ℕ → List ℕ
  |   1 => [2, 12, 14, 112, 114, 124, 126, 128]
  |   2 => [3, 12, 15, 48, 51, 60, 63, 64, 67, 76, 79, 112, 115, 124, 127, 128]
  |   3 => [4, 8, 12, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128]
  |   4 => [5, 6, 7, 8, 109, 110, 111, 112, 117, 118, 119, 120, 125, 126, 127, 128]
  |   5 => [6, 120, 126, 128]
  |   6 => [7, 120, 127, 128]
  |   7 => [8, 112, 120, 128]
  |   8 => [9, 10, 11, 12, 109, 110, 111, 112, 121, 122, 123, 124, 125, 126, 127, 128]
  |   9 => [10, 124, 126, 128]
  |  10 => [11, 124, 127, 128]
  |  11 => [12, 112, 124, 128]
  |  12 => [13, 14, 15, 80, 93, 94, 95, 96, 109, 110, 111, 112, 125, 126, 127, 128]
  |  13 => [14, 112, 126, 128]
  |  14 => [15, 112, 127, 128]
  |  15 => [16, 32, 48, 64, 80, 96, 112, 128]
  |  16 => [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  17 => [18, 28, 30, 96, 114, 124, 126, 128]
  |  18 => [19, 28, 31, 96, 115, 124, 127, 128]
  |  19 => [20, 24, 28, 32, 52, 56, 60, 64, 84, 88, 92, 96, 116, 120, 124, 128]
  |  20 => [21, 22, 23, 24, 93, 94, 95, 96, 117, 118, 119, 120, 125, 126, 127, 128]
  |  21 => [22, 120, 126, 128]
  |  22 => [23, 120, 127, 128]
  |  23 => [24, 96, 120, 128]
  |  24 => [25, 26, 27, 28, 93, 94, 95, 96, 121, 122, 123, 124, 125, 126, 127, 128]
  |  25 => [26, 124, 126, 128]
  |  26 => [27, 124, 127, 128]
  |  27 => [28, 96, 124, 128]
  |  28 => [29, 30, 31, 32, 61, 62, 63, 64, 93, 94, 95, 96, 125, 126, 127, 128]
  |  29 => [30, 96, 126, 128]
  |  30 => [31, 96, 127, 128]
  |  31 => [32, 64, 96, 128]
  |  32 => [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  33 => [34, 44, 46, 112, 114, 124, 126, 128]
  |  34 => [35, 44, 47, 112, 115, 124, 127, 128]
  |  35 => [36, 40, 44, 48, 52, 56, 60, 64, 100, 104, 108, 112, 116, 120, 124, 128]
  |  36 => [37, 38, 39, 40, 109, 110, 111, 112, 117, 118, 119, 120, 125, 126, 127, 128]
  |  37 => [38, 120, 126, 128]
  |  38 => [39, 120, 127, 128]
  |  39 => [40, 112, 120, 128]
  |  40 => [41, 42, 43, 44, 109, 110, 111, 112, 121, 122, 123, 124, 125, 126, 127, 128]
  |  41 => [42, 124, 126, 128]
  |  42 => [43, 124, 127, 128]
  |  43 => [44, 112, 124, 128]
  |  44 => [45, 46, 47, 48, 61, 62, 63, 64, 109, 110, 111, 112, 125, 126, 127, 128]
  |  45 => [46, 112, 126, 128]
  |  46 => [47, 112, 127, 128]
  |  47 => [48, 64, 112, 128]
  |  48 => [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  49 => [50, 60, 62, 64, 114, 124, 126, 128]
  |  50 => [51, 60, 63, 64, 115, 124, 127, 128]
  |  51 => [52, 56, 60, 64, 116, 120, 124, 128]
  |  52 => [53, 54, 55, 56, 61, 62, 63, 64, 117, 118, 119, 120, 125, 126, 127, 128]
  |  53 => [54, 120, 126, 128]
  |  54 => [55, 120, 127, 128]
  |  55 => [56, 64, 120, 128]
  |  56 => [57, 58, 59, 60, 61, 62, 63, 64, 121, 122, 123, 124, 125, 126, 127, 128]
  |  57 => [58, 124, 126, 128]
  |  58 => [59, 124, 127, 128]
  |  59 => [60, 64, 124, 128]
  |  60 => [61, 62, 63, 64, 125, 126, 127, 128]
  |  61 => [62, 64, 126, 128]
  |  62 => [63, 64, 127, 128]
  |  63 => [64, 128]
  |  64 => [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  65 => [66, 76, 78, 112, 114, 124, 126, 128]
  |  66 => [67, 76, 79, 112, 115, 124, 127, 128]
  |  67 => [68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128]
  |  68 => [69, 70, 71, 72, 109, 110, 111, 112, 117, 118, 119, 120, 125, 126, 127, 128]
  |  69 => [70, 120, 126, 128]
  |  70 => [71, 120, 127, 128]
  |  71 => [72, 112, 120, 128]
  |  72 => [73, 74, 75, 76, 109, 110, 111, 112, 121, 122, 123, 124, 125, 126, 127, 128]
  |  73 => [74, 124, 126, 128]
  |  74 => [75, 124, 127, 128]
  |  75 => [76, 112, 124, 128]
  |  76 => [77, 78, 79, 80, 93, 94, 95, 96, 109, 110, 111, 112, 125, 126, 127, 128]
  |  77 => [78, 112, 126, 128]
  |  78 => [79, 112, 127, 128]
  |  79 => [80, 96, 112, 128]
  |  80 => [81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  81 => [82, 92, 94, 96, 114, 124, 126, 128]
  |  82 => [83, 92, 95, 96, 115, 124, 127, 128]
  |  83 => [84, 88, 92, 96, 116, 120, 124, 128]
  |  84 => [85, 86, 87, 88, 93, 94, 95, 96, 117, 118, 119, 120, 125, 126, 127, 128]
  |  85 => [86, 120, 126, 128]
  |  86 => [87, 120, 127, 128]
  |  87 => [88, 96, 120, 128]
  |  88 => [89, 90, 91, 92, 93, 94, 95, 96, 121, 122, 123, 124, 125, 126, 127, 128]
  |  89 => [90, 124, 126, 128]
  |  90 => [91, 124, 127, 128]
  |  91 => [92, 96, 124, 128]
  |  92 => [93, 94, 95, 96, 125, 126, 127, 128]
  |  93 => [94, 96, 126, 128]
  |  94 => [95, 96, 127, 128]
  |  95 => [96, 128]
  |  96 => [97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  |  97 => [98, 108, 110, 112, 114, 124, 126, 128]
  |  98 => [99, 108, 111, 112, 115, 124, 127, 128]
  |  99 => [100, 104, 108, 112, 116, 120, 124, 128]
  | 100 => [101, 102, 103, 104, 109, 110, 111, 112, 117, 118, 119, 120, 125, 126, 127, 128]
  | 101 => [102, 120, 126, 128]
  | 102 => [103, 120, 127, 128]
  | 103 => [104, 112, 120, 128]
  | 104 => [105, 106, 107, 108, 109, 110, 111, 112, 121, 122, 123, 124, 125, 126, 127, 128]
  | 105 => [106, 124, 126, 128]
  | 106 => [107, 124, 127, 128]
  | 107 => [108, 112, 124, 128]
  | 108 => [109, 110, 111, 112, 125, 126, 127, 128]
  | 109 => [110, 112, 126, 128]
  | 110 => [111, 112, 127, 128]
  | 111 => [112, 128]
  | 112 => [113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
  | 113 => [114, 124, 126, 128]
  | 114 => [115, 124, 127, 128]
  | 115 => [116, 120, 124, 128]
  | 116 => [117, 118, 119, 120, 125, 126, 127, 128]
  | 117 => [118, 120, 126, 128]
  | 118 => [119, 120, 127, 128]
  | 119 => [120, 128]
  | 120 => [121, 122, 123, 124, 125, 126, 127, 128]
  | 121 => [122, 124, 126, 128]
  | 122 => [123, 124, 127, 128]
  | 123 => [124, 128]
  | 124 => [125, 126, 127, 128]
  | 125 => [126, 128]
  | 126 => [127, 128]
  | 127 => [128]
  | _   => []

private def a7 (a b : ℕ) : ℕ :=
  if a = 128 then b
  else
    let r := a7Row a
    if r.length = 0 then 0 else r.getD ((b - 1) % r.length) 0

private def checkA7Row (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let x := a7 a (b + 1)
    (a7 a (b + 2) == a7 x (a + 1)) && decide (a < x) && decide (x ≤ 128) && checkA7Row a b

private def checkA7One (a : ℕ) : Bool :=
  let L := (a7Row a).length
  decide (0 < L) && (a7 a 1 == a + 1) && checkA7Row a L

private def checkA7Range (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkA7One (lo + k) && checkA7Range lo k

private theorem checkA7_1 : checkA7Range 1 32 = true := by decide
private theorem checkA7_2 : checkA7Range 33 32 = true := by decide
private theorem checkA7_3 : checkA7Range 65 32 = true := by decide
private theorem checkA7_4 : checkA7Range 97 31 = true := by decide

private theorem checkA7Range_spec {lo len a : ℕ} (h : checkA7Range lo len = true)
    (hlo : lo ≤ a) (hhi : a < lo + len) : checkA7One a = true := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkA7Range, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show a < lo + k + 1 by omega) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkA7All_spec {a : ℕ} (ha0 : 0 < a) (han : a ≤ 127) :
    0 < (a7Row a).length ∧ a7 a 1 = a + 1 ∧ checkA7Row a (a7Row a).length = true := by
  have h1 : checkA7One a = true := by
    by_cases h32 : a < 33
    · exact checkA7Range_spec checkA7_1 (by omega) h32
    · by_cases h64 : a < 65
      · exact checkA7Range_spec checkA7_2 (by omega) h64
      · by_cases h96 : a < 97
        · exact checkA7Range_spec checkA7_3 (by omega) h96
        · exact checkA7Range_spec checkA7_4 (by omega) (by omega)
  simp only [checkA7One, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem checkA7Row_spec {a n b : ℕ} (h : checkA7Row a n = true) (hb : b < n) :
    a7 a (b + 2) = a7 (a7 a (b + 1)) (a + 1) ∧ a < a7 a (b + 1) ∧ a7 a (b + 1) ≤ 128 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkA7Row, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private theorem a7_mod_period {a b : ℕ} (ha : a ≠ 128) (hL : 0 < (a7Row a).length) :
    a7 a (b + 1) = a7 a (b % (a7Row a).length + 1) := by
  simp only [a7, ha, ↓reduceIte, hL.ne', Nat.add_sub_cancel, Nat.mod_mod]

private theorem a7_mod_period_succ {a b : ℕ} (ha : a ≠ 128) (hL : 0 < (a7Row a).length) :
    a7 a (b + 2) = a7 a (b % (a7Row a).length + 2) := by
  have h1 : (b + 1) % (a7Row a).length = (b % (a7Row a).length + 1) % (a7Row a).length := by
    simp [Nat.add_mod]
  simp only [a7, ha, ↓reduceIte, hL.ne']
  change (a7Row a).getD ((b + 1) % (a7Row a).length) 0 =
    (a7Row a).getD ((b % (a7Row a).length + 1) % (a7Row a).length) 0
  rw [h1]

private theorem a7_eq_value :
    ∀ a b, 0 < a → a ≤ 128 → 0 < b → b ≤ 128 → a7 a b = value 128 a b := by
  have hmain : ∀ k, k < 128 → ∀ b, 0 < b → b ≤ 128 → a7 (128 - k) b = value 128 (128 - k) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb128
      cases k with
      | zero =>
        simp only [Nat.sub_zero, a7, ↓reduceIte]
        exact ((value_source 128).top hb hb128).symm
      | succ k =>
        set a := 128 - (k + 1)
        have ha_pos : 0 < a := by omega
        have ha_lt : a < 128 := by omega
        obtain ⟨hL, hfirst, hrow⟩ := checkA7All_spec ha_pos (by omega)
        induction b with
        | zero => omega
        | succ b ihb =>
          cases b with
          | zero =>
            rw [hfirst]
            exact ((value_source 128).first ha_pos ha_lt).symm
          | succ b =>
            have hmod : b % (a7Row a).length < (a7Row a).length := Nat.mod_lt b hL
            obtain ⟨hrec, hgt, hle⟩ := checkA7Row_spec hrow hmod
            rw [← a7_mod_period ha_lt.ne hL, ← a7_mod_period_succ ha_lt.ne hL] at hrec
            rw [← a7_mod_period ha_lt.ne hL] at hgt hle
            have hprev : a7 a (b + 1) = value 128 a (b + 1) := ihb (by omega) (by omega)
            rw [hrec]
            set x := a7 a (b + 1)
            have hk' : 128 - x < k + 1 := by omega
            have hk'128 : 128 - x < 128 := by omega
            have hsub : 128 - (128 - x) = x := by omega
            have hhi := ih (128 - x) hk' hk'128 (a + 1) (by omega) (by omega)
            rw [hsub] at hhi
            rw [hhi, hprev]
            exact ((value_source 128).next ha_pos ha_lt (by omega) (by omega)).symm
  intro a b ha ha128 hb hb128
  have h := hmain (128 - a) (by omega) b hb hb128
  have hsub : 128 - (128 - a) = a := by omega
  rwa [hsub] at h

section A7Helpers

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem agree_a7_lt (z : Self ho) {γ : Set.Iio o} (hγ : γ < RealizeAbstractTables.gamma (Alg) z 7)
    {a b c : ℕ} (ha0 : 0 < a) (ha : a ≤ 128) (hb0 : 0 < b) (hb : b ≤ 128)
    (hval : a7 a b = c) :
    Agree (Alg) γ ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  have hhigh : γ < (Alg).crit (num (Alg) z 128) := by
    simpa [RealizeAbstractTables.gamma] using hγ
  have hag := table_mul (Alg) z 128 hhigh a b ha0 ha hb0 hb
  rwa [← a7_eq_value a b ha0 ha hb0 hb, hval] at hag

private theorem crit_num_eq_gamma_of_a7 (z : Self ho) {m k : ℕ} (hm0 : 0 < m)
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

private theorem act_num_gamma_eq_of_a7 (z : Self ho) {a k c r : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 128) (hk : 2 ^ k ≤ 128) (hr : r < 7)
    (hval : a7 a (2 ^ k) = c) (hc0 : 0 < c) (hdvd : 2 ^ r ∣ c) (hndvd : ¬ 2 ^ (r + 1) ∣ c) :
    (Alg).act (num (Alg) z a) (gamma (Alg) z k) = gamma (Alg) z r := by
  have hlt : gamma (Alg) z r < gamma (Alg) z 7 := RealizeAbstractTables.strict (Alg) z hr
  have hag := agree_a7_lt z hlt ha0 ha (Nat.two_pow_pos k) hk hval
  have hcc : (Alg).crit (num (Alg) z c) = gamma (Alg) z r := crit_num_eq_gamma_of_a7 z hc0 hdvd hndvd
  have hc := hag.crit (.inr hcc.le)
  rw [(Alg).crit_app, hcc] at hc
  exact hc

private theorem act_num_gamma_ge_seven_of_a7 (z : Self ho) {a k : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 128) (hk : 2 ^ k ≤ 128) (hval : a7 a (2 ^ k) = 128) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z a) (gamma (Alg) z k) := by
  by_contra! hlt
  have hag := agree_a7_lt z hlt ha0 ha (Nat.two_pow_pos k) hk hval
  have hc := hag.crit (.inl (by rw [(Alg).crit_app]; exact le_rfl))
  rw [(Alg).crit_app] at hc
  exact hlt.ne hc

private theorem act_num_ge_seven_of_a7_comp (z : Self ho) {a b c : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 128) (hb0 : 0 < b) (hb : b ≤ 128) (hval : a7 a b = c)
    {x : Set.Iio o} (hx : x < (Alg).crit (num (Alg) z a))
    (hge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x)) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z c) x := by
  by_contra! hlt
  have hag := agree_a7_lt z hlt ha0 ha hb0 hb hval
  have heq := hag.act x (.inr le_rfl)
  have hfix : (Alg).act (num (Alg) z a) x = x := (Alg).crit_fix _ x hx
  have hcomp : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ x
  rw [hcomp] at heq
  exact hlt.not_ge (heq ▸ hge)

end A7Helpers

end VerifiedA7

/-! ## Section 4. Deep Stage-7 `mu`-Lower Bounds and the 70 Dead Numerals -/

section Stage7MuLowerBounds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem k2_eq_gamma_two (z : Self ho) : k2 z = gamma (Alg) z 2 := by
  have hk0 : (Alg).crit z = gamma (Alg) z 0 := by simp [RealizeAbstractTables.gamma, RealizeAbstractTables.one]
  have hk1 : k1 z = gamma (Alg) z 1 := by
    change (Alg).act z ((Alg).crit z) = gamma (Alg) z 1
    rw [hk0, ← RealizeAbstractTables.one (Alg) z]
    exact act_num_gamma_eq_of_a7 z (a := 1) (k := 0) (c := 2) (r := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (Alg).act z (k1 z) = gamma (Alg) z 2
  rw [hk1, ← RealizeAbstractTables.one (Alg) z]
  exact act_num_gamma_eq_of_a7 z (a := 1) (k := 1) (c := 12) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem mu_lt_gamma_two (z : Self ho) : mu z < gamma (Alg) z 2 := by
  rw [← k2_eq_gamma_two z]
  exact mu_lt_k2 z

private theorem gamma_zero_lt_mu (z : Self ho) : gamma (Alg) z 0 < mu z := by
  have hk0 : gamma (Alg) z 0 = (Alg).crit z := by simp [RealizeAbstractTables.gamma, RealizeAbstractTables.one]
  rw [hk0]
  exact ((Alg).crit_lt z).trans (k1_lt_mu z)

/-- Helper: if `g = num (a + 1)` has `g(crit g) = γ r` and `g(γ k) ≥ γ 7` with `k < r`,
    then `γ 7 < (num a)(mu z)`. -/
private theorem dead_mu_of_crit_image (z : Self ho) {a k r : ℕ} (ha : 0 < a) (hkr : k < r)
    (hcrit : (Alg).act (num (Alg) z (a + 1)) ((Alg).crit (num (Alg) z (a + 1))) = gamma (Alg) z r)
    (hge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z (a + 1)) (gamma (Alg) z k)) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z a) (mu z) := by
  have hlt : gamma (Alg) z k < (Alg).act (num (Alg) z (a + 1)) ((Alg).crit (num (Alg) z (a + 1))) := by
    rw [hcrit]
    exact RealizeAbstractTables.strict (Alg) z hkr
  exact hge.trans_lt (act_num_mu_gt_of_lt_crit_image z ha hlt)

/-- Base case `m = 5`: `γ 7 < 5(mu z)`. -/
private theorem dead_mu_5 (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z 5) (mu z) := by
  have hc6 : (Alg).crit (num (Alg) z 6) = gamma (Alg) z 1 :=
    crit_num_eq_gamma_of_a7 z (m := 6) (k := 1) (by decide) (by decide) (by decide)
  have himg : (Alg).act (num (Alg) z 6) ((Alg).crit (num (Alg) z 6)) = gamma (Alg) z 3 := by
    rw [hc6]
    exact act_num_gamma_eq_of_a7 z (a := 6) (k := 1) (c := 120) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 6) (gamma (Alg) z 2) :=
    act_num_gamma_ge_seven_of_a7 z (a := 6) (k := 2) (by decide) (by decide) (by decide) (by decide)
  exact dead_mu_of_crit_image z (a := 5) (k := 2) (r := 3) (by decide) (by decide) himg hge

/-- Base case `m = 6`: `γ 7 < 6(mu z)`. -/
private theorem dead_mu_6 (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z 6) (mu z) := by
  have hc7 : (Alg).crit (num (Alg) z 7) = gamma (Alg) z 0 :=
    crit_num_eq_gamma_of_a7 z (m := 7) (k := 0) (by decide) (by decide) (by decide)
  have himg : (Alg).act (num (Alg) z 7) ((Alg).crit (num (Alg) z 7)) = gamma (Alg) z 3 := by
    rw [hc7]
    exact act_num_gamma_eq_of_a7 z (a := 7) (k := 0) (c := 8) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 7) (gamma (Alg) z 2) :=
    act_num_gamma_ge_seven_of_a7 z (a := 7) (k := 2) (by decide) (by decide) (by decide) (by decide)
  exact dead_mu_of_crit_image z (a := 6) (k := 2) (r := 3) (by decide) (by decide) himg hge

/-- Base case `m = 13`: `γ 7 < 13(mu z)`. -/
private theorem dead_mu_13 (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z 13) (mu z) := by
  have hc14 : (Alg).crit (num (Alg) z 14) = gamma (Alg) z 1 :=
    crit_num_eq_gamma_of_a7 z (m := 14) (k := 1) (by decide) (by decide) (by decide)
  have himg : (Alg).act (num (Alg) z 14) ((Alg).crit (num (Alg) z 14)) = gamma (Alg) z 4 := by
    rw [hc14]
    exact act_num_gamma_eq_of_a7 z (a := 14) (k := 1) (c := 112) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 14) (gamma (Alg) z 2) :=
    act_num_gamma_ge_seven_of_a7 z (a := 14) (k := 2) (by decide) (by decide) (by decide) (by decide)
  exact dead_mu_of_crit_image z (a := 13) (k := 2) (r := 4) (by decide) (by decide) himg hge

/-- Base case `m = 14`: `γ 7 < 14(mu z)`. -/
private theorem dead_mu_14 (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z 14) (mu z) := by
  have hc15 : (Alg).crit (num (Alg) z 15) = gamma (Alg) z 0 :=
    crit_num_eq_gamma_of_a7 z (m := 15) (k := 0) (by decide) (by decide) (by decide)
  have himg : (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z 15)) = gamma (Alg) z 4 := by
    rw [hc15]
    exact act_num_gamma_eq_of_a7 z (a := 15) (k := 0) (c := 16) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 15) (gamma (Alg) z 3) :=
    act_num_gamma_ge_seven_of_a7 z (a := 15) (k := 3) (by decide) (by decide) (by decide) (by decide)
  exact dead_mu_of_crit_image z (a := 14) (k := 3) (r := 4) (by decide) (by decide) himg hge

/-- Base case `m = 47`: `γ 7 < 47(mu z)`. -/
private theorem dead_mu_47 (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z 47) (mu z) := by
  have hc48 : (Alg).crit (num (Alg) z 48) = gamma (Alg) z 4 :=
    crit_num_eq_gamma_of_a7 z (m := 48) (k := 4) (by decide) (by decide) (by decide)
  have himg : (Alg).act (num (Alg) z 48) ((Alg).crit (num (Alg) z 48)) = gamma (Alg) z 6 := by
    rw [hc48]
    exact act_num_gamma_eq_of_a7 z (a := 48) (k := 4) (c := 64) (r := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 48) (gamma (Alg) z 5) :=
    act_num_gamma_ge_seven_of_a7 z (a := 48) (k := 5) (by decide) (by decide) (by decide) (by decide)
  exact dead_mu_of_crit_image z (a := 47) (k := 5) (r := 6) (by decide) (by decide) himg hge

/-- Congruence helper: `Agree` chains under right-application by `num z s`. -/
private theorem agree_step_a7 (z : Self ho) {γ : Set.Iio o} (hγ : γ < gamma (Alg) z 7)
    {g : Self ho} {a s c : ℕ}
    (hg : Agree (Alg) γ g (num (Alg) z a))
    (ha0 : 0 < a) (ha : a ≤ 128) (hs0 : 0 < s) (hs : s ≤ 128) (hval : a7 a s = c) :
    Agree (Alg) γ ((Alg).app g (num (Alg) z s)) (num (Alg) z c) :=
  (hg.right (num (Alg) z s)).trans (agree_a7_lt z hγ ha0 ha hs0 hs hval)

/-- Deep base case `m = 11`: `γ 7 ≤ 12(mu (num 2))` and `γ 7 < mu (num 12) = 11(mu z)`. -/
private theorem act_twelve_mu_two_ge_gamma_seven (z : Self ho) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 12) (mu (num (Alg) z 2)) := by
  let b : Self ho := num (Alg) z 2
  have hge_g3 : gamma (Alg) z 7 ≤ gamma (Alg) b 3 := by
    by_contra! hlt
    have h1 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 1) (num (Alg) z 2) :=
      Agree.refl (gamma (Alg) b 3) (num (Alg) z 2)
    have h2 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 2) (num (Alg) z 12) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 1)]
      exact agree_step_a7 z hlt h1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h3 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 3) (num (Alg) z 14) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 2)]
      exact agree_step_a7 z hlt h2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h4 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 4) (num (Alg) z 112) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 3)]
      exact agree_step_a7 z hlt h3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h5 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 5) (num (Alg) z 114) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 4)]
      exact agree_step_a7 z hlt h4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h6 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 6) (num (Alg) z 124) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 5)]
      exact agree_step_a7 z hlt h5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h7 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 7) (num (Alg) z 126) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 6)]
      exact agree_step_a7 z hlt h6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h8 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 8) (num (Alg) z 128) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 7)]
      exact agree_step_a7 z hlt h7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hc := h8.crit (.inl le_rfl)
    exact hlt.ne hc
  have hgt : gamma (Alg) z 7 < (Alg).act (num (Alg) b 2) (mu b) :=
    hge_g3.trans_lt (gamma_three_lt_app_mu b)
  by_contra! hlt
  have h2 : Agree (Alg) ((Alg).act (num (Alg) z 12) (mu b)) (num (Alg) b 2) (num (Alg) z 12) := by
    rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 1)]
    exact agree_a7_lt z hlt (by decide) (by decide) (by decide) (by decide) (by decide)
  have heq := h2.act (mu b) (.inr le_rfl)
  exact hlt.not_ge (heq ▸ hgt.le)

private theorem mu_two_lt_gamma_four (z : Self ho) :
    mu (num (Alg) z 2) < gamma (Alg) z 4 := by
  let b : Self ho := num (Alg) z 2
  have hc2 : (Alg).crit b = gamma (Alg) z 1 :=
    crit_num_eq_gamma_of_a7 z (m := 2) (k := 1) (by decide) (by decide) (by decide)
  have hk1 : k1 b = gamma (Alg) z 2 := by
    change (Alg).act b ((Alg).crit b) = gamma (Alg) z 2
    rw [hc2]
    exact act_num_gamma_eq_of_a7 z (a := 2) (k := 1) (c := 12) (r := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hk2 : k2 b = gamma (Alg) z 4 := by
    change (Alg).act b (k1 b) = gamma (Alg) z 4
    rw [hk1]
    exact act_num_gamma_eq_of_a7 z (a := 2) (k := 2) (c := 48) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← hk2]
  exact mu_lt_k2 b

/-- Deep Stage-7 `mu`-lower bound: `γ 7 < mu (num 12) = 11(mu z)`. -/
theorem mu_twelve_gt_gamma_seven (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z 11) (mu z) := by
  have hc12 : (Alg).crit (num (Alg) z 12) = gamma (Alg) z 2 :=
    crit_num_eq_gamma_of_a7 z (m := 12) (k := 2) (by decide) (by decide) (by decide)
  have himg12 : (Alg).act (num (Alg) z 12) ((Alg).crit (num (Alg) z 12)) = gamma (Alg) z 4 := by
    rw [hc12]
    exact act_num_gamma_eq_of_a7 z (a := 12) (k := 2) (c := 80) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlt : mu (num (Alg) z 2) < (Alg).act (num (Alg) z 12) ((Alg).crit (num (Alg) z 12)) := by
    rw [himg12]; exact mu_two_lt_gamma_four z
  exact (act_twelve_mu_two_ge_gamma_seven z).trans_lt
    (act_num_mu_gt_of_lt_crit_image z (a := 11) (by decide) hlt)

/-- Deep Stage-7 `mu`-lower bound: `γ 7 < mu (num 32) = 31(mu z)`. -/
theorem mu_thirtytwo_gt_gamma_seven (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act (num (Alg) z 31) (mu z) := by
  let b : Self ho := num (Alg) z 16
  have hge_g3 : gamma (Alg) z 7 ≤ gamma (Alg) b 3 := by
    by_contra! hlt
    have h1 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 1) (num (Alg) z 16) :=
      Agree.refl (gamma (Alg) b 3) (num (Alg) z 16)
    have h2 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 2) (num (Alg) z 32) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 1)]
      exact agree_step_a7 z hlt h1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h3 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 3) (num (Alg) z 48) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 2)]
      exact agree_step_a7 z hlt h2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h4 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 4) (num (Alg) z 64) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 3)]
      exact agree_step_a7 z hlt h3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h5 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 5) (num (Alg) z 80) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 4)]
      exact agree_step_a7 z hlt h4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h6 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 6) (num (Alg) z 96) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 5)]
      exact agree_step_a7 z hlt h5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h7 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 7) (num (Alg) z 112) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 6)]
      exact agree_step_a7 z hlt h6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h8 : Agree (Alg) (gamma (Alg) b 3) (num (Alg) b 8) (num (Alg) z 128) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 7)]
      exact agree_step_a7 z hlt h7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hc := h8.crit (.inl le_rfl)
    exact hlt.ne hc
  have hgt : gamma (Alg) z 7 < (Alg).act (num (Alg) b 2) (mu b) :=
    hge_g3.trans_lt (gamma_three_lt_app_mu b)
  have hge32 : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 32) (mu b) := by
    by_contra! hlt
    have h2 : Agree (Alg) ((Alg).act (num (Alg) z 32) (mu b)) (num (Alg) b 2) (num (Alg) z 32) := by
      rw [RealizeAbstractTables.succ (Alg) b (by decide : 0 < 1)]
      exact agree_a7_lt z hlt (by decide) (by decide) (by decide) (by decide) (by decide)
    have heq := h2.act (mu b) (.inr le_rfl)
    exact hlt.not_ge (heq ▸ hgt.le)
  have hc16 : (Alg).crit b = gamma (Alg) z 4 :=
    crit_num_eq_gamma_of_a7 z (m := 16) (k := 4) (by decide) (by decide) (by decide)
  have hk1b : k1 b = gamma (Alg) z 5 := by
    change (Alg).act b ((Alg).crit b) = gamma (Alg) z 5
    rw [hc16]
    exact act_num_gamma_eq_of_a7 z (a := 16) (k := 4) (c := 32) (r := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hk2b : k2 b = gamma (Alg) z 6 := by
    change (Alg).act b (k1 b) = gamma (Alg) z 6
    rw [hk1b]
    exact act_num_gamma_eq_of_a7 z (a := 16) (k := 5) (c := 64) (r := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc32 : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 :=
    crit_num_eq_gamma_of_a7 z (m := 32) (k := 5) (by decide) (by decide) (by decide)
  have himg32 : (Alg).act (num (Alg) z 32) ((Alg).crit (num (Alg) z 32)) = gamma (Alg) z 6 := by
    rw [hc32]
    exact act_num_gamma_eq_of_a7 z (a := 32) (k := 5) (c := 64) (r := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlt : mu b < (Alg).act (num (Alg) z 32) ((Alg).crit (num (Alg) z 32)) := by
    rw [himg32, ← hk2b]
    exact mu_lt_k2 b
  exact hge32.trans_lt (act_num_mu_gt_of_lt_crit_image z (a := 31) (by decide) hlt)

/-- Ordering of `3(x) < 2(x) < 1(x)` on `[mu z, γ 2)`. -/
private theorem three_lt_two_of_mem_r4 (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < gamma (Alg) z 2) :
    (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 2) x := by
  have hhi' : x < k2 z := by rwa [k2_eq_gamma_two z]
  rw [RealizeAbstractTables.succ (Alg) z (by decide : 0 < 2), act_app_lt_act_iff,
    adj_z_eq_k1_of_mem_Ico z hlo hhi']
  have hk1 : k1 z = gamma (Alg) z 1 := by
    change (Alg).act z ((Alg).crit z) = gamma (Alg) z 1
    have hk0 : (Alg).crit z = gamma (Alg) z 0 := by simp [RealizeAbstractTables.gamma, RealizeAbstractTables.one]
    rw [hk0, ← RealizeAbstractTables.one (Alg) z]
    exact act_num_gamma_eq_of_a7 z (a := 1) (k := 0) (c := 2) (r := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change x < (Alg).act (num (Alg) z 2) (k1 z)
  rw [hk1]
  have h2k1 : (Alg).act (num (Alg) z 2) (gamma (Alg) z 1) = gamma (Alg) z 2 :=
    act_num_gamma_eq_of_a7 z (a := 2) (k := 1) (c := 12) (r := 2)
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

/-- Base case `m = 10` (corollary of `m = 11`): `γ 7 ≤ 10(mu z)`. -/
private theorem dead_mu_10 (z : Self ho) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 10) (mu z) := by
  have hc8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 :=
    crit_num_eq_gamma_of_a7 z (m := 8) (k := 3) (by decide) (by decide) (by decide)
  have hmu8 : mu z < (Alg).crit (num (Alg) z 8) := by
    rw [hc8]
    exact (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 3))
  have h83 : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 3) (mu z)) := by
    by_contra! hlt
    have hag := agree_a7_lt z hlt (a := 8) (b := 3) (c := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hfix : (Alg).act (num (Alg) z 8) (mu z) = mu z := (Alg).crit_fix _ _ hmu8
    have hcomp : (Alg).act ((Alg).app (num (Alg) z 8) (num (Alg) z 3)) (mu z) =
        (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 3) (mu z)) := by
      conv_lhs => rw [← hfix]
      exact (Alg).act_app _ _ (mu z)
    have heq := hag.act (mu z) (.inl (by rw [hcomp]))
    rw [hcomp] at heq
    exact (mu_twelve_gt_gamma_seven z).not_ge (heq ▸ hlt.le)
  have h32 : (Alg).act (num (Alg) z 3) (mu z) < (Alg).act (num (Alg) z 2) (mu z) :=
    three_lt_two_of_mem_r4 z le_rfl (mu_lt_gamma_two z)
  have h82 : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 2) (mu z)) :=
    h83.trans (((Alg).act_strictMono (num (Alg) z 8)) h32).le
  exact act_num_ge_seven_of_a7_comp z (a := 8) (b := 2) (c := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) hmu8 h82

/-- Base case `m = 9` (corollary of `m = 11`): `γ 7 ≤ 9(mu z)`. -/
private theorem dead_mu_9 (z : Self ho) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 9) (mu z) := by
  have hc8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 :=
    crit_num_eq_gamma_of_a7 z (m := 8) (k := 3) (by decide) (by decide) (by decide)
  have hmu8 : mu z < (Alg).crit (num (Alg) z 8) := by
    rw [hc8]
    exact (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 3))
  have h82 : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 2) (mu z)) := by
    by_contra! hlt
    have hag := agree_a7_lt z hlt (a := 8) (b := 2) (c := 10)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hfix : (Alg).act (num (Alg) z 8) (mu z) = mu z := (Alg).crit_fix _ _ hmu8
    have hcomp : (Alg).act ((Alg).app (num (Alg) z 8) (num (Alg) z 2)) (mu z) =
        (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 2) (mu z)) := by
      conv_lhs => rw [← hfix]
      exact (Alg).act_app _ _ (mu z)
    have heq := hag.act (mu z) (.inl (by rw [hcomp]))
    rw [hcomp] at heq
    exact (dead_mu_10 z).not_gt (heq ▸ hlt)
  have h21 : (Alg).act (num (Alg) z 2) (mu z) < (Alg).act (num (Alg) z 1) (mu z) :=
    two_lt_one_of_mem_r4 z le_rfl (mu_lt_gamma_two z)
  have h81 : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 1) (mu z)) :=
    h82.trans (((Alg).act_strictMono (num (Alg) z 8)) h21).le
  exact act_num_ge_seven_of_a7_comp z (a := 8) (b := 1) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) hmu8 h81

/-- Base case `m = 7` (corollary of `m = 11`): `γ 7 ≤ 7(mu z)`. -/
private theorem dead_mu_7 (z : Self ho) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 7) (mu z) := by
  let g33 : Self ho := (Alg).app (num (Alg) z 3) (num (Alg) z 3)
  have hge33 : gamma (Alg) z 7 ≤ (Alg).act g33 (mu (num (Alg) z 2)) := by
    by_contra! hlt
    have hag := agree_a7_lt z hlt (a := 3) (b := 3) (c := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have heq := hag.act (mu (num (Alg) z 2)) (.inl le_rfl)
    exact (act_twelve_mu_two_ge_gamma_seven z).not_gt (heq ▸ hlt)
  have hk1_33 : k1 g33 = gamma (Alg) z 4 := by
    have hlt4 : gamma (Alg) z 4 < gamma (Alg) z 7 := RealizeAbstractTables.strict (Alg) z (by decide)
    have hag := agree_a7_lt z hlt4 (a := 3) (b := 3) (c := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hc12 : (Alg).crit (num (Alg) z 12) = gamma (Alg) z 2 :=
      crit_num_eq_gamma_of_a7 z (m := 12) (k := 2) (by decide) (by decide) (by decide)
    have hc33 : (Alg).crit g33 = gamma (Alg) z 2 := by
      have hlt24 : (Alg).crit (num (Alg) z 12) ≤ gamma (Alg) z 4 := by
        rw [hc12]; exact (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 4)).le
      exact (hag.crit (.inr hlt24)).trans hc12
    have himg12 : (Alg).act (num (Alg) z 12) (gamma (Alg) z 2) = gamma (Alg) z 4 :=
      act_num_gamma_eq_of_a7 z (a := 12) (k := 2) (c := 80) (r := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change (Alg).act g33 ((Alg).crit g33) = gamma (Alg) z 4
    rw [hc33]
    exact (hag.act (gamma (Alg) z 2) (.inr himg12.le)).trans himg12
  have hlt_mu33 : (Alg).act g33 (mu (num (Alg) z 2)) < mu g33 := by
    apply act_z_lt_mu g33
    change mu (num (Alg) z 2) < k1 g33
    rw [hk1_33]
    exact mu_two_lt_gamma_four z
  have hmu33_eq : mu g33 = (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 2) (mu z)) := by
    rw [← act_mu_eq_mu_app (num (Alg) z 3) (num (Alg) z 3),
      ← act_num_mu_eq_mu_succ z (a := 2) (by decide)]
  have h43_ge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) (mu z)) := by
    have hcomp : (Alg).act (num (Alg) z 4) ((Alg).act (num (Alg) z 3) (mu z)) =
        (Alg).act (num (Alg) z 3) ((Alg).act z (mu z)) := by
      rw [RealizeAbstractTables.succ (Alg) z (by decide : 0 < 3), (Alg).act_app]
    rw [hcomp]
    have h2le1 : (Alg).act (num (Alg) z 2) (mu z) ≤ (Alg).act z (mu z) := self_app_le z (mu z)
    have hle : mu g33 ≤ (Alg).act (num (Alg) z 3) ((Alg).act z (mu z)) := by
      rw [hmu33_eq]
      exact ((Alg).act_strictMono (num (Alg) z 3)).monotone h2le1
    exact (hge33.trans_lt hlt_mu33).le.trans hle
  have hmu4 : mu z < (Alg).crit (num (Alg) z 4) := by
    have hc4 : (Alg).crit (num (Alg) z 4) = gamma (Alg) z 2 :=
      crit_num_eq_gamma_of_a7 z (m := 4) (k := 2) (by decide) (by decide) (by decide)
    rw [hc4]; exact mu_lt_gamma_two z
  exact act_num_ge_seven_of_a7_comp z (a := 4) (b := 3) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) hmu4 h43_ge

/-- All 8 dead numerals in `{1..16}`. -/
private theorem dead_mu_le_16 (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm16 : m ≤ 16)
    (h4 : ¬ 4 ∣ m) (h1 : m % 16 ≠ 1) (h2 : m % 16 ≠ 2) (h3 : m % 16 ≠ 3) (h15 : m ≠ 15) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z m) (mu z) := by
  have hcases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 13 ∨ m = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dead_mu_5 z).le
  · exact (dead_mu_6 z).le
  · exact dead_mu_7 z
  · exact dead_mu_9 z
  · exact dead_mu_10 z
  · exact (mu_twelve_gt_gamma_seven z).le
  · exact (dead_mu_13 z).le
  · exact (dead_mu_14 z).le

/-- Lift from `{1..16}` to `{17..32}` via `a7 16 r = 16 + r` plus `m = 31`. -/
private theorem dead_mu_le_32 (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm32 : m ≤ 32)
    (h4 : ¬ 4 ∣ m) (h1 : m % 16 ≠ 1) (h2 : m % 16 ≠ 2) (h3 : m % 16 ≠ 3) (h15 : m ≠ 15) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z m) (mu z) := by
  by_cases hle16 : m ≤ 16
  · exact dead_mu_le_16 z hm0 hle16 h4 h1 h2 h3 h15
  · by_cases hm31 : m = 31
    · rw [hm31]; exact (mu_thirtytwo_gt_gamma_seven z).le
    · set r := m - 16
      have hr_cases : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 ∨ r = 14 := by omega
      have hrm : m = 16 + r := by omega
      have ha16r : a7 16 r = m := by
        rw [hrm]
        rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr] <;> decide
      have hr_dead : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z r) (mu z) :=
        dead_mu_le_16 z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hmu16 : mu z < (Alg).crit (num (Alg) z 16) := by
        have hc16 : (Alg).crit (num (Alg) z 16) = gamma (Alg) z 4 :=
          crit_num_eq_gamma_of_a7 z (m := 16) (k := 4) (by decide) (by decide) (by decide)
        rw [hc16]
        exact (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 4))
      have hge16r : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z r) (mu z)) :=
        hr_dead.trans ((Alg).act_strictMono (num (Alg) z 16)).le_apply
      exact act_num_ge_seven_of_a7_comp z (a := 16) (b := r) (c := m)
        (by decide) (by decide) (by omega) (by omega) ha16r hmu16 hge16r

/-- Lift from `{1..32}` to `{33..64}` via `act_num_two_pow_add_ge (k := 5)` plus `m = 47`. -/
private theorem dead_mu_le_64 (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm64 : m ≤ 64)
    (h4 : ¬ 4 ∣ m) (h1 : m % 16 ≠ 1) (h2 : m % 16 ≠ 2) (h3 : m % 16 ≠ 3) (h15 : m ≠ 15) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z m) (mu z) := by
  by_cases hle32 : m ≤ 32
  · exact dead_mu_le_32 z hm0 hle32 h4 h1 h2 h3 h15
  · by_cases hm47 : m = 47
    · rw [hm47]; exact (dead_mu_47 z).le
    · set r := m - 32
      have hrm : 2 ^ 5 + r = m := by omega
      have hr_dead : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z r) (mu z) :=
        dead_mu_le_32 z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hmu5 : mu z < gamma (Alg) z 5 :=
        (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 5))
      rw [← hrm]
      exact act_num_two_pow_add_ge (Alg) z (k := 5) (r := r) (m := 7)
        (by omega) (by omega) (by decide) hmu5 hr_dead

/-- All 70 dead stage-7 numerals satisfy `γ 7 ≤ (num m)(mu z)`. -/
theorem dead_mu_seven (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm128 : m ≤ 128)
    (h4 : ¬ 4 ∣ m) (h1 : m % 16 ≠ 1) (h2 : m % 16 ≠ 2) (h3 : m % 16 ≠ 3)
    (h15 : m ≠ 15) (h79 : m ≠ 79) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z m) (mu z) := by
  by_cases hle64 : m ≤ 64
  · exact dead_mu_le_64 z hm0 hle64 h4 h1 h2 h3 h15
  · set r := m - 64
    have hrm : 2 ^ 6 + r = m := by omega
    have hr_dead : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z r) (mu z) :=
      dead_mu_le_64 z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hmu6 : mu z < gamma (Alg) z 6 :=
      (mu_lt_gamma_two z).trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 6))
    rw [← hrm]
    exact act_num_two_pow_add_ge (Alg) z (k := 6) (r := r) (m := 7)
      (by omega) (by omega) (by decide) hmu6 hr_dead

end Stage7MuLowerBounds

/-! ## Section 5. Stage-7 `[mu z, γ 2)` Orbit Signature and Atlas Rigidity -/

section Stage7R4BandAtlas

/-- Canonical rank map for the stage-7 (`n = 7`) orbit signature on `[mu z, γ 2)`:
    - `0`: `4 ∣ m` (`x`, 32 numerals),
    - `1`: `m % 16 = 3` (`3(x)`, 8 numerals),
    - `2`: `m % 16 = 2` (`2(x)`, 8 numerals),
    - `3`: `m % 16 = 1` (`1(x)`, 8 numerals),
    - `4`: `m ∈ {15, 79}` (`15(x)`, 2 numerals),
    - `none`: remaining 70 numerals (`≥ γ 7`). -/
def rk7_R4 (a : Letters 7) : Option ℕ :=
  let m := a.val + 1
  if 4 ∣ m then some 0
  else if m % 16 = 3 then some 1
  else if m % 16 = 2 then some 2
  else if m % 16 = 1 then some 3
  else if m = 15 ∨ m = 79 then some 4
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

/-- Every point `x ∈ [mu z, γ 2)` has the same mover- and rank-independent stage-7 signature
    `sigOfRank 7 rk7_R4`. -/
theorem sig7_R4 {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < gamma (universeAlgebra ho) z 2) :
    sig z 7 x = sigOfRank 7 rk7_R4 := by
  let Alg := universeAlgebra ho
  let v : ℕ → Set.Iio o
    | 0 => x
    | 1 => Alg.act (num Alg z 3) x
    | 2 => Alg.act (num Alg z 2) x
    | 3 => Alg.act (num Alg z 1) x
    | _ => Alg.act (num Alg z 15) x
  have hx0 : gamma Alg z 0 < x := (gamma_zero_lt_mu z).trans_le hlo
  have hv01 : x < Alg.act (num Alg z 3) x := by
    have h30 : Alg.act (num Alg z 3) (gamma Alg z 0) = gamma Alg z 2 :=
      act_num_gamma_eq_of_a7 z (a := 3) (k := 0) (c := 4) (r := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hhi.trans (h30 ▸ (Alg.act_strictMono (num Alg z 3)) hx0)
  have hv12 : Alg.act (num Alg z 3) x < Alg.act (num Alg z 2) x :=
    three_lt_two_of_mem_r4 z hlo hhi
  have hv23 : Alg.act (num Alg z 2) x < Alg.act (num Alg z 1) x :=
    two_lt_one_of_mem_r4 z hlo hhi
  have hv3_lt_g4 : Alg.act (num Alg z 1) x < gamma Alg z 4 := by
    have h12 : Alg.act (num Alg z 1) (gamma Alg z 2) = gamma Alg z 4 :=
      act_num_gamma_eq_of_a7 z (a := 1) (k := 2) (c := 112) (r := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h12 ▸ (Alg.act_strictMono (num Alg z 1)) hhi
  have hg4_lt_v4 : gamma Alg z 4 < Alg.act (num Alg z 15) x := by
    have h15_0 : Alg.act (num Alg z 15) (gamma Alg z 0) = gamma Alg z 4 :=
      act_num_gamma_eq_of_a7 z (a := 15) (k := 0) (c := 16) (r := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h15_0 ▸ (Alg.act_strictMono (num Alg z 15)) hx0
  have hv4_lt_g6 : Alg.act (num Alg z 15) x < gamma Alg z 6 := by
    have h15_2 : Alg.act (num Alg z 15) (gamma Alg z 2) = gamma Alg z 6 :=
      act_num_gamma_eq_of_a7 z (a := 15) (k := 2) (c := 64) (r := 6)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h15_2 ▸ (Alg.act_strictMono (num Alg z 15)) hhi
  have hv34 : Alg.act (num Alg z 1) x < Alg.act (num Alg z 15) x :=
    hv3_lt_g4.trans hg4_lt_v4
  have hv4_lt_g7 : Alg.act (num Alg z 15) x < gamma Alg z 7 :=
    hv4_lt_g6.trans (RealizeAbstractTables.strict Alg z (by decide : 6 < 7))
  have hv_mono : ∀ i j, i < j → j < 5 → v i < v j := by
    intro i j hij hj
    have hi : i < 5 := hij.trans hj
    interval_cases i <;> interval_cases j
    · exact hv01
    · exact hv01.trans hv12
    · exact (hv01.trans hv12).trans hv23
    · exact ((hv01.trans hv12).trans hv23).trans hv34
    · exact hv12
    · exact hv12.trans hv23
    · exact (hv12.trans hv23).trans hv34
    · exact hv23
    · exact hv23.trans hv34
    · exact hv34
  have hv_lt : ∀ i, i < 5 → v i < gamma Alg z 7 := by
    intro i hi
    interval_cases i
    · exact (hv_mono 0 4 (by decide) (by decide)).trans hv4_lt_g7
    · exact (hv_mono 1 4 (by decide) (by decide)).trans hv4_lt_g7
    · exact (hv_mono 2 4 (by decide) (by decide)).trans hv4_lt_g7
    · exact (hv_mono 3 4 (by decide) (by decide)).trans hv4_lt_g7
    · exact hv4_lt_g7
  refine sig_eq_sigOfRank z 7 5 x v rk7_R4 hv_mono hv_lt ?_
  intro a
  set m := a.val + 1
  have hm0 : 0 < m := by omega
  have hm128 : m ≤ 128 := by
    have := a.isLt
    change a.val < 128 at this
    omega
  change match rk7_R4 a with
    | none => gamma Alg z 7 ≤ Alg.act (num Alg z m) x
    | some r => r < 5 ∧ Alg.act (num Alg z m) x = v r
  unfold rk7_R4
  dsimp only
  split_ifs with h4 h3 h2 h1 h15
  · exact ⟨by decide, act_num_fix_of_dvd Alg z hm0 h4 hhi⟩
  · refine ⟨by decide, ?_⟩
    have hres : PositiveResidue (2 ^ 4) m = 3 := by
      have hm16 : m % 16 = 3 := h3
      have : (m - 1) % 16 = 2 := by omega
      simp [PositiveResidue, this]
    exact act_num_mod_eq Alg z (d := 4) (m := m) (r := 3) hm0 (by decide) (by decide) hres
      (.inl (hv12.trans (hv23.trans hv3_lt_g4)))
  · refine ⟨by decide, ?_⟩
    have hres : PositiveResidue (2 ^ 4) m = 2 := by
      have hm16 : m % 16 = 2 := h2
      have : (m - 1) % 16 = 1 := by omega
      simp [PositiveResidue, this]
    exact act_num_mod_eq Alg z (d := 4) (m := m) (r := 2) hm0 (by decide) (by decide) hres
      (.inl (hv23.trans hv3_lt_g4))
  · refine ⟨by decide, ?_⟩
    have hres : PositiveResidue (2 ^ 4) m = 1 := by
      have hm16 : m % 16 = 1 := h1
      have : (m - 1) % 16 = 0 := by omega
      simp [PositiveResidue, this]
    exact act_num_mod_eq Alg z (d := 4) (m := m) (r := 1) hm0 (by decide) (by decide) hres
      (.inl hv3_lt_g4)
  · refine ⟨by decide, ?_⟩
    rcases h15 with hm15 | hm79
    · have hm15' : m = 15 := hm15
      rw [hm15']; rfl
    · have hm79' : m = 79 := hm79
      rw [hm79']
      have hx6 : x < gamma Alg z 6 := hhi.trans (RealizeAbstractTables.strict Alg z (by decide : 2 < 6))
      have hfix64 : Alg.act (num Alg z 64) (Alg.act (num Alg z 15) x) = Alg.act (num Alg z 15) x :=
        Alg.crit_fix (num Alg z 64) _ hv4_lt_g6
      have hlt8 : Alg.act (num Alg z 64) (Alg.act (num Alg z 15) x) < gamma Alg z 8 := by
        rw [hfix64]
        exact hv4_lt_g6.trans (RealizeAbstractTables.strict Alg z (by decide : 6 < 8))
      have heq := act_num_two_pow_add_eq Alg z (k := 6) (r := 15) (by decide) (by decide) hx6 (.inr hlt8)
      exact heq.trans hfix64
  · push Not at h15
    exact (dead_mu_seven z hm0 hm128 h4 h1 h2 h3 h15.1 h15.2).trans
      ((Alg.act_strictMono (num Alg z m)).monotone hlo)

/-- The stage-7 `[mu z, γ 2)` band atlas is the singleton `{sigOfRank 7 rk7_R4}`. -/
theorem r4BandAtlas_seven_eq_singleton {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) :
    R4BandAtlas z 7 = {sigOfRank 7 rk7_R4} := by
  ext s
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    exact sig7_R4 z hlo hhi
  · intro hs
    rw [Set.mem_singleton_iff] at hs
    exact ⟨mu z, le_rfl, mu_lt_gamma_two z, (sig7_R4 z le_rfl (mu_lt_gamma_two z)).trans hs.symm⟩

/-- Mover- and rank-independence of the stage-7 `[mu z, γ 2)` band atlas. -/
theorem r4BandAtlas_seven_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R4BandAtlas z 7 = R4BandAtlas z' 7 := by
  rw [r4BandAtlas_seven_eq_singleton z, r4BandAtlas_seven_eq_singleton z']

/-- No stage-7 separating point between any two strong movers at any two limit ranks
    can lie in `[mu z, γ 2)`. -/
theorem separating_not_mem_r4_seven
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hsep : sig z 7 x ∉ Atlas z' 7) :
    ¬ (mu z ≤ x ∧ x < gamma (universeAlgebra ho) z 2) := by
  rintro ⟨hlo, hhi⟩
  apply hsep
  refine ⟨mu z', ?_⟩
  rw [sig7_R4 z' le_rfl (mu_lt_gamma_two z'), sig7_R4 z hlo hhi]

end Stage7R4BandAtlas

end LogicUnity.CrossRepo.GeminiRecoverMuBandSeven

#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.act_mu_eq_mu_app
#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.act_num_mu_eq_mu_succ
#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.value_quarter_row
#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.act_num_two_pow_add_ge
#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.mu_twelve_gt_gamma_seven
#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.mu_thirtytwo_gt_gamma_seven
#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.sig7_R4
#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.r4BandAtlas_seven_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.separating_not_mem_r4_seven

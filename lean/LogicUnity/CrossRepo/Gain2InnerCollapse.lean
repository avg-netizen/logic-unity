import LogicUnity.CrossRepo.O15Gain2Ceiling

/-!
# Gain2InnerCollapse: Richer Veblen-Band Collapsing Hierarchy (`psi2`) and Calibration of `O15Gain2.inner` / `BOCutSeries.gain 2` Above `O13Gain2.psi (band Ω) 0`

Advances Front 1 (`Gain 2`, A-R1099 open step in `I1-FRONTIER.md` and `ACTIVE-LANES.md`)
unconditionally in ZFC (standard axioms only, no `sorry`, no `native_decide`):

1. **Richer collapsing alphabet `Hull2` / `Reflect2` / `psi2` at `Ω = ω₁`:**
   Closes `O13Gain2.Hull a` under `veblen (1 + α) (Ω + β)` (in particular `band i = ε_(Ω + i)`
   for arbitrary `i ∈ Hull2 a`, eliminating the `i < a` saturation ceiling of `O13Gain2.psi`).
   Proves `psi2Spec`, `O13Gain2.psi t x ≤ psi2 t x`, `psi2_strictMono_of_hull`, and
   `∀ s, O13Gain2.psi s 0 ≤ O13Gain2.psi (band Ω) 0 < psi2 t 0` for every `t > band Ω`.
2. **Upgraded lower semantics (`Test2`, `Strong2`) and `Doubles` collapse bridge:**
   Proves `interpolate2`, `interpolateBand2`, `interpolateBandMulOmega`, and `interpolateBandTower`
   for `Hull2`, lifts `O14Gain2`'s `Test`/`Strong` machinery to `Reflect2`, and proves that for
   every `g : U` satisfying `Doubles g` (`∀ v x, ht (run v (run v x)) ≤ ht (run (g v) x)`),
   `Strong2 t v → psi2 t (ht x) ≤ ht (run (wood g .z v) x)`.
3. **Unconditional calibration of `O15Gain2.inner` and `BOCutSeries.gain 2`:**
   Calibrates `wood`, `query`, `mu`, `bark`, `queryB`, and `nu` via `BandStep` and `OpowScale`,
   proving for all `k : ℕ`:
   - `psi2 (band (ω ^ (Ω ^ (k + 1)))) 0 ≤ BOCutSeries.gain 2`
   - `psi2 (band (ω ^ (Ω ^ ω))) 0 ≤ BOCutSeries.gain 2`
   together with the strict separation chain
   `howardThreshold < r KPRoot = O13Gain2.psi (band Ω) 0 < psi2 (band (Ω ^ 2)) 0`
   `< psi2 (band (Ω ^ ω)) 0 < psi2 (band (Ω ^ Ω)) 0 < psi2 (band (ω ^ (Ω ^ ω))) 0`
   `≤ BOCutSeries.gain 2`.
-/

namespace LogicUnity.CrossRepo.Gain2InnerCollapse

open Ordinal Order Proofs.N61
open O6Gain2 O10Gain2 O13Gain2 O14Gain2 O15Gain2
open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open O12Gain2 (run)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open scoped Ordinal

variable {a b p q t u v w x y z i j s : O}

/-! ### 1. Richer Veblen-Band Hull `Hull2` and Collapsing Function `psi2` -/

theorem veblen_one_add_ge_omega (α β : O) : Ω ≤ veblen (1 + α) (Ω + β) :=
  le_self_add.trans ((isNormal_veblen (1 + α)).strictMono.id_le _)

theorem veblen_one_add_E (α β : O) : E (veblen (1 + α) (Ω + β)) := by
  unfold E
  have hpos : (0 : O) < 1 + α := one_pos.trans_le le_self_add
  have hfix := Ordinal.veblen_veblen_of_lt hpos (Ω + β)
  simpa [Ordinal.veblen_zero] using hfix

theorem veblen_one_eq_epsilon (x : O) : veblen 1 x = ε_ x := by
  have h1 : (1 : O) = 0 + 1 := (zero_add 1).symm
  rw [h1, Ordinal.veblen_add_one, Ordinal.veblen_zero, Ordinal.epsilon_eq_deriv]

theorem veblen_one_eq_band (β : O) : veblen (1 + 0) (Ω + β) = band β := by
  rw [add_zero, band, veblen_one_eq_epsilon]

/-- Richer collapsing hull at `a < Ω`: closed under `< a`, `Ω`, `+`, `ω^·`, and
`veblen (1 + α) (Ω + β)`. -/
inductive Hull2 (a : O) : O → Prop
  | old {x : O} : x < a → Hull2 a x
  | top : Hull2 a Ω
  | add {x y : O} : Hull2 a x → Hull2 a y → Hull2 a (x + y)
  | exp {x : O} : Hull2 a x → Hull2 a (ω ^ x)
  | veb {α β : O} : Hull2 a α → Hull2 a β → Hull2 a (veblen (1 + α) (Ω + β))

theorem Hull2.up (d : Hull2 a t) (h : a ≤ b) : Hull2 b t := by
  induction d with
  | old l => exact .old (l.trans_le h)
  | top => exact .top
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | veb _ _ r s => exact .veb r s

theorem Hull2.band (h0 : 0 < a) (d : Hull2 a i) : Hull2 a (band i) := by
  rw [← veblen_one_eq_band]
  exact .veb (.old h0) d

theorem Hull2.of_old (d : Hull a t) : Hull2 a t := by
  induction d with
  | old l => exact .old l
  | top => exact .top
  | new l => exact Hull2.band (zero_le.trans_lt l) (.old l)
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r

private theorem finiteSupport2 {f : ℕ → O} (m : Monotone f) (d : Hull2 (⨆ n, f n) t) :
    ∃ n, Hull2 (f n) t := by
  induction d with
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | top => exact ⟨0, .top⟩
  | add _ _ r s =>
    obtain ⟨j, h⟩ := r; obtain ⟨k, g⟩ := s
    exact ⟨max j k, .add (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, h⟩ := r; exact ⟨j, .exp h⟩
  | veb _ _ r s =>
    obtain ⟨j, h⟩ := r; obtain ⟨k, g⟩ := s
    exact ⟨max j k, .veb (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩

private theorem smallHull2 (h : a < Ω) : Set.Countable {t | Hull2 a t} := by
  have c : Set.Countable (Set.Iio a) := by
    apply Set.countable_coe_iff.mp
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp h)
  let step (S0 : Set O) :=
    S0 ∪ Set.image2 (· + ·) S0 S0 ∪ (fun z => ω ^ z) '' S0 ∪
      Set.image2 (fun α β => veblen (1 + α) (Ω + β)) S0 S0
  let f (n : ℕ) := step^[n] (Set.Iio a ∪ {Ω})
  have m : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ l => Or.inl (Or.inl (Or.inl l))
  have d (n : ℕ) : (f n).Countable := by
    induction n with
    | zero => exact c.union (Set.countable_singleton _)
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']
      exact ((ih.union (ih.image2 ih _)).union (ih.image _)).union (ih.image2 ih _)
  apply (Set.countable_iUnion d).mono
  intro z hz; apply Set.mem_iUnion.mpr
  change Hull2 a z at hz
  induction hz with
  | old l => exact ⟨0, Or.inl l⟩
  | top => exact ⟨0, Or.inr rfl⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩))
  | exp _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
  | veb _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩

theorem oldHull2 (e : E a) (d : Hull2 a z) (l : z < Ω) : z < a := by
  induction d with
  | old b => exact b
  | top => exact False.elim l.false
  | add _ _ r s => exact plus e (r (le_self_add.trans_lt l)) (s (le_add_self.trans_lt l))
  | exp _ r => exact pow e (r ((right_le_opow _ one_lt_omega0).trans_lt l))
  | veb _ _ _ _ => exact False.elim (l.not_ge (veblen_one_add_ge_omega _ _))

/-- Supported cuts pull back through a right extension by a pure power `v + ω ^ t`. -/
theorem interpolate2 (e : E a) (d : Hull2 a z) (p : 0 < t) (v : O) (l : z < v + ω ^ t) :
    ∃ y < t, Hull2 a y ∧ z < v + ω ^ (y + 1) := by
  have atom {w : O} (c : Hull2 a w) {u : O} (h : ω ^ w < u + ω ^ t) :
      ∃ y < t, Hull2 a y ∧ ω ^ w < u + ω ^ (y + 1) := by
    rcases le_or_gt (ω ^ w) u with b | b
    · exact ⟨0, p, .old (ep e), b.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))⟩
    have m : w < t := by
      by_contra! k
      exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos k)).trans_eq (add_omega0_opow b))
    exact ⟨w, m, c, ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le le_add_self⟩
  induction d generalizing v with
  | @old z b =>
    rcases lt_or_ge z t with k | k
    · exact ⟨z, k, .old b, ((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le le_add_self⟩
    obtain ⟨y, u, m⟩ := pre ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) p l
    exact ⟨y, u, .old (u.trans (k.trans_lt b)), m _ (lt_add_one _)⟩
  | top =>
    have h : ω ^ Ω = Ω := bandZero ▸ bandE 0
    simpa only [h] using atom .top (u := v) (by rwa [h])
  | exp c _ => exact atom c l
  | @veb α β cα cβ _ _ =>
    have h : ω ^ veblen (1 + α) (Ω + β) = veblen (1 + α) (Ω + β) := veblen_one_add_E α β
    simpa only [h] using atom (.veb cα cβ) (u := v) (by rwa [h])
  | @add x y _ _ r s =>
    rcases le_total x v with b | b
    · have k : y < v - x + ω ^ t := by
        apply (add_lt_add_iff_left x).mp
        rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b]
      obtain ⟨w, m, c, g⟩ := s _ k
      exact ⟨w, m, c, by simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using
        (add_lt_add_iff_left x).mpr g⟩
    have k : y < 0 + ω ^ t := by
      rw [zero_add]; exact (add_lt_add_iff_left v).mp ((add_le_add b le_rfl).trans_lt l)
    obtain ⟨i, u, c, f⟩ := r v (le_self_add.trans_lt l)
    obtain ⟨j, w, g, m⟩ := s _ k
    rw [zero_add] at m
    have inc {b d : O} (h : b ≤ d) : ω ^ (b + 1) ≤ ω ^ (d + 1) :=
      opow_le_opow_right omega0_pos (add_le_add h le_rfl)
    refine ⟨max i j, max_lt u w,
      by rcases le_total i j with a | a; rw [max_eq_right a]; exact g; rw [max_eq_left a]; exact c, ?_⟩
    have f' : x < v + ω ^ (max i j + 1) := f.trans_le (add_le_add le_rfl (inc (le_max_left ..)))
    have q : x - v < ω ^ (max i j + 1) := (add_lt_add_iff_left v).mp (by rwa [Ordinal.add_sub_cancel_of_le b])
    simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using (add_lt_add_iff_left v).mpr
      (isPrincipal_add_omega0_opow _ q (m.trans_le (inc (le_max_right ..))))

/-- Supported cuts pull back through `band (i + ω ^ t)` for arbitrary `i` and `t > 0`. -/
theorem interpolateBand2 (e : E a) (d : Hull2 a z) (p : 0 < t) (i : O) (l : z < band (i + ω ^ t)) :
    ∃ y < t, Hull2 a y ∧ z < band (i + ω ^ (y + 1)) := by
  induction d with
  | @old z b =>
    rcases lt_or_ge z t with k | k
    · exact ⟨z, k, .old b, ((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le
        (le_add_self.trans (bandNormal.strictMono.id_le _))⟩
    · obtain ⟨y, u, m⟩ :=
        pre (bandNormal.comp ((isNormal_add_right i).comp (isNormal_opow one_lt_omega0))) p l
      exact ⟨y, u, .old (u.trans (k.trans_lt b)), m _ (lt_add_one _)⟩
  | top =>
    exact ⟨0, p, .old (ep e), (bandHigh 0).trans_lt (bandNormal.strictMono
      (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self))⟩
  | add _ _ r s =>
    obtain ⟨y1, h1, c1, k1⟩ := r (le_self_add.trans_lt l)
    obtain ⟨y2, h2, c2, k2⟩ := s (le_add_self.trans_lt l)
    have hm : Hull2 a (max y1 y2) := by
      rcases le_total y1 y2 with h | h
      · rw [max_eq_right h]; exact c2
      · rw [max_eq_left h]; exact c1
    have inc {u v : O} (h : u ≤ v) : band (i + ω ^ (u + 1)) ≤ band (i + ω ^ (v + 1)) :=
      bandNormal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl)))
    exact ⟨max y1 y2, max_lt h1 h2, hm, plus (bandE _) (k1.trans_le (inc (le_max_left ..)))
      (k2.trans_le (inc (le_max_right ..)))⟩
  | exp _ r =>
    obtain ⟨y, hy, cy, ky⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt l)
    exact ⟨y, hy, cy, pow (bandE _) ky⟩
  | @veb α β cα cβ _ _ =>
    rcases eq_zero_or_pos α with rfl | hα
    · rw [veblen_one_eq_band] at l ⊢
      have hβ : β < i + ω ^ t := bandNormal.strictMono.lt_iff_lt.mp l
      obtain ⟨y, hy, cy, ky⟩ := interpolate2 e cβ p i hβ
      exact ⟨y, hy, cy, bandNormal.strictMono ky⟩
    · let v := veblen (1 + α) (Ω + β)
      rcases (veblen_one_add_ge_omega α β).eq_or_lt with hv | hv
      · change v < band (i + ω ^ t) at l
        exact ⟨0, p, .old (ep e), hv.symm.le.trans_lt ((bandHigh 0).trans_lt
          (bandNormal.strictMono (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)))⟩
      · have h1lt : (1 : O) < 1 + α := lt_add_of_pos_right 1 hα
        have hfix1 : veblen 1 v = v := Ordinal.veblen_veblen_of_lt h1lt (Ω + β)
        have hvE : ω ^ v = v := veblen_one_add_E α β
        have hadd : Ω + v = v := by
          have := add_omega0_opow (hv.trans_eq hvE.symm)
          rwa [hvE] at this
        have hbandv : band v = v := by
          rw [band, hadd, ← veblen_one_eq_epsilon, hfix1]
        have hlt : v < i + ω ^ t := by
          change v < band (i + ω ^ t) at l
          rw [← hbandv] at l
          exact bandNormal.strictMono.lt_iff_lt.mp l
        obtain ⟨y, hy, cy, ky⟩ := interpolate2 e (.veb cα cβ) p i hlt
        exact ⟨y, hy, cy, ky.trans_le (bandNormal.strictMono.id_le _)⟩

private theorem opow_add_one_le_opow_succ (x : O) : ω ^ x + 1 ≤ ω ^ (x + 1) := by
  have h1 : (1 : O) ≤ ω ^ x := one_le_iff_pos.mpr (opow_pos _ omega0_pos)
  have h2 : ω ^ x + 1 ≤ ω ^ x * (2 : O) := by
    rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
    exact add_le_add le_rfl h1
  refine h2.trans ?_
  have h3 : ω ^ x * (2 : O) ≤ ω ^ x * ω :=
    mul_le_mul_right (Ordinal.natCast_lt_omega0 2).le _
  rwa [← Ordinal.opow_add_one] at h3

/-- Pullback for `band (i + ω ^ s * Ω)`: works for arbitrary `i` and `s`. -/
theorem interpolateBandMulOmega (e : E a) (d : Hull2 a z) (i s : O)
    (l : z < band (i + ω ^ s * Ω)) :
    ∃ w < a, z < band (i + ω ^ s * ω ^ (ω ^ (w + 2))) := by
  have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
  have hmul : ω ^ s * Ω = ω ^ (s + Ω) := calc
    ω ^ s * Ω = ω ^ s * ω ^ Ω := by rw [hωΩ]
    _ = ω ^ (s + Ω) := (Ordinal.opow_add ..).symm
  rw [hmul] at l
  have hpos : (0 : O) < s + Ω := (omega_pos 1).trans_le le_add_self
  obtain ⟨y, hy, cy, ky⟩ := interpolateBand2 e d hpos i l
  rw [← hωΩ] at hy
  obtain ⟨w, hw, cw, kw⟩ := interpolate2 e cy (omega_pos 1) s hy
  have hwa : w < a := oldHull2 e cw hw
  refine ⟨w, hwa, ky.trans_le (bandNormal.monotone (add_le_add le_rfl ?_))⟩
  rw [← Ordinal.opow_add]
  apply opow_le_opow_right omega0_pos
  have hstep : y + 1 ≤ s + ω ^ (w + 1) + 1 := add_le_add kw.le le_rfl
  refine hstep.trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  simpa [add_assoc, show (1 : O) + 1 = 2 by norm_num] using opow_add_one_le_opow_succ (w + 1)

/-- Pullback for `band (i + ω ^ (s + ω ^ r * Ω))`: works for arbitrary `i`, `s`, `r`. -/
theorem interpolateBandTower (e : E a) (d : Hull2 a z) (i s r : O)
    (l : z < band (i + ω ^ (s + ω ^ r * Ω))) :
    ∃ w < a, z < band (i + ω ^ (s + ω ^ r * ω ^ (ω ^ (w + 3)))) := by
  have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
  have hmul : ω ^ r * Ω = ω ^ (r + Ω) := calc
    ω ^ r * Ω = ω ^ r * ω ^ Ω := by rw [hωΩ]
    _ = ω ^ (r + Ω) := (Ordinal.opow_add ..).symm
  rw [hmul] at l
  have hpos1 : (0 : O) < s + ω ^ (r + Ω) := (opow_pos _ omega0_pos).trans_le le_add_self
  obtain ⟨y1, hy1, cy1, ky1⟩ := interpolateBand2 e d hpos1 i l
  have hpos2 : (0 : O) < r + Ω := (omega_pos 1).trans_le le_add_self
  obtain ⟨y2, hy2, cy2, ky2⟩ := interpolate2 e cy1 hpos2 s hy1
  rw [← hωΩ] at hy2
  obtain ⟨w, hw, cw, kw⟩ := interpolate2 e cy2 (omega_pos 1) r hy2
  have hwa : w < a := oldHull2 e cw hw
  refine ⟨w, hwa, ky1.trans_le (bandNormal.monotone (add_le_add le_rfl
    (opow_le_opow_right omega0_pos ?_)))⟩
  have h1 : y1 + 1 ≤ s + ω ^ (y2 + 1) + 1 := add_le_add ky2.le le_rfl
  refine h1.trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  rw [← Ordinal.opow_add]
  have hle : y2 + 1 ≤ r + ω ^ (w + 1) + 1 := add_le_add kw.le le_rfl
  have hle2 : r + ω ^ (w + 1) + 1 ≤ r + ω ^ (w + 2) := by
    rw [add_assoc]
    apply add_le_add le_rfl
    simpa [add_assoc, show (1 : O) + 1 = 2 by norm_num] using opow_add_one_le_opow_succ (w + 1)
  have hpow : ω ^ (y2 + 1) + 1 ≤ ω ^ (r + ω ^ (w + 2)) + 1 :=
    add_le_add (opow_le_opow_right omega0_pos (hle.trans hle2)) le_rfl
  refine hpow.trans ((opow_add_one_le_opow_succ (r + ω ^ (w + 2))).trans ?_)
  apply opow_le_opow_right omega0_pos
  rw [add_assoc]
  apply add_le_add le_rfl
  simpa [add_assoc, show (2 : O) + 1 = 3 by norm_num] using opow_add_one_le_opow_succ (w + 2)

/-- Closure test at cost `t` under `Hull2`. -/
def Reflect2 (a t : O) : Prop := E a ∧ ∀ u < t, Hull2 a u → ∀ x < a,
  ∃ b, x < b ∧ ∃ _ : b < a, Reflect2 b u
termination_by a

theorem Reflect2.e (r : Reflect2 a t) : E a := by rw [Reflect2] at r; exact r.1

theorem Reflect2.down (r : Reflect2 a t) (h : u ≤ t) : Reflect2 a u := by
  rw [Reflect2] at r ⊢; exact ⟨r.1, fun _ k => r.2 _ (k.trans_le h)⟩

theorem Reflect2.sub (r : Reflect2 a t) (h : u < t) (c : Hull2 a u) (l : x < a) :
    ∃ b, x < b ∧ b < a ∧ Reflect2 b u := by
  rw [Reflect2] at r; obtain ⟨b, m, n, g⟩ := r.2 u h c x l; exact ⟨b, m, n, g⟩

theorem Reflect2.toOld (r : Reflect2 a t) : Reflect a t := by
  induction a using WellFoundedLT.induction generalizing t with
  | ind a ih =>
    rw [Reflect]; refine ⟨r.e, ?_⟩
    intro u hu c x hx
    obtain ⟨b, xb, ba, rb⟩ := r.sub hu (Hull2.of_old c) hx
    exact ⟨b, xb, ba, ih b ba rb⟩

private theorem existsCap2 (t : O) (x : O) (l : x < Ω) : ∃ a, x < a ∧ a < Ω ∧ Reflect2 a t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio Ω) : ∃ z : Set.Iio Ω, y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, Hull2 y.val u → ∃ b, y.val < b ∧ b < z.val ∧ Reflect2 b u := by
      let S0 := {u | Hull2 y.val u ∧ u < t}
      haveI : Countable S0 := ((smallHull2 y.2).mono (show S0 ⊆ _ from fun _ d => d.1)).to_subtype
      choose f hf using fun u : S0 => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : S0, f u + 1
      have hw : w < Ω := Ordinal.iSup_lt_omega_one fun u => omegaSucc (hf u).2.1
      refine ⟨⟨max (ω ^ y.val + 1) w, max_lt (omegaSucc (omegaPow y.2)) hw⟩, ?_, ?_, ?_⟩
      · exact ((right_le_opow _ one_lt_omega0).trans_lt (lt_add_one _)).trans_le (le_max_left ..)
      · exact le_self_add.trans (le_max_left ..)
      intro u ut hu; let j : S0 := ⟨u, hu, ut⟩
      exact ⟨_, (hf j).1, (lt_add_one _).trans_le ((Ordinal.le_iSup (fun k => f k + 1) j).trans
        (le_max_right ..)), (hf j).2.2⟩
    choose g hg using step
    let seq (n : ℕ) := g^[n] ⟨x, l⟩
    let f (n : ℕ) := (seq n).val
    have eq (n : ℕ) : seq (n + 1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      unfold f; rw [eq]; exact (hg _).1
    have low (n : ℕ) : f n < ⨆ j, f j := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)
    refine ⟨_, low 0, Ordinal.iSup_lt_omega_one (fun n => (seq n).2), ?_⟩
    rw [Reflect2]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := finiteSupport2 m.monotone c
    obtain ⟨k, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

/-- Unconditional ZFC Veblen-band collapsing function at `Ω = ω₁`. -/
noncomputable def psi2 (t x : O) : O := sInf {a | x < a ∧ Reflect2 a t}

theorem psi2Spec (t : O) (l : x < Ω) : x < psi2 t x ∧ psi2 t x < Ω ∧ Reflect2 (psi2 t x) t := by
  obtain ⟨a, h, k, r⟩ := existsCap2 t x l
  have m : a ∈ {a | x < a ∧ Reflect2 a t} := ⟨h, r⟩
  have d := csInf_mem (Set.nonempty_of_mem m)
  exact ⟨d.1, (csInf_le (OrderBot.bddBelow _) m).trans_lt k, d.2⟩

theorem least2 (h : x < a) (d : Reflect2 a t) : psi2 t x ≤ a :=
  csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ Reflect2 b t} from ⟨h, d⟩)

theorem psi_le_psi2 (t : O) (l : x < Ω) : psi t x ≤ psi2 t x := by
  have h := psi2Spec t l
  exact least h.1 h.2.2.toOld

theorem psi2_mono (h : t ≤ u) (l : x < Ω) : psi2 t x ≤ psi2 u x := by
  have d := psi2Spec u l
  exact least2 d.1 (d.2.2.down h)

theorem psi2_strictMono_of_hull (l : x < Ω) (h : t < u) (c : Hull2 (psi2 u x) t) :
    psi2 t x < psi2 u x := by
  have d := psi2Spec u l
  obtain ⟨b, xb, ba, rb⟩ := d.2.2.sub h c d.1
  exact (least2 xb rb).trans_lt ba

theorem psi_lt_psi2_of_gt_bandOmega (h : band Ω < t) : psi (band Ω) 0 < psi2 t 0 := by
  have d := psi2Spec t (omega_pos 1)
  have c : Hull2 (psi2 t 0) (band Ω) := Hull2.band d.1 .top
  exact (psi_le_psi2 (band Ω) (omega_pos 1)).trans_lt (psi2_strictMono_of_hull (omega_pos 1) h c)

theorem noPrice_lt_psi2 (h : band Ω < t) (s : O) : psi s 0 < psi2 t 0 := by
  rw [O15Gain2.saturates (omega_pos 1) s]
  have d := psiSpec (band Ω) (omega_pos 1)
  exact (least d.1 (d.2.2.down (min_le_right ..))).trans_lt (psi_lt_psi2_of_gt_bandOmega h)

/-! ### 2. Upgraded Lower Semantics `Test2` / `Strong2Fam` for `Hull2` and `Reflect2` -/

section Lower2

open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open O12Gain2 (run)

abbrev Check2 (α : Type) := O → O → Fam α → Prop

def Part2 (r : Rel α) (R : Check2 α) (P : Fam α) (q w : O) :=
  ∃ L, R q w L ∧ Drop r q P L

structure Test2 (α : Type) where
  r : Rel α
  refl : ∀ x v, r x v v
  R : Check2 α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, Part2 r R P b w) →
    (∀ a, E a → p < a → ∀ z < t, Hull2 a z → ∃ q < a, ∃ w, z < w ∧ Part2 r R P q w) → R p t P

theorem Test2.project (A : Test2 α) (d : A.R p t P) {Q} (l : Drop A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem Test2.weaken (A : Test2 α) (d : A.R p t P) (h : p ≤ q) (k : w ≤ t) : A.R q w P := by
  have u : Part2 A.r A.R P p t := ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ z _ => ⟨p, h.trans_lt l, t, z.trans_le k, u⟩

def Lift2 (A : Test2 α) (op : α → β → α) : Check2 β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (O13Gain2.bill v t) (pair op G L)

def promote2 (A : Test2 α) (op : α → β → α) (r : Rel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : Test2 β where
  r := r
  refl := re
  R := Lift2 A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : Part2 r (Lift2 A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part2 A.r A.R (pair op G P) c (O13Gain2.bill v w) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (A.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine A.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := interpolate2 e c k v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, O13Gain2.bill v w, m.trans_le (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j))), sub s (le_max_left ..) (le_max_right ..)⟩

def Base2 : Check2 F := fun p t G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ ht x → ht x < ht (g x)) ∧
  ∀ ⦃a⦄, p < a → Cof G a → Reflect2 a t

def ground2 : Test2 F where
  r := fun x g f => ht (g x) ≤ ht (f x)
  refl := fun _ _ => le_rfl
  R := Base2
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w, hw, l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa c
    have close {q w} (qa : q < a) (v : Part2 (fun x g f => ht (g x) ≤ ht (f x)) Base2 G q w) :
        Reflect2 a w := by
      obtain ⟨J, j, k⟩ := v
      apply j.2 qa; intro y ya
      obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
      obtain ⟨w, hw, m⟩ := k ((le_max_left ..).trans hx) hg
      exact ⟨_, hw, _, (le_max_right ..).trans hx, m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
    rw [Reflect2]; refine ⟨e, ?_⟩
    intro z hz f y l
    obtain ⟨q, qa, w, j, v⟩ := co a e pa z hz f
    obtain ⟨b, h, k, r⟩ := (close qa v).sub j f l
    exact ⟨b, h, k, r⟩

def bodies2 : Test2 B := promote2 ground2 (fun g b => b g)
  (fun x b c => ∀ g, ht (b g x) ≤ ht (c g x)) (fun _ _ _ => le_rfl) (fun h => h)

private theorem through2 {x v w} (h : Branch x v w) (b : B) : bodies2.r x (copy b v) (copy b w) := by
  change ∀ g, ht (copy b v g x) ≤ ht (copy b w g x)
  intro g
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => rw [copy, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => rw [copy]; exact ih

private theorem via2 {x v w} (h : Branch x v w) (u : D) : Branch x (request u v) (request u w) := by
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [request]; exact .lim (n := n) ih
  | ask _ ih => rw [request]; exact .ask ih

def layers2 : ℕ → {A : Test2 D // A.r = Branch}
  | 0 => ⟨promote2 bodies2 copy Branch (fun _ _ => .same _) through2, rfl⟩
  | n + 1 => ⟨promote2 (layers2 n).1 request Branch (fun _ _ => .same _) (by
      intro x v w h u; rw [(layers2 n).2]; exact via2 h u), rfl⟩

abbrev stage2 (n : ℕ) := (layers2 n).1

theorem branch2 (n : ℕ) : (stage2 n).r = Branch := (layers2 n).2

theorem roll2 (A : Test2 α) (op : α → β → α) (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L)) {Q}
    (sel : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g n) v) : A.R p (t + w * ω) Q := by
  have aux (j : ℕ) : ∃ H, A.R p (t + w * (j : O)) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨P, d, fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H, r, h⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, step r, fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨_, h g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : Part2 A.r A.R Q p (t + w * ((2 ^ n : ℕ) : O)) := by
    obtain ⟨H, r, h⟩ := aux (2 ^ n)
    refine ⟨H, r, fun x hx v hv => ?_⟩
    obtain ⟨g, hg, b, hb, l⟩ := sel hx hv n
    exact ⟨_, h g hg b hb, l⟩
  refine A.join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro a _ pa z hz _
  obtain ⟨j, h⟩ := dyCof ((isNormal_add_right t).comp (isNormal_mul_right u)) hz
  exact ⟨p, pa, _, h, sub j⟩

theorem rise2 (A : Test2 α) (op : α → β → α) (s : β → β)
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g n) (op g (s b)))
    (d : Lift2 A op p t L) : Lift2 A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [O13Gain2.bill, opow_add_one]
  refine roll2 A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

structure Scheme2 (A : Test2 α) (op : α → S → α) : Prop where
  trans : ∀ {x u v w}, A.r x u v → A.r x v w → A.r x u w
  lim : ∀ x g v n, A.r x (op g (v n)) (op g (.lim v))
  suc : ∀ x g y n, A.r x (dy (fun a => op a y) g n) (op g (.s y))
  zero : ∀ {p t P}, A.R p t P → A.R p (t + 1) (pair op P (· = .z))

theorem nodes2 {A : Test2 α} {op : α → S → α} (m : Scheme2 A op) (i : O)
    (d : A.R p t P) : A.R p (t + ω ^ i) (pair op P (above i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]; apply A.project (m.zero d)
    rintro x _ _ ⟨g, hg, y, _, rfl⟩
    have h (v : S) : A.r x (op g .z) (op g v) := by
      induction v with
      | z => exact A.refl ..
      | s v ih => exact m.trans ih (m.suc x g v 0)
      | lim v ih => exact m.trans (ih 0) (m.lim x g v 0)
    exact ⟨_, ⟨g, hg, .z, rfl, rfl⟩, h y⟩
  | add_one i ih =>
    rw [opow_add_one]; refine roll2 A op (L := above i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
    rintro x _ _ ⟨g, hg, y, hy, rfl⟩ n
    refine ⟨g, hg, ?_⟩
    have k : i < ht y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z => exact False.elim ((not_lt_of_ge zero_le) k)
    | s y => exact ⟨y, lt_add_one_iff.mp k, m.suc ..⟩
    | lim v hv =>
      rw [ht] at k
      obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp k
      obtain ⟨w, hw, r⟩ := hv b bh
      exact ⟨w, hw, m.trans r (m.lim ..)⟩
  | limit i li ih =>
    have sub (j) (u : j < i) : Part2 A.r A.R (pair op P (above i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨g, hg, y, hy, rfl⟩
      exact ⟨_, ⟨g, hg, y, u.le.trans hy, rfl⟩, A.refl ..⟩
    refine A.join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa z hz _
    obtain ⟨y, hy, b⟩ := pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

theorem diagonal2 {A : Test2 α} {op : α → S → α} (m : Scheme2 A op)
    (d : A.R p t P) {Q} (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (O13Gain2.bill t Ω) Q := by
  have sub (i) (l : p ≤ i) : Part2 A.r A.R Q i (t + ω ^ i) := by
    refine ⟨_, nodes2 m i (A.weaken d l le_rfl), fun x hx v hv => ?_⟩
    obtain ⟨g, hg, u⟩ := s (l.trans hx) hv
    exact ⟨_, ⟨g, hg, x, hx, rfl⟩, u⟩
  refine A.join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa z hz c
  obtain ⟨y, hy, f, b⟩ := interpolate2 e c (omega_pos 1) t hz
  have ya := plus e (oldHull2 e f hy) (big e)
  exact ⟨_, max_lt pa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

private theorem orbit2 {G : Fam F} (d : Base2 p t G) {g} (hg : G g) {x} (hx : p ≤ ht x) :
    ht x < ht (forest g .z x) ∧ Reflect2 (ht (forest g .z x)) t := by
  let v (n : ℕ) := ht (g^[n] x)
  have inc (n : ℕ) : v n < v (n + 1) := by
    have l : p ≤ ht (g^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (d.1 hg ih).le
    unfold v; rw [Function.iterate_succ_apply']; exact d.1 hg l
  have mono := strictMono_nat_of_lt_succ inc
  have bound (n) : v n < ht (forest g .z x) := by
    rw [forest, ht]; exact (mono (Nat.lt_two_pow_self (n := n))).trans_le
      (Ordinal.le_iSup (fun j => ht (dy g x j)) n)
  refine ⟨bound 0, d.2 (hx.trans_lt (bound 0)) ?_⟩
  intro y hy; rw [forest, ht] at hy
  obtain ⟨n, h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g, hg, _, h.le, ?_⟩
  simpa only [v, dy, Function.iterate_succ_apply'] using bound (2 ^ n + 1)

private theorem grove2 : Scheme2 ground2 forest := by
  refine ⟨fun l h => le_trans l h, ?_, ?_, ?_⟩
  · intro x g v n; change ht _ ≤ ht _; rw [forest.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n; change ht _ ≤ ht _; rw [forest, ht]; exact Ordinal.le_iSup _ n
  intro p t G d
  change Base2 p (t + 1) _
  constructor
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ x hx; exact (orbit2 d hg hx).1
  intro a pa c
  have co (y) (h : y < a) : ∃ b < a, y < b ∧ Reflect2 b t := by
    obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, b⟩ := c _ (max_lt pa h)
    obtain ⟨l, r⟩ := orbit2 d hg ((le_max_left ..).trans hx)
    exact ⟨_, b, ((le_max_right ..).trans hx).trans_lt l, r⟩
  rw [Reflect2]; constructor
  · refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y, hy, m⟩ := pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
    obtain ⟨b, ba, yb, r⟩ := co y hy
    exact ba.not_ge ((m b yb).trans_eq r.e).le
  intro z hz _ x l
  obtain ⟨b, k, m, r⟩ := co x l
  exact ⟨b, m, k, r.down (lt_add_one_iff.mp hz)⟩

private theorem deltaRank2 : bodies2.R 0 Ω (one delta) := by
  change Lift2 ground2 (fun g (b : B) => b g) _ _ _
  intro p v G _ r
  apply diagonal2 grove2 r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, ground2.refl ..⟩

private theorem stems2 : Scheme2 bodies2 body := by
  refine ⟨fun l h g => le_trans (l g) (h g), ?_, ?_, ?_⟩
  · intro x g v n b; rw [body.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n b; rw [body, ht]; exact Ordinal.le_iSup _ n
  intro p t P d
  have r := rise2 ground2 (fun g (b : B) => b g) (fun b => body b .z) (fun x g b n => by
    change ht _ ≤ ht _; rw [body, ht]; exact Ordinal.le_iSup _ n) d
  apply bodies2.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, bodies2.refl _ _⟩

private theorem hanging2 (n : ℕ) : Scheme2 (stage2 n) hang := by
  constructor
  · rw [branch2]; exact fun a b => chain a b
  · rw [branch2]; intro x g v k; rw [hang.eq_3]; exact .lim (n := k) (.same _)
  · rw [branch2]; intro x g y k; rw [hang]; exact .lim (n := k) (.same _)
  intro p t P d
  have r : (stage2 n).R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b) := by
    cases n with
    | zero => exact rise2 bodies2 copy D.s (fun x b u k g => by rw [copy, ht]; exact Ordinal.le_iSup _ k) d
    | succ n => exact rise2 (stage2 n) request D.s (fun x g u k => by
        rw [branch2, request]; exact .lim (n := k) (.same _)) d
  apply (stage2 n).project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; rw [hang]; exact ⟨_, ⟨g, hg, rfl⟩, (stage2 n).refl ..⟩

abbrev Strong2Fam (p t : O) (P : Fam D) := ∀ n, (stage2 n).R p t P
abbrev Strong2 (t : O) (u : D) := Strong2Fam 0 t (one u)

theorem Strong2Fam.project {P Q : Fam D} (d : Strong2Fam p t P) (l : Drop Branch p Q P) :
    Strong2Fam p t Q :=
  fun n => (stage2 n).project (d n) (by rwa [branch2 n])

theorem Strong2Fam.weaken {P : Fam D} (d : Strong2Fam p t P) (hp : p ≤ q) (hw : w ≤ t) :
    Strong2Fam q w P :=
  fun n => (stage2 n).weaken (d n) hp hw

theorem start2 : Strong2 (band 0) .z := by
  rw [bandZero]; intro n
  cases n with
  | zero =>
    change Lift2 bodies2 copy _ _ _
    intro p v G _ r
    apply diagonal2 stems2 r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, fun b => by rw [copy]⟩
  | succ n =>
    change Lift2 (stage2 n) request _ _ _
    intro p v G _ r
    apply diagonal2 (hanging2 n) r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; rw [branch2, request]; exact ⟨g, hg, .ask (.same _)⟩

theorem runRank2 {u : D} (d : Strong2 t u) : Base2 0 t (one (run u)) := by
  have k : Base2 0 0 (one K) := by
    refine ⟨O11Gain2.kRank.1, ?_⟩
    intro a p c; rw [Reflect2]
    exact ⟨(O11Gain2.kRank.2 p c).1, fun _ l => False.elim ((not_lt_of_ge zero_le) l)⟩
  have f : Lift2 bodies2 copy 0 t (one u) := d 0
  have b : Lift2 ground2 (fun g (c : B) => c g) 0 (O13Gain2.bill Ω t) _ := f le_rfl deltaRank2
  have low (z v : O) : z ≤ O13Gain2.bill v z := (right_le_opow _ one_lt_omega0).trans le_add_self
  apply ground2.project (ground2.weaken (b le_rfl k) le_rfl ((low t Ω).trans (low _ 0)))
  rintro x _ _ rfl; exact ⟨_, ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, le_rfl⟩

theorem boost2Fam {P : Fam D} (d : Strong2Fam p t P) (y : S) :
    Strong2Fam p (O13Gain2.bill t t) (fun w => ∃ u, P u ∧ w = send u y) := by
  intro n
  have f : Lift2 (stage2 n) request p t P := d (n + 1)
  apply (stage2 n).project (f le_rfl (d n))
  rintro x _ _ ⟨u, hu, rfl⟩; rw [branch2]; refine ⟨_, ⟨u, hu, u, hu, rfl⟩, ?_⟩
  induction y with
  | z => rw [send]; exact .ask (.same _)
  | s y ih => rw [send]; exact .lim (n := 0) ih
  | lim v ih => rw [send]; exact .lim (n := 0) (ih 0)

theorem pass2Fam {Q : Fam D} {F_ : ℕ → Fam D} {w : ℕ → O}
    (h : ∀ n, Strong2Fam p (w n) (F_ n)) (s : ∀ n, Drop Branch p Q (F_ n))
    (c : ∀ z < t, ∃ n, z < w n) : Strong2Fam p t Q := by
  intro k
  have sub (n) : Part2 (stage2 k).r (stage2 k).R Q p (w n) :=
    ⟨F_ n, h n k, by rw [branch2 k]; exact s n⟩
  refine (stage2 k).join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro _ _ l z hz _; obtain ⟨n, r⟩ := c z hz; exact ⟨p, l, _, r, sub n⟩

end Lower2

/-! ### 3. `Doubles`, `Branch` Bridges for `O15Gain2`, and the `wood`-Collapse Bridge -/

section Bridges

open O11Gain2 (Fam Drop one Cof Branch chain)
open O12Gain2 (run)
open O15Gain2 (U C wood bark query queryB seed mu nu inner)

theorem projectRun2 {u v : D} {x : S} (h : Branch x u v) : ht (run u x) ≤ ht (run v x) := by
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => unfold run; rw [copy.eq_3, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => unfold run; rw [copy.eq_4]; exact ih

theorem ht_run_lim (f : ℕ → D) (x : S) : ht (run (.lim f) x) = ⨆ n, ht (run (f n) x) := by
  unfold run; rw [copy.eq_3, ht]

/-- A dialogue transformer `g : U` doubles `run`: `ht (run v (run v x)) ≤ ht (run (g v) x)`. -/
def Doubles (g : U) : Prop :=
  ∀ v x, ht (run v (run v x)) ≤ ht (run (g v) x)

theorem Doubles.of_branch {g h : U} (dg : Doubles g) (hb : ∀ v x, Branch x (g v) (h v)) :
    Doubles h :=
  fun v x => (dg v x).trans (projectRun2 (hb v x))

theorem doubles_seed : Doubles seed :=
  fun v x => O13Gain2.doubles v .z x

theorem Doubles.lt_apply {g : U} (dg : Doubles g) (v : D) (x : S) :
    ht (run v x) < ht (run (g v) x) :=
  (O13Gain2.grows v (run v x)).trans_le (dg v x)

theorem Doubles.le_iterate {g : U} (dg : Doubles g) (k : ℕ) (v : D) (x : S) :
    ht (run v x) ≤ ht (run (g^[k] v) x) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (dg.lt_apply (g^[k] v) x).le

theorem Doubles.mono_iterate {g : U} (dg : Doubles g) {m n : ℕ} (h : m ≤ n) (v : D) (x : S) :
    ht (run (g^[m] v) x) ≤ ht (run (g^[n] v) x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact dg.le_iterate d (g^[m] v) x

theorem Doubles.strictMono_iterate {g : U} (dg : Doubles g) {m n : ℕ} (h : m < n) (v : D) (x : S) :
    ht (run (g^[m] v) x) < ht (run (g^[n] v) x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Nat.add_succ, Function.iterate_succ_apply', Function.iterate_add_apply]
  exact (dg.le_iterate d (g^[m] v) x).trans_lt (dg.lt_apply _ x)

/-- If `Doubles g`, then `ht (run (wood g .z .z) x)` is cofinal for `one (run (g .z))`. -/
theorem cof_wood_zero_apply {g : U} (dg : Doubles g) (x : S) :
    Cof (one (run (g .z))) (ht (run (wood g .z .z) x)) := by
  intro y hy
  rw [wood, ht_run_lim] at hy
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
  let m := max n 1
  have hm1 : 1 ≤ m := le_max_right n 1
  have hnm : n ≤ m := le_max_left n 1
  have hpow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm
  have hpow2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  let w := run (dy g .z m) x
  have hyw : y ≤ ht w := (hn.trans_le (dg.mono_iterate hpow .z x)).le
  refine ⟨run (g .z), rfl, w, hyw, ?_⟩
  have hrew : dy g .z m = g^[2 ^ m - 1] (g .z) := by
    change g^[2 ^ m] .z = g^[2 ^ m - 1] (g .z)
    have hsub : 2 ^ m = (2 ^ m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hsub, Function.iterate_succ_apply]
  have h1 : ht (run (g .z) w) ≤ ht (run (dy g .z m) w) := by
    rw [hrew]; exact dg.le_iterate (2 ^ m - 1) (g .z) w
  have h2 : ht (run (dy g .z m) w) ≤ ht (run (g (dy g .z m)) x) := dg (dy g .z m) x
  have h3 : ht (run (g (dy g .z m)) x) < ht (run (dy g .z (m + 2)) x) := by
    have hrew2 : g (dy g .z m) = g^[2 ^ m + 1] .z := (Function.iterate_succ_apply' g (2 ^ m) .z).symm
    rw [hrew2]
    change ht (run (g^[2 ^ m + 1] .z) x) < ht (run (g^[2 ^ (m + 2)] .z) x)
    have hlt : 2 ^ m + 1 < 2 ^ (m + 2) := by
      have : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
      omega
    exact dg.strictMono_iterate hlt .z x
  have h4 : ht (run (dy g .z (m + 2)) x) ≤ ht (run (wood g .z .z) x) := by
    rw [wood, ht_run_lim]; exact Ordinal.le_iSup (fun k => ht (run (dy g .z k) x)) (m + 2)
  exact (h1.trans h2).trans_lt (h3.trans_le h4)

/-- General collapse bridge: `Strong2 t (g .z)` plus `Doubles g` forces
`psi2 t (ht x) ≤ ht (run (wood g .z .z) x)`. -/
theorem psi2_le_run_wood_zero {g : U} (dg : Doubles g) (hs : Strong2 t (g .z)) (x : S) :
    psi2 t (ht x) ≤ ht (run (wood g .z .z) x) := by
  have hb := runRank2 hs
  have hgrow : ht x < ht (run (wood g .z .z) x) := O13Gain2.grows (wood g .z .z) x
  have href : Reflect2 (ht (run (wood g .z .z) x)) t :=
    hb.2 (zero_le.trans_lt hgrow) (cof_wood_zero_apply dg x)
  exact least2 hgrow href

theorem branch_wood_apply (g : U) (y : S) (v : D) (x : S) : Branch x (g v) (wood g y v) := by
  induction y with
  | z => rw [wood]; exact .lim (n := 0) (.same _)
  | s y ih => rw [wood]; exact .lim (n := 0) ih
  | lim f ih => rw [wood]; exact .lim (n := 0) (ih 0)

theorem branch_wood_zero_le (g : U) (y : S) (v : D) (x : S) : Branch x (wood g .z v) (wood g y v) := by
  induction y with
  | z => exact .same _
  | s y ih => rw [wood]; exact .lim (n := 0) ih
  | lim f ih => rw [wood]; exact .lim (n := 0) (ih 0)

theorem branch_query_zero_le (g : U) (d : D) (v : D) (x : S) :
    Branch x (query g .z v) (query g d v) := by
  induction d with
  | z => exact .same _
  | s d ih => rw [query]; exact .lim (n := 0) ih
  | lim f ih => rw [query]; exact .lim (n := 0) (ih 0)
  | ask f ih => rw [query]; exact .ask (ih x)

theorem branch_query_apply (g : U) (d : D) (v : D) (x : S) : Branch x (g v) (query g d v) := by
  refine chain (branch_wood_apply g x v x) ?_
  refine chain ?_ (branch_query_zero_le g d v x)
  rw [query]; exact .ask (.same _)

theorem branch_mu_apply (g : U) (v : D) (x : S) : Branch x (g v) (mu g v) :=
  branch_query_apply g v v x

theorem branch_bark_apply (c : C) (y : S) (u : U) (v : D) (x : S) :
    Branch x (c u v) (bark c y u v) := by
  induction y with
  | z => rw [bark]; exact .lim (n := 0) (.same _)
  | s y ih => rw [bark]; exact .lim (n := 0) ih
  | lim f ih => rw [bark]; exact .lim (n := 0) (ih 0)

theorem branch_bark_zero_le (c : C) (y : S) (u : U) (v : D) (x : S) :
    Branch x (bark c .z u v) (bark c y u v) := by
  induction y with
  | z => exact .same _
  | s y ih => rw [bark]; exact .lim (n := 0) ih
  | lim f ih => rw [bark]; exact .lim (n := 0) (ih 0)

theorem branch_queryB_zero_le (c : C) (d : D) (u : U) (v : D) (x : S) :
    Branch x (queryB c .z u v) (queryB c d u v) := by
  induction d with
  | z => exact .same _
  | s d ih => rw [queryB]; exact .lim (n := 0) ih
  | lim f ih => rw [queryB]; exact .lim (n := 0) (ih 0)
  | ask f ih => rw [queryB]; exact .ask (ih x)

theorem branch_queryB_apply (c : C) (d : D) (u : U) (v : D) (x : S) :
    Branch x (c u v) (queryB c d u v) := by
  refine chain (branch_bark_apply c x u v x) ?_
  refine chain ?_ (branch_queryB_zero_le c d u v x)
  rw [queryB]; exact .ask (.same _)

theorem branch_nu_apply (c : C) (u : U) (v : D) (x : S) : Branch x (c u v) (nu c u v) :=
  branch_queryB_apply c v u v x

theorem branch_nu_iter_mono {m n : ℕ} (h : m ≤ n) (u : U) (v : D) (x : S) :
    Branch x (nu^[m] mu u v) (nu^[n] mu u v) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact .same _
  | succ d ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact chain ih (branch_nu_apply (nu^[m + d] mu) u v x)

theorem branch_mu_le_nu_iter (k : ℕ) (u : U) (v : D) (x : S) :
    Branch x (mu u v) (nu^[k] mu u v) :=
  branch_nu_iter_mono (Nat.zero_le k) u v x

theorem doubles_nu_iter_seed (k : ℕ) : Doubles (nu^[k] mu seed) := by
  have hmu : Doubles (mu seed) := doubles_seed.of_branch (fun v x => branch_mu_apply seed v x)
  exact hmu.of_branch (fun v x => branch_mu_le_nu_iter k seed v x)

theorem branch_nu_iter_inner (k : ℕ) (x : S) : Branch x (nu^[k] mu seed .z) inner := by
  have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  refine chain (branch_nu_iter_mono hle seed .z x) ?_
  rw [O15Gain2.inner]; exact .lim (n := k) (.same _)

/-- For every `k : ℕ`, `wood (nu^[k] mu seed) .z .z` branches into `inner`. -/
theorem branch_wood_nu_iter_inner (k : ℕ) (x : S) :
    Branch x (wood (nu^[k] mu seed) .z .z) inner := by
  let g := nu^[k] mu seed
  have h1 : Branch x (wood g .z .z) (wood g x .z) := branch_wood_zero_le g x .z x
  have h2 : Branch x (wood g x .z) (mu g .z) := by
    change Branch x (wood g x .z) (query g .z .z)
    rw [query]; exact .ask (.same _)
  have h3 : Branch x (mu g .z) (nu^[k] mu g .z) := branch_mu_le_nu_iter k g .z x
  have h4 : Branch x (nu^[k] mu g .z) (bark (nu^[k] mu) .z seed .z) := by
    rw [bark]
    exact .lim (n := 1) (.same _)
  have h5 : Branch x (bark (nu^[k] mu) .z seed .z) (bark (nu^[k] mu) x seed .z) :=
    branch_bark_zero_le (nu^[k] mu) x seed .z x
  have h6 : Branch x (bark (nu^[k] mu) x seed .z) (nu (nu^[k] mu) seed .z) := by
    change Branch x (bark (nu^[k] mu) x seed .z) (queryB (nu^[k] mu) .z seed .z)
    rw [queryB]; exact .ask (.same _)
  have h7 : Branch x (nu (nu^[k] mu) seed .z) inner := by
    rw [← Function.iterate_succ_apply' nu k mu]
    exact branch_nu_iter_inner (k + 1) x
  exact chain h1 (chain h2 (chain h3 (chain h4 (chain h5 (chain h6 h7)))))

/-- Any `Strong2 t (nu^[k] mu seed .z)` collapses unconditionally below `ht (run inner .z)`
and therefore below `BOCutSeries.gain 2`. -/
theorem psi2_le_run_inner_of_strong {k : ℕ} (hs : Strong2 t (nu^[k] mu seed .z)) :
    psi2 t 0 ≤ ht (run inner .z) := by
  have h1 := psi2_le_run_wood_zero (doubles_nu_iter_seed k) hs .z
  rw [ht] at h1
  exact h1.trans (projectRun2 (branch_wood_nu_iter_inner k .z))

theorem run_inner_le_gain2 : ht (run inner .z) ≤ BOCutSeries.gain 2 := by
  rw [O15Gain2.blockExact]
  exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

end Bridges

/-! ### 4. Calibration of `O15Gain2.inner` via `BandStepFam` and `OpowScaleFam` -/

section Calibration

open O11Gain2 (Fam Drop one Cof Branch chain pre dyCof)
open O12Gain2 (run)
open O15Gain2 (U C wood bark query queryB seed mu nu)

/-- `BandStepFam d G`: every function in `G` advances band index by at least `d` on any family `P`. -/
def BandStepFam (d : O) (G : Fam U) : Prop :=
  ∀ p i (P : Fam D), Strong2Fam p (band i) P →
    Strong2Fam p (band (i + d)) (fun w => ∃ g, G g ∧ ∃ v, P v ∧ w = g v)

theorem BandStepFam.mono_step {d d' : O} {G : Fam U} (h : d ≤ d') (hb : BandStepFam d' G) :
    BandStepFam d G :=
  fun p i P hP => (hb p i P hP).weaken le_rfl (bandNormal.monotone (add_le_add le_rfl h))

theorem BandStepFam.of_branch {d : O} {G H : Fam U} (hb : BandStepFam d G)
    (h : ∀ h', H h' → ∃ g, G g ∧ ∀ v x, Branch x (g v) (h' v)) : BandStepFam d H := by
  intro p i P hP
  refine (hb p i P hP).project ?_
  rintro x _ _ ⟨h', hh', v, hv, rfl⟩
  obtain ⟨g, hg, hbr⟩ := h h' hh'
  exact ⟨g v, ⟨g, hg, v, hv, rfl⟩, hbr v x⟩

theorem bandStepFam_wood_seed_zero : BandStepFam (ω ^ (0 : O)) (one (wood seed .z)) := by
  rw [opow_zero]
  intro p i P hP
  let f : O → O := fun t => O13Gain2.bill t t
  have hiter (m : ℕ) : Strong2Fam p (f^[m] (band i))
      (fun w => ∃ v, P v ∧ w = seed^[m] v) := by
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply]
      exact hP.project (by rintro x _ _ ⟨v, hv, h⟩; exact ⟨v, hv, h ▸ .same _⟩)
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine (boost2Fam ih .z).project ?_
      rintro x _ _ ⟨v, hv, rfl⟩
      rw [Function.iterate_succ_apply']
      exact ⟨send (seed^[m] v) .z, ⟨seed^[m] v, ⟨v, hv, rfl⟩, rfl⟩, .same _⟩
  refine pass2Fam (fun n => hiter (2 ^ n)) ?_ (fun _ => O14Gain2.tower i)
  intro n x _ _ hmem
  rcases hmem with ⟨g, hg, v, hv, rfl⟩
  subst hg
  exact ⟨seed^[2 ^ n] v, ⟨v, hv, rfl⟩, by rw [wood]; exact .lim (n := n) (.same _)⟩

theorem extract_wood {k : O} {y : S} (l : k < ht y) (g : U) :
    ∃ y', k ≤ ht y' ∧ ∀ v x, Branch x (wood g (.s y') v) (wood g y v) := by
  induction y with
  | z => exact False.elim ((not_lt_of_ge zero_le) l)
  | s y' => exact ⟨y', lt_add_one_iff.mp l, fun _ _ => .same _⟩
  | lim f ih =>
    rw [ht] at l
    obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp l
    obtain ⟨y', hy', hbr⟩ := ih j hj
    exact ⟨y', hy', fun v x => by rw [wood]; exact .lim (n := j) (hbr v x)⟩

theorem bandStepFam_wood_zero {j : O} {G : Fam U} (hb : BandStepFam (ω ^ j) G) :
    BandStepFam (ω ^ (j + 1)) (fun h => ∃ g, G g ∧ h = wood g .z) := by
  rw [opow_add_one]
  intro p i P hP
  have hiter (m : ℕ) : Strong2Fam p (band (i + ω ^ j * (m : O)))
      (fun w => ∃ g, G g ∧ ∃ v, P v ∧ w = g^[m] v) := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact hP.project (by rintro x _ _ ⟨_, _, v, hv, h⟩; exact ⟨v, hv, h ▸ .same _⟩)
    | succ m ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine (hb p (i + ω ^ j * (m : O)) _ ih).project ?_
      rintro x _ _ ⟨g, hg, v, hv, rfl⟩
      rw [Function.iterate_succ_apply']
      exact ⟨g (g^[m] v), ⟨g, hg, g^[m] v, ⟨g, hg, v, hv, rfl⟩, rfl⟩, .same _⟩
  refine pass2Fam (fun n => hiter (2 ^ n)) ?_ ?_
  · intro n x _ _ hmem
    rcases hmem with ⟨_, ⟨g, hg, rfl⟩, v, hv, rfl⟩
    exact ⟨g^[2 ^ n] v, ⟨g, hg, v, hv, rfl⟩, by rw [wood]; exact .lim (n := n) (.same _)⟩
  · intro z hz
    exact dyCof (bandNormal.comp ((isNormal_add_right i).comp
      (isNormal_mul_right (opow_pos j omega0_pos)))) hz

/-- `wood g y` adds `ω ^ k` to the `ω`-exponent of `BandStepFam` whenever `k ≤ ht y`. -/
theorem bandStepFam_wood (k : O) : ∀ j (G : Fam U), BandStepFam (ω ^ j) G →
    BandStepFam (ω ^ (j + ω ^ k)) (fun h => ∃ g, G g ∧ ∃ y, k ≤ ht y ∧ h = wood g y) := by
  induction k using Ordinal.limitRecOn with
  | zero =>
    intro j G hb
    rw [opow_zero]
    refine (bandStepFam_wood_zero hb).of_branch ?_
    rintro _ ⟨g, hg, y, _, rfl⟩
    exact ⟨wood g .z, ⟨g, hg, rfl⟩, fun v x => branch_wood_zero_le g y v x⟩
  | add_one k ih =>
    intro j G hb
    rw [opow_add_one]
    let stepG (H : Fam U) : Fam U := fun h => ∃ g, H g ∧ ∃ y', k ≤ ht y' ∧ h = wood g y'
    have hiter (m : ℕ) : BandStepFam (ω ^ (j + ω ^ k * (m : O))) (stepG^[m] G) := by
      induction m with
      | zero => simpa using hb
      | succ m ihm =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (j + ω ^ k * (m : O)) (stepG^[m] G) ihm
    have hmem (m : ℕ) {g : U} (hg : G g) {y' : S} (hy' : k ≤ ht y') :
        stepG^[m] G ((fun a => wood a y')^[m] g) := by
      induction m with
      | zero => exact hg
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨(fun a => wood a y')^[m] g, ihm, y', hy', rfl⟩
    intro p i P hP
    refine pass2Fam (fun n => hiter (2 ^ n) p i P hP) ?_ ?_
    · intro n x _ _ hmem'
      rcases hmem' with ⟨_, ⟨g, hg, y, hy, rfl⟩, v, hv, rfl⟩
      obtain ⟨y', hy', hbr⟩ := extract_wood (lt_of_lt_of_le (lt_add_one k) hy) g
      refine ⟨(fun a => wood a y')^[2 ^ n] g v,
        ⟨(fun a => wood a y')^[2 ^ n] g, hmem (2 ^ n) hg hy', v, hv, rfl⟩, ?_⟩
      refine chain ?_ (hbr v x)
      rw [wood]; exact .lim (n := n) (.same _)
    · intro z hz
      exact dyCof (bandNormal.comp ((isNormal_add_right i).comp
        ((isNormal_opow one_lt_omega0).comp ((isNormal_add_right j).comp
          (isNormal_mul_right (opow_pos k omega0_pos)))))) hz
  | limit k lk ih =>
    intro j G hb p i P hP n
    have sub (a : O) (ha : a < k) :
        Part2 (stage2 n).r (stage2 n).R
          (fun w => ∃ h, (∃ g, G g ∧ ∃ y, k ≤ ht y ∧ h = wood g y) ∧ ∃ v, P v ∧ w = h v)
          p (band (i + ω ^ (j + ω ^ a))) := by
      refine ⟨_, ih a ha j G hb p i P hP n, ?_⟩
      rw [branch2 n]
      rintro x _ _ ⟨_, ⟨g, hg, y, hy, rfl⟩, v, hv, rfl⟩
      exact ⟨wood g y v, ⟨wood g y, ⟨g, hg, y, ha.le.trans hy, rfl⟩, v, hv, rfl⟩, .same _⟩
    refine (stage2 n).join ⟨p, le_rfl, _, sub 0 lk.pos⟩ ?_
    intro _ _ pa z hz _
    obtain ⟨a, ha, hm⟩ := pre (bandNormal.comp ((isNormal_add_right i).comp
      ((isNormal_opow one_lt_omega0).comp ((isNormal_add_right j).comp
        (isNormal_opow one_lt_omega0))))) lk.pos hz
    exact ⟨p, pa, _, hm (a + 1) (lt_add_one a), sub (a + 1) (lk.add_one_lt ha)⟩

/-- `wood seed y` achieves `BandStepFam (ω ^ k)` whenever `1 + k ≤ ht y`. -/
theorem bandStepFam_wood_seed (k : O) :
    BandStepFam (ω ^ k) (fun h => ∃ y, 1 + k ≤ ht y ∧ h = wood seed y) := by
  induction k using Ordinal.limitRecOn with
  | zero =>
    refine bandStepFam_wood_seed_zero.of_branch ?_
    rintro _ ⟨y, _, rfl⟩
    exact ⟨wood seed .z, rfl, fun v x => branch_wood_zero_le seed y v x⟩
  | add_one k ih =>
    have hstep := bandStepFam_wood_zero ih
    refine hstep.of_branch ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← add_assoc] at hy
    obtain ⟨y', hy', hbr⟩ := extract_wood (lt_of_lt_of_le (lt_add_one (1 + k)) hy) seed
    refine ⟨wood (wood seed y') .z, ⟨wood seed y', ⟨y', hy', rfl⟩, rfl⟩, fun v x => ?_⟩
    have h1 : Branch x (wood (wood seed y') .z v) (wood (wood seed y') y' v) :=
      branch_wood_zero_le (wood seed y') y' v x
    have h2 : Branch x (wood (wood seed y') y' v) (wood seed (.s y') v) := by
      rw [wood]; exact .lim (n := 1) (.same _)
    exact chain h1 (chain h2 (hbr v x))
  | limit k lk ih =>
    intro p i P hP n
    have sub (a : O) (ha : a < k) :
        Part2 (stage2 n).r (stage2 n).R
          (fun w => ∃ h, (∃ y, 1 + k ≤ ht y ∧ h = wood seed y) ∧ ∃ v, P v ∧ w = h v)
          p (band (i + ω ^ a)) := by
      refine ⟨_, ih a ha p i P hP n, ?_⟩
      rw [branch2 n]
      rintro x _ _ ⟨_, ⟨y, hy, rfl⟩, v, hv, rfl⟩
      exact ⟨wood seed y v, ⟨wood seed y, ⟨y, (add_le_add le_rfl ha.le).trans hy, rfl⟩, v, hv, rfl⟩,
        .same _⟩
    refine (stage2 n).join ⟨p, le_rfl, _, sub 0 lk.pos⟩ ?_
    intro _ _ pa z hz _
    obtain ⟨a, ha, hm⟩ := pre (bandNormal.comp ((isNormal_add_right i).comp
      (isNormal_opow one_lt_omega0))) lk.pos hz
    exact ⟨p, pa, _, hm (a + 1) (lt_add_one a), sub (a + 1) (lk.add_one_lt ha)⟩

private theorem add_nat_lt_of_E {a w : O} (e : E a) (hw : w < a) (n : ℕ) : w + (n : O) < a := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact plus e ih (big e)

/-- `mu seed` achieves `BandStepFam (ω ^ Ω) (one (mu seed))`. -/
theorem bandStepFam_mu_seed : BandStepFam (ω ^ Ω) (one (mu seed)) := by
  have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
  rw [hωΩ]
  intro p i P hP n
  have sub (q : O) (pq : p ≤ q) :
      Part2 (stage2 n).r (stage2 n).R
        (fun w => ∃ g, one (mu seed) g ∧ ∃ v, P v ∧ w = g v)
        (1 + q) (band (i + ω ^ q)) := by
    refine ⟨_, bandStepFam_wood_seed q (1 + q) i P (hP.weaken (pq.trans le_add_self) le_rfl) n, ?_⟩
    rw [branch2 n]
    rintro x hx _ ⟨g, rfl, v, hv, rfl⟩
    refine ⟨wood seed x v, ⟨wood seed x, ⟨x, hx, rfl⟩, v, hv, rfl⟩, ?_⟩
    refine chain ?_ (branch_query_zero_le seed v v x)
    rw [query]; exact .ask (.same _)
  have base : Part2 (stage2 n).r (stage2 n).R
      (fun w => ∃ g, one (mu seed) g ∧ ∃ v, P v ∧ w = g v)
      p (band (i + ω ^ (0 : O))) := by
    refine ⟨_, bandStepFam_wood_seed_zero p i P hP n, ?_⟩
    rw [branch2 n]
    rintro x _ _ ⟨g, rfl, v, hv, rfl⟩
    refine ⟨wood seed .z v, ⟨wood seed .z, rfl, v, hv, rfl⟩, ?_⟩
    refine chain (branch_wood_zero_le seed x v x) (chain ?_ (branch_query_zero_le seed v v x))
    rw [query]; exact .ask (.same _)
  refine (stage2 n).join ⟨p, le_rfl, _, base⟩ ?_
  intro a e pa z hz c
  have hz' : z < band (i + ω ^ (0 : O) * Ω) := by simpa using hz
  obtain ⟨w, hw, kw⟩ := interpolateBandMulOmega e c i 0 hz'
  have hq : ω ^ (w + 2) < a := pow e (add_nat_lt_of_E e hw 2)
  let q := max p (ω ^ (w + 2))
  have hqa : 1 + q < a := plus e (big e) (max_lt pa hq)
  refine ⟨1 + q, hqa, band (i + ω ^ q), ?_, sub q (le_max_left ..)⟩
  refine kw.trans_le (bandNormal.monotone (add_le_add le_rfl ?_))
  rw [opow_zero, one_mul]
  exact opow_le_opow_right omega0_pos (le_max_right p (ω ^ (w + 2)))

/-- `OpowScaleFam δ K`: every `c ∈ K` increases the `ω`-exponent of `BandStepFam` by at least `δ`. -/
def OpowScaleFam (δ : O) (K : Fam C) : Prop :=
  ∀ j (G : Fam U), BandStepFam (ω ^ j) G →
    BandStepFam (ω ^ (j + δ)) (fun h => ∃ c, K c ∧ ∃ g, G g ∧ h = c g)

theorem OpowScaleFam.mono_scale {δ δ' : O} {K : Fam C} (h : δ ≤ δ') (hk : OpowScaleFam δ' K) :
    OpowScaleFam δ K :=
  fun j G hb => (hk j G hb).mono_step (opow_le_opow_right omega0_pos (add_le_add le_rfl h))

theorem OpowScaleFam.of_branch {δ : O} {K L : Fam C} (hk : OpowScaleFam δ K)
    (h : ∀ c', L c' → ∃ c, K c ∧ ∀ g v x, Branch x (c g v) (c' g v)) : OpowScaleFam δ L := by
  intro j G hb
  refine (hk j G hb).of_branch ?_
  rintro _ ⟨c', hc', g, hg, rfl⟩
  obtain ⟨c, hc, hbr⟩ := h c' hc'
  exact ⟨c g, ⟨c, hc, g, hg, rfl⟩, fun v x => hbr g v x⟩

/-- `mu` increases the `ω`-exponent of `BandStepFam` by `Ω = Ω ^ 1`. -/
theorem opowScaleFam_mu : OpowScaleFam (Ω ^ (1 : O)) (one mu) := by
  rw [opow_one]
  intro j G hb p i P hP n
  have sub (q : O) (pq : p ≤ q) :
      Part2 (stage2 n).r (stage2 n).R
        (fun w => ∃ h, (∃ c, one mu c ∧ ∃ g, G g ∧ h = c g) ∧ ∃ v, P v ∧ w = h v)
        q (band (i + ω ^ (j + ω ^ q))) := by
    refine ⟨_, bandStepFam_wood q j G hb q i P (hP.weaken pq le_rfl) n, ?_⟩
    rw [branch2 n]
    rintro x hx _ ⟨_, ⟨c, rfl, g, hg, rfl⟩, v, hv, rfl⟩
    refine ⟨wood g x v, ⟨wood g x, ⟨g, hg, x, hx, rfl⟩, v, hv, rfl⟩, ?_⟩
    refine chain ?_ (branch_query_zero_le g v v x)
    rw [query]; exact .ask (.same _)
  refine (stage2 n).join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa z hz c
  have hz' : z < band (i + ω ^ (j + ω ^ (0 : O) * Ω)) := by simpa using hz
  obtain ⟨w, hw, kw⟩ := interpolateBandTower e c i j 0 hz'
  have hq : ω ^ (w + 3) < a := pow e (add_nat_lt_of_E e hw 3)
  let q := max p (ω ^ (w + 3))
  refine ⟨q, max_lt pa hq, band (i + ω ^ (j + ω ^ q)), ?_, sub q (le_max_left ..)⟩
  refine kw.trans_le (bandNormal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (add_le_add le_rfl ?_))))
  rw [opow_zero, one_mul]
  exact opow_le_opow_right omega0_pos (le_max_right p (ω ^ (w + 3)))

theorem extract_bark {k : O} {y : S} (l : k < ht y) (c : C) :
    ∃ y', k ≤ ht y' ∧ ∀ u v x, Branch x (bark c (.s y') u v) (bark c y u v) := by
  induction y with
  | z => exact False.elim ((not_lt_of_ge zero_le) l)
  | s y' => exact ⟨y', lt_add_one_iff.mp l, fun _ _ _ => .same _⟩
  | lim f ih =>
    rw [ht] at l
    obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp l
    obtain ⟨y', hy', hbr⟩ := ih j hj
    exact ⟨y', hy', fun u v x => by rw [bark]; exact .lim (n := j) (hbr u v x)⟩

theorem opowScaleFam_bark_zero {s : O} {K : Fam C} (hK : OpowScaleFam (ω ^ s) K) :
    OpowScaleFam (ω ^ s * ω) (fun c' => ∃ c, K c ∧ c' = bark c .z) := by
  intro j G hb p i P hP
  have hiter (m : ℕ) : BandStepFam (ω ^ (j + ω ^ s * (m : O)))
      (fun h => ∃ c, K c ∧ ∃ g, G g ∧ h = c^[m] g) := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact hb.of_branch (by rintro _ ⟨_, _, g, hg, h⟩; exact ⟨g, hg, fun _ _ => h ▸ .same _⟩)
    | succ m ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine (hK (j + ω ^ s * (m : O)) _ ih).of_branch ?_
      rintro _ ⟨c, hc, g, hg, rfl⟩
      rw [Function.iterate_succ_apply']
      exact ⟨c (c^[m] g), ⟨c, hc, c^[m] g, ⟨c, hc, g, hg, rfl⟩, rfl⟩, fun _ _ => .same _⟩
  refine pass2Fam (fun n => hiter (2 ^ n) p i P hP) ?_ ?_
  · intro n x _ _ hmem
    rcases hmem with ⟨_, ⟨_, ⟨c, hc, rfl⟩, g, hg, rfl⟩, v, hv, rfl⟩
    exact ⟨c^[2 ^ n] g v, ⟨c^[2 ^ n] g, ⟨c, hc, g, hg, rfl⟩, v, hv, rfl⟩,
      by rw [bark]; exact .lim (n := n) (.same _)⟩
  · intro z hz
    exact dyCof (bandNormal.comp ((isNormal_add_right i).comp
      ((isNormal_opow one_lt_omega0).comp ((isNormal_add_right j).comp
        (isNormal_mul_right (opow_pos s omega0_pos)))))) hz

private theorem one_add_limit {r : O} (lr : Order.IsSuccLimit r) : 1 + r = r := by
  have hω : ω ≤ r := Ordinal.omega0_le_of_isSuccLimit lr
  have hsub : r = ω + (r - ω) := (Ordinal.add_sub_cancel_of_le hω).symm
  have h1ω : (1 : O) + ω = ω := Ordinal.one_add_omega0
  rw [hsub, ← add_assoc, h1ω]

/-- `bark c y` multiplies the `OpowScaleFam` exponent by `ω ^ (1 + r)` whenever `r ≤ ht y`. -/
theorem opowScaleFam_bark (r : O) : ∀ (s : O) (K : Fam C), OpowScaleFam (ω ^ s) K →
    OpowScaleFam (ω ^ s * ω ^ (1 + r))
      (fun c' => ∃ c, K c ∧ ∃ y, r ≤ ht y ∧ c' = bark c y) := by
  induction r using Ordinal.limitRecOn with
  | zero =>
    intro s K hK
    rw [add_zero, opow_one]
    refine (opowScaleFam_bark_zero hK).of_branch ?_
    rintro _ ⟨c, hc, y, _, rfl⟩
    exact ⟨bark c .z, ⟨c, hc, rfl⟩, fun g v x => branch_bark_zero_le c y g v x⟩
  | add_one r ih =>
    intro s K hK
    let K1 : Fam C := fun c' => ∃ c, K c ∧ ∃ y', r ≤ ht y' ∧ c' = bark c y'
    have hK1 : OpowScaleFam (ω ^ (s + (1 + r))) K1 := by
      rw [Ordinal.opow_add]; exact ih s K hK
    have hK2 : OpowScaleFam (ω ^ (s + (1 + r)) * ω ^ (1 + r))
        (fun c'' => ∃ c1, K1 c1 ∧ ∃ y', r ≤ ht y' ∧ c'' = bark c1 y') :=
      ih (s + (1 + r)) K1 hK1
    have hle : ω ^ s * ω ^ (1 + (r + 1)) ≤ ω ^ (s + (1 + r)) * ω ^ (1 + r) := by
      rw [← Ordinal.opow_add, ← Ordinal.opow_add, add_assoc]
      apply opow_le_opow_right omega0_pos
      apply add_le_add le_rfl
      rw [← add_assoc]
      exact add_le_add le_rfl (le_self_add (a := (1 : O)) (b := r))
    refine (hK2.mono_scale hle).of_branch ?_
    rintro _ ⟨c, hc, y, hy, rfl⟩
    obtain ⟨y', hy', hbr⟩ := extract_bark (lt_of_lt_of_le (lt_add_one r) hy) c
    refine ⟨bark (bark c y') y', ⟨bark c y', ⟨c, hc, y', hy', rfl⟩, y', hy', rfl⟩, fun g v x => ?_⟩
    refine chain ?_ (hbr g v x)
    rw [bark]; exact .lim (n := 1) (.same _)
  | limit r lr ih =>
    intro s K hK j G hb p i P hP n
    rw [one_add_limit lr]
    have sub (a : O) (ha : a < r) :
        Part2 (stage2 n).r (stage2 n).R
          (fun w => ∃ h, (∃ c', (∃ c, K c ∧ ∃ y, r ≤ ht y ∧ c' = bark c y) ∧ ∃ g, G g ∧ h = c' g) ∧
            ∃ v, P v ∧ w = h v)
          p (band (i + ω ^ (j + ω ^ s * ω ^ (1 + a)))) := by
      refine ⟨_, ih a ha s K hK j G hb p i P hP n, ?_⟩
      rw [branch2 n]
      rintro x _ _ ⟨_, ⟨_, ⟨c, hc, y, hy, rfl⟩, g, hg, rfl⟩, v, hv, rfl⟩
      exact ⟨bark c y g v, ⟨bark c y g, ⟨bark c y, ⟨c, hc, y, ha.le.trans hy, rfl⟩, g, hg, rfl⟩,
        v, hv, rfl⟩, .same _⟩
    refine (stage2 n).join ⟨p, le_rfl, _, sub 0 lr.pos⟩ ?_
    intro _ _ pa z hz _
    obtain ⟨a, ha, hm⟩ := pre (bandNormal.comp ((isNormal_add_right i).comp
      ((isNormal_opow one_lt_omega0).comp ((isNormal_add_right j).comp
        ((isNormal_mul_right (opow_pos s omega0_pos)).comp (isNormal_opow one_lt_omega0))))))
      lr.pos hz
    refine ⟨p, pa, _, (hm (a + 1) (lt_add_one a)).trans_le ?_, sub (a + 1) (lr.add_one_lt ha)⟩
    exact bandNormal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos
      (add_le_add le_rfl (mul_le_mul_right (opow_le_opow_right omega0_pos le_add_self) _))))

/-- `nu` multiplies the `OpowScaleFam` exponent by `Ω`. -/
theorem opowScaleFam_nu (s : O) (K : Fam C) (hK : OpowScaleFam (ω ^ s) K) :
    OpowScaleFam (ω ^ s * Ω) (fun c' => ∃ c, K c ∧ c' = nu c) := by
  intro j G hb p i P hP n
  have sub (q : O) (pq : p ≤ q) :
      Part2 (stage2 n).r (stage2 n).R
        (fun w => ∃ h, (∃ c', (∃ c, K c ∧ c' = nu c) ∧ ∃ g, G g ∧ h = c' g) ∧
          ∃ v, P v ∧ w = h v)
        q (band (i + ω ^ (j + ω ^ s * ω ^ (1 + q)))) := by
    refine ⟨_, opowScaleFam_bark q s K hK j G hb q i P (hP.weaken pq le_rfl) n, ?_⟩
    rw [branch2 n]
    rintro x hx _ ⟨_, ⟨_, ⟨c, hc, rfl⟩, g, hg, rfl⟩, v, hv, rfl⟩
    refine ⟨bark c x g v, ⟨bark c x g, ⟨bark c x, ⟨c, hc, x, hx, rfl⟩, g, hg, rfl⟩, v, hv, rfl⟩, ?_⟩
    refine chain ?_ (branch_queryB_zero_le c v g v x)
    rw [queryB]; exact .ask (.same _)
  refine (stage2 n).join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa z hz c
  obtain ⟨w, hw, kw⟩ := interpolateBandTower e c i j s hz
  have hq : ω ^ (w + 3) < a := pow e (add_nat_lt_of_E e hw 3)
  let q := max p (ω ^ (w + 3))
  refine ⟨q, max_lt pa hq, band (i + ω ^ (j + ω ^ s * ω ^ (1 + q))), ?_, sub q (le_max_left ..)⟩
  refine kw.trans_le (bandNormal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (add_le_add le_rfl (mul_le_mul_right (opow_le_opow_right omega0_pos ?_) _)))))
  exact (le_max_right p (ω ^ (w + 3))).trans le_add_self

private theorem omega_pow_eq_opow (n : ℕ) : Ω ^ (n : O) = ω ^ (Ω * (n : O)) := by
  have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
  calc Ω ^ (n : O) = (ω ^ Ω) ^ (n : O) := by rw [hωΩ]
    _ = ω ^ (Ω * (n : O)) := (Ordinal.opow_mul ..).symm

/-- Every `nu^[k] mu` has `OpowScaleFam (Ω ^ (k + 1))`. -/
theorem opowScaleFam_nu_iter (k : ℕ) : OpowScaleFam (Ω ^ ((k + 1 : ℕ) : O)) (one (nu^[k] mu)) := by
  induction k with
  | zero => simpa using opowScaleFam_mu
  | succ k ih =>
    have hrew : Ω ^ ((k + 1 : ℕ) : O) = ω ^ (Ω * ((k + 1 : ℕ) : O)) := omega_pow_eq_opow (k + 1)
    rw [hrew] at ih
    have hstep := opowScaleFam_nu (Ω * ((k + 1 : ℕ) : O)) (one (nu^[k] mu)) ih
    have hmul : ω ^ (Ω * ((k + 1 : ℕ) : O)) * Ω = Ω ^ ((k + 2 : ℕ) : O) := by
      rw [← hrew, show ((k + 2 : ℕ) : O) = ((k + 1 : ℕ) : O) + 1 by norm_cast, Ordinal.opow_add_one]
    rw [hmul] at hstep
    refine hstep.of_branch ?_
    rintro _ rfl
    rw [Function.iterate_succ_apply']
    exact ⟨nu (nu^[k] mu), ⟨nu^[k] mu, rfl, rfl⟩, fun _ _ _ => .same _⟩

/-- Every `nu^[k] mu seed` achieves `BandStepFam (ω ^ (Ω ^ (k + 1)))`. -/
theorem bandStepFam_nu_iter_seed (k : ℕ) :
    BandStepFam (ω ^ (Ω ^ ((k + 1 : ℕ) : O))) (one (nu^[k] mu seed)) := by
  cases k with
  | zero => simpa using bandStepFam_mu_seed
  | succ k =>
    let c : C := nu^[k] mu
    let s : O := Ω * ((k + 1 : ℕ) : O)
    have hs : ω ^ s = Ω ^ ((k + 1 : ℕ) : O) := (omega_pow_eq_opow (k + 1)).symm
    have hK : OpowScaleFam (ω ^ s) (one c) := by rw [hs]; exact opowScaleFam_nu_iter k
    have hmu0 : BandStepFam (ω ^ (0 : O)) (one (mu seed)) :=
      bandStepFam_mu_seed.mono_step (opow_le_opow_right omega0_pos (zero_le (a := Ω)))
    have hbark (r : O) : BandStepFam (ω ^ (ω ^ s * ω ^ (1 + r)))
        (fun h => ∃ y, r + 1 ≤ ht y ∧ h = bark c y seed) := by
      let K1 : Fam C := fun c' => ∃ c0, one c c0 ∧ ∃ y', r ≤ ht y' ∧ c' = bark c0 y'
      have hK1 : OpowScaleFam (ω ^ s * ω ^ (1 + r)) K1 := opowScaleFam_bark r s (one c) hK
      let G1 : Fam U := fun h => ∃ c', K1 c' ∧ h = c' seed
      have hG1 : BandStepFam (ω ^ (0 : O)) G1 := by
        refine hmu0.of_branch ?_
        rintro _ ⟨_, ⟨_, rfl, y', _, rfl⟩, rfl⟩
        exact ⟨mu seed, rfl, fun v x =>
          chain (branch_mu_le_nu_iter k seed v x) (branch_bark_apply c y' seed v x)⟩
      have hcomp := hK1 0 G1 hG1
      rw [zero_add] at hcomp
      refine hcomp.of_branch ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨y', hy', hbr⟩ := extract_bark (lt_of_lt_of_le (lt_add_one r) hy) c
      refine ⟨bark c y' (bark c y' seed),
        ⟨bark c y', ⟨c, rfl, y', hy', rfl⟩, bark c y' seed,
          ⟨bark c y', ⟨c, rfl, y', hy', rfl⟩, rfl⟩, rfl⟩, fun v x => ?_⟩
      have h1 : Branch x (bark c y' (bark c y' seed) v) (bark (bark c y') .z seed v) := by
        rw [bark]; exact .lim (n := 1) (.same _)
      have h2 : Branch x (bark (bark c y') .z seed v) (bark (bark c y') y' seed v) :=
        branch_bark_zero_le (bark c y') y' seed v x
      have h3 : Branch x (bark (bark c y') y' seed v) (bark c (.s y') seed v) := by
        rw [bark]; exact .lim (n := 1) (.same _)
      exact chain h1 (chain h2 (chain h3 (hbr seed v x)))
    have hmul : ω ^ s * Ω = Ω ^ ((k + 2 : ℕ) : O) := by
      rw [hs, show ((k + 2 : ℕ) : O) = ((k + 1 : ℕ) : O) + 1 by norm_cast, Ordinal.opow_add_one]
    rw [← hmul, Function.iterate_succ_apply']
    intro p i P hP n
    have sub (q : O) (pq : p ≤ q) :
        Part2 (stage2 n).r (stage2 n).R
          (fun w => ∃ g, one (nu c seed) g ∧ ∃ v, P v ∧ w = g v)
          (q + 1) (band (i + ω ^ (ω ^ s * ω ^ (1 + q)))) := by
      refine ⟨_, hbark q (q + 1) i P (hP.weaken (pq.trans (le_self_add)) le_rfl) n, ?_⟩
      rw [branch2 n]
      rintro x hx _ ⟨g, rfl, v, hv, rfl⟩
      refine ⟨bark c x seed v, ⟨bark c x seed, ⟨x, hx, rfl⟩, v, hv, rfl⟩, ?_⟩
      refine chain ?_ (branch_queryB_zero_le c v seed v x)
      rw [queryB]; exact .ask (.same _)
    -- Base witness at `p`: use `bandStepFam_mu_seed` (Wait: `p ≤ p`!)
    have base : Part2 (stage2 n).r (stage2 n).R
        (fun w => ∃ g, one (nu c seed) g ∧ ∃ v, P v ∧ w = g v)
        p (band (i + ω ^ Ω)) := by
      refine ⟨_, bandStepFam_mu_seed p i P hP n, ?_⟩
      rw [branch2 n]
      rintro x _ _ ⟨g, rfl, v, hv, rfl⟩
      exact ⟨mu seed v, ⟨mu seed, rfl, v, hv, rfl⟩,
        chain (branch_mu_le_nu_iter k seed v x) (branch_nu_apply c seed v x)⟩
    refine (stage2 n).join ⟨p, le_rfl, _, base⟩ ?_
    intro a e pa z hz hc
    have hz' : z < band (i + ω ^ (0 + ω ^ s * Ω)) := by simpa using hz
    obtain ⟨w, hw, kw⟩ := interpolateBandTower e hc i 0 s hz'
    have hq : ω ^ (w + 3) < a := pow e (add_nat_lt_of_E e hw 3)
    let q := max p (ω ^ (w + 3))
    have hqa : q + 1 < a := plus e (max_lt pa hq) (big e)
    refine ⟨q + 1, hqa, band (i + ω ^ (ω ^ s * ω ^ (1 + q))), ?_, sub q (le_max_left ..)⟩
    rw [zero_add] at kw
    refine kw.trans_le (bandNormal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos
      (mul_le_mul_right (opow_le_opow_right omega0_pos ?_) _))))
    exact (le_max_right p (ω ^ (w + 3))).trans le_add_self

/-- Unconditional ZFC lower bound on `BOCutSeries.gain 2` at `band (ω ^ (Ω ^ (k + 1)))` for all `k`. -/
theorem gain2_ge_psi2_opow_omega_pow_succ (k : ℕ) :
    psi2 (band (ω ^ (Ω ^ ((k + 1 : ℕ) : O)))) 0 ≤ BOCutSeries.gain 2 := by
  have hs : Strong2 (band (0 + ω ^ (Ω ^ ((k + 1 : ℕ) : O)))) (nu^[k] mu seed .z) := by
    refine (bandStepFam_nu_iter_seed k 0 0 (one .z) start2).project ?_
    rintro x _ _ rfl
    exact ⟨nu^[k] mu seed .z, ⟨nu^[k] mu seed, rfl, .z, rfl, rfl⟩, .same _⟩
  rw [zero_add] at hs
  exact (psi2_le_run_inner_of_strong hs).trans run_inner_le_gain2

/-- Unconditional ZFC lower bound on `BOCutSeries.gain 2` at the limit `band (ω ^ (Ω ^ ω))`. -/
theorem gain2_ge_psi2_opow_omega_pow_omega :
    psi2 (band (ω ^ (Ω ^ ω))) 0 ≤ BOCutSeries.gain 2 := by
  let f (k : ℕ) : O := psi2 (band (ω ^ (Ω ^ ((k + 1 : ℕ) : O)))) 0
  have hf_le (k : ℕ) : f k ≤ BOCutSeries.gain 2 := gain2_ge_psi2_opow_omega_pow_succ k
  have hmono : Monotone f := by
    intro m n hmn
    apply psi2_mono _ (omega_pos 1)
    apply bandNormal.monotone
    apply opow_le_opow_right omega0_pos
    apply opow_le_opow_right (omega_pos 1)
    exact Nat.cast_le.mpr (Nat.add_le_add_right hmn 1)
  have spec (k : ℕ) := psi2Spec (band (ω ^ (Ω ^ ((k + 1 : ℕ) : O)))) (omega_pos 1)
  let a := ⨆ k : ℕ, f k
  have ha_le : a ≤ BOCutSeries.gain 2 := Ordinal.iSup_le hf_le
  have ha_pos : 0 < a := (spec 0).1.trans_le (Ordinal.le_iSup f 0)
  have he : E a := by
    refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
    rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun k => (spec k).2.2.e.le.trans (Ordinal.le_iSup f k)
  have href : Reflect2 a (band (ω ^ (Ω ^ ω))) := by
    rw [Reflect2]; refine ⟨he, ?_⟩
    intro z hz dz y hy
    obtain ⟨k, hk⟩ := finiteSupport2 hmono dz
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hy
    have h1Ω : (1 : O) < Ω := one_lt_omega0.trans Ordinal.omega0_lt_omega_one
    have hnorm : Order.IsNormal (fun x : O => band (ω ^ (Ω ^ x))) :=
      bandNormal.comp ((isNormal_opow one_lt_omega0).comp (isNormal_opow h1Ω))
    obtain ⟨b, hb, hbm⟩ := pre hnorm omega0_pos hz
    obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp hb
    let N := max k (max m j)
    have hlt : (j : O) < ((N + 1 : ℕ) : O) := by
      have : j < N + 1 := Nat.lt_succ_of_le ((le_max_right m j).trans (le_max_right k _))
      exact Nat.cast_lt.mpr this
    obtain ⟨q, qy, qf, rq⟩ := (spec N).2.2.sub (hbm _ hlt)
      (hk.up (hmono (le_max_left ..)))
      (hm.trans_le (hmono ((le_max_left m j).trans (le_max_right k _))))
    exact ⟨q, qy, qf.trans_le (Ordinal.le_iSup f N), rq⟩
  exact (least2 ha_pos href).trans ha_le

/-! ### 5. Strict Separation Chain Above `howardThreshold` and `r KPRoot = psi (band Ω) 0` -/

private theorem hull2_omega_sq : Hull2 a (Ω ^ (2 : O)) := by
  have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
  have h : Ω ^ (2 : O) = ω ^ (Ω + Ω) := by
    rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, opow_one]
    calc Ω * Ω = ω ^ Ω * ω ^ Ω := by rw [hωΩ]
      _ = ω ^ (Ω + Ω) := (Ordinal.opow_add ..).symm
  rw [h]; exact .exp (.add .top .top)

private theorem hull2_omega_pow_omega0 (e : E a) : Hull2 a (Ω ^ ω) := by
  have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
  have h1 : Ω * ω = ω ^ (Ω + 1) := calc
    Ω * ω = ω ^ Ω * ω ^ (1 : O) := by rw [hωΩ, opow_one]
    _ = ω ^ (Ω + 1) := (Ordinal.opow_add ..).symm
  have h2 : Ω ^ ω = ω ^ (ω ^ (Ω + 1)) := calc
    Ω ^ ω = (ω ^ Ω) ^ ω := by rw [hωΩ]
    _ = ω ^ (Ω * ω) := (Ordinal.opow_mul ..).symm
    _ = ω ^ (ω ^ (Ω + 1)) := by rw [h1]
  rw [h2]; exact .exp (.exp (.add .top (.old (big e))))

private theorem hull2_omega_pow_omega : Hull2 a (Ω ^ Ω) := by
  have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
  have h1 : Ω * Ω = ω ^ (Ω + Ω) := calc
    Ω * Ω = ω ^ Ω * ω ^ Ω := by rw [hωΩ]
    _ = ω ^ (Ω + Ω) := (Ordinal.opow_add ..).symm
  have h2 : Ω ^ Ω = ω ^ (ω ^ (Ω + Ω)) := calc
    Ω ^ Ω = (ω ^ Ω) ^ Ω := by rw [hωΩ]
    _ = ω ^ (Ω * Ω) := (Ordinal.opow_mul ..).symm
    _ = ω ^ (ω ^ (Ω + Ω)) := by rw [h1]
  rw [h2]; exact .exp (.exp (.add .top .top))

open Proofs.N61 in
/-- Strict separation chain unconditionally proved in ZFC:
`howardThreshold < r KPRoot = psi (band Ω) 0 < psi2 (band (Ω ^ 2)) 0 < psi2 (band (Ω ^ ω)) 0
  < psi2 (band (Ω ^ Ω)) 0 < psi2 (band (ω ^ (Ω ^ ω))) 0 ≤ BOCutSeries.gain 2`. -/
theorem gain2_strict_chain :
    howardThreshold < r KPRoot ∧
    r KPRoot < psi2 (band (Ω ^ (2 : O))) 0 ∧
    psi2 (band (Ω ^ (2 : O))) 0 < psi2 (band (Ω ^ ω)) 0 ∧
    psi2 (band (Ω ^ ω)) 0 < psi2 (band (Ω ^ Ω)) 0 ∧
    psi2 (band (Ω ^ Ω)) 0 < psi2 (band (ω ^ (Ω ^ ω))) 0 ∧
    psi2 (band (ω ^ (Ω ^ ω))) 0 ≤ BOCutSeries.gain 2 := by
  have h1Ω : (1 : O) < Ω := one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  have hΩ_lt_sq : Ω < Ω ^ (2 : O) := by
    simpa [opow_one] using (isNormal_opow h1Ω).strictMono (show (1 : O) < 2 by norm_num)
  have hsq_lt_ω : Ω ^ (2 : O) < Ω ^ ω :=
    (isNormal_opow h1Ω).strictMono (Ordinal.natCast_lt_omega0 2)
  have hω_lt_Ω : Ω ^ ω < Ω ^ Ω :=
    (isNormal_opow h1Ω).strictMono (Ordinal.omega0_lt_omega_one)
  have hΩΩ_lt_tower : Ω ^ Ω < ω ^ (Ω ^ ω) := by
    have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
    have h1 : Ω ^ Ω = ω ^ (Ω ^ (2 : O)) := calc
      Ω ^ Ω = (ω ^ Ω) ^ Ω := by rw [hωΩ]
      _ = ω ^ (Ω * Ω) := (Ordinal.opow_mul ..).symm
      _ = ω ^ (Ω ^ (2 : O)) := by rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, opow_one]
    rw [h1]
    exact (isNormal_opow one_lt_omega0).strictMono hsq_lt_ω
  have hhoward : howardThreshold < r KPRoot := by
    rw [← O14Gain2.howard, O14Gain2.rootExact]
    have d := psiSpec (band Ω) (omega_pos 1)
    have hlt : band 1 < band Ω := bandNormal.strictMono h1Ω
    have hc : Hull (psi (band Ω) 0) (band 1) := by
      have h1lt : (1 : O) < psi (band Ω) 0 := big d.2.2.e
      exact .new h1lt
    obtain ⟨b, xb, ba, rb⟩ := d.2.2.sub hlt hc d.1
    exact (least xb rb).trans_lt ba
  refine ⟨hhoward, ?_, ?_, ?_, ?_, gain2_ge_psi2_opow_omega_pow_omega⟩
  · rw [O14Gain2.rootExact]
    exact psi_lt_psi2_of_gt_bandOmega (bandNormal.strictMono hΩ_lt_sq)
  · have d := psi2Spec (band (Ω ^ ω)) (omega_pos 1)
    exact psi2_strictMono_of_hull (omega_pos 1) (bandNormal.strictMono hsq_lt_ω)
      (Hull2.band d.1 hull2_omega_sq)
  · have d := psi2Spec (band (Ω ^ Ω)) (omega_pos 1)
    exact psi2_strictMono_of_hull (omega_pos 1) (bandNormal.strictMono hω_lt_Ω)
      (Hull2.band d.1 (hull2_omega_pow_omega0 d.2.2.e))
  · have d := psi2Spec (band (ω ^ (Ω ^ ω))) (omega_pos 1)
    exact psi2_strictMono_of_hull (omega_pos 1) (bandNormal.strictMono hΩΩ_lt_tower)
      (Hull2.band d.1 hull2_omega_pow_omega)

end Calibration

#print axioms psi2Spec
#print axioms psi_lt_psi2_of_gt_bandOmega
#print axioms noPrice_lt_psi2
#print axioms gain2_ge_psi2_opow_omega_pow_succ
#print axioms gain2_ge_psi2_opow_omega_pow_omega
#print axioms gain2_strict_chain

end LogicUnity.CrossRepo.Gain2InnerCollapse

import LogicUnity.CrossRepo.O15Gain2Ceiling

/-!
# Gain2QueryVeblen: Non-`.z` Dialogue Calibration of `O15Gain2.query` and Unconditional `psi2 (veblen 2 (Ω + 1)) 0 ≤ BOCutSeries.gain 2`

Advances Front 1 (`Gain 2`, Component 8 — Candidate A calibration, continuing A-R1099 /
`O15Gain2` and the open non-`.z` dialogue step) unconditionally in ZFC against the repository
as it stands (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`,
zero `native_decide`):

1. Builds the unconditional ZFC Veblen-closed collapsing function `psi2` at `Ω = ω₁`
   (`Hull2` closed under `< a`, `Ω`, `+`, `ω ^ ·`, and `veblen (1 + α) (Ω + β)`), with
   `interpolate2`, `interpolateBand2`, `psi2Spec`, `psi_le_psi2`, `psi2_strictMono_of_hull`,
   and `noPrice_lt_psi2`.
2. Builds a parameterized `GoodBase` / `layersOf` / `OpowTestOf` / `qBaseOf` tower over `Test2 D`
   calibrating the non-`.z` dialogue argument `d : D` of `O15Gain2.query u d v`, proving
   `goodBase_qBaseOf : GoodBase B → GoodBase (qBaseOf B)`.
3. Proves by induction on `m : ℕ` via `qBaseOf` transfer that for every `GoodBase B`,
   `GoodStrong B 0 (band^[m + 1] Ω) (one ((mu (mu (mu seed)))^[m + 1] .z))`, and deduces
   `GoodStrong B 0 (veblen 2 (Ω + 1)) (one (wood (mu (mu (mu seed))) .z .z))`.
4. Bridges `wood (mu (mu (mu seed))) .z .z` into `O15Gain2.inner` and `BOCutSeries.gain 2`,
   proving unconditionally:
   - `psi2 (band (band 1)) 0 ≤ BOCutSeries.gain 2`
   - `∀ m : ℕ, psi2 (band^[m + 1] Ω) 0 ≤ BOCutSeries.gain 2`
   - `psi2 (veblen 2 (Ω + 1)) 0 ≤ BOCutSeries.gain 2`
   together with the strict separation chain
   `howardThreshold < r KPRoot = psi (band Ω) 0 < psi2 (band (ω ^ (Ω ^ ω))) 0`
   `< psi2 (band (band 1)) 0 < psi2 (band (band Ω)) 0 < psi2 (veblen 2 (Ω + 1)) 0`
   `≤ BOCutSeries.gain 2`.
-/

namespace LogicUnity.CrossRepo.Gain2QueryVeblen

open Ordinal Order Proofs.N61
open O6Gain2 O10Gain2 O13Gain2 O14Gain2 O15Gain2
open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open O12Gain2 (run)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open scoped Ordinal

variable {a b p q t u v w x y z i j s : O}

/-! ### 1. Veblen-Band Hull `Hull2` and Collapsing Function `psi2` -/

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

/-- Collapsing hull at `a < Ω`: closed under `< a`, `Ω`, `+`, `ω ^ ·`, and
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
  | old k => exact k
  | top => exact False.elim (lt_irrefl _ l)
  | add _ _ r s => exact plus e (r (le_self_add.trans_lt l)) (s (le_add_self.trans_lt l))
  | exp _ r => exact pow e (r ((right_le_opow _ one_lt_omega0).trans_lt l))
  | veb _ _ _ _ => exact False.elim ((veblen_one_add_ge_omega _ _).not_gt l)

private theorem ep (e : E a) : 0 < a := (opow_pos a omega0_pos).trans_eq e

private theorem big (e : E a) : 1 < a := by
  have h := (isNormal_opow one_lt_omega0).strictMono (ep e)
  rw [opow_zero, e] at h; exact h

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
    have eq (n) : seq (n + 1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      change (seq n).val < (seq (n + 1)).val; rw [eq]; exact (hg _).1
    let a := ⨆ n, f n
    have ha : a < Ω := Ordinal.iSup_lt_omega_one fun n => (seq n).2
    refine ⟨a, (m Nat.zero_lt_one).trans_le (Ordinal.le_iSup f 1), ha, ?_⟩
    rw [Reflect2]; constructor
    · refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
      intro h
      obtain ⟨y, hy, k⟩ := pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt
        ((m Nat.zero_lt_one).trans_le (Ordinal.le_iSup f 1))) h
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
      have b : ω ^ f n ≤ f (n + 1) := by change ω ^ (seq n).val ≤ (seq (n + 1)).val; rw [eq]; exact (hg _).2.1
      exact (Ordinal.le_iSup f (n + 1)).not_gt ((k (f n) hn).trans_le b)
    intro u ut cu z za
    obtain ⟨j, hj⟩ := finiteSupport2 m.monotone cu
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    have c' : Hull2 (f n) u := hj.up (m.monotone (le_max_left ..))
    have z' : z < f n := hk.trans_le (m.monotone (le_max_right ..))
    obtain ⟨b, fb, bn, rb⟩ := (hg (seq n)).2.2 u ut c'
    exact ⟨b, z'.trans fb, bn.trans_le (by
      rw [← eq]; exact Ordinal.le_iSup f (n + 1)), rb⟩

/-- Unconditional ZFC collapsing function `psi2` under `Hull2`. -/
noncomputable def psi2 (t x : O) : O :=
  sInf {a | x < a ∧ Reflect2 a t}

theorem psi2Spec (t : O) (l : x < Ω) : x < psi2 t x ∧ psi2 t x < Ω ∧ Reflect2 (psi2 t x) t := by
  obtain ⟨a, h1, h2, h3⟩ := existsCap2 t x l
  have ha : a ∈ {a | x < a ∧ Reflect2 a t} := ⟨h1, h3⟩
  have mem := csInf_mem (Set.nonempty_of_mem ha)
  exact ⟨mem.1, (csInf_le (OrderBot.bddBelow _) ha).trans_lt h2, mem.2⟩

theorem least2 (h : x < a) (r : Reflect2 a t) : psi2 t x ≤ a :=
  csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ Reflect2 b t} from ⟨h, r⟩)

theorem psi_le_psi2 (t : O) (l : x < Ω) : psi t x ≤ psi2 t x :=
  least (psi2Spec t l).1 (psi2Spec t l).2.2.toOld

theorem psi2_mono (h : s ≤ t) (l : x < Ω) : psi2 s x ≤ psi2 t x :=
  least2 (psi2Spec t l).1 ((psi2Spec t l).2.2.down h)

theorem psi2_strictMono_of_hull {s t x : O} (l : x < Ω) (h : s < t)
    (hs : Hull2 (psi2 t x) s) : psi2 s x < psi2 t x := by
  have sp := psi2Spec t l
  obtain ⟨b, xb, ba, rb⟩ := sp.2.2.sub h hs sp.1
  exact (least2 xb rb).trans_lt ba

theorem psi_lt_psi2_of_gt_bandOmega {t : O} (ht : band Ω < t) :
    psi (band Ω) 0 < psi2 t 0 := by
  have h0 : (0 : O) < Ω := omega_pos 1
  have sp := psi2Spec t h0
  have hB : Hull2 (psi2 t 0) (band Ω) := Hull2.band (ep sp.2.2.e) .top
  exact (psi_le_psi2 (band Ω) h0).trans_lt (psi2_strictMono_of_hull h0 ht hB)

theorem noPrice_lt_psi2 {s t : O} (ht : band Ω < t) : psi s 0 < psi2 t 0 := by
  have h0 : (0 : O) < Ω := omega_pos 1
  rw [O15Gain2.saturates h0 s]
  have hle : psi (min s (band Ω)) 0 ≤ psi (band Ω) 0 :=
    least (psiSpec (band Ω) h0).1 ((psiSpec (band Ω) h0).2.2.down (min_le_right ..))
  exact hle.trans_lt (psi_lt_psi2_of_gt_bandOmega ht)


/-! ### 2. Upgraded Lower Semantics `Test2` and Parameterized `GoodBase` Tower -/

section Lower2

open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open O12Gain2 (run)
open O15Gain2 (U C wood bark query queryB seed mu nu inner)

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
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def promote2 (A : Test2 α) (op : α → β → α) (r : Rel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : Test2 β where
  r := r
  refl := re
  R := Lift2 A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : Part2 r (Lift2 A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part2 A.r A.R (pair op G P) c (bill v w) := by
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
    exact ⟨_, max_lt ba qa, bill v w, m.trans_le (add_le_add le_rfl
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

private theorem through2 {x v w} (h : Branch x v w) (b : B) :
    bodies2.r x (copy b v) (copy b w) := by
  change ∀ g, ht (copy b v g x) ≤ ht (copy b w g x)
  intro g
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => rw [copy, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => rw [copy]; exact ih

private theorem via2 {x v w} (h : Branch x v w) (u : D) :
    Branch x (request u v) (request u w) := by
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [request]; exact .lim (n := n) ih
  | ask _ ih => rw [request]; exact .ask ih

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
    rw [opow_add_one]
    refine roll2 A op (L := above i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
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
    A.R p (bill t Ω) Q := by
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

/-! ### 3. Parameterized `GoodBase`, `OpowTestOf`, and `qBaseOf` -/

/-- A `Branch`-ordered `Test2 D` whose `.z` sits at `Ω` and whose `.s` advances the price by `+ 1`.
Any `GoodBase` generates a full request-layer tower `layersOf B` and a `GoodStrong` predicate,
which in turn generates a band-stepping test `OpowTestOf B` on `U` and a strictly stronger
`GoodBase` (`qBaseOf B`) for the dialogue argument of `O15Gain2.query`. -/
structure GoodBase (B : Test2 D) : Prop where
  r_eq : B.r = Branch
  zero_omega : B.R 0 Ω (one .z)
  succ_step : ∀ {p t P}, B.R p t P → B.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b)

def layersOf (B : Test2 D) (hB : B.r = Branch) : ℕ → {A : Test2 D // A.r = Branch}
  | 0 => ⟨B, hB⟩
  | n + 1 => ⟨promote2 (layersOf B hB n).1 request Branch (fun _ _ => .same _) (by
      intro x v w h u; rw [(layersOf B hB n).2]; exact via2 h u), rfl⟩

abbrev stageOf (B : Test2 D) (hB : B.r = Branch) (n : ℕ) : Test2 D := (layersOf B hB n).1

theorem branchOf (B : Test2 D) (hB : B.r = Branch) (n : ℕ) : (stageOf B hB n).r = Branch :=
  (layersOf B hB n).2

def GoodStrong (B : Test2 D) (hB : B.r = Branch) (p t : O) (P : Fam D) : Prop :=
  ∀ n : ℕ, (stageOf B hB n).R p t P

theorem GoodStrong.weaken {B : Test2 D} {hB : B.r = Branch} {p q t w : O} {P : Fam D}
    (h : GoodStrong B hB p t P) (pq : p ≤ q) (wt : w ≤ t) : GoodStrong B hB q w P :=
  fun n => (stageOf B hB n).weaken (h n) pq wt

theorem GoodStrong.project {B : Test2 D} {hB : B.r = Branch} {p t : O} {P Q : Fam D}
    (h : GoodStrong B hB p t P) (l : Drop Branch p Q P) : GoodStrong B hB p t Q :=
  fun n => (stageOf B hB n).project (h n) (by rw [branchOf]; exact l)

private theorem hangingOf (B : Test2 D) (gB : GoodBase B) (n : ℕ) :
    Scheme2 (stageOf B gB.r_eq n) hang := by
  constructor
  · rw [branchOf]; exact fun a b => chain a b
  · rw [branchOf]; intro x g v k; rw [hang.eq_3]; exact .lim (n := k) (.same _)
  · rw [branchOf]; intro x g y k; rw [hang]; exact .lim (n := k) (.same _)
  intro p t P d
  have r : (stageOf B gB.r_eq n).R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b) := by
    cases n with
    | zero => exact gB.succ_step d
    | succ n =>
      exact rise2 (stageOf B gB.r_eq n) request D.s (fun x g u k => by
        rw [branchOf, request]; exact .lim (n := k) (.same _)) d
  apply (stageOf B gB.r_eq n).project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; rw [hang]; exact ⟨_, ⟨g, hg, rfl⟩, (stageOf B gB.r_eq n).refl ..⟩

theorem start_good {B : Test2 D} (gB : GoodBase B) : GoodStrong B gB.r_eq 0 (band 0) (one .z) := by
  rw [bandZero]; intro n
  cases n with
  | zero => exact gB.zero_omega
  | succ n =>
    change Lift2 (stageOf B gB.r_eq n) request _ _ _
    intro p v G _ r
    apply diagonal2 (hangingOf B gB n) r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    rw [branchOf, request]; exact ⟨g, hg, .ask (.same _)⟩

theorem boost_good {B : Test2 D} (gB : GoodBase B) {p t : O} {P : Fam D}
    (d : GoodStrong B gB.r_eq p t P) :
    GoodStrong B gB.r_eq p (bill t t) (fun w => ∃ v, P v ∧ w = seed v) := by
  intro n
  have f : Lift2 (stageOf B gB.r_eq n) request p t P := d (n + 1)
  apply (stageOf B gB.r_eq n).project (f le_rfl (d n))
  rintro x _ _ ⟨v, hv, rfl⟩
  rw [branchOf]
  refine ⟨request v v, ⟨v, hv, v, hv, rfl⟩, ?_⟩
  unfold seed; rw [send]; exact .ask (.same _)

/-- Base `GoodBase` corresponding to `stage2 0` (`promote2 bodies2 copy Branch`). -/
def baseCopy : Test2 D := promote2 bodies2 copy Branch (fun _ _ => .same _) through2

theorem goodBase_baseCopy : GoodBase baseCopy where
  r_eq := rfl
  zero_omega := by
    change Lift2 bodies2 copy _ _ _
    intro p v G _ r
    apply diagonal2 stems2 r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    exact ⟨g, hg, fun b => by rw [copy]⟩
  succ_step := fun d =>
    rise2 bodies2 copy D.s (fun x b u k g => by rw [copy, ht]; exact Ordinal.le_iSup _ k) d

theorem runRank2 {t : O} {u : D}
    (d : GoodStrong baseCopy goodBase_baseCopy.r_eq 0 t (one u)) :
    Base2 0 t (one (run u)) := by
  have k : Base2 0 0 (one K) := by
    refine ⟨O11Gain2.kRank.1, ?_⟩
    intro a p c; rw [Reflect2]
    exact ⟨(O11Gain2.kRank.2 p c).1, fun _ l => False.elim ((not_lt_of_ge zero_le) l)⟩
  have f : Lift2 bodies2 copy 0 t (one u) := d 0
  have b : Lift2 ground2 (fun g (c : B) => c g) 0 (bill Ω t) _ := f le_rfl deltaRank2
  have low (z v : O) : z ≤ bill v z := (right_le_opow _ one_lt_omega0).trans le_add_self
  apply ground2.project (ground2.weaken (b le_rfl k) le_rfl ((low t Ω).trans (low _ 0)))
  rintro x _ _ rfl; exact ⟨_, ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, le_rfl⟩

/-- `G : Fam U` advances any `GoodStrong B` band index by at least `δ`. -/
def BandStepAt (B : Test2 D) (hB : B.r = Branch) (p δ : O) (G : Fam U) : Prop :=
  ∀ ⦃q i P⦄, p ≤ q → GoodStrong B hB q (band i) P →
    GoodStrong B hB q (band (i + δ)) (fun w => ∃ g, G g ∧ ∃ v, P v ∧ w = g v)

/-- `OpowTestOf B` measures the `ω ^ t` band-index jump of functions `U = D → D` over `B`. -/
def OpowTestOf (B : Test2 D) (hB : B.r = Branch) : Test2 U where
  r := fun x u₁ u₂ => ∀ v, Branch x (u₁ v) (u₂ v)
  refl := fun _ _ _ => .same _
  R := fun p t G => BandStepAt B hB p (ω ^ t) G
  join := by
    intro p t G first co q i P pq hP n
    have sub {b w} (h : Part2 (fun x u₁ u₂ => ∀ v, Branch x (u₁ v) (u₂ v))
        (fun p t G => BandStepAt B hB p (ω ^ t) G) G b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part2 (stageOf B hB n).r (stageOf B hB n).R
          (fun w => ∃ g, G g ∧ ∃ v, P v ∧ w = g v) c (band (i + ω ^ w)) := by
      obtain ⟨L, hL, s⟩ := h
      refine ⟨_, hL bc (hP.weaken qc le_rfl) n, ?_⟩
      rw [branchOf]
      rintro x hx _ ⟨g, hg, v, hv, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hg
      exact ⟨u v, ⟨u, hu, v, hv, rfl⟩, le v⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine (stageOf B hB n).join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (bandNormal.monotone (add_le_add le_rfl
        (by rw [opow_zero]; exact one_le_iff_pos.mpr (opow_pos u omega0_pos)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := interpolateBand2 e c k i hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, band (i + ω ^ w), m.trans_le (bandNormal.monotone
      (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_one_le_of_lt j)))),
      sub s (le_max_left ..) (le_max_right ..)⟩

private theorem scheme_wood_opow (B : Test2 D) (hB : B.r = Branch) :
    Scheme2 (OpowTestOf B hB) wood where
  trans := fun h1 h2 v => chain (h1 v) (h2 v)
  lim := fun _ g f n v => by rw [wood.eq_3]; exact .lim (n := n) (.same _)
  suc := fun _ g y n v => by rw [wood.eq_2]; exact .lim (n := n) (.same _)
  zero := by
    intro p t P hP q i Q pq hQ n
    have aux (j : ℕ) : ∃ H, GoodStrong B hB q (band (i + ω ^ t * (j : O))) H ∧
        ∀ g, P g → ∀ v, Q v → H (g^[j] v) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨Q, hQ, fun _ _ _ hv => hv⟩
      | succ j ih =>
        obtain ⟨H, hH, hmem⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, hP pq hH, fun g hg v hv => ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨g, hg, g^[j] v, hmem g hg v hv, rfl⟩
    have sub (m : ℕ) : Part2 (stageOf B hB n).r (stageOf B hB n).R
        (fun w => ∃ g, pair wood P (· = .z) g ∧ ∃ v, Q v ∧ w = g v)
        q (band (i + ω ^ t * ((2 ^ m : ℕ) : O))) := by
      obtain ⟨H, hH, hmem⟩ := aux (2 ^ m)
      refine ⟨H, hH n, ?_⟩
      rw [branchOf]
      rintro x _ _ ⟨_, ⟨g, hg, _, rfl, rfl⟩, v, hv, rfl⟩
      refine ⟨g^[2 ^ m] v, hmem g hg v hv, ?_⟩
      rw [wood.eq_1]; exact .lim (n := m) (.same _)
    rw [opow_add_one]
    refine (stageOf B hB n).join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨m, hm⟩ := dyCof (bandNormal.comp ((isNormal_add_right i).comp
      (isNormal_mul_right (opow_pos t omega0_pos)))) hz
    exact ⟨q, qa, _, hm, sub m⟩

private theorem query_branch_mono {x v w : D} {s : S} (h : Branch s v w) (u : U) :
    Branch s (query u v x) (query u w x) := by
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [query.eq_3]; exact .lim (n := n) ih
  | ask _ ih => rw [query.eq_4]; exact .ask ih

/-- Promoting `OpowTestOf B` along `O15Gain2.query` yields a new `Test2 D` on the dialogue
argument `d : D` of `query u d v`. -/
def qBaseOf (B : Test2 D) (hB : B.r = Branch) : Test2 D :=
  promote2 (OpowTestOf B hB) query Branch (fun _ _ => .same _)
    (fun h u _ => query_branch_mono h u)

theorem goodBase_qBaseOf (B : Test2 D) (hB : B.r = Branch) : GoodBase (qBaseOf B hB) where
  r_eq := rfl
  zero_omega := by
    change Lift2 (OpowTestOf B hB) query 0 Ω (one .z)
    intro p _ G _ r
    apply diagonal2 (scheme_wood_opow B hB) r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    refine ⟨g, hg, fun w => ?_⟩
    rw [query.eq_1]; exact .ask (.same _)
  succ_step := fun d =>
    rise2 (OpowTestOf B hB) query D.s (fun _ u y n _ => by
      rw [query.eq_2]; exact .lim (n := n) (.same _)) d

theorem band_succ_wood_seed {B : Test2 D} (gB : GoodBase B) :
    (OpowTestOf B gB.r_eq).R 0 0 (one (wood seed .z)) := by
  intro q i P _ hP n
  rw [opow_zero]
  let f : O → O := fun t => bill t t
  have aux (j : ℕ) : ∃ H, GoodStrong B gB.r_eq q (f^[j] (band i)) H ∧
      ∀ v, P v → H (seed^[j] v) := by
    induction j with
    | zero => exact ⟨P, hP, fun _ hv => hv⟩
    | succ j ih =>
      obtain ⟨H, hH, hmem⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨_, boost_good gB hH, fun v hv => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨seed^[j] v, hmem v hv, rfl⟩
  have sub (m : ℕ) : Part2 (stageOf B gB.r_eq n).r (stageOf B gB.r_eq n).R
      (fun w => ∃ g, one (wood seed .z) g ∧ ∃ v, P v ∧ w = g v)
      q (f^[2 ^ m] (band i)) := by
    obtain ⟨H, hH, hmem⟩ := aux (2 ^ m)
    refine ⟨H, hH n, ?_⟩
    rw [branchOf]
    rintro x _ _ ⟨_, rfl, v, hv, rfl⟩
    refine ⟨seed^[2 ^ m] v, hmem v hv, ?_⟩
    rw [wood.eq_1]; exact .lim (n := m) (.same _)
  refine (stageOf B gB.r_eq n).join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨m, hm⟩ := O14Gain2.tower i hz
  exact ⟨q, qa, _, hm, sub m⟩

/-! ### 4. Non-`.z` Dialogue Bootstrap: `band^[m + 1] Ω` and `veblen 2 (Ω + 1)` -/

private theorem branch_wood_zero_le (u : U) (y : S) (v : D) (x : S) :
    Branch x (wood u .z v) (wood u y v) := by
  induction y with
  | z => exact .same _
  | s y ih => rw [wood.eq_2]; exact .lim (n := 0) ih
  | lim f ih => rw [wood.eq_3]; exact .lim (n := 0) (ih 0)

private theorem branch_bark_zero_le (c : C) (y : S) (u : U) (v : D) (x : S) :
    Branch x (bark c .z u v) (bark c y u v) := by
  induction y with
  | z => exact .same _
  | s y ih => rw [bark.eq_2]; exact .lim (n := 0) ih
  | lim f ih => rw [bark.eq_3]; exact .lim (n := 0) (ih 0)

private theorem branch_query_zero_le (u : U) (d v : D) (x : S) :
    Branch x (query u .z v) (query u d v) := by
  induction d with
  | z => exact .same _
  | s d ih => rw [query.eq_2]; exact .lim (n := 0) ih
  | lim f ih => rw [query.eq_3]; exact .lim (n := 0) (ih 0)
  | ask f ih => rw [query.eq_4]; exact .ask (ih x)

private theorem branch_mu_apply (u : U) (v : D) (x : S) :
    Branch x (wood u .z v) (mu u v) := by
  unfold mu
  refine chain ?_ (branch_query_zero_le u v v x)
  rw [query.eq_1]; exact .ask (branch_wood_zero_le u x v x)

private theorem branch_wood_self (u : U) (v : D) (x : S) :
    Branch x (u v) (wood u .z v) := by
  rw [wood.eq_1]; exact .lim (n := 0) (.same _)

private theorem branch_wood_seed_mu_iter (k : ℕ) (v : D) (x : S) :
    Branch x (wood seed .z v) (mu^[k + 1] seed v) := by
  induction k with
  | zero => exact branch_mu_apply seed v x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact chain ih (chain (branch_wood_self (mu^[k + 1] seed) v x)
      (branch_mu_apply (mu^[k + 1] seed) v x))

theorem opowTest_mu_iter_seed {B : Test2 D} (gB : GoodBase B) (k : ℕ) :
    (OpowTestOf B gB.r_eq).R 0 0 (one (mu^[k + 1] seed)) := by
  apply (OpowTestOf B gB.r_eq).project (band_succ_wood_seed gB)
  rintro x _ _ rfl
  exact ⟨wood seed .z, rfl, fun v => branch_wood_seed_mu_iter k v x⟩

/-- Core non-`.z` dialogue recursion: for EVERY `GoodBase B` and every `m : ℕ`,
`(mu^[3] seed)^[m + 1] .z` achieves `GoodStrong B gB.r_eq 0 (band^[m + 1] Ω)`. -/
theorem goodStrong_mu3_iter_band (m : ℕ) :
    ∀ (B : Test2 D) (gB : GoodBase B),
      GoodStrong B gB.r_eq 0 (band^[m + 1] Ω) (one ((mu^[3] seed)^[m + 1] .z)) := by
  induction m with
  | zero =>
    intro B gB
    have hq : (qBaseOf B gB.r_eq).R 0 Ω (one .z) := (goodBase_qBaseOf B gB.r_eq).zero_omega
    have hu : (OpowTestOf B gB.r_eq).R 0 0 (one (mu^[2] seed)) := opowTest_mu_iter_seed gB 1
    have hstep : (OpowTestOf B gB.r_eq).R 0 (O13Gain2.bill 0 Ω)
        (pair query (one (mu^[2] seed)) (one .z)) := hq le_rfl hu
    have h0 : GoodStrong B gB.r_eq 0 (band 0) (one .z) := start_good gB
    have hres := hstep le_rfl h0
    have hbill : (0 : O) + ω ^ (O13Gain2.bill 0 Ω) = Ω := by
      rw [zero_add, O13Gain2.bill, zero_add]
      have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
      rw [hωΩ, hωΩ]
    rw [hbill] at hres
    refine hres.project ?_
    rintro x _ _ rfl
    refine ⟨query (mu^[2] seed) .z .z,
      ⟨query (mu^[2] seed) .z, ⟨mu^[2] seed, rfl, .z, rfl, rfl⟩, .z, rfl, rfl⟩, ?_⟩
    exact .same _
  | succ m ih =>
    intro B gB
    let B' := qBaseOf B gB.r_eq
    have gB' : GoodBase B' := goodBase_qBaseOf B gB.r_eq
    have hm : GoodStrong B' gB'.r_eq 0 (band^[m + 1] Ω) (one ((mu^[3] seed)^[m + 1] .z)) :=
      ih B' gB'
    have hq : (qBaseOf B gB.r_eq).R 0 (band^[m + 1] Ω) (one ((mu^[3] seed)^[m + 1] .z)) := hm 0
    have hu : (OpowTestOf B gB.r_eq).R 0 0 (one (mu^[2] seed)) := opowTest_mu_iter_seed gB 1
    have hstep : (OpowTestOf B gB.r_eq).R 0 (O13Gain2.bill 0 (band^[m + 1] Ω))
        (pair query (one (mu^[2] seed)) (one ((mu^[3] seed)^[m + 1] .z))) := hq le_rfl hu
    have h0 : GoodStrong B gB.r_eq 0 (band 0) (one ((mu^[3] seed)^[m + 1] .z)) := by
      have hsub := ih B gB
      have hle : band 0 ≤ band^[m + 1] Ω := by
        rw [Function.iterate_succ_apply']
        exact bandNormal.monotone (zero_le (a := band^[m] Ω))
      exact hsub.weaken le_rfl hle
    have hres := hstep le_rfl h0
    have hE : ω ^ (band^[m + 1] Ω) = band^[m + 1] Ω := by
      rw [Function.iterate_succ_apply']; exact bandE _
    have hbill : (0 : O) + ω ^ (O13Gain2.bill 0 (band^[m + 1] Ω)) = band^[m + 1] Ω := by
      rw [zero_add, O13Gain2.bill, zero_add, hE, hE]
    rw [hbill, ← Function.iterate_succ_apply' band (m + 1) Ω] at hres
    refine hres.project ?_
    rintro x _ _ rfl
    let v := (mu^[3] seed)^[m + 1] .z
    refine ⟨query (mu^[2] seed) v v,
      ⟨query (mu^[2] seed) v, ⟨mu^[2] seed, rfl, v, rfl, rfl⟩, v, rfl, rfl⟩, ?_⟩
    change Branch x (mu^[3] seed v) ((mu^[3] seed)^[m + 1 + 1] .z)
    rw [Function.iterate_succ_apply' (mu^[3] seed) (m + 1) .z]
    exact .same _

/-! ### 5. `veblen 2 (Ω + 1)`, Unconditional `Gain 2` Lower Bounds, and Strict Separation Chain -/

private theorem isNormal_map_limit_aux {f : O → O} (hf : Order.IsNormal f) {x : O}
    (lx : Order.IsSuccLimit x) : f x = ⨆ y : Set.Iio x, f y.val := by
  haveI : Nonempty (Set.Iio x) := ⟨⟨0, lx.pos⟩⟩
  have hx : x = ⨆ y : Set.Iio x, y.val := by
    refine le_antisymm ?_ (Ordinal.iSup_le fun y => y.2.le)
    by_contra! h
    have h1 := lx.succ_lt h
    exact (Ordinal.le_iSup (fun y : Set.Iio x => y.val) ⟨_, h1⟩).not_gt (Order.lt_succ _)
  conv_lhs => rw [hx]
  exact hf.map_iSup Ordinal.bddAbove_of_small

private theorem countable_Iio_of_lt_omega_one {x : O} (hx : x < Ω) : Countable (Set.Iio x) :=
  ((smallHull2 hx).mono (fun _ hy => Hull2.old hy)).to_subtype

private theorem epsilon_lt_omega_one {x : O} (hx : x < Ω) : ε_ x < Ω := by
  have h1 : (1 : O) = 0 + 1 := (zero_add 1).symm
  have hEps : ∀ y, ε_ y = deriv (fun z : O => ω ^ z) y := fun y => by
    rw [← veblen_one_eq_epsilon, h1, Ordinal.veblen_add_one]
    simp [Ordinal.veblen_zero]
  rw [hEps]
  induction x using Ordinal.limitRecOn with
  | zero =>
    rw [Ordinal.deriv_zero_right]
    calc nfp (fun z : O => ω ^ z) 0
        ≤ ⨆ m : ℕ, (fun z : O => ω ^ z)^[m] 0 :=
          Ordinal.nfp_le fun n => Ordinal.le_iSup (fun m : ℕ => (fun z : O => ω ^ z)^[m] 0) n
      _ < Ω := Ordinal.iSup_lt_omega_one fun n => by
          induction n with
          | zero => exact omega_pos 1
          | succ n ih => rw [Function.iterate_succ_apply']; exact omegaPow ih
  | add_one x ih =>
    rw [← Order.succ_eq_add_one, Ordinal.deriv_succ, Order.succ_eq_add_one]
    have hx' : x < Ω := (lt_add_one x).trans hx
    calc nfp (fun z : O => ω ^ z) (deriv (fun z : O => ω ^ z) x + 1)
        ≤ ⨆ m : ℕ, (fun z : O => ω ^ z)^[m] (deriv (fun z : O => ω ^ z) x + 1) :=
          Ordinal.nfp_le fun n => Ordinal.le_iSup
            (fun m : ℕ => (fun z : O => ω ^ z)^[m] (deriv (fun z : O => ω ^ z) x + 1)) n
      _ < Ω := Ordinal.iSup_lt_omega_one fun n => by
          induction n with
          | zero => exact omegaSucc (ih hx')
          | succ n ihn => rw [Function.iterate_succ_apply']; exact omegaPow ihn
  | limit x lx ih =>
    have hnorm : Order.IsNormal (deriv (fun z : O => ω ^ z)) := by
      have hEq : (deriv (fun z : O => ω ^ z)) = epsilon := funext fun y => (hEps y).symm
      rw [hEq]; exact Ordinal.isNormal_veblen 1
    rw [isNormal_map_limit_aux hnorm lx]
    haveI : Countable (Set.Iio x) := countable_Iio_of_lt_omega_one hx
    exact Ordinal.iSup_lt_omega_one fun y : Set.Iio x => ih y.val y.2 (y.2.trans hx)

private theorem veblen_two_lt_omega_one {x : O} (hx : x < Ω) : veblen 2 x < Ω := by
  have h2 : (2 : O) = 1 + 1 := by norm_num
  have hEq : veblen 2 = deriv (veblen 1) := by rw [h2, Ordinal.veblen_add_one]
  rw [hEq]
  induction x using Ordinal.limitRecOn with
  | zero =>
    rw [Ordinal.deriv_zero_right]
    calc nfp (veblen 1) 0
        ≤ ⨆ m : ℕ, (veblen 1)^[m] 0 :=
          Ordinal.nfp_le fun n => Ordinal.le_iSup (fun m : ℕ => (veblen 1)^[m] 0) n
      _ < Ω := Ordinal.iSup_lt_omega_one fun n => by
          induction n with
          | zero => exact omega_pos 1
          | succ n ih =>
            rw [Function.iterate_succ_apply', veblen_one_eq_epsilon]
            exact epsilon_lt_omega_one ih
  | add_one x ih =>
    rw [← Order.succ_eq_add_one, Ordinal.deriv_succ, Order.succ_eq_add_one]
    have hx' : x < Ω := (lt_add_one x).trans hx
    calc nfp (veblen 1) (deriv (veblen 1) x + 1)
        ≤ ⨆ m : ℕ, (veblen 1)^[m] (deriv (veblen 1) x + 1) :=
          Ordinal.nfp_le fun n => Ordinal.le_iSup
            (fun m : ℕ => (veblen 1)^[m] (deriv (veblen 1) x + 1)) n
      _ < Ω := Ordinal.iSup_lt_omega_one fun n => by
          induction n with
          | zero => exact omegaSucc (ih hx')
          | succ n ihn =>
            rw [Function.iterate_succ_apply', veblen_one_eq_epsilon]
            exact epsilon_lt_omega_one ihn
  | limit x lx ih =>
    have hnorm : Order.IsNormal (deriv (veblen 1)) := by
      rw [← hEq]; exact Ordinal.isNormal_veblen 2
    rw [isNormal_map_limit_aux hnorm lx]
    haveI : Countable (Set.Iio x) := countable_Iio_of_lt_omega_one hx
    exact Ordinal.iSup_lt_omega_one fun y : Set.Iio x => ih y.val y.2 (y.2.trans hx)

theorem veblen_two_omega_eq : veblen 2 Ω = Ω := by
  refine le_antisymm ?_ ((Ordinal.isNormal_veblen 2).strictMono.id_le Ω)
  haveI : Nonempty (Set.Iio Ω) := ⟨⟨0, omega_pos 1⟩⟩
  have hΩ : Ω = ⨆ y : Set.Iio Ω, y.val := by
    refine le_antisymm ?_ (Ordinal.iSup_le fun y => y.2.le)
    by_contra! h
    have h1 : (⨆ y : Set.Iio Ω, y.val) + 1 < Ω := omegaSucc h
    exact (Ordinal.le_iSup (fun y : Set.Iio Ω => y.val) ⟨_, h1⟩).not_gt (lt_add_one _)
  conv_lhs => rw [hΩ]
  rw [(Ordinal.isNormal_veblen 2).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun y : Set.Iio Ω => (veblen_two_lt_omega_one y.2).le

theorem band_iter_lt_veblen_two_omega_succ (m : ℕ) :
    band^[m + 1] Ω < veblen 2 (Ω + 1) := by
  have hΩlt : Ω < veblen 2 (Ω + 1) := by
    have h := (Ordinal.isNormal_veblen 2).strictMono (lt_add_one Ω)
    rwa [veblen_two_omega_eq] at h
  have hfix : veblen 1 (veblen 2 (Ω + 1)) = veblen 2 (Ω + 1) :=
    Ordinal.veblen_veblen_of_lt (show (1 : O) < 2 by norm_num) (Ω + 1)
  have hE : E (veblen 2 (Ω + 1)) := by
    have := veblen_one_add_E 1 1
    have hEq : (1 : O) + 1 = 2 := by norm_num
    rw [hEq] at this
    exact this
  induction m with
  | zero =>
    rw [Function.iterate_one, band, ← veblen_one_eq_epsilon]
    have hsum : Ω + Ω < veblen 2 (Ω + 1) := plus hE hΩlt hΩlt
    rw [← hfix]
    exact (Ordinal.isNormal_veblen 1).strictMono hsum
  | succ m ih =>
    rw [Function.iterate_succ_apply', band, ← veblen_one_eq_epsilon]
    have hsum : Ω + band^[m + 1] Ω < veblen 2 (Ω + 1) := plus hE hΩlt ih
    rw [← hfix]
    exact (Ordinal.isNormal_veblen 1).strictMono hsum

theorem veblen_two_omega_succ_eq_iSup_band :
    veblen 2 (Ω + 1) = ⨆ m : ℕ, band^[m + 1] Ω := by
  refine le_antisymm ?_ (Ordinal.iSup_le fun m => (band_iter_lt_veblen_two_omega_succ m).le)
  have h2 : (2 : O) = 1 + 1 := by norm_num
  have hEq : veblen 2 (Ω + 1) = nfp (veblen 1) (Ω + 1) := by
    calc veblen 2 (Ω + 1) = deriv (veblen 1) (Ω + 1) := by rw [h2, Ordinal.veblen_add_one]
      _ = deriv (veblen 1) (Order.succ Ω) := by rw [Order.succ_eq_add_one]
      _ = nfp (veblen 1) (deriv (veblen 1) Ω + 1) := by
            rw [Ordinal.deriv_succ, Order.succ_eq_add_one]
      _ = nfp (veblen 1) (veblen 2 Ω + 1) := by rw [h2, Ordinal.veblen_add_one]
      _ = nfp (veblen 1) (Ω + 1) := by rw [veblen_two_omega_eq]
  rw [hEq]
  apply Ordinal.nfp_le; intro n
  cases n with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    have hΩlt : Ω < band Ω := calc
      Ω = band 0 := bandZero.symm
      _ < band Ω := bandNormal.strictMono (omega_pos 1)
    have h1 : Ω + 1 < band Ω := plus (bandE Ω) hΩlt (big (bandE Ω))
    exact h1.le.trans (Ordinal.le_iSup (fun m : ℕ => band^[m + 1] Ω) 0)
  | succ n =>
    have hle : (veblen 1)^[n + 1] (Ω + 1) ≤ band^[n + 1] Ω := by
      induction n with
      | zero =>
        rw [Function.iterate_one, Function.iterate_one, veblen_one_eq_epsilon]
        exact bandNormal.monotone (one_lt_omega0.trans Ordinal.omega0_lt_omega_one).le
      | succ n ih =>
        rw [Function.iterate_succ_apply' (veblen 1) (n + 1),
            Function.iterate_succ_apply' band (n + 1), veblen_one_eq_epsilon]
        change ε_ ((veblen 1)^[n + 1] (Ω + 1)) ≤ ε_ (Ω + band^[n + 1] Ω)
        exact (show Order.IsNormal epsilon from Ordinal.isNormal_veblen 1).monotone
          (ih.trans le_add_self)
    exact hle.trans (Ordinal.le_iSup (fun m : ℕ => band^[m + 1] Ω) n)

private theorem projectRun2 {u v : D} {x : S} (h : Branch x u v) :
    ht (run u x) ≤ ht (run v x) := by
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => unfold run; rw [copy.eq_3, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => unfold run; rw [copy.eq_4]; exact ih

private theorem branch_wood_mu3_inner (x : S) :
    Branch x (wood (mu^[3] seed) .z .z) O15Gain2.inner := by
  have h1 : Branch x (wood (mu^[3] seed) .z .z) (wood (mu^[3] seed) x .z) :=
    branch_wood_zero_le (mu^[3] seed) x .z x
  have h2 : Branch x (wood (mu^[3] seed) x .z) (mu^[4] seed .z) := by
    change Branch x (wood (mu^[3] seed) x .z) (query (mu^[3] seed) .z .z)
    rw [query.eq_1]; exact .ask (.same _)
  have h3 : Branch x (mu^[4] seed .z) (bark mu .z seed .z) := by
    rw [bark.eq_1]; exact .lim (n := 2) (.same _)
  have h4 : Branch x (bark mu .z seed .z) (bark mu x seed .z) :=
    branch_bark_zero_le mu x seed .z x
  have h5 : Branch x (bark mu x seed .z) (nu mu seed .z) := by
    change Branch x (bark mu x seed .z) (queryB mu .z seed .z)
    rw [queryB.eq_1]; exact .ask (.same _)
  have h6 : Branch x (nu mu seed .z) O15Gain2.inner := by
    unfold O15Gain2.inner; exact .lim (n := 0) (.same _)
  exact chain h1 (chain h2 (chain h3 (chain h4 (chain h5 h6))))

private theorem run_inner_le_gain2 : ht (run O15Gain2.inner .z) ≤ BOCutSeries.gain 2 := by
  rw [O15Gain2.blockExact]
  exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

private theorem band_iter_mono : Monotone (fun m : ℕ => band^[m + 1] Ω) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [Function.iterate_succ_apply' band (m + 1) Ω]
  exact bandNormal.strictMono.id_le _

/-- Unconditional ZFC lower bound at `band^[m + 1] Ω` for every `m : ℕ`. -/
theorem gain2_ge_psi2_band_iter_omega (m : ℕ) :
    psi2 (band^[m + 1] Ω) 0 ≤ BOCutSeries.gain 2 := by
  -- Pick `n := m + 2`, so `2 ^ n ≥ 4` and `k := 2 ^ n - 2` satisfies `k + 1 = 2 ^ n - 1 ≥ m + 1`
  -- and `k + 2 = 2 ^ n`.
  let n : ℕ := m + 2
  have hpow : 2 ≤ 2 ^ n := by
    have : 1 ≤ n := by omega
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
  let k : ℕ := 2 ^ n - 2
  have hk_ge : m + 1 ≤ k + 1 := by
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hk_eq : k + 2 = 2 ^ n := by omega
  let u : D := (mu^[3] seed)^[k + 1] .z
  have hs : GoodStrong baseCopy goodBase_baseCopy.r_eq 0 (band^[k + 1] Ω) (one u) :=
    goodStrong_mu3_iter_band k baseCopy goodBase_baseCopy
  have hbase : Base2 0 (band^[k + 1] Ω) (one (run u)) := runRank2 hs
  have href : Reflect2 (ht (run (send u (.s .z)) .z)) (band^[k + 1] Ω) :=
    hbase.2 (zero_le.trans_lt (grows _ .z)) (O13Gain2.closed u .z .z 0)
  have hpsi : psi2 (band^[k + 1] Ω) 0 ≤ ht (run (send u (.s .z)) .z) :=
    least2 (zero_le.trans_lt (grows _ .z)) href
  have hbr1 : Branch .z (send u (.s .z)) ((mu^[3] seed)^[2 ^ n] .z) := by
    have hsend : send u (.s .z) = wood seed .z u := rfl
    rw [hsend, ← hk_eq, show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply']
    exact branch_wood_seed_mu_iter 2 u .z
  have hbr2 : Branch .z ((mu^[3] seed)^[2 ^ n] .z) (wood (mu^[3] seed) .z .z) := by
    rw [wood.eq_1]; exact .lim (n := n) (.same _)
  have hbr : Branch .z (send u (.s .z)) O15Gain2.inner :=
    chain hbr1 (chain hbr2 (branch_wood_mu3_inner .z))
  have hle_k : psi2 (band^[k + 1] Ω) 0 ≤ BOCutSeries.gain 2 :=
    hpsi.trans ((projectRun2 hbr).trans run_inner_le_gain2)
  have hmono : band^[m + 1] Ω ≤ band^[k + 1] Ω := by
    have := band_iter_mono (show m ≤ k by omega)
    exact this
  exact (psi2_mono hmono (omega_pos 1)).trans hle_k

/-- Unconditional ZFC lower bound at `band (band 1) = ε_(Ω + ε_(Ω + 1))`. -/
theorem gain2_ge_psi2_band_band_one :
    psi2 (band (band 1)) 0 ≤ BOCutSeries.gain 2 := by
  have hle : band (band 1) ≤ band^[2] Ω := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact bandNormal.monotone (bandNormal.monotone
      (one_lt_omega0.trans Ordinal.omega0_lt_omega_one).le)
  exact (psi2_mono hle (omega_pos 1)).trans (gain2_ge_psi2_band_iter_omega 1)

/-- Unconditional ZFC lower bound at the first zeta fixed point above `Ω`:
`psi2 (veblen 2 (Ω + 1)) 0 ≤ BOCutSeries.gain 2`. -/
theorem gain2_ge_psi2_veblen2_omega_succ :
    psi2 (veblen 2 (Ω + 1)) 0 ≤ BOCutSeries.gain 2 := by
  let f (m : ℕ) : O := psi2 (band^[m + 1] Ω) 0
  have hf_le (m : ℕ) : f m ≤ BOCutSeries.gain 2 := gain2_ge_psi2_band_iter_omega m
  have hmono : Monotone f := fun m n hmn =>
    psi2_mono (band_iter_mono hmn) (omega_pos 1)
  have spec (m : ℕ) := psi2Spec (band^[m + 1] Ω) (omega_pos 1)
  let a := ⨆ m : ℕ, f m
  have ha_le : a ≤ BOCutSeries.gain 2 := Ordinal.iSup_le hf_le
  have ha_pos : 0 < a := (spec 0).1.trans_le (Ordinal.le_iSup f 0)
  have he : E a := by
    refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
    rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun m => (spec m).2.2.e.le.trans (Ordinal.le_iSup f m)
  have href : Reflect2 a (veblen 2 (Ω + 1)) := by
    rw [Reflect2]; refine ⟨he, ?_⟩
    intro z hz dz y hy
    obtain ⟨k, hk⟩ := finiteSupport2 hmono dz
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hy
    rw [veblen_two_omega_succ_eq_iSup_band] at hz
    obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hz
    let N := max k (max m j)
    have hzj : z < band^[N + 1] Ω :=
      hj.trans_le (band_iter_mono ((le_max_right m j).trans (le_max_right k _)))
    obtain ⟨q, qy, qf, rq⟩ := (spec N).2.2.sub hzj
      (hk.up (hmono (le_max_left ..)))
      (hm.trans_le (hmono ((le_max_left m j).trans (le_max_right k _))))
    exact ⟨q, qy, qf.trans_le (Ordinal.le_iSup f N), rq⟩
  exact (least2 ha_pos href).trans ha_le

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

open Proofs.N61 in
/-- Strict separation chain unconditionally proved in ZFC:
`howardThreshold < r KPRoot = psi (band Ω) 0 < psi2 (band (ω ^ (Ω ^ ω))) 0
  < psi2 (band (band 1)) 0 < psi2 (band (band Ω)) 0
  < psi2 (veblen 2 (Ω + 1)) 0 ≤ BOCutSeries.gain 2`. -/
theorem gain2_veblen2_strict_chain :
    howardThreshold < r KPRoot ∧
    r KPRoot < psi2 (band (ω ^ (Ω ^ ω))) 0 ∧
    psi2 (band (ω ^ (Ω ^ ω))) 0 < psi2 (band (band 1)) 0 ∧
    psi2 (band (band 1)) 0 < psi2 (band (band Ω)) 0 ∧
    psi2 (band (band Ω)) 0 < psi2 (veblen 2 (Ω + 1)) 0 ∧
    psi2 (veblen 2 (Ω + 1)) 0 ≤ BOCutSeries.gain 2 := by
  have h1Ω : (1 : O) < Ω := one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  have hωΩ : ω ^ Ω = Ω := bandZero ▸ bandE 0
  have hΩ_lt_tower : Ω < ω ^ (Ω ^ ω) := by
    have h1 : Ω < Ω ^ ω := by
      simpa [opow_one] using (isNormal_opow h1Ω).strictMono one_lt_omega0
    exact h1.trans_le (right_le_opow _ one_lt_omega0)
  have htower_lt_band1 : ω ^ (Ω ^ ω) < band 1 := by
    have hΩlt1 : Ω < band 1 := bandZero ▸ bandNormal.strictMono zero_lt_one
    have hΩ1 : Ω + 1 < band 1 := plus (bandE 1) hΩlt1 (big (bandE 1))
    have hΩω : Ω ^ ω < band 1 := by
      have hmul : Ω * ω = ω ^ (Ω + 1) := calc
        Ω * ω = ω ^ Ω * ω ^ (1 : O) := by rw [hωΩ, opow_one]
        _ = ω ^ (Ω + 1) := (Ordinal.opow_add ..).symm
      calc Ω ^ ω = (ω ^ Ω) ^ ω := by rw [hωΩ]
        _ = ω ^ (Ω * ω) := (Ordinal.opow_mul ..).symm
        _ = ω ^ (ω ^ (Ω + 1)) := by rw [hmul]
        _ < band 1 := pow (bandE 1) (pow (bandE 1) hΩ1)
    exact pow (bandE 1) hΩω
  have hband1_lt_bandΩ : band 1 < band Ω := bandNormal.strictMono h1Ω
  have hband2_lt_zeta : band (band Ω) < veblen 2 (Ω + 1) := by
    simpa [Function.iterate_succ_apply', Function.iterate_one] using
      band_iter_lt_veblen_two_omega_succ 1
  have hhoward : howardThreshold < r KPRoot := by
    rw [← O14Gain2.howard, O14Gain2.rootExact]
    have d := psiSpec (band Ω) (omega_pos 1)
    have hc : Hull (psi (band Ω) 0) (band 1) := .new (big d.2.2.e)
    obtain ⟨b, xb, ba, rb⟩ := d.2.2.sub hband1_lt_bandΩ hc d.1
    exact (least xb rb).trans_lt ba
  refine ⟨hhoward, ?_, ?_, ?_, ?_, gain2_ge_psi2_veblen2_omega_succ⟩
  · rw [O14Gain2.rootExact]
    exact psi_lt_psi2_of_gt_bandOmega (bandNormal.strictMono hΩ_lt_tower)
  · have d := psi2Spec (band (band 1)) (omega_pos 1)
    exact psi2_strictMono_of_hull (omega_pos 1) (bandNormal.strictMono htower_lt_band1)
      (Hull2.band d.1 (.exp (hull2_omega_pow_omega0 d.2.2.e)))
  · have d := psi2Spec (band (band Ω)) (omega_pos 1)
    exact psi2_strictMono_of_hull (omega_pos 1) (bandNormal.strictMono hband1_lt_bandΩ)
      (Hull2.band d.1 (Hull2.band d.1 (.old (big d.2.2.e))))
  · have d := psi2Spec (veblen 2 (Ω + 1)) (omega_pos 1)
    exact psi2_strictMono_of_hull (omega_pos 1) hband2_lt_zeta
      (Hull2.band d.1 (Hull2.band d.1 .top))

end Lower2

#print axioms psi2Spec
#print axioms psi_lt_psi2_of_gt_bandOmega
#print axioms noPrice_lt_psi2
#print axioms goodBase_qBaseOf
#print axioms goodStrong_mu3_iter_band
#print axioms veblen_two_omega_eq
#print axioms veblen_two_omega_succ_eq_iSup_band
#print axioms gain2_ge_psi2_band_band_one
#print axioms gain2_ge_psi2_band_iter_omega
#print axioms gain2_ge_psi2_veblen2_omega_succ
#print axioms gain2_veblen2_strict_chain

end LogicUnity.CrossRepo.Gain2QueryVeblen

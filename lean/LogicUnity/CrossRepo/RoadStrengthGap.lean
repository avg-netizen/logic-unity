import LogicUnity.CrossRepo.RoadStrength
import LogicUnity.CrossRepo.RoadWalls3LawGap
import LogicUnity.CrossRepo.RoadPatMatGap

/-!
# How many values lie between two consecutive matrix values: one gap measured

`gA 3 = (0,0,0)(1,1,0)(1,0,0)`. `w i` is the value number `i` of the patterns of order 3.

* `triple_lower`, `triple_exists`: the least `z` with `x < y < z`, `x ≤₂ y`, `x ≤₁ z` is the value number `ε_ω = φ₁(ω)`.
* **`val_gA`**: so the value of `gA 3` is `w ε_ω + 1`; its expansions `gA 3 [n]` have values at most `w (ε₀·(n+1)) + 1`
  (`val_expand_gA`).
* `num_gA`, `num_seed`: the value of `gA 3` has number `ε_ω + 1`, that of (0,0,0)(1,1,1) number `κ₂ + 1`; the second is the
  first case of the criterion `answer_eq_iff` (`first_case`).
* **`gap_exact`**: no standard matrix with three rows has a value `w j` with `ε₀·ω ≤ j ≤ ε_ω`. So between a matrix and the
  supremum of its expansions there can be `ε_ω` many values, while the matrices themselves are consecutive.
-/

namespace LogicUnity.CrossRepo.RoadStrength

open OriginalProblems.Patterns Ordinal Proofs.N27 PatMat
open Proofs.N61 hiding push
open RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence RoadWalls3EpsLaw DotWalls3EpsilonRoof
open RoadWalls3Levels RoadWalls3Values RoadWalls3Law
open DotWalls3Transfinite (lhB_one_exact lhB_succ_exact lhB_mul_nat_stage)
open RnCarlsonRecurrence (exists_add_opow_last)
open scoped Ordinal

local notation "R₃" => canon (· ≤ 3) false
local notation "C" => coreBoundN 3
local notation "w" => lhB R₃ C
local notation "k" => kappaB R₃ C

/-- `ε_a`. -/
noncomputable abbrev ep (a : Ordinal.{0}) : Ordinal.{0} := veblen 1 a

theorem ep_eps (a : Ordinal.{0}) : ω ^ ep a = ep a := by simp

theorem omega_lt_eps {i : Ordinal.{0}} (e : ω ^ i = i) : ω < i := by
  have m := (opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (eps_limit e).bot_lt)).trans e.le
  rw [opow_one] at m
  have m' := (opow_lt_opow_iff_right one_lt_omega0).2 (one_lt_omega0.trans_le m)
  rwa [opow_one, e] at m'

theorem ep_lt : ep ω < canonicalAnswer 3 := by
  refine lt_trans ?_ gamma_below
  have h := veblen_gamma_zero (0 : Ordinal.{0})
  have g : ω < Γ₀ := omega_lt_eps RnGammaZero.omega0_opow_gamma0
  conv_rhs => rw [← h]
  exact veblen_lt_veblen_iff.2 (.inr (.inl ⟨one_lt_omega0.trans g, by rwa [h]⟩))

theorem lastE_nat (m : ℕ) : lastE (m : Ordinal.{0}) = 0 := by
  rcases m with _ | m
  · simpa using lastE_zero
  · have := lastE_add (m : Ordinal.{0}) 0
    rwa [opow_zero, ← Nat.cast_one, ← Nat.cast_add] at this

theorem lastE_omega : lastE (ω : Ordinal.{0}) = 1 := by simpa using lastE_add 0 1

theorem addC : RnCarlsonRecurrence.AddIndecomp C := coreBoundN_add_indecomp (by decide)

theorem w_zero : w 0 = 0 := lhB_zero h3 (by decide : 1 ≤ 3) addC.1

theorem w_one : w 1 = 1 := lhB_one_exact h3 (by decide : 1 ≤ 3) addC.1 (ix (one_lt_omega0.trans
  ((omega_lt_eps (ep_eps ω)).trans ep_lt)))

/-- The law for `ε_a`, `a ≤ ω`. -/
theorem w_ep {a : Ordinal.{0}} (ha : a ≤ ω) : w (ep a) = k (ep a) * ω + k (ep a) + w (lastE a) := by
  have l : ep a ≤ ep ω := veblen_le_veblen_iff_right.2 ha
  have o : (1 : Ordinal.{0}) < ep a := by
    have := eps_limit (ep_eps a)
    simpa using this.add_one_lt this.bot_lt
  have h : a < ep a := ha.trans_lt (omega_lt_eps (ep_eps a))
  have := law_phi (ζ := 1) zero_lt_one o h (l.trans_lt ep_lt)
  have e1 : lastE (1 : Ordinal.{0}) = 0 := by simpa using lastE_nat 1
  rwa [opow_one, mul_one, e1, w_zero, add_zero] at this

/-- **Lower bound.** -/
theorem triple_lower (z : Ordinal.{0}) : ∀ x y, x < y → y < z → R₃ 2 x y → R₃ 1 x z → w (ep ω) ≤ z := by
  induction z using WellFoundedLT.induction with
  | ind z ihz =>
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ihx =>
  intro y xy yz r2 r1
  by_contra con
  have zE := not_le.1 con
  have ex : ∃ i, i ≤ ep ω ∧ z ≤ w i := ⟨_, le_rfl, zE.le⟩
  obtain ⟨⟨iE, zi⟩, first⟩ : (sInf {i | i ≤ ep ω ∧ z ≤ w i} ≤ ep ω ∧ z ≤ w (sInf {i | i ≤ ep ω ∧ z ≤ w i})) ∧
      ∀ j < sInf {i | i ≤ ep ω ∧ z ≤ w i}, ¬ (j ≤ ep ω ∧ z ≤ w j) := ⟨csInf_mem ex, fun j hj h => notMem_of_lt_csInf' hj h⟩
  generalize sInf {i | i ≤ ep ω ∧ z ≤ w i} = i at iE zi first
  have hi := iE.trans_lt ep_lt
  have sp := kappaB_spec h3 (by decide) (ix hi)
  have L1 := rowsN_laws1 (n := 3) h3 (by decide)
  have low : ∀ j < i, w j < x := fun j ji => by
    have a : w j < z := lt_of_not_ge fun h => first j ji ⟨ji.le.trans iE, h⟩
    by_contra h
    exact lhB_wall (ix (ji.trans hi)) _ (not_lt.1 h) _ a r1
  have i0 : 0 < i := by
    by_contra h
    rw [le_antisymm (not_lt.1 h) zero_le, w_zero] at zi
    exact (zero_le.trans_lt yz).not_ge zi
  -- shift down
  have down : ∀ P a b c, x = P + a → y = P + b → z = P + c → (c < z ∨ a < x) →
      (R₃ 2 (P + a) (P + b) → R₃ 2 a b) → (R₃ 1 (P + a) (P + c) → R₃ 1 a c) → False := by
    intro P a b c ea eb ec lt s2 s1
    have ab : a < b := (add_lt_add_iff_left P).1 (ea ▸ eb ▸ xy)
    have bc : b < c := (add_lt_add_iff_left P).1 (eb ▸ ec ▸ yz)
    have cz : c ≤ z := ec ▸ le_add_self
    have g2 := s2 (ea ▸ eb ▸ r2)
    have g1 := s1 (ea ▸ ec ▸ r1)
    rcases cz.lt_or_eq with l | rfl
    · exact con ((ihz c l a b ab bc g2 g1).trans cz)
    · exact con (ihx a (lt.resolve_left (lt_irrefl _)) b ab bc g2 g1)
  have kx : k i ≤ x := by
    by_contra h
    exact sp.1 x (not_le.1 h) (L1.between r1 (not_le.1 h).le (by
      by_contra h'
      -- `z < k i`: then a wall lies in between
      have hz := not_le.1 h'
      obtain ⟨c, b, e, _⟩ := exists_add_opow_last i i0
      rcases eq_zero_or_pos b with rfl | b0
      · rw [opow_zero] at e
        have ci : c < i := e ▸ lt_add_one c
        have hc := low c ci
        have ws : w i = w c + 1 := by rw [e]; exact lhB_succ_exact h3 (by decide) addC (e ▸ ix hi)
        rw [ws] at zi
        exact ((Order.lt_add_one_iff.1 ((xy.trans yz).trans_le zi)).trans_lt hc).false
      · have li : Order.IsSuccLimit i := e ▸ isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 b0.ne')
        obtain ⟨j, ji, hj⟩ := w_sup hi li hz
        exact (hj.trans (low j ji)).not_gt (xy.trans yz)))
  have kx' : k i < x := lt_of_le_of_ne kx fun e =>
    Walls3LaneMin1Source.not_min1_of_rowTwo h3 (by decide) xy r2 (e ▸ sp.1)
  have sub : ∀ {P s : Ordinal.{0}}, P ≤ s → s = P + (s - P) := fun h => (Ordinal.add_sub_cancel_of_le h).symm
  -- above `k i`, below `k i · ω`
  have near : ∀ a, x = k i + a → a < x → False := fun a ea l => by
    have a0 : 0 < a := by rw [ea] at kx'; simpa using kx'
    have ky := (kx.trans xy.le); have kz := ky.trans yz.le
    refine down (k i) a _ _ ea (sub ky) (sub kz) (.inr l) (fun r => ?_) fun r => ?_
    · refine (min1_shiftN_iff h3 (by decide) sp.1 a0 ((add_le_add_iff_left (k i)).1 ?_) (by decide) (by decide)).1 r
      rw [← ea, ← sub ky]; exact xy.le
    · refine (min1_shiftN_iff h3 (by decide) sp.1 a0 ((add_le_add_iff_left (k i)).1 ?_) (by decide) (by decide)).1 r
      rw [← ea, ← sub kz]; exact (xy.trans yz).le
  by_cases e : ω ^ i = i
  swap
  · obtain ⟨c, b, eb, _⟩ := exists_add_opow_last i i0
    have bi : b < i := by
      have h1 : ω ^ b ≤ i := eb ▸ le_add_self
      rcases ((right_le_opow b one_lt_omega0).trans h1).lt_or_eq with l | rfl
      · exact l
      · exact absurd (le_antisymm h1 (right_le_opow _ one_lt_omega0)) e
    have s := sum_law (c := c) (b := b) (eb ▸ hi)
    rw [← eb] at s
    refine near _ (sub kx) (lt_of_le_of_lt ?_ kx')
    rw [s] at zi
    refine le_trans ?_ (wk bi hi).le
    exact Ordinal.sub_le.2 ((xy.trans yz).le.trans zi)
  -- `i = ε_a`
  have K := ctx hi e
  obtain ⟨a, rfl⟩ := (lev_range zero_lt_one i).1 (fun ξ h => by rw [Order.lt_one_iff_nonpos.1 h |> (le_antisymm · zero_le)]; simpa using e)
  have aω : a ≤ ω := veblen_le_veblen_iff_right.1 iE
  have o1 : (1 : Ordinal.{0}) < ep a := by simpa using (eps_limit e).add_one_lt (eps_limit e).bot_lt
  have V : Lev 1 (ep a) := (lev_range zero_lt_one _).2 ⟨a, rfl⟩
  obtain ⟨_, G⟩ := supply 1 zero_lt_one _ hi o1 V
  have we := w_ep aω
  have Kp := K.base.pos
  rw [opow_one] at G
  rcases lt_or_ge x (k (ep a) * ω) with l | l
  · refine near _ (sub kx) (lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun h => ?_)
    have h' : k (ep a) + x = x := by conv_lhs => rw [← h]
                                     exact (sub kx).symm
    exact l.not_ge (add_eq_right_iff_mul_omega0_le.1 h')
  obtain ⟨x', rfl⟩ := exists_add_of_le l
  obtain ⟨y', rfl⟩ := exists_add_of_le (l.trans xy.le)
  obtain ⟨z', rfl⟩ := exists_add_of_le ((l.trans xy.le).trans yz.le)
  set Q := k (ep a) * ω with hQ
  have xy' := (add_lt_add_iff_left Q).1 xy
  have yz' := (add_lt_add_iff_left Q).1 yz
  have zi' : z' ≤ k (ep a) + w (lastE a) := by rw [we, add_assoc] at zi; exact (add_le_add_iff_left Q).1 zi
  have wl : w (lastE a) < k (ep a) := K.wL _ ((lastE_le a).trans_lt (aω.trans_lt (omega_lt_eps e)))
  have small : ∀ t, t ≤ w (lastE a) → t < Q + (k (ep a) + t) := fun t h =>
    (h.trans_lt wl).trans_le ((by simpa using mul_le_mul_right (one_lt_omega0.le) (k (ep a)) : k (ep a) ≤ Q).trans le_self_add)
  rcases lt_or_ge x' (k (ep a)) with s | s
  · rcases eq_zero_or_pos x' with rfl | x0
    · -- `x = Q`, so `y = Q + k` and `z` lies above
      rw [add_zero] at r2 r1
      have t := targets (ζ := 1) (y := Q + y') zero_lt_one hi o1 V
      rw [opow_one] at t
      obtain ⟨ξ, ξ0, ξ1, eq⟩ := (t (by rw [add_zero] at xy; exact xy)).1 r2
      obtain rfl := le_antisymm ξ1 (Order.one_le_iff_pos.2 ξ0)
      rw [mul_one, add_left_cancel_iff] at eq
      subst eq
      have la : 0 < w (lastE a) := by
        by_contra h
        rw [le_antisymm (not_lt.1 h) zero_le, add_zero] at zi'
        exact yz'.not_ge zi'
      rcases aω.lt_or_eq with h | rfl
      · obtain ⟨m, rfl⟩ := lt_omega0.1 h
        rw [lastE_nat, w_zero] at la; exact lt_irrefl _ la
      · refine con ?_
        rw [we, lastE_omega, w_one, add_assoc, add_le_add_iff_left]
        exact Order.add_one_le_of_lt yz'
    · -- below the first target
      have zk : z' < k (ep a) := by
        by_contra h
        refine (G 0).cut 1 le_rfl (Q + x') (lt_add_of_pos_right _ x0) ?_ (Q + z') ?_ r1
        · rw [mul_one]; exact (add_lt_add_iff_left _).2 s
        · rw [mul_one]; exact (add_le_add_iff_left _).2 (not_lt.1 h)
      have sh := fun b (hb : b < k (ep a)) (l : x' ≤ b) j j1 jn => (G 0).shift 0 x' b (.inl ⟨zero_lt_one, hb⟩) x0 l j j1 jn
      simp only [mul_zero, add_zero] at sh
      exact down Q x' y' z' rfl rfl rfl (.inr (s.trans_le ((by simpa using mul_le_mul_right (one_lt_omega0.le) (k (ep a)) : k (ep a) ≤ Q).trans le_self_add)))
        (sh _ (yz'.trans zk) xy'.le 2 (by decide) (by decide)).1 (sh _ zk (xy'.trans yz').le 1 le_rfl (by decide)).1
  · obtain ⟨a', rfl⟩ := exists_add_of_le s
    obtain ⟨b', rfl⟩ := exists_add_of_le (s.trans xy'.le)
    obtain ⟨c', rfl⟩ := exists_add_of_le ((s.trans xy'.le).trans yz'.le)
    have ab := (add_lt_add_iff_left _).1 xy'
    have bc := (add_lt_add_iff_left _).1 yz'
    have c1 := (add_le_add_iff_left _).1 zi'
    rw [← add_assoc] at r1 r2
    rw [← add_assoc] at r1 r2
    rcases eq_zero_or_pos a' with rfl | a0
    · have := (G (b' + 1)).dead2 1 b' zero_lt_one (.inr ⟨rfl, lt_add_one _⟩) ab
      rw [mul_one] at this
      exact this (by simpa using r2)
    · have sh := fun b (l : a' ≤ b) j j1 jn => (G (b + 1)).shift 1 a' b (.inr ⟨rfl, lt_add_one _⟩) a0 l j j1 jn
      simp only [mul_one] at sh
      exact down (Q + k (ep a)) a' b' c' (add_assoc _ _ _).symm (add_assoc _ _ _).symm (add_assoc _ _ _).symm (.inl (small c' c1))
        (sh _ ab.le 2 (by decide) (by decide)).1 (sh _ (ab.trans bc).le 1 le_rfl (by decide)).1

/-- **The pattern occurs with this top.** -/
theorem triple_exists : ∃ x y, x < y ∧ y < w (ep ω) ∧ R₃ 2 x y ∧ R₃ 1 x (w (ep ω)) := by
  have e := ep_eps ω
  have K := ctx ep_lt e
  have V : Lev 1 (ep ω) := (lev_range zero_lt_one _).2 ⟨ω, rfl⟩
  have o1 : (1 : Ordinal.{0}) < ep ω := by simpa using (eps_limit e).add_one_lt (eps_limit e).bot_lt
  have U := supply 1 zero_lt_one
  obtain ⟨_, G⟩ := U _ ep_lt o1 V
  have t := (G 0).tgt 1 zero_lt_one le_rfl
  have D := (depth_exact (ζ := 1) zero_lt_one ω).1
  have r := tail_reach zero_lt_one U _ (lastE_omega ▸ o1) ep_lt o1 D
  have e1 : lastE (1 : Ordinal.{0}) = 0 := by simpa using lastE_nat 1
  have ec : cap 1 (ep ω) + w (lastE ω) = w (ep ω) := by
    rw [w_ep le_rfl, cap, wid, e1, w_zero, add_zero, mul_one, opow_one]
  rw [ec] at r
  rw [mul_one] at t
  refine ⟨_, _, lt_add_of_pos_right _ K.base.pos, ?_, t, r⟩
  rw [w_ep le_rfl, opow_one, lastE_omega, w_one]; exact lt_add_one _

/-! ### The values of the matrices -/

theorem rows_agree {j : ℕ} (hj : j ≤ 3) {x y : Ordinal.{0}} (hy : y ≤ C) : Rw j x y ↔ R₃ j x y :=
  (all_row_coreAgreement_N hRw (by decide : 1 ≤ 3) (fun _ _ _ => trivial) y hy j hj x).1

theorem val_lt_core (M : Mx 3) : val M < C := canonicalValue_lt_coreBoundN (pattern_code M)

theorem anc_gA : ∀ r < 4, ∀ j < 3, ∀ i < 3, 1 ≤ r → Anc (ent (gA 3)) r i j → i = 0 ∧ (j = 1 ∧ r ≤ 2 ∨ j = 2 ∧ r = 1) := by
  intro r hr j hj i hi r1 h
  have a := h.lt
  have b := h.entry (m := r - 1) (by omega)
  rw [entA _ _ (by omega), entA _ _ (by omega)] at b
  have c : i = 1 → j = 2 → False := fun h1 h2 => by
    subst h1 h2
    have := h.entry (m := 0) (by omega)
    rw [entA _ _ (by omega), entA _ _ (by omega)] at this
    simp at this
  split_ifs at b <;> omega

/-- **The value of (0,0,0)(1,1,0)(1,0,0).** -/
theorem val_gA : val (gA 3) = w (ep ω) + 1 := by
  apply le_antisymm
  · obtain ⟨x, y, xy, yz, r2, r1⟩ := triple_exists
    have zC : w (ep ω) < C := lhB_lt_B (ix ep_lt)
    refine val_le _ (f := fun i => if i = 0 then x else if i = 1 then y else w (ep ω)) ⟨fun i j ij hj => ?_, fun r h1 h2 i j hj h => ?_⟩
      fun i hi => ?_
    · have hj : j < 3 := hj
      have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using xy
      · simpa using xy.trans yz
      · simpa using yz
    · have hj : j < 3 := hj
      obtain ⟨rfl, ⟨rfl, h'⟩ | ⟨rfl, rfl⟩⟩ := anc_gA r (by omega) j hj i (h.lt.trans hj) h1 h
      · have : Rw 2 x y := (rows_agree (by decide) (yz.trans zC).le).2 r2
        simpa using presented_row_down hRw trivial trivial h' this
      · simpa using (rows_agree (by decide) zC.le).2 r1
    · refine Order.lt_add_one_iff.2 ?_
      split_ifs
      · exact (xy.trans yz).le
      · exact yz.le
      · exact le_rfl
  · obtain ⟨f, ⟨h1, h2⟩, h3⟩ := exists_cov (gA 3)
    have l : (gA 3).length = 3 := rfl
    rw [l] at h1 h2 h3
    have vc := val_lt_core (gA 3)
    refine Order.add_one_le_of_lt ((triple_lower (f 2) (f 0) (f 1) (h1 0 1 (by omega) (by omega)) (h1 1 2 (by omega) (by omega)) ?_ ?_).trans_lt
      (h3 2 (by omega)))
    · exact (rows_agree (by decide) ((h3 1 (by omega)).trans vc).le).1 (h2 2 (by omega) (by omega) 0 1 (by omega) (by decide))
    · exact (rows_agree (by decide) ((h3 2 (by omega)).trans vc).le).1 (h2 1 (by omega) (by omega) 0 2 (by omega) (by decide))

theorem mul_lt {n : ℕ} : ep 0 * n < ep ω := by
  have l : ep 0 < ep ω := veblen_lt_veblen_iff_right.2 omega0_pos
  exact eps_mul (ep_eps ω) l ((natCast_lt_omega0 n).trans (omega_lt_eps (ep_eps ω)))

/-- **The expansions of this matrix:** `n + 1` blocks (0,0,0)(1,1,0) lie below the value number `ε₀·(n+1)`. -/
theorem val_expand_gA (n : ℕ) : val (expand (gA 3) n) ≤ w (ep 0 * (n + 1 : ℕ)) + 1 := by
  have e := ep_eps 0
  have h0 : ep 0 < canonicalAnswer 3 := (veblen_lt_veblen_iff_right.2 omega0_pos).trans ep_lt
  have K := ctx h0 e
  have V : Lev 1 (ep 0) := (lev_range zero_lt_one _).2 ⟨0, rfl⟩
  obtain ⟨_, G⟩ := supply 1 zero_lt_one _ h0 (one_lt_omega0.trans (omega_lt_eps e)) V
  have t := (G 0).tgt 1 zero_lt_one le_rfl
  have we : w (ep 0) = k (ep 0) * ω + k (ep 0) := by rw [w_ep zero_le, lastE_zero, w_zero, add_zero]
  rw [mul_one, opow_one, ← we] at t
  have lt : k (ep 0) * ω < w (ep 0) := by rw [we]; exact lt_add_of_pos_right _ K.base.pos
  have m := fun q : ℕ => (lhB_mul_nat_stage (B := C) h3 (by decide) addC (ix h0) q).2
  have wq := fun q : ℕ => lhB_wall (ix ((mul_lt (n := q)).trans ep_lt))
  have s := fun q : ℕ => mul_succ_right (w (ep 0)) q
  have mono : ∀ q q' : ℕ, q ≤ q' → w (ep 0) * q ≤ w (ep 0) * q' := fun q q' h => mul_le_mul_right (by exact_mod_cast h) _
  have cC : w (ep 0 * (n + 1 : ℕ)) < C := lhB_lt_B (ix (mul_lt.trans ep_lt))
  rw [m] at cC ⊢
  let f : ℕ → Ordinal.{0} := fun p => w (ep 0) * (p / 2 : ℕ) + if p % 2 = 0 then k (ep 0) * ω else w (ep 0)
  have top : ∀ p < 2 * (n + 1), f p ≤ w (ep 0) * (n + 1 : ℕ) := fun p hp => by
    refine le_trans ?_ (mono (p / 2 + 1) (n + 1) (by omega))
    rw [s]; refine (add_le_add_iff_left _).2 ?_
    split_ifs
    · exact lt.le
    · exact le_rfl
  have step : ∀ p, f p < f (p + 1) := fun p => by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 : (p + 1) % 2 ≠ 0 := by omega
      have h2 : (p + 1) / 2 = p / 2 := by omega
      simp only [f, h, h1, h2, if_true, if_false]; exact (add_lt_add_iff_left _).2 lt
    · have h1 : (p + 1) % 2 = 0 := by omega
      have h2 : (p + 1) / 2 = p / 2 + 1 := by omega
      have h3 : p % 2 ≠ 0 := by omega
      simp only [f, h1, h2, h3, if_true, if_false]; rw [← s]
      exact lt_add_of_pos_right _ (mul_pos K.base.pos omega0_pos)
  have cov : CovF Rw 3 alt (2 * (n + 1)) f := by
    refine ⟨fun i j ij _ => strictMono_nat_of_lt_succ step ij, fun r h1 h2 i j hj h => ?_⟩
    obtain ⟨r2, he, rfl⟩ := alt_anc h1 h
    have h3' : (i + 1) % 2 ≠ 0 := by omega
    have h4 : (i + 1) / 2 = i / 2 := by omega
    refine presented_row_down hRw trivial trivial r2 ((rows_agree (by decide) ((top _ hj).trans cC.le)).2 ?_)
    simp only [f, he, h3', h4, if_true, if_false]
    have W := wq (i / 2)
    rw [m] at W
    exact (hardWall_shiftN h3 (by decide) W lt.le (by decide) (by decide)).2 t
  refine val_le _ (f := f) ?_ fun i hi => ?_
  · rw [expand_gA_length (by decide)]
    exact cov.congr fun p hp m hm => (expand_gA_ent (by decide) n hp hm).symm
  · rw [expand_gA_length (by decide)] at hi
    exact Order.lt_add_one_iff.2 (top i hi)

/-- **The gap.** No standard matrix with three rows has one of the values number `ε₀·ω, …, ε_ω`: every standard matrix below
(0,0,0)(1,1,0)(1,0,0) has a value below number `ε₀·ω`, all others have at least the value number `ε_ω + 1`. -/
theorem gap_exact {M : Mx 3} (hM : Std 3 M) :
    (Lt M (gA 3) ∧ val M < w (ep 0 * ω)) ∨ (¬ Lt M (gA 3) ∧ w (ep ω) < val M) := by
  have lt : w (ep ω) < val (gA 3) := by rw [val_gA]; exact lt_add_one _
  rcases std_total hM std_gA_three with h | rfl | h
  · refine .inl ⟨h, ?_⟩
    obtain ⟨B, h1, -, n, rfl⟩ := Relation.TransGen.tail'_iff.1 h
    have a : val M ≤ val (expand (gA 3) n) := by
      rcases le_iff.1 h1 with rfl | h1
      · exact le_rfl
      · exact (val_lt h1).le
    have l0 : ep 0 * ω < ep ω := eps_mul (ep_eps ω) (veblen_lt_veblen_iff_right.2 omega0_pos) (omega_lt_eps (ep_eps ω))
    have h0 : 0 < ep 0 := (eps_limit (ep_eps 0)).bot_lt
    have hl := l0.trans ep_lt
    have c : ∀ q : ℕ, ep 0 * q < ep 0 * ω := fun q => (mul_lt_mul_iff_right₀ h0).2 (natCast_lt_omega0 q)
    refine (a.trans (val_expand_gA n)).trans_lt ((Order.add_one_le_of_lt (w_mono ?_ ((c (n + 2)).trans hl))).trans_lt (w_mono (c (n + 2)) hl))
    exact (mul_lt_mul_iff_right₀ h0).2 (by exact_mod_cast Nat.lt_succ_self _)
  · exact .inr ⟨fun h => (val_lt h).false, lt⟩
  · exact .inr ⟨fun h' => ((val_lt h).trans (val_lt h')).false, lt.trans (val_lt h)⟩

/-- In the enumeration of the values: the numbers from `ε₀·ω` to `ε_ω` are not values of standard matrices. -/
theorem gap_numbers {j : Ordinal.{0}} (h : ep 0 * ω ≤ j) (h' : j ≤ ep ω) : w j ∈ canonicalRange 3 ∧ ∀ M, Std 3 M → val M ≠ w j := by
  have hj := h'.trans_lt ep_lt
  refine ⟨(hardWall_iff_three h3).1 (lhB_wall (ix hj)), fun M hM e => ?_⟩
  rcases gap_exact hM with ⟨_, l⟩ | ⟨_, l⟩ <;> rw [e] at l
  · rcases h.lt_or_eq with a | rfl
    · exact (w_mono a hj).not_gt l
    · exact l.false
  · rcases h'.lt_or_eq with a | rfl
    · exact (w_mono a ep_lt).not_gt l
    · exact l.false

/-! ### The numbers -/

/-- The number of the value `w j` is `j`. -/
theorem num_w {j : Ordinal.{0}} (hj : j < canonicalAnswer 3) {v : canonicalRange 3} (h : (v : Ordinal.{0}) = w j) : num v = j := by
  have e : v = (canonicalAnswer_iso 3).symm ⟨j, hj⟩ := Subtype.ext (by rw [h, w_eq hj]; simp only [lhValN, hj, dite_true])
  rw [e, num, OrderIso.apply_symm_apply]

theorem succ_lt {j : Ordinal.{0}} (hj : j < canonicalAnswer 3) : j + 1 < canonicalAnswer 3 :=
  (eps_limit answer_three_epsilon).add_one_lt hj

/-- The value of (0,0,0)(1,1,0)(1,0,0) has number `ε_ω + 1`. -/
theorem num_gA : num ⟨val (gA 3), val_mem _⟩ = ep ω + 1 :=
  num_w (succ_lt ep_lt) (val_gA.trans (lhB_succ_exact h3 (by decide) addC (ix (succ_lt ep_lt))).symm)

/-- **The first case of the criterion `answer_eq_iff` for order 3:** the value of (0,0,0)(1,1,1) has number `κ₂ + 1`. -/
theorem num_seed : num ⟨val (chain 3 1), val_mem _⟩ = canonicalAnswer 2 + 1 := by
  obtain ⟨T, a, F, aT, r, h2, eT⟩ := first_target
  refine num_w (succ_lt h2) (Eq.trans ?_ (lhB_succ_exact h3 (by decide) addC (ix (succ_lt h2))).symm)
  have TC : w (canonicalAnswer 2) < C := lhB_lt_B (ix h2)
  rw [eT] at TC ⊢
  have l : (chain 3 1).length = 2 := rfl
  change val (chain 3 1) = T + 1
  apply le_antisymm
  · refine val_le _ (f := fun i => if i = 0 then a else T) ⟨fun i j ij hj => ?_, fun s h1 h2 i j hj h => ?_⟩ fun i hi => ?_
    · rw [l] at hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simpa using aT
    · rw [l] at hj
      have := h.lt
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simpa using presented_row_down hRw trivial trivial h2 ((rows_agree le_rfl TC.le).2 r)
    · refine Order.lt_add_one_iff.2 ?_
      split_ifs
      · exact aT.le
      · exact le_rfl
  · obtain ⟨f, ⟨h1, h2⟩, h3⟩ := exists_cov (chain 3 1)
    rw [l] at h1 h2 h3
    have lt := h1 0 1 (by omega) (by omega)
    have r3 := (rows_agree le_rfl ((h3 1 (by omega)).trans (val_lt_core _)).le).1 (h2 3 (by omega) le_rfl 0 1 (by omega) (by decide))
    exact Order.add_one_le_of_lt ((F _ _ lt r3).trans_lt (h3 1 (by omega)))

/-- So `κ₃ = τ₃` needs `κ₂ < τ₃` first, for `τ_N` the type of the standard matrices with `N` rows. -/
theorem first_case (h : canonicalAnswer 3 = type (StdLt 3)) : canonicalAnswer 2 + 1 < type (StdLt 3) :=
  num_seed ▸ (answer_eq_iff 3).1 h 1

#print axioms num_gA
#print axioms num_seed
#print axioms first_case
#print axioms gap_exact
#print axioms gap_numbers
#print axioms triple_lower
#print axioms val_gA

end LogicUnity.CrossRepo.RoadStrength

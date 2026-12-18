import LogicUnity.CrossRepo.RelativeKappaWallRecurrence
import LogicUnity.CrossRepo.DotWilkenHeightRelativeComponents

/-!
# The relative rows below the next epsilon number (A = C, link 3, relative part)

For an additively indecomposable `ρ` let `l` be the least epsilon number above `ρ`
(`NextEps ρ l`). Using the relative κ / wall recurrences of link 2
(`RelativeKappaWallRecurrence`, Carlson Part I, Cor. 7.3 relative to `ρ`):

* `belowRelEps_of_lt_nextEps`: every `i < l` is below the first fixed point of
  `η ↦ ρ * ω^η`, so link 2's `master_below_relEps` applies to it.
* `short_below_nextEps`: every relative component with index `i < l` is short:
  its reach is `κ^ρ_i` itself or lies strictly below `κ^ρ_i + κ^ρ_i`.
* `bounds_below_nextEps`: `κ^ρ_i ≤ ρ * ω^i` and `lh(κ^ρ_i) < ρ * ω^(i+1)` for `i < l`.
* `relKappa_nextEps`: `κ^ρ_l = l`.
* `least_pair_root_long` (every `0 < ρ`): the root `c` of the least target of a proper
  `rel2 ρ` pair has `c + c ≤` that target (translation by link 1's `min1_shift`).
* `no_rel2_below_nextEps`: every proper `rel2 ρ` pair has its source at or above `l`.
* `component_lt_nextEps`: `rel1 ρ x y` with `x < l` forces `y < l`.
-/

namespace LogicUnity.CrossRepo.RelativeBelowEpsilon

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le_rel1 proper_rel1_dvd rel1_laws)
open RnKappaIndex (Min1 IsLh BoundedReach IsKappaIndex)
open RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.DotWilkenHeight (relRoot relRoot_reaches relRoot_le relRoot_minimal
  relative_first_between)
open LogicUnity.CrossRepo.RelativeMinShift (rel2_eq_of_min1 min1_shift)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence

/-- `l` is the least epsilon number strictly above `ρ`. -/
def NextEps (ρ l : O) : Prop :=
  ρ < l ∧ (ω : O) ^ l = l ∧ ∀ γ, ρ < γ → γ < l → (ω : O) ^ γ ≠ γ

theorem exists_nextEps (ρ : O) : ∃ l, NextEps ρ l := by
  let S := {γ : O | ρ < γ ∧ (ω : O) ^ γ = γ}
  have ne : S.Nonempty := by
    refine ⟨Ordinal.nfp (fun x => (ω : O) ^ x) (ρ + 1), ?_, ?_⟩
    · exact (lt_add_one ρ).trans_le (Ordinal.le_nfp _ _)
    · exact Ordinal.nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) _
  refine ⟨sInf S, (csInf_mem ne).1, (csInf_mem ne).2, fun γ h1 h2 h3 => ?_⟩
  exact (csInf_le' (s := S) ⟨h1, h3⟩).not_gt h2

theorem nextEps_le {ρ l γ : O} (hl : NextEps ρ l) (h : ρ < γ) (e : (ω : O) ^ γ = γ) : l ≤ γ := by
  by_contra c
  exact hl.2.2 γ h (not_le.1 c) e

theorem nextEps_unique {ρ l l' : O} (hl : NextEps ρ l) (hl' : NextEps ρ l') : l = l' :=
  (nextEps_le hl hl'.1 hl'.2.1).antisymm (nextEps_le hl' hl.1 hl.2.1)

theorem eps_opow_lt {l x : O} (e : (ω : O) ^ l = l) (h : x < l) : (ω : O) ^ x < l :=
  ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h).trans_eq e

theorem eps_add_lt {l x y : O} (e : (ω : O) ^ l = l) (hx : x < l) (hy : y < l) : x + y < l :=
  (e ▸ Ordinal.isPrincipal_add_omega0_opow l) hx hy

theorem eps_mul_lt {l x y : O} (e : (ω : O) ^ l = l) (hx : x < l) (hy : y < l) : x * y < l := by
  have E : (ω : O) ^ ((ω : O) ^ l) = l := (congrArg (fun x : O => (ω : O) ^ x) e).trans e
  exact (E ▸ Ordinal.isPrincipal_mul_omega0_opow_opow l) hx hy

theorem eps_isSuccLimit {l : O} (e : (ω : O) ^ l = l) : Order.IsSuccLimit l := by
  have l0 : 0 < l := by
    rcases eq_zero_or_pos l with h | h
    · rw [h, Ordinal.opow_zero] at e; exact (one_ne_zero e).elim
    · exact h
  exact e ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow l0

/-- Below the next epsilon number, link 2's hypothesis `BelowRelEps` holds. -/
theorem belowRelEps_of_lt_nextEps {ρ l i : O} (p : 0 < ρ) (hl : NextEps ρ l) (hi : i < l) :
    BelowRelEps ρ i := by
  intro η hη
  by_contra h
  push Not at h
  have le1 : (ω : O) ^ η ≤ ρ * (ω : O) ^ η := by
    simpa using mul_le_mul_left (Order.one_le_iff_pos.2 p) ((ω : O) ^ η)
  have E : (ω : O) ^ η = η :=
    (le1.trans h).antisymm (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have η0 : η ≠ 0 := by
    rintro rfl; rw [Ordinal.opow_zero] at E; exact one_ne_zero E
  have ωη : (ω : O) ≤ η := by
    calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one _).symm
      _ ≤ (ω : O) ^ η := Ordinal.opow_le_opow_right Ordinal.omega0_pos
          (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 η0))
      _ = η := E
  have ρη : ρ < η := by
    calc ρ = ρ * 1 := (mul_one ρ).symm
      _ < ρ * ω := (mul_lt_mul_iff_right₀ p).2 Ordinal.one_lt_omega0
      _ ≤ ρ * η := mul_le_mul_right ωη ρ
      _ = ρ * (ω : O) ^ η := by rw [E]
      _ ≤ η := h
  exact hl.2.2 η ρη (hη.trans_lt hi) E

theorem has_below_nextEps {ρ l i : O} (hρ : AddIndec ρ) (hl : NextEps ρ l) (hi : i < l) :
    HasRelKappa ρ i ∧ BoundedReach (rel1 ρ) (relKappa ρ i) :=
  let m := master_below_relEps hρ i (belowRelEps_of_lt_nextEps hρ.pos hl hi)
  ⟨m.1, m.2.1⟩

/-- **Short components.** Below the next epsilon number every relative component either
is a single point or its reach stays strictly below `κ + κ`. -/
theorem short_below_nextEps {ρ l i : O} (hρ : AddIndec ρ) (hl : NextEps ρ l) (hi : i < l) :
    relLh ρ (relKappa ρ i) = relKappa ρ i ∨
      relLh ρ (relKappa ρ i) < relKappa ρ i + relKappa ρ i := by
  have p := hρ.pos
  have B := belowRelEps_of_lt_nextEps p hl hi
  obtain ⟨H, -, -, Radd, -⟩ := master_below_relEps hρ i B
  have D : ρ * (i / ρ) + i % ρ = i := Ordinal.div_add_mod i ρ
  have rl : i % ρ < ρ := Ordinal.mod_lt i p.ne'
  have qle : ρ * (i / ρ) ≤ i := Ordinal.mul_div_le i ρ
  obtain ⟨Hq, Bq, -⟩ := master_below_relEps hρ (ρ * (i / ρ)) (belowRelEps_of_le B qle)
  rcases eq_zero_or_pos (i % ρ) with r0 | rpos
  · rw [r0, add_zero] at D
    rcases Ordinal.zero_or_succ_or_isSuccLimit (i / ρ) with q0 | ⟨q0, hq⟩ | ql
    · left
      rw [← D, q0, mul_zero, relKappa_zero, relLh_zero p]
    · left
      have hq' : i / ρ = q0 + 1 := hq.symm
      have I : ρ * q0 + ρ = i := by rw [← D, hq', mul_add_one]
      have qq : ρ * q0 ≤ i := I ▸ le_self_add
      obtain ⟨H0, B0, -⟩ := master_below_relEps hρ (ρ * q0) (belowRelEps_of_le B qq)
      have E := relKappa_cell_endpoint hρ H0 B0
      rw [← I, E.2.1]
      exact relLh_eq_of_isLh E.2.2.2.1
    · right
      obtain ⟨q0, β, E, -⟩ := RnCarlsonRecurrence.exists_add_opow_last (i / ρ) ql.bot_lt
      have β0 : 0 < β := by
        rcases eq_zero_or_pos β with b0 | b0
        · rw [b0, Ordinal.opow_zero] at E
          exact False.elim ((ql.add_one_lt (lt_add_one q0 |>.trans_eq E.symm)).ne E.symm)
        · exact b0
      have Ii : i = ρ * (q0 + (ω : O) ^ β) := by rw [← E]; exact D.symm
      rw [Radd q0 β β0 Ii]
      apply (add_lt_add_iff_left _).2
      apply relLh_lt_relKappa_of_lt p H
      have le : β ≤ i := by
        calc β ≤ (ω : O) ^ β := Ordinal.right_le_opow _ Ordinal.one_lt_omega0
          _ ≤ q0 + (ω : O) ^ β := le_add_self
          _ ≤ ρ * (q0 + (ω : O) ^ β) := by
              simpa using mul_le_mul_left (Order.one_le_iff_pos.2 p) (q0 + (ω : O) ^ β)
          _ = i := Ii.symm
      refine lt_of_le_of_ne le ?_
      intro bi
      have small := B i le_rfl
      have big : ρ * (ω : O) ^ i ≤ i := by
        calc ρ * (ω : O) ^ i ≤ ρ * (q0 + (ω : O) ^ β) := by rw [bi]; exact mul_le_mul_right le_add_self ρ
          _ = i := Ii.symm
      exact (small.trans_le big).false
  · left
    have E := relKappa_cell_interior hρ Hq Bq (i % ρ) rpos rl
    rw [← D, E.2.1]
    exact relLh_eq_of_isLh E.2.2.2.1

private theorem reach_step {κ L X : O} (X0 : 0 < X) (kX : κ ≤ X) (S : L = κ ∨ L < κ + κ) :
    L < X * ω := by
  have two : X * 2 < X * ω := (mul_lt_mul_iff_right₀ X0).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 2)
  rcases S with e | s
  · rw [e]
    exact kX.trans_lt (by simpa using (mul_lt_mul_iff_right₀ X0).2 Ordinal.one_lt_omega0)
  · refine s.trans_le ?_ |>.trans_le (le_of_lt two) |>.trans_le le_rfl
    calc κ + κ ≤ X + X := add_le_add kX kX
      _ = X * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]

/-- **Explicit bounds.** `κ^ρ_i ≤ ρ·ω^i` and `lh(κ^ρ_i) < ρ·ω^(i+1)` for `i < l`. -/
theorem bounds_below_nextEps {ρ l : O} (hρ : AddIndec ρ) (hl : NextEps ρ l) :
    ∀ i, i < l → relKappa ρ i ≤ ρ * (ω : O) ^ i ∧
      relLh ρ (relKappa ρ i) < ρ * (ω : O) ^ (i + 1) := by
  have p := hρ.pos
  have reach : ∀ i, i < l → relKappa ρ i ≤ ρ * (ω : O) ^ i →
      relLh ρ (relKappa ρ i) < ρ * (ω : O) ^ (i + 1) := by
    intro i hi k
    have X0 : 0 < ρ * (ω : O) ^ i := mul_pos p (Ordinal.opow_pos _ Ordinal.omega0_pos)
    rw [Ordinal.opow_add_one, ← mul_assoc]
    exact reach_step X0 k (short_below_nextEps hρ hl hi)
  intro i
  induction i using Ordinal.limitRecOn with
  | zero =>
    intro h0
    have k : relKappa ρ 0 ≤ ρ * (ω : O) ^ (0 : O) := by rw [relKappa_zero]; exact bot_le
    exact ⟨k, reach 0 h0 k⟩
  | add_one j ih =>
    intro hj
    have jl := (lt_add_one j).trans hj
    obtain ⟨Hj, Bj⟩ := has_below_nextEps hρ hl jl
    have k : relKappa ρ (j + 1) ≤ ρ * (ω : O) ^ (j + 1) := by
      rw [relKappa_succ p Hj Bj]
      exact Order.add_one_le_of_lt (ih jl).2
    exact ⟨k, reach _ hj k⟩
  | limit j jl ih =>
    intro hj
    have below : ∀ η < j, HasRelKappa ρ η := fun η h => (has_below_nextEps hρ hl (h.trans hj)).1
    have k : relKappa ρ j ≤ ρ * (ω : O) ^ j := by
      rw [relKappa_limit jl below]
      exact Ordinal.iSup_le fun η => (ih η.1 η.2 (η.2.trans hj)).1.trans
        (mul_le_mul_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos η.2.le) ρ)
    exact ⟨k, reach _ hj k⟩

theorem relLh_lt_nextEps {ρ l i : O} (hρ : AddIndec ρ) (hl : NextEps ρ l) (hi : i < l) :
    relLh ρ (relKappa ρ i) < l :=
  (bounds_below_nextEps hρ hl i hi).2.trans
    (eps_mul_lt hl.2.1 hl.1 (eps_opow_lt hl.2.1 ((eps_isSuccLimit hl.2.1).add_one_lt hi)))

/-- **The index of the next epsilon number.** `κ^ρ_l = l`. -/
theorem relKappa_nextEps {ρ l : O} (hρ : AddIndec ρ) (hl : NextEps ρ l) :
    HasRelKappa ρ l ∧ relKappa ρ l = l := by
  have lim := eps_isSuccLimit hl.2.1
  have below : ∀ η < l, HasRelKappa ρ η := fun η h => (has_below_nextEps hρ hl h).1
  have H := hasRelKappa_limit lim below
  refine ⟨H, le_antisymm ?_ (le_relKappa H)⟩
  rw [relKappa_limit lim below]
  exact Ordinal.iSup_le fun η => (relKappa_le_relLh hρ.pos (has_below_nextEps hρ hl η.2).2).trans
    (relLh_lt_nextEps hρ hl η.2).le

/-- Every relative minimum below `l` is the root of a short component of bounded reach. -/
theorem min1_short_below_nextEps {ρ l c : O} (hρ : AddIndec ρ) (hl : NextEps ρ l)
    (m : Min1 (rel1 ρ) c) (cl : c < l) :
    IsLh (rel1 ρ) c (relLh ρ c) ∧ relLh ρ c < l ∧ (relLh ρ c = c ∨ relLh ρ c < c + c) := by
  obtain ⟨ξ, ξc, K⟩ := exists_isKappaIndex_of_min1 m
  have E := relKappa_eq_of_isKappaIndex K
  have ξl := ξc.trans_lt cl
  obtain ⟨-, Bd⟩ := has_below_nextEps hρ hl ξl
  rw [E] at Bd
  refine ⟨relLh_spec hρ.pos Bd, E ▸ relLh_lt_nextEps hρ hl ξl, E ▸ short_below_nextEps hρ hl ξl⟩

/-- Below `l` the relative first row never crosses `l`. -/
theorem component_lt_nextEps {ρ l x y : O} (hρ : AddIndec ρ) (hl : NextEps ρ l)
    (xl : x < l) (r : rel1 ρ x y) : y < l := by
  have c : relRoot ρ y ≤ x := relRoot_le r
  obtain ⟨L, Ll, -⟩ := min1_short_below_nextEps hρ hl (relRoot_minimal hρ.pos) (c.trans_lt xl)
  exact (L.2 (relRoot_reaches ρ y)).trans_lt Ll

/-- **General law (every `0 < ρ`).** The root of the least target of a proper relative
row-two pair is not short: it is at most half of the target. -/
theorem least_pair_root_long {ρ a z : O} (p : 0 < ρ) (az : a < z) (r : rel2 ρ a z)
    (least : ∀ a' b', a' < b' → rel2 ρ a' b' → z ≤ b') :
    relRoot ρ z + relRoot ρ z ≤ z := by
  have rz : rel1 ρ a z := rel2_le_rel1 r
  have ca : relRoot ρ z ≤ a := relRoot_le rz
  have cm : Min1 (rel1 ρ) (relRoot ρ z) := relRoot_minimal p
  have cz : rel1 ρ (relRoot ρ z) z := relRoot_reaches ρ z
  have ca' : relRoot ρ z < a := by
    rcases ca.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at cm; exact az.ne (rel2_eq_of_min1 p cm r)
  have dv : ρ ∣ relRoot ρ z := proper_rel1_dvd p (ca'.trans az) cz
  by_contra hlt
  push Not at hlt
  set c := relRoot ρ z
  have Ea : c + (a - c) = a := Ordinal.add_sub_cancel_of_le ca
  have Ez : c + (z - c) = z := Ordinal.add_sub_cancel_of_le (ca.trans az.le)
  have a0 : 0 < a - c := by
    rcases eq_zero_or_pos (a - c) with h | h
    · rw [h, add_zero] at Ea; exact (ca'.ne Ea).elim
    · exact h
  have S := (min1_shift p dv cm (z - c) (a - c) a0).2
  rw [Ea, Ez] at S
  have lt' : a - c < z - c := (add_lt_add_iff_left c).1 (by rw [Ea, Ez]; exact az)
  have zz := least _ _ lt' (S.1 r)
  have zc : z - c < c := (add_lt_add_iff_left c).1 (by rw [Ez]; exact hlt)
  exact (zz.trans_lt zc).not_ge (ca.trans az.le)

/-- **No proper relative row-two pair starts below the next epsilon number.** -/
theorem no_rel2_below_nextEps {ρ l a b : O} (hρ : AddIndec ρ) (hl : NextEps ρ l)
    (ab : a < b) (r : rel2 ρ a b) : l ≤ a := by
  have p := hρ.pos
  by_contra al
  push Not at al
  have bl : b < l := component_lt_nextEps hρ hl al (rel2_le_rel1 r)
  let T := {z : O | ∃ x, x < z ∧ rel2 ρ x z}
  have ne : T.Nonempty := ⟨b, a, ab, r⟩
  obtain ⟨x, xz, rx⟩ := csInf_mem ne
  set z := sInf T
  have least : ∀ a' b', a' < b' → rel2 ρ a' b' → z ≤ b' := fun a' b' h h' => csInf_le' ⟨a', h, h'⟩
  have zb : z ≤ b := least a b ab r
  have long := least_pair_root_long p xz rx least
  have cx : relRoot ρ z ≤ x := relRoot_le (rel2_le_rel1 rx)
  have cl : relRoot ρ z < l := (cx.trans xz.le).trans_lt (zb.trans_lt bl)
  obtain ⟨L, -, S⟩ := min1_short_below_nextEps hρ hl (relRoot_minimal p) cl
  have zL : z ≤ relLh ρ (relRoot ρ z) := L.2 (relRoot_reaches ρ z)
  rcases S with e | s
  · rw [e] at zL; exact (cx.trans_lt xz).not_ge zL
  · exact (long.trans zL).not_gt s

/-- **The two-cell heuristic fails relatively.** For `1 < ρ` and `q = ω^(ρ·ω)` (so `ρ·q < l`),
the relative component with index `ρ·q` starts at `ρ·q` and reaches `ρ·q + ρ·ω + 1`,
beyond `ρ·(q+2)`. So a bound `ρ·(η+2)` on the reach of the component of index `ρ·η` does not
follow from the relative structure for all `η` below `l`; only bounds like
`bounds_below_nextEps` (and `< l`) hold uniformly. -/
theorem reach_beyond_two_cells {ρ l : O} (hρ : AddIndec ρ) (one : 1 < ρ) (hl : NextEps ρ l) :
    relKappa ρ (ρ * (ω : O) ^ (ρ * ω)) = ρ * (ω : O) ^ (ρ * ω) ∧
    relLh ρ (relKappa ρ (ρ * (ω : O) ^ (ρ * ω))) = ρ * (ω : O) ^ (ρ * ω) + (ρ * ω + 1) ∧
    ρ * ((ω : O) ^ (ρ * ω) + 2) < relLh ρ (relKappa ρ (ρ * (ω : O) ^ (ρ * ω))) := by
  have p := hρ.pos
  have e := hl.2.1
  have ωl : (ω : O) < l := by
    have := eps_opow_lt e (show (1 : O) < l from one.trans hl.1)
    rwa [Ordinal.opow_one] at this
  have ρω : ρ * ω < l := eps_mul_lt e hl.1 ωl
  have B1 : BelowRelEps ρ (ρ * (ω : O) ^ (1 : O)) := by
    rw [Ordinal.opow_one]; exact belowRelEps_of_lt_nextEps p hl ρω
  have B2 : BelowRelEps ρ (ρ * (ω : O) ^ (ρ * ω)) :=
    belowRelEps_of_lt_nextEps p hl (eps_mul_lt e hl.1 (eps_opow_lt e ρω))
  have K1 := relKappa_mul_opow_eq hρ 1 B1
  have L1 := relLh_mul_opow_of_lt_rho hρ one B1
  rw [Ordinal.opow_one] at K1 L1
  have K2 := relKappa_mul_opow_eq hρ (ρ * ω) B2
  have R := rel_second_recurrence hρ B2
  rw [K2, K1, L1] at R
  rw [K2]
  refine ⟨rfl, R, ?_⟩
  rw [R, mul_add]
  apply (add_lt_add_iff_left _).2
  exact ((mul_lt_mul_iff_right₀ p).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 2)).trans
    (lt_add_one _)

#print axioms belowRelEps_of_lt_nextEps
#print axioms short_below_nextEps
#print axioms bounds_below_nextEps
#print axioms relKappa_nextEps
#print axioms min1_short_below_nextEps
#print axioms component_lt_nextEps
#print axioms least_pair_root_long
#print axioms no_rel2_below_nextEps
#print axioms reach_beyond_two_cells
end LogicUnity.CrossRepo.RelativeBelowEpsilon

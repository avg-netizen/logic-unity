import LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq
import LogicUnity.CrossRepo.RnKappaRecursion
import R1Calculator.Correctness

/-!
# RnBeyondCoreEps0: Uniform Beyond-Core Pure-`R₂` Structure and Pure-`R₃` Transfer Through `coreBound · ε₀` (II-7)

Continuing A-R1132 (`RnBeyondCoreOmegaPowOmegaSq`, Component 3 & Lineages II-7), this file proves
by uniform transfinite induction over **all** `α < ε₀` the complete `<₁`/`<₂` structure at every
beyond-core level `L α := coreBound * ω ^ α` in pure `R₂` (`presents (· ≤ 2) false rows`) and
transfers the resulting bounds and configurations to every pure `R₃` presentation
(`presents (· ≤ 3) false R`):

1. **Pure-`R₁` reach increment `dp1` below `ε₀`:**
   For `β < ε₀`, `lh1 β` is the greatest `≤₁`-reach of `β` (agreeing with `R1Calculator.endpointNF`),
   and `dp1 β := lh1 β - β`. Proves `dp1_lt_eps0`, `dp1_lt_coreBound`, `lh1_lt_opow`,
   `add_dp1_lt_self_of_lt`, `dp1_hardWall`, and `exists_lt_forall_dp1_lt`.
2. **Uniform `ONote`-indexed `<₁`/`<₂` cover (`Cov1`, `TargetCov`):**
   `Cov1 rows a u z` forces `u + (principalSum a).repr ≤ z` below `ε₀` and holds at `0` with
   bound `(principalSum a).repr`; `TargetCov rows a u B bound` generalizes `P3ChainFork` to all
   `a : NONote` (`a.repr < ε₀`), ruling out `<₂`-targets of `L α` strictly above `T α`.
3. **Uniform transfinite `Stage rows α` for every `α < ε₀`:**
   - `L_rowOne_all`: `∀ y ≥ L α, rows 1 (L α) y`.
   - `L_rowTwo_targets_iff`: the proper `<₂`-targets of `L α` in all of `Ord` are **exactly**
     `{ Y α β := L α + coreBound * β | 0 < β ≤ α }`.
   - `Y_unique_pred`: each `Y α β` has unique proper `<₂`-predecessor `L α`.
   - `Y_rowOne` & `Y_not_rowOne`: exact `<₁`-reach `Y α β + dp1 β` (sharp!).
   - `T_shiftWall`: global `ShiftWall` at `T α := Y α α + dp1 α`.
4. **Pure-`R₃` transfer through `Order.succ (coreBound * ε₀)` (II-7):**
   - `coreBound_mul_eps0_lt_third_source`: every proper `<₃`-source satisfies `coreBound * ε₀ < a`.
   - `rowTargets3_above_coreBound_mul_eps0` & `agreement_through_coreBound_mul_eps0`.
   - `beyondCore_target_reach_in_R3` & `Y_not_rowOne_in_R3`: uniform transfer of all
     `L α <₂ Y α β ≤₁ Y α β + dp1 β` configurations and sharp reach upper bounds for all
     `0 < β ≤ α < ε₀`.
5. **Concrete `< ε₀` corroboration** via `R1Calculator.endpoint` and `R1Calculator.intervalCheck`
   (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreEps0

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection R2_of_finiteExtensionReflection
  PreservesPattern)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstLaws (rowTwo_closed)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1
  not_rows1_succ)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_pos coreBound_min1_of
  coreBound_rowOne_all not_rowTwo_from_coreBound)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega (ShiftWall shift_of_const_on
  exists_mul_nat_lt_of_lt_mul_omega mul_nat_lt_mul_omega T_shiftWall T_zero)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo (coreBound_isSuccLimit omega0_le_coreBound
  one_add_coreBound)
open LogicUnity.CrossRepo.RnKappaIndex (IsLh)
open LogicUnity.CrossRepo.RnKappaRecursion (pureR2_isLh_note)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. Pure-`R₁` reach `lh1` and `dp1` below `ε₀` -/

/-- `coreBound` is additively principal. -/
theorem coreBound_isPrincipal_add : IsPrincipal (· + ·) coreBound := by
  intro a b ha hb
  obtain ⟨H, hH, haH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound ha
  exact (add_le_add_left haH b).trans_lt
    (RnUnmarkedCore313.add_lt_coreBound_of_hardWall hH hb)

/-- Every `x < coreBound` is absorbed on the left by `coreBound`. -/
theorem add_coreBound_of_lt {x : Ord} (hx : x < coreBound) : x + coreBound = coreBound := by
  apply le_antisymm
  · refine le_of_forall_lt fun z hz => ?_
    by_cases hxz : z < x
    · exact hxz.trans hx
    · have hle : x ≤ z := not_lt.1 hxz
      have hsub : x + (z - x) = z := Ordinal.add_sub_cancel_of_le hle
      have hlt : z - x < coreBound := by rw [← add_lt_add_iff_left x, hsub]; exact hz
      rw [← hsub]
      exact coreBound_isPrincipal_add hx hlt
  · exact le_add_self

/-- `ε₀ < coreBound`. -/
theorem eps0_lt_coreBound : (ε₀ : Ord) < coreBound := by
  have hP_lt : RnSerialCalibration.P < coreBound :=
    RnBeyondCore.hardWall_lt_coreBound S2_presents (RnSerialCalibration.hardWall_P S2_presents)
  exact RnIndexCalibration.eps_lt_P.trans hP_lt

/-- The pure-`R₁` greatest `≤₁`-reach of `β < ε₀` (defined canonically via `R1Calculator.endpointNF`). -/
noncomputable def lh1 (β : Ord) : Ord :=
  if h : β < ε₀ then
    (R1Calculator.endpointNF (Classical.choose (RnEpsilonLowerBound.exists_note_of_lt_epsilon h))).repr
  else β

/-- The pure-`R₁` reach increment `dp1 β := lh1 β - β` for `β < ε₀`. -/
noncomputable def dp1 (β : Ord) : Ord := lh1 β - β

theorem lh1_eq_endpointNF (a : NONote) : lh1 a.repr = (R1Calculator.endpointNF a).repr := by
  have ha_lt : a.repr < ε₀ := RnLowChains.note_repr_lt_epsilon a.val
  simp only [lh1, dif_pos ha_lt]
  set b := Classical.choose (RnEpsilonLowerBound.exists_note_of_lt_epsilon ha_lt)
  have hb : b.repr = a.repr := Classical.choose_spec (RnEpsilonLowerBound.exists_note_of_lt_epsilon ha_lt)
  have h1 := R1Calculator.PureR1.endpoint_isGreatest a
  have h2 := R1Calculator.PureR1.endpoint_isGreatest b
  rw [hb] at h2
  exact le_antisymm (h1.2 h2.1) (h2.2 h1.1)

theorem dp1_eq_principalSum (a : NONote) :
    dp1 a.repr = (R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr := by
  haveI : ONote.NF a.val := a.property
  haveI : ONote.NF (R1Calculator.principalSum (R1Calculator.lastExponent a.val)) :=
    R1Calculator.principalSum_nf (R1Calculator.lastExponent_nf a.property)
  have hlen : (R1Calculator.endpointNF a).repr =
      a.repr + (R1Calculator.principalSum (R1Calculator.lastExponent a.val)).repr := by
    change (R1Calculator.endpoint a.val).repr = _
    rw [R1Calculator.endpoint, ONote.repr_add]
    rfl
  rw [dp1, lh1_eq_endpointNF a, hlen, Ordinal.add_sub_cancel]

theorem le_lh1 (β : Ord) : β ≤ lh1 β := by
  by_cases h : β < ε₀
  · obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon h
    rw [lh1_eq_endpointNF a]
    exact R1Calculator.repr_le_endpoint a.property
  · simp [lh1, dif_neg h]

theorem add_dp1_eq_lh1 (β : Ord) : β + dp1 β = lh1 β :=
  Ordinal.add_sub_cancel_of_le (le_lh1 β)

theorem lh1_lt_eps0 {β : Ord} (hβ : β < ε₀) : lh1 β < ε₀ := by
  obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ
  rw [lh1_eq_endpointNF a]
  exact RnLowChains.note_repr_lt_epsilon (R1Calculator.endpointNF a).val

theorem dp1_lt_eps0 {β : Ord} (hβ : β < ε₀) : dp1 β < ε₀ :=
  (Ordinal.sub_le_self (lh1 β) β).trans_lt (lh1_lt_eps0 hβ)

theorem dp1_lt_coreBound {β : Ord} (hβ : β < ε₀) : dp1 β < coreBound :=
  (dp1_lt_eps0 hβ).trans eps0_lt_coreBound

theorem dp1_add_coreBound {β : Ord} (hβ : β < ε₀) : dp1 β + coreBound = coreBound :=
  add_coreBound_of_lt (dp1_lt_coreBound hβ)

theorem lh1_lt_opow {β : Ord} (hβ : β < ε₀) : lh1 β < ω ^ β := by
  obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ
  rw [lh1_eq_endpointNF a]
  exact R1Calculator.endpoint_repr_lt_omega_opow a.property

theorem lt_opow_of_lt_eps0 {β : Ord} (hβ : β < ε₀) : β < ω ^ β :=
  (le_lh1 β).trans_lt (lh1_lt_opow hβ)

theorem pureR2_isLh_lh1 (hR : presents (· ≤ 2) false rows) {β : Ord} (hβ : β < ε₀) :
    IsLh (rows 1) β (lh1 β) := by
  obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ
  rw [lh1_eq_endpointNF a]
  exact pureR2_isLh_note hR a

theorem pureR2_rows1_iff_lh1 (hR : presents (· ≤ 2) false rows) {β y : Ord} (hβ : β < ε₀) :
    rows 1 β y ↔ β ≤ y ∧ y ≤ lh1 β := by
  have h := pureR2_isLh_lh1 hR hβ
  exact ⟨fun hy => ⟨rows_le hR (by decide) hy, h.2 hy⟩,
    fun ⟨h1, h2⟩ => rows1_between hR h1 h2 h.1⟩

theorem pureR2_rows1_add_iff (hR : presents (· ≤ 2) false rows) {β d : Ord} (hβ : β < ε₀) :
    rows 1 β (β + d) ↔ d ≤ dp1 β := by
  rw [pureR2_rows1_iff_lh1 hR hβ, ← add_dp1_eq_lh1 β, add_le_add_iff_left]
  exact ⟨fun h => h.2, fun h => ⟨le_self_add, h⟩⟩

theorem dp1_zero : dp1 0 = 0 := by
  have h := pureR2_isLh_lh1 S2_presents (epsilon_pos 0)
  have hle : lh1 0 ≤ 0 := by
    by_contra hgt
    exact RnSerialCalibration.hardWall_zero S2_presents 0 le_rfl (lh1 0) (not_le.1 hgt) h.1
  have h0 : lh1 0 = 0 := le_antisymm hle zero_le
  simp [dp1, h0]

theorem dp1_succ {β : Ord} (hβ : β + 1 < ε₀) : dp1 (β + 1) = 0 := by
  have h := (pureR2_rows1_add_iff S2_presents hβ (d := dp1 (β + 1))).2 le_rfl
  by_contra hne
  have hpos : (0 : Ord) < dp1 (β + 1) := pos_iff_ne_zero.2 hne
  have h1 : (1 : Ord) ≤ dp1 (β + 1) := Order.one_le_iff_pos.2 hpos
  have hsucc : S2 1 (β + 1) (β + 1 + 1) :=
    rows1_between S2_presents le_self_add ((add_le_add_iff_left _).2 h1) h
  exact not_rows1_succ S2_presents (lt_add_of_pos_right (β + 1) zero_lt_one) hsucc

theorem lastExponent_lt_bound : ∀ {a : ONote} {d : Ord},
    ONote.NFBelow a d → a ≠ 0 → (R1Calculator.lastExponent a).repr < d
  | .zero, _, _, ha => (ha rfl).elim
  | .oadd _ _ a, _, h, _ => by
      cases a with
      | zero => exact h.lt
      | oadd _ _ _ => exact (lastExponent_lt_bound h.snd (by intro hz; cases hz)).trans h.lt

/-- For every `β < ε₀` and `η < β`, `η + dp1 β < β`. -/
theorem add_dp1_lt_self_of_lt {β η : Ord} (hβ : β < ε₀) (hη : η < β) : η + dp1 β < β := by
  obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ
  have hdp_lt : dp1 a.repr < ω ^ (R1Calculator.lastExponent a.val).repr := by
    rw [dp1_eq_principalSum a]
    exact R1Calculator.principalSum_repr_lt_omega_opow (R1Calculator.lastExponent_nf a.property)
  obtain ⟨q, hq⟩ := R1Calculator.lastExponent_opow_dvd a.property
  set e := (R1Calculator.lastExponent a.val).repr
  have hηq : η < ω ^ e * q := by change η < a.val.repr at hη; rwa [← hq]
  have hdiv : η / ω ^ e < q := (Ordinal.lt_mul_iff_div_lt (opow_pos e omega0_pos).ne').1 hηq
  have hmod : η % ω ^ e < ω ^ e := Ordinal.mod_lt η (opow_pos e omega0_pos).ne'
  have hη_eq : ω ^ e * (η / ω ^ e) + η % ω ^ e = η := Ordinal.div_add_mod η (ω ^ e)
  have hsum : η % ω ^ e + dp1 a.repr < ω ^ e :=
    isPrincipal_add_omega0_opow e hmod hdp_lt
  calc η + dp1 a.repr
      = ω ^ e * (η / ω ^ e) + η % ω ^ e + dp1 a.repr := by rw [hη_eq]
    _ = ω ^ e * (η / ω ^ e) + (η % ω ^ e + dp1 a.repr) := add_assoc _ _ _
    _ < ω ^ e * (η / ω ^ e) + ω ^ e := (add_lt_add_iff_left _).2 hsum
    _ = ω ^ e * (η / ω ^ e + 1) := by rw [mul_add, mul_one]
    _ ≤ ω ^ e * q := mul_le_mul_right (Order.add_one_le_of_lt hdiv) (ω ^ e)
    _ = a.repr := hq.symm

/-- `lastExponent` of `addAux e n c` for `c ≠ 0` equals `lastExponent c`. -/
theorem lastExponent_addAux {e : ONote} (n : ℕ+) (he : ONote.NF e) :
    ∀ {c : ONote}, ONote.NF c → c ≠ 0 →
    R1Calculator.lastExponent (ONote.addAux e n c) = R1Calculator.lastExponent c
  | .zero, _, h => absurd rfl h
  | .oadd d m t, hc, _ => by
      have hcomp := @ONote.cmp_compares e d he hc.fst
      simp only [ONote.addAux]
      cases hcmp : ONote.cmp e d with
      | lt => rfl
      | eq =>
          have hed : e = d := by simpa only [hcmp, Ordering.compares_eq] using hcomp
          subst hed
          cases t <;> rfl
      | gt => rfl

/-- Adding a nonzero normal notation on the right preserves `lastExponent`. -/
theorem lastExponent_add_of_ne_zero : ∀ {a b : ONote}, ONote.NF a → ONote.NF b → b ≠ 0 →
    R1Calculator.lastExponent (a + b) = R1Calculator.lastExponent b
  | .zero, b, _, _, _ => by simp
  | .oadd e n t, b, ha, hb, hb0 => by
      haveI : ONote.NF t := ha.snd
      haveI : ONote.NF b := hb
      have htb0 : t + b ≠ 0 := by
        intro h
        have hrepr : t.repr + b.repr = 0 := by
          rw [← ONote.repr_add, h]; rfl
        have hbpos : 0 < b.repr := by
          cases b with
          | zero => exact absurd rfl hb0
          | oadd d m s => exact (opow_pos d.repr omega0_pos).trans_le (ONote.omega0_le_oadd d m s)
        exact ((zero_le.trans_lt (lt_add_of_pos_right t.repr hbpos)).ne' hrepr)
      rw [ONote.oadd_add, lastExponent_addAux n ha.fst (ONote.add_nf t b) htb0,
        lastExponent_add_of_ne_zero ha.snd hb hb0]

theorem dp1_add_of_pos {x s : Ord} (hx : x < ε₀) (hs0 : 0 < s) (hs : s < ε₀) :
    dp1 (x + s) = dp1 s := by
  obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hx
  obtain ⟨b, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hs
  haveI : ONote.NF a.val := a.property
  haveI : ONote.NF b.val := b.property
  have hb0 : b.val ≠ 0 := by
    intro h; change 0 < b.val.repr at hs0; rw [h] at hs0; exact lt_irrefl 0 hs0
  let ab : NONote := ⟨a.val + b.val, ONote.add_nf a.val b.val⟩
  have hab : ab.repr = a.repr + b.repr := ONote.repr_add a.val b.val
  rw [← hab, dp1_eq_principalSum ab, dp1_eq_principalSum b,
    lastExponent_add_of_ne_zero a.property b.property hb0]

theorem lh1_add_of_pos {x s : Ord} (hx : x < ε₀) (hs0 : 0 < s) (hs : s < ε₀) :
    lh1 (x + s) = x + lh1 s := by
  rw [← add_dp1_eq_lh1 (x + s), dp1_add_of_pos hx hs0 hs, add_assoc, add_dp1_eq_lh1 s]

private theorem add_principal_mul_nat {e p : Ord} (hp : p < ω ^ e) :
    ∀ n : ℕ, 0 < n → (ω ^ e + p) * (n : Ord) = ω ^ e * (n : Ord) + p
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := add_principal_mul_nat hp (n + 1) (Nat.succ_pos n)
      calc (ω ^ e + p) * ((n + 2 : ℕ) : Ord)
          = (ω ^ e + p) * ((n + 1 : ℕ) : Ord) + (ω ^ e + p) := by
              rw [Nat.cast_succ, mul_add_one]
        _ = (ω ^ e * ((n + 1 : ℕ) : Ord) + p) + (ω ^ e + p) := by rw [ih]
        _ = ω ^ e * ((n + 1 : ℕ) : Ord) + (p + ω ^ e) + p := by simp [add_assoc]
        _ = ω ^ e * ((n + 1 : ℕ) : Ord) + ω ^ e + p := by
              rw [(isPrincipal_add_omega0_opow e).add_eq_right hp]
        _ = ω ^ e * ((n + 2 : ℕ) : Ord) + p := by
              rw [← mul_add_one, ← Nat.cast_succ]

private theorem add_lt_eps0 {x y : Ord} (hx : x < ε₀) (hy : y < ε₀) : x + y < ε₀ := by
  rw [← omega0_opow_epsilon 0] at hx hy ⊢
  exact isPrincipal_add_omega0_opow (ε₀) hx hy

/-- Every ordinal `u ≤ (principalSum a).repr` satisfies `lh1 u ≤ (principalSum a).repr`. -/
theorem lh1_le_principalSum : ∀ {a : ONote}, ONote.NF a →
    ∀ {u : Ord}, u ≤ (R1Calculator.principalSum a).repr →
      lh1 u ≤ (R1Calculator.principalSum a).repr
  | .zero, _, u, hu => by
      have hu0 : u = 0 := le_antisymm hu zero_le
      subst hu0
      rw [← add_dp1_eq_lh1 0, dp1_zero, add_zero]; exact le_rfl
  | .oadd e n b, hnf, u, hu => by
      have he_nf : ONote.NF e := hnf.fst
      have hb_nf : ONote.NF b := hnf.snd
      have hpe_lt : (R1Calculator.principalSum e).repr < ω ^ e.repr :=
        R1Calculator.principalSum_repr_lt_omega_opow he_nf
      have hstep : (R1Calculator.principalSum (.oadd e n b)).repr =
          ω ^ e.repr * (n : ℕ) + (R1Calculator.principalSum e).repr +
            (R1Calculator.principalSum b).repr := by
        rw [R1Calculator.principalSum_step_repr n hnf, add_principal_mul_nat hpe_lt (n : ℕ) n.pos]
      rw [hstep] at hu ⊢
      have hmon_lt_eps : ω ^ e.repr * (n : ℕ) < ε₀ := by
        have h1 : (ONote.oadd e n .zero).repr < ε₀ :=
          RnLowChains.note_repr_lt_epsilon (.oadd e n .zero)
        simpa [ONote.repr] using h1
      by_cases hlt : u < ω ^ e.repr * (n : ℕ)
      · obtain ⟨u_n, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon (hlt.trans hmon_lt_eps)
        rw [lh1_eq_endpointNF u_n]
        have hle := (R1Calculator.endpoint_lt_monomial_bound u_n.property hlt).le
        exact hle.trans (le_self_add.trans le_self_add)
      · have hge : ω ^ e.repr * (n : ℕ) ≤ u := not_lt.1 hlt
        set r := u - ω ^ e.repr * (n : ℕ)
        have hu_eq : ω ^ e.repr * (n : ℕ) + r = u := Ordinal.add_sub_cancel_of_le hge
        have hr_le : r ≤ (R1Calculator.principalSum e).repr + (R1Calculator.principalSum b).repr := by
          rw [← add_le_add_iff_left (ω ^ e.repr * (n : ℕ)), hu_eq, ← add_assoc]
          exact hu
        by_cases hr0 : r = 0
        · have hu_eq' : u = (ONote.oadd e n .zero).repr := by
            rw [← hu_eq, hr0, add_zero]; simp [ONote.repr]
          let m : NONote := ⟨.oadd e n .zero, he_nf.oadd n ONote.NFBelow.zero⟩
          have hm : u = m.repr := hu_eq'
          rw [hm, ← add_dp1_eq_lh1 m.repr, dp1_eq_principalSum m]
          change ω ^ e.repr * (n : ℕ) + 0 + (R1Calculator.principalSum e).repr ≤ _
          rw [add_zero]
          exact le_self_add
        · have hr_pos : 0 < r := pos_iff_ne_zero.2 hr0
          have hpe_eps : (R1Calculator.principalSum e).repr < ε₀ :=
            RnLowChains.note_repr_lt_epsilon (R1Calculator.principalSum e)
          have hpb_eps : (R1Calculator.principalSum b).repr < ε₀ :=
            RnLowChains.note_repr_lt_epsilon (R1Calculator.principalSum b)
          have hr_eps : r < ε₀ := hr_le.trans_lt (add_lt_eps0 hpe_eps hpb_eps)
          rw [← hu_eq, lh1_add_of_pos hmon_lt_eps hr_pos hr_eps, add_assoc]
          refine (add_le_add_iff_left _).2 ?_
          by_cases hre : r ≤ (R1Calculator.principalSum e).repr
          · exact (lh1_le_principalSum he_nf hre).trans le_self_add
          · have hge_e : (R1Calculator.principalSum e).repr ≤ r := (not_le.1 hre).le
            set s := r - (R1Calculator.principalSum e).repr
            have hr_eq : (R1Calculator.principalSum e).repr + s = r :=
              Ordinal.add_sub_cancel_of_le hge_e
            have hs_pos : 0 < s := by
              by_contra h0
              have hs0 : s = 0 := le_antisymm (not_lt.1 h0) zero_le
              rw [hs0, add_zero] at hr_eq
              exact hre hr_eq.symm.le
            have hs_le : s ≤ (R1Calculator.principalSum b).repr := by
              rw [← add_le_add_iff_left (R1Calculator.principalSum e).repr, hr_eq]
              exact hr_le
            rw [← hr_eq, lh1_add_of_pos hpe_eps hs_pos (hs_le.trans_lt hpb_eps)]
            exact (add_le_add_iff_left _).2 (lh1_le_principalSum hb_nf hs_le)

/-- **Fact A:** For every `β < ε₀`, `dp1 β` is a `HardWall` in every pure-`R₂` presentation. -/
theorem dp1_hardWall (hR : presents (· ≤ 2) false rows) {β : Ord} (hβ : β < ε₀) :
    HardWall rows (dp1 β) := by
  obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ
  intro u hu z hz huz
  have hu_eps : u < ε₀ := hu.trans_lt (dp1_lt_eps0 hβ)
  have hle : z ≤ lh1 u := ((pureR2_rows1_iff_lh1 hR hu_eps).1 huz).2
  have hle' : lh1 u ≤ dp1 a.repr := by
    rw [dp1_eq_principalSum a] at hu ⊢
    exact lh1_le_principalSum (R1Calculator.lastExponent_nf a.property) hu
  exact (hz.trans_le (hle.trans hle')).false

/-- Pure-`R₁` reach intervals below `ε₀` are nested (non-crossing). -/
theorem lh1_nested {u β : Ord} (hu : u < ε₀) (huβ : u < β) (hβ : β < lh1 u) :
    lh1 β ≤ lh1 u := by
  set r := β - u
  have hβ_eq : u + r = β := Ordinal.add_sub_cancel_of_le huβ.le
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [hr0, add_zero] at hβ_eq
    exact huβ.ne hβ_eq
  have hr_lt : r < dp1 u := by
    rw [← add_lt_add_iff_left u, hβ_eq, add_dp1_eq_lh1 u]
    exact hβ
  obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hu
  have hr_eps : r < ε₀ := hr_lt.trans (dp1_lt_eps0 hu)
  rw [← hβ_eq, lh1_add_of_pos hu hr_pos hr_eps, ← add_dp1_eq_lh1 a.repr]
  refine (add_le_add_iff_left _).2 ?_
  rw [dp1_eq_principalSum a] at hr_lt ⊢
  exact lh1_le_principalSum (R1Calculator.lastExponent_nf a.property) hr_lt.le

/-- **Fact B:** For every limit `β < ε₀`, `dp1 η < dp1 β` on a final segment `(β₀, β)`. -/
theorem exists_lt_forall_dp1_lt {β : Ord} (hβ : β < ε₀) (hlim : Order.IsSuccLimit β) :
    ∃ β₀ < β, ∀ η, β₀ < η → η < β → dp1 η < dp1 β := by
  obtain ⟨a, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ
  have ha0 : a.val ≠ 0 := by
    intro h0; change Order.IsSuccLimit a.val.repr at hlim; rw [h0] at hlim; exact hlim.ne_bot rfl
  set e := R1Calculator.lastExponent a.val
  have he_nf : ONote.NF e := R1Calculator.lastExponent_nf a.property
  have hsplit : ∃ β₀ < a.repr, β₀ + ω ^ e.repr = a.repr := by
    have aux : ∀ {c : ONote}, ONote.NF c → c ≠ 0 →
        ∃ β₀ < c.repr, β₀ + ω ^ (R1Calculator.lastExponent c).repr = c.repr := by
      intro c
      induction c with
      | zero => intro _ h; exact absurd rfl h
      | oadd d n t _ ih =>
          intro hnf _
          cases t with
          | zero =>
              refine ⟨ω ^ d.repr * ((n : ℕ) - 1 : ℕ), ?_, ?_⟩
              · change ω ^ d.repr * ((n : ℕ) - 1 : ℕ) < ω ^ d.repr * (n : ℕ) + 0
                rw [add_zero]
                exact (mul_lt_mul_iff_right₀ (opow_pos d.repr omega0_pos)).2
                  (Nat.cast_lt.2 (Nat.sub_lt n.pos Nat.one_pos))
              · change ω ^ d.repr * ((n : ℕ) - 1 : ℕ) + ω ^ d.repr = ω ^ d.repr * (n : ℕ) + 0
                rw [add_zero, ← mul_add_one, ← Nat.cast_succ, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel n.pos]
          | oadd f m s =>
              obtain ⟨β₀, hβ₀_lt, hβ₀_eq⟩ := ih hnf.snd (by intro h; cases h)
              refine ⟨ω ^ d.repr * (n : ℕ) + β₀, ?_, ?_⟩
              · exact (add_lt_add_iff_left _).2 hβ₀_lt
              · change ω ^ d.repr * (n : ℕ) + β₀ +
                    ω ^ (R1Calculator.lastExponent (.oadd f m s)).repr =
                    ω ^ d.repr * (n : ℕ) + (ONote.oadd f m s).repr
                rw [add_assoc, hβ₀_eq]
    exact aux a.property ha0
  obtain ⟨β₀, hβ₀_lt, hβ₀_eq⟩ := hsplit
  refine ⟨β₀, hβ₀_lt, fun η hη_lo hη_hi => ?_⟩
  set r := η - β₀
  have hη_eq : β₀ + r = η := Ordinal.add_sub_cancel_of_le hη_lo.le
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [hr0, add_zero] at hη_eq
    exact hη_lo.ne hη_eq
  have hr_lt : r < ω ^ e.repr := by
    rw [← add_lt_add_iff_left β₀, hη_eq, hβ₀_eq]
    exact hη_hi
  have hr_eps : r < ε₀ := (le_add_self.trans_lt (hη_eq ▸ hη_hi)).trans hβ
  have hβ₀_eps : β₀ < ε₀ := hβ₀_lt.trans hβ
  rw [← hη_eq, dp1_add_of_pos hβ₀_eps hr_pos hr_eps]
  obtain ⟨rn, hrn⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hr_eps
  have hrn0 : rn.val ≠ 0 := by
    intro h0
    have hpos' : 0 < rn.val.repr := by change 0 < rn.repr; rwa [hrn]
    rw [h0] at hpos'; exact lt_irrefl 0 hpos'
  have hrn_lt : rn.val.repr < ω ^ e.repr := by
    change rn.repr < ω ^ e.repr; rwa [hrn]
  have hle_e : (R1Calculator.lastExponent rn.val).repr < e.repr :=
    lastExponent_lt_bound (ONote.NF.below_of_lt' hrn_lt rn.property) hrn0
  rw [← hrn, dp1_eq_principalSum rn, dp1_eq_principalSum a]
  exact R1Calculator.principalSum_strictMono_repr (R1Calculator.lastExponent_nf rn.property) he_nf hle_e

/-- Shifting `rows 1` below `ε₀`: for `β, r₂ < ε₀` and `0 < r₁ ≤ r₂`,
`rows 1 (β + r₁) (β + r₂) ↔ rows 1 r₁ r₂`. -/
theorem rows1_add_iff_of_lt_eps0 (hR : presents (· ≤ 2) false rows) {β r₁ r₂ : Ord}
    (hβ : β < ε₀) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < ε₀) :
    rows 1 (β + r₁) (β + r₂) ↔ rows 1 r₁ r₂ := by
  rw [pureR2_rows1_iff_lh1 hR (add_lt_eps0 hβ (h12.trans_lt hr₂)),
    pureR2_rows1_iff_lh1 hR (h12.trans_lt hr₂),
    lh1_add_of_pos hβ hr₁ (h12.trans_lt hr₂),
    add_le_add_iff_left, add_le_add_iff_left]

/-- No proper `rows 2` edge starts below `ε₀`. -/
theorem not_rows2_of_lt_eps0 (hR : presents (· ≤ 2) false rows) {u v : Ord}
    (hu : u < ε₀) (huv : u < v) : ¬ rows 2 u v := fun h2 =>
  (hu.trans (RnEpsilonLowerBound.epsilon_lt_second_source hR huv h2)).false

/-! ### 2. Uniform `ONote`-indexed `<₁`/`<₂` covers (`Cov1`, `TargetCov`, `TargetCovBelow`) -/

/-- Chained `<₁`-cover step parameterized by a predicate `P`. -/
def Cov1Step (rows : Rows) (P : Ord → Ord → Prop) : ℕ → Ord → Ord → Prop
  | 0, x, y => x ≤ y
  | k + 1, x, y =>
      ∃ p q, x < p ∧ p ≤ q ∧ q ≤ y ∧ rows 1 p q ∧ P p q ∧ Cov1Step rows P k q y

/-- `Cov1 rows a u z` asserts that `[u, z]` contains a nested `<₁`-chain of Cantor normal form
type `a`. Below `ε₀` it forces `u + (principalSum a).repr ≤ z` and holds at `z = u + (principalSum a).repr`. -/
def Cov1 (rows : Rows) : ONote → Ord → Ord → Prop
  | .zero, u, z => u ≤ z
  | .oadd e n b, u, z =>
      ∃ m, Cov1Step rows (Cov1 rows e) (n : ℕ) u m ∧ Cov1 rows b m z

/-- Abbreviation for `Cov1Step rows (Cov1 rows e)`. -/
abbrev Cov1Chain (rows : Rows) (e : ONote) : ℕ → Ord → Ord → Prop :=
  Cov1Step rows (Cov1 rows e)

theorem cov1_oadd_iff (rows : Rows) (e : ONote) (n : ℕ+) (b : ONote) (u z : Ord) :
    Cov1 rows (.oadd e n b) u z ↔ ∃ m, Cov1Chain rows e (n : ℕ) u m ∧ Cov1 rows b m z :=
  Iff.rfl

theorem cov1Chain_le {e : ONote} : ∀ {k : ℕ} {x y : Ord}, Cov1Chain rows e k x y → x ≤ y
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, _, h1, h2, h3, _, _, _⟩ => h1.le.trans (h2.trans h3)

theorem cov1_le_end : ∀ {a : ONote} {u z : Ord}, Cov1 rows a u z → u ≤ z
  | .zero, _, _, h => h
  | .oadd e n b, u, z, h => by
      obtain ⟨m, hm, hb⟩ := (cov1_oadd_iff rows e n b u z).1 h
      exact (cov1Chain_le hm).trans (cov1_le_end hb)

/-- Lower bound: for `u < ε₀`, `Cov1 rows a u z` forces `u + (principalSum a).repr ≤ z`. -/
theorem cov1_le_of_lt_eps0 (hR : presents (· ≤ 2) false rows) :
    ∀ {a : ONote}, ONote.NF a → ∀ {u z : Ord}, u < ε₀ → Cov1 rows a u z →
      u + (R1Calculator.principalSum a).repr ≤ z
  | .zero, _, u, z, _, h => by simpa [Cov1] using h
  | .oadd e n b, hnf, u, z, hu, h => by
      obtain ⟨m, hm, hb⟩ := (cov1_oadd_iff rows e n b u z).1 h
      have he_nf : ONote.NF e := hnf.fst
      have hb_nf : ONote.NF b := hnf.snd
      have hterm_eps : ω ^ e.repr + (R1Calculator.principalSum e).repr < ε₀ := by
        have h1 : (ONote.oadd e 1 .zero).repr < ε₀ :=
          RnLowChains.note_repr_lt_epsilon (.oadd e 1 .zero)
        have h2 : ω ^ e.repr < ε₀ := by simpa [ONote.repr] using h1
        exact add_lt_eps0 h2 (RnLowChains.note_repr_lt_epsilon (R1Calculator.principalSum e))
      have hchain : ∀ k : ℕ, ∀ {x y : Ord}, x < ε₀ → Cov1Chain rows e k x y →
          x + (ω ^ e.repr + (R1Calculator.principalSum e).repr) * (k : Ord) ≤ y := by
        intro k
        induction k with
        | zero => intro x y _ hc; simpa [Cov1Chain, Cov1Step] using hc
        | succ k ih =>
            intro x y hx ⟨p, q, hxp, hpq, hqy, h1pq, hcov_e, hrest⟩
            have hstep : x + (ω ^ e.repr + (R1Calculator.principalSum e).repr) ≤ q := by
              by_cases hp_eps : p < ε₀
              · have hq_ge : p + (R1Calculator.principalSum e).repr ≤ q :=
                  cov1_le_of_lt_eps0 hR he_nf hp_eps hcov_e
                have hq_le : q ≤ lh1 p := ((pureR2_rows1_iff_lh1 hR hp_eps).1 h1pq).2
                have hdp_ge : (R1Calculator.principalSum e).repr ≤ dp1 p := by
                  rw [← add_le_add_iff_left p, add_dp1_eq_lh1 p]
                  exact hq_ge.trans hq_le
                obtain ⟨pn, rfl⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hp_eps
                rw [dp1_eq_principalSum pn] at hdp_ge
                have he_le : e.repr ≤ (R1Calculator.lastExponent pn.val).repr :=
                  (R1Calculator.principalSum_le_iff he_nf
                    (R1Calculator.lastExponent_nf pn.property)).1 hdp_ge
                have hround : x + ω ^ e.repr ≤ pn.repr :=
                  R1Calculator.principal_rounding pn.property hxp he_le
                calc x + (ω ^ e.repr + (R1Calculator.principalSum e).repr)
                    = (x + ω ^ e.repr) + (R1Calculator.principalSum e).repr := (add_assoc _ _ _).symm
                  _ ≤ pn.repr + (R1Calculator.principalSum e).repr := add_le_add_left hround _
                  _ ≤ q := hq_ge
              · exact ((add_lt_eps0 hx hterm_eps).le.trans (not_lt.1 hp_eps)).trans hpq
            have hmul_eq : (ω ^ e.repr + (R1Calculator.principalSum e).repr) * ((k + 1 : ℕ) : Ord) =
                (ω ^ e.repr + (R1Calculator.principalSum e).repr) +
                  (ω ^ e.repr + (R1Calculator.principalSum e).repr) * (k : Ord) := by
              rw [show ((k + 1 : ℕ) : Ord) = 1 + (k : Ord) by rw [Nat.add_comm]; simp,
                mul_add, mul_one]
            rw [hmul_eq, ← add_assoc]
            by_cases hq_eps : q < ε₀
            · exact (add_le_add_left hstep _).trans (ih hq_eps hrest)
            · have hmul_eps : (ω ^ e.repr + (R1Calculator.principalSum e).repr) * (k : Ord) < ε₀ := by
                clear ih hstep hrest hq_eps hqy hcov_e h1pq hpq hxp hmul_eq
                induction k with
                | zero => simp [epsilon_pos 0]
                | succ j ihj =>
                    rw [Nat.cast_succ, mul_add_one]
                    exact add_lt_eps0 ihj hterm_eps
              have htot_eps : x + (ω ^ e.repr + (R1Calculator.principalSum e).repr) +
                  (ω ^ e.repr + (R1Calculator.principalSum e).repr) * (k : Ord) < ε₀ :=
                add_lt_eps0 (add_lt_eps0 hx hterm_eps) hmul_eps
              exact (htot_eps.le.trans (not_lt.1 hq_eps)).trans hqy
      rw [R1Calculator.principalSum_step_repr n hnf, ← add_assoc]
      have hm_ge := hchain (n : ℕ) hu hm
      by_cases hm_eps : m < ε₀
      · exact (add_le_add_left hm_ge _).trans (cov1_le_of_lt_eps0 hR hb_nf hm_eps hb)
      · have hpa_eps : (R1Calculator.principalSum (.oadd e n b)).repr < ε₀ :=
          RnLowChains.note_repr_lt_epsilon (R1Calculator.principalSum (.oadd e n b))
        rw [R1Calculator.principalSum_step_repr n hnf] at hpa_eps
        have htot : u + ((ω ^ e.repr + (R1Calculator.principalSum e).repr) * (n : ℕ) +
            (R1Calculator.principalSum b).repr) < ε₀ := add_lt_eps0 hu hpa_eps
        rw [← add_assoc] at htot
        exact (htot.le.trans (not_lt.1 hm_eps)).trans (cov1_le_end hb)

/-- Upper witness: for every `a : ONote` (`NF a`) and `u < ε₀`,
`Cov1 rows a u (u + (principalSum a).repr)` holds. -/
theorem cov1_add_witness (hR : presents (· ≤ 2) false rows) :
    ∀ {a : ONote}, ONote.NF a → ∀ {u : Ord}, u < ε₀ →
      Cov1 rows a u (u + (R1Calculator.principalSum a).repr)
  | .zero, _, u, _ => by change u ≤ u + 0; simp
  | .oadd e n b, hnf, u, hu => by
      have he_nf : ONote.NF e := hnf.fst
      have hb_nf : ONote.NF b := hnf.snd
      have hpow_eps : ω ^ e.repr < ε₀ := by
        have h1 : (ONote.oadd e 1 .zero).repr < ε₀ :=
          RnLowChains.note_repr_lt_epsilon (.oadd e 1 .zero)
        simpa [ONote.repr] using h1
      have hpe_eps : (R1Calculator.principalSum e).repr < ε₀ :=
        RnLowChains.note_repr_lt_epsilon (R1Calculator.principalSum e)
      have hterm_eps : ω ^ e.repr + (R1Calculator.principalSum e).repr < ε₀ :=
        add_lt_eps0 hpow_eps hpe_eps
      have hchain : ∀ k : ℕ, ∀ {x : Ord}, x < ε₀ →
          Cov1Chain rows e k x (x + (ω ^ e.repr + (R1Calculator.principalSum e).repr) * (k : Ord)) := by
        intro k
        induction k with
        | zero => intro x _; change x ≤ x + _ * 0; simp
        | succ k ih =>
            intro x hx
            have hmul_eq : (ω ^ e.repr + (R1Calculator.principalSum e).repr) * ((k + 1 : ℕ) : Ord) =
                (ω ^ e.repr + (R1Calculator.principalSum e).repr) +
                  (ω ^ e.repr + (R1Calculator.principalSum e).repr) * (k : Ord) := by
              rw [show ((k + 1 : ℕ) : Ord) = 1 + (k : Ord) by rw [Nat.add_comm]; simp,
                mul_add, mul_one]
            rw [hmul_eq, ← add_assoc]
            let p := x + ω ^ e.repr
            let q := p + (R1Calculator.principalSum e).repr
            have hp_eps : p < ε₀ := add_lt_eps0 hx hpow_eps
            have hq_eps : q < ε₀ := add_lt_eps0 hp_eps hpe_eps
            have hdp_p : dp1 p = (R1Calculator.principalSum e).repr := by
              have he_pow : dp1 (ω ^ e.repr) = (R1Calculator.principalSum e).repr := by
                let mn : NONote := ⟨.oadd e 1 .zero, he_nf.oadd 1 ONote.NFBelow.zero⟩
                have hmn : mn.repr = ω ^ e.repr := by
                  change (ONote.oadd e 1 .zero).repr = ω ^ e.repr; simp [ONote.repr]
                rw [← hmn, dp1_eq_principalSum mn]; rfl
              rw [dp1_add_of_pos hx (opow_pos e.repr omega0_pos) hpow_eps, he_pow]
            have h1pq : rows 1 p q :=
              (pureR2_rows1_add_iff hR hp_eps).2 (by rw [hdp_p])
            have hcov_e : Cov1 rows e p q := cov1_add_witness hR he_nf hp_eps
            have hq_eq : x + (ω ^ e.repr + (R1Calculator.principalSum e).repr) = q :=
              (add_assoc _ _ _).symm
            rw [hq_eq]
            exact ⟨p, q, lt_add_of_pos_right x (opow_pos e.repr omega0_pos),
              le_self_add, le_self_add, h1pq, hcov_e, ih hq_eps⟩
      rw [cov1_oadd_iff, R1Calculator.principalSum_step_repr n hnf, ← add_assoc]
      have hmul_eps : (ω ^ e.repr + (R1Calculator.principalSum e).repr) * ((n : ℕ) : Ord) < ε₀ := by
        have hpa_eps : (R1Calculator.principalSum (.oadd e n .zero)).repr < ε₀ :=
          RnLowChains.note_repr_lt_epsilon (R1Calculator.principalSum (.oadd e n .zero))
        simpa [R1Calculator.principalSum_step_repr n (he_nf.oadd n ONote.NFBelow.zero)] using hpa_eps
      exact ⟨u + (ω ^ e.repr + (R1Calculator.principalSum e).repr) * ((n : ℕ) : Ord),
        hchain (n : ℕ) hu, cov1_add_witness hR hb_nf (add_lt_eps0 hu hmul_eps)⟩

/-- Finite witness set for `Cov1`: any map `f` preserving `<` and `rows 1` on `F` pushes `Cov1` forward. -/
theorem cov1_exists_finset : ∀ {a : ONote} {u z : Ord}, Cov1 rows a u z →
    ∃ F : Finset Ord, u ∈ F ∧ z ∈ F ∧ (∀ x ∈ F, u ≤ x ∧ x ≤ z) ∧
      ∀ f : Ord → Ord,
        (∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y) →
        (∀ x ∈ F, ∀ y ∈ F, rows 1 x y → rows 1 (f x) (f y)) →
        Cov1 rows a (f u) (f z)
  | .zero, u, z, h =>
      ⟨{u, z}, by simp, by simp, fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact ⟨le_rfl, h⟩
        · rw [Finset.mem_singleton.1 hx']; exact ⟨h, le_rfl⟩,
      fun f hlt _ => by
        rcases h.eq_or_lt with rfl | h'
        · exact le_rfl
        · exact (hlt u (by simp) z (by simp) h').le⟩
  | .oadd e n b, u, z, h => by
      obtain ⟨m, hm, hb⟩ := (cov1_oadd_iff rows e n b u z).1 h
      have hchain : ∀ {k : ℕ} {x y : Ord}, Cov1Chain rows e k x y →
          ∃ F : Finset Ord, x ∈ F ∧ y ∈ F ∧ (∀ w ∈ F, x ≤ w ∧ w ≤ y) ∧
            ∀ f : Ord → Ord,
              (∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b) →
              (∀ a ∈ F, ∀ b ∈ F, rows 1 a b → rows 1 (f a) (f b)) →
              Cov1Chain rows e k (f x) (f y) := by
        intro k
        induction k with
        | zero =>
            intro x y hxy
            refine ⟨{x, y}, by simp, by simp, fun w hw => ?_, fun f hlt _ => ?_⟩
            · rcases Finset.mem_insert.1 hw with rfl | hw'
              · exact ⟨le_rfl, hxy⟩
              · rw [Finset.mem_singleton.1 hw']; exact ⟨hxy, le_rfl⟩
            · rcases hxy.eq_or_lt with rfl | h'
              · exact le_rfl
              · exact (hlt x (by simp) y (by simp) h').le
        | succ k ih =>
            intro x y ⟨p, q, hxp, hpq, hqy, h1pq, hcov_e, hrest⟩
            obtain ⟨F1, hpF1, hqF1, hF1_bnd, hF1_map⟩ := cov1_exists_finset hcov_e
            obtain ⟨F2, hqF2, hyF2, hF2_bnd, hF2_map⟩ := ih hrest
            let F : Finset Ord := insert x (F1 ∪ F2)
            refine ⟨F, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hyF2), fun w hw => ?_,
              fun f hlt h1 => ?_⟩
            · rcases Finset.mem_insert.1 hw with rfl | hw'
              · exact ⟨le_rfl, hxp.le.trans (hpq.trans hqy)⟩
              · rcases Finset.mem_union.1 hw' with hw1 | hw2
                · exact ⟨hxp.le.trans (hF1_bnd w hw1).1, (hF1_bnd w hw1).2.trans hqy⟩
                · exact ⟨(hxp.le.trans hpq).trans (hF2_bnd w hw2).1, (hF2_bnd w hw2).2⟩
            · have hxF : x ∈ F := Finset.mem_insert_self _ _
              have hpF : p ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_left _ hpF1)
              have hqF : q ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_left _ hqF1)
              have hyF : y ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_right _ hyF2)
              have hfp_le_q : f p ≤ f q := by
                rcases hpq.eq_or_lt with rfl | h'
                · exact le_rfl
                · exact (hlt p hpF q hqF h').le
              have hfq_le_y : f q ≤ f y := by
                rcases hqy.eq_or_lt with rfl | h'
                · exact le_rfl
                · exact (hlt q hqF y hyF h').le
              refine ⟨f p, f q, hlt x hxF p hpF hxp, hfp_le_q, hfq_le_y,
                h1 p hpF q hqF h1pq, ?_, ?_⟩
              · exact hF1_map f
                  (fun a ha b hb => hlt a (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)))
                  (fun a ha b hb => h1 a (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)))
              · exact hF2_map f
                  (fun a ha b hb => hlt a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)))
                  (fun a ha b hb => h1 a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)))
      obtain ⟨F1, huF1, hmF1, hF1_bnd, hF1_map⟩ := hchain hm
      obtain ⟨F2, hmF2, hzF2, hF2_bnd, hF2_map⟩ := cov1_exists_finset hb
      let F : Finset Ord := F1 ∪ F2
      refine ⟨F, Finset.mem_union_left _ huF1, Finset.mem_union_right _ hzF2, fun w hw => ?_,
        fun f hlt h1 => ?_⟩
      · rcases Finset.mem_union.1 hw with hw1 | hw2
        · exact ⟨(hF1_bnd w hw1).1, (hF1_bnd w hw1).2.trans (cov1_le_end hb)⟩
        · exact ⟨(cov1Chain_le hm).trans (hF2_bnd w hw2).1, (hF2_bnd w hw2).2⟩
      · rw [cov1_oadd_iff]
        refine ⟨f m, ?_, ?_⟩
        · exact hF1_map f
            (fun a ha b hb => hlt a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
            (fun a ha b hb => h1 a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
        · exact hF2_map f
            (fun a ha b hb => hlt a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))
            (fun a ha b hb => h1 a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))

/-- Forward shift of `Cov1` from `0` to `B`. -/
theorem cov1_shift_fwd (hR : presents (· ≤ 2) false rows) {a : ONote} {B d : Ord}
    (hsh : ∀ {x y : Ord}, 0 < x → x ≤ y → y ≤ d → (rows 1 (B + x) (B + y) ↔ rows 1 x y))
    (hcov : Cov1 rows a 0 d) : Cov1 rows a B (B + d) := by
  obtain ⟨F, h0F, hdF, hF_bnd, hF_map⟩ := cov1_exists_finset hcov
  have := hF_map (fun x => B + x)
    (fun x _ y _ hxy => (add_lt_add_iff_left B).2 hxy)
    (fun x hx y hy h1xy => by
      have hxy : x ≤ y := rows_le hR (by decide) h1xy
      by_cases hx0 : x = 0
      · subst hx0
        have hy0 : y = 0 := by
          by_contra hne
          exact RnSerialCalibration.hardWall_zero hR 0 le_rfl y (pos_iff_ne_zero.2 hne) h1xy
        subst hy0; exact rows_refl hR (by decide) (by decide) (B + 0)
      · exact (hsh (pos_iff_ne_zero.2 hx0) hxy (hF_bnd y hy).2).2 h1xy)
  simpa using this

private theorem ord_sub_le_sub {x y B : Ord} (hB : B ≤ x) (hxy : x ≤ y) : x - B ≤ y - B :=
  (add_le_add_iff_left B).1
    (by rw [Ordinal.add_sub_cancel_of_le hB, Ordinal.add_sub_cancel_of_le (hB.trans hxy)]; exact hxy)

/-- Backward shift of `Cov1` from `B` to `0` (only uses witnesses strictly above `B`). -/
theorem cov1_shift_bwd {a : ONote} {B z d : Ord}
    (hBz : B ≤ z) (hzd : z ≤ B + d)
    (hsh : ∀ {x y : Ord}, 0 < x → x ≤ y → y ≤ d → (rows 1 (B + x) (B + y) ↔ rows 1 x y))
    (hcov : Cov1 rows a B z) : Cov1 rows a 0 (z - B) := by
  have aux : ∀ {c : ONote} {u w : Ord}, B ≤ u → u ≤ w → w ≤ B + d →
      Cov1 rows c u w → Cov1 rows c (u - B) (w - B) := by
    intro c
    induction c with
    | zero =>
        intro u w hBu huw _ _
        exact ord_sub_le_sub hBu huw
    | oadd e n b ihe ihb =>
        intro u w hBu huw hwd h
        obtain ⟨m, hm, hb⟩ := (cov1_oadd_iff rows e n b u w).1 h
        rw [cov1_oadd_iff]
        have hchain : ∀ {k : ℕ} {x y : Ord}, B ≤ x → y ≤ B + d →
            Cov1Chain rows e k x y → Cov1Chain rows e k (x - B) (y - B) := by
          intro k
          induction k with
          | zero => intro x y hBx _ hxy; exact ord_sub_le_sub hBx hxy
          | succ k ihk =>
              intro x y hBx hyd ⟨p, q, hxp, hpq, hqy, h1pq, hcov_e, hrest⟩
              have hBp : B < p := hBx.trans_lt hxp
              have hBq : B < q := hBp.trans_le hpq
              have hp_eq : B + (p - B) = p := Ordinal.add_sub_cancel_of_le hBp.le
              have hq_eq : B + (q - B) = q := Ordinal.add_sub_cancel_of_le hBq.le
              have hx_eq : B + (x - B) = x := Ordinal.add_sub_cancel_of_le hBx
              have hp_pos : 0 < p - B := (add_lt_add_iff_left B).1 (by rw [add_zero, hp_eq]; exact hBp)
              have hxp' : x - B < p - B := (add_lt_add_iff_left B).1 (by rw [hx_eq, hp_eq]; exact hxp)
              have hpq' : p - B ≤ q - B := ord_sub_le_sub hBp.le hpq
              have hqy' : q - B ≤ y - B := ord_sub_le_sub hBq.le hqy
              have hqd' : q - B ≤ d := (add_le_add_iff_left B).1 (by rw [hq_eq]; exact hqy.trans hyd)
              have h1pq' : rows 1 (p - B) (q - B) :=
                (hsh hp_pos hpq' hqd').1 (by rwa [hp_eq, hq_eq])
              exact ⟨p - B, q - B, hxp', hpq', hqy', h1pq',
                ihe hBp.le hpq (hqy.trans hyd) hcov_e, ihk hBq.le hyd hrest⟩
        have hBm : B ≤ m := hBu.trans (cov1Chain_le hm)
        have hmw : m ≤ w := cov1_le_end hb
        exact ⟨m - B, hchain hBu (hmw.trans hwd) hm, ihb hBm hmw hwd hb⟩
  simpa using aux le_rfl hBz hzd hcov

/-- Unbounded `<₂`-target cover of Cantor normal form type `a` for source `u` starting at `B`. -/
def TargetCovChain (rows : Rows) (e : ONote) : ℕ → Ord → Ord → Ord → Prop
  | 0, _, B, m => B ≤ m
  | k + 1, u, B, m =>
      ∃ y z, B < y ∧ y ≤ z ∧ rows 2 u y ∧ rows 1 y z ∧ Cov1 rows e y z ∧
        TargetCovChain rows e k u z m

def TargetCov (rows : Rows) : ONote → Ord → Ord → Prop
  | .zero, _, _ => True
  | .oadd e n b, u, B => ∃ m, TargetCovChain rows e (n : ℕ) u B m ∧ TargetCov rows b u m

/-- Bounded version of `TargetCov` with all witnesses strictly below `bound`. -/
def TargetCovChainBelow (rows : Rows) (e : ONote) : ℕ → Ord → Ord → Ord → Ord → Prop
  | 0, _, B, m, bound => B ≤ m ∧ m < bound
  | k + 1, u, B, m, bound =>
      ∃ y z, B < y ∧ y ≤ z ∧ z < bound ∧ rows 2 u y ∧ rows 1 y z ∧ Cov1 rows e y z ∧
        TargetCovChainBelow rows e k u z m bound

def TargetCovBelow (rows : Rows) : ONote → Ord → Ord → Ord → Prop
  | .zero, _, B, bound => B < bound
  | .oadd e n b, u, B, bound =>
      ∃ m, TargetCovChainBelow rows e (n : ℕ) u B m bound ∧ TargetCovBelow rows b u m bound

/-- Finite witness set for `TargetCovBelow`: any map `f` preserving `<`, `rows 1`, `rows 2` on `F`
produces an unbounded `TargetCov`. -/
theorem targetCovBelow_exists_finset : ∀ {a : ONote} {u B bound : Ord},
    u < bound → TargetCovBelow rows a u B bound →
    ∃ F : Finset Ord, u ∈ F ∧ B ∈ F ∧ (∀ x ∈ F, x < bound) ∧
      ∀ f : Ord → Ord,
        (∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y) →
        (∀ x ∈ F, ∀ y ∈ F, rows 1 x y → rows 1 (f x) (f y)) →
        (∀ x ∈ F, ∀ y ∈ F, rows 2 x y → rows 2 (f x) (f y)) →
        TargetCov rows a (f u) (f B)
  | .zero, u, B, bound, hu, hB =>
      ⟨{u, B}, by simp, by simp, fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.1 hx']; exact hB,
      fun _ _ _ _ => trivial⟩
  | .oadd e n b, u, B, bound, hu, ⟨m, hm, hb⟩ => by
      have hchain : ∀ {k : ℕ} {B' m' : Ord}, TargetCovChainBelow rows e k u B' m' bound →
          ∃ F : Finset Ord, u ∈ F ∧ B' ∈ F ∧ m' ∈ F ∧ (∀ x ∈ F, x < bound) ∧
            ∀ f : Ord → Ord,
              (∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y) →
              (∀ x ∈ F, ∀ y ∈ F, rows 1 x y → rows 1 (f x) (f y)) →
              (∀ x ∈ F, ∀ y ∈ F, rows 2 x y → rows 2 (f x) (f y)) →
              TargetCovChain rows e k (f u) (f B') (f m') := by
        intro k
        induction k with
        | zero =>
            intro B' m' ⟨hBm', hm'_lt⟩
            refine ⟨{u, B', m'}, by simp, by simp, by simp, fun x hx => ?_, fun f hlt _ _ => ?_⟩
            · rcases Finset.mem_insert.1 hx with rfl | hx1
              · exact hu
              · rcases Finset.mem_insert.1 hx1 with rfl | hx2
                · exact hBm'.trans_lt hm'_lt
                · rw [Finset.mem_singleton.1 hx2]; exact hm'_lt
            · rcases hBm'.eq_or_lt with rfl | hlt'
              · exact le_rfl
              · exact (hlt B' (by simp) m' (by simp) hlt').le
        | succ k ih =>
            intro B' m' ⟨y, z, hBy, hyz, hz_lt, h2uy, h1yz, hcov_e, hrest⟩
            obtain ⟨F1, hyF1, hzF1, hF1_bnd, hF1_map⟩ := cov1_exists_finset hcov_e
            obtain ⟨F2, huF2, hzF2, hmF2, hF2_bnd, hF2_map⟩ := ih hrest
            let F : Finset Ord := insert B' (F1 ∪ F2)
            refine ⟨F, Finset.mem_insert_of_mem (Finset.mem_union_right _ huF2),
              Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hmF2),
              fun x hx => ?_, fun f hlt h1 h2 => ?_⟩
            · rcases Finset.mem_insert.1 hx with rfl | hx'
              · exact hBy.trans (hyz.trans_lt hz_lt)
              · rcases Finset.mem_union.1 hx' with hx1 | hx2
                · exact (hF1_bnd x hx1).2.trans_lt hz_lt
                · exact hF2_bnd x hx2
            · have huF : u ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_right _ huF2)
              have hBF : B' ∈ F := Finset.mem_insert_self _ _
              have hyF : y ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_left _ hyF1)
              have hzF : z ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_left _ hzF1)
              have hfyz : f y ≤ f z := by
                rcases hyz.eq_or_lt with rfl | h'
                · exact le_rfl
                · exact (hlt y hyF z hzF h').le
              refine ⟨f y, f z, hlt B' hBF y hyF hBy, hfyz,
                h2 u huF y hyF h2uy, h1 y hyF z hzF h1yz, ?_, ?_⟩
              · exact hF1_map f
                  (fun a ha b hb => hlt a (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)))
                  (fun a ha b hb => h1 a (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)))
              · exact hF2_map f
                  (fun a ha b hb => hlt a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)))
                  (fun a ha b hb => h1 a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)))
                  (fun a ha b hb => h2 a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
                    b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)))
      obtain ⟨F1, huF1, hBF1, hmF1, hF1_bnd, hF1_map⟩ := hchain hm
      obtain ⟨F2, huF2, hmF2, hF2_bnd, hF2_map⟩ := targetCovBelow_exists_finset hu hb
      let F : Finset Ord := F1 ∪ F2
      refine ⟨F, Finset.mem_union_left _ huF1, Finset.mem_union_left _ hBF1, fun x hx => ?_,
        fun f hlt h1 h2 => ?_⟩
      · rcases Finset.mem_union.1 hx with hx1 | hx2
        · exact hF1_bnd x hx1
        · exact hF2_bnd x hx2
      · refine ⟨f m, ?_, ?_⟩
        · exact hF1_map f
            (fun a ha b hb => hlt a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
            (fun a ha b hb => h1 a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
            (fun a ha b hb => h2 a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
        · exact hF2_map f
            (fun a ha b hb => hlt a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))
            (fun a ha b hb => h1 a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))
            (fun a ha b hb => h2 a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))

/-- Reflecting `TargetCovBelow rows a L L z` across `rows 2 L z` via `RnSignedCovering313.linked`. -/
theorem reflect_targetCovBelow (hR : presents (· ≤ 2) false rows) {a : ONote} {L z : Ord}
    (hLz : L < z) (h2 : rows 2 L z) (h1L : rows 1 L z) (htc : TargetCovBelow rows a L L z) :
    ∃ u < L, rows 1 u L ∧ TargetCov rows a u u := by
  obtain ⟨F, hLF, _, hF_lt, hF_map⟩ := targetCovBelow_exists_finset hLz htc
  have h2w : Alexander313.Wilken.PureRelations.R2 L z := (RnWilken313.agree hR).2 ▸ h2
  obtain ⟨f, hf_cov, hf_link⟩ := RnSignedCovering313.linked h2w F hF_lt
  refine ⟨f L, hf_cov.1 L hLF, ?_, ?_⟩
  · rw [(RnWilken313.agree hR).1]
    exact hf_link L hLF le_rfl ((RnWilken313.agree hR).1 ▸ h1L)
  · exact hF_map f
      (fun x hx y hy hxy => hf_cov.2.2.1 x hx y hy hxy)
      (fun x hx y hy h1 => by
        rw [(RnWilken313.agree hR).1]
        exact hf_cov.2.2.2.1 x hx y hy ((RnWilken313.agree hR).1 ▸ h1))
      (fun x hx y hy h2' => by
        rw [(RnWilken313.agree hR).2]
        exact hf_cov.2.2.2.2 x hx y hy ((RnWilken313.agree hR).2 ▸ h2'))

/-- Shifting `TargetCov` backward across a global shift `B` (e.g. `ShiftWall.mul_nat_shift`). -/
theorem targetCov_shift_bwd (hR : presents (· ≤ 2) false rows) {B : Ord}
    (hsh : ∀ {x y : Ord}, 0 < x → x ≤ y →
      (rows 1 (B + x) (B + y) ↔ rows 1 x y) ∧ (rows 2 (B + x) (B + y) ↔ rows 2 x y)) :
    ∀ {a : ONote} {u C : Ord}, B < u → u ≤ C → TargetCov rows a u C →
      TargetCov rows a (u - B) (C - B) := by
  intro a
  induction a with
  | zero => intro _ _ _ _ _; trivial
  | oadd e n b _ ihb =>
      intro u C hBu huC ⟨m, hm, hb⟩
      have hchain : ∀ {k : ℕ} {C' m' : Ord}, u ≤ C' → TargetCovChain rows e k u C' m' →
          C' ≤ m' ∧ TargetCovChain rows e k (u - B) (C' - B) (m' - B) := by
        intro k
        induction k with
        | zero =>
            intro C' m' huC' hCm'
            exact ⟨hCm', ord_sub_le_sub (hBu.le.trans huC') hCm'⟩
        | succ k ihk =>
            intro C' m' huC' ⟨y, z, hCy, hyz, h2uy, h1yz, hcov_e, hrest⟩
            have hBy : B < y := hBu.trans (huC'.trans_lt hCy)
            have hBz : B < z := hBy.trans_le hyz
            have hu_eq : B + (u - B) = u := Ordinal.add_sub_cancel_of_le hBu.le
            have hC_eq : B + (C' - B) = C' := Ordinal.add_sub_cancel_of_le (hBu.le.trans huC')
            have hy_eq : B + (y - B) = y := Ordinal.add_sub_cancel_of_le hBy.le
            have hz_eq : B + (z - B) = z := Ordinal.add_sub_cancel_of_le hBz.le
            have hu_pos : 0 < u - B := (add_lt_add_iff_left B).1 (by rw [add_zero, hu_eq]; exact hBu)
            have hy_pos : 0 < y - B := (add_lt_add_iff_left B).1 (by rw [add_zero, hy_eq]; exact hBy)
            have hCy' : C' - B < y - B := (add_lt_add_iff_left B).1 (by rw [hC_eq, hy_eq]; exact hCy)
            have hyz' : y - B ≤ z - B := ord_sub_le_sub hBy.le hyz
            have huy' : u - B ≤ y - B := ord_sub_le_sub hBu.le (huC'.trans hCy.le)
            have h2uy' : rows 2 (u - B) (y - B) :=
              (hsh hu_pos huy').2.1 (by rwa [hu_eq, hy_eq])
            have h1yz' : rows 1 (y - B) (z - B) :=
              (hsh hy_pos hyz').1.1 (by rwa [hy_eq, hz_eq])
            have hcov_e' : Cov1 rows e (y - B) (z - B) := by
              obtain ⟨F, hyF, hzF, hF_bnd, hF_map⟩ := cov1_exists_finset hcov_e
              exact hF_map (fun x => x - B)
                (fun p hp q hq hpq => by
                  have hBp : B < p := hBy.trans_le (hF_bnd p hp).1
                  have hBq : B < q := hBp.trans hpq
                  exact (add_lt_add_iff_left B).1
                    (by rw [Ordinal.add_sub_cancel_of_le hBp.le, Ordinal.add_sub_cancel_of_le hBq.le]; exact hpq))
                (fun p hp q hq h1pq => by
                  have hBp : B < p := hBy.trans_le (hF_bnd p hp).1
                  have hpq : p ≤ q := rows_le hR (by decide) h1pq
                  have hBq : B < q := hBp.trans_le hpq
                  have hp_pos : 0 < p - B := (add_lt_add_iff_left B).1
                    (by rw [add_zero, Ordinal.add_sub_cancel_of_le hBp.le]; exact hBp)
                  exact (hsh hp_pos (ord_sub_le_sub hBp.le hpq)).1.1
                    (by rwa [Ordinal.add_sub_cancel_of_le hBp.le, Ordinal.add_sub_cancel_of_le hBq.le]))
            obtain ⟨hzm', hrest'⟩ := ihk (huC'.trans (hCy.le.trans hyz)) hrest
            exact ⟨hCy.le.trans (hyz.trans hzm'),
              ⟨y - B, z - B, hCy', hyz', h2uy', h1yz', hcov_e', hrest'⟩⟩
      obtain ⟨hCm, hm'⟩ := hchain huC hm
      exact ⟨m - B, hm', ihb hBu (huC.trans hCm) hb⟩

/-! ### 3. Beyond-core ordinals `L`, `Y`, `T` and generic `WallLimit` machinery -/

/-- Transitivity of `rows 2` in pure `R₂`. -/
private theorem rows2_trans (hR : presents (· ≤ 2) false rows) {x y z : Ord}
    (hxy : rows 2 x y) (hyz : rows 2 y z) : rows 2 x z := by
  have h1 := (hR.2 2 (by decide) le_rfl x y).1 hxy
  have h2 := (hR.2 2 (by decide) le_rfl y z).1 hyz
  exact (hR.2 2 (by decide) le_rfl x z).2 ⟨h1.1.trans h2.1, fun blocks hlen n p hs v hv =>
    (h1.2 blocks hlen n p hs v hv).trans
      (h2.2 blocks hlen n p hs v (fun j hj => (hv j hj).trans_le h1.1))⟩

/-- Beyond-core level `L α := coreBound * ω ^ α`. -/
noncomputable def L (α : Ord) : Ord := coreBound * ω ^ α

/-- The `β`-th `<₂`-target of `L α`: `Y α β := L α + coreBound * β`. -/
noncomputable def Y (α β : Ord) : Ord := L α + coreBound * β

/-- The global `ShiftWall` at level `α`: `T α := Y α α + dp1 α`. -/
noncomputable def T (α : Ord) : Ord := Y α α + dp1 α

theorem L_zero : L 0 = coreBound := by simp [L]

theorem Y_zero (α : Ord) : Y α 0 = L α := by simp [Y]

theorem T_zero_eq : T 0 = coreBound := by simp [T, Y_zero, L_zero, dp1_zero]

theorem L_pos (α : Ord) : (0 : Ord) < L α :=
  mul_pos coreBound_pos (Ordinal.opow_pos _ omega0_pos)

theorem L_le_Y (α β : Ord) : L α ≤ Y α β := le_self_add

theorem L_lt_Y {α β : Ord} (hβ : 0 < β) : L α < Y α β :=
  lt_add_of_pos_right _ (mul_pos coreBound_pos hβ)

theorem Y_strictMono (α : Ord) : StrictMono (Y α) := fun _ _ h =>
  (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left h coreBound_pos)

theorem Y_succ (α β : Ord) : Y α (β + 1) = Y α β + coreBound := by
  simp only [Y, mul_add, mul_one, add_assoc]

theorem Y_add_dp1_add_coreBound {α β : Ord} (hβ : β < ε₀) :
    Y α β + dp1 β + coreBound = Y α (β + 1) := by
  rw [add_assoc, dp1_add_coreBound hβ, Y_succ]

theorem Y_add_dp1_lt_Y_of_lt {α β γ : Ord} (hβ : β < ε₀) (hβγ : β < γ) :
    Y α β + dp1 β < Y α γ := by
  calc Y α β + dp1 β < Y α β + coreBound := (add_lt_add_iff_left _).2 (dp1_lt_coreBound hβ)
    _ = Y α (β + 1) := (Y_succ α β).symm
    _ ≤ Y α γ := (Y_strictMono α).monotone (Order.succ_le_of_lt hβγ)

theorem L_le_T (α : Ord) : L α ≤ T α := (L_le_Y α α).trans le_self_add

theorem coreBound_le_L (α : Ord) : coreBound ≤ L α := by
  simpa [L] using Ordinal.le_mul_left coreBound (Ordinal.opow_pos α omega0_pos)

theorem coreBound_le_T (α : Ord) : coreBound ≤ T α := (coreBound_le_L α).trans (L_le_T α)

theorem L_strictMono : StrictMono L := fun _ _ h =>
  mul_lt_mul_of_pos_left ((Ordinal.isNormal_opow one_lt_omega0).strictMono h) coreBound_pos

theorem T_lt_L_mul_two {γ : Ord} (hγ : γ < ε₀) : T γ < L γ * 2 := by
  rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
  rcases eq_or_ne γ 0 with rfl | hγ0
  · rw [T_zero_eq, L_zero]
    exact lt_add_of_pos_right _ coreBound_pos
  · have hγ1_le : γ + 1 ≤ ω ^ γ := Order.succ_le_of_lt (lt_opow_of_lt_eps0 hγ)
    calc T γ = L γ + coreBound * γ + dp1 γ := rfl
      _ < L γ + coreBound * γ + coreBound := (add_lt_add_iff_left _).2 (dp1_lt_coreBound hγ)
      _ = L γ + coreBound * (γ + 1) := by rw [add_assoc, ← mul_add_one]
      _ ≤ L γ + coreBound * ω ^ γ := (add_le_add_iff_left _).2 (mul_le_mul_right hγ1_le _)
      _ = L γ + L γ := rfl

private theorem two_mul_omega0 : (2 : Ord) * ω = ω := by
  apply le_antisymm
  · refine le_of_forall_lt fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_mul_nat_lt_of_lt_mul_omega hx
    have h2n : (2 : Ord) * (n : Ord) = ((2 * n : ℕ) : Ord) := by push_cast; rfl
    rw [h2n] at hn
    exact hn.trans (Ordinal.natCast_lt_omega0 (2 * n))
  · exact Ordinal.le_mul_right ω (by norm_num)

theorem T_mul_omega {γ : Ord} (hγ : γ < ε₀) : T γ * ω = L (γ + 1) := by
  have hL_succ : L γ * ω = L (γ + 1) := by
    simp only [L, mul_assoc, Ordinal.opow_add, Ordinal.opow_one]
  apply le_antisymm
  · calc T γ * ω ≤ (L γ * 2) * ω := mul_le_mul_left (T_lt_L_mul_two hγ).le ω
      _ = L γ * (2 * ω) := mul_assoc _ _ _
      _ = L γ * ω := by rw [two_mul_omega0]
      _ = L (γ + 1) := hL_succ
  · rw [← hL_succ]
    exact mul_le_mul_left (L_le_T γ) ω

theorem T_mul_two_lt_L {γ α : Ord} (hγ : γ < ε₀) (hγα : γ < α) : T γ * 2 < L α := by
  have h1 : T γ * 2 < L (γ + 1) := by
    calc T γ * 2 ≤ (L γ * 2) * 2 := mul_le_mul_left (T_lt_L_mul_two hγ).le 2
      _ = L γ * ((4 : ℕ) : Ord) := by rw [mul_assoc]; norm_num
      _ < L γ * ω := mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 4) (L_pos γ)
      _ = L (γ + 1) := by simp only [L, mul_assoc, Ordinal.opow_add, Ordinal.opow_one]
  exact h1.trans_le (L_strictMono.monotone (Order.succ_le_of_lt hγα))

theorem T_add_coreBound_lt_L {γ α : Ord} (hγ : γ < ε₀) (hγα : γ < α) :
    T γ + coreBound < L α := by
  have h1 : T γ + coreBound ≤ T γ * 2 := by
    rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
    exact (add_le_add_iff_left _).2 (coreBound_le_T γ)
  exact h1.trans_lt (T_mul_two_lt_L hγ hγα)

theorem L_lt_coreBound_mul_eps0 {α : Ord} (hα : α < ε₀) : L α < coreBound * ε₀ := by
  obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hα
  have hpow : ω ^ α < ε₀ := by
    have hlt := RnLowChains.note_repr_lt_epsilon (ONote.oadd a.val 1 .zero)
    rw [← ha]
    simpa [ONote.repr, NONote.repr] using hlt
  exact mul_lt_mul_of_pos_left hpow coreBound_pos

theorem T_lt_coreBound_mul_eps0 {α : Ord} (hα : α < ε₀) : T α < coreBound * ε₀ := by
  have h1_lt : (1 : Ord) < ε₀ := by
    simpa [ONote.repr] using RnLowChains.note_repr_lt_epsilon (ONote.oadd .zero 1 .zero)
  have hα1 : α + 1 < ε₀ := add_lt_eps0 hα h1_lt
  have hT_le : T α ≤ T α * 2 := Ordinal.le_mul_left (T α) (by norm_num)
  exact (hT_le.trans_lt (T_mul_two_lt_L hα (lt_add_one α))).trans (L_lt_coreBound_mul_eps0 hα1)

theorem exists_T_gt_of_lt_L_limit {α x : Ord} (hα : Order.IsSuccLimit α) (hx : x < L α) :
    ∃ γ < α, x < T γ := by
  have hdiv : x / coreBound < ω ^ α := (Ordinal.lt_mul_iff_div_lt coreBound_pos.ne').1 hx
  have hex : ∃ γ < α, x / coreBound < ω ^ γ := by
    by_cases h0 : x / coreBound = 0
    · exact ⟨0, hα.bot_lt, by simp [h0]⟩
    · have hlog : Ordinal.log ω (x / coreBound) < α :=
        (Ordinal.lt_opow_iff_log_lt one_lt_omega0 h0).1 hdiv
      refine ⟨Ordinal.log ω (x / coreBound) + 1, hα.add_one_lt hlog, ?_⟩
      simpa [Order.succ_eq_add_one] using Ordinal.lt_opow_succ_log_self one_lt_omega0 (x / coreBound)
  obtain ⟨γ, hγα, hγ⟩ := hex
  refine ⟨γ, hγα, ?_⟩
  have hdiv1 : x / coreBound + 1 ≤ ω ^ γ := Order.succ_le_of_lt hγ
  have hxlt : x < coreBound * (x / coreBound + 1) := by
    rw [mul_add_one]
    have hmod := Ordinal.div_add_mod x coreBound
    have hmod_lt : x % coreBound < coreBound := Ordinal.mod_lt x coreBound_pos.ne'
    calc x = coreBound * (x / coreBound) + x % coreBound := hmod.symm
      _ < coreBound * (x / coreBound) + coreBound := (add_lt_add_iff_left _).2 hmod_lt
  exact (hxlt.trans_le (mul_le_mul_right hdiv1 coreBound)).trans_le (L_le_T γ)

theorem exists_Y_gt_of_lt_Y_limit {α β x : Ord} (hβ : Order.IsSuccLimit β) (hx : x < Y α β) :
    ∃ η < β, x < Y α η := by
  by_cases hxL : x < L α
  · exact ⟨0, hβ.bot_lt, hxL.trans_le (L_le_Y α 0)⟩
  · have hLx : L α ≤ x := not_lt.1 hxL
    have hsub : x - L α < coreBound * β := by
      rw [← add_lt_add_iff_left (L α), Ordinal.add_sub_cancel_of_le hLx]; exact hx
    have hdiv : (x - L α) / coreBound < β := (Ordinal.lt_mul_iff_div_lt coreBound_pos.ne').1 hsub
    refine ⟨(x - L α) / coreBound + 1, hβ.add_one_lt hdiv, ?_⟩
    have hmod := Ordinal.div_add_mod (x - L α) coreBound
    have hmod_lt : (x - L α) % coreBound < coreBound := Ordinal.mod_lt _ coreBound_pos.ne'
    have hlt_sub : x - L α < coreBound * ((x - L α) / coreBound + 1) := by
      rw [mul_add_one]
      calc x - L α = coreBound * ((x - L α) / coreBound) + (x - L α) % coreBound := hmod.symm
        _ < coreBound * ((x - L α) / coreBound) + coreBound := (add_lt_add_iff_left _).2 hmod_lt
    calc x = L α + (x - L α) := (Ordinal.add_sub_cancel_of_le hLx).symm
      _ < L α + coreBound * ((x - L α) / coreBound + 1) := (add_lt_add_iff_left (L α)).2 hlt_sub

private theorem preservesPattern_of_lt (hR : presents (· ≤ 2) false rows)
    {F : Finset Ord} {f : Ord → Ord}
    (h : ∀ x ∈ F, ∀ y ∈ F, x < y →
      f x < f y ∧
      (rows 1 (f x) (f y) ↔ rows 1 x y) ∧
      (rows 2 (f x) (f y) ↔ rows 2 x y)) :
    PreservesPattern F f := by
  have hlt : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y := fun x hx y hy hxy => (h x hx y hy hxy).1
  have hlt_iff : ∀ x ∈ F, ∀ y ∈ F, f x < f y ↔ x < y := fun x hx y hy =>
    ⟨fun hfy => lt_of_not_ge fun hyx => by
      rcases hyx.eq_or_lt with rfl | hyx'
      · exact lt_irrefl _ hfy
      · exact (hlt y hy x hx hyx').asymm hfy,
     hlt x hx y hy⟩
  have heq_iff : ∀ x ∈ F, ∀ y ∈ F, f x = f y ↔ x = y := fun x hx y hy =>
    ⟨fun hfeq => le_antisymm
      (le_of_not_gt fun hyx => (hlt y hy x hx hyx).ne hfeq.symm)
      (le_of_not_gt fun hxy => (hlt x hx y hy hxy).ne hfeq),
     fun heq => by rw [heq]⟩
  have h1 : ∀ x ∈ F, ∀ y ∈ F,
      Alexander313.Wilken.PureRelations.R1 (f x) (f y) ↔
      Alexander313.Wilken.PureRelations.R1 x y := fun x hx y hy => by
    rw [← (RnWilken313.agree hR).1]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (h x hx y hy hxy).2.1
    · exact iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _)
    · exact iff_of_false
        (fun hr => (hlt y hy x hx hyx).not_ge (rows_le hR (by decide) hr))
        (fun hr => hyx.not_ge (rows_le hR (by decide) hr))
  have h2 : ∀ x ∈ F, ∀ y ∈ F,
      Alexander313.Wilken.PureRelations.R2 (f x) (f y) ↔
      Alexander313.Wilken.PureRelations.R2 x y := fun x hx y hy => by
    rw [← (RnWilken313.agree hR).2]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (h x hx y hy hxy).2.2
    · exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · exact iff_of_false
        (fun hr => (hlt y hy x hx hyx).not_ge (rows_le hR le_rfl hr))
        (fun hr => hyx.not_ge (rows_le hR le_rfl hr))
  exact ⟨heq_iff, hlt_iff, h1, h2⟩

private theorem no_rowOne_from_interior_core (hR : presents (· ≤ 2) false rows)
    {base u z : Ord} (hbu : base < u) (hub : u < base + coreBound) (hz : base + coreBound ≤ z)
    (hshift : ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧ (rows 2 (base + a) (base + b) ↔ rows 2 a b)) :
    ¬ rows 1 u z := by
  intro h1
  let a := u - base
  have hua : base + a = u := Ordinal.add_sub_cancel_of_le hbu.le
  have ha0 : 0 < a := by rw [← add_lt_add_iff_left base, add_zero, hua]; exact hbu
  have haB : a < coreBound := by rw [← add_lt_add_iff_left base, hua]; exact hub
  obtain ⟨H, hHm, haH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound haB
  have hmem : H ∈ canonicalRange 2 := by
    rw [RnKappaIndex.canonicalRange_two_eq]; exact hHm
  have hH_lt : H < coreBound := ((RnKappaIndex.mem_canonicalRange_iff hR).1 hmem).1
  have hH_hw : HardWall rows H := ((RnKappaIndex.mem_canonicalRange_iff hR).1 hmem).2
  have hH1_lt : H + 1 < coreBound := coreBound_isSuccLimit.add_one_lt hH_lt
  have h1' : rows 1 (base + a) (base + (H + 1)) := by
    rw [hua]
    exact rows1_between hR
      (by rw [← hua]; exact (add_le_add_iff_left base).2 (haH.trans (lt_add_one H).le))
      (((add_lt_add_iff_left base).2 hH1_lt).le.trans hz) h1
  have h1a : rows 1 a (H + 1) := (hshift ha0 (haH.trans (lt_add_one H).le) hH1_lt).1.1 h1'
  exact hH_hw a haH (H + 1) (lt_add_one H) h1a

/-- A `WallLimit rows L` is a positive ordinal `L` below which `ShiftWall`s `W ≥ coreBound` with
`W * 2 < L` are cofinal. -/
private structure WallLimit (rows : Rows) (L : Ord) : Prop where
  pos : (0 : Ord) < L
  cofinal : ∀ x < L, ∃ W : Ord, ShiftWall rows W ∧ coreBound ≤ W ∧ x < W ∧ W * 2 < L

private theorem WallLimit.of_mul_omega (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hXc : coreBound ≤ X) : WallLimit rows (X * ω) := by
  have hX0 : 0 < X := coreBound_pos.trans_le hXc
  refine ⟨mul_pos hX0 omega0_pos, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := exists_mul_nat_lt_of_lt_mul_omega hx
  refine ⟨X * ((r + 1 : ℕ) : Ord), hX.mul_nat hR (r + 1), ?_, ?_, ?_⟩
  · exact hXc.trans (Ordinal.le_mul_left X (by rw [← Nat.cast_zero]; exact Nat.cast_lt.2 (Nat.succ_pos r)))
  · exact hr.trans (mul_lt_mul_of_pos_left (Nat.cast_lt.2 (Nat.lt_succ_self r)) hX0)
  · have h2 : X * ((r + 1 : ℕ) : Ord) * 2 = X * ((2 * (r + 1) : ℕ) : Ord) := by
      rw [mul_assoc, Nat.mul_comm]; push_cast; rfl
    rw [h2]
    exact mul_nat_lt_mul_omega hX0 (2 * (r + 1))

private theorem WallLimit.coreBound_le {L : Ord} (hL : WallLimit rows L) : coreBound ≤ L := by
  obtain ⟨W, _, hWc, _, hW2⟩ := hL.cofinal 0 hL.pos
  have hWle : W ≤ W * 2 := Ordinal.le_mul_left W (by norm_num)
  exact hWc.trans (hWle.trans hW2.le)

private theorem WallLimit.const_lt {L : Ord} (hL : WallLimit rows L)
    {u p q : Ord} (hu : u < L) (hp : L ≤ p) (hq : L ≤ q) :
    rows 1 u p ↔ rows 1 u q := by
  obtain ⟨W, hW, _, huW, hW2⟩ := hL.cofinal u hu
  have hWlt : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  exact (hW u huW.le).1 p q (hWlt.trans_le hp) (hWlt.trans_le hq)

private theorem WallLimit.no_rowTwo_crossing {L : Ord} (hL : WallLimit rows L)
    {u z : Ord} (hu : u < L) (hz : L ≤ z) : ¬ rows 2 u z := by
  obtain ⟨W, hW, _, huW, hW2⟩ := hL.cofinal u hu
  have hWlt : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  exact (hW u huW.le).2 z (hWlt.trans_le hz)

private theorem WallLimit.cofinal_finset {L : Ord} (hL : WallLimit rows L)
    (S : Finset Ord) (hS : ∀ x ∈ S, x < L) :
    ∃ W : Ord, ShiftWall rows W ∧ coreBound ≤ W ∧ (∀ x ∈ S, x < W) ∧ W * 2 < L := by
  by_cases hne : S.Nonempty
  · let m := S.max' hne
    obtain ⟨W, hW, hWc, hmW, hW2⟩ := hL.cofinal m (hS m (Finset.max'_mem S hne))
    exact ⟨W, hW, hWc, fun x hx => (Finset.le_max' S x hx).trans_lt hmW, hW2⟩
  · obtain ⟨W, hW, hWc, _, hW2⟩ := hL.cofinal 0 hL.pos
    exact ⟨W, hW, hWc, fun x hx => absurd ⟨x, hx⟩ hne, hW2⟩

private theorem one_lt_coreBound : (1 : Ord) < coreBound :=
  lt_of_lt_of_le (by simp) omega0_le_coreBound

private theorem WallLimit.rowOne_all (hR : presents (· ≤ 2) false rows) {L : Ord}
    (hL : WallLimit rows L) {y : Ord} (hy : L ≤ y) : rows 1 L y := by
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨hy, fun F _ => ?_⟩
  let Flow := F.filter (fun x => x < L)
  let Fhi := F.filter (fun x => L ≤ x)
  obtain ⟨W, hW, hWc, hFlowW, hW2⟩ := hL.cofinal_finset Flow (fun x hx => (Finset.mem_filter.1 hx).2)
  have hWlt : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  obtain ⟨g, hg_lt, hg_match⟩ := RnBeyondCore.finset_copy_in_core hR Fhi
  have h1_mem : (1 : Ord) ∈ RnUnmarkedCore313.unmarkedMaxima := by
    rw [← RnKappaIndex.canonicalRange_two_eq]
    exact (RnKappaIndex.mem_canonicalRange_iff hR).2
      ⟨one_lt_coreBound, by simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)⟩
  have h1_wall : HardWall rows 1 := by
    simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)
  let f : Ord → Ord := fun x => if x < L then x else W + (1 + g x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxl : x < L
    · simp only [f, if_pos hxl]; exact hxl
    · simp only [f, if_neg hxl]
      have hxhi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, not_lt.1 hxl⟩
      have h1g : 1 + g x < coreBound :=
        RnUnmarkedCore313.add_lt_coreBound_of_hardWall h1_mem (hg_lt x hxhi)
      have hstep : W + (1 + g x) < W * 2 := by
        rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
        exact (add_lt_add_iff_left W).2 (h1g.trans_le hWc)
      exact hstep.trans hW2
  · intro x _ hxl; simp only [f, if_pos hxl]
  · apply preservesPattern_of_lt hR
    intro a ha b hb hab
    by_cases hal : a < L <;> by_cases hbl : b < L
    · simp only [f, if_pos hal, if_pos hbl]; exact ⟨hab, trivial, trivial⟩
    · simp only [f, if_pos hal, if_neg hbl]
      have haW : a < W := hFlowW a (Finset.mem_filter.2 ⟨ha, hal⟩)
      have h1g_pos : (0 : Ord) < 1 + g b := zero_lt_one.trans_le le_self_add
      have hfb_gt : W < W + (1 + g b) := lt_add_of_pos_right W h1g_pos
      have hb_gt : W < b := hWlt.trans_le (not_lt.1 hbl)
      exact ⟨haW.trans hfb_gt, (hW a haW.le).1 _ _ hfb_gt hb_gt,
        iff_of_false ((hW a haW.le).2 _ hfb_gt) ((hW a haW.le).2 _ hb_gt)⟩
    · exact absurd (hab.trans hbl) hal
    · simp only [f, if_neg hal, if_neg hbl]
      have hahi : a ∈ Fhi := Finset.mem_filter.2 ⟨ha, not_lt.1 hal⟩
      have hbhi : b ∈ Fhi := Finset.mem_filter.2 ⟨hb, not_lt.1 hbl⟩
      have hm := hg_match a hahi b hbhi hab
      have h1a_pos : (0 : Ord) < 1 + g a := zero_lt_one.trans_le le_self_add
      have h1ab : 1 + g a < 1 + g b := (add_lt_add_iff_left 1).2 hm.1
      refine ⟨(add_lt_add_iff_left W).2 h1ab, ?_, ?_⟩
      · rw [(hW.shift hR h1a_pos h1ab.le).1,
          RnSerialCalibration.shift_row hR h1_wall (Or.inl rfl) hm.1.le]
        exact hm.2.1
      · rw [(hW.shift hR h1a_pos h1ab.le).2,
          RnSerialCalibration.shift_row hR h1_wall (Or.inr rfl) hm.1.le]
        exact hm.2.2

private theorem WallLimit.noShort_above (hR : presents (· ≤ 2) false rows) {L base d : Ord}
    (hL : WallLimit rows L) (hbd : base < d) (hdt : d < base + coreBound)
    (hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q)) :
    ¬ rows 2 L d := by
  intro h2
  let δ := d - base
  have hbd_eq : base + δ = d := Ordinal.add_sub_cancel_of_le hbd.le
  have hδ_lt : δ < coreBound := by rw [← add_lt_add_iff_left base, hbd_eq]; exact hdt
  obtain ⟨H, hHmem, hδH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound hδ_lt
  obtain ⟨c, hc, hHc⟩ := hHmem
  have hval : valueIs rows 2 c (RnCarlson313.value c) :=
    RnCarlson313.transfer (fun k hk x y _ hy => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact hR.1 x y
      · rw [(RnWilken313.agree hR).1]; exact (RnCoreConverse313.agreement x y hy).1
      · rw [(RnWilken313.agree hR).2]; exact (RnCoreConverse313.agreement x y hy).2) hc
  have hH_lt_core : RnCarlson313.value c < coreBound := by
    rw [hHc]
    exact RnKappaIndex.canonical_lt_coreBound
      ⟨H, by rw [RnKappaIndex.canonicalRange_two_eq]; exact ⟨c, hc, hHc⟩⟩
  have h1_mem : (1 : Ord) ∈ RnUnmarkedCore313.unmarkedMaxima := by
    rw [← RnKappaIndex.canonicalRange_two_eq]
    exact (RnKappaIndex.mem_canonicalRange_iff hR).2
      ⟨one_lt_coreBound, by simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)⟩
  have h1_wall : HardWall rows 1 := by
    simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)
  obtain ⟨g0, hg0_cov, hg0_max⟩ := hval.1
  let n := size c
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hval0 : RnCarlson313.value c = 0 := by
      have hge := hg0_max.1
      obtain ⟨i, hi⟩ := hge
      exact absurd i.isLt (by omega)
    rw [hHc] at hval0
    have hδ0 : 0 < δ := by rw [← add_lt_add_iff_left base, add_zero, hbd_eq]; exact hbd
    exact (hδ0.trans_le hδH).ne' hval0
  let P : Fin n → Fin n → Prop := fun i j => rel c 1 i.val j.val
  let Q : Fin n → Fin n → Prop := fun i j => rel c 2 i.val j.val
  have h2w : Alexander313.Wilken.PureRelations.R2 L d := by rwa [(RnWilken313.agree hR).2] at h2
  have hcof : ∀ w < L, ∃ Y : Finset Ord, (∀ y ∈ Y, w < y ∧ y < L) ∧
      ∃ hcard : (∅ ∪ Y).card = n,
        ∀ i j : Fin n,
          (P i j → Alexander313.Wilken.PureRelations.R1
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) ∧
          (Q i j → Alexander313.Wilken.PureRelations.R2
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) := by
    intro w hw
    obtain ⟨W, hW, hWc, hww, hW2⟩ := hL.cofinal w hw
    let f : Fin n → Ord := fun i => W + (1 + g0 i)
    have hf_mono : StrictMono f := fun i j hij =>
      (add_lt_add_iff_left W).2 ((add_lt_add_iff_left 1).2 (hg0_cov.1 hij))
    let Y := Finset.univ.image f
    refine ⟨Y, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨i, -, rfl⟩
      have h1g_pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
      have hgi_lt : g0 i < coreBound := (hg0_max.2 ⟨i, rfl⟩).trans_lt hH_lt_core
      have h1g_lt : 1 + g0 i < coreBound :=
        RnUnmarkedCore313.add_lt_coreBound_of_hardWall h1_mem hgi_lt
      refine ⟨hww.trans (lt_add_of_pos_right W h1g_pos), ?_⟩
      have hstep : W + (1 + g0 i) < W * 2 := by
        rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
        exact (add_lt_add_iff_left W).2 (h1g_lt.trans_le hWc)
      exact hstep.trans hW2
    · have hcard : (∅ ∪ Y).card = n := by
        simp [Y, Finset.card_image_of_injective _ hf_mono.injective]
      refine ⟨hcard, fun i j => ?_⟩
      have hev : ∀ t : Fin n, (∅ ∪ Y).orderEmbOfFin hcard t = f t := fun t => by
        have := Finset.orderEmbOfFin_unique hcard (f := f) (fun s => by simp [Y]) hf_mono
        exact (congrArg (fun e => e t) this).symm
      rw [hev i, hev j, ← (RnWilken313.agree hR).1, ← (RnWilken313.agree hR).2]
      constructor
      · intro hP
        have hr := hg0_cov.2 1 (by decide) i j hP
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(hW.shift hR h1pos h1le).1,
          RnSerialCalibration.shift_row hR h1_wall (Or.inl rfl) hle]
        exact hr
      · intro hQ
        have hr := hg0_cov.2 2 le_rfl i j hQ
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(hW.shift hR h1pos h1le).2,
          RnSerialCalibration.shift_row hR h1_wall (Or.inr rfl) hle]
        exact hr
  obtain ⟨Y, hY, hcard, hrel⟩ :=
    RnSignedCovering313.cofinal h2w ∅ (fun _ h => absurd h (by simp)) n P Q hcof base hbd
  let emb := (∅ ∪ Y).orderEmbOfFin hcard
  have hemb_mem : ∀ i : Fin n, emb i ∈ Y := fun i =>
    (Finset.mem_union.1 ((∅ ∪ Y).orderEmbOfFin_mem hcard i)).resolve_left (by simp)
  let g1 : Fin n → Ord := fun i => emb i - base
  have hg1_cov : covers rows 2 c g1 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hbi : base < emb i := (hY _ (hemb_mem i)).1
      exact RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hij)
    · intro k hk i j hrel_c
      have hbi : base < emb i := (hY _ (hemb_mem i)).1
      have hbj : base < emb j := (hY _ (hemb_mem j)).1
      have hdj : emb j < d := (hY _ (hemb_mem j)).2
      have hei : base + g1 i = emb i := Ordinal.add_sub_cancel_of_le hbi.le
      have hej : base + g1 j = emb j := Ordinal.add_sub_cancel_of_le hbj.le
      have hgi0 : 0 < g1 i := by rw [← add_lt_add_iff_left base, add_zero, hei]; exact hbi
      have hgij : g1 i ≤ g1 j := by
        have hij : i ≤ j := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · have hr := hg0_cov.2 0 (by decide) i j hrel_c
            rw [hR.1] at hr
            exact hg0_cov.1.le_iff_le.1 hr
          · have hr := hg0_cov.2 1 (by decide) i j hrel_c
            exact hg0_cov.1.le_iff_le.1 (rows_le hR (by decide) hr)
          · have hr := hg0_cov.2 2 le_rfl i j hrel_c
            exact hg0_cov.1.le_iff_le.1 (rows_le hR (by decide) hr)
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hlt)).le
      have hsh := shift_of_const_on hR hgi0 hgij fun u hu p q hp hp' hq hq' =>
        hC u hu p q hp (hp'.trans_lt (hej ▸ hdj)) hq (hq'.trans_lt (hej ▸ hdj))
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · rw [hR.1]; exact hgij
      · rw [← hsh.1, hei, hej, (RnWilken313.agree hR).1]; exact (hrel i j).1 hrel_c
      · rw [← hsh.2, hei, hej, (RnWilken313.agree hR).2]; exact (hrel i j).2 hrel_c
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ g1 hne_fin
  have hge : RnCarlson313.value c ≤ g1 m := by
    have hmax : IsGreatest (Set.range g1) (g1 m) :=
      ⟨⟨m, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hm i (Finset.mem_univ i)⟩
    exact hval.2 ⟨g1, hg1_cov, hmax⟩
  have hlt : g1 m < δ := by
    rw [← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le (hY _ (hemb_mem m)).1.le, hbd_eq]
    exact (hY _ (hemb_mem m)).2
  rw [hHc] at hge
  exact hlt.not_ge (hδH.trans hge)

/-- Universal `rows 2 L (L + (T' - L') + coreBound)` transfer for any `WallLimit rows L` and
earlier `ShiftWall` `T'` with `L' ≤ T'` and `T' + coreBound < L`. -/
private theorem WallLimit.rowTwo_of_prefix_iso (hR : presents (· ≤ 2) false rows)
    {L L' T' : Ord} (hL : WallLimit rows L)
    (hL'_pos : 0 < L') (hL'_le_T' : L' ≤ T') (hT'_lt : T' + coreBound < L)
    (hT'_wall : ShiftWall rows T')
    (hL'_rowOne : ∀ {y}, L' ≤ y → rows 1 L' y)
    (hL'_const : ∀ {u p q}, u < L' → L' ≤ p → L' ≤ q → (rows 1 u p ↔ rows 1 u q))
    (hL'_noCross : ∀ {u z}, u < L' → L' ≤ z → ¬ rows 2 u z)
    (hL'_no_above : ∀ {u z}, L' < u → u ≤ T' → T' < z → ¬ rows 1 u z)
    (hL_no_above : ∀ {u z}, L < u → u ≤ L + (T' - L') → L + (T' - L') < z → ¬ rows 1 u z)
    (hno_inner2 : ∀ {d}, 0 < d → d < coreBound → ¬ rows 2 L (L + (T' - L') + d))
    (hblk : ∀ {a b}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (L + (T' - L') + a) (L + (T' - L') + b) ↔ rows 1 a b) ∧
      (rows 2 (L + (T' - L') + a) (L + (T' - L') + b) ↔ rows 2 a b))
    (hiso : ∀ {α β}, α < β → β < (T' - L') + coreBound →
      (rows 1 (L + α) (L + β) ↔ rows 1 (L' + α) (L' + β)) ∧
      (rows 2 (L + α) (L + β) ↔ rows 2 (L' + α) (L' + β))) :
    rows 2 L (L + (T' - L') + coreBound) := by
  let Δ := T' - L'
  let base := L + Δ
  let top := base + coreBound
  have hΔ_eq : L' + Δ = T' := Ordinal.add_sub_cancel_of_le hL'_le_T'
  have hL_le_base : L ≤ base := le_self_add
  have hL_rowOne : ∀ {y}, L ≤ y → rows 1 L y := fun hy => hL.rowOne_all hR hy
  rw [(RnWilken313.agree hR).2]
  refine R2_of_finiteExtensionReflection L top (hL_le_base.trans le_self_add) fun F hF => ?_
  let S : Finset Ord := insert (T' + coreBound) (F.filter (· < L))
  have hS_lt : ∀ x ∈ S, x < L := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact hT'_lt
    · exact (Finset.mem_filter.1 hx').2
  obtain ⟨W, hW, _, hSW, hW2⟩ := hL.cofinal_finset S hS_lt
  have hW_lt_L : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  have hT'_core_lt_W : T' + coreBound < W := hSW _ (Finset.mem_insert_self _ _)
  have hW_top_lt : W + (T' + coreBound) < L := by
    have hsum : W + (T' + coreBound) < W * 2 := by
      rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
      exact (add_lt_add_iff_left W).2 hT'_core_lt_W
    exact hsum.trans hW2
  have hm : ∀ x ∈ F.filter (· < L), x < W := fun x hx => hSW x (Finset.mem_insert_of_mem hx)
  let fold : Ord → Ord := fun x => if x < L then x else W + (L' + (x - L))
  have hfold_lt : ∀ x ∈ F, fold x < L := fun x hx => by
    dsimp only [fold]
    split_ifs with hxL
    · exact hxL
    · have hLx : L ≤ x := not_lt.1 hxL
      have hsub : x - L < Δ + coreBound := by
        rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hLx, ← add_assoc]
        exact hF x hx
      have hL'_lt : L' + (x - L) < T' + coreBound := by
        rw [← hΔ_eq, add_assoc]
        exact (add_lt_add_iff_left L').2 hsub
      exact ((add_lt_add_iff_left W).2 hL'_lt).trans hW_top_lt
  have hfold_pres : PreservesPattern F fold := by
    refine preservesPattern_of_lt hR fun x hx y hy hxy => ?_
    rcases lt_or_ge x L with hxL | hLx
    · have hxW : x < W := hm x (Finset.mem_filter.2 ⟨hx, hxL⟩)
      rcases lt_or_ge y L with hyL | hLy
      · simp only [fold, if_pos hxL, if_pos hyL]; exact ⟨hxy, trivial, trivial⟩
      · simp only [fold, if_pos hxL, if_neg (not_lt.2 hLy)]
        have hWlt : W < W + (L' + (y - L)) :=
          lt_add_of_pos_right W (hL'_pos.trans_le le_self_add)
        have hWlt_y : W < y := hW_lt_L.trans_le hLy
        exact ⟨hxW.trans hWlt, (hW x hxW.le).1 _ _ hWlt hWlt_y,
          iff_of_false ((hW x hxW.le).2 _ hWlt) ((hW x hxW.le).2 _ hWlt_y)⟩
    · have hLy : L ≤ y := hLx.trans hxy.le
      simp only [fold, if_neg (not_lt.2 hLx), if_neg (not_lt.2 hLy)]
      let α := x - L
      let β := y - L
      have hx_eq : L + α = x := Ordinal.add_sub_cancel_of_le hLx
      have hy_eq : L + β = y := Ordinal.add_sub_cancel_of_le hLy
      have hαβ : α < β := by rw [← add_lt_add_iff_left L, hx_eq, hy_eq]; exact hxy
      have hβtop : β < Δ + coreBound := by
        rw [← add_lt_add_iff_left L, ← add_assoc, hy_eq]; exact hF y hy
      have hL'α_pos : 0 < L' + α := hL'_pos.trans_le le_self_add
      have hL'_lt : L' + α < L' + β := (add_lt_add_iff_left L').2 hαβ
      have hsh := hW.shift hR hL'α_pos hL'_lt.le
      have hiso' := hiso hαβ hβtop
      rw [hx_eq, hy_eq] at hiso'
      exact ⟨(add_lt_add_iff_left W).2 hL'_lt, hsh.1.trans hiso'.1.symm, hsh.2.trans hiso'.2.symm⟩
  refine ⟨fold, hfold_lt, fun x _ h => if_pos h, hfold_pres, ?_⟩
  intro G hG hinc
  let WT : Ord := W + T'
  have hWT_wall : ShiftWall rows WT := hW.add hR hT'_wall
  let D : Finset Ord := insert 0 ((G.filter (WT ≤ ·)).image (fun x => x - WT))
  have hD0 : (0 : Ord) ∈ D := Finset.mem_insert_self _ _
  have hDm : ∀ x ∈ G, WT ≤ x → x - WT ∈ D := fun x hx hWTx =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hWTx⟩))
  have hD_lt : ∀ d ∈ D, d < L := by
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd'
    · exact hL.pos
    · rcases Finset.mem_image.1 hd' with ⟨x, hx, rfl⟩
      exact (Ordinal.sub_le.2 le_add_self).trans_lt (hG x (Finset.mem_filter.1 hx).1)
  have hcL : coreBound ≤ L := hL.coreBound_le
  have hr1 : rows 1 coreBound L := coreBound_rowOne_all hR hcL
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at hr1
  obtain ⟨p, hp_lt, hp_fix, hp_pres⟩ := hr1.2 D hD_lt
  have hp0 : p 0 = 0 := hp_fix 0 hD0 coreBound_pos
  let unf : Ord → Ord := fun x =>
    if x < W + L' then x
    else if x ≤ WT then L + (x - (W + L'))
    else base + p (x - WT)
  have hunf_lt : ∀ x ∈ G, unf x < top := fun x hx => by
    dsimp only [unf]
    split_ifs with h1 h2
    · exact (hG x hx).trans (hL_le_base.trans_lt (lt_add_of_pos_right base coreBound_pos))
    · have hsub : x - (W + L') ≤ Δ := by
        rw [← add_le_add_iff_left (W + L'), Ordinal.add_sub_cancel_of_le (not_lt.1 h1),
          add_assoc, hΔ_eq]
        exact h2
      exact ((add_le_add_iff_left L).2 hsub).trans_lt (lt_add_of_pos_right base coreBound_pos)
    · exact (add_lt_add_iff_left base).2 (hp_lt _ (hDm x hx (not_le.1 h2).le))
  have hunf_fix : ∀ x ∈ F, unf (fold x) = x := fun x hx => by
    by_cases hxL : x < L
    · have hxW : x < W := hm x (Finset.mem_filter.2 ⟨hx, hxL⟩)
      have hxWL : x < W + L' := hxW.trans (lt_add_of_pos_right W hL'_pos)
      simp only [fold, if_pos hxL, unf, if_pos hxWL]
    · have hxl : L ≤ x := not_lt.1 hxL
      have hfx : fold x = W + L' + (x - L) := by simp only [fold, if_neg hxL, add_assoc]
      have hfx_ge : W + L' ≤ fold x := by rw [hfx]; exact le_self_add
      dsimp only [unf]
      rw [if_neg (not_lt.2 hfx_ge)]
      by_cases hfx_le : fold x ≤ WT
      · rw [if_pos hfx_le, hfx, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hxl]
      · rw [if_neg hfx_le]
        have hWT_lt : WT < fold x := not_le.1 hfx_le
        have hbase_lt : base < x := by
          have h1 : W + L' + Δ = WT := by simp only [WT, add_assoc, hΔ_eq]
          rw [← h1, hfx] at hWT_lt
          have h2 := (add_lt_add_iff_left (W + L')).1 hWT_lt
          have h3 := (add_lt_add_iff_left L).2 h2
          rwa [Ordinal.add_sub_cancel_of_le hxl] at h3
        have hsub_eq : fold x - WT = x - base := by
          have h1 : WT + (x - base) = fold x := by
            rw [hfx]
            calc WT + (x - base)
                = (W + L' + Δ) + (x - base) := by simp only [WT, add_assoc, hΔ_eq]
              _ = W + L' + (Δ + (x - base)) := by rw [add_assoc]
              _ = W + L' + (x - L) := by
                    congr 1
                    apply add_left_cancel (a := L)
                    rw [← add_assoc]
                    change base + (x - base) = L + (x - L)
                    rw [Ordinal.add_sub_cancel_of_le hbase_lt.le, Ordinal.add_sub_cancel_of_le hxl]
          rw [← h1, Ordinal.add_sub_cancel]
        have hsub_lt : fold x - WT < coreBound := by
          rw [hsub_eq, ← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le hbase_lt.le]
          exact hF x hx
        rw [hp_fix _ (hDm _ (hinc x hx) hWT_lt.le) hsub_lt, hsub_eq,
          Ordinal.add_sub_cancel_of_le hbase_lt.le]
  have hcross_R1 : ∀ {x z w : Ord}, x < W + L' → W + L' ≤ z → L ≤ w →
      (rows 1 x w ↔ rows 1 x z) ∧ (rows 2 x w ↔ rows 2 x z) := by
    intro x z w hx hz hw
    have hWL_lt_w : W + L' < w :=
      ((add_lt_add_iff_left W).2
        (hL'_le_T'.trans_lt (lt_add_of_pos_right T' coreBound_pos))).trans
        (hW_top_lt.trans_le hw)
    rcases le_or_gt x W with hxW | hWx_lt
    · have hWz : W < z := (lt_add_of_pos_right W hL'_pos).trans_le hz
      have hWw : W < w := (lt_add_of_pos_right W hL'_pos).trans hWL_lt_w
      exact ⟨(hW x hxW).1 w z hWw hWz,
        iff_of_false ((hW x hxW).2 w hWw) ((hW x hxW).2 z hWz)⟩
    · let a := x - W
      have hWa : W + a = x := Ordinal.add_sub_cancel_of_le hWx_lt.le
      have ha0 : 0 < a := by rw [← add_lt_add_iff_left W, add_zero, hWa]; exact hWx_lt
      have haL : a < L' := by rw [← add_lt_add_iff_left W, hWa]; exact hx
      have hW_le_z : W ≤ z := le_self_add.trans hz
      have hW_le_w : W ≤ w := le_self_add.trans hWL_lt_w.le
      let z' := z - W
      let w' := w - W
      have hz' : W + z' = z := Ordinal.add_sub_cancel_of_le hW_le_z
      have hw' : W + w' = w := Ordinal.add_sub_cancel_of_le hW_le_w
      have hLz' : L' ≤ z' := by rw [← add_le_add_iff_left W, hz']; exact hz
      have hLw' : L' ≤ w' := by rw [← add_le_add_iff_left W, hw']; exact hWL_lt_w.le
      have shw := hW.shift hR ha0 (haL.le.trans hLw')
      have shz := hW.shift hR ha0 (haL.le.trans hLz')
      rw [hWa, hw'] at shw; rw [hWa, hz'] at shz
      exact ⟨(shw.1.trans (hL'_const haL hLw' hLz')).trans shz.1.symm,
        iff_of_false (fun r => hL'_noCross haL hLw' (shw.2.1 r))
          (fun r => hL'_noCross haL hLz' (shz.2.1 r))⟩
  have hunf_ge_L : ∀ {y : Ord}, y ∈ G → W + L' ≤ y → L ≤ unf y := fun _ hyl => by
    dsimp only [unf]
    rw [if_neg (not_lt.2 hyl)]
    split_ifs
    · exact le_self_add
    · exact hL_le_base.trans le_self_add
  have hunf_pres : PreservesPattern G unf := by
    apply preservesPattern_of_lt hR
    intro x hx y hy hxy
    by_cases hx1 : x < W + L'
    · by_cases hy1 : y < W + L'
      · simp only [unf, if_pos hx1, if_pos hy1]; exact ⟨hxy, trivial, trivial⟩
      · have hyl : W + L' ≤ y := not_lt.1 hy1
        have hge := hunf_ge_L hy hyl
        have hlt' : x < unf y := (hG x hx).trans_le hge
        have hcr := hcross_R1 hx1 hyl hge
        simp only [unf, if_pos hx1]
        exact ⟨hlt', hcr.1, hcr.2⟩
    · have hxl : W + L' ≤ x := not_lt.1 hx1
      have hyl : W + L' ≤ y := hxl.trans hxy.le
      have hy1 : ¬ y < W + L' := not_lt.2 hyl
      by_cases hx2 : x ≤ WT
      · by_cases hy2 : y ≤ WT
        · simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_pos hy2]
          have hαβ : x - (W + L') < y - (W + L') := RnAnFamily.sub_lt_sub_of_le hxl hxy
          have hβΔ : y - (W + L') ≤ Δ := by
            rw [← add_le_add_iff_left (W + L'), Ordinal.add_sub_cancel_of_le hyl, add_assoc, hΔ_eq]
            exact hy2
          have hβtop : y - (W + L') < Δ + coreBound :=
            hβΔ.trans_lt (lt_add_of_pos_right Δ coreBound_pos)
          have hL'x : W + (L' + (x - (W + L'))) = x := by
            rw [← add_assoc]; exact Ordinal.add_sub_cancel_of_le hxl
          have hL'y : W + (L' + (y - (W + L'))) = y := by
            rw [← add_assoc]; exact Ordinal.add_sub_cancel_of_le hyl
          have hL'α_pos : 0 < L' + (x - (W + L')) := hL'_pos.trans_le le_self_add
          have hL'_le : L' + (x - (W + L')) ≤ L' + (y - (W + L')) :=
            (add_le_add_iff_left L').2 hαβ.le
          have hsh := hW.shift hR hL'α_pos hL'_le
          rw [hL'x, hL'y] at hsh
          have hiso' := hiso hαβ hβtop
          exact ⟨(add_lt_add_iff_left L).2 hαβ, hiso'.1.trans hsh.1.symm, hiso'.2.trans hsh.2.symm⟩
        · have hyWT : WT < y := not_le.1 hy2
          simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_neg hy2]
          have hsub_pos : 0 < y - WT := by
            rw [← add_lt_add_iff_left WT, add_zero, Ordinal.add_sub_cancel_of_le hyWT.le]; exact hyWT
          have hp_pos : 0 < p (y - WT) := by
            rw [← hp0]; exact (hp_pres.2.1 0 hD0 _ (hDm y hy hyWT.le)).2 hsub_pos
          have hp_lt_c : p (y - WT) < coreBound := hp_lt _ (hDm y hy hyWT.le)
          have hα_le : x - (W + L') ≤ Δ := by
            rw [← add_le_add_iff_left (W + L'), Ordinal.add_sub_cancel_of_le hxl, add_assoc, hΔ_eq]
            exact hx2
          have hlt' : L + (x - (W + L')) < base + p (y - WT) :=
            ((add_le_add_iff_left L).2 hα_le).trans_lt (lt_add_of_pos_right base hp_pos)
          rcases hxl.eq_or_lt with rfl | hxl_lt
          · simp only [Ordinal.sub_self, add_zero] at hlt' ⊢
            have h1_L : rows 1 L (base + p (y - WT)) :=
              hL_rowOne (hL_le_base.trans le_self_add)
            have h1_R : rows 1 (W + L') y := by
              have hW_le_y : W ≤ y := le_self_add.trans hyl
              have hy' : W + (y - W) = y := Ordinal.add_sub_cancel_of_le hW_le_y
              have hL'y' : L' ≤ y - W := by rw [← add_le_add_iff_left W, hy']; exact hyl
              rw [← hy']; exact (hW.shift hR hL'_pos hL'y').1.2 (hL'_rowOne hL'y')
            have h2_L : ¬ rows 2 L (base + p (y - WT)) := hno_inner2 hp_pos hp_lt_c
            have h2_R : ¬ rows 2 (W + L') y := (hWT_wall (W + L') hx2).2 y hyWT
            exact ⟨hlt', iff_of_true h1_L h1_R, iff_of_false h2_L h2_R⟩
          · have hα_pos : 0 < x - (W + L') := by
              rw [← add_lt_add_iff_left (W + L'), add_zero, Ordinal.add_sub_cancel_of_le hxl]
              exact hxl_lt
            have h1_L : ¬ rows 1 (L + (x - (W + L'))) (base + p (y - WT)) :=
              hL_no_above (lt_add_of_pos_right L hα_pos) ((add_le_add_iff_left L).2 hα_le)
                (lt_add_of_pos_right base hp_pos)
            have h1_R : ¬ rows 1 x y := by
              have hW_le_x : W ≤ x := le_self_add.trans hxl
              have hW_le_y : W ≤ y := le_self_add.trans hyl
              let x' := x - W; let y' := y - W
              have hx' : W + x' = x := Ordinal.add_sub_cancel_of_le hW_le_x
              have hy' : W + y' = y := Ordinal.add_sub_cancel_of_le hW_le_y
              have hL'x' : L' < x' := by rw [← add_lt_add_iff_left W, hx']; exact hxl_lt
              have hx'T' : x' ≤ T' := by rw [← add_le_add_iff_left W, hx']; exact hx2
              have hT'y' : T' < y' := by rw [← add_lt_add_iff_left W, hy']; exact hyWT
              intro h1xy
              exact hL'_no_above hL'x' hx'T' hT'y'
                ((hW.shift hR (hL'_pos.trans hL'x') (hx'T'.trans hT'y'.le)).1.1 (by rwa [hx', hy']))
            exact ⟨hlt', iff_of_false h1_L h1_R,
              iff_of_false (fun r => h1_L (rows2_rows1 hR r)) (fun r => h1_R (rows2_rows1 hR r))⟩
      · have hxWT : WT < x := not_le.1 hx2
        have hyWT : WT < y := hxWT.trans hxy
        have hy2 : ¬ y ≤ WT := not_le.2 hyWT
        simp only [unf, if_neg hx1, if_neg hy1, if_neg hx2, if_neg hy2]
        let dx := x - WT; let dy := y - WT
        have hdx_eq : WT + dx = x := Ordinal.add_sub_cancel_of_le hxWT.le
        have hdy_eq : WT + dy = y := Ordinal.add_sub_cancel_of_le hyWT.le
        have hdx0 : 0 < dx := by rw [← add_lt_add_iff_left WT, add_zero, hdx_eq]; exact hxWT
        have hdxy : dx < dy := RnAnFamily.sub_lt_sub_of_le hxWT.le hxy
        have hdxD : dx ∈ D := hDm x hx hxWT.le
        have hdyD : dy ∈ D := hDm y hy hyWT.le
        have hpx0 : 0 < p dx := by rw [← hp0]; exact (hp_pres.2.1 0 hD0 dx hdxD).2 hdx0
        have hpxy : p dx < p dy := (hp_pres.2.1 dx hdxD dy hdyD).2 hdxy
        have hpyB : p dy < coreBound := hp_lt dy hdyD
        have hsh_L := hblk hpx0 hpxy.le hpyB
        have hsh_R := hWT_wall.shift hR hdx0 hdxy.le
        rw [hdx_eq, hdy_eq] at hsh_R
        have hr1_p : rows 1 (p dx) (p dy) ↔ rows 1 dx dy := by
          rw [(RnWilken313.agree hR).1]; exact hp_pres.2.2.1 dx hdxD dy hdyD
        have hr2_p : rows 2 (p dx) (p dy) ↔ rows 2 dx dy := by
          rw [(RnWilken313.agree hR).2]; exact hp_pres.2.2.2 dx hdxD dy hdyD
        exact ⟨(add_lt_add_iff_left base).2 hpxy,
          hsh_L.1.trans (hr1_p.trans hsh_R.1.symm), hsh_L.2.trans (hr2_p.trans hsh_R.2.symm)⟩
  exact ⟨unf, hunf_lt, hunf_fix, hunf_pres⟩

/-! ### 4. Uniform transfinite `Stage rows α` for every `α < ε₀` -/

private theorem nfBelow_self {a : ONote} (ha : ONote.NF a) : ONote.NFBelow a a.repr := by
  cases a with
  | zero => exact ONote.NFBelow.zero
  | oadd e n c =>
      rcases ha with ⟨_, hnf⟩
      cases hnf with
      | oadd' he hc _ =>
          have he_lt : e.repr < (ONote.oadd e n c).repr := by
            have h1 : e.repr < ω ^ e.repr := lt_opow_of_lt_eps0 (RnLowChains.note_repr_lt_epsilon e)
            have h2 : ω ^ e.repr ≤ ω ^ e.repr * (n : ℕ) :=
              Ordinal.le_mul_left _ (by rw [← Nat.cast_zero]; exact Nat.cast_lt.2 n.pos)
            exact h1.trans_le (h2.trans le_self_add)
          exact ONote.NFBelow.oadd' he hc he_lt

/-- Upper bound `(principalSum b).repr < ω ^ e` whenever `ONote.NFBelow b e`. -/
private theorem principalSum_lt_opow_of_nfBelow :
    ∀ {b : ONote} {e : Ord}, ONote.NFBelow b e → (R1Calculator.principalSum b).repr < ω ^ e := by
  intro b
  induction b with
  | zero =>
      intro e _
      simpa [R1Calculator.principalSum, ONote.repr] using Ordinal.opow_pos e omega0_pos
  | oadd c m r ihc ihr =>
      intro e hnf
      cases hnf with
      | oadd' hc hr hce =>
          have hc_nf : ONote.NF c := ⟨_, hc⟩
          have hpc : (R1Calculator.principalSum c).repr < ω ^ c.repr := ihc (nfBelow_self hc_nf)
          have hbase_lt : ω ^ c.repr + (R1Calculator.principalSum c).repr < ω ^ c.repr * 2 := by
            rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
            exact (add_lt_add_iff_left _).2 hpc
          have hmul_lt : (ω ^ c.repr + (R1Calculator.principalSum c).repr) * (m : ℕ) < ω ^ e := by
            calc (ω ^ c.repr + (R1Calculator.principalSum c).repr) * (m : ℕ)
                ≤ (ω ^ c.repr * 2) * (m : ℕ) := mul_le_mul_left hbase_lt.le _
              _ = ω ^ c.repr * ((2 * (m : ℕ) : ℕ) : Ord) := by rw [mul_assoc]; push_cast; rfl
              _ < ω ^ c.repr * ω :=
                  mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (2 * (m : ℕ)))
                    (Ordinal.opow_pos _ omega0_pos)
              _ = ω ^ (c.repr + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one]
              _ ≤ ω ^ e := (Ordinal.isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt hce)
          have hpr : (R1Calculator.principalSum r).repr < ω ^ e := ihr (hr.mono hce.le)
          rw [R1Calculator.principalSum_step_repr m ⟨e, ONote.NFBelow.oadd' hc hr hce⟩]
          exact Ordinal.isPrincipal_add_omega0_opow e hmul_lt hpr

/-- `principalSum` is strictly monotone on normal-form `ONote`s. -/
private theorem principalSum_lt_of_lt :
    ∀ {a b : ONote}, ONote.NF a → ONote.NF b → a.repr < b.repr →
      (R1Calculator.principalSum a).repr < (R1Calculator.principalSum b).repr := by
  intro a
  induction a with
  | zero =>
      intro b _ hb hab
      cases b with
      | zero => simp [ONote.repr] at hab
      | oadd e2 n2 c2 =>
          rw [R1Calculator.principalSum_step_repr n2 hb]
          have hpos : (0 : Ord) < (ω ^ e2.repr + (R1Calculator.principalSum e2).repr) * (n2 : ℕ) :=
            mul_pos ((Ordinal.opow_pos _ omega0_pos).trans_le le_self_add)
              (by rw [← Nat.cast_zero]; exact Nat.cast_lt.2 n2.pos)
          simpa [R1Calculator.principalSum, ONote.repr] using hpos.trans_le le_self_add
  | oadd e1 n1 c1 _ ihc1 =>
      intro b ha hb hab
      cases b with
      | zero => simp [ONote.repr] at hab
      | oadd e2 n2 c2 =>
          rcases ha with ⟨o1, ha'⟩
          cases ha' with
          | oadd' he1 hc1 ho1 =>
              rcases hb with ⟨o2, hb'⟩
              cases hb' with
              | oadd' he2 hc2 ho2 =>
                  have ha_nf : ONote.NF (.oadd e1 n1 c1) := ⟨o1, ONote.NFBelow.oadd' he1 hc1 ho1⟩
                  have hb_nf : ONote.NF (.oadd e2 n2 c2) := ⟨o2, ONote.NFBelow.oadd' he2 hc2 ho2⟩
                  rcases lt_trichotomy e1.repr e2.repr with he_lt | he_eq | he_gt
                  · have hbel : ONote.NFBelow (ONote.oadd e1 n1 c1) e2.repr :=
                      ONote.NFBelow.oadd' he1 hc1 he_lt
                    have hlt_pow := principalSum_lt_opow_of_nfBelow hbel
                    have hle_b : ω ^ e2.repr ≤ (R1Calculator.principalSum (.oadd e2 n2 c2)).repr := by
                      rw [R1Calculator.principalSum_step_repr n2 hb_nf]
                      have h1 : ω ^ e2.repr ≤ ω ^ e2.repr + (R1Calculator.principalSum e2).repr := le_self_add
                      have h2 : ω ^ e2.repr + (R1Calculator.principalSum e2).repr ≤
                          (ω ^ e2.repr + (R1Calculator.principalSum e2).repr) * (n2 : ℕ) :=
                        Ordinal.le_mul_left _ (by rw [← Nat.cast_zero]; exact Nat.cast_lt.2 n2.pos)
                      exact (h1.trans h2).trans le_self_add
                    exact hlt_pow.trans_le hle_b
                  · haveI : ONote.NF e1 := ⟨_, he1⟩
                    haveI : ONote.NF e2 := ⟨_, he2⟩
                    have he_note : e1 = e2 := ONote.repr_inj.1 he_eq
                    subst he_note
                    rcases lt_trichotomy (n1 : ℕ) (n2 : ℕ) with hn_lt | hn_eq | hn_gt
                    · have hpc1 : (R1Calculator.principalSum c1).repr < ω ^ e1.repr :=
                        principalSum_lt_opow_of_nfBelow hc1
                      rw [R1Calculator.principalSum_step_repr n1 ha_nf,
                          R1Calculator.principalSum_step_repr n2 hb_nf]
                      set B := ω ^ e1.repr + (R1Calculator.principalSum e1).repr
                      have h1 : B * (n1 : ℕ) + (R1Calculator.principalSum c1).repr <
                          B * ((n1 : ℕ) + 1 : ℕ) := by
                        rw [Nat.cast_add, Nat.cast_one, mul_add_one]
                        exact (add_lt_add_iff_left _).2 (hpc1.trans_le le_self_add)
                      have h2 : B * ((n1 : ℕ) + 1 : ℕ) ≤ B * (n2 : ℕ) :=
                        mul_le_mul_right (Nat.cast_le.2 (Nat.succ_le_of_lt hn_lt)) B
                      exact h1.trans_le (h2.trans le_self_add)
                    · have hn_eq' : n1 = n2 := PNat.eq hn_eq
                      subst hn_eq'
                      have hc_lt : c1.repr < c2.repr := by
                        simp only [ONote.repr] at hab
                        exact (add_lt_add_iff_left _).1 hab
                      rw [R1Calculator.principalSum_step_repr n1 ha_nf,
                          R1Calculator.principalSum_step_repr n1 hb_nf]
                      exact (add_lt_add_iff_left _).2 (ihc1 ⟨_, hc1⟩ ⟨_, hc2⟩ hc_lt)
                    · exfalso
                      simp only [ONote.repr] at hab
                      have h1 : ω ^ e1.repr * (n2 : ℕ) + c2.repr <
                          ω ^ e1.repr * ((n2 : ℕ) + 1 : ℕ) := by
                        rw [Nat.cast_add, Nat.cast_one, mul_add_one]
                        exact (add_lt_add_iff_left _).2 hc2.repr_lt
                      have h2 : ω ^ e1.repr * ((n2 : ℕ) + 1 : ℕ) ≤ ω ^ e1.repr * (n1 : ℕ) :=
                        mul_le_mul_right (Nat.cast_le.2 (Nat.succ_le_of_lt hn_gt)) _
                      exact hab.not_ge ((h1.le.trans h2).trans le_self_add)
                  · exfalso
                    have hbel : ONote.NFBelow (ONote.oadd e2 n2 c2) e1.repr :=
                      ONote.NFBelow.oadd' he2 hc2 he_gt
                    have hge : ω ^ e1.repr ≤ (ONote.oadd e1 n1 c1).repr := by
                      simp only [ONote.repr]
                      exact (Ordinal.le_mul_left _
                        (by rw [← Nat.cast_zero]; exact Nat.cast_lt.2 n1.pos)).trans le_self_add
                    exact hab.not_ge (hbel.repr_lt.le.trans hge)

private theorem le_of_principalSum_le {a b : ONote} (ha : ONote.NF a) (hb : ONote.NF b)
    (h : (R1Calculator.principalSum a).repr ≤ (R1Calculator.principalSum b).repr) :
    a.repr ≤ b.repr := by
  by_contra hlt
  exact h.not_gt (principalSum_lt_of_lt hb ha (not_le.1 hlt))

/-- If `δ ≤ (lastExponent a).repr` for a nonzero normal-form `a`, then `ω ^ δ` left-divides `a.repr`. -/
private theorem dvd_of_le_lastExponent :
    ∀ {a : ONote}, ONote.NF a → a ≠ .zero → ∀ {δ : Ord}, δ ≤ (R1Calculator.lastExponent a).repr →
      ∃ q : Ord, a.repr = ω ^ δ * q := by
  intro a
  induction a with
  | zero => intro _ h0; exact absurd rfl h0
  | oadd e n b _ ihb =>
      intro hnf _ δ hδ
      rcases hnf with ⟨_, hnf'⟩
      cases hnf' with
      | oadd' _ hb _ =>
          cases b with
          | zero =>
              simp only [R1Calculator.lastExponent] at hδ
              refine ⟨ω ^ (e.repr - δ) * (n : ℕ), ?_⟩
              simp only [ONote.repr, add_zero, ← mul_assoc, ← Ordinal.opow_add,
                Ordinal.add_sub_cancel_of_le hδ]
          | oadd e' n' b' =>
              have hb_ne : ONote.oadd e' n' b' ≠ .zero := by simp
              have hδ' : δ ≤ (R1Calculator.lastExponent (.oadd e' n' b')).repr := by
                simpa [R1Calculator.lastExponent] using hδ
              obtain ⟨q2, hq2⟩ := ihb ⟨_, hb⟩ hb_ne hδ'
              have hδ_lt_e : δ < e.repr :=
                hδ'.trans_lt (lastExponent_lt_bound hb hb_ne)
              refine ⟨ω ^ (e.repr - δ) * (n : ℕ) + q2, ?_⟩
              change ω ^ e.repr * (n : ℕ) + (ONote.oadd e' n' b').repr =
                ω ^ δ * (ω ^ (e.repr - δ) * (n : ℕ) + q2)
              rw [mul_add, ← mul_assoc, ← Ordinal.opow_add,
                Ordinal.add_sub_cancel_of_le hδ_lt_e.le, hq2]

/-- If `β₀ < η` and `ω ^ δ` left-divides `η`, then `β₀ + ω ^ δ ≤ η`. -/
private theorem add_opow_le_of_lt_of_dvd {β₀ η δ : Ord} (h : β₀ < η)
    (hdvd : ∃ q : Ord, η = ω ^ δ * q) : β₀ + ω ^ δ ≤ η := by
  rcases hdvd with ⟨q, rfl⟩
  have hpos : (0 : Ord) < ω ^ δ := Ordinal.opow_pos δ omega0_pos
  have hdiv : β₀ / ω ^ δ < q := (Ordinal.lt_mul_iff_div_lt hpos.ne').1 h
  have hq : β₀ / ω ^ δ + 1 ≤ q := Order.succ_le_of_lt hdiv
  have hmod_lt : β₀ % ω ^ δ < ω ^ δ := Ordinal.mod_lt β₀ hpos.ne'
  have hmod_add : β₀ % ω ^ δ + ω ^ δ = ω ^ δ := by
    apply le_antisymm
    · refine le_of_forall_lt fun z hz => ?_
      by_cases hzm : z < β₀ % ω ^ δ
      · exact hzm.trans hmod_lt
      · have hle : β₀ % ω ^ δ ≤ z := not_lt.1 hzm
        have hsub : β₀ % ω ^ δ + (z - β₀ % ω ^ δ) = z := Ordinal.add_sub_cancel_of_le hle
        have hlt : z - β₀ % ω ^ δ < ω ^ δ := by
          rw [← add_lt_add_iff_left (β₀ % ω ^ δ), hsub]; exact hz
        rw [← hsub]
        exact Ordinal.isPrincipal_add_omega0_opow δ hmod_lt hlt
    · exact le_add_self
  calc β₀ + ω ^ δ
      = ω ^ δ * (β₀ / ω ^ δ) + β₀ % ω ^ δ + ω ^ δ := by rw [Ordinal.div_add_mod]
    _ = ω ^ δ * (β₀ / ω ^ δ) + (β₀ % ω ^ δ + ω ^ δ) := add_assoc _ _ _
    _ = ω ^ δ * (β₀ / ω ^ δ) + ω ^ δ := by rw [hmod_add]
    _ = ω ^ δ * (β₀ / ω ^ δ + 1) := (mul_add_one _ _).symm
    _ ≤ ω ^ δ * q := mul_le_mul_right hq (ω ^ δ)

/-- Uniform beyond-core stage package at level `α < ε₀`. -/
private structure Stage (rows : Rows) (α : Ord) : Prop where
  L_const_lt : ∀ {u p q : Ord}, u < L α → L α ≤ p → L α ≤ q → (rows 1 u p ↔ rows 1 u q)
  L_no_rowTwo_crossing : ∀ {u z : Ord}, u < L α → L α ≤ z → ¬ rows 2 u z
  L_rowOne : ∀ {y : Ord}, L α ≤ y → rows 1 (L α) y
  Y_rowTwo : ∀ {β : Ord}, 0 < β → β ≤ α → rows 2 (L α) (Y α β)
  Y_unique : ∀ {β : Ord}, 0 < β → β ≤ α → ∀ {u : Ord}, u < Y α β → (rows 2 u (Y α β) ↔ u = L α)
  Y_rowOne : ∀ {β d : Ord}, 0 < β → β ≤ α → d ≤ dp1 β → rows 1 (Y α β) (Y α β + d)
  Y_not_rowOne : ∀ {β z : Ord}, 0 < β → β ≤ α → Y α β + dp1 β < z → ¬ rows 1 (Y α β) z
  Y_block_shift : ∀ {β : Ord}, β < α → ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (Y α β + dp1 β + a) (Y α β + dp1 β + b) ↔ rows 1 a b) ∧
    (rows 2 (Y α β + dp1 β + a) (Y α β + dp1 β + b) ↔ rows 2 a b)
  Y_dp1_shift : ∀ {β : Ord}, 0 < β → β ≤ α → ∀ {a b : Ord}, 0 < a → a ≤ b → b ≤ dp1 β →
    (rows 1 (Y α β + a) (Y α β + b) ↔ rows 1 a b) ∧
    (rows 2 (Y α β + a) (Y α β + b) ↔ rows 2 a b)
  L_targets_iff : ∀ {y : Ord}, L α < y → (rows 2 (L α) y ↔ ∃ β, 0 < β ∧ β ≤ α ∧ y = Y α β)
  no_rowOne_above_T : ∀ {u z : Ord}, L α < u → u ≤ T α → T α < z → ¬ rows 1 u z
  wall : ShiftWall rows (T α)
  no_targetCov : ∀ {a : ONote}, ONote.NF a → α < a.repr → ∀ {u : Ord}, u ≤ T α →
    (∀ {z : Ord}, u ≤ z → rows 1 u z) → ¬ TargetCov rows a u u

/-- Inner transfinite induction package for `β ≤ α` at a fixed `WallLimit` level `L α`. -/
private structure Prefix (rows : Rows) (α β : Ord) : Prop where
  Y_rowTwo : ∀ {η : Ord}, 0 < η → η ≤ β → rows 2 (L α) (Y α η)
  Y_unique : ∀ {η : Ord}, 0 < η → η ≤ β → ∀ {u : Ord}, u < Y α η → (rows 2 u (Y α η) ↔ u = L α)
  Y_rowOne : ∀ {η d : Ord}, 0 < η → η ≤ β → d ≤ dp1 η → rows 1 (Y α η) (Y α η + d)
  Y_not_rowOne : ∀ {η z : Ord}, 0 < η → η ≤ β → Y α η + dp1 η < z → ¬ rows 1 (Y α η) z
  Y_block_shift : ∀ {η : Ord}, η < β → ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (Y α η + dp1 η + a) (Y α η + dp1 η + b) ↔ rows 1 a b) ∧
    (rows 2 (Y α η + dp1 η + a) (Y α η + dp1 η + b) ↔ rows 2 a b)
  Y_dp1_shift : ∀ {η : Ord}, 0 < η → η ≤ β → ∀ {a b : Ord}, 0 < a → a ≤ b → b ≤ dp1 η →
    (rows 1 (Y α η + a) (Y α η + b) ↔ rows 1 a b) ∧
    (rows 2 (Y α η + a) (Y α η + b) ↔ rows 2 a b)
  targets_le : ∀ {y : Ord}, L α < y → y ≤ Y α β + dp1 β →
    (rows 2 (L α) y ↔ ∃ η, 0 < η ∧ η ≤ β ∧ y = Y α η)
  no_rowOne_above : ∀ {u z : Ord}, L α < u → u ≤ Y α β + dp1 β → Y α β + dp1 β < z → ¬ rows 1 u z

/-- Base case `Stage rows 0` at `L 0 = T 0 = coreBound`. -/
private theorem stage_zero (hR : presents (· ≤ 2) false rows) : Stage rows 0 := by
  have hwall0 : ShiftWall rows (T 0) := by
    rw [T_zero_eq, ← T_zero]; exact T_shiftWall hR 0
  have hL0_no2 : ∀ {y : Ord}, L 0 < y → ¬ rows 2 (L 0) y := fun {y} hy => by
    rw [L_zero] at hy ⊢; exact not_rowTwo_from_coreBound hR hy
  have hno1_lt : ∀ {u z : Ord}, u < coreBound → coreBound ≤ z → ¬ rows 1 u z := by
    intro u z hu hz
    obtain ⟨H, hHm, huH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound hu
    have hmem : H ∈ canonicalRange 2 := by rw [RnKappaIndex.canonicalRange_two_eq]; exact hHm
    have hH_lt : H < coreBound := ((RnKappaIndex.mem_canonicalRange_iff hR).1 hmem).1
    have hH_hw : HardWall rows H := ((RnKappaIndex.mem_canonicalRange_iff hR).1 hmem).2
    exact hH_hw u huH z (hH_lt.trans_le hz)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwall0, ?_⟩
  · intro u p q hu hp hq
    rw [L_zero] at hu hp hq
    exact iff_of_false (hno1_lt hu hp) (hno1_lt hu hq)
  · intro u z hu hz h2
    rw [L_zero] at hu hz
    exact hno1_lt hu hz (rows2_rows1 hR h2)
  · intro y hy; rw [L_zero] at hy ⊢; exact coreBound_rowOne_all hR hy
  · intro β h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro β h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro β _ h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro β _ h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro β hlt; exact absurd hlt (not_lt_of_ge zero_le)
  · intro β h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro y hy
    exact iff_of_false (hL0_no2 hy) (fun ⟨β, h0, hle, _⟩ => (h0.trans_le hle).false)
  · intro u _ hLu huT
    rw [L_zero] at hLu; rw [T_zero_eq] at huT
    exact absurd (hLu.trans_le huT) (lt_irrefl _)
  · intro a _ ha_pos u huT hu_all hcov
    rw [T_zero_eq] at huT
    have hu_eq : u = coreBound := by
      rcases huT.eq_or_lt with rfl | hlt
      · rfl
      · exact absurd (hu_all hlt.le) (hno1_lt hlt le_rfl)
    subst hu_eq
    cases a with
    | zero => simp [ONote.repr] at ha_pos
    | oadd e n b =>
        rcases hcov with ⟨m, hm, _⟩
        have hnpos : 0 < (n : ℕ) := n.pos
        cases hn : (n : ℕ) with
        | zero => omega
        | succ k =>
            rw [hn] at hm
            rcases hm with ⟨y, _, hBy, _, h2, _, _, _⟩
            exact not_rowTwo_from_coreBound hR hBy h2

/-- Any `TargetCov rows a (L γ) (L γ)` at a completed `Stage rows γ` (`γ < ε₀`) forces `a.repr ≤ γ`. -/
private theorem targetCov_le_stage (hR : presents (· ≤ 2) false rows) {γ : Ord} (hγ_eps : γ < ε₀)
    (hS : Stage rows γ) {a : ONote} (ha : ONote.NF a) (hcov : TargetCov rows a (L γ) (L γ)) :
    a.repr ≤ γ := by
  have aux : ∀ {b : ONote}, ONote.NF b → ∀ {β₀ B : Ord}, β₀ ≤ γ → Y γ β₀ ≤ B →
      TargetCov rows b (L γ) B → β₀ + b.repr ≤ γ := by
    intro b
    induction b with
    | zero => intro _ β₀ _ hβ₀ _ _; simpa [ONote.repr] using hβ₀
    | oadd e n c _ ihc =>
        intro hnf β₀ B hβ₀ hB ⟨m, hm, hc⟩
        have he : ONote.NF e := hnf.fst
        have hcb : ONote.NF c := hnf.snd
        have hchain : ∀ {k : ℕ} {β' B' m' : Ord}, β' ≤ γ → Y γ β' ≤ B' →
            TargetCovChain rows e k (L γ) B' m' →
            β' + ω ^ e.repr * (k : ℕ) ≤ γ ∧ Y γ (β' + ω ^ e.repr * (k : ℕ)) ≤ m' := by
          intro k
          induction k with
          | zero =>
              intro β' B' m' hβ' hB' hBm
              simpa using ⟨hβ', hB'.trans hBm⟩
          | succ k ihk =>
              intro β' B' m' hβ' hB' ⟨y, z, hBy, hyz, h2y, h1yz, hcov_e, hrest⟩
              have hLy : L γ < y := (L_le_Y γ β').trans_lt (hB'.trans_lt hBy)
              obtain ⟨η, hη0, hηγ, rfl⟩ := (hS.L_targets_iff hLy).1 h2y
              have hβ'_lt_η : β' < η := (Y_strictMono γ).lt_iff_lt.1 (hB'.trans_lt hBy)
              have hz_le : z ≤ Y γ η + dp1 η := by
                by_contra hgt
                exact hS.Y_not_rowOne hη0 hηγ (not_le.1 hgt) h1yz
              have hcov0 : Cov1 rows e 0 (z - Y γ η) :=
                cov1_shift_bwd hyz hz_le
                  (fun ha' hab hb' => (hS.Y_dp1_shift hη0 hηγ ha' hab hb').1) hcov_e
              have hη_eps : η < ε₀ := hηγ.trans_lt hγ_eps
              have hsub_le_dp : z - Y γ η ≤ dp1 η := by
                rw [← add_le_add_iff_left (Y γ η), Ordinal.add_sub_cancel_of_le hyz]
                exact hz_le
              have hpe_le : (R1Calculator.principalSum e).repr ≤ dp1 η := by
                have h0_eps : (0 : Ord) < ε₀ := Ordinal.epsilon_pos 0
                have hle0 := cov1_le_of_lt_eps0 hR he h0_eps hcov0
                rw [zero_add] at hle0
                exact hle0.trans hsub_le_dp
              obtain ⟨aη, haη⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hη_eps
              have haη_ne : aη.val ≠ .zero := by
                intro h0
                have hval : aη.val.repr = η := haη
                rw [h0] at hval
                exact hη0.ne' (by simpa [ONote.repr] using hval.symm)
              have hdp_eq : dp1 η = (R1Calculator.principalSum (R1Calculator.lastExponent aη.val)).repr := by
                rw [← haη, dp1_eq_principalSum aη]
              rw [hdp_eq] at hpe_le
              have he_le_last : e.repr ≤ (R1Calculator.lastExponent aη.val).repr :=
                le_of_principalSum_le he (R1Calculator.lastExponent_nf aη.prop) hpe_le
              have hdvd : ∃ q : Ord, η = ω ^ e.repr * q := by
                rw [← haη]; exact dvd_of_le_lastExponent aη.prop haη_ne he_le_last
              have hstep_le : β' + ω ^ e.repr ≤ η := add_opow_le_of_lt_of_dvd hβ'_lt_η hdvd
              have hY_le_z : Y γ (β' + ω ^ e.repr) ≤ z :=
                ((Y_strictMono γ).monotone hstep_le).trans hyz
              obtain ⟨h1, h2⟩ := ihk (hstep_le.trans hηγ) hY_le_z hrest
              have hmul : β' + ω ^ e.repr + ω ^ e.repr * (k : ℕ) =
                  β' + ω ^ e.repr * ((k + 1 : ℕ) : Ord) := by
                have h1k : (1 : Ord) + (k : ℕ) = ((k + 1 : ℕ) : Ord) := by
                  rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm]
                rw [add_assoc]
                congr 1
                calc ω ^ e.repr + ω ^ e.repr * (k : ℕ)
                    = ω ^ e.repr * 1 + ω ^ e.repr * (k : ℕ) := by rw [mul_one]
                  _ = ω ^ e.repr * (1 + (k : ℕ)) := (mul_add _ _ _).symm
                  _ = ω ^ e.repr * ((k + 1 : ℕ) : Ord) := by rw [h1k]
              rw [hmul] at h1 h2
              exact ⟨h1, h2⟩
        obtain ⟨hβ1, hm1⟩ := hchain hβ₀ hB hm
        have hres := ihc hcb hβ1 hm1 hc
        simpa [ONote.repr, add_assoc] using hres
  simpa [Y_zero] using aux ha zero_le (by rw [Y_zero]) hcov

/-- Building `TargetCovBelow rows a (L α) (L α) (T α + 1)` from `Prefix rows α α` when `a.repr = α`. -/
private theorem targetCovBelow_at_L (hR : presents (· ≤ 2) false rows) {α : Ord} (hα_eps : α < ε₀)
    (hP : Prefix rows α α) {a : ONote} (ha : ONote.NF a) (ha_eq : a.repr = α) :
    TargetCovBelow rows a (L α) (L α) (T α + 1) := by
  have hY_dp1_lt : ∀ {β : Ord}, β ≤ α → Y α β + dp1 β < T α + 1 := fun {β} hβα => by
    rcases hβα.eq_or_lt with hEq | hlt
    · rw [hEq]; exact lt_add_one (T α)
    · exact (Y_add_dp1_lt_Y_of_lt (hβα.trans_lt hα_eps) hlt).trans
        ((le_self_add : Y α α ≤ T α).trans_lt (lt_add_one (T α)))
  have aux : ∀ {b : ONote}, ONote.NF b → ∀ {β₀ B : Ord}, β₀ + b.repr ≤ α → B ≤ Y α β₀ + dp1 β₀ →
      TargetCovBelow rows b (L α) B (T α + 1) := by
    intro b
    induction b with
    | zero =>
        intro _ β₀ B hle hB
        simp only [TargetCovBelow]
        have hβ₀ : β₀ ≤ α := by simpa [ONote.repr] using hle
        exact hB.trans_lt (hY_dp1_lt hβ₀)
    | oadd e n c _ ihc =>
        intro hnf β₀ B hle hB
        have he : ONote.NF e := hnf.fst
        have hcb : ONote.NF c := hnf.snd
        have hchain : ∀ k : ℕ, ∀ {β' B' : Ord}, β' + ω ^ e.repr * (k : ℕ) ≤ α →
            B' ≤ Y α β' + dp1 β' →
            TargetCovChainBelow rows e k (L α) B'
              (Y α (β' + ω ^ e.repr * (k : ℕ)) + dp1 (β' + ω ^ e.repr * (k : ℕ))) (T α + 1) := by
          intro k
          induction k with
          | zero =>
              intro β' B' hle' hB'
              simp only [TargetCovChainBelow, Nat.cast_zero, mul_zero, add_zero]
              exact ⟨hB', hY_dp1_lt (by simpa using hle')⟩
          | succ k ihk =>
              intro β' B' hle' hB'
              have hβ'_eps : β' < ε₀ := (le_self_add.trans hle').trans_lt hα_eps
              have he_pow_pos : (0 : Ord) < ω ^ e.repr := Ordinal.opow_pos _ omega0_pos
              have he_pow_eps : ω ^ e.repr < ε₀ := by
                simpa [ONote.repr] using RnLowChains.note_repr_lt_epsilon (.oadd e 1 .zero)
              let β1 := β' + ω ^ e.repr
              have hβ1_le : β1 + ω ^ e.repr * (k : ℕ) ≤ α := by
                have h1k : (1 : Ord) + (k : ℕ) = ((k + 1 : ℕ) : Ord) := by
                  rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm]
                have heq : β1 + ω ^ e.repr * (k : ℕ) = β' + ω ^ e.repr * ((k + 1 : ℕ) : Ord) := by
                  simp only [β1, add_assoc]
                  congr 1
                  calc ω ^ e.repr + ω ^ e.repr * (k : ℕ)
                      = ω ^ e.repr * 1 + ω ^ e.repr * (k : ℕ) := by rw [mul_one]
                    _ = ω ^ e.repr * (1 + (k : ℕ)) := (mul_add _ _ _).symm
                    _ = ω ^ e.repr * ((k + 1 : ℕ) : Ord) := by rw [h1k]
                rw [heq]; exact hle'
              have hβ1_le_α : β1 ≤ α := le_self_add.trans hβ1_le
              have hβ1_pos : 0 < β1 := he_pow_pos.trans_le le_add_self
              have hB'_lt_y : B' < Y α β1 :=
                hB'.trans_lt (Y_add_dp1_lt_Y_of_lt hβ'_eps (lt_add_of_pos_right β' he_pow_pos))
              have hdp1_β1 : dp1 β1 = (R1Calculator.principalSum e).repr := by
                rw [dp1_add_of_pos hβ'_eps he_pow_pos he_pow_eps]
                let m : NONote := ⟨.oadd e 1 .zero, he.oadd 1 ONote.NFBelow.zero⟩
                have hm : m.repr = ω ^ e.repr := by simp [m, NONote.repr, ONote.repr]
                rw [← hm, dp1_eq_principalSum m]
                simp [m, R1Calculator.lastExponent]
              have hz_lt : Y α β1 + dp1 β1 < T α + 1 := hY_dp1_lt hβ1_le_α
              have hcov_e : Cov1 rows e (Y α β1) (Y α β1 + dp1 β1) := by
                have h0_eps : (0 : Ord) < ε₀ := Ordinal.epsilon_pos 0
                rw [hdp1_β1]
                exact cov1_shift_fwd hR
                  (fun ha' hab hb' => (hP.Y_dp1_shift hβ1_pos hβ1_le_α ha' hab
                    (hdp1_β1.symm ▸ hb')).1)
                  (by simpa using cov1_add_witness hR he h0_eps)
              have hrest := ihk hβ1_le le_rfl
              have hmul_eq : β1 + ω ^ e.repr * (k : ℕ) =
                  β' + ω ^ e.repr * ((k + 1 : ℕ) : Ord) := by
                have h1k : (1 : Ord) + (k : ℕ) = ((k + 1 : ℕ) : Ord) := by
                  rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm]
                simp only [β1, add_assoc]
                congr 1
                calc ω ^ e.repr + ω ^ e.repr * (k : ℕ)
                    = ω ^ e.repr * 1 + ω ^ e.repr * (k : ℕ) := by rw [mul_one]
                  _ = ω ^ e.repr * (1 + (k : ℕ)) := (mul_add _ _ _).symm
                  _ = ω ^ e.repr * ((k + 1 : ℕ) : Ord) := by rw [h1k]
              rw [hmul_eq] at hrest
              exact ⟨Y α β1, Y α β1 + dp1 β1, hB'_lt_y, le_self_add, hz_lt,
                hP.Y_rowTwo hβ1_pos hβ1_le_α,
                hP.Y_rowOne hβ1_pos hβ1_le_α le_rfl,
                hcov_e, hrest⟩
        have hle1 : β₀ + ω ^ e.repr * (n : ℕ) ≤ α :=
          ((add_le_add_iff_left β₀).2 le_self_add).trans (by simpa [ONote.repr] using hle)
        exact ⟨Y α (β₀ + ω ^ e.repr * (n : ℕ)) + dp1 (β₀ + ω ^ e.repr * (n : ℕ)),
          hchain (n : ℕ) hle1 hB,
          ihc hcb (by simpa [ONote.repr, add_assoc] using hle) le_rfl⟩
  exact aux ha (by rw [zero_add, ha_eq]) (by simp [Y_zero, dp1_zero])

private theorem prefix_zero (rows : Rows) (α : Ord) : Prefix rows α 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro η h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro η h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro η _ h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro η _ h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro η hlt; exact absurd hlt (not_lt_of_ge zero_le)
  · intro η h0 hle; exact absurd (h0.trans_le hle) (lt_irrefl 0)
  · intro y hLy hy
    rw [Y_zero, dp1_zero, add_zero] at hy
    exact absurd (hLy.trans_le hy) (lt_irrefl _)
  · intro u _ hLu hu
    rw [Y_zero, dp1_zero, add_zero] at hu
    exact absurd (hLu.trans_le hu) (lt_irrefl _)

/-- Successor step of the inner induction: `Prefix rows α η → Prefix rows α (η + 1)` for `η < α`. -/
private theorem prefix_succ (hR : presents (· ≤ 2) false rows) {α η : Ord}
    (hα_eps : α < ε₀) (hη_lt : η < α)
    (hprev : ∀ {γ : Ord}, γ < α → Stage rows γ)
    (hL : WallLimit rows (L α))
    (hP : Prefix rows α η) : Prefix rows α (η + 1) := by
  have hη_eps : η < ε₀ := hη_lt.trans hα_eps
  have hSη : Stage rows η := hprev hη_lt
  let base := Y α η + dp1 η
  let top := Y α (η + 1)
  have htop_eq : top = base + coreBound := (Y_add_dp1_add_coreBound hη_eps).symm
  have hL_le_base : L α ≤ base := (L_le_Y α η).trans le_self_add
  have hΔ_eq : T η - L η = coreBound * η + dp1 η := by
    change L η + coreBound * η + dp1 η - L η = coreBound * η + dp1 η
    rw [add_assoc, Ordinal.add_sub_cancel]
  have hLα_Δ : L α + (T η - L η) = base := by
    rw [hΔ_eq]; change L α + (coreBound * η + dp1 η) = L α + coreBound * η + dp1 η
    rw [add_assoc]
  have hΔ_core : (T η - L η) + coreBound = coreBound * (η + 1) := by
    rw [hΔ_eq, add_assoc, dp1_add_coreBound hη_eps, mul_add_one]
  -- Step 1: No `rows 2 (L α) (base + d)` for `0 < d < coreBound`.
  have hno_inner2 : ∀ {d : Ord}, 0 < d → d < coreBound → ¬ rows 2 (L α) (base + d) := by
    intro d
    induction d using WellFoundedLT.induction with
    | ind d ih =>
        intro hd0 hdc
        have hC : ∀ {u : Ord}, u ≤ base → ∀ {p q : Ord}, base < p → p < base + d →
            base < q → q < base + d → (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
          intro u hu p q hp hp' hq hq'
          rcases lt_trichotomy u (L α) with huL | rfl | hLu
          · exact ⟨hL.const_lt huL (hL_le_base.trans hp.le) (hL_le_base.trans hq.le),
              iff_of_false (hL.no_rowTwo_crossing huL (hL_le_base.trans hp.le))
                (hL.no_rowTwo_crossing huL (hL_le_base.trans hq.le))⟩
          · have h1p := hL.rowOne_all hR (hL_le_base.trans hp.le)
            have h1q := hL.rowOne_all hR (hL_le_base.trans hq.le)
            have hp_sub : 0 < p - base := by
              rw [← add_lt_add_iff_left base, add_zero, Ordinal.add_sub_cancel_of_le hp.le]; exact hp
            have hp_lt : p - base < d := by
              rw [← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le hp.le]; exact hp'
            have hq_sub : 0 < q - base := by
              rw [← add_lt_add_iff_left base, add_zero, Ordinal.add_sub_cancel_of_le hq.le]; exact hq
            have hq_lt : q - base < d := by
              rw [← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le hq.le]; exact hq'
            have h2p : ¬ rows 2 (L α) p := by
              rw [← Ordinal.add_sub_cancel_of_le hp.le]
              exact ih _ hp_lt hp_sub (hp_lt.trans hdc)
            have h2q : ¬ rows 2 (L α) q := by
              rw [← Ordinal.add_sub_cancel_of_le hq.le]
              exact ih _ hq_lt hq_sub (hq_lt.trans hdc)
            exact ⟨iff_of_true h1p h1q, iff_of_false h2p h2q⟩
          · have h1p := hP.no_rowOne_above hLu hu hp
            have h1q := hP.no_rowOne_above hLu hu hq
            exact ⟨iff_of_false h1p h1q,
              iff_of_false (fun h2 => h1p (rows2_rows1 hR h2))
                (fun h2 => h1q (rows2_rows1 hR h2))⟩
        exact hL.noShort_above hR (lt_add_of_pos_right base hd0)
          ((add_lt_add_iff_left base).2 hdc) (fun u hu p q hp hp' hq hq' => hC hu hp hp' hq hq')
  -- Step 2: Shift equivalence on `(base, base + coreBound)`.
  have hblk : ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧
      (rows 2 (base + a) (base + b) ↔ rows 2 a b) := by
    intro a b ha0 hab hbc
    refine shift_of_const_on hR ha0 hab fun u hu p q hp hp' hq hq' => ?_
    rcases lt_trichotomy u (L α) with huL | rfl | hLu
    · exact ⟨hL.const_lt huL (hL_le_base.trans hp.le) (hL_le_base.trans hq.le),
        iff_of_false (hL.no_rowTwo_crossing huL (hL_le_base.trans hp.le))
          (hL.no_rowTwo_crossing huL (hL_le_base.trans hq.le))⟩
    · have hp_sub : 0 < p - base := by
        rw [← add_lt_add_iff_left base, add_zero, Ordinal.add_sub_cancel_of_le hp.le]; exact hp
      have hp_lt : p - base < coreBound :=
        (by rw [← add_le_add_iff_left base, Ordinal.add_sub_cancel_of_le hp.le]; exact hp' : p - base ≤ b).trans_lt hbc
      have hq_sub : 0 < q - base := by
        rw [← add_lt_add_iff_left base, add_zero, Ordinal.add_sub_cancel_of_le hq.le]; exact hq
      have hq_lt : q - base < coreBound :=
        (by rw [← add_le_add_iff_left base, Ordinal.add_sub_cancel_of_le hq.le]; exact hq' : q - base ≤ b).trans_lt hbc
      exact ⟨iff_of_true (hL.rowOne_all hR (hL_le_base.trans hp.le))
          (hL.rowOne_all hR (hL_le_base.trans hq.le)),
        iff_of_false (by rw [← Ordinal.add_sub_cancel_of_le hp.le]; exact hno_inner2 hp_sub hp_lt)
          (by rw [← Ordinal.add_sub_cancel_of_le hq.le]; exact hno_inner2 hq_sub hq_lt)⟩
    · have h1p := hP.no_rowOne_above hLu hu hp
      have h1q := hP.no_rowOne_above hLu hu hq
      exact ⟨iff_of_false h1p h1q,
        iff_of_false (fun h2 => h1p (rows2_rows1 hR h2))
          (fun h2 => h1q (rows2_rows1 hR h2))⟩
  -- Step 3: Prefix isomorphism between `[L α, top)` and `[L η, T η + coreBound)`.
  have hiso : ∀ {a b : Ord}, a < b → b < (T η - L η) + coreBound →
      (rows 1 (L α + a) (L α + b) ↔ rows 1 (L η + a) (L η + b)) ∧
      (rows 2 (L α + a) (L α + b) ↔ rows 2 (L η + a) (L η + b)) := by
    intro a b hab hb_lt
    rw [hΔ_core] at hb_lt
    have hTη_sub : L η + (coreBound * η + dp1 η) = T η := by
      change L η + (coreBound * η + dp1 η) = L η + coreBound * η + dp1 η; rw [add_assoc]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with rfl | ha_pos
    · simp only [add_zero]
      have h1 : rows 1 (L α) (L α + b) ↔ rows 1 (L η) (L η + b) :=
        iff_of_true (hL.rowOne_all hR le_self_add) (hSη.L_rowOne le_self_add)
      have h2 : rows 2 (L α) (L α + b) ↔ rows 2 (L η) (L η + b) := by
        rcases le_or_gt b (coreBound * η + dp1 η) with hb_le | hb_gt
        · have hb_le_base : L α + b ≤ base := by
            change L α + b ≤ L α + coreBound * η + dp1 η
            rw [add_assoc]; exact (add_le_add_iff_left _).2 hb_le
          rw [hP.targets_le (lt_add_of_pos_right _ hab) hb_le_base,
              hSη.L_targets_iff (lt_add_of_pos_right _ hab)]
          constructor
          · rintro ⟨ξ, hξ0, hξη, hEq⟩
            exact ⟨ξ, hξ0, hξη, by
              change L η + b = L η + coreBound * ξ
              have hb_eq : b = coreBound * ξ := add_left_cancel hEq
              rw [hb_eq]⟩
          · rintro ⟨ξ, hξ0, hξη, hEq⟩
            exact ⟨ξ, hξ0, hξη, by
              change L α + b = L α + coreBound * ξ
              have hb_eq : b = coreBound * ξ := add_left_cancel hEq
              rw [hb_eq]⟩
        · let d := b - (coreBound * η + dp1 η)
          have hd_eq : (coreBound * η + dp1 η) + d = b := Ordinal.add_sub_cancel_of_le hb_gt.le
          have hd0 : 0 < d := by
            rw [← add_lt_add_iff_left (coreBound * η + dp1 η), add_zero, hd_eq]; exact hb_gt
          have hdc : d < coreBound := by
            rw [← add_lt_add_iff_left (coreBound * η + dp1 η), hd_eq, add_assoc,
              dp1_add_coreBound hη_eps, ← mul_add_one]
            exact hb_lt
          have hLαb : L α + b = base + d := by
            rw [← hd_eq]; change L α + (coreBound * η + dp1 η + d) = L α + coreBound * η + dp1 η + d
            simp only [add_assoc]
          have hLηb : L η + b = T η + d := by
            rw [← hd_eq, ← hTη_sub]; simp only [add_assoc]
          rw [hLαb, hLηb]
          refine iff_of_false (hno_inner2 hd0 hdc) fun h2η => ?_
          obtain ⟨ξ, _, hξη, hEq⟩ :=
            (hSη.L_targets_iff ((L_le_T η).trans_lt (lt_add_of_pos_right _ hd0))).1 h2η
          have hle : Y η ξ ≤ T η := ((Y_strictMono η).monotone hξη).trans le_self_add
          exact (lt_add_of_pos_right (T η) hd0).not_ge (hEq ▸ hle)
      exact ⟨h1, h2⟩
    · rcases le_or_gt b (coreBound * η + dp1 η) with hb_le | hb_gt
      · let ξa := a / coreBound; let ra := a % coreBound
        let ξb := b / coreBound; let rb := b % coreBound
        have ha_div : coreBound * ξa + ra = a := Ordinal.div_add_mod a coreBound
        have hb_div : coreBound * ξb + rb = b := Ordinal.div_add_mod b coreBound
        have hra_lt : ra < coreBound := Ordinal.mod_lt a coreBound_pos.ne'
        have hrb_lt : rb < coreBound := Ordinal.mod_lt b coreBound_pos.ne'
        have hξb_le : ξb ≤ η := by
          have hlt : ξb < η + 1 := (Ordinal.lt_mul_iff_div_lt coreBound_pos.ne').1 hb_lt
          exact Order.lt_succ_iff.1 hlt
        have hξa_le_ξb : ξa ≤ ξb := by
          by_contra hgt
          have hlt : ξb < ξa := not_le.1 hgt
          have hb_lt_a : b < a := by
            calc b = coreBound * ξb + rb := hb_div.symm
              _ < coreBound * ξb + coreBound := (add_lt_add_iff_left _).2 hrb_lt
              _ = coreBound * (ξb + 1) := (mul_add_one _ _).symm
              _ ≤ coreBound * ξa := mul_le_mul_right (Order.succ_le_of_lt hlt) coreBound
              _ ≤ coreBound * ξa + ra := le_self_add
              _ = a := ha_div
          exact hab.not_ge hb_lt_a.le
        have hLαa : L α + a = Y α ξa + ra := by
          rw [← ha_div]; change L α + (coreBound * ξa + ra) = L α + coreBound * ξa + ra
          rw [add_assoc]
        have hLαb : L α + b = Y α ξb + rb := by
          rw [← hb_div]; change L α + (coreBound * ξb + rb) = L α + coreBound * ξb + rb
          rw [add_assoc]
        have hLηa : L η + a = Y η ξa + ra := by
          rw [← ha_div]; change L η + (coreBound * ξa + ra) = L η + coreBound * ξa + ra
          rw [add_assoc]
        have hLηb : L η + b = Y η ξb + rb := by
          rw [← hb_div]; change L η + (coreBound * ξb + rb) = L η + coreBound * ξb + rb
          rw [add_assoc]
        rw [hLαa, hLαb, hLηa, hLηb]
        rcases hξa_le_ξb.eq_or_lt with hξ_eq | hξ_lt
        · rw [hξ_eq] at ha_div ⊢
          have hra_lt_rb : ra < rb := by
            rw [← ha_div, ← hb_div, add_lt_add_iff_left] at hab; exact hab
          rcases eq_or_lt_of_le (zero_le : 0 ≤ ra) with hra0 | hra_pos
          · rw [← hra0, add_zero, add_zero]
            have hξb_pos : 0 < ξb := by
              by_contra h0
              have h0' : ξb = 0 := le_antisymm (not_lt.1 h0) zero_le
              rw [h0', mul_zero, ← hra0, add_zero] at ha_div
              exact ha_pos.ne' ha_div.symm
            have hrb_pos : 0 < rb := hra0.symm ▸ hra_lt_rb
            have h2_α : ¬ rows 2 (Y α ξb) (Y α ξb + rb) := fun h2 => by
              have h2L := rows2_trans hR (hP.Y_rowTwo hξb_pos hξb_le) h2
              have hle_b : Y α ξb + rb ≤ base := by
                rw [← hLαb]; change L α + b ≤ L α + coreBound * η + dp1 η
                rw [add_assoc]; exact (add_le_add_iff_left _).2 hb_le
              obtain ⟨ξ', _, _, hEq⟩ :=
                (hP.targets_le ((L_le_Y α ξb).trans_lt (lt_add_of_pos_right _ hrb_pos)) hle_b).1 h2L
              have hlt1 : Y α ξb < Y α ξ' := hEq ▸ lt_add_of_pos_right _ hrb_pos
              have hlt2 : Y α ξ' < Y α (ξb + 1) := by
                rw [← hEq, Y_succ]; exact (add_lt_add_iff_left _).2 hrb_lt
              have h1 : ξb < ξ' := (Y_strictMono α).lt_iff_lt.1 hlt1
              have h2' : ξ' < ξb + 1 := (Y_strictMono α).lt_iff_lt.1 hlt2
              exact (Order.lt_succ_iff.1 h2').not_gt h1
            have h2_η : ¬ rows 2 (Y η ξb) (Y η ξb + rb) := fun h2 => by
              have h2L := rows2_trans hR (hSη.Y_rowTwo hξb_pos hξb_le) h2
              obtain ⟨ξ', _, _, hEq⟩ :=
                (hSη.L_targets_iff ((L_le_Y η ξb).trans_lt (lt_add_of_pos_right _ hrb_pos))).1 h2L
              have hlt1 : Y η ξb < Y η ξ' := hEq ▸ lt_add_of_pos_right _ hrb_pos
              have hlt2 : Y η ξ' < Y η (ξb + 1) := by
                rw [← hEq, Y_succ]; exact (add_lt_add_iff_left _).2 hrb_lt
              have h1 : ξb < ξ' := (Y_strictMono η).lt_iff_lt.1 hlt1
              have h2' : ξ' < ξb + 1 := (Y_strictMono η).lt_iff_lt.1 hlt2
              exact (Order.lt_succ_iff.1 h2').not_gt h1
            rcases le_or_gt rb (dp1 ξb) with hrb_dp | hrb_gt_dp
            · exact ⟨iff_of_true (hP.Y_rowOne hξb_pos hξb_le hrb_dp)
                (hSη.Y_rowOne hξb_pos hξb_le hrb_dp), iff_of_false h2_α h2_η⟩
            · exact ⟨iff_of_false
                (hP.Y_not_rowOne hξb_pos hξb_le ((add_lt_add_iff_left _).2 hrb_gt_dp))
                (hSη.Y_not_rowOne hξb_pos hξb_le ((add_lt_add_iff_left _).2 hrb_gt_dp)),
                iff_of_false h2_α h2_η⟩
          · rcases le_or_gt ra (dp1 ξb) with hra_dp | hra_gt_dp
            · have hξb_pos : 0 < ξb := by
                by_contra h0
                have h0' : ξb = 0 := le_antisymm (not_lt.1 h0) zero_le
                rw [h0', dp1_zero] at hra_dp
                exact hra_pos.not_ge hra_dp
              rcases le_or_gt rb (dp1 ξb) with hrb_dp | hrb_gt_dp
              · have shα := hP.Y_dp1_shift hξb_pos hξb_le hra_pos hra_lt_rb.le hrb_dp
                have shη := hSη.Y_dp1_shift hξb_pos hξb_le hra_pos hra_lt_rb.le hrb_dp
                exact ⟨shα.1.trans shη.1.symm, shα.2.trans shη.2.symm⟩
              · have h1α : ¬ rows 1 (Y α ξb + ra) (Y α ξb + rb) := fun h1 =>
                  hP.Y_not_rowOne hξb_pos hξb_le ((add_lt_add_iff_left _).2 hrb_gt_dp)
                    (RnKappaIndex.rows1_trans hR (hP.Y_rowOne hξb_pos hξb_le hra_dp) h1)
                have h1η : ¬ rows 1 (Y η ξb + ra) (Y η ξb + rb) := fun h1 =>
                  hSη.Y_not_rowOne hξb_pos hξb_le ((add_lt_add_iff_left _).2 hrb_gt_dp)
                    (RnKappaIndex.rows1_trans hR (hSη.Y_rowOne hξb_pos hξb_le hra_dp) h1)
                exact ⟨iff_of_false h1α h1η,
                  iff_of_false (fun h2 => h1α (rows2_rows1 hR h2))
                    (fun h2 => h1η (rows2_rows1 hR h2))⟩
            · have hξb_lt : ξb < η := by
                rcases hξb_le.eq_or_lt with hEq | hlt
                · exfalso
                  have : coreBound * η + dp1 η < b := by
                    rw [← hb_div, hEq]; exact (add_lt_add_iff_left _).2 (hEq ▸ (hra_gt_dp.trans hra_lt_rb))
                  exact hb_le.not_gt this
                · exact hlt
              let ra' := ra - dp1 ξb; let rb' := rb - dp1 ξb
              have hra' : dp1 ξb + ra' = ra := Ordinal.add_sub_cancel_of_le hra_gt_dp.le
              have hrb' : dp1 ξb + rb' = rb := Ordinal.add_sub_cancel_of_le (hra_gt_dp.trans hra_lt_rb).le
              have hra'0 : 0 < ra' := by rw [← add_lt_add_iff_left (dp1 ξb), add_zero, hra']; exact hra_gt_dp
              have hra'_rb' : ra' ≤ rb' := (RnAnFamily.sub_lt_sub_of_le hra_gt_dp.le hra_lt_rb).le
              have hrb'_c : rb' < coreBound := by
                have hle : rb' ≤ rb := Ordinal.sub_le_self _ _; exact hle.trans_lt hrb_lt
              have shα := hP.Y_block_shift hξb_lt hra'0 hra'_rb' hrb'_c
              have shη := hSη.Y_block_shift hξb_lt hra'0 hra'_rb' hrb'_c
              rw [add_assoc, hra', add_assoc, hrb'] at shα shη
              exact ⟨shα.1.trans shη.1.symm, shα.2.trans shη.2.symm⟩
        · have hξa_lt_η : ξa < η := hξ_lt.trans_le hξb_le
          have hξa_eps : ξa < ε₀ := hξa_lt_η.trans hη_eps
          have h1α : ¬ rows 1 (Y α ξa + ra) (Y α ξb + rb) := by
            rcases le_or_gt ra (dp1 ξa) with hra_dp | hra_gt_dp
            · have hξa_pos : 0 < ξa := by
                by_contra h0
                have h0' : ξa = 0 := le_antisymm (not_lt.1 h0) zero_le
                rw [h0', dp1_zero] at hra_dp
                have hra0 : ra = 0 := le_antisymm hra_dp zero_le
                rw [h0', mul_zero, hra0, add_zero] at ha_div
                exact ha_pos.ne' ha_div.symm
              have hlt : Y α ξa + dp1 ξa < Y α ξb + rb :=
                (Y_add_dp1_lt_Y_of_lt hξa_eps hξ_lt).trans_le le_self_add
              intro h1
              exact hP.Y_not_rowOne hξa_pos hξa_lt_η.le hlt
                (RnKappaIndex.rows1_trans hR (hP.Y_rowOne hξa_pos hξa_lt_η.le hra_dp) h1)
            · have hgt : Y α ξa + dp1 ξa < Y α ξa + ra := (add_lt_add_iff_left _).2 hra_gt_dp
              have hlt : Y α ξa + ra < Y α ξa + dp1 ξa + coreBound := by
                rw [Y_add_dp1_add_coreBound hξa_eps, Y_succ]; exact (add_lt_add_iff_left _).2 hra_lt
              have hle : Y α ξa + dp1 ξa + coreBound ≤ Y α ξb + rb := by
                rw [Y_add_dp1_add_coreBound hξa_eps]
                exact ((Y_strictMono α).monotone (Order.succ_le_of_lt hξ_lt)).trans le_self_add
              exact no_rowOne_from_interior_core hR hgt hlt hle
                (fun ha' hab' hb' => hP.Y_block_shift hξa_lt_η ha' hab' hb')
          have h1η : ¬ rows 1 (Y η ξa + ra) (Y η ξb + rb) := by
            rcases le_or_gt ra (dp1 ξa) with hra_dp | hra_gt_dp
            · have hξa_pos : 0 < ξa := by
                by_contra h0
                have h0' : ξa = 0 := le_antisymm (not_lt.1 h0) zero_le
                rw [h0', dp1_zero] at hra_dp
                have hra0 : ra = 0 := le_antisymm hra_dp zero_le
                rw [h0', mul_zero, hra0, add_zero] at ha_div
                exact ha_pos.ne' ha_div.symm
              have hlt : Y η ξa + dp1 ξa < Y η ξb + rb :=
                (Y_add_dp1_lt_Y_of_lt hξa_eps hξ_lt).trans_le le_self_add
              intro h1
              exact hSη.Y_not_rowOne hξa_pos hξa_lt_η.le hlt
                (RnKappaIndex.rows1_trans hR (hSη.Y_rowOne hξa_pos hξa_lt_η.le hra_dp) h1)
            · have hgt : Y η ξa + dp1 ξa < Y η ξa + ra := (add_lt_add_iff_left _).2 hra_gt_dp
              have hlt : Y η ξa + ra < Y η ξa + dp1 ξa + coreBound := by
                rw [Y_add_dp1_add_coreBound hξa_eps, Y_succ]; exact (add_lt_add_iff_left _).2 hra_lt
              have hle : Y η ξa + dp1 ξa + coreBound ≤ Y η ξb + rb := by
                rw [Y_add_dp1_add_coreBound hξa_eps]
                exact ((Y_strictMono η).monotone (Order.succ_le_of_lt hξ_lt)).trans le_self_add
              exact no_rowOne_from_interior_core hR hgt hlt hle
                (fun ha' hab' hb' => hSη.Y_block_shift hξa_lt_η ha' hab' hb')
          exact ⟨iff_of_false h1α h1η,
            iff_of_false (fun h2 => h1α (rows2_rows1 hR h2))
              (fun h2 => h1η (rows2_rows1 hR h2))⟩
      · rcases le_or_gt a (coreBound * η + dp1 η) with ha_le | ha_gt
        · have h1α : ¬ rows 1 (L α + a) (L α + b) := by
            apply hP.no_rowOne_above (lt_add_of_pos_right _ ha_pos)
            · change L α + a ≤ L α + coreBound * η + dp1 η
              rw [add_assoc]; exact (add_le_add_iff_left _).2 ha_le
            · change L α + coreBound * η + dp1 η < L α + b
              rw [add_assoc]; exact (add_lt_add_iff_left _).2 hb_gt
          have h1η : ¬ rows 1 (L η + a) (L η + b) := by
            apply hSη.no_rowOne_above_T (lt_add_of_pos_right _ ha_pos)
            · rw [← hTη_sub]; exact (add_le_add_iff_left _).2 ha_le
            · rw [← hTη_sub]; exact (add_lt_add_iff_left _).2 hb_gt
          exact ⟨iff_of_false h1α h1η,
            iff_of_false (fun h2 => h1α (rows2_rows1 hR h2))
              (fun h2 => h1η (rows2_rows1 hR h2))⟩
        · let a' := a - (coreBound * η + dp1 η)
          let b' := b - (coreBound * η + dp1 η)
          have ha' : (coreBound * η + dp1 η) + a' = a := Ordinal.add_sub_cancel_of_le ha_gt.le
          have hb' : (coreBound * η + dp1 η) + b' = b := Ordinal.add_sub_cancel_of_le hb_gt.le
          have ha'0 : 0 < a' := by
            rw [← add_lt_add_iff_left (coreBound * η + dp1 η), add_zero, ha']; exact ha_gt
          have hab' : a' ≤ b' := (RnAnFamily.sub_lt_sub_of_le ha_gt.le hab).le
          have hb'c : b' < coreBound := by
            rw [← add_lt_add_iff_left (coreBound * η + dp1 η), hb', add_assoc,
              dp1_add_coreBound hη_eps, ← mul_add_one]
            exact hb_lt
          have hLαa : L α + a = base + a' := by
            rw [← ha']; change L α + (coreBound * η + dp1 η + a') = L α + coreBound * η + dp1 η + a'
            simp only [add_assoc]
          have hLαb : L α + b = base + b' := by
            rw [← hb']; change L α + (coreBound * η + dp1 η + b') = L α + coreBound * η + dp1 η + b'
            simp only [add_assoc]
          have hLηa : L η + a = T η + a' := by rw [← ha', ← hTη_sub]; simp only [add_assoc]
          have hLηb : L η + b = T η + b' := by rw [← hb', ← hTη_sub]; simp only [add_assoc]
          rw [hLαa, hLαb, hLηa, hLηb]
          have shα := hblk ha'0 hab' hb'c
          have shη := hSη.wall.shift hR ha'0 hab'
          exact ⟨shα.1.trans shη.1.symm, shα.2.trans shη.2.symm⟩
  -- Step 4: `rows 2 (L α) top` via `WallLimit.rowTwo_of_prefix_iso`.
  have htop_rowTwo : rows 2 (L α) top := by
    have h := hL.rowTwo_of_prefix_iso hR (L_pos η) (L_le_T η)
      (T_add_coreBound_lt_L hη_eps hη_lt) hSη.wall
      hSη.L_rowOne hSη.L_const_lt hSη.L_no_rowTwo_crossing hSη.no_rowOne_above_T
      (by rw [hLα_Δ]; exact hP.no_rowOne_above)
      (by rw [hLα_Δ]; exact hno_inner2)
      (by rw [hLα_Δ]; exact hblk)
      hiso
    rw [hLα_Δ, ← htop_eq] at h
    exact h
  -- Step 5: Uniqueness of `L α` as `rows 2` predecessor of `top`.
  have htop_unique : ∀ {u : Ord}, u < top → (rows 2 u top ↔ u = L α) := by
    intro u hu
    constructor
    · intro h2
      rcases lt_trichotomy u (L α) with huL | rfl | hLu
      · exact absurd h2 (hL.no_rowTwo_crossing huL ((L_le_Y α (η + 1))))
      · rfl
      · exfalso
        rcases le_or_gt u base with hu_le | hu_gt
        · exact hP.no_rowOne_above hLu hu_le
            (htop_eq ▸ lt_add_of_pos_right base coreBound_pos) (rows2_rows1 hR h2)
        · exact no_rowOne_from_interior_core hR hu_gt
            (by rw [← htop_eq]; exact hu) (by rw [← htop_eq])
            (fun ha hab hb => hblk ha hab hb) (rows2_rows1 hR h2)
    · rintro rfl; exact htop_rowTwo
  -- Step 6: `¬ rows 1 top z` for `top < z` (since `dp1 (η + 1) = 0`).
  have htop_not_rowOne : ∀ {z : Ord}, top < z → ¬ rows 1 top z := by
    intro z htz h1
    have h1_succ : rows 1 top (top + 1) :=
      rows1_between hR le_self_add (Order.succ_le_of_lt htz) h1
    rw [(RnWilken313.agree hR).1] at h1_succ
    let F : Finset Ord := {L α, base, top}
    have hF : ∀ x ∈ F, x < top + 1 := fun x hx => by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (L_le_Y α (η + 1)).trans_lt (lt_add_one top)
      · exact (htop_eq ▸ lt_add_of_pos_right base coreBound_pos).trans (lt_add_one top)
      · exact lt_add_one top
    obtain ⟨f, hf_lt, hf_fix, hf_pres⟩ := ((R1_iff_finiteReflection top (top + 1)).1 h1_succ).2 F hF
    have hL_in : L α ∈ F := by simp [F]
    have hbase_in : base ∈ F := by simp [F]
    have htop_in : top ∈ F := by simp [F]
    have hfL : f (L α) = L α := hf_fix (L α) hL_in (L_lt_Y (zero_lt_one.trans_le le_add_self))
    have hfbase : f base = base :=
      hf_fix base hbase_in (htop_eq ▸ lt_add_of_pos_right base coreBound_pos)
    have hbase_lt_ftop : base < f top := by
      rw [← hfbase]
      exact (hf_pres.2.1 base hbase_in top htop_in).2
        (htop_eq ▸ lt_add_of_pos_right base coreBound_pos)
    have hftop_lt_top : f top < top := hf_lt top htop_in
    have h2_ref : rows 2 (L α) (f top) := by
      rw [← hfL, (RnWilken313.agree hR).2]
      exact (hf_pres.2.2.2 (L α) hL_in top htop_in).2
        (by rw [← (RnWilken313.agree hR).2]; exact htop_rowTwo)
    have hd0 : 0 < f top - base := by
      rw [← add_lt_add_iff_left base, add_zero, Ordinal.add_sub_cancel_of_le hbase_lt_ftop.le]
      exact hbase_lt_ftop
    have hdc : f top - base < coreBound := by
      rw [← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le hbase_lt_ftop.le, ← htop_eq]
      exact hftop_lt_top
    rw [← Ordinal.add_sub_cancel_of_le hbase_lt_ftop.le] at h2_ref
    exact hno_inner2 hd0 hdc h2_ref
  have hη1_eps : η + 1 < ε₀ := (Order.succ_le_of_lt hη_lt).trans_lt hα_eps
  have hdp1_η1 : dp1 (η + 1) = 0 := dp1_succ hη1_eps
  have hle_succ_iff : ∀ {ξ : Ord}, ξ ≤ η + 1 → ξ = η + 1 ∨ ξ ≤ η := fun h => by
    simpa [Order.succ_eq_add_one] using Order.le_succ_iff_eq_or_le.1 h
  -- Assemble `Prefix rows α (η + 1)`.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ0 hξ_le
    rcases hle_succ_iff hξ_le with rfl | hle
    · exact htop_rowTwo
    · exact hP.Y_rowTwo hξ0 hle
  · intro ξ hξ0 hξ_le u hu
    rcases hle_succ_iff hξ_le with rfl | hle
    · exact htop_unique hu
    · exact hP.Y_unique hξ0 hle hu
  · intro ξ d hξ0 hξ_le hd
    rcases hle_succ_iff hξ_le with rfl | hle
    · rw [hdp1_η1] at hd
      have hd0 : d = 0 := le_antisymm hd zero_le
      rw [hd0, add_zero, (RnWilken313.agree hR).1, R1_iff_finiteReflection]
      exact ⟨le_rfl, fun F hF => ⟨id, hF, fun _ _ _ => rfl,
        ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩⟩⟩
    · exact hP.Y_rowOne hξ0 hle hd
  · intro ξ z hξ0 hξ_le hz
    rcases hle_succ_iff hξ_le with rfl | hle
    · rw [hdp1_η1, add_zero] at hz
      exact htop_not_rowOne hz
    · exact hP.Y_not_rowOne hξ0 hle hz
  · intro ξ hξ_lt a b ha0 hab hbc
    rcases (Order.lt_succ_iff.1 hξ_lt).eq_or_lt with rfl | hlt
    · exact hblk ha0 hab hbc
    · exact hP.Y_block_shift hlt ha0 hab hbc
  · intro ξ hξ0 hξ_le a b ha0 hab hb
    rcases hle_succ_iff hξ_le with rfl | hle
    · rw [hdp1_η1] at hb
      exact absurd (ha0.trans_le (hab.trans hb)) (lt_irrefl 0)
    · exact hP.Y_dp1_shift hξ0 hle ha0 hab hb
  · intro y hLy hy
    rw [hdp1_η1, add_zero] at hy
    rcases le_or_gt y base with hy_le | hy_gt
    · rw [hP.targets_le hLy hy_le]
      constructor
      · rintro ⟨ξ, hξ0, hξη, rfl⟩; exact ⟨ξ, hξ0, hξη.trans (Order.le_succ η), rfl⟩
      · rintro ⟨ξ, hξ0, hξ_le, rfl⟩
        rcases hle_succ_iff hξ_le with rfl | hle
        · have hbase_lt_top : base < Y α (η + 1) := by
            change base < top; rw [htop_eq]; exact lt_add_of_pos_right base coreBound_pos
          exact absurd hbase_lt_top hy_le.not_gt
        · exact ⟨ξ, hξ0, hle, rfl⟩
    · rcases hy.eq_or_lt with rfl | hy_lt
      · exact iff_of_true htop_rowTwo ⟨η + 1, zero_lt_one.trans_le le_add_self, le_rfl, rfl⟩
      · have hd0 : 0 < y - base := by
          rw [← add_lt_add_iff_left base, add_zero, Ordinal.add_sub_cancel_of_le hy_gt.le]; exact hy_gt
        have hdc : y - base < coreBound := by
          rw [← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le hy_gt.le, ← htop_eq]
          exact hy_lt
        refine iff_of_false (by rw [← Ordinal.add_sub_cancel_of_le hy_gt.le]; exact hno_inner2 hd0 hdc) ?_
        rintro ⟨ξ, _, hξ_le, rfl⟩
        rcases hle_succ_iff hξ_le with rfl | hle
        · exact hy_lt.false
        · exact hy_gt.not_ge (((Y_strictMono α).monotone hle).trans le_self_add)
  · intro u z hLu hu hz
    rw [hdp1_η1, add_zero] at hu hz
    rcases le_or_gt u base with hu_le | hu_gt
    · exact hP.no_rowOne_above hLu hu_le
        ((htop_eq ▸ lt_add_of_pos_right base coreBound_pos).trans hz)
    · rcases hu.eq_or_lt with rfl | hu_lt
      · exact htop_not_rowOne hz
      · exact no_rowOne_from_interior_core hR hu_gt (by rw [← htop_eq]; exact hu_lt)
          (by rw [← htop_eq]; exact hz.le) (fun ha hab hb => hblk ha hab hb)

/-- Limit step of the inner induction: `Prefix rows α β` for a limit `β ≤ α`. -/
private theorem prefix_limit (hR : presents (· ≤ 2) false rows) {α β : Ord}
    (hα_eps : α < ε₀) (hβ_lim : Order.IsSuccLimit β) (hβα : β ≤ α)
    (hL : WallLimit rows (L α))
    (hprev_β : ∀ {η : Ord}, η < β → Prefix rows α η) : Prefix rows α β := by
  have hβ_eps : β < ε₀ := hβα.trans_lt hα_eps
  have hβ_pos : 0 < β := hβ_lim.pos
  -- Step 1: No `rows 1 u z` for `L α < u < Y α β ≤ z`.
  have hnot_lt : ∀ {u z : Ord}, L α < u → u < Y α β → Y α β ≤ z → ¬ rows 1 u z := by
    intro u z hLu hu hz
    obtain ⟨η, hη_lt, huη⟩ := exists_Y_gt_of_lt_Y_limit hβ_lim hu
    have hη_eps : η < ε₀ := hη_lt.trans hβ_eps
    exact (hprev_β hη_lt).no_rowOne_above hLu (huη.le.trans le_self_add)
      ((Y_add_dp1_lt_Y_of_lt hη_eps hη_lt).trans_le hz)
  -- Step 2: `rows 2 (L α) (Y α β)` by closure of `rows 2`.
  have hYβ_rowTwo : rows 2 (L α) (Y α β) := by
    apply R3FirstLaws.rowTwo_closed hR (by decide) (by decide) (L_lt_Y hβ_pos)
    intro x hx
    have h1_lt : (1 : Ord) < β := by simpa using hβ_lim.add_one_lt hβ_pos
    rcases lt_or_ge x (L α) with hxL | hLx
    · exact ⟨Y α 1, hxL.trans (L_lt_Y zero_lt_one), (Y_strictMono α) h1_lt,
        (hprev_β h1_lt).Y_rowTwo zero_lt_one le_rfl⟩
    · obtain ⟨η, hη_lt, hxη⟩ := exists_Y_gt_of_lt_Y_limit hβ_lim hx
      have hη1_lt : η + 1 < β := hβ_lim.add_one_lt hη_lt
      exact ⟨Y α (η + 1), hxη.trans ((Y_strictMono α) (lt_add_one η)), (Y_strictMono α) hη1_lt,
        (hprev_β hη1_lt).Y_rowTwo (zero_lt_one.trans_le le_add_self) le_rfl⟩
  -- Step 3: Uniqueness of `L α` as `rows 2` predecessor of `Y α β`.
  have hYβ_unique : ∀ {u : Ord}, u < Y α β → (rows 2 u (Y α β) ↔ u = L α) := by
    intro u hu
    constructor
    · intro h2
      rcases lt_trichotomy u (L α) with huL | rfl | hLu
      · exact absurd h2 (hL.no_rowTwo_crossing huL (L_le_Y α β))
      · rfl
      · exact absurd (rows2_rows1 hR h2) (hnot_lt hLu hu le_rfl)
    · rintro rfl; exact hYβ_rowTwo
  -- Step 4: Well-founded induction on `d ≤ dp1 β`.
  have hdp_ind : ∀ d : Ord, d ≤ dp1 β →
      (0 < d → ¬ rows 2 (L α) (Y α β + d)) ∧
      rows 1 (Y α β) (Y α β + d) ∧
      (∀ {a b : Ord}, 0 < a → a ≤ b → b ≤ d →
        (rows 1 (Y α β + a) (Y α β + b) ↔ rows 1 a b) ∧
        (rows 2 (Y α β + a) (Y α β + b) ↔ rows 2 a b)) := by
    intro d
    induction d using WellFoundedLT.induction with
    | ind d ih =>
        intro hd
        rcases eq_or_lt_of_le (zero_le : 0 ≤ d) with rfl | hd0
        · refine ⟨fun h => absurd h (lt_irrefl 0), ?_, fun ha0 hab hb =>
            absurd (ha0.trans_le (hab.trans hb)) (lt_irrefl 0)⟩
          rw [add_zero, (RnWilken313.agree hR).1, R1_iff_finiteReflection]
          exact ⟨le_rfl, fun F hF => ⟨id, hF, fun _ _ _ => rfl,
            ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
             fun _ _ _ _ => Iff.rfl⟩⟩⟩
        · -- (A) `¬ rows 2 (L α) (Y α β + d)` via `WallLimit.noShort_above`.
          have hno2 : ¬ rows 2 (L α) (Y α β + d) := by
            have hdc : d < coreBound := hd.trans_lt (dp1_lt_coreBound hβ_eps)
            refine hL.noShort_above hR (lt_add_of_pos_right (Y α β) hd0)
              ((add_lt_add_iff_left _).2 hdc) fun u hu p q hp hp' hq hq' => ?_
            have hp_sub0 : 0 < p - Y α β := by
              rw [← add_lt_add_iff_left (Y α β), add_zero, Ordinal.add_sub_cancel_of_le hp.le]; exact hp
            have hp_sub : p - Y α β < d := by
              rw [← add_lt_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hp.le]; exact hp'
            have hq_sub0 : 0 < q - Y α β := by
              rw [← add_lt_add_iff_left (Y α β), add_zero, Ordinal.add_sub_cancel_of_le hq.le]; exact hq
            have hq_sub : q - Y α β < d := by
              rw [← add_lt_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hq.le]; exact hq'
            have ihp := ih (p - Y α β) hp_sub (hp_sub.le.trans hd)
            have ihq := ih (q - Y α β) hq_sub (hq_sub.le.trans hd)
            rcases lt_trichotomy u (L α) with huL | rfl | hLu
            · exact ⟨hL.const_lt huL ((L_le_Y α β).trans hp.le) ((L_le_Y α β).trans hq.le),
                iff_of_false (hL.no_rowTwo_crossing huL ((L_le_Y α β).trans hp.le))
                  (hL.no_rowTwo_crossing huL ((L_le_Y α β).trans hq.le))⟩
            · exact ⟨iff_of_true (hL.rowOne_all hR ((L_le_Y α β).trans hp.le))
                  (hL.rowOne_all hR ((L_le_Y α β).trans hq.le)),
                iff_of_false (by rw [← Ordinal.add_sub_cancel_of_le hp.le]; exact ihp.1 hp_sub0)
                  (by rw [← Ordinal.add_sub_cancel_of_le hq.le]; exact ihq.1 hq_sub0)⟩
            · rcases hu.eq_or_lt with rfl | hu_lt
              · have h1p : rows 1 (Y α β) p := by
                  rw [← Ordinal.add_sub_cancel_of_le hp.le]; exact ihp.2.1
                have h1q : rows 1 (Y α β) q := by
                  rw [← Ordinal.add_sub_cancel_of_le hq.le]; exact ihq.2.1
                have h2p : ¬ rows 2 (Y α β) p := fun h2 => by
                  have h2L := rows2_trans hR hYβ_rowTwo h2
                  rw [← Ordinal.add_sub_cancel_of_le hp.le] at h2L
                  exact ihp.1 hp_sub0 h2L
                have h2q : ¬ rows 2 (Y α β) q := fun h2 => by
                  have h2L := rows2_trans hR hYβ_rowTwo h2
                  rw [← Ordinal.add_sub_cancel_of_le hq.le] at h2L
                  exact ihq.1 hq_sub0 h2L
                exact ⟨iff_of_true h1p h1q, iff_of_false h2p h2q⟩
              · have h1p := hnot_lt hLu hu_lt hp.le
                have h1q := hnot_lt hLu hu_lt hq.le
                exact ⟨iff_of_false h1p h1q,
                  iff_of_false (fun h2 => h1p (rows2_rows1 hR h2))
                    (fun h2 => h1q (rows2_rows1 hR h2))⟩
          -- (B) `rows 1 (Y α β) (Y α β + d)` via reflection of `rows 1 β (β + d)`.
          have h1_d : rows 1 (Y α β) (Y α β + d) := by
            rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
            refine ⟨le_self_add, fun F hF => ?_⟩
            let Flow := F.filter (fun x => x < Y α β)
            let Fhi := F.filter (fun x => Y α β ≤ x)
            obtain ⟨η₀, hη₀_pos, hη₀_lt, hFlow_lt⟩ :
                ∃ η₀, 0 < η₀ ∧ η₀ < β ∧ ∀ x ∈ Flow, x < Y α η₀ := by
              by_cases hne : Flow.Nonempty
              · let m := Flow.max' hne
                have hm_lt : m < Y α β := (Finset.mem_filter.1 (Finset.max'_mem Flow hne)).2
                obtain ⟨η₀, hη₀_lt, hmη₀⟩ := exists_Y_gt_of_lt_Y_limit hβ_lim hm_lt
                refine ⟨η₀ + 1, zero_lt_one.trans_le le_add_self, hβ_lim.add_one_lt hη₀_lt,
                  fun x hx => ((Finset.le_max' Flow x hx).trans_lt hmη₀).trans
                    ((Y_strictMono α) (lt_add_one η₀))⟩
              · refine ⟨1, zero_lt_one, by simpa using hβ_lim.add_one_lt hβ_pos,
                  fun x hx => absurd ⟨x, hx⟩ hne⟩
            let G : Finset Ord :=
              insert 0 (insert η₀ (insert β (Fhi.image (fun x => β + (x - Y α β)))))
            have hG_lt : ∀ g ∈ G, g < β + d := fun g hg => by
              simp only [G, Finset.mem_insert, Finset.mem_image] at hg
              rcases hg with hg0 | hg1 | hg2 | ⟨x, hx, rfl⟩
              · rw [hg0]; exact hβ_pos.trans (lt_add_of_pos_right β hd0)
              · rw [hg1]; exact hη₀_lt.trans (lt_add_of_pos_right β hd0)
              · rw [hg2]; exact lt_add_of_pos_right β hd0
              · have hx_lt : x < Y α β + d := hF x (Finset.mem_filter.1 hx).1
                have hx_ge : Y α β ≤ x := (Finset.mem_filter.1 hx).2
                have hsub : x - Y α β < d := by
                  rw [← add_lt_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hx_ge]; exact hx_lt
                exact (add_lt_add_iff_left β).2 hsub
            have h1_βd : rows 1 β (β + d) := (pureR2_rows1_add_iff hR hβ_eps).2 hd
            rw [(RnWilken313.agree hR).1] at h1_βd
            obtain ⟨h, hh_lt, hh_fix, hh_pres⟩ :=
              ((R1_iff_finiteReflection β (β + d)).1 h1_βd).2 G hG_lt
            have hη₀_in : η₀ ∈ G := by simp [G]
            have hβ_in : β ∈ G := by simp [G]
            let η := h β
            have hhη₀ : h η₀ = η₀ := hh_fix η₀ hη₀_in hη₀_lt
            have hη₀_lt_η : η₀ < η := by
              rw [← hhη₀]; exact (hh_pres.2.1 η₀ hη₀_in β hβ_in).2 hη₀_lt
            have hη_lt_β : η < β := hh_lt β hβ_in
            have hη_pos : 0 < η := hη₀_pos.trans hη₀_lt_η
            have hη_eps : η < ε₀ := hη_lt_β.trans hβ_eps
            have hmemG : ∀ {x : Ord}, x ∈ Fhi → β + (x - Y α β) ∈ G := fun {x} hx => by
              simp only [G, Finset.mem_insert, Finset.mem_image]
              right; right; right; exact ⟨x, hx, rfl⟩
            have hη_le_h : ∀ {x : Ord}, x ∈ Fhi → η ≤ h (β + (x - Y α β)) := fun {x} hx => by
              have hle : β ≤ β + (x - Y α β) := le_self_add
              rcases hle.eq_or_lt with hEq | hlt
              · rw [← hEq]
              · exact ((hh_pres.2.1 β hβ_in _ (hmemG hx)).2 hlt).le
            have hδ_le_dp1 : ∀ {x : Ord}, x ∈ Fhi → h (β + (x - Y α β)) - η ≤ dp1 η := by
              intro x hx
              have hx_lt : x < Y α β + d := hF x (Finset.mem_filter.1 hx).1
              have hx_ge : Y α β ≤ x := (Finset.mem_filter.1 hx).2
              have hsub : x - Y α β < d := by
                rw [← add_lt_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hx_ge]; exact hx_lt
              have h1x : rows 1 β (β + (x - Y α β)) :=
                (pureR2_rows1_add_iff hR hβ_eps).2 (hsub.le.trans hd)
              have h1η : rows 1 η (h (β + (x - Y α β))) := by
                rw [(RnWilken313.agree hR).1]
                exact (hh_pres.2.2.1 β hβ_in _ (hmemG hx)).2
                  (by rw [← (RnWilken313.agree hR).1]; exact h1x)
              rw [← Ordinal.add_sub_cancel_of_le (hη_le_h hx)] at h1η
              exact (pureR2_rows1_add_iff hR hη_eps).1 h1η
            let f : Ord → Ord := fun x =>
              if x < Y α β then x else Y α η + (h (β + (x - Y α β)) - η)
            refine ⟨f, ?_, ?_, ?_⟩
            · intro x hx
              dsimp only [f]
              split_ifs with hxlt
              · exact hxlt
              · have hx_hi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, not_lt.1 hxlt⟩
                exact ((add_le_add_iff_left _).2 (hδ_le_dp1 hx_hi)).trans_lt
                  (Y_add_dp1_lt_Y_of_lt hη_eps hη_lt_β)
            · intro x _ hxlt; simp only [f, if_pos hxlt]
            · refine preservesPattern_of_lt hR fun x hx y hy hxy => ?_
              by_cases hxlt : x < Y α β
              · by_cases hylt : y < Y α β
                · simp only [f, if_pos hxlt, if_pos hylt]; exact ⟨hxy, trivial, trivial⟩
                · have hy_ge : Y α β ≤ y := not_lt.1 hylt
                  have hy_hi : y ∈ Fhi := Finset.mem_filter.2 ⟨hy, hy_ge⟩
                  have hx_low : x ∈ Flow := Finset.mem_filter.2 ⟨hx, hxlt⟩
                  have hx_lt_Yη₀ : x < Y α η₀ := hFlow_lt x hx_low
                  have hfy_ge : Y α η ≤ f y := by
                    simp only [f, if_neg hylt]; exact le_self_add
                  have hfy_le : f y ≤ Y α η + dp1 η := by
                    simp only [f, if_neg hylt]; exact (add_le_add_iff_left _).2 (hδ_le_dp1 hy_hi)
                  have hlt' : f x < f y := by
                    simp only [f, if_pos hxlt]
                    exact (hx_lt_Yη₀.trans ((Y_strictMono α) hη₀_lt_η)).trans_le hfy_ge
                  simp only [f, if_pos hxlt] at hlt' ⊢
                  rcases lt_trichotomy x (L α) with hxL | rfl | hLx
                  · exact ⟨hlt',
                      hL.const_lt hxL ((L_le_Y α η).trans hfy_ge) ((L_le_Y α β).trans hy_ge),
                      iff_of_false (hL.no_rowTwo_crossing hxL ((L_le_Y α η).trans hfy_ge))
                        (hL.no_rowTwo_crossing hxL ((L_le_Y α β).trans hy_ge))⟩
                  · have h1 : rows 1 (L α) (f y) ↔ rows 1 (L α) y :=
                      iff_of_true (hL.rowOne_all hR ((L_le_Y α η).trans hfy_ge))
                        (hL.rowOne_all hR ((L_le_Y α β).trans hy_ge))
                    have h2 : rows 2 (L α) (f y) ↔ rows 2 (L α) y := by
                      rcases hy_ge.eq_or_lt with rfl | hy_gt
                      · have hfy_eq : f (Y α β) = Y α η := by
                          simp only [f, if_neg hylt, Ordinal.sub_self, add_zero]
                          change Y α η + (η - η) = Y α η
                          rw [Ordinal.sub_self, add_zero]
                        rw [hfy_eq]
                        exact iff_of_true ((hprev_β hη_lt_β).Y_rowTwo hη_pos le_rfl) hYβ_rowTwo
                      · have hy_sub0 : 0 < y - Y α β := by
                          rw [← add_lt_add_iff_left (Y α β), add_zero,
                            Ordinal.add_sub_cancel_of_le hy_ge]; exact hy_gt
                        have hy_sub_lt : y - Y α β < d := by
                          rw [← add_lt_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hy_ge]
                          exact hF y hy
                        have h2y : ¬ rows 2 (L α) y := by
                          rw [← Ordinal.add_sub_cancel_of_le hy_ge]
                          exact (ih _ hy_sub_lt (hy_sub_lt.le.trans hd)).1 hy_sub0
                        have hδy_pos : 0 < h (β + (y - Y α β)) - η := by
                          rw [← add_lt_add_iff_left η, add_zero,
                            Ordinal.add_sub_cancel_of_le (hη_le_h hy_hi)]
                          exact (hh_pres.2.1 β hβ_in _ (hmemG hy_hi)).2
                            (lt_add_of_pos_right β hy_sub0)
                        have hfy_gt : Y α η < f y := by
                          simp only [f, if_neg hylt]; exact lt_add_of_pos_right _ hδy_pos
                        have h2fy : ¬ rows 2 (L α) (f y) := fun h2f => by
                          obtain ⟨ξ, _, hξη, hEq⟩ :=
                            ((hprev_β hη_lt_β).targets_le ((L_le_Y α η).trans_lt hfy_gt) hfy_le).1 h2f
                          exact hfy_gt.not_ge (hEq ▸ (Y_strictMono α).monotone hξη)
                        exact iff_of_false h2fy h2y
                    exact ⟨hlt', h1, h2⟩
                  · have h1fy : ¬ rows 1 x (f y) :=
                      (hprev_β hη₀_lt).no_rowOne_above hLx (hx_lt_Yη₀.le.trans le_self_add)
                        ((Y_add_dp1_lt_Y_of_lt (hη₀_lt.trans hβ_eps) hη₀_lt_η).trans_le hfy_ge)
                    have h1y : ¬ rows 1 x y := hnot_lt hLx hxlt hy_ge
                    exact ⟨hlt', iff_of_false h1fy h1y,
                      iff_of_false (fun h2 => h1fy (rows2_rows1 hR h2))
                        (fun h2 => h1y (rows2_rows1 hR h2))⟩
              · have hx_ge : Y α β ≤ x := not_lt.1 hxlt
                have hy_ge : Y α β ≤ y := hx_ge.trans hxy.le
                have hylt : ¬ y < Y α β := not_lt.2 hy_ge
                have hx_hi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, hx_ge⟩
                have hy_hi : y ∈ Fhi := Finset.mem_filter.2 ⟨hy, hy_ge⟩
                let a := x - Y α β; let b := y - Y α β
                let a' := h (β + a) - η; let b' := h (β + b) - η
                have hxa : Y α β + a = x := Ordinal.add_sub_cancel_of_le hx_ge
                have hyb : Y α β + b = y := Ordinal.add_sub_cancel_of_le hy_ge
                have hab : a < b := RnAnFamily.sub_lt_sub_of_le hx_ge hxy
                have hb_lt_d : b < d := by
                  rw [← add_lt_add_iff_left (Y α β), hyb]; exact hF y hy
                have ha'_eq : η + a' = h (β + a) := Ordinal.add_sub_cancel_of_le (hη_le_h hx_hi)
                have hb'_eq : η + b' = h (β + b) := Ordinal.add_sub_cancel_of_le (hη_le_h hy_hi)
                have ha'b' : a' < b' := by
                  rw [← add_lt_add_iff_left η, ha'_eq, hb'_eq]
                  exact (hh_pres.2.1 _ (hmemG hx_hi) _ (hmemG hy_hi)).2
                    ((add_lt_add_iff_left β).2 hab)
                have hb'_dp1 : b' ≤ dp1 η := hδ_le_dp1 hy_hi
                have hfx : f x = Y α η + a' := by simp only [f, if_neg hxlt, a, a']
                have hfy : f y = Y α η + b' := by simp only [f, if_neg hylt, b, b']
                rw [hfx, hfy]
                have hlt' : Y α η + a' < Y α η + b' := (add_lt_add_iff_left _).2 ha'b'
                rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with ha0 | ha_pos
                · have ha'0 : a' = 0 := by
                    have hEq : h (β + a) = η := by rw [← ha0, add_zero]
                    simp only [a', hEq, Ordinal.sub_self]
                  have hx_eq : x = Y α β := by rw [← hxa, ← ha0, add_zero]
                  rw [ha'0, add_zero, hx_eq, ← hyb]
                  have h1_lhs : rows 1 (Y α η) (Y α η + b') :=
                    (hprev_β hη_lt_β).Y_rowOne hη_pos le_rfl hb'_dp1
                  have h1_rhs : rows 1 (Y α β) (Y α β + b) :=
                    (ih b hb_lt_d (hb_lt_d.le.trans hd)).2.1
                  have h2_lhs : ¬ rows 2 (Y α η) (Y α η + b') := fun h2 => by
                    have h2L := rows2_trans hR ((hprev_β hη_lt_β).Y_rowTwo hη_pos le_rfl) h2
                    have hb'_pos : 0 < b' := ha'0 ▸ ha'b'
                    obtain ⟨ξ, _, hξη, hEq⟩ :=
                      ((hprev_β hη_lt_β).targets_le
                        ((L_le_Y α η).trans_lt (lt_add_of_pos_right _ hb'_pos))
                        ((add_le_add_iff_left _).2 hb'_dp1)).1 h2L
                    exact (lt_add_of_pos_right (Y α η) hb'_pos).not_ge
                      (hEq ▸ (Y_strictMono α).monotone hξη)
                  have h2_rhs : ¬ rows 2 (Y α β) (Y α β + b) := fun h2 => by
                    have h2L := rows2_trans hR hYβ_rowTwo h2
                    exact (ih b hb_lt_d (hb_lt_d.le.trans hd)).1 (ha0.symm ▸ hab) h2L
                  exact ⟨by rw [ha'0, add_zero] at hlt'; exact hlt',
                    iff_of_true h1_lhs h1_rhs, iff_of_false h2_lhs h2_rhs⟩
                · have ha'_pos : 0 < a' := by
                    rw [← add_lt_add_iff_left η, add_zero, ha'_eq]
                    exact (hh_pres.2.1 β hβ_in _ (hmemG hx_hi)).2 (lt_add_of_pos_right β ha_pos)
                  have sh_lhs := (hprev_β hη_lt_β).Y_dp1_shift hη_pos le_rfl ha'_pos ha'b'.le hb'_dp1
                  have sh_rhs := (ih b hb_lt_d (hb_lt_d.le.trans hd)).2.2 ha_pos hab.le le_rfl
                  rw [hxa, hyb] at sh_rhs
                  have ha_eps : a < ε₀ := (hab.trans hb_lt_d).trans (hd.trans_lt (dp1_lt_eps0 hβ_eps))
                  have hb_eps : b < ε₀ := hb_lt_d.trans (hd.trans_lt (dp1_lt_eps0 hβ_eps))
                  have ha'_eps : a' < ε₀ :=
                    ha'b'.trans (hb'_dp1.trans_lt (dp1_lt_eps0 hη_eps))
                  have hb'_eps : b' < ε₀ := hb'_dp1.trans_lt (dp1_lt_eps0 hη_eps)
                  have h1_mid : rows 1 a' b' ↔ rows 1 a b := by
                    rw [← rows1_add_iff_of_lt_eps0 hR hη_eps ha'_pos ha'b'.le hb'_eps,
                        ← rows1_add_iff_of_lt_eps0 hR hβ_eps ha_pos hab.le hb_eps,
                        ha'_eq, hb'_eq, (RnWilken313.agree hR).1]
                    exact hh_pres.2.2.1 _ (hmemG hx_hi) _ (hmemG hy_hi)
                  have h2_mid : rows 2 a' b' ↔ rows 2 a b :=
                    iff_of_false (not_rows2_of_lt_eps0 hR hb'_eps ha'b')
                      (not_rows2_of_lt_eps0 hR hb_eps hab)
                  exact ⟨hlt', (sh_lhs.1.trans h1_mid).trans sh_rhs.1.symm,
                    (sh_lhs.2.trans h2_mid).trans sh_rhs.2.symm⟩
          -- (C) Shift equivalence for `0 < a ≤ b ≤ d`.
          have hshift_d : ∀ {a b : Ord}, 0 < a → a ≤ b → b ≤ d →
              (rows 1 (Y α β + a) (Y α β + b) ↔ rows 1 a b) ∧
              (rows 2 (Y α β + a) (Y α β + b) ↔ rows 2 a b) := by
            intro a b ha0 hab hbd
            refine shift_of_const_on hR ha0 hab fun u hu p q hp hp' hq hq' => ?_
            have hp_sub0 : 0 < p - Y α β := by
              rw [← add_lt_add_iff_left (Y α β), add_zero, Ordinal.add_sub_cancel_of_le hp.le]; exact hp
            have hp_sub_le : p - Y α β ≤ d :=
              (by rw [← add_le_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hp.le]; exact hp' : p - Y α β ≤ b).trans hbd
            have hq_sub0 : 0 < q - Y α β := by
              rw [← add_lt_add_iff_left (Y α β), add_zero, Ordinal.add_sub_cancel_of_le hq.le]; exact hq
            have hq_sub_le : q - Y α β ≤ d :=
              (by rw [← add_le_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hq.le]; exact hq' : q - Y α β ≤ b).trans hbd
            have hno2_le : ∀ {r : Ord}, 0 < r → r ≤ d → ¬ rows 2 (L α) (Y α β + r) := by
              intro r hr0 hrd
              rcases hrd.eq_or_lt with rfl | hlt
              · exact hno2
              · exact (ih r hlt (hlt.le.trans hd)).1 hr0
            have h1_le : ∀ {r : Ord}, r ≤ d → rows 1 (Y α β) (Y α β + r) := by
              intro r hrd
              rcases hrd.eq_or_lt with rfl | hlt
              · exact h1_d
              · exact (ih r hlt (hlt.le.trans hd)).2.1
            rcases lt_trichotomy u (L α) with huL | rfl | hLu
            · exact ⟨hL.const_lt huL ((L_le_Y α β).trans hp.le) ((L_le_Y α β).trans hq.le),
                iff_of_false (hL.no_rowTwo_crossing huL ((L_le_Y α β).trans hp.le))
                  (hL.no_rowTwo_crossing huL ((L_le_Y α β).trans hq.le))⟩
            · exact ⟨iff_of_true (hL.rowOne_all hR ((L_le_Y α β).trans hp.le))
                  (hL.rowOne_all hR ((L_le_Y α β).trans hq.le)),
                iff_of_false (by rw [← Ordinal.add_sub_cancel_of_le hp.le]; exact hno2_le hp_sub0 hp_sub_le)
                  (by rw [← Ordinal.add_sub_cancel_of_le hq.le]; exact hno2_le hq_sub0 hq_sub_le)⟩
            · rcases hu.eq_or_lt with rfl | hu_lt
              · have h1p : rows 1 (Y α β) p := by
                  rw [← Ordinal.add_sub_cancel_of_le hp.le]; exact h1_le hp_sub_le
                have h1q : rows 1 (Y α β) q := by
                  rw [← Ordinal.add_sub_cancel_of_le hq.le]; exact h1_le hq_sub_le
                have h2p : ¬ rows 2 (Y α β) p := fun h2 => by
                  have h2L := rows2_trans hR hYβ_rowTwo h2
                  rw [← Ordinal.add_sub_cancel_of_le hp.le] at h2L
                  exact hno2_le hp_sub0 hp_sub_le h2L
                have h2q : ¬ rows 2 (Y α β) q := fun h2 => by
                  have h2L := rows2_trans hR hYβ_rowTwo h2
                  rw [← Ordinal.add_sub_cancel_of_le hq.le] at h2L
                  exact hno2_le hq_sub0 hq_sub_le h2L
                exact ⟨iff_of_true h1p h1q, iff_of_false h2p h2q⟩
              · have h1p := hnot_lt hLu hu_lt hp.le
                have h1q := hnot_lt hLu hu_lt hq.le
                exact ⟨iff_of_false h1p h1q,
                  iff_of_false (fun h2 => h1p (rows2_rows1 hR h2))
                    (fun h2 => h1q (rows2_rows1 hR h2))⟩
          exact ⟨fun _ => hno2, h1_d, hshift_d⟩
  -- Step 5: Sharp reach upper bound `¬ rows 1 (Y α β) z` for `Y α β + dp1 β < z`.
  have hYβ_not_rowOne : ∀ {z : Ord}, Y α β + dp1 β < z → ¬ rows 1 (Y α β) z := by
    intro z hz h1
    have h1_succ : rows 1 (Y α β) (Y α β + dp1 β + 1) :=
      rows1_between hR (le_self_add.trans le_self_add) (Order.succ_le_of_lt hz) h1
    obtain ⟨aβ, haβ⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ_eps
    let e := R1Calculator.lastExponent aβ.val
    have he_nf : ONote.NF e := R1Calculator.lastExponent_nf aβ.prop
    have hdp1_eq : dp1 β = (R1Calculator.principalSum e).repr := by
      rw [← haβ, dp1_eq_principalSum aβ]
    have hcov_Yβ : Cov1 rows e (Y α β) (Y α β + dp1 β) := by
      rw [hdp1_eq]
      exact cov1_shift_fwd hR
        (fun ha' hab' hb' => (hdp_ind (dp1 β) le_rfl).2.2 ha' hab' (hdp1_eq.symm ▸ hb') |>.1)
        (by simpa using cov1_add_witness hR he_nf (Ordinal.epsilon_pos 0))
    obtain ⟨Fcov, hFcov_le, hFcov_pres⟩ := cov1_exists_finset hcov_Yβ
    obtain ⟨β₀, hβ₀_lt, hβ₀_dp⟩ := exists_lt_forall_dp1_lt hβ_lim hβ_eps
    let F : Finset Ord :=
      insert (L α) (insert (Y α β₀) (insert (Y α β) (insert (Y α β + dp1 β) Fcov)))
    have hF_lt : ∀ x ∈ F, x < Y α β + dp1 β + 1 := fun x hx => by
      simp only [F, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | rfl | rfl | hx'
      · exact ((L_le_Y α β).trans le_self_add).trans_lt (lt_add_one _)
      · exact (((Y_strictMono α) hβ₀_lt).le.trans le_self_add).trans_lt (lt_add_one _)
      · exact (le_self_add : Y α β ≤ Y α β + dp1 β).trans_lt (lt_add_one _)
      · exact lt_add_one _
      · exact (hFcov_le x hx').trans_lt (lt_add_one _)
    rw [(RnWilken313.agree hR).1] at h1_succ
    obtain ⟨f, hf_lt, hf_fix, hf_pres⟩ :=
      ((R1_iff_finiteReflection (Y α β) (Y α β + dp1 β + 1)).1 h1_succ).2 F hF_lt
    have hL_in : L α ∈ F := by simp [F]
    have hYβ₀_in : Y α β₀ ∈ F := by simp [F]
    have hYβ_in : Y α β ∈ F := by simp [F]
    have htop_in : Y α β + dp1 β ∈ F := by simp [F]
    have hfL : f (L α) = L α := hf_fix (L α) hL_in (L_lt_Y hβ_pos)
    have hfYβ₀ : f (Y α β₀) = Y α β₀ := hf_fix (Y α β₀) hYβ₀_in ((Y_strictMono α) hβ₀_lt)
    have hYβ₀_lt_f : Y α β₀ < f (Y α β) := by
      rw [← hfYβ₀]; exact (hf_pres.2.1 _ hYβ₀_in _ hYβ_in).2 ((Y_strictMono α) hβ₀_lt)
    have hf_lt_Yβ : f (Y α β) < Y α β := hf_lt (Y α β) hYβ_in
    have h2_f : rows 2 (L α) (f (Y α β)) := by
      rw [← hfL, (RnWilken313.agree hR).2]
      exact (hf_pres.2.2.2 _ hL_in _ hYβ_in).2
        (by rw [← (RnWilken313.agree hR).2]; exact hYβ_rowTwo)
    obtain ⟨η', hη'_lt, hf_lt_η'⟩ := exists_Y_gt_of_lt_Y_limit hβ_lim hf_lt_Yβ
    obtain ⟨η, hη_pos, hη_le_η', hf_eq_Yη⟩ :=
      ((hprev_β hη'_lt).targets_le ((L_le_Y α β₀).trans_lt hYβ₀_lt_f)
        (hf_lt_η'.le.trans le_self_add)).1 h2_f
    have hη_lt_β : η < β := hη_le_η'.trans_lt hη'_lt
    have hβ₀_lt_η : β₀ < η := (Y_strictMono α).lt_iff_lt.1 (hf_eq_Yη ▸ hYβ₀_lt_f)
    have h1_f : rows 1 (Y α η) (f (Y α β + dp1 β)) := by
      rw [← hf_eq_Yη, (RnWilken313.agree hR).1]
      exact (hf_pres.2.2.1 _ hYβ_in _ htop_in).2
        (by rw [← (RnWilken313.agree hR).1]; exact (hdp_ind (dp1 β) le_rfl).2.1)
    have hf_le_top : f (Y α β + dp1 β) ≤ Y α η + dp1 η := by
      by_contra hgt
      exact (hprev_β hη_lt_β).Y_not_rowOne hη_pos le_rfl (not_le.1 hgt) h1_f
    have hYη_le_ftop : Y α η ≤ f (Y α β + dp1 β) := by
      rw [← hf_eq_Yη]
      rcases (le_self_add : Y α β ≤ Y α β + dp1 β).eq_or_lt with hEq | hlt
      · rw [← hEq]
      · exact ((hf_pres.2.1 _ hYβ_in _ htop_in).2 hlt).le
    have hcov_f : Cov1 rows e (Y α η) (f (Y α β + dp1 β)) := by
      rw [← hf_eq_Yη]
      refine hFcov_pres f
        (fun x hx y hy hxy => (hf_pres.2.1 x (by simp [F, hx]) y (by simp [F, hy])).2 hxy)
        (fun x hx y hy h1xy => by
          rw [(RnWilken313.agree hR).1]
          exact (hf_pres.2.2.1 x (by simp [F, hx]) y (by simp [F, hy])).2
            (by rw [← (RnWilken313.agree hR).1]; exact h1xy))
    have hcov0 : Cov1 rows e 0 (f (Y α β + dp1 β) - Y α η) :=
      cov1_shift_bwd hYη_le_ftop hf_le_top
        (fun ha' hab' hb' => ((hprev_β hη_lt_β).Y_dp1_shift hη_pos le_rfl ha' hab' hb').1) hcov_f
    have hpe_le : (R1Calculator.principalSum e).repr ≤ f (Y α β + dp1 β) - Y α η := by
      have h := cov1_le_of_lt_eps0 hR he_nf (Ordinal.epsilon_pos 0) hcov0
      simpa using h
    have hsub_le_dp1η : f (Y α β + dp1 β) - Y α η ≤ dp1 η := by
      rw [← add_le_add_iff_left (Y α η), Ordinal.add_sub_cancel_of_le hYη_le_ftop]
      exact hf_le_top
    have hdp_le : dp1 β ≤ dp1 η := by rw [hdp1_eq]; exact hpe_le.trans hsub_le_dp1η
    exact (hβ₀_dp hβ₀_lt_η hη_lt_β).not_ge hdp_le
  -- Assemble `Prefix rows α β`.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro η hη0 hη_le
    rcases hη_le.eq_or_lt with rfl | hlt
    · exact hYβ_rowTwo
    · exact (hprev_β hlt).Y_rowTwo hη0 le_rfl
  · intro η hη0 hη_le u hu
    rcases hη_le.eq_or_lt with rfl | hlt
    · exact hYβ_unique hu
    · exact (hprev_β hlt).Y_unique hη0 le_rfl hu
  · intro η d hη0 hη_le hd
    rcases hη_le.eq_or_lt with rfl | hlt
    · exact (hdp_ind d hd).2.1
    · exact (hprev_β hlt).Y_rowOne hη0 le_rfl hd
  · intro η z hη0 hη_le hz
    rcases hη_le.eq_or_lt with rfl | hlt
    · exact hYβ_not_rowOne hz
    · exact (hprev_β hlt).Y_not_rowOne hη0 le_rfl hz
  · intro η hη_lt a b ha0 hab hbc
    exact (hprev_β (hβ_lim.add_one_lt hη_lt)).Y_block_shift (lt_add_one η) ha0 hab hbc
  · intro η hη0 hη_le a b ha0 hab hb
    rcases hη_le.eq_or_lt with rfl | hlt
    · exact (hdp_ind (dp1 β) le_rfl).2.2 ha0 hab hb
    · exact (hprev_β hlt).Y_dp1_shift hη0 le_rfl ha0 hab hb
  · intro y hLy hy
    rcases lt_or_ge y (Y α β) with hy_lt | hy_ge
    · obtain ⟨η', hη'_lt, hy_lt_η'⟩ := exists_Y_gt_of_lt_Y_limit hβ_lim hy_lt
      rw [(hprev_β hη'_lt).targets_le hLy (hy_lt_η'.le.trans le_self_add)]
      constructor
      · rintro ⟨ξ, hξ0, hξη', rfl⟩; exact ⟨ξ, hξ0, hξη'.trans hη'_lt.le, rfl⟩
      · rintro ⟨ξ, hξ0, _, rfl⟩
        exact ⟨ξ, hξ0, ((Y_strictMono α).lt_iff_lt.1 hy_lt_η').le, rfl⟩
    · rcases hy_ge.eq_or_lt with hEq | hy_gt
      · rw [← hEq]; exact iff_of_true hYβ_rowTwo ⟨β, hβ_pos, le_rfl, rfl⟩
      · have hd0 : 0 < y - Y α β := by
          rw [← add_lt_add_iff_left (Y α β), add_zero, Ordinal.add_sub_cancel_of_le hy_ge]; exact hy_gt
        have hd_le : y - Y α β ≤ dp1 β := by
          rw [← add_le_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hy_ge]; exact hy
        refine iff_of_false (by rw [← Ordinal.add_sub_cancel_of_le hy_ge]; exact (hdp_ind _ hd_le).1 hd0) ?_
        rintro ⟨ξ, _, hξβ, rfl⟩
        exact hy_gt.not_ge ((Y_strictMono α).monotone hξβ)
  · intro u z hLu hu hz
    rcases lt_or_ge u (Y α β) with hu_lt | hu_ge
    · exact hnot_lt hLu hu_lt (le_self_add.trans hz.le)
    · intro h1
      have hsub : u - Y α β ≤ dp1 β := by
        rw [← add_le_add_iff_left (Y α β), Ordinal.add_sub_cancel_of_le hu_ge]; exact hu
      have h1_Yβ_u : rows 1 (Y α β) u := by
        rw [← Ordinal.add_sub_cancel_of_le hu_ge]; exact (hdp_ind _ hsub).2.1
      exact hYβ_not_rowOne hz (RnKappaIndex.rows1_trans hR h1_Yβ_u h1)

/-- Full inner induction: `Prefix rows α β` for all `β ≤ α`. -/
private theorem prefix_of_le (hR : presents (· ≤ 2) false rows) {α : Ord}
    (hα_eps : α < ε₀) (hprev : ∀ {γ : Ord}, γ < α → Stage rows γ)
    (hL : WallLimit rows (L α)) : ∀ {β : Ord}, β ≤ α → Prefix rows α β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
      intro hβα
      rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨η, rfl⟩ | hlim
      · exact prefix_zero rows α
      · have hη_lt : η < α := (lt_add_one η).trans_le (by simpa [Order.succ_eq_add_one] using hβα)
        simpa [Order.succ_eq_add_one] using
          prefix_succ hR hα_eps hη_lt hprev hL (ih η (lt_add_one η) hη_lt.le)
      · exact prefix_limit hR hα_eps hlim hβα hL fun {η} hη => ih η hη (hη.le.trans hβα)

/-! ### 5. `R1Calculator` numerical checks (`by decide`) and axiom audit -/

section NumericalChecks

private def n0 : ONote := .zero
private def n1 : ONote := .oadd n0 1 n0
private def n2 : ONote := .oadd n0 2 n0
private def nω : ONote := .oadd n1 1 n0
private def nω2 : ONote := .oadd n2 1 n0
private def nωω : ONote := .oadd nω 1 n0
private def nωω1 : ONote := .oadd (.oadd n1 1 n1) 1 n0
private def nωω2 : ONote := .oadd nω2 1 n0

example : R1Calculator.endpoint nω = .oadd n1 1 n1 := by decide
example : R1Calculator.endpoint nω2 = .oadd n2 1 (.oadd n1 1 n1) := by decide
example : R1Calculator.endpoint nωω = .oadd nω 1 nω := by decide
example : R1Calculator.endpoint nωω1 = .oadd (.oadd n1 1 n1) 1 (.oadd nω 1 n1) := by decide
example : R1Calculator.endpoint nωω2 = .oadd nω2 1 (.oadd nω 1 nω) := by decide

end NumericalChecks

#print axioms pureR2_rows1_add_iff
#print axioms dp1_hardWall
#print axioms exists_lt_forall_dp1_lt
#print axioms cov1_le_of_lt_eps0
#print axioms cov1_add_witness
#print axioms reflect_targetCovBelow
#print axioms targetCov_shift_bwd
#print axioms WallLimit.rowTwo_of_prefix_iso
#print axioms targetCov_le_stage
#print axioms targetCovBelow_at_L
#print axioms prefix_of_le

end LogicUnity.CrossRepo.RnBeyondCoreEps0

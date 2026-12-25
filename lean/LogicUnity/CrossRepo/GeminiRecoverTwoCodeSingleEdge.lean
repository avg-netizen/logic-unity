import LogicUnity.CrossRepo.GeminiRecoverMultiPoints

/-!
# RECOVER: Unconditional All-`n` Invariance for Two-Code Patterns with One Active Mover

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with **general, stage-independent (`∀ n`) laws** for two arbitrary
codes `W = {w₁, w₂}` (arbitrary depth, no stage bound `n`, no relation between movers or
limit ranks, no `Leveled` hypothesis beyond `Self ho`):

1. **Universal Mover Laws**:
   - `exists_kappa_lt_crit_le_act`: for any two strong movers `g, h : Self ho` with
     `crit g < crit h`, there is `r : ℕ` with `crit g ≤ kappa g r < crit h ≤ g(kappa g r)`.
   - `exists_ge_max_crit_act_ne`: for any two strong movers `g, h : Self ho` with
     `crit g ≠ crit h`, there is `x ≥ max (crit g) (crit h)` with `g(x) ≠ h(x)`.
   - `act_kappa_add_crit_ne`: for `crit h < crit g` and any `r₁, r₂ : ℕ`,
     `h(kappa g r₁) + h(crit h) ≠ kappa g r₂ + crit h`.
2. **Unconditional All-`n` Two-Point, Two-Code Single-Edge Invariance**:
   - `two_invariant_two_codes_single_edge`: for any two strong movers `z, z'` at any limit
     ranks `o, o'`, any two codes `w₁, w₂ : Code`, and any `P : Pattern (Fin 2)` with no
     coincident transfer edge (`∀ i j, P.lt i j → ¬ (P.move w₁ i j ∧ P.move w₂ i j)`),
     if `crit(w₁) ≠ crit(w₂)` (or `w₁ = w₂`, or `w₁` and `w₂` differ on some `γ k`), then
     `Observes z {w₁, w₂} P ↔ Observes z' {w₁, w₂} P`.
   - `two_invariant_two_codes_single_edge_of_crit_ne`: clean specialization for
     `crit(eval z w₁) ≠ crit(eval z w₂)`.
3. **Unconditional All-`n`, Arbitrary-Finite-`I` Two-Code Invariance (Passive Lower Critical)**:
   - `fin_invariant_two_codes_passive_lower_crit`: for EVERY finite `I`, any two strong
     movers `z, z'` at any limit ranks `o, o'`, any two codes `w₁, w₂ : Code` with
     `crit(eval z w₂) < crit(eval z w₁)`, and any `P : Pattern I` such that `w₂` has no
     cross-point move edges (`∀ i j, (P.lt i j ∨ P.lt j i) → ¬ P.move w₂ i j`),
     `Observes z {w₁, w₂} P ↔ Observes z' {w₁, w₂} P`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas DotRecoverFullActualOrbitIff GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverUnrelatedMovers2 hiding Letters Signature sig output Atlas
open scoped Classical

universe u v w

/-! ## Section 1. Universal Ordinal-Arithmetic & Mover Laws -/

section MoverLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma Alg

theorem nat_lt_crit (g : Self ho) (n : ℕ) : (n : Ordinal.{u}) < ((Alg).crit g).val :=
  (Ordinal.natCast_lt_omega0 n).trans (Strong.above_omega (a := g.val) g.prop)

theorem nat_lt_o (g : Self ho) (n : ℕ) : (n : Ordinal.{u}) < o :=
  (nat_lt_crit g n).trans ((Alg).crit g).prop

theorem act_nat (g : Self ho) (n : ℕ) (hn : (n : Ordinal.{u}) < o) :
    ((Alg).act g ⟨(n : Ordinal.{u}), hn⟩).val = (n : Ordinal.{u}) := by
  have hlt : (⟨(n : Ordinal.{u}), hn⟩ : Set.Iio o) < (Alg).crit g :=
    Subtype.coe_lt_coe.mp (nat_lt_crit g n)
  exact congrArg Subtype.val ((Alg).crit_fix g _ hlt)

theorem kappa_isCrit (g : Self ho) : ∀ r : ℕ, ∃ u : Self ho, (Alg).crit u = kappa Alg g r
  | 0 => ⟨g, rfl⟩
  | r + 1 => by
    obtain ⟨u, hu⟩ := kappa_isCrit g r
    refine ⟨(Alg).app g u, ?_⟩
    rw [(Alg).crit_app g u, hu]
    rfl

theorem act_isCrit (h g : Self ho) : ∃ u : Self ho, (Alg).crit u = (Alg).act h ((Alg).crit g) :=
  ⟨(Alg).app h g, (Alg).crit_app h g⟩

theorem act_kappa_isCrit (h g : Self ho) (r : ℕ) :
    ∃ u : Self ho, (Alg).crit u = (Alg).act h (kappa Alg g r) := by
  obtain ⟨v, hv⟩ := kappa_isCrit g r
  rw [← hv]
  exact act_isCrit h v

theorem add_lt_of_isCrit {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c)
    {α β : Set.Iio o} (hα : α < c) (hβ : β < c) : α.val + β.val < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact add_lt_crit u hα hβ

theorem prelimit_of_isCrit {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c) :
    IsSuccPrelimit c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact Strong.prelimit u.prop

theorem pos_of_isCrit {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c) :
    (0 : Ordinal.{u}) < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact omega0_pos.trans (Strong.above_omega (a := u.val) u.prop)

theorem kappa_strictMono (g : Self ho) : StrictMono (kappa Alg g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact (Alg).crit_lt g
  | succ k ih => exact (Alg).act_strictMono g ih

theorem kappa_ge_crit (g : Self ho) (r : ℕ) : (Alg).crit g ≤ kappa Alg g r :=
  (kappa_strictMono g).monotone (Nat.zero_le r)

/-- Right-cancellation of finite natural summands in ordinal addition. -/
theorem ord_add_nat_cancel_right {α β : Ordinal.{u}} :
    ∀ n : ℕ, α + (n : Ordinal.{u}) = β + (n : Ordinal.{u}) → α = β
  | 0, h => by simpa using h
  | n + 1, h => by
    have h' : Order.succ (α + (n : Ordinal.{u})) = Order.succ (β + (n : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one]
      simpa [Nat.cast_succ, add_assoc] using h
    exact ord_add_nat_cancel_right n (Order.succ_eq_succ_iff.mp h')

/-- Unique decomposition `L + n` for a limit ordinal `L` and a finite `n : ℕ`. -/
theorem prelimit_add_nat_inj {L₁ L₂ : Ordinal.{u}}
    (h₁ : IsSuccPrelimit L₁) (h₂ : IsSuccPrelimit L₂) {a b : ℕ}
    (heq : L₁ + (a : Ordinal.{u}) = L₂ + (b : Ordinal.{u})) : L₁ = L₂ ∧ a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = (d + 1) + a := ⟨b - a - 1, by omega⟩
    have h1 : L₁ + (a : Ordinal.{u}) = (L₂ + ((d + 1 : ℕ) : Ordinal.{u})) + (a : Ordinal.{u}) := by
      simpa [Nat.cast_add, add_assoc] using heq
    have h2 : L₁ = L₂ + ((d + 1 : ℕ) : Ordinal.{u}) := ord_add_nat_cancel_right a h1
    have h3 : L₁ = Order.succ (L₂ + (d : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one]
      simpa [Nat.cast_succ, add_assoc] using h2
    rw [h3] at h₁
    exact Order.not_isSuccPrelimit_succ _ h₁
  · exact ⟨ord_add_nat_cancel_right a heq, rfl⟩
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = (d + 1) + b := ⟨a - b - 1, by omega⟩
    have h1 : (L₁ + ((d + 1 : ℕ) : Ordinal.{u})) + (b : Ordinal.{u}) = L₂ + (b : Ordinal.{u}) := by
      simpa [Nat.cast_add, add_assoc] using heq
    have h2 : L₁ + ((d + 1 : ℕ) : Ordinal.{u}) = L₂ := ord_add_nat_cancel_right b h1
    have h3 : L₂ = Order.succ (L₁ + (d : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one]
      simpa [Nat.cast_succ, add_assoc] using h2.symm
    rw [h3] at h₂
    exact Order.not_isSuccPrelimit_succ _ h₂

theorem isSuccPrelimit_add_of_pos {α β : Ordinal.{u}} (hβ : IsSuccPrelimit β) (hβ0 : 0 < β) :
    IsSuccPrelimit (α + β) := by
  intro b hb
  have hlt : b < α + β := hb.lt
  rcases lt_or_ge b α with hba | hab
  · have hle : Order.succ b ≤ α := Order.succ_le_of_lt hba
    have hα_lt : α < α + β := by simpa using (add_lt_add_iff_left α).mpr hβ0
    exact hb.2 (Order.lt_succ b) (hle.trans_lt hα_lt)
  · obtain ⟨y, rfl⟩ := exists_add_of_le hab
    have hy : y < β := (add_lt_add_iff_left α).mp hlt
    have hsy : Order.succ y < β := hβ.succ_lt hy
    have hlt1 : α + y < α + Order.succ y := (add_lt_add_iff_left α).mpr (Order.lt_succ y)
    have hlt2 : α + Order.succ y < α + β := (add_lt_add_iff_left α).mpr hsy
    exact hb.2 hlt1 hlt2

/-- **Universal Critical-Jump Crossing Law**:
    for any two strong movers `g, h : Self ho` with `crit g < crit h`, there is a
    critical-orbit point `kappa g r` with `crit g ≤ kappa g r < crit h ≤ g(kappa g r)`. -/
theorem exists_kappa_lt_crit_le_act (g h : Self ho) (hgh : (Alg).crit g < (Alg).crit h) :
    ∃ r : ℕ, (Alg).crit g ≤ kappa Alg g r ∧ kappa Alg g r < (Alg).crit h ∧
      (Alg).crit h ≤ (Alg).act g (kappa Alg g r) := by
  have hex : ∃ k : ℕ, (Alg).crit h < kappa Alg g k := orbit_cofinal g ((Alg).crit h)
  let k := Nat.find hex
  have hk_spec : (Alg).crit h < kappa Alg g k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk_spec
    exact hgh.asymm hk_spec
  let m := k - 1
  have hm_succ : m + 1 = k := by omega
  have hm_le : kappa Alg g m ≤ (Alg).crit h :=
    not_lt.mp (Nat.find_min hex (show m < k by omega))
  rcases hm_le.eq_or_lt with hmeq | hmlt
  · have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hmeq
      exact hgh.ne hmeq
    let r := m - 1
    have hr_succ : r + 1 = m := by omega
    refine ⟨r, kappa_ge_crit g r, ?_, ?_⟩
    · rw [← hmeq, ← hr_succ]
      exact kappa_strictMono g (Nat.lt_succ_self r)
    · change (Alg).crit h ≤ kappa Alg g (r + 1)
      rw [hr_succ, hmeq]
  · refine ⟨m, kappa_ge_crit g m, hmlt, ?_⟩
    change (Alg).crit h ≤ kappa Alg g (m + 1)
    rw [hm_succ]
    exact hk_spec.le

/-- **Universal Distinct-Critical Separation Law**:
    for any two strong movers `g, h : Self ho` with `crit g ≠ crit h`, there exists
    `x ≥ max (crit g) (crit h)` with `g(x) ≠ h(x)`. -/
theorem exists_ge_max_crit_act_ne (g h : Self ho) (hne : (Alg).crit g ≠ (Alg).crit h) :
    ∃ x : Set.Iio o, max ((Alg).crit g) ((Alg).crit h) ≤ x ∧
      (Alg).act g x ≠ (Alg).act h x := by
  have aux : ∀ a b : Self ho, (Alg).crit a < (Alg).crit b →
      ∃ x : Set.Iio o, (Alg).crit b ≤ x ∧ (Alg).act a x ≠ (Alg).act b x := by
    intro a b hab
    by_cases h0 : (Alg).act a ((Alg).crit b) ≠ (Alg).act b ((Alg).crit b)
    · exact ⟨(Alg).crit b, le_rfl, h0⟩
    · push Not at h0
      have hsum_lt_b1 : ((Alg).crit b).val + ((Alg).crit a).val <
          ((Alg).act b ((Alg).crit b)).val :=
        add_lt_of_isCrit (act_isCrit b b) ((Alg).crit_lt b) (hab.trans ((Alg).crit_lt b))
      have hsum_lt_o : ((Alg).crit b).val + ((Alg).crit a).val < o :=
        hsum_lt_b1.trans ((Alg).act b ((Alg).crit b)).prop
      let x : Set.Iio o := ⟨((Alg).crit b).val + ((Alg).crit a).val, hsum_lt_o⟩
      refine ⟨x, Subtype.coe_le_coe.mp le_self_add, ?_⟩
      intro heq
      have hval := congrArg Subtype.val heq
      rw [act_add a ((Alg).crit b) ((Alg).crit a) hsum_lt_o,
          act_add b ((Alg).crit b) ((Alg).crit a) hsum_lt_o,
          h0, (Alg).crit_fix b ((Alg).crit a) hab] at hval
      have hlt : ((Alg).act b ((Alg).crit b)).val + ((Alg).crit a).val <
          ((Alg).act b ((Alg).crit b)).val + ((Alg).act a ((Alg).crit a)).val :=
        (add_lt_add_iff_left _).mpr (Subtype.coe_lt_coe.mpr ((Alg).crit_lt a))
      exact hlt.ne' hval
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hx, hact⟩ := aux g h hlt
    exact ⟨x, max_le (hlt.le.trans hx) hx, hact⟩
  · obtain ⟨x, hx, hact⟩ := aux h g hgt
    exact ⟨x, max_le hx (hgt.le.trans hx), hact.symm⟩

/-- **Critical-Point Additive Separation**:
    when `crit h < crit g`, `h(kappa g r₁) + h(crit h)` never equals `kappa g r₂ + crit h`. -/
theorem act_kappa_add_crit_ne (g h : Self ho) (hhg : (Alg).crit h < (Alg).crit g) (r₁ r₂ : ℕ) :
    ((Alg).act h (kappa Alg g r₁)).val + ((Alg).act h ((Alg).crit h)).val ≠
      (kappa Alg g r₂).val + ((Alg).crit h).val := by
  intro heq
  have h1 : (Alg).act h ((Alg).crit h) < (Alg).act h (kappa Alg g r₁) :=
    (Alg).act_strictMono h (hhg.trans_le (kappa_ge_crit g r₁))
  have h2 : (Alg).crit h < kappa Alg g r₂ :=
    hhg.trans_le (kappa_ge_crit g r₂)
  rcases lt_trichotomy ((Alg).act h (kappa Alg g r₁)) (kappa Alg g r₂) with hlt | hEq | hgt
  · have hsum := add_lt_of_isCrit (kappa_isCrit g r₂) hlt (h1.trans hlt)
    have hle : (kappa Alg g r₂).val ≤ (kappa Alg g r₂).val + ((Alg).crit h).val :=
      le_self_add
    exact (hsum.trans_le hle).ne heq
  · rw [hEq] at heq
    have hcancel : ((Alg).act h ((Alg).crit h)).val = ((Alg).crit h).val :=
      add_left_cancel heq
    exact ((Alg).crit_lt h).ne' (Subtype.ext hcancel)
  · have hsum := add_lt_of_isCrit (act_kappa_isCrit h g r₁) hgt (h2.trans hgt)
    have hle : ((Alg).act h (kappa Alg g r₁)).val ≤
        ((Alg).act h (kappa Alg g r₁)).val + ((Alg).act h ((Alg).crit h)).val :=
      le_self_add
    exact (hsum.trans_le hle).ne heq.symm

end MoverLaws

/-! ## Section 2. Unconditional All-`n` Two-Point, Two-Code Single-Edge Invariance -/

section TwoPointTwoCodes

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma Alg
local notation "γ'" => RealizeAbstractTables.gamma Alg'

/-- Exact condition for a two-point ordered pattern `0 < 1` on `{w₁, w₂}` where
    `w₁` sends `0 ↦ 1` and `w₂` does not send `0 ↦ 1`. -/
private theorem two_codes_one_edge_iff_ordered (z : Self ho) (w₁ w₂ : Code)
    (P : Pattern (Fin 2)) (h01 : P.lt 0 1) (he1 : P.move w₁ 0 1) (hne2 : ¬ P.move w₂ 0 1)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      ¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
      ¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 0 ∧ ¬ P.move w₁ 1 1 ∧
      ¬ P.move w₂ 1 0 ∧
      ((P.move w₂ 0 0 ∧ P.move w₂ 1 1 ∧
          (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) <
            (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∨
       (P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧
          (Alg).crit (RealizeQiSource.eval Cmp z w₁) < (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∨
       (¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧
          RealizeQiSource.eval Cmp z w₁ ≠ RealizeQiSource.eval Cmp z w₂)) := by
  let g := RealizeQiSource.eval Cmp z w₁
  let h := RealizeQiSource.eval Cmp z w₂
  have hw₁ : w₁ ∈ ({w₁, w₂} : Set Code) := Set.mem_insert w₁ {w₂}
  have hw₂ : w₂ ∈ ({w₁, w₂} : Set Code) := Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂)
  constructor
  · rintro ⟨x, hlt, hmv⟩
    have hx01 : x 0 < x 1 := (hlt 0 1).mpr h01
    have hgx0 : (Alg).act g (x 0) = x 1 := (hmv w₁ hw₁ 0 1).mpr he1
    have hge_g : (Alg).crit g ≤ x 0 := by
      by_contra hlt_g
      have hfix := (Alg).crit_fix g (x 0) (not_le.mp hlt_g)
      exact hx01.ne (hfix.symm.trans hgx0)
    have hgx0_gt : x 0 < (Alg).act g (x 0) := hgx0.symm ▸ hx01
    have hgx1_gt : x 1 < (Alg).act g (x 1) := by
      have : (Alg).crit g < x 1 := hge_g.trans_lt hx01
      exact lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
        (fun heq => this.not_gt ((RoadRecover.fixed_iff g (x 1)).mp heq.symm))
    have hne_gh : (Alg).act h (x 0) ≠ (Alg).act g (x 0) := by
      rw [hgx0]
      exact fun heq => hne2 ((hmv w₂ hw₂ 0 1).mp heq)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h0 => (lt_irrefl (x 0)) ((hlt 0 0).mpr h0)
    · exact fun h1 => (lt_irrefl (x 1)) ((hlt 1 1).mpr h1)
    · exact fun h10 => hx01.asymm ((hlt 1 0).mpr h10)
    · intro h00
      exact hx01.ne (((hmv w₁ hw₁ 0 0).mpr h00).symm.trans hgx0)
    · intro h10
      have h1 := (hmv w₁ hw₁ 1 0).mpr h10
      exact (hx01.trans hgx1_gt).ne h1.symm
    · intro h11
      exact hgx1_gt.ne' ((hmv w₁ hw₁ 1 1).mpr h11)
    · intro h10
      have h1 := (hmv w₂ hw₂ 1 0).mpr h10
      have hle : x 1 ≤ (Alg).act h (x 1) := ((Alg).act_strictMono h).le_apply
      rw [h1] at hle
      exact hx01.not_ge hle
    · by_cases hx0h : x 0 < (Alg).crit h
      · have hm200 : P.move w₂ 0 0 := (hmv w₂ hw₂ 0 0).mp ((RoadRecover.fixed_iff h (x 0)).mpr hx0h)
        by_cases hx1h : x 1 < (Alg).crit h
        · left
          have hm211 : P.move w₂ 1 1 := (hmv w₂ hw₂ 1 1).mp ((RoadRecover.fixed_iff h (x 1)).mpr hx1h)
          have hgg : (Alg).act g ((Alg).crit g) ≤ x 1 := by
            rw [← hgx0]; exact ((Alg).act_strictMono g).monotone hge_g
          exact ⟨hm200, hm211, hgg.trans_lt hx1h⟩
        · right; left
          have hnm211 : ¬ P.move w₂ 1 1 := fun hm =>
            hx1h ((RoadRecover.fixed_iff h (x 1)).mp ((hmv w₂ hw₂ 1 1).mpr hm))
          exact ⟨hm200, hnm211, hge_g.trans_lt hx0h⟩
      · right; right
        have hnm200 : ¬ P.move w₂ 0 0 := fun hm =>
          hx0h ((RoadRecover.fixed_iff h (x 0)).mp ((hmv w₂ hw₂ 0 0).mpr hm))
        have hnm211 : ¬ P.move w₂ 1 1 := fun hm => by
          have hx1h := (RoadRecover.fixed_iff h (x 1)).mp ((hmv w₂ hw₂ 1 1).mpr hm)
          exact hx0h (hx01.trans hx1h)
        have hgh_ne : g ≠ h := fun heq => hne_gh (by rw [heq])
        exact ⟨hnm200, hnm211, hgh_ne⟩
  · rintro ⟨hn00, hn11, hn10, hnw100, hnw110, hnw111, hnw210, hcases⟩
    have build : ∀ (x₀ : Set.Iio o),
        (Alg).crit g ≤ x₀ →
        (x₀ < (Alg).crit h ↔ P.move w₂ 0 0) →
        ((Alg).act g x₀ < (Alg).crit h ↔ P.move w₂ 1 1) →
        (Alg).act h x₀ ≠ (Alg).act g x₀ →
        Observes Cmp z ({w₁, w₂} : Set Code) P := by
      intro x₀ hge hx0h hgx0h hne
      let x : Fin 2 → Set.Iio o := ![x₀, (Alg).act g x₀]
      have hx01 : x₀ < (Alg).act g x₀ := by
        exact lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
          (fun heq => hge.not_gt ((RoadRecover.fixed_iff g x₀).mp heq.symm))
      have hgx1_gt : (Alg).act g x₀ < (Alg).act g ((Alg).act g x₀) :=
        (Alg).act_strictMono g hx01
      refine ⟨x, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j
        · exact iff_of_false (lt_irrefl _) hn00
        · exact iff_of_true hx01 h01
        · exact iff_of_false hx01.asymm hn10
        · exact iff_of_false (lt_irrefl _) hn11
      · intro w hw i j
        rcases Set.mem_insert_iff.mp hw with rfl | hw'
        · fin_cases i <;> fin_cases j
          · exact iff_of_false hx01.ne' hnw100
          · exact iff_of_true rfl he1
          · exact iff_of_false (hx01.trans hgx1_gt).ne' hnw110
          · exact iff_of_false hgx1_gt.ne' hnw111
        · have hw_eq : w = w₂ := Set.mem_singleton_iff.mp hw'
          subst hw_eq
          fin_cases i <;> fin_cases j
          · exact (RoadRecover.fixed_iff h x₀).trans hx0h
          · exact iff_of_false hne hne2
          · refine iff_of_false (fun heq => ?_) hnw210
            have hle : (Alg).act g x₀ ≤ (Alg).act h ((Alg).act g x₀) :=
              ((Alg).act_strictMono h).le_apply
            dsimp [x] at heq
            rw [heq] at hle
            exact hx01.not_ge hle
          · exact (RoadRecover.fixed_iff h ((Alg).act g x₀)).trans hgx0h
    rcases hcases with ⟨hm200, hm211, hgg⟩ | ⟨hm200, hnm211, hgh⟩ | ⟨hnm200, hnm211, hgh_ne⟩
    · apply build ((Alg).crit g) le_rfl
      · exact iff_of_true (((Alg).crit_lt g).trans hgg) hm200
      · exact iff_of_true hgg hm211
      · rw [(Alg).crit_fix h ((Alg).crit g) (((Alg).crit_lt g).trans hgg)]
        exact ((Alg).crit_lt g).ne
    · obtain ⟨r, hge_r, hlt_r, hact_r⟩ := exists_kappa_lt_crit_le_act g h hgh
      apply build (kappa Alg g r) hge_r
      · exact iff_of_true hlt_r hm200
      · exact iff_of_false hact_r.not_gt hnm211
      · rw [(Alg).crit_fix h (kappa Alg g r) hlt_r]
        exact (hlt_r.trans_le hact_r).ne
    · have hex : ∃ x₀ : Set.Iio o, max ((Alg).crit g) ((Alg).crit h) ≤ x₀ ∧
          (Alg).act g x₀ ≠ (Alg).act h x₀ := by
        rcases hsep with hcrit_ne | heq | ⟨k, hk⟩
        · exact exists_ge_max_crit_act_ne g h hcrit_ne
        · exact absurd heq hgh_ne
        · by_cases hcrit_ne : (Alg).crit g ≠ (Alg).crit h
          · exact exists_ge_max_crit_act_ne g h hcrit_ne
          · push Not at hcrit_ne
            refine ⟨γ z k, ?_, hk⟩
            rw [hcrit_ne, max_self]
            by_contra hlt_k
            have h1 := (Alg).crit_fix g (γ z k) (hcrit_ne.symm ▸ not_le.mp hlt_k)
            have h2 := (Alg).crit_fix h (γ z k) (not_le.mp hlt_k)
            exact hk (h1.trans h2.symm)
      obtain ⟨x₀, hx₀_ge, hx₀_ne⟩ := hex
      have hge_g : (Alg).crit g ≤ x₀ := (le_max_left _ _).trans hx₀_ge
      have hge_h : (Alg).crit h ≤ x₀ := (le_max_right _ _).trans hx₀_ge
      have hgx₀_gt : x₀ < (Alg).act g x₀ :=
        lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
          (fun heq => hge_g.not_gt ((RoadRecover.fixed_iff g x₀).mp heq.symm))
      apply build x₀ hge_g
      · exact iff_of_false hge_h.not_gt hnm200
      · exact iff_of_false (hge_h.trans hgx₀_gt.le).not_gt hnm211
      · exact hx₀_ne.symm

/-- **Unconditional All-`n` Two-Point, Two-Code Single-Edge Invariance**:
    for any two strong movers `z, z'` at any limit ranks `o, o'`, any two codes `w₁, w₂ : Code`
    (arbitrary depth, no stage bound `n`), and any `P : Pattern (Fin 2)` with no coincident
    transfer edge, if `w₁` and `w₂` have distinct critical points (or agree everywhere, or
    differ on some `γ k`), then `Observes z {w₁, w₂} P ↔ Observes z' {w₁, w₂} P`. -/
theorem two_invariant_two_codes_single_edge (z : Self ho) (z' : Self ho')
    (w₁ w₂ : Code) (P : Pattern (Fin 2))
    (hno_coinc : ∀ i j : Fin 2, P.lt i j → ¬ (P.move w₁ i j ∧ P.move w₂ i j))
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hpi := RoadRecover.programs_invariant H z L z' L' w₁ w₂
  have hpi' := RoadRecover.programs_invariant H z L z' L' w₂ w₁
  have hcrit_eq : ((Alg).crit (RealizeQiSource.eval Cmp z w₁) =
      (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ↔
      ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁) =
        (Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) := by
    rw [RealizeQiUniversality.critical H z L w₁, RealizeQiUniversality.critical H z L w₂,
        RealizeQiUniversality.critical H z' L' w₁, RealizeQiUniversality.critical H z' L' w₂,
        (RealizeAbstractTables.strict Alg z).injective.eq_iff,
        (RealizeAbstractTables.strict Alg' z').injective.eq_iff]
  have hgg_lt : ∀ a b : Code,
      ((Alg).act (RealizeQiSource.eval Cmp z a) ((Alg).crit (RealizeQiSource.eval Cmp z a)) <
        (Alg).crit (RealizeQiSource.eval Cmp z b)) ↔
      ((Alg').act (RealizeQiSource.eval Cmp' z' a) ((Alg').crit (RealizeQiSource.eval Cmp' z' a)) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' b)) := by
    intro a b
    have h1 : (Alg).act (RealizeQiSource.eval Cmp z a) ((Alg).crit (RealizeQiSource.eval Cmp z a)) =
        (Alg).crit (RealizeQiSource.eval Cmp z (.app a a)) := by
      rw [RealizeQiSource.eval, (Alg).crit_app]
    have h1' : (Alg').act (RealizeQiSource.eval Cmp' z' a) ((Alg').crit (RealizeQiSource.eval Cmp' z' a)) =
        (Alg').crit (RealizeQiSource.eval Cmp' z' (.app a a)) := by
      rw [RealizeQiSource.eval, (Alg').crit_app]
    rw [h1, h1',
        RealizeQiUniversality.critical H z L (.app a a),
        RealizeQiUniversality.critical H z L b,
        RealizeQiUniversality.critical H z' L' (.app a a),
        RealizeQiUniversality.critical H z' L' b,
        (RealizeAbstractTables.strict Alg z).lt_iff_lt,
        (RealizeAbstractTables.strict Alg' z').lt_iff_lt]
  have hsep' : (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≠
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) ∨
      RealizeQiSource.eval Cmp' z' w₁ = RealizeQiSource.eval Cmp' z' w₂ ∨
      ∃ k : ℕ, (Alg').act (RealizeQiSource.eval Cmp' z' w₁) (γ' z' k) ≠
        (Alg').act (RealizeQiSource.eval Cmp' z' w₂) (γ' z' k) := by
    rcases hsep with hne | heq | ⟨k, hk⟩
    · exact Or.inl (mt hcrit_eq.mpr hne)
    · exact Or.inr (Or.inl (hpi.1.mp heq))
    · right; right
      refine ⟨k, fun heq' => hk ?_⟩
      have ha1 := RealizeQiUniversality.action (C := Cmp) H z L w₁ k
      have ha2 := RealizeQiUniversality.action (C := Cmp) H z L w₂ k
      have ha1' := RealizeQiUniversality.action (C := Cmp') H z' L' w₁ k
      have ha2' := RealizeQiUniversality.action (C := Cmp') H z' L' w₂ k
      rw [ha1, ha2]
      rw [ha1', ha2'] at heq'
      exact congrArg (γ z) ((RealizeAbstractTables.strict Alg' z').injective heq')
  have hsep_symm : (Alg).crit (RealizeQiSource.eval Cmp z w₂) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w₁) ∨
      RealizeQiSource.eval Cmp z w₂ = RealizeQiSource.eval Cmp z w₁ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) := by
    rcases hsep with hne | heq | ⟨k, hk⟩
    · exact Or.inl hne.symm
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ⟨k, hk.symm⟩)
  have hsep'_symm : (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) ≠
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ∨
      RealizeQiSource.eval Cmp' z' w₂ = RealizeQiSource.eval Cmp' z' w₁ ∨
      ∃ k : ℕ, (Alg').act (RealizeQiSource.eval Cmp' z' w₂) (γ' z' k) ≠
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) (γ' z' k) := by
    rcases hsep' with hne | heq | ⟨k, hk⟩
    · exact Or.inl hne.symm
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ⟨k, hk.symm⟩)
  by_cases h01 : P.lt 0 1
  · by_cases h10_mv : ∃ w ∈ ({w₁, w₂} : Set Code), P.move w 1 0
    · obtain ⟨w, hw, hw10⟩ := h10_mv
      refine iff_of_false ?_ ?_
      · rintro ⟨x, hlt, hmv⟩
        have hx01 := (hlt 0 1).mpr h01
        have h1 := (hmv w hw 1 0).mpr hw10
        have hle := ((Alg).act_strictMono (RealizeQiSource.eval Cmp z w)).le_apply (x := x 1)
        rw [h1] at hle
        exact hx01.not_ge hle
      · rintro ⟨x, hlt, hmv⟩
        have hx01 := (hlt 0 1).mpr h01
        have h1 := (hmv w hw 1 0).mpr hw10
        have hle := ((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' w)).le_apply (x := x 1)
        rw [h1] at hle
        exact hx01.not_ge hle
    · push Not at h10_mv
      by_cases he1 : P.move w₁ 0 1
      · have hne2 : ¬ P.move w₂ 0 1 := fun h2 => hno_coinc 0 1 h01 ⟨he1, h2⟩
        rw [two_codes_one_edge_iff_ordered z w₁ w₂ P h01 he1 hne2 hsep,
            two_codes_one_edge_iff_ordered z' w₁ w₂ P h01 he1 hne2 hsep']
        simp only [hgg_lt w₁ w₂, hpi.2, ne_eq, hpi.1]
      · by_cases he2 : P.move w₂ 0 1
        · have hset : ({w₁, w₂} : Set Code) = ({w₂, w₁} : Set Code) := Set.pair_comm w₁ w₂
          rw [hset, two_codes_one_edge_iff_ordered z w₂ w₁ P h01 he2 he1 hsep_symm,
              two_codes_one_edge_iff_ordered z' w₂ w₁ P h01 he2 he1 hsep'_symm]
          simp only [hgg_lt w₂ w₁, hpi'.2, ne_eq, hpi'.1]
        · exact two_invariant_of_no_edge z z' (Set.toFinite _) P
            (fun w hw => by
              rcases Set.mem_insert_iff.mp hw with rfl | hw'
              · exact he1
              · rw [Set.mem_singleton_iff.mp hw']; exact he2)
            h10_mv
  · by_cases h10 : P.lt 1 0
    · rw [← observes_swap (P := P) (z := z), ← observes_swap (P := P) (z := z')]
      let Q := swapPattern P
      have hQ01 : Q.lt 0 1 := h10
      by_cases hQ10_mv : ∃ w ∈ ({w₁, w₂} : Set Code), Q.move w 1 0
      · obtain ⟨w, hw, hw10⟩ := hQ10_mv
        refine iff_of_false ?_ ?_
        · rintro ⟨x, hlt, hmv⟩
          have hx01 := (hlt 0 1).mpr hQ01
          have h1 := (hmv w hw 1 0).mpr hw10
          have hle := ((Alg).act_strictMono (RealizeQiSource.eval Cmp z w)).le_apply (x := x 1)
          rw [h1] at hle
          exact hx01.not_ge hle
        · rintro ⟨x, hlt, hmv⟩
          have hx01 := (hlt 0 1).mpr hQ01
          have h1 := (hmv w hw 1 0).mpr hw10
          have hle := ((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' w)).le_apply (x := x 1)
          rw [h1] at hle
          exact hx01.not_ge hle
      · push Not at hQ10_mv
        by_cases he1 : Q.move w₁ 0 1
        · have hne2 : ¬ Q.move w₂ 0 1 := fun h2 => hno_coinc 1 0 h10 ⟨he1, h2⟩
          rw [two_codes_one_edge_iff_ordered z w₁ w₂ Q hQ01 he1 hne2 hsep,
              two_codes_one_edge_iff_ordered z' w₁ w₂ Q hQ01 he1 hne2 hsep']
          simp only [hgg_lt w₁ w₂, hpi.2, ne_eq, hpi.1]
        · by_cases he2 : Q.move w₂ 0 1
          · have hset : ({w₁, w₂} : Set Code) = ({w₂, w₁} : Set Code) := Set.pair_comm w₁ w₂
            rw [hset, two_codes_one_edge_iff_ordered z w₂ w₁ Q hQ01 he2 he1 hsep_symm,
                two_codes_one_edge_iff_ordered z' w₂ w₁ Q hQ01 he2 he1 hsep'_symm]
            simp only [hgg_lt w₂ w₁, hpi'.2, ne_eq, hpi'.1]
          · exact two_invariant_of_no_edge z z' (Set.toFinite _) Q
              (fun w hw => by
                rcases Set.mem_insert_iff.mp hw with rfl | hw'
                · exact he1
                · rw [Set.mem_singleton_iff.mp hw']; exact he2)
              hQ10_mv
    · exact two_invariant_of_eq z z' ({w₁, w₂} : Set Code) P h01 h10

/-- Clean specialization of `two_invariant_two_codes_single_edge` when `w₁` and `w₂` have
    distinct critical points. -/
theorem two_invariant_two_codes_single_edge_of_crit_ne (z : Self ho) (z' : Self ho')
    (w₁ w₂ : Code) (P : Pattern (Fin 2))
    (hno_coinc : ∀ i j : Fin 2, P.lt i j → ¬ (P.move w₁ i j ∧ P.move w₂ i j))
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w₂)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) P :=
  two_invariant_two_codes_single_edge z z' w₁ w₂ P hno_coinc (Or.inl hcrit)

end TwoPointTwoCodes


/-! ## Section 3. Arbitrary Finite `I`: Two-Code Invariance with Passive Lower-Critical Code -/

section MultiPointTwoCodesPassiveLower

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

/-- Helper: `kappa g r₁ + crit h = kappa g r₂ + crit h` implies `r₁ = r₂` when `crit h < crit g`. -/
private theorem kappa_add_crit_inj (g h : Self ho) (hhg : (Alg).crit h < (Alg).crit g)
    {r₁ r₂ : ℕ}
    (heq : (kappa Alg g r₁).val + ((Alg).crit h).val =
      (kappa Alg g r₂).val + ((Alg).crit h).val) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exfalso
    have hk12 : kappa Alg g r₁ < kappa Alg g r₂ := kappa_strictMono g hlt
    have hh2 : (Alg).crit h < kappa Alg g r₂ := hhg.trans_le (kappa_ge_crit g r₂)
    have hsum := add_lt_of_isCrit (kappa_isCrit g r₂) hk12 hh2
    have hle : (kappa Alg g r₂).val ≤ (kappa Alg g r₂).val + ((Alg).crit h).val := le_self_add
    exact (hsum.trans_le hle).ne heq
  · rfl
  · exfalso
    have hk21 : kappa Alg g r₂ < kappa Alg g r₁ := kappa_strictMono g hgt
    have hh1 : (Alg).crit h < kappa Alg g r₁ := hhg.trans_le (kappa_ge_crit g r₁)
    have hsum := add_lt_of_isCrit (kappa_isCrit g r₁) hk21 hh1
    have hle : (kappa Alg g r₁).val ≤ (kappa Alg g r₁).val + ((Alg).crit h).val := le_self_add
    exact (hsum.trans_le hle).ne heq.symm

/-- Fast critical-order transfer between any two strong movers `z, z'`. -/
private theorem crit_lt_transfer (z : Self ho) (z' : Self ho') (a b : Code)
    (h : (Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z b)) :
    (Alg').crit (RealizeQiSource.eval Cmp' z' a) < (Alg').crit (RealizeQiSource.eval Cmp' z' b) := by
  have H := levelled z
  rw [RealizeQiUniversality.critical H z (universeLaws ho) a,
      RealizeQiUniversality.critical H z (universeLaws ho) b,
      (RealizeAbstractTables.strict Alg z).lt_iff_lt] at h
  rw [RealizeQiUniversality.critical H z' (universeLaws ho') a,
      RealizeQiUniversality.critical H z' (universeLaws ho') b,
      (RealizeAbstractTables.strict Alg' z').lt_iff_lt]
  exact h

/-- **One-Way Multi-Point Transfer for Two Codes with Passive Lower-Critical Code**:
    for any finite `I`, any two codes `w₁, w₂` with `crit w₂ < crit w₁`, and any pattern
    `P : Pattern I` where `w₂` has no cross-point move edges, any witness for `z` transfers
    to any strong mover `z'` at any limit rank `o'`. -/
theorem fin_transfer_two_codes_passive_lower_crit {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) (P : Pattern I)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z w₂) <
      (Alg).crit (RealizeQiSource.eval Cmp z w₁))
    (hno_cross₂ : ∀ i j : I, (P.lt i j ∨ P.lt j i) → ¬ P.move w₂ i j)
    (hobs : Observes Cmp z ({w₁, w₂} : Set Code) P) :
    Observes Cmp' z' ({w₁, w₂} : Set Code) P := by
  haveI : Fintype I := Fintype.ofFinite I
  let g : Self ho := RealizeQiSource.eval Cmp z w₁
  let h : Self ho := RealizeQiSource.eval Cmp z w₂
  let g' : Self ho' := RealizeQiSource.eval Cmp' z' w₁
  let h' : Self ho' := RealizeQiSource.eval Cmp' z' w₂
  have hhg' : (Alg').crit h' < (Alg').crit g' := crit_lt_transfer z z' w₂ w₁ hcrit
  obtain ⟨x, hlt, hmv⟩ := hobs
  have hw₁ : w₁ ∈ ({w₁, w₂} : Set Code) := Set.mem_insert w₁ {w₂}
  have hw₂ : w₂ ∈ ({w₁, w₂} : Set Code) := Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂)
  -- Quotient `I` by `x`-values into a strictly increasing sequence `u : Fin k → Set.Iio o`.
  let S : Finset (Set.Iio o) := Finset.univ.image x
  let k : ℕ := S.card
  let embS : Fin k ↪o Set.Iio o := S.orderEmbOfFin rfl
  let isoS : Fin k ≃o S := S.orderIsoOfFin rfl
  let u : Fin k → Set.Iio o := fun a => embS a
  let idx : I → Fin k := fun i => isoS.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hu_idx : ∀ i : I, u (idx i) = x i := by
    intro i
    change ((isoS (isoS.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩) : S) : Set.Iio o) = x i
    rw [OrderIso.apply_symm_apply]
  have hu_strict : StrictMono u := embS.strictMono
  have hidx_surj : ∀ a : Fin k, ∃ i : I, idx i = a := by
    intro a
    have hmem : u a ∈ S := (isoS a).prop
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    refine ⟨i, hu_strict.injective ?_⟩
    rw [hu_idx i, hi]
  -- Extract the `B2` band `{a : Fin k | crit g ≤ u a}` and embed its `g`-edges via `embed_moved_chain`.
  let T : Finset (Fin k) := Finset.univ.filter (fun a => (Alg).crit g ≤ u a)
  let m : ℕ := T.card
  let e2 : Fin m ↪o Fin k := T.orderEmbOfFin rfl
  let isoT : Fin m ≃o T := T.orderIsoOfFin rfl
  let E2 : Fin m → Fin m → Prop := fun p q => (Alg).act g (u (e2 p)) = u (e2 q)
  have he2_ge : ∀ p : Fin m, (Alg).crit g ≤ u (e2 p) := by
    intro p
    have hmem : e2 p ∈ T := (isoT p).prop
    exact (Finset.mem_filter.mp hmem).2
  have hE2_inc : ∀ p q : Fin m, E2 p q → p < q := by
    intro p q hpq
    have hgt : u (e2 p) < (Alg).act g (u (e2 p)) :=
      lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
        (fun heq => (he2_ge p).not_gt ((RoadRecover.fixed_iff g (u (e2 p))).mp heq.symm))
    rw [hpq] at hgt
    exact e2.lt_iff_lt.mp (hu_strict.lt_iff_lt.mp hgt)
  have hE2_fun : ∀ p q₁ q₂ : Fin m, E2 p q₁ → E2 p q₂ → q₁ = q₂ := by
    intro p q₁ q₂ h1 h2
    exact e2.injective (hu_strict.injective (h1.symm.trans h2))
  have hE2_mono : ∀ p₁ p₂ q₁ q₂ : Fin m, E2 p₁ q₁ → E2 p₂ q₂ → p₁ < p₂ → q₁ < q₂ := by
    intro p₁ p₂ q₁ q₂ h1 h2 hp
    have hlt1 : u (e2 p₁) < u (e2 p₂) := hu_strict (e2.strictMono hp)
    have hlt2 : (Alg).act g (u (e2 p₁)) < (Alg).act g (u (e2 p₂)) := (Alg).act_strictMono g hlt1
    rw [h1, h2] at hlt2
    exact e2.lt_iff_lt.mp (hu_strict.lt_iff_lt.mp hlt2)
  obtain ⟨r, c, hrc_ord, hrc_edge⟩ := embed_moved_chain E2 hE2_inc hE2_fun hE2_mono
  -- Helper bounds for the three bands in `Set.Iio o'`.
  have hB1_lt_critg' : ∀ n : ℕ, ((Alg').crit h').val + (n : Ordinal.{v}) < ((Alg').crit g').val := by
    intro n
    exact add_lt_crit g' hhg'
      (show (⟨(n : Ordinal.{v}), nat_lt_o g' n⟩ : Set.Iio o') < (Alg').crit g' from
        Subtype.coe_lt_coe.mp (nat_lt_crit g' n))
  have hB1_lt_o' : ∀ n : ℕ, ((Alg').crit h').val + (n : Ordinal.{v}) < o' := fun n =>
    (hB1_lt_critg' n).trans ((Alg').crit g').prop
  have hB2_lt_next : ∀ (rn cn : ℕ),
      (kappa Alg' g' rn).val + (((Alg').crit h').val + (cn : Ordinal.{v})) <
        (kappa Alg' g' (rn + 1)).val := by
    intro rn cn
    let δ : Set.Iio o' := ⟨((Alg').crit h').val + (cn : Ordinal.{v}), hB1_lt_o' cn⟩
    have hδ_lt : δ < kappa Alg' g' (rn + 1) :=
      (show δ < (Alg').crit g' from Subtype.coe_lt_coe.mp (hB1_lt_critg' cn)).trans_le
        (kappa_ge_crit g' (rn + 1))
    have hk_lt : kappa Alg' g' rn < kappa Alg' g' (rn + 1) :=
      kappa_strictMono g' (Nat.lt_succ_self rn)
    exact add_lt_of_isCrit (kappa_isCrit g' (rn + 1)) hk_lt hδ_lt
  have hB2_lt_o' : ∀ (rn cn : ℕ),
      (kappa Alg' g' rn).val + (((Alg').crit h').val + (cn : Ordinal.{v})) < o' := fun rn cn =>
    (hB2_lt_next rn cn).trans (kappa Alg' g' (rn + 1)).prop
  -- Define `v : Fin k → Set.Iio o'` across the three bands `B0`, `B1`, `B2`.
  let v : Fin k → Set.Iio o' := fun a =>
    if u a < (Alg).crit h then
      ⟨(a.val : Ordinal.{v}), nat_lt_o h' a.val⟩
    else if hltg : u a < (Alg).crit g then
      ⟨((Alg').crit h').val + ((2 * a.val + 1 : ℕ) : Ordinal.{v}), hB1_lt_o' (2 * a.val + 1)⟩
    else
      let p : Fin m := isoT.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, not_lt.mp hltg⟩⟩
      ⟨(kappa Alg' g' (r p)).val + (((Alg').crit h').val + ((2 * c p : ℕ) : Ordinal.{v})),
        hB2_lt_o' (r p) (2 * c p)⟩
  -- Explicit unfolding lemmas for `v` in each band.
  have hv_B0 : ∀ a : Fin k, u a < (Alg).crit h →
      (v a).val = (a.val : Ordinal.{v}) := by
    intro a ha; dsimp [v]; rw [if_pos ha]
  have hv_B1 : ∀ a : Fin k, ¬ u a < (Alg).crit h → u a < (Alg).crit g →
      (v a).val = ((Alg').crit h').val + ((2 * a.val + 1 : ℕ) : Ordinal.{v}) := by
    intro a ha1 ha2; dsimp [v]; rw [if_neg ha1, dif_pos ha2]
  have hv_B2 : ∀ p : Fin m,
      (v (e2 p)).val = (kappa Alg' g' (r p)).val +
        (((Alg').crit h').val + ((2 * c p : ℕ) : Ordinal.{v})) := by
    intro p
    have hge : (Alg).crit g ≤ u (e2 p) := he2_ge p
    have hn1 : ¬ u (e2 p) < (Alg).crit h := not_lt.mpr (hcrit.le.trans hge)
    have hn2 : ¬ u (e2 p) < (Alg).crit g := not_lt.mpr hge
    dsimp [v]
    rw [if_neg hn1, dif_neg hn2]
    have hp_eq : isoT.symm ⟨e2 p, Finset.mem_filter.mpr ⟨Finset.mem_univ (e2 p), hge⟩⟩ = p := by
      apply isoT.injective
      rw [OrderIso.apply_symm_apply]
      rfl
    rw [hp_eq]
  have hv_lt_critg'_of_lt : ∀ a : Fin k, u a < (Alg).crit g → v a < (Alg').crit g' := by
    intro a ha
    by_cases ha0 : u a < (Alg).crit h
    · exact Subtype.coe_lt_coe.mp (by rw [hv_B0 a ha0]; exact nat_lt_crit g' a.val)
    · exact Subtype.coe_lt_coe.mp (by rw [hv_B1 a ha0 ha]; exact hB1_lt_critg' (2 * a.val + 1))
  have hv_ge_critg'_of_ge : ∀ p : Fin m, (Alg').crit g' ≤ v (e2 p) := by
    intro p
    refine Subtype.coe_le_coe.mp ?_
    rw [hv_B2 p]
    exact (Subtype.coe_le_coe.mpr (kappa_ge_crit g' (r p))).trans le_self_add
  -- (A) `v` is strictly increasing.
  have hv_strict : StrictMono v := by
    intro a b hab
    have huab : u a < u b := hu_strict hab
    by_cases ha0 : u a < (Alg).crit h
    · by_cases hb0 : u b < (Alg).crit h
      · exact Subtype.coe_lt_coe.mp (by rw [hv_B0 a ha0, hv_B0 b hb0]; exact Nat.cast_lt.mpr hab)
      · by_cases hb1 : u b < (Alg).crit g
        · refine Subtype.coe_lt_coe.mp ?_
          rw [hv_B0 a ha0, hv_B1 b hb0 hb1]
          exact (nat_lt_crit h' a.val).trans_le le_self_add
        · let q : Fin m := isoT.symm ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, not_lt.mp hb1⟩⟩
          have hqb : e2 q = b := congrArg Subtype.val (isoT.apply_symm_apply _)
          rw [← hqb]
          exact (show v a < (Alg').crit g' from
            Subtype.coe_lt_coe.mp (by rw [hv_B0 a ha0]; exact nat_lt_crit g' a.val)).trans_le
            (hv_ge_critg'_of_ge q)
    · by_cases ha1 : u a < (Alg).crit g
      · have hb0 : ¬ u b < (Alg).crit h := fun hb0 => ha0 (huab.trans hb0)
        by_cases hb1 : u b < (Alg).crit g
        · refine Subtype.coe_lt_coe.mp ?_
          rw [hv_B1 a ha0 ha1, hv_B1 b hb0 hb1]
          exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (by omega))
        · let q : Fin m := isoT.symm ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, not_lt.mp hb1⟩⟩
          have hqb : e2 q = b := congrArg Subtype.val (isoT.apply_symm_apply _)
          rw [← hqb]
          exact (hv_lt_critg'_of_lt a ha1).trans_le (hv_ge_critg'_of_ge q)
      · have hb1 : ¬ u b < (Alg).crit g := fun hb1 => ha1 (huab.trans hb1)
        let p : Fin m := isoT.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, not_lt.mp ha1⟩⟩
        let q : Fin m := isoT.symm ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, not_lt.mp hb1⟩⟩
        have hpa : e2 p = a := congrArg Subtype.val (isoT.apply_symm_apply _)
        have hqb : e2 q = b := congrArg Subtype.val (isoT.apply_symm_apply _)
        have hpq : p < q := e2.lt_iff_lt.mp (by rw [hpa, hqb]; exact hab)
        rw [← hpa, ← hqb]
        refine Subtype.coe_lt_coe.mp ?_
        rw [hv_B2 p, hv_B2 q]
        rcases hrc_ord p q hpq with hrl | ⟨hre, hcl⟩
        · have hle1 : r p + 1 ≤ r q := hrl
          have hk_le : (kappa Alg' g' (r p + 1)).val ≤ (kappa Alg' g' (r q)).val :=
            Subtype.coe_le_coe.mpr ((kappa_strictMono g').monotone hle1)
          exact (hB2_lt_next (r p) (2 * c p)).trans_le (hk_le.trans le_self_add)
        · rw [hre]
          exact (add_lt_add_iff_left _).mpr
            ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (by omega)))
  -- (B) Exact `g'`-action equivalence on `Fin k`.
  have hg'_iff : ∀ a b : Fin k, (Alg').act g' (v a) = v b ↔ (Alg).act g (u a) = u b := by
    intro a b
    by_cases ha1 : u a < (Alg).crit g
    · rw [(Alg').crit_fix g' (v a) (hv_lt_critg'_of_lt a ha1),
          (Alg).crit_fix g (u a) ha1,
          hv_strict.injective.eq_iff, hu_strict.injective.eq_iff]
    · let p : Fin m := isoT.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, not_lt.mp ha1⟩⟩
      have hpa : e2 p = a := congrArg Subtype.val (isoT.apply_symm_apply _)
      rw [← hpa]
      have hact_va : ((Alg').act g' (v (e2 p))).val =
          (kappa Alg' g' (r p + 1)).val + (((Alg').crit h').val + ((2 * c p : ℕ) : Ordinal.{v})) := by
        let δ : Set.Iio o' := ⟨((Alg').crit h').val + ((2 * c p : ℕ) : Ordinal.{v}), hB1_lt_o' (2 * c p)⟩
        have hv_eq : v (e2 p) = ⟨(kappa Alg' g' (r p)).val + δ.val, hB2_lt_o' (r p) (2 * c p)⟩ :=
          Subtype.ext (hv_B2 p)
        rw [hv_eq, act_add g' (kappa Alg' g' (r p)) δ (hB2_lt_o' (r p) (2 * c p))]
        have hfix : (Alg').act g' δ = δ :=
          (Alg').crit_fix g' δ (Subtype.coe_lt_coe.mp (hB1_lt_critg' (2 * c p)))
        rw [hfix]; rfl
      by_cases hb1 : u b < (Alg).crit g
      · refine iff_of_false ?_ ?_
        · intro heq
          have hge : (Alg').crit g' ≤ (Alg').act g' (v (e2 p)) :=
            (hv_ge_critg'_of_ge p).trans ((Alg').act_strictMono g').le_apply
          rw [heq] at hge
          exact (hv_lt_critg'_of_lt b hb1).not_ge hge
        · intro heq
          have hge : (Alg).crit g ≤ (Alg).act g (u (e2 p)) :=
            (he2_ge p).trans ((Alg).act_strictMono g).le_apply
          rw [heq] at hge
          exact hb1.not_ge hge
      · let q : Fin m := isoT.symm ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, not_lt.mp hb1⟩⟩
        have hqb : e2 q = b := congrArg Subtype.val (isoT.apply_symm_apply _)
        rw [← hqb]
        change (Alg').act g' (v (e2 p)) = v (e2 q) ↔ E2 p q
        rw [← hrc_edge p q]
        constructor
        · intro heq
          have hval := congrArg Subtype.val heq
          rw [hact_va, hv_B2 q, ← add_assoc, ← add_assoc] at hval
          have hlim1 : IsSuccPrelimit ((kappa Alg' g' (r p + 1)).val + ((Alg').crit h').val) :=
            isSuccPrelimit_add_of_pos (prelimit_of_isCrit ⟨h', rfl⟩) (pos_of_isCrit ⟨h', rfl⟩)
          have hlim2 : IsSuccPrelimit ((kappa Alg' g' (r q)).val + ((Alg').crit h').val) :=
            isSuccPrelimit_add_of_pos (prelimit_of_isCrit ⟨h', rfl⟩) (pos_of_isCrit ⟨h', rfl⟩)
          obtain ⟨hL, hN⟩ := prelimit_add_nat_inj hlim1 hlim2 hval
          exact ⟨kappa_add_crit_inj g' h' hhg' hL, by omega⟩
        · rintro ⟨hr_eq, hc_eq⟩
          apply Subtype.ext
          rw [hact_va, hv_B2 q, hr_eq, hc_eq]
  -- (C) Exact `h'`-action equivalence on `Fin k`.
  have hh_no_cross : ∀ a b : Fin k, a ≠ b → (Alg).act h (u a) ≠ u b := by
    intro a b hab heq
    obtain ⟨i, rfl⟩ := hidx_surj a
    obtain ⟨j, rfl⟩ := hidx_surj b
    rw [hu_idx i, hu_idx j] at heq
    have hlt_or : P.lt i j ∨ P.lt j i := by
      rcases lt_or_gt_of_ne hab with h1 | h2
      · left; exact (hlt i j).mp (by rw [← hu_idx i, ← hu_idx j]; exact hu_strict h1)
      · right; exact (hlt j i).mp (by rw [← hu_idx i, ← hu_idx j]; exact hu_strict h2)
    exact hno_cross₂ i j hlt_or ((hmv w₂ hw₂ i j).mp heq)
  have hh'_iff : ∀ a b : Fin k, (Alg').act h' (v a) = v b ↔ (Alg).act h (u a) = u b := by
    intro a b
    by_cases ha0 : u a < (Alg).crit h
    · have hva_lt : v a < (Alg').crit h' :=
        Subtype.coe_lt_coe.mp (by rw [hv_B0 a ha0]; exact nat_lt_crit h' a.val)
      rw [(Alg').crit_fix h' (v a) hva_lt, (Alg).crit_fix h (u a) ha0,
          hv_strict.injective.eq_iff, hu_strict.injective.eq_iff]
    · have hnh_z : (Alg).act h (u a) ≠ u b := by
        by_cases hab : a = b
        · subst hab
          exact fun heq => ha0 ((RoadRecover.fixed_iff h (u a)).mp heq)
        · exact hh_no_cross a b hab
      refine iff_of_false ?_ hnh_z
      intro heq
      have hval := congrArg Subtype.val heq
      by_cases ha1 : u a < (Alg).crit g
      · -- `a ∈ B1`: `v a = crit h' + (2*a + 1)`, so `h'(v a) = h'(crit h') + (2*a + 1)`.
        have hv_eq : v a = ⟨((Alg').crit h').val + ((2 * a.val + 1 : ℕ) : Ordinal.{v}),
            hB1_lt_o' (2 * a.val + 1)⟩ := Subtype.ext (hv_B1 a ha0 ha1)
        have hact_va : ((Alg').act h' (v a)).val =
            ((Alg').act h' ((Alg').crit h')).val + ((2 * a.val + 1 : ℕ) : Ordinal.{v}) := by
          rw [hv_eq, act_add h' ((Alg').crit h') ⟨_, nat_lt_o h' _⟩ (hB1_lt_o' (2 * a.val + 1)),
              act_nat h']
        rw [hact_va] at hval
        by_cases hb0 : u b < (Alg).crit h
        · rw [hv_B0 b hb0] at hval
          have hlt1 : (b.val : Ordinal.{v}) < ((Alg').crit h').val := nat_lt_crit h' b.val
          have hlt2 : ((Alg').crit h').val < ((Alg').act h' ((Alg').crit h')).val :=
            Subtype.coe_lt_coe.mpr ((Alg').crit_lt h')
          exact ((hlt1.trans hlt2).trans_le le_self_add).ne' hval
        · by_cases hb1 : u b < (Alg).crit g
          · rw [hv_B1 b hb0 hb1] at hval
            have hlim1 := prelimit_of_isCrit (act_isCrit h' h')
            have hlim2 := prelimit_of_isCrit ⟨h', rfl⟩
            have hL := (prelimit_add_nat_inj hlim1 hlim2 hval).1
            exact ((Alg').crit_lt h').ne' (Subtype.ext hL)
          · let q : Fin m := isoT.symm ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, not_lt.mp hb1⟩⟩
            have hqb : e2 q = b := congrArg Subtype.val (isoT.apply_symm_apply _)
            rw [← hqb, hv_B2 q, ← add_assoc] at hval
            have hlim1 := prelimit_of_isCrit (act_isCrit h' h')
            have hlim2 : IsSuccPrelimit ((kappa Alg' g' (r q)).val + ((Alg').crit h').val) :=
              isSuccPrelimit_add_of_pos (prelimit_of_isCrit ⟨h', rfl⟩) (pos_of_isCrit ⟨h', rfl⟩)
            have hN := (prelimit_add_nat_inj hlim1 hlim2 hval).2
            omega
      · -- `a ∈ B2`: `v a = (kappa g' (r p) + crit h') + (2*c p)`.
        let p : Fin m := isoT.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, not_lt.mp ha1⟩⟩
        have hpa : e2 p = a := congrArg Subtype.val (isoT.apply_symm_apply _)
        rw [← hpa] at hval
        let δ : Set.Iio o' := ⟨((Alg').crit h').val + ((2 * c p : ℕ) : Ordinal.{v}), hB1_lt_o' (2 * c p)⟩
        have hv_eq : v (e2 p) = ⟨(kappa Alg' g' (r p)).val + δ.val, hB2_lt_o' (r p) (2 * c p)⟩ :=
          Subtype.ext (hv_B2 p)
        have hact_δ : ((Alg').act h' δ).val =
            ((Alg').act h' ((Alg').crit h')).val + ((2 * c p : ℕ) : Ordinal.{v}) := by
          dsimp [δ]
          rw [act_add h' ((Alg').crit h') ⟨_, nat_lt_o h' _⟩ (hB1_lt_o' (2 * c p)), act_nat h']
        have hact_va : ((Alg').act h' (v (e2 p))).val =
            (((Alg').act h' (kappa Alg' g' (r p))).val + ((Alg').act h' ((Alg').crit h')).val) +
              ((2 * c p : ℕ) : Ordinal.{v}) := by
          rw [hv_eq, act_add h' (kappa Alg' g' (r p)) δ (hB2_lt_o' (r p) (2 * c p)),
              hact_δ, ← add_assoc]
        rw [hact_va] at hval
        have hlim1 : IsSuccPrelimit (((Alg').act h' (kappa Alg' g' (r p))).val +
            ((Alg').act h' ((Alg').crit h')).val) :=
          isSuccPrelimit_add_of_pos (prelimit_of_isCrit (act_isCrit h' h')) (pos_of_isCrit (act_isCrit h' h'))
        by_cases hb0 : u b < (Alg).crit h
        · rw [hv_B0 b hb0] at hval
          have hlt1 : (b.val : Ordinal.{v}) < ((Alg').crit h').val := nat_lt_crit h' b.val
          have hlt2 : ((Alg').crit h').val < ((Alg').act h' (kappa Alg' g' (r p))).val :=
            Subtype.coe_lt_coe.mpr ((hhg'.trans_le (kappa_ge_crit g' (r p))).trans_le
              ((Alg').act_strictMono h').le_apply)
          exact ((hlt1.trans hlt2).trans_le (le_self_add.trans le_self_add)).ne' hval
        · by_cases hb1 : u b < (Alg).crit g
          · rw [hv_B1 b hb0 hb1] at hval
            have hlim2 := prelimit_of_isCrit ⟨h', rfl⟩
            have hN := (prelimit_add_nat_inj hlim1 hlim2 hval).2
            omega
          · let q : Fin m := isoT.symm ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, not_lt.mp hb1⟩⟩
            have hqb : e2 q = b := congrArg Subtype.val (isoT.apply_symm_apply _)
            rw [← hqb, hv_B2 q, ← add_assoc] at hval
            have hlim2 : IsSuccPrelimit ((kappa Alg' g' (r q)).val + ((Alg').crit h').val) :=
              isSuccPrelimit_add_of_pos (prelimit_of_isCrit ⟨h', rfl⟩) (pos_of_isCrit ⟨h', rfl⟩)
            have hL := (prelimit_add_nat_inj hlim1 hlim2 hval).1
            exact act_kappa_add_crit_ne g' h' hhg' (r p) (r q) hL
  -- (D) Assemble the witness `y i := v (idx i)` for `z'`.
  refine ⟨fun i => v (idx i), ?_, ?_⟩
  · intro i j
    rw [hv_strict.lt_iff_lt, ← hu_strict.lt_iff_lt, hu_idx i, hu_idx j, hlt i j]
  · intro w hw i j
    rcases Set.mem_insert_iff.mp hw with hww₁ | hw'
    · rw [hww₁, hg'_iff (idx i) (idx j), hu_idx i, hu_idx j, hmv w₁ hw₁ i j]
    · have hww₂ : w = w₂ := Set.mem_singleton_iff.mp hw'
      rw [hww₂, hh'_iff (idx i) (idx j), hu_idx i, hu_idx j, hmv w₂ hw₂ i j]

/-- **Unconditional All-`n` Multi-Point Two-Code Invariance (Passive Lower-Critical Code)**:
    for any finite `I`, any two strong movers `z, z'` at any limit ranks `o, o'`, any two
    codes `w₁, w₂ : Code` with `crit(eval z w₂) < crit(eval z w₁)`, and any pattern
    `P : Pattern I` in which `w₂` has no cross-point move edges,
    `Observes z {w₁, w₂} P ↔ Observes z' {w₁, w₂} P`. -/
theorem fin_invariant_two_codes_passive_lower_crit {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) (P : Pattern I)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z w₂) <
      (Alg).crit (RealizeQiSource.eval Cmp z w₁))
    (hno_cross₂ : ∀ i j : I, (P.lt i j ∨ P.lt j i) → ¬ P.move w₂ i j) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) P := by
  have hcrit' : (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) <
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) := crit_lt_transfer z z' w₂ w₁ hcrit
  exact ⟨fin_transfer_two_codes_passive_lower_crit z z' w₁ w₂ P hcrit hno_cross₂,
         fin_transfer_two_codes_passive_lower_crit z' z w₁ w₂ P hcrit' hno_cross₂⟩

end MultiPointTwoCodesPassiveLower

end LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge

#print axioms LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.exists_kappa_lt_crit_le_act
#print axioms LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.exists_ge_max_crit_act_ne
#print axioms LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.act_kappa_add_crit_ne
#print axioms LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.two_invariant_two_codes_single_edge
#print axioms LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.two_invariant_two_codes_single_edge_of_crit_ne
#print axioms LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.fin_invariant_two_codes_passive_lower_crit

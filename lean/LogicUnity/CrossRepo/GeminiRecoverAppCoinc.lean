import LogicUnity.CrossRepo.GeminiRecoverMultiPoints

/-!
# RECOVER: Exact All-`n` Two-Point Invariance & Coincident-Edge Criterion for Application Pairs

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with **general, stage-independent (`∀ n`) laws** covering **coincident
two-point transfer edges** (`P.move w₁ 0 1 ∧ P.move w₂ 0 1`) on application pairs
`W = {w₁, .app w₁ w₂}` (arbitrary depth, arbitrary limit ranks `o, o'`, arbitrary strong
movers `z : Self ho`, `z' : Self ho'`, no `Leveled` hypothesis beyond `Self ho`):

1. **Universal Application-Coincidence Laws** (for arbitrary `a, b : Self ho`):
   - `crit_app_ne_self`: `crit (a · b) ≠ crit a` unconditionally.
   - `act_app_eq_act_iff_exists`: `(a · b)(x) = a(x) ↔ ∃ y, a(y) = x ∧ b(y) = x`.
   - `coincident_app_moved_iff`:
     `(∃ x ≥ crit a, (a · b)(x) = a(x)) ↔ (∃ y ≥ crit a, a(y) = b(y))`.
2. **Exact All-`n` `Fin 2` Reduction for Every Application Pair `{w₁, .app w₁ w₂}`**:
   - `two_invariant_pair_app_iff_coinc`: full `Fin 2` pattern invariance on `{w₁, .app w₁ w₂}`
     (including coincident transfer edges) holds **if and only if** `z` and `z'` agree on
     whether `eval w₁` and `eval w₂` meet at some ordinal `y ≥ crit (eval w₁)`.
3. **Unconditional All-`n` `Fin 2` Invariance Families (Including Coincident Edges)**:
   - `two_invariant_compPow_app_compPow`: `{compPow w m, .app (compPow w m) (compPow w k)}`
     for every `w : Code` and every `m, k : ℕ`.
   - `two_invariant_rightSelfIter`: `{w, rightSelfIter w r}` for every `w : Code` and `r : ℕ`.
   - `two_invariant_pair_app_comp_right`: `{w₁, .app w₁ (.comp w₁ u)}` whenever
     `crit (eval z u) ≤ crit (eval z w₁)`.
   - `two_invariant_pair_app_comp_left`: `{w₁, .app w₁ (.comp u w₁)}` whenever
     `crit (eval z u) ≤ act (eval z w₁) (crit (eval z w₁))`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverAppCoinc

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverUnrelatedMovers
open scoped Classical

universe u v

/-! ## Section 1. Universal Application-Coincidence & Separation Laws -/

section UniversalLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

/-- Every application `a · b` has critical point distinct from `crit a`. -/
theorem crit_app_ne_self (a b : Self ho) :
    (Alg).crit ((Alg).app a b) ≠ (Alg).crit a := by
  rw [(Alg).crit_app]
  rcases lt_or_ge ((Alg).crit b) ((Alg).crit a) with hlt | hge
  · rw [(Alg).crit_fix a _ hlt]
    exact hlt.ne
  · exact (((Alg).crit_lt a).trans_le (((Alg).act_strictMono a).monotone hge)).ne'

/-- **Exact Application-Coincidence Law**:
    `(a · b)(x) = a(x)` if and only if `x` is a common image `a(y) = x = b(y)`. -/
theorem act_app_eq_act_iff_exists (a b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x = (Alg).act a x ↔
      ∃ y : Set.Iio o, (Alg).act a y = x ∧ (Alg).act b y = x := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := (act_app_eq_self_iff a b x).mp h
    exact ⟨adj b x, ha, hb⟩
  · rintro ⟨y, rfl, hby⟩
    rw [(Alg).act_app, hby]

/-- **Moved Coincidence Pullback**:
    `a · b` and `a` coincide at some moved point `x ≥ crit a` if and only if
    `a` and `b` coincide at some moved point `y ≥ crit a`. -/
theorem coincident_app_moved_iff (a b : Self ho) :
    (∃ x : Set.Iio o, (Alg).crit a ≤ x ∧
        (Alg).act ((Alg).app a b) x = (Alg).act a x) ↔
      (∃ y : Set.Iio o, (Alg).crit a ≤ y ∧
        (Alg).act a y = (Alg).act b y) := by
  constructor
  · rintro ⟨x, hx, heq⟩
    obtain ⟨y, hay, hby⟩ := (act_app_eq_act_iff_exists a b x).mp heq
    refine ⟨y, ?_, hay.trans hby.symm⟩
    by_contra hlt
    have hy_lt : y < (Alg).crit a := not_le.mp hlt
    have hfix : (Alg).act a y = y := (Alg).crit_fix a y hy_lt
    rw [hfix] at hay
    exact hy_lt.not_ge (hay ▸ hx)
  · rintro ⟨y, hy, hab⟩
    refine ⟨(Alg).act a y, hy.trans ((Alg).act_strictMono a).le_apply, ?_⟩
    rw [(Alg).act_app, hab]

private theorem kappa_strictMono (g : Self ho) : StrictMono (kappa Alg g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact (Alg).crit_lt g
  | succ k ih => exact (Alg).act_strictMono g ih

private theorem kappa_ge_crit (g : Self ho) (r : ℕ) : (Alg).crit g ≤ kappa Alg g r :=
  (kappa_strictMono g).monotone (Nat.zero_le r)

private theorem exists_kappa_lt_crit_le_act (g h : Self ho) (hgh : (Alg).crit g < (Alg).crit h) :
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

private theorem exists_ge_max_crit_act_ne (g h : Self ho) (hne : (Alg).crit g ≠ (Alg).crit h) :
    ∃ x : Set.Iio o, max ((Alg).crit g) ((Alg).crit h) ≤ x ∧
      (Alg).act g x ≠ (Alg).act h x := by
  have aux : ∀ a b : Self ho, (Alg).crit a < (Alg).crit b →
      ∃ x : Set.Iio o, (Alg).crit b ≤ x ∧ (Alg).act a x ≠ (Alg).act b x := by
    intro a b hab
    by_cases h0 : (Alg).act a ((Alg).crit b) ≠ (Alg).act b ((Alg).crit b)
    · exact ⟨(Alg).crit b, le_rfl, h0⟩
    · push Not at h0
      have hsum_lt_b1 : ((Alg).crit b).val + ((Alg).crit a).val <
          ((Alg).crit ((Alg).app b b)).val := by
        apply GeminiRecoverUnrelatedMovers2.add_lt_crit ((Alg).app b b)
        · rw [(Alg).crit_app]; exact (Alg).crit_lt b
        · rw [(Alg).crit_app]; exact hab.trans ((Alg).crit_lt b)
      have hsum_lt_o : ((Alg).crit b).val + ((Alg).crit a).val < o :=
        hsum_lt_b1.trans ((Alg).crit ((Alg).app b b)).prop
      let x : Set.Iio o := ⟨((Alg).crit b).val + ((Alg).crit a).val, hsum_lt_o⟩
      refine ⟨x, Subtype.coe_le_coe.mp le_self_add, ?_⟩
      intro heq
      have hval := congrArg Subtype.val heq
      rw [GeminiRecoverUnrelatedMovers2.act_add a ((Alg).crit b) ((Alg).crit a) hsum_lt_o,
          GeminiRecoverUnrelatedMovers2.act_add b ((Alg).crit b) ((Alg).crit a) hsum_lt_o,
          h0, (Alg).crit_fix b ((Alg).crit a) hab] at hval
      have hlt : ((Alg).act b ((Alg).crit b)).val + ((Alg).crit a).val <
          ((Alg).act b ((Alg).crit b)).val + ((Alg).act a ((Alg).crit a)).val :=
        (add_lt_add_iff_left _).mpr ((Alg).crit_lt a)
      exact hlt.ne' hval
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hx, hact⟩ := aux g h hlt
    exact ⟨x, max_le (hlt.le.trans hx) hx, hact⟩
  · obtain ⟨x, hx, hact⟩ := aux h g hgt
    exact ⟨x, max_le hx (hgt.le.trans hx), hact.symm⟩

end UniversalLaws

/-! ## Section 2. Exact `Fin 2` Classification for `{w₁, w₂}` with `crit w₁ ≠ crit w₂` -/

section TwoPointClassification

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

private def swapFin2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩

private theorem swapFin2_invol (i : Fin 2) : swapFin2 (swapFin2 i) = i := by
  fin_cases i <;> rfl

private def swapPat (P : Pattern (Fin 2)) : Pattern (Fin 2) where
  lt i j := P.lt (swapFin2 i) (swapFin2 j)
  move w i j := P.move w (swapFin2 i) (swapFin2 j)

private theorem observes_swapPat (z : Self ho) (W : Set Code) (P : Pattern (Fin 2)) :
    Observes Cmp z W (swapPat P) ↔ Observes Cmp z W P := by
  constructor
  · rintro ⟨x, hlt, hmv⟩
    refine ⟨fun i => x (swapFin2 i), fun i j => ?_, fun w hw i j => ?_⟩
    · simpa [swapPat, swapFin2_invol] using hlt (swapFin2 i) (swapFin2 j)
    · simpa [swapPat, swapFin2_invol] using hmv w hw (swapFin2 i) (swapFin2 j)
  · rintro ⟨x, hlt, hmv⟩
    exact ⟨fun i => x (swapFin2 i), fun i j => hlt (swapFin2 i) (swapFin2 j),
      fun w hw i j => hmv w hw (swapFin2 i) (swapFin2 j)⟩

/-- Exact characterization of a **coincident** transfer edge (`P.move w₁ 0 1 ∧ P.move w₂ 0 1`)
    when `P.lt 0 1`. -/
private theorem two_codes_coinc_iff_ordered (z : Self ho) (w₁ w₂ : Code)
    (P : Pattern (Fin 2)) (h01 : P.lt 0 1) (hm1 : P.move w₁ 0 1) (hm2 : P.move w₂ 0 1) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      (¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
       ¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 1 ∧ ¬ P.move w₁ 1 0 ∧
       ¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧ ¬ P.move w₂ 1 0 ∧
       ∃ x₀ : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ x₀ ∧
         (Alg).act (RealizeQiSource.eval Cmp z w₁) x₀ =
           (Alg).act (RealizeQiSource.eval Cmp z w₂) x₀) := by
  set g := RealizeQiSource.eval Cmp z w₁
  set h := RealizeQiSource.eval Cmp z w₂
  have hw₁ : w₁ ∈ ({w₁, w₂} : Set Code) := by simp
  have hw₂ : w₂ ∈ ({w₁, w₂} : Set Code) := by simp
  constructor
  · rintro ⟨x, hlt, hmv⟩
    have hx01 : x 0 < x 1 := (hlt 0 1).mpr h01
    have hgx0 : (Alg).act g (x 0) = x 1 := (hmv w₁ hw₁ 0 1).mpr hm1
    have hhx0 : (Alg).act h (x 0) = x 1 := (hmv w₂ hw₂ 0 1).mpr hm2
    have hge_g : (Alg).crit g ≤ x 0 := by
      by_contra hlt_g
      have hfix := (Alg).crit_fix g (x 0) (not_le.mp hlt_g)
      exact hx01.ne (hfix.symm.trans hgx0)
    have hge_h : (Alg).crit h ≤ x 0 := by
      by_contra hlt_h
      have hfix := (Alg).crit_fix h (x 0) (not_le.mp hlt_h)
      exact hx01.ne (hfix.symm.trans hhx0)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨x 0, hge_g, hgx0.trans hhx0.symm⟩⟩
    · exact fun h00 => (lt_irrefl (x 0)) ((hlt 0 0).mpr h00)
    · exact fun h11 => (lt_irrefl (x 1)) ((hlt 1 1).mpr h11)
    · exact fun h10 => hx01.asymm ((hlt 1 0).mpr h10)
    · intro h00
      exact hx01.ne (((hmv w₁ hw₁ 0 0).mpr h00).symm.trans hgx0)
    · intro h11
      have hx1_lt := (RoadRecover.fixed_iff g (x 1)).mp ((hmv w₁ hw₁ 1 1).mpr h11)
      exact (hge_g.trans hx01.le).not_gt hx1_lt
    · intro h10
      have hle : x 1 ≤ (Alg).act g (x 1) := ((Alg).act_strictMono g).le_apply
      rw [(hmv w₁ hw₁ 1 0).mpr h10] at hle
      exact hx01.not_ge hle
    · intro h00
      exact hx01.ne (((hmv w₂ hw₂ 0 0).mpr h00).symm.trans hhx0)
    · intro h11
      have hx1_lt := (RoadRecover.fixed_iff h (x 1)).mp ((hmv w₂ hw₂ 1 1).mpr h11)
      exact (hge_h.trans hx01.le).not_gt hx1_lt
    · intro h10
      have hle : x 1 ≤ (Alg).act h (x 1) := ((Alg).act_strictMono h).le_apply
      rw [(hmv w₂ hw₂ 1 0).mpr h10] at hle
      exact hx01.not_ge hle
  · rintro ⟨hn00, hn11, hn10, hnw100, hnw111, hnw110, hnw200, hnw211, hnw210, ⟨x₀, hge_g, heq⟩⟩
    have hx01 : x₀ < (Alg).act g x₀ :=
      lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
        (fun hfix => hge_g.not_gt ((RoadRecover.fixed_iff g x₀).mp hfix.symm))
    have hge_h : (Alg).crit h ≤ x₀ := by
      by_contra hlt_h
      have hfix := (Alg).crit_fix h x₀ (not_le.mp hlt_h)
      exact hx01.ne (heq.trans hfix).symm
    let x : Fin 2 → Set.Iio o := fun i => if i = 0 then x₀ else (Alg).act g x₀
    refine ⟨x, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp [x]
      · exact iff_of_false (lt_irrefl _) hn00
      · exact iff_of_true hx01 h01
      · exact iff_of_false hx01.asymm hn10
      · exact iff_of_false (lt_irrefl _) hn11
    · intro w hw i j
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · fin_cases i <;> fin_cases j <;> dsimp [x]
        · exact iff_of_false hx01.ne' hnw100
        · exact iff_of_true rfl hm1
        · refine iff_of_false (fun h10 => ?_) hnw110
          have hle : (Alg).act g x₀ ≤ (Alg).act g ((Alg).act g x₀) :=
            ((Alg).act_strictMono g).le_apply
          rw [h10] at hle
          exact hx01.not_ge hle
        · refine iff_of_false (fun h11 => ?_) hnw111
          exact (hge_g.trans hx01.le).not_gt ((RoadRecover.fixed_iff g _).mp h11)
      · rw [Set.mem_singleton_iff.mp hw']
        fin_cases i <;> fin_cases j <;> dsimp [x]
        · exact iff_of_false (by rw [← heq]; exact hx01.ne') hnw200
        · exact iff_of_true heq.symm hm2
        · refine iff_of_false (fun h10 => ?_) hnw210
          have hle : (Alg).act g x₀ ≤ (Alg).act h ((Alg).act g x₀) :=
            ((Alg).act_strictMono h).le_apply
          rw [h10] at hle
          exact hx01.not_ge hle
        · refine iff_of_false (fun h11 => ?_) hnw211
          exact (hge_h.trans hx01.le).not_gt ((RoadRecover.fixed_iff h _).mp h11)

/-- Exact characterization of a **single** transfer edge (`P.move w₁ 0 1 ∧ ¬ P.move w₂ 0 1`)
    when `P.lt 0 1` and `crit(w₁) ≠ crit(w₂)`. -/
private theorem two_codes_single_edge_iff_ordered (z : Self ho) (w₁ w₂ : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (P : Pattern (Fin 2)) (h01 : P.lt 0 1) (hm1 : P.move w₁ 0 1) (hnm2 : ¬ P.move w₂ 0 1) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      (¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
       ¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 1 ∧ ¬ P.move w₁ 1 0 ∧
       ¬ P.move w₂ 1 0 ∧
       ((P.move w₂ 0 0 ∧ P.move w₂ 1 1 ∧
          (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) <
            (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∨
        (P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧
          (Alg).crit (RealizeQiSource.eval Cmp z w₁) <
            (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∨
        (¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1))) := by
  set g := RealizeQiSource.eval Cmp z w₁
  set h := RealizeQiSource.eval Cmp z w₂
  have hw₁ : w₁ ∈ ({w₁, w₂} : Set Code) := by simp
  have hw₂ : w₂ ∈ ({w₁, w₂} : Set Code) := by simp
  constructor
  · rintro ⟨x, hlt, hmv⟩
    have hx01 : x 0 < x 1 := (hlt 0 1).mpr h01
    have hgx0 : (Alg).act g (x 0) = x 1 := (hmv w₁ hw₁ 0 1).mpr hm1
    have hge_g : (Alg).crit g ≤ x 0 := by
      by_contra hlt_g
      exact hx01.ne (((Alg).crit_fix g (x 0) (not_le.mp hlt_g)).symm.trans hgx0)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h00 => (lt_irrefl (x 0)) ((hlt 0 0).mpr h00)
    · exact fun h11 => (lt_irrefl (x 1)) ((hlt 1 1).mpr h11)
    · exact fun h10 => hx01.asymm ((hlt 1 0).mpr h10)
    · exact fun h00 => hx01.ne (((hmv w₁ hw₁ 0 0).mpr h00).symm.trans hgx0)
    · intro h11
      exact (hge_g.trans hx01.le).not_gt ((RoadRecover.fixed_iff g (x 1)).mp ((hmv w₁ hw₁ 1 1).mpr h11))
    · intro h10
      have hle : x 1 ≤ (Alg).act g (x 1) := ((Alg).act_strictMono g).le_apply
      rw [(hmv w₁ hw₁ 1 0).mpr h10] at hle
      exact hx01.not_ge hle
    · intro h10
      have hle : x 1 ≤ (Alg).act h (x 1) := ((Alg).act_strictMono h).le_apply
      rw [(hmv w₂ hw₂ 1 0).mpr h10] at hle
      exact hx01.not_ge hle
    · by_cases hm200 : P.move w₂ 0 0
      · have hx0h : x 0 < (Alg).crit h :=
          (RoadRecover.fixed_iff h (x 0)).mp ((hmv w₂ hw₂ 0 0).mpr hm200)
        by_cases hm211 : P.move w₂ 1 1
        · left
          have hx1h : x 1 < (Alg).crit h :=
            (RoadRecover.fixed_iff h (x 1)).mp ((hmv w₂ hw₂ 1 1).mpr hm211)
          have hmono : (Alg).act g ((Alg).crit g) ≤ (Alg).act g (x 0) :=
            ((Alg).act_strictMono g).monotone hge_g
          exact ⟨hm200, hm211, hmono.trans_lt (hgx0 ▸ hx1h)⟩
        · right; left
          exact ⟨hm200, hm211, hge_g.trans_lt hx0h⟩
      · right; right
        refine ⟨hm200, fun hm211 => hm200 ?_⟩
        have hx1h : x 1 < (Alg).crit h :=
          (RoadRecover.fixed_iff h (x 1)).mp ((hmv w₂ hw₂ 1 1).mpr hm211)
        exact (hmv w₂ hw₂ 0 0).mp ((RoadRecover.fixed_iff h (x 0)).mpr (hx01.trans hx1h))
  · rintro ⟨hn00, hn11, hn10, hnw100, hnw111, hnw110, hnw210, hcases⟩
    have build : ∀ (x₀ : Set.Iio o), (Alg).crit g ≤ x₀ →
        (x₀ < (Alg).crit h ↔ P.move w₂ 0 0) →
        ((Alg).act g x₀ < (Alg).crit h ↔ P.move w₂ 1 1) →
        (Alg).act h x₀ ≠ (Alg).act g x₀ →
        Observes Cmp z ({w₁, w₂} : Set Code) P := by
      intro x₀ hge_g hx0h hgx0h hne
      have hx01 : x₀ < (Alg).act g x₀ :=
        lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
          (fun hfix => hge_g.not_gt ((RoadRecover.fixed_iff g x₀).mp hfix.symm))
      let x : Fin 2 → Set.Iio o := fun i => if i = 0 then x₀ else (Alg).act g x₀
      refine ⟨x, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> dsimp [x]
        · exact iff_of_false (lt_irrefl _) hn00
        · exact iff_of_true hx01 h01
        · exact iff_of_false hx01.asymm hn10
        · exact iff_of_false (lt_irrefl _) hn11
      · intro w hw i j
        rcases Set.mem_insert_iff.mp hw with rfl | hw'
        · fin_cases i <;> fin_cases j <;> dsimp [x]
          · exact iff_of_false hx01.ne' hnw100
          · exact iff_of_true rfl hm1
          · refine iff_of_false (fun h10 => ?_) hnw110
            have hle : (Alg).act g x₀ ≤ (Alg).act g ((Alg).act g x₀) :=
              ((Alg).act_strictMono g).le_apply
            rw [h10] at hle
            exact hx01.not_ge hle
          · refine iff_of_false (fun h11 => ?_) hnw111
            exact (hge_g.trans hx01.le).not_gt ((RoadRecover.fixed_iff g _).mp h11)
        · rw [Set.mem_singleton_iff.mp hw']
          fin_cases i <;> fin_cases j <;> dsimp [x]
          · exact (RoadRecover.fixed_iff h x₀).trans hx0h
          · exact iff_of_false hne hnm2
          · refine iff_of_false (fun h10 => ?_) hnw210
            have hle : (Alg).act g x₀ ≤ (Alg).act h ((Alg).act g x₀) :=
              ((Alg).act_strictMono h).le_apply
            rw [h10] at hle
            exact hx01.not_ge hle
          · exact (RoadRecover.fixed_iff h ((Alg).act g x₀)).trans hgx0h
    rcases hcases with ⟨hm200, hm211, hgg⟩ | ⟨hm200, hnm211, hgh⟩ | ⟨hnm200, hnm211⟩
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
    · obtain ⟨x₀, hx₀_ge, hx₀_ne⟩ := exists_ge_max_crit_act_ne g h hcrit
      have hge_g : (Alg).crit g ≤ x₀ := (le_max_left _ _).trans hx₀_ge
      have hge_h : (Alg).crit h ≤ x₀ := (le_max_right _ _).trans hx₀_ge
      have hx01 : x₀ < (Alg).act g x₀ :=
        lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
          (fun hfix => hge_g.not_gt ((RoadRecover.fixed_iff g x₀).mp hfix.symm))
      apply build x₀ hge_g
      · exact iff_of_false hge_h.not_gt hnm200
      · exact iff_of_false (hge_h.trans hx01.le).not_gt hnm211
      · exact hx₀_ne.symm

/-- Helper: critical-point and self-image comparisons are mover-independent. -/
private theorem crit_lt_iff_movers (z : Self ho) (z' : Self ho') (a b : Code) :
    ((Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z b)) ↔
      ((Alg').crit (RealizeQiSource.eval Cmp' z' a) < (Alg').crit (RealizeQiSource.eval Cmp' z' b)) := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  rw [RealizeQiUniversality.critical H z L a, RealizeQiUniversality.critical H z L b,
      RealizeQiUniversality.critical H z' L' a, RealizeQiUniversality.critical H z' L' b,
      (RealizeAbstractTables.strict Alg z).lt_iff_lt,
      (RealizeAbstractTables.strict Alg' z').lt_iff_lt]

private theorem act_crit_lt_iff_movers (z : Self ho) (z' : Self ho') (a b : Code) :
    ((Alg).act (RealizeQiSource.eval Cmp z a) ((Alg).crit (RealizeQiSource.eval Cmp z a)) <
        (Alg).crit (RealizeQiSource.eval Cmp z b)) ↔
      ((Alg').act (RealizeQiSource.eval Cmp' z' a) ((Alg').crit (RealizeQiSource.eval Cmp' z' a)) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' b)) := by
  have h1 : (Alg).act (RealizeQiSource.eval Cmp z a) ((Alg).crit (RealizeQiSource.eval Cmp z a)) =
      (Alg).crit (RealizeQiSource.eval Cmp z (.app a a)) := by
    rw [RealizeQiSource.eval, (Alg).crit_app]
  have h1' : (Alg').act (RealizeQiSource.eval Cmp' z' a) ((Alg').crit (RealizeQiSource.eval Cmp' z' a)) =
      (Alg').crit (RealizeQiSource.eval Cmp' z' (.app a a)) := by
    rw [RealizeQiSource.eval, (Alg').crit_app]
  rw [h1, h1']
  exact crit_lt_iff_movers z z' (.app a a) b

/-- Ordered-case invariance for `{w₁, .app w₁ w₂}` when `P.lt 0 1`. -/
private theorem two_invariant_pair_app_ordered (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hcoinc : (∃ y : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ y ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) y =
          (Alg).act (RealizeQiSource.eval Cmp z w₂) y) ↔
      (∃ y' : Set.Iio o', (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤ y' ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) y' =
          (Alg').act (RealizeQiSource.eval Cmp' z' w₂) y'))
    (P : Pattern (Fin 2)) (h01 : P.lt 0 1) :
    Observes Cmp z ({w₁, .app w₁ w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ w₂} : Set Code) P := by
  let w₁₂ : Code := .app w₁ w₂
  have hcrit : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w₁₂) :=
    (crit_app_ne_self (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂)).symm
  have hcrit' : (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≠
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁₂) :=
    (crit_app_ne_self (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂)).symm
  by_cases h10_mv : ∃ w ∈ ({w₁, w₁₂} : Set Code), P.move w 1 0
  · obtain ⟨w, hw, hw10⟩ := h10_mv
    refine iff_of_false ?_ ?_
    · rintro ⟨x, hlt, hmv⟩
      have hx01 := (hlt 0 1).mpr h01
      have hle := ((Alg).act_strictMono (RealizeQiSource.eval Cmp z w)).le_apply (x := x 1)
      rw [(hmv w hw 1 0).mpr hw10] at hle
      exact hx01.not_ge hle
    · rintro ⟨x, hlt, hmv⟩
      have hx01 := (hlt 0 1).mpr h01
      have hle := ((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' w)).le_apply (x := x 1)
      rw [(hmv w hw 1 0).mpr hw10] at hle
      exact hx01.not_ge hle
  · push Not at h10_mv
    by_cases hm1 : P.move w₁ 0 1
    · by_cases hm2 : P.move w₁₂ 0 1
      · rw [two_codes_coinc_iff_ordered z w₁ w₁₂ P h01 hm1 hm2,
            two_codes_coinc_iff_ordered z' w₁ w₁₂ P h01 hm1 hm2]
        have hpull : (∃ x₀ : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ x₀ ∧
            (Alg).act (RealizeQiSource.eval Cmp z w₁) x₀ =
              (Alg).act (RealizeQiSource.eval Cmp z w₁₂) x₀) ↔
            (∃ y : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ y ∧
              (Alg).act (RealizeQiSource.eval Cmp z w₁) y =
                (Alg).act (RealizeQiSource.eval Cmp z w₂) y) := by
          simpa [w₁₂, RealizeQiSource.eval, eq_comm] using
            coincident_app_moved_iff (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂)
        have hpull' : (∃ x₀ : Set.Iio o', (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤ x₀ ∧
            (Alg').act (RealizeQiSource.eval Cmp' z' w₁) x₀ =
              (Alg').act (RealizeQiSource.eval Cmp' z' w₁₂) x₀) ↔
            (∃ y' : Set.Iio o', (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤ y' ∧
              (Alg').act (RealizeQiSource.eval Cmp' z' w₁) y' =
                (Alg').act (RealizeQiSource.eval Cmp' z' w₂) y') := by
          simpa [w₁₂, RealizeQiSource.eval, eq_comm] using
            coincident_app_moved_iff (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂)
        simp only [hpull, hpull', hcoinc]
      · rw [two_codes_single_edge_iff_ordered z w₁ w₁₂ hcrit P h01 hm1 hm2,
            two_codes_single_edge_iff_ordered z' w₁ w₁₂ hcrit' P h01 hm1 hm2,
            act_crit_lt_iff_movers z z' w₁ w₁₂,
            crit_lt_iff_movers z z' w₁ w₁₂]
    · by_cases hm2 : P.move w₁₂ 0 1
      · have hpair : ({w₁, w₁₂} : Set Code) = ({w₁₂, w₁} : Set Code) := Set.pair_comm w₁ w₁₂
        rw [hpair,
            two_codes_single_edge_iff_ordered z w₁₂ w₁ hcrit.symm P h01 hm2 hm1,
            two_codes_single_edge_iff_ordered z' w₁₂ w₁ hcrit'.symm P h01 hm2 hm1,
            act_crit_lt_iff_movers z z' w₁₂ w₁,
            crit_lt_iff_movers z z' w₁₂ w₁]
      · apply two_invariant_of_no_edge z z' ((Set.finite_singleton w₁₂).insert w₁) P
        · intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact hm1
          · rw [Set.mem_singleton_iff.mp hw']; exact hm2
        · exact h10_mv

/-- **Main Theorem 1 (Exact All-`n` `Fin 2` Reduction for Every Application Pair `{w₁, w₁ · w₂}`)**:
    for any two limit ranks `o, o'`, any two strong movers `z : Self ho`, `z' : Self ho'`,
    and any two codes `w₁, w₂ : Code` (arbitrary depth, no stage bound `n`), full `Fin 2`
    pattern invariance on `{w₁, .app w₁ w₂}` (including coincident transfer edges) holds
    **if and only if** `z` and `z'` agree on whether `eval w₁` and `eval w₂` meet at some
    ordinal `y ≥ crit (eval w₁)`. -/
theorem two_invariant_pair_app_iff_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, .app w₁ w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ w₂} : Set Code) P) ↔
    ((∃ y : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ y ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) y =
          (Alg).act (RealizeQiSource.eval Cmp z w₂) y) ↔
     (∃ y' : Set.Iio o', (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤ y' ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) y' =
          (Alg').act (RealizeQiSource.eval Cmp' z' w₂) y')) := by
  constructor
  · intro hall
    let P_coinc : Pattern (Fin 2) := {
      lt := fun i j => i = 0 ∧ j = 1
      move := fun _ i j => i = 0 ∧ j = 1
    }
    have hP := hall P_coinc
    have h01 : P_coinc.lt 0 1 := ⟨rfl, rfl⟩
    have hm1 : P_coinc.move w₁ 0 1 := ⟨rfl, rfl⟩
    have hm2 : P_coinc.move (.app w₁ w₂) 0 1 := ⟨rfl, rfl⟩
    rw [two_codes_coinc_iff_ordered z w₁ (.app w₁ w₂) P_coinc h01 hm1 hm2,
        two_codes_coinc_iff_ordered z' w₁ (.app w₁ w₂) P_coinc h01 hm1 hm2] at hP
    have hpull : (∃ x₀ : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ x₀ ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) x₀ =
          (Alg).act (RealizeQiSource.eval Cmp z (.app w₁ w₂)) x₀) ↔
        (∃ y : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ y ∧
          (Alg).act (RealizeQiSource.eval Cmp z w₁) y =
            (Alg).act (RealizeQiSource.eval Cmp z w₂) y) := by
      simpa [RealizeQiSource.eval, eq_comm] using
        coincident_app_moved_iff (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂)
    have hpull' : (∃ x₀ : Set.Iio o', (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤ x₀ ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) x₀ =
          (Alg').act (RealizeQiSource.eval Cmp' z' (.app w₁ w₂)) x₀) ↔
        (∃ y' : Set.Iio o', (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤ y' ∧
          (Alg').act (RealizeQiSource.eval Cmp' z' w₁) y' =
            (Alg').act (RealizeQiSource.eval Cmp' z' w₂) y') := by
      simpa [RealizeQiSource.eval, eq_comm] using
        coincident_app_moved_iff (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂)
    have hclean : (¬ P_coinc.lt 0 0 ∧ ¬ P_coinc.lt 1 1 ∧ ¬ P_coinc.lt 1 0 ∧
        ¬ P_coinc.move w₁ 0 0 ∧ ¬ P_coinc.move w₁ 1 1 ∧ ¬ P_coinc.move w₁ 1 0 ∧
        ¬ P_coinc.move (.app w₁ w₂) 0 0 ∧ ¬ P_coinc.move (.app w₁ w₂) 1 1 ∧
        ¬ P_coinc.move (.app w₁ w₂) 1 0) := by
      simp [P_coinc]
    rw [← hpull, ← hpull']
    exact ⟨fun h => (hP.mp ⟨hclean.1, hclean.2.1, hclean.2.2.1, hclean.2.2.2.1,
        hclean.2.2.2.2.1, hclean.2.2.2.2.2.1, hclean.2.2.2.2.2.2.1,
        hclean.2.2.2.2.2.2.2.1, hclean.2.2.2.2.2.2.2.2, h⟩).2.2.2.2.2.2.2.2.2,
      fun h => (hP.mpr ⟨hclean.1, hclean.2.1, hclean.2.2.1, hclean.2.2.2.1,
        hclean.2.2.2.2.1, hclean.2.2.2.2.2.1, hclean.2.2.2.2.2.2.1,
        hclean.2.2.2.2.2.2.2.1, hclean.2.2.2.2.2.2.2.2, h⟩).2.2.2.2.2.2.2.2.2⟩
  · intro hcoinc P
    by_cases h01 : P.lt 0 1
    · exact two_invariant_pair_app_ordered z z' w₁ w₂ hcoinc P h01
    · by_cases h10 : P.lt 1 0
      · rw [← observes_swapPat z, ← observes_swapPat z']
        exact two_invariant_pair_app_ordered z z' w₁ w₂ hcoinc (swapPat P) h10
      · exact two_invariant_of_eq z z' ({w₁, .app w₁ w₂} : Set Code) P h01 h10

end TwoPointClassification

/-! ## Section 3. Unconditional All-`n` `Fin 2` Invariance Families (Including Coincident Edges) -/

section UnconditionalFamilies

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

/-- `(k + 1)`-fold composition power of a code `w`: `compPow w 0 = w`,
    `compPow w (k + 1) = .comp w (compPow w k)`. -/
def compPow (w : Code) : ℕ → Code
  | 0 => w
  | k + 1 => .comp w (compPow w k)

/-- Right-nested self-application of a code `w`: `rightSelfIter w 0 = w`,
    `rightSelfIter w (r + 1) = .app w (rightSelfIter w r)`. -/
def rightSelfIter (w : Code) : ℕ → Code
  | 0 => w
  | r + 1 => .app w (rightSelfIter w r)

private theorem act_compPow (z : Self ho) (w : Code) (k : ℕ) (y : Set.Iio o) :
    (Alg).act (RealizeQiSource.eval Cmp z (compPow w k)) y =
      ((Alg).act (RealizeQiSource.eval Cmp z w))^[k + 1] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [compPow, RealizeQiSource.eval, (Cmp).act_comp, ih]
    exact (Function.iterate_succ_apply' ((Alg).act (RealizeQiSource.eval Cmp z w)) (k + 1) y).symm

private theorem crit_compPow (z : Self ho) (w : Code) (k : ℕ) :
    (Alg).crit (RealizeQiSource.eval Cmp z (compPow w k)) =
      (Alg).crit (RealizeQiSource.eval Cmp z w) := by
  set g := RealizeQiSource.eval Cmp z w
  set gk := RealizeQiSource.eval Cmp z (compPow w k)
  apply le_antisymm
  · by_contra hlt
    have hcg : (Alg).crit g < (Alg).crit gk := not_le.mp hlt
    have hfix : (Alg).act gk ((Alg).crit g) = (Alg).crit g := (Alg).crit_fix gk _ hcg
    have hgt : (Alg).crit g < ((Alg).act g)^[k + 1] ((Alg).crit g) := by
      clear hfix hcg hlt gk
      induction k with
      | zero => exact (Alg).crit_lt g
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans_le ((Alg).act_strictMono g).le_apply
    rw [act_compPow] at hfix
    exact hgt.ne' hfix
  · by_contra hlt
    have hck : (Alg).crit gk < (Alg).crit g := not_le.mp hlt
    have hfix : ((Alg).act g)^[k + 1] ((Alg).crit gk) = (Alg).crit gk := by
      clear hlt
      generalize (Alg).crit gk = c at hck ⊢
      induction k with
      | zero => exact (Alg).crit_fix g c hck
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        exact (Alg).crit_fix g c hck
    rw [← act_compPow] at hfix
    exact ((Alg).crit_lt gk).ne' hfix

private theorem iterate_strictMono_of_crit_le (g : Self ho) {y : Set.Iio o}
    (hy : (Alg).crit g ≤ y) : StrictMono (fun n => ((Alg).act g)^[n] y) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  have hge : (Alg).crit g ≤ ((Alg).act g)^[n] y := by
    induction n with
    | zero => exact hy
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((Alg).act_strictMono g).le_apply
  exact lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
    (fun hfix => hge.not_gt ((RoadRecover.fixed_iff g _).mp hfix.symm))

/-- **Main Theorem 2 (Unconditional All-`n` `Fin 2` Invariance for `{w^m, w^m · w^k}`)**:
    for every `w : Code`, every `m, k : ℕ`, every two limit ranks `o, o'`, strong movers
    `z : Self ho`, `z' : Self ho'`, and every `P : Pattern (Fin 2)` (including coincident
    transfer edges), `Observes z {compPow w m, .app (compPow w m) (compPow w k)} P ↔
    Observes z' {compPow w m, .app (compPow w m) (compPow w k)} P`. -/
theorem two_invariant_compPow_app_compPow (z : Self ho) (z' : Self ho')
    (w : Code) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({compPow w m, .app (compPow w m) (compPow w k)} : Set Code) P ↔
      Observes Cmp' z' ({compPow w m, .app (compPow w m) (compPow w k)} : Set Code) P := by
  refine (two_invariant_pair_app_iff_coinc z z' (compPow w m) (compPow w k)).mpr ?_ P
  by_cases hmk : m = k
  · subst hmk
    exact iff_of_true ⟨(Alg).crit _, le_rfl, rfl⟩ ⟨(Alg').crit _, le_rfl, rfl⟩
  · refine iff_of_false ?_ ?_
    · rintro ⟨y, hy, heq⟩
      rw [crit_compPow] at hy
      rw [act_compPow, act_compPow] at heq
      have hinj := (iterate_strictMono_of_crit_le (RealizeQiSource.eval Cmp z w) hy).injective heq
      exact hmk (Nat.succ.inj hinj)
    · rintro ⟨y', hy', heq'⟩
      rw [crit_compPow] at hy'
      rw [act_compPow, act_compPow] at heq'
      have hinj := (iterate_strictMono_of_crit_le (RealizeQiSource.eval Cmp' z' w) hy').injective heq'
      exact hmk (Nat.succ.inj hinj)

private theorem rightSelfIter_act_kappa (z : Self ho) (w : Code) :
    ∀ s : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (rightSelfIter w s))
          (kappa Alg (RealizeQiSource.eval Cmp z w) s) =
        (Alg).act (RealizeQiSource.eval Cmp z w)
          (kappa Alg (RealizeQiSource.eval Cmp z w) s)
  | 0 => rfl
  | s + 1 => by
    change (Alg).act ((Alg).app (RealizeQiSource.eval Cmp z w)
        (RealizeQiSource.eval Cmp z (rightSelfIter w s)))
        ((Alg).act (RealizeQiSource.eval Cmp z w) (kappa Alg (RealizeQiSource.eval Cmp z w) s)) = _
    rw [(Alg).act_app, rightSelfIter_act_kappa z w s]
    rfl

/-- **Main Theorem 3 (Unconditional All-`n` `Fin 2` Invariance for `{w, rightSelfIter w r}`)**:
    for every `w : Code`, every `r : ℕ`, every two limit ranks `o, o'`, strong movers
    `z : Self ho`, `z' : Self ho'`, and every `P : Pattern (Fin 2)` (including coincident
    transfer edges), `Observes z {w, rightSelfIter w r} P ↔ Observes z' {w, rightSelfIter w r} P`. -/
theorem two_invariant_rightSelfIter (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, rightSelfIter w r} : Set Code) P ↔
      Observes Cmp' z' ({w, rightSelfIter w r} : Set Code) P := by
  cases r with
  | zero =>
    simpa [rightSelfIter, Set.pair_eq_singleton] using two_invariant_singleton z z' w P
  | succ s =>
    refine (two_invariant_pair_app_iff_coinc z z' w (rightSelfIter w s)).mpr ?_ P
    exact iff_of_true
      ⟨kappa Alg (RealizeQiSource.eval Cmp z w) s,
        kappa_ge_crit (RealizeQiSource.eval Cmp z w) s,
        (rightSelfIter_act_kappa z w s).symm⟩
      ⟨kappa Alg' (RealizeQiSource.eval Cmp' z' w) s,
        kappa_ge_crit (RealizeQiSource.eval Cmp' z' w) s,
        (rightSelfIter_act_kappa z' w s).symm⟩

/-- **Main Theorem 4a (Unconditional All-`n` `Fin 2` Invariance for `{w₁, w₁ · (w₁ ∘ u)}`)**:
    whenever `crit(eval z u) ≤ crit(eval z w₁)`, every `Fin 2` pattern on
    `{w₁, .app w₁ (.comp w₁ u)}` (including coincident transfer edges) is invariant across
    all strong movers and limit ranks. -/
theorem two_invariant_pair_app_comp_right (z : Self ho) (z' : Self ho')
    (w₁ u : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z u) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z w₁))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .app w₁ (.comp w₁ u)} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ (.comp w₁ u)} : Set Code) P := by
  have hcrit' : (Alg').crit (RealizeQiSource.eval Cmp' z' u) ≤
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) := by
    rw [← not_lt] at hcrit ⊢
    exact mt (crit_lt_iff_movers z z' w₁ u).mpr hcrit
  refine (two_invariant_pair_app_iff_coinc z z' w₁ (.comp w₁ u)).mpr ?_ P
  refine iff_of_false ?_ ?_
  · rintro ⟨y, hy, heq⟩
    rw [RealizeQiSource.eval, (Cmp).act_comp] at heq
    have huy : y < (Alg).act (RealizeQiSource.eval Cmp z u) y :=
      lt_of_le_of_ne ((Alg).act_strictMono _).le_apply
        (fun hfix => (hcrit.trans hy).not_gt ((RoadRecover.fixed_iff _ y).mp hfix.symm))
    exact (((Alg).act_strictMono (RealizeQiSource.eval Cmp z w₁)) huy).ne heq
  · rintro ⟨y', hy', heq'⟩
    rw [RealizeQiSource.eval, (Cmp').act_comp] at heq'
    have huy' : y' < (Alg').act (RealizeQiSource.eval Cmp' z' u) y' :=
      lt_of_le_of_ne ((Alg').act_strictMono _).le_apply
        (fun hfix => (hcrit'.trans hy').not_gt ((RoadRecover.fixed_iff _ y').mp hfix.symm))
    exact (((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' w₁)) huy').ne heq'

/-- **Main Theorem 4b (Unconditional All-`n` `Fin 2` Invariance for `{w₁, w₁ · (u ∘ w₁)}`)**:
    whenever `crit(eval z u) ≤ act (eval z w₁) (crit (eval z w₁))`, every `Fin 2` pattern on
    `{w₁, .app w₁ (.comp u w₁)}` (including coincident transfer edges) is invariant across
    all strong movers and limit ranks. -/
theorem two_invariant_pair_app_comp_left (z : Self ho) (z' : Self ho')
    (w₁ u : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z u) ≤
      (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .app w₁ (.comp u w₁)} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ (.comp u w₁)} : Set Code) P := by
  have hcrit' : (Alg').crit (RealizeQiSource.eval Cmp' z' u) ≤
      (Alg').act (RealizeQiSource.eval Cmp' z' w₁) ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁)) := by
    rw [← not_lt] at hcrit ⊢
    exact mt (act_crit_lt_iff_movers z z' w₁ u).mpr hcrit
  refine (two_invariant_pair_app_iff_coinc z z' w₁ (.comp u w₁)).mpr ?_ P
  refine iff_of_false ?_ ?_
  · rintro ⟨y, hy, heq⟩
    rw [RealizeQiSource.eval, (Cmp).act_comp] at heq
    have hwy : (Alg).crit (RealizeQiSource.eval Cmp z u) ≤
        (Alg).act (RealizeQiSource.eval Cmp z w₁) y :=
      hcrit.trans (((Alg).act_strictMono (RealizeQiSource.eval Cmp z w₁)).monotone hy)
    have hgt : (Alg).act (RealizeQiSource.eval Cmp z w₁) y <
        (Alg).act (RealizeQiSource.eval Cmp z u) ((Alg).act (RealizeQiSource.eval Cmp z w₁) y) :=
      lt_of_le_of_ne ((Alg).act_strictMono _).le_apply
        (fun hfix => hwy.not_gt ((RoadRecover.fixed_iff _ _).mp hfix.symm))
    exact hgt.ne heq
  · rintro ⟨y', hy', heq'⟩
    rw [RealizeQiSource.eval, (Cmp').act_comp] at heq'
    have hwy' : (Alg').crit (RealizeQiSource.eval Cmp' z' u) ≤
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) y' :=
      hcrit'.trans (((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' w₁)).monotone hy')
    have hgt' : (Alg').act (RealizeQiSource.eval Cmp' z' w₁) y' <
        (Alg').act (RealizeQiSource.eval Cmp' z' u) ((Alg').act (RealizeQiSource.eval Cmp' z' w₁) y') :=
      lt_of_le_of_ne ((Alg').act_strictMono _).le_apply
        (fun hfix => hwy'.not_gt ((RoadRecover.fixed_iff _ _).mp hfix.symm))
    exact hgt'.ne heq'

end UnconditionalFamilies

end LogicUnity.CrossRepo.GeminiRecoverAppCoinc

#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCoinc.crit_app_ne_self
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCoinc.act_app_eq_act_iff_exists
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCoinc.coincident_app_moved_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_pair_app_iff_coinc
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_compPow_app_compPow
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_rightSelfIter
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_pair_app_comp_right
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_pair_app_comp_left

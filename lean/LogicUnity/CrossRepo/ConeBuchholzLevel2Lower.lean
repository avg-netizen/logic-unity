import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.ConeBuchholzLower
import LogicUnity.CrossRepo.ConeBuchholzLevels
import LogicUnity.CrossRepo.Gain2Omega2Upper
import R1Calculator.Correctness

/-!
# CONE Up: Uniform `TopSubscriptsLt`/`D_{N+1}` Reflection Step and 2-Cardinal Buchholz Lower Bound `psiN 2 0 (capN 2) ≤ index (level 3)`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Up direction — first priority).
-/

namespace LogicUnity.CrossRepo.ConeBuchholzLevel2Lower

open Ordinal Order
open O6Gain2 (E ep plus pow big)
open LogicUnity.CrossRepo.DotBuchholzReferenceSource
open LogicUnity.CrossRepo.DotBuchholzReference
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeBuchholzLower
open LogicUnity.CrossRepo.ConeBuchholzLevels
open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}

/-! ### Section 1: General `N`-Cardinal `GenHull` Normal-Form & CNF Closure -/

section GenHullNormalForm

/-- Iterated `ω`-tower above `x`: `ωTower x 0 = x`, `ωTower x (n + 1) = ω ^ (ωTower x n)`. -/
noncomputable def ωTower (x : O) : ℕ → O
  | 0 => x
  | n + 1 => ω ^ (ωTower x n)

theorem ωTower_mem_genHull {const : List O} {fs : List (O → O)} {b x : O}
    (hx : GenHull const fs b x) : ∀ n : ℕ, GenHull const fs b (ωTower x n)
  | 0 => hx
  | n + 1 => GenHull.exp (ωTower_mem_genHull hx n)

theorem ωTower_succ_lt_capN (N : ℕ) : ∀ n : ℕ, ωTower (baseN N + 1) n < capN N
  | 0 => by
    have h1 : (1 : O) < capN N := by
      have hpos : (0 : O) < capN N := ep (capN_E N)
      rw [← capN_E N, ← opow_zero (ω : O)]
      exact (isNormal_opow one_lt_omega0).strictMono hpos
    exact plus (capN_E N) (baseN_lt_capN N) h1
  | n + 1 => pow (capN_E N) (ωTower_succ_lt_capN N n)

theorem iSup_ωTower_E (x : O) : E (⨆ n : ℕ, ωTower x n) := by
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun n => ?_
  exact Ordinal.le_iSup (ωTower x) (n + 1)

theorem exists_epsilon_eq_of_E {L : O} (hE : E L) : ∃ α : O, ε_ α = L := by
  have hmem : L ∈ Set.range (Ordinal.deriv (ω ^ ·)) :=
    (Ordinal.mem_range_deriv (isNormal_opow one_lt_omega0)).mpr hE
  obtain ⟨α, hα⟩ := hmem
  exact ⟨α, by simpa [Ordinal.epsilon_eq_deriv] using hα⟩

theorem epsilon_lt_omegaN_succ (k : ℕ) : ∀ β < ΩN (k + 1), ε_ β < ΩN (k + 1) := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ
    have hnorm : Order.IsNormal epsilon := isNormal_veblen 1
    by_cases h0 : β = 0
    · subst h0
      have h1 : (1 : O) < ΩN (k + 1) := one_lt_omega0.trans (omega0_lt_omegaN_succ k)
      have hT : ∀ n : ℕ, ωTower 1 n < ΩN (k + 1) := by
        intro n
        induction n with
        | zero => exact h1
        | succ n ihn => exact omegaN_succ_pow ihn
      obtain ⟨α, hα⟩ := exists_epsilon_eq_of_E (iSup_ωTower_E 1)
      have hle : ε_ 0 ≤ ⨆ n : ℕ, ωTower 1 n := by
        rw [← hα]; exact hnorm.monotone (zero_le (a := α))
      have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
        rw [Cardinal.lift_id, Cardinal.mk_nat]; exact aleph0_lt_aleph_succ k
      exact hle.trans_lt (iSup_lt_omegaN_succ hnat hT)
    · rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨α, rfl⟩ | hlim
      · exact False.elim (h0 rfl)
      · have hα : α < ΩN (k + 1) := (lt_add_one α).trans hβ
        have hεα : ε_ α < ΩN (k + 1) := ih α (lt_add_one α) hα
        have hT : ∀ n : ℕ, ωTower (ε_ α + 1) n < ΩN (k + 1) := by
          intro n
          induction n with
          | zero => exact omegaN_succ_succ hεα
          | succ n ihn => exact omegaN_succ_pow ihn
        obtain ⟨δ, hδ⟩ := exists_epsilon_eq_of_E (iSup_ωTower_E (ε_ α + 1))
        have hgt : ε_ α < ⨆ n : ℕ, ωTower (ε_ α + 1) n :=
          (lt_add_one (ε_ α)).trans_le (Ordinal.le_iSup (ωTower (ε_ α + 1)) 0)
        have hle : ε_ (α + 1) ≤ ⨆ n : ℕ, ωTower (ε_ α + 1) n := by
          rw [← hδ] at hgt ⊢
          exact hnorm.monotone (Order.add_one_le_of_lt (hnorm.strictMono.lt_iff_lt.mp hgt))
        have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
          rw [Cardinal.lift_id, Cardinal.mk_nat]; exact aleph0_lt_aleph_succ k
        exact hle.trans_lt (iSup_lt_omegaN_succ hnat hT)
      · haveI : Nonempty (Set.Iio β) := ⟨⟨0, hlim.bot_lt⟩⟩
        rw [← hlim.iSup_Iio, hnorm.map_iSup Ordinal.bddAbove_of_small]
        have hcard : #(Set.Iio β) < Cardinal.lift.{1, 0} (ℵ_ ((k + 1 : ℕ) : Ordinal.{0})) := by
          rw [Cardinal.mk_Iio_ordinal]
          exact Cardinal.lift_lt.mpr (lt_omegaN_iff_card_lt.mp hβ)
        exact iSup_lt_omegaN_succ hcard fun x => ih x.1 x.2 (x.2.trans hβ)

theorem epsilon_omegaN_succ (k : ℕ) : ε_ (ΩN (k + 1)) = ΩN (k + 1) := by
  have hnorm : Order.IsNormal epsilon := isNormal_veblen 1
  refine le_antisymm ?_ (hnorm.strictMono.id_le _)
  have hlim : Order.IsSuccLimit (ΩN (k + 1)) := by
    have hE := omegaN_succ_E k
    rw [← hE]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (omegaN_pos (k + 1)).ne'
  haveI : Nonempty (Set.Iio (ΩN (k + 1))) := ⟨⟨0, omegaN_pos (k + 1)⟩⟩
  conv_lhs => rw [← hlim.iSup_Iio]
  rw [hnorm.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun x => (epsilon_lt_omegaN_succ k x.1 x.2).le

theorem capN_eq_iSup_ωTower (N : ℕ) : capN N = ⨆ n : ℕ, ωTower (baseN N + 1) n := by
  refine le_antisymm ?_ (Ordinal.iSup_le fun n => (ωTower_succ_lt_capN N n).le)
  set L := ⨆ n : ℕ, ωTower (baseN N + 1) n with hL_def
  have hgt : baseN N < L :=
    (lt_add_one (baseN N)).trans_le (Ordinal.le_iSup (ωTower (baseN N + 1)) 0)
  obtain ⟨δ, hδ⟩ := exists_epsilon_eq_of_E (iSup_ωTower_E (baseN N + 1))
  rw [← hL_def] at hδ
  have hnorm : Order.IsNormal epsilon := isNormal_veblen 1
  unfold capN
  split_ifs with h0
  · rw [← hδ]; exact hnorm.monotone (zero_le (a := δ))
  · cases N with
    | zero => exact False.elim (h0 rfl)
    | succ m =>
      rw [← hδ] at hgt ⊢
      have hbase : baseN (m + 1) = ε_ (baseN (m + 1)) := (epsilon_omegaN_succ m).symm
      rw [hbase] at hgt
      exact hnorm.monotone (Order.add_one_le_of_lt (hnorm.strictMono.lt_iff_lt.mp hgt))

theorem genHull_capN_cofinal (N k : ℕ) {b γ : O} (hb : 0 < b) (hγ : γ < capN N) :
    ∃ δ, γ ≤ δ ∧ δ < capN N ∧ GenHull [baseN N] (fsN N k) b δ := by
  rw [capN_eq_iSup_ωTower N] at hγ
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hγ
  have h1 : GenHull [baseN N] (fsN N k) b 1 := by
    simpa [opow_zero] using GenHull.exp (GenHull.old hb)
  have hbase : GenHull [baseN N] (fsN N k) b (baseN N) :=
    GenHull.c (List.mem_singleton_self _)
  exact ⟨ωTower (baseN N + 1) n, hn.le, ωTower_succ_lt_capN N n,
    ωTower_mem_genHull (GenHull.add hbase h1) n⟩

/-- **General `N`-cardinal collapsing normal-form theorem:** for every `N, k : ℕ` and
`γ < capN N`, there exists `γ' ∈ GenHull [baseN N] (fsN N k) (psiN N k γ)` with
`γ ≤ γ' < capN N` and `psiN N k γ' = psiN N k γ`. -/
theorem exists_hull_mem_eq_psiN (N k : ℕ) {γ : O} (hγ : γ < capN N) :
    ∃ γ', γ ≤ γ' ∧ γ' < capN N ∧
      GenHull [baseN N] (fsN N k) (psiN N k γ) γ' ∧
      psiN N k γ' = psiN N k γ := by
  set b := psiN N k γ
  have hb_pos : 0 < b := (zero_le (a := baseN k)).trans_lt (psiN_spec N k γ).1
  let S : Set O := {δ | γ ≤ δ ∧ GenHull [baseN N] (fsN N k) b δ}
  obtain ⟨δ₀, hγδ₀, hδ₀_cap, hδ₀_hull⟩ := genHull_capN_cofinal N k hb_pos hγ
  have hne : S.Nonempty := ⟨δ₀, hγδ₀, hδ₀_hull⟩
  set γ' := sInf S
  have hmem : γ' ∈ S := csInf_mem hne
  have hγ'_lt : γ' < capN N := (csInf_le (OrderBot.bddBelow S) ⟨hγδ₀, hδ₀_hull⟩).trans_lt hδ₀_cap
  have hrefl : GenReflect [baseN N] (fsN N k) b γ' := by
    rw [GenReflect]
    refine ⟨(psiN_spec N k γ).2.2.e, fun u hu_lt hu_hull x hx => ?_⟩
    have hu_lt_γ : u < γ := by
      by_contra h
      have hle : γ ≤ u := not_lt.mp h
      exact hu_lt.not_ge (csInf_le (OrderBot.bddBelow S) ⟨hle, hu_hull⟩)
    obtain ⟨c, h1, h2, h3⟩ := (psiN_spec N k γ).2.2.sub hu_lt_γ hu_hull hx
    exact ⟨c, h1, h2, h3⟩
  have hle1 : psiN N k γ' ≤ b := genPsi_le (psiN_spec N k γ).1 hrefl
  have hle2 : b ≤ psiN N k γ' :=
    genPsi_le (psiN_spec N k γ').1 ((psiN_spec N k γ').2.2.down hmem.1)
  exact ⟨γ', hmem.1, hγ'_lt, hmem.2, le_antisymm hle1 hle2⟩

theorem genHull_level1_inter_Iio_omega2 {b x : O} (hE : E b)
    (hx : GenHull [ΩN 2] [] b x) (hx2 : x < ΩN 2) : x < b := by
  induction hx with
  | old h => exact h
  | c hc =>
    simp only [List.mem_singleton] at hc
    exact False.elim (hx2.ne hc)
  | add _ _ ih1 ih2 =>
    have h1 : _ < ΩN 2 := le_self_add.trans_lt hx2
    have h2 : _ < ΩN 2 := le_add_self.trans_lt hx2
    exact plus hE (ih1 h1) (ih2 h2)
  | exp _ ih =>
    have h1 : _ < ΩN 2 := (right_le_opow _ one_lt_omega0).trans_lt hx2
    exact pow hE (ih h1)
  | app hf _ _ => cases hf

theorem fsN_two_zero_eq : fsN 2 0 = [psiN 2 1] := by
  unfold fsN psiStack psiN
  rfl

theorem genHull_level0_inter_Iio_omega1 {a x : O} (hE : E a)
    (hx : GenHull [ΩN 2] (fsN 2 0) a x) (hx1 : x < ΩN 1) : x < a := by
  induction hx with
  | old h => exact h
  | c hc =>
    simp only [List.mem_singleton] at hc
    exact False.elim ((hx1.trans (omegaN_strictMono (by omega : 1 < 2))).ne hc)
  | add _ _ ih1 ih2 =>
    have h1 : _ < ΩN 1 := le_self_add.trans_lt hx1
    have h2 : _ < ΩN 1 := le_add_self.trans_lt hx1
    exact plus hE (ih1 h1) (ih2 h2)
  | exp _ ih =>
    have h1 : _ < ΩN 1 := (right_le_opow _ one_lt_omega0).trans_lt hx1
    exact pow hE (ih h1)
  | app hf _ _ =>
    rw [fsN_two_zero_eq, List.mem_singleton] at hf
    subst hf
    exact False.elim (hx1.not_ge (psiN_spec 2 1 _).1.le)

theorem log_omega0_add_of_le {y z : O} (hy : 0 < y)
    (hle : Ordinal.log ω z ≤ Ordinal.log ω y) :
    Ordinal.log ω (y + z) = Ordinal.log ω y := by
  refine le_antisymm ?_ (Ordinal.log_mono_right ω le_self_add)
  have h1 : y < ω ^ (Ordinal.log ω y + 1) := Ordinal.lt_opow_succ_log_self one_lt_omega0 y
  have h2 : z < ω ^ (Ordinal.log ω y + 1) :=
    (Ordinal.lt_opow_succ_log_self one_lt_omega0 z).trans_le
      ((isNormal_opow one_lt_omega0).monotone (Order.succ_le_succ hle))
  have hprinc : Ordinal.IsPrincipal (· + ·) (ω ^ (Ordinal.log ω y + 1)) :=
    isPrincipal_add_omega0_opow _
  have hlt : y + z < ω ^ (Ordinal.log ω y + 1) := hprinc h1 h2
  exact Order.le_of_lt_succ
    ((Ordinal.lt_opow_iff_log_lt one_lt_omega0 (hy.trans_le le_self_add).ne').mp hlt)

theorem add_eq_right_of_log_lt {y z : O} (hz : 0 < z)
    (hlt : Ordinal.log ω y < Ordinal.log ω z) : y + z = z := by
  have hy_lt : y < ω ^ (Ordinal.log ω z) :=
    (Ordinal.lt_opow_succ_log_self one_lt_omega0 y).trans_le
      ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hlt))
  have hle : ω ^ (Ordinal.log ω z) ≤ z := Ordinal.opow_log_le_self ω hz.ne'
  have hprinc : Ordinal.IsPrincipal (· + ·) (ω ^ (Ordinal.log ω z)) :=
    isPrincipal_add_omega0_opow _
  calc y + z = y + (ω ^ (Ordinal.log ω z) + (z - ω ^ (Ordinal.log ω z))) := by
        rw [Ordinal.add_sub_cancel_of_le hle]
    _ = (y + ω ^ (Ordinal.log ω z)) + (z - ω ^ (Ordinal.log ω z)) := by rw [add_assoc]
    _ = ω ^ (Ordinal.log ω z) + (z - ω ^ (Ordinal.log ω z)) := by
        rw [add_eq_right_of_isPrincipal hprinc hy_lt]
    _ = z := Ordinal.add_sub_cancel_of_le hle

theorem sub_opow_log_add_of_le {y z : O} (hy : 0 < y) :
    (y + z) - ω ^ (Ordinal.log ω y) = (y - ω ^ (Ordinal.log ω y)) + z := by
  have hle_y : ω ^ (Ordinal.log ω y) ≤ y := Ordinal.opow_log_le_self ω hy.ne'
  apply add_left_cancel (a := ω ^ (Ordinal.log ω y))
  rw [Ordinal.add_sub_cancel_of_le (hle_y.trans le_self_add), ← add_assoc,
    Ordinal.add_sub_cancel_of_le hle_y]

theorem cnf_mem_genHull_omega2 {fs : List (O → O)} {a x : O}
    (ha_pos : 0 < a) (ha2 : a < ΩN 2)
    (hfs : ∀ f ∈ fs, ∀ z, f z < ΩN 2)
    (hx : GenHull [ΩN 2] fs a x) :
    ΩN 2 < x →
      GenHull [ΩN 2] fs a (Ordinal.log ω x) ∧
      GenHull [ΩN 2] fs a (x - ω ^ (Ordinal.log ω x)) := by
  induction hx with
  | old h => intro hlt; exact False.elim ((h.trans ha2).not_ge hlt.le)
  | c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    intro hlt; exact False.elim (lt_irrefl _ hlt)
  | app hf _ _ =>
    intro hlt; exact False.elim ((hfs _ hf _).not_ge hlt.le)
  | @exp y hy _ =>
    intro _
    rw [Ordinal.log_opow one_lt_omega0, Ordinal.sub_self]
    exact ⟨hy, GenHull.old ha_pos⟩
  | @add y z hy hz ihy ihz =>
    intro hlt
    by_cases hy0 : y = 0
    · subst hy0; rw [zero_add] at hlt ⊢; exact ihz hlt
    by_cases hz0 : z = 0
    · subst hz0; rw [add_zero] at hlt ⊢; exact ihy hlt
    have hypos : 0 < y := pos_iff_ne_zero.mpr hy0
    have hzpos : 0 < z := pos_iff_ne_zero.mpr hz0
    rcases lt_or_ge (Ordinal.log ω y) (Ordinal.log ω z) with hlog | hlog
    · rw [add_eq_right_of_log_lt hzpos hlog] at hlt ⊢
      exact ihz hlt
    · rw [log_omega0_add_of_le hypos hlog, sub_opow_log_add_of_le hypos]
      rcases lt_trichotomy y (ΩN 2) with hy_lt | rfl | hy_gt
      · exfalso
        have hz_lt : z < ΩN 2 := by
          have hly : Ordinal.log ω y < ΩN 2 :=
            (Ordinal.log_le_self ω y).trans_lt hy_lt
          have hlz : Ordinal.log ω z < ΩN 2 := hlog.trans_lt hly
          exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 z).trans
            (omegaN_succ_pow (omegaN_succ_succ hlz))
        exact hlt.not_ge (omegaN_succ_add hy_lt hz_lt).le
      · rw [show Ordinal.log ω (ΩN 2) = ΩN 2 from by
          have hE := omegaN_succ_E 1
          conv_lhs => rw [← hE]
          exact Ordinal.log_opow one_lt_omega0 (ΩN 2)]
        rw [omegaN_succ_E 1, Ordinal.sub_self, zero_add]
        exact ⟨GenHull.c (List.mem_singleton_self _), hz⟩
      · obtain ⟨hly, hsuby⟩ := ihy hy_gt
        exact ⟨hly, GenHull.add hsuby hz⟩

/-- Elements of `GenHull [ΩN 2] [] b` whose `< b` leaves all lie in `GenHull [ΩN 2] (fsN 2 0) a`. -/
inductive Hull1In0 (a b : O) : O → Prop
  | old {x : O} : x < b → GenHull [ΩN 2] (fsN 2 0) a x → Hull1In0 a b x
  | omega2 : Hull1In0 a b (ΩN 2)
  | add {x y : O} : Hull1In0 a b x → Hull1In0 a b y → Hull1In0 a b (x + y)
  | exp {x : O} : Hull1In0 a b x → Hull1In0 a b (ω ^ x)

theorem Hull1In0.to_genHull1 {a b x : O} (h : Hull1In0 a b x) : GenHull [ΩN 2] [] b x := by
  induction h with
  | old hlt _ => exact .old hlt
  | omega2 => exact .c (List.mem_singleton_self _)
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | exp _ ih => exact .exp ih

theorem Hull1In0.to_genHull0 {a b x : O} (h : Hull1In0 a b x) :
    GenHull [ΩN 2] (fsN 2 0) a x := by
  induction h with
  | old _ h0 => exact h0
  | omega2 => exact .c (List.mem_singleton_self _)
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | exp _ ih => exact .exp ih

theorem log_lt_self_of_omega2_lt_capN2 {x : O} (hlo : ΩN 2 < x) (hhi : x < capN 2) :
    Ordinal.log ω x < x := by
  have hle := Ordinal.log_le_self ω x
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    have hE : E x := by
      have h1 : ω ^ x ≤ x := by
        simpa only [heq] using Ordinal.opow_log_le_self ω ((omegaN_pos 2).trans hlo).ne'
      exact le_antisymm h1 (right_le_opow _ one_lt_omega0)
    obtain ⟨δ, hδ⟩ := exists_epsilon_eq_of_E hE
    have hnorm : Order.IsNormal epsilon := isNormal_veblen 1
    have hgt : ε_ (ΩN 2) < ε_ δ := by rw [epsilon_omegaN_succ 1, hδ]; exact hlo
    have hcap : capN 2 ≤ x := by
      rw [← hδ]
      change ε_ (ΩN 2 + 1) ≤ ε_ δ
      exact hnorm.monotone (Order.add_one_le_of_lt (hnorm.strictMono.lt_iff_lt.mp hgt))
    exact hhi.not_ge hcap
  · exact hlt

theorem sub_opow_log_lt_self {x : O} (hx : 0 < x) :
    x - ω ^ (Ordinal.log ω x) < x := by
  have hle : ω ^ (Ordinal.log ω x) ≤ x := Ordinal.opow_log_le_self ω hx.ne'
  have hsum : ω ^ (Ordinal.log ω x) + (x - ω ^ (Ordinal.log ω x)) = x :=
    Ordinal.add_sub_cancel_of_le hle
  by_contra h
  have hge : x ≤ x - ω ^ (Ordinal.log ω x) := not_lt.mp h
  have h1 : ω ^ (Ordinal.log ω x) + x ≤ x := by
    calc ω ^ (Ordinal.log ω x) + x
        ≤ ω ^ (Ordinal.log ω x) + (x - ω ^ (Ordinal.log ω x)) :=
          (add_le_add_iff_left _).mpr hge
      _ = x := hsum
  have h3 : ∀ n : ℕ, ω ^ (Ordinal.log ω x) * (n : O) ≤ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Nat.cast_succ, mul_add_one]
      have hcomm : ω ^ (Ordinal.log ω x) * (n : O) + ω ^ (Ordinal.log ω x) =
          ω ^ (Ordinal.log ω x) + ω ^ (Ordinal.log ω x) * (n : O) := by
        rw [← mul_add_one, ← mul_one_add]
        congr 1
        norm_cast
        omega
      rw [hcomm]
      exact ((add_le_add_iff_left _).mpr ihn).trans h1
  have h4 : ω ^ (Ordinal.log ω x + 1) ≤ x := by
    rw [opow_add, opow_one, ← Ordinal.iSup_mul_natCast]
    exact Ordinal.iSup_le h3
  exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 x).not_ge h4

/-- **2-cardinal normal-form theorem in `Hull1In0`:** for any `γ < capN 2` in
`GenHull [ΩN 2] (fsN 2 0) a`, letting `b := psiN 2 1 γ`, there exists `γ' < capN 2`
such that `γ ≤ γ'`, `Hull1In0 a b γ'`, and `psiN 2 1 γ' = b`. -/
theorem exists_hull1In0_normalForm {a : O} (ha_pos : 0 < a) (ha1 : a < ΩN 1)
    {γ : O} (hγ_cap : γ < capN 2) (hγ_hull : GenHull [ΩN 2] (fsN 2 0) a γ) :
    ∃ γ', γ ≤ γ' ∧ γ' < capN 2 ∧ Hull1In0 a (psiN 2 1 γ) γ' ∧
      psiN 2 1 γ' = psiN 2 1 γ := by
  set b := psiN 2 1 γ
  have hb_E : E b := (psiN_spec 2 1 γ).2.2.e
  have hb_pos : 0 < b := (omegaN_pos 1).trans (psiN_spec 2 1 γ).1
  have hb2 : b < ΩN 2 := (psiN_spec 2 1 γ).2.1
  have ha2 : a < ΩN 2 := ha1.trans (omegaN_strictMono (by omega : 1 < 2))
  have hfs0 : ∀ f ∈ fsN 2 0, ∀ z, f z < ΩN 2 := by
    intro f hf z
    rw [fsN_two_zero_eq, List.mem_singleton] at hf
    subst hf; exact (psiN_spec 2 1 z).2.1
  have haux : ∀ δ < capN 2, GenHull [ΩN 2] (fsN 2 0) a δ →
      ∃ δ', δ ≤ δ' ∧ δ' < capN 2 ∧ Hull1In0 a b δ' ∧
        ∀ u < δ', GenHull [ΩN 2] [] b u → u < δ := by
    intro δ
    induction δ using WellFoundedLT.induction with
    | ind δ ih =>
      intro hδ_cap hδ_hull
      by_cases hlt_b : δ < b
      · exact ⟨δ, le_rfl, hδ_cap, .old hlt_b hδ_hull, fun u hu _ => hu⟩
      by_cases hlt_2 : δ < ΩN 2
      · refine ⟨ΩN 2, hlt_2.le, baseN_lt_capN 2, .omega2, fun u hu hu1 => ?_⟩
        exact (genHull_level1_inter_Iio_omega2 hb_E hu1 hu).trans_le (not_lt.mp hlt_b)
      by_cases heq_2 : δ = ΩN 2
      · subst heq_2
        exact ⟨ΩN 2, le_rfl, baseN_lt_capN 2, .omega2, fun u hu _ => hu⟩
      have hgt_2 : ΩN 2 < δ := (not_lt.mp hlt_2).lt_of_ne' heq_2
      have hδ_pos : 0 < δ := (omegaN_pos 2).trans hgt_2
      set β := Ordinal.log ω δ
      set r := δ - ω ^ β
      have hβ_lt : β < δ := log_lt_self_of_omega2_lt_capN2 hgt_2 hδ_cap
      have hr_lt : r < δ := sub_opow_log_lt_self hδ_pos
      obtain ⟨hβ_hull, hr_hull⟩ := cnf_mem_genHull_omega2 ha_pos ha2 hfs0 hδ_hull hgt_2
      obtain ⟨β', hβ_le, hβ'_cap, hβ'_in, hβ'_gap⟩ := ih β hβ_lt (hβ_lt.trans hδ_cap) hβ_hull
      obtain ⟨r', hr_le, hr'_cap, hr'_in, hr'_gap⟩ := ih r hr_lt (hr_lt.trans hδ_cap) hr_hull
      rcases hβ_le.eq_or_lt with hβ_eq | hβ_strict
      · -- `β' = β`: take `δ' = ω ^ β + r'`
        refine ⟨ω ^ β + r', ?_, plus (capN_E 2) (pow (capN_E 2) (hβ_lt.trans hδ_cap)) hr'_cap,
          .add (.exp (hβ_eq ▸ hβ'_in)) hr'_in, fun u hu hu1 => ?_⟩
        · conv_lhs => rw [← Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hδ_pos.ne')]
          exact (add_le_add_iff_left _).mpr hr_le
        · by_cases hu_lt : u < ω ^ β
          · exact hu_lt.trans_le (Ordinal.opow_log_le_self ω hδ_pos.ne')
          · have hle_u : ω ^ β ≤ u := not_lt.mp hu_lt
            by_cases hu_le2 : u ≤ ΩN 2
            · exact hu_le2.trans_lt hgt_2
            have hu_gt2 : ΩN 2 < u := not_le.mp hu_le2
            have hu_sub_lt : u - ω ^ β < r' := by
              by_contra h
              exact hu.not_ge (((add_le_add_iff_left (ω ^ β)).mpr (not_lt.mp h)).trans_eq
                (Ordinal.add_sub_cancel_of_le hle_u))
            have hr'_le_pow : r' ≤ ω ^ (β + 1) := by
              by_contra h
              have hlt_r' : ω ^ (β + 1) < r' := not_le.mp h
              have h1_hull : GenHull [ΩN 2] [] b 1 := by
                simpa [opow_zero] using GenHull.exp (GenHull.old hb_pos)
              have hpow_hull : GenHull [ΩN 2] [] b (ω ^ (β + 1)) :=
                GenHull.exp (GenHull.add (hβ_eq ▸ hβ'_in.to_genHull1) h1_hull)
              have hlt_r : ω ^ (β + 1) < r := hr'_gap _ hlt_r' hpow_hull
              exact (hr_lt.trans (Ordinal.lt_opow_succ_log_self one_lt_omega0 δ)).not_ge hlt_r.le
            have hu_lt_pow : u < ω ^ (β + 1) := by
              refine hu.trans_le ?_
              calc ω ^ β + r' ≤ ω ^ β + ω ^ (β + 1) := (add_le_add_iff_left _).mpr hr'_le_pow
                _ = ω ^ (β + 1) := add_eq_right_of_isPrincipal (isPrincipal_add_omega0_opow _)
                    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one β))
            have hlog_u : Ordinal.log ω u = β := by
              refine le_antisymm ?_ ((Ordinal.opow_le_iff_le_log one_lt_omega0
                ((omegaN_pos 2).trans hu_gt2).ne').mp hle_u)
              exact Order.le_of_lt_succ
                ((Ordinal.lt_opow_iff_log_lt one_lt_omega0 ((omegaN_pos 2).trans hu_gt2).ne').mp hu_lt_pow)
            have hu_sub_hull : GenHull [ΩN 2] [] b (u - ω ^ β) := by
              rw [← hlog_u]
              exact (cnf_mem_genHull_omega2 hb_pos hb2 (fun _ h => by cases h) hu1 hu_gt2).2
            have hu_sub_lt_r : u - ω ^ β < r := hr'_gap _ hu_sub_lt hu_sub_hull
            calc u = ω ^ β + (u - ω ^ β) := (Ordinal.add_sub_cancel_of_le hle_u).symm
              _ < ω ^ β + r := (add_lt_add_iff_left _).mpr hu_sub_lt_r
              _ = δ := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hδ_pos.ne')
      · -- `β < β'`: take `δ' = ω ^ β'`
        refine ⟨ω ^ β', ?_, pow (capN_E 2) hβ'_cap, .exp hβ'_in, fun u hu hu1 => ?_⟩
        · exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 δ).le.trans
            ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hβ_strict))
        · by_cases hu_le2 : u ≤ ΩN 2
          · exact hu_le2.trans_lt hgt_2
          · have hu_gt2 : ΩN 2 < u := not_le.mp hu_le2
            have hlu_lt : Ordinal.log ω u < β' :=
              (Ordinal.lt_opow_iff_log_lt one_lt_omega0 ((omegaN_pos 2).trans hu_gt2).ne').mp hu
            have hlu_hull : GenHull [ΩN 2] [] b (Ordinal.log ω u) :=
              (cnf_mem_genHull_omega2 hb_pos hb2 (fun _ h => by cases h) hu1 hu_gt2).1
            have hlu_lt_β : Ordinal.log ω u < β := hβ'_gap _ hlu_lt hlu_hull
            exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 u).trans_le
              (((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hlu_lt_β)).trans
                (Ordinal.opow_log_le_self ω hδ_pos.ne'))
  obtain ⟨γ', hγ_le, hγ'_cap, hγ'_in, hγ'_gap⟩ := haux γ hγ_cap hγ_hull
  have hrefl : GenReflect [ΩN 2] [] b γ' := by
    rw [GenReflect]
    refine ⟨hb_E, fun u hu_lt hu_hull x hx => ?_⟩
    obtain ⟨c, h1, h2, h3⟩ := (psiN_spec 2 1 γ).2.2.sub (hγ'_gap u hu_lt hu_hull) hu_hull hx
    exact ⟨c, h1, h2, h3⟩
  have hle1 : psiN 2 1 γ' ≤ b := genPsi_le (psiN_spec 2 1 γ).1 hrefl
  have hle2 : b ≤ psiN 2 1 γ' :=
    genPsi_le (psiN_spec 2 1 γ').1 ((psiN_spec 2 1 γ').2.2.down hγ_le)
  exact ⟨γ', hγ_le, hγ'_cap, hγ'_in, le_antisymm hle1 hle2⟩

end GenHullNormalForm

/-! ### Section 2: Uniform `TopSubscriptsLt` & `D_{N+1}` Reflection Witness Step (All `N : ℕ`) -/

section UniformStepWitness

mutual
/-- Subscripts strictly below `w` outside `D_0`-subterms (inside `D_0 a`, `a` may use arbitrary
subscripts). -/
def PTerm.TopSubscriptsLt (w : OrdIdx) : PTerm → Prop
  | .D (.fin 0) _ => True
  | .D u a => u < w ∧ Term.TopSubscriptsLt w a

def Term.TopSubscriptsLt (w : OrdIdx) : Term → Prop
  | [] => True
  | x :: xs => PTerm.TopSubscriptsLt w x ∧ Term.TopSubscriptsLt w xs
end

theorem topSubscriptsLt_append {w : OrdIdx} {s t : Term} :
    Term.TopSubscriptsLt w (s ++ t) ↔ Term.TopSubscriptsLt w s ∧ Term.TopSubscriptsLt w t := by
  induction s with
  | nil => simp [Term.TopSubscriptsLt]
  | cons x xs ih => simp [Term.TopSubscriptsLt, ih, and_assoc]

theorem topSubscriptsLt_of_subscriptsLt_both {w : OrdIdx} :
    (∀ x : PTerm, PTerm.SubscriptsLt w x → PTerm.TopSubscriptsLt w x) ∧
    (∀ t : Term, Term.SubscriptsLt w t → Term.TopSubscriptsLt w t) := by
  have hp : ∀ x : PTerm, PTerm.SubscriptsLt w x → PTerm.TopSubscriptsLt w x := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        Term.SubscriptsLt w t → Term.TopSubscriptsLt w t) with
    | D u a iha =>
      intro hx
      cases u with
      | omega => exact ⟨hx.1, iha hx.2⟩
      | fin k =>
        cases k with
        | zero => trivial
        | succ m => exact ⟨hx.1, iha hx.2⟩
    | nil => trivial
    | cons y ys ihy ihys h => exact ⟨ihy h.1, ihys h.2⟩
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _; trivial
  | cons y ys ih => intro h; exact ⟨hp y h.1, ih h.2⟩

theorem topSubscriptsLt_of_ord_zero {w : OrdIdx} {t : Term}
    (ht : IsOT t) (hord : Term.ord t = .fin 0) : Term.TopSubscriptsLt w t := by
  induction t with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | D u a =>
      have hu : u = .fin 0 := hord
      subst hu
      refine ⟨trivial, ?_⟩
      cases xs with
      | nil => trivial
      | cons y ys =>
        have hy_le : PLE y (.D (.fin 0) a) := ht.2.2 y List.mem_cons_self
        have hy_ord : y.ord = .fin 0 := by
          have hle := ord_le_of_PLE hy_le
          cases y with
          | D v b =>
            cases v with
            | omega =>
              rcases hle with h1 | h2
              · simp [PTerm.ord] at h1
              · simp [PTerm.ord] at h2
            | fin k =>
              rcases hle with h1 | h2
              · simp [PTerm.ord] at h1
              · exact h2
        exact ih ht.2.1 hy_ord

theorem topSubscriptsLt_ord_lt {w : OrdIdx} (hw : .fin 0 < w) {t : Term}
    (ht : Term.TopSubscriptsLt w t) : Term.ord t < w := by
  cases t with
  | nil => exact hw
  | cons x xs =>
    cases x with
    | D u a =>
      cases u with
      | omega => exact ht.1.1
      | fin k =>
        cases k with
        | zero => exact hw
        | succ m => exact ht.1.1

theorem G_eq_nil_of_topSubscriptsLt_both {w : OrdIdx} (hw : .fin 0 < w) :
    (∀ x : PTerm, PTerm.TopSubscriptsLt w x → PTerm.G w x = []) ∧
    (∀ t : Term, Term.TopSubscriptsLt w t → Term.G w t = []) := by
  have hp : ∀ x : PTerm, PTerm.TopSubscriptsLt w x → PTerm.G w x = [] := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        Term.TopSubscriptsLt w t → Term.G w t = []) with
    | D u a iha =>
      intro hx
      cases u with
      | omega =>
        have hlt : OrdIdx.omega < w := hx.1
        exact False.elim (OrdIdx.not_omega_lt w hlt)
      | fin k =>
        cases k with
        | zero =>
          simp only [PTerm.G]
          rw [if_pos hw]
        | succ m =>
          simp only [PTerm.G]
          rw [if_pos hx.1]
    | nil => rfl
    | cons y ys ihy ihys h =>
      simp only [Term.G, ihy h.1, ihys h.2, List.append_nil]
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro h
    simp only [Term.G, hp y h.1, ih h.2, List.append_nil]

/-- Unconditional `IsOTP` for `D_{N+1} s` whenever `s` is `IsOT` with `TopSubscriptsLt (.fin (N + 1))`. -/
theorem isOTP_D_succ_of_topSubscriptsLt (N : ℕ) {s : Term}
    (hs_ot : IsOT s) (hs_top : Term.TopSubscriptsLt (.fin (N + 1)) s) :
    IsOTP (.D (.fin (N + 1)) s) := by
  have hw : OrdIdx.fin 0 < .fin (N + 1) := (OrdIdx.fin_lt_fin 0 (N + 1)).2 (Nat.zero_lt_succ N)
  refine ⟨hs_ot, fun c hc => ?_⟩
  rw [(G_eq_nil_of_topSubscriptsLt_both hw).2 s hs_top] at hc
  cases hc

/-- Every `c ∈ Term.G (.fin 0) s` either lies `≤ maxD0Arg s` or has `TopSubscriptsLt w c`. -/
theorem G0_le_maxD0Arg_or_topSubscriptsLt_both {w : OrdIdx} :
    (∀ x : PTerm, IsOTP x → PTerm.TopSubscriptsLt w x →
      ∀ c ∈ PTerm.G (.fin 0) x, TLE c (pMaxD0Arg x) ∨ Term.TopSubscriptsLt w c) ∧
    (∀ t : Term, IsOT t → Term.TopSubscriptsLt w t →
      ∀ c ∈ Term.G (.fin 0) t, TLE c (maxD0Arg t) ∨ Term.TopSubscriptsLt w c) := by
  have hp : ∀ x : PTerm, IsOTP x → PTerm.TopSubscriptsLt w x →
      ∀ c ∈ PTerm.G (.fin 0) x, TLE c (pMaxD0Arg x) ∨ Term.TopSubscriptsLt w c := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        IsOT t → Term.TopSubscriptsLt w t →
          ∀ c ∈ Term.G (.fin 0) t, TLE c (maxD0Arg t) ∨ Term.TopSubscriptsLt w c) with
    | D u a iha =>
      intro hx htop c hc
      cases u with
      | omega =>
        have hG : PTerm.G (.fin 0) (.D .omega a) = a :: Term.G (.fin 0) a := by
          simp [PTerm.G, OrdIdx.not_omega_lt]
        rw [hG, List.mem_cons] at hc
        rcases hc with rfl | hca
        · exact Or.inr htop.2
        · exact iha hx.1 htop.2 c hca
      | fin k =>
        cases k with
        | zero =>
          have hG : PTerm.G (.fin 0) (.D (.fin 0) a) = a :: Term.G (.fin 0) a := by
            simp [PTerm.G, OrdIdx.lt_irrefl]
          rw [hG, List.mem_cons] at hc
          left
          rcases hc with rfl | hca
          · exact tle_maxTerm_left _ _
          · exact TLE_trans (Or.inl (hx.2 c hca)) (tle_maxTerm_left _ _)
        | succ m =>
          have hG : PTerm.G (.fin 0) (.D (.fin (m + 1)) a) = a :: Term.G (.fin 0) a := by
            have hnot : ¬ (OrdIdx.fin (m + 1) < .fin 0) := by simp
            simp [PTerm.G, hnot]
          rw [hG, List.mem_cons] at hc
          rcases hc with rfl | hca
          · exact Or.inr htop.2
          · exact iha hx.1 htop.2 c hca
    | nil => rename_i _ _ c hc; cases hc
    | cons y ys ihy ihys ht htop c hc =>
      rw [Term.G, List.mem_append] at hc
      rcases hc with hcy | hcys
      · rcases ihy ht.1 htop.1 c hcy with hle | ht'
        · exact Or.inl (TLE_trans hle (tle_maxTerm_left _ _))
        · exact Or.inr ht'
      · rcases ihys ht.2.1 htop.2 c hcys with hle | ht'
        · exact Or.inl (TLE_trans hle (tle_maxTerm_right _ _))
        · exact Or.inr ht'
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _ _ c hc; cases hc
  | cons y ys ih =>
    intro ht htop c hc
    rw [Term.G, List.mem_append] at hc
    rcases hc with hcy | hcys
    · rcases hp y ht.1 htop.1 c hcy with hle | ht'
      · exact Or.inl (TLE_trans hle (tle_maxTerm_left _ _))
      · exact Or.inr ht'
    · rcases ih ht.2.1 htop.2 c hcys with hle | ht'
      · exact Or.inl (TLE_trans hle (tle_maxTerm_right _ _))
      · exact Or.inr ht'

/-- If `s` has `TopSubscriptsLt (.fin (N + 1))` and `AllD0Lt B s` where `B ≤ [.D (.fin (N + 2)) []]`,
then `s` has full `SubscriptsLt (.fin (N + 2))`. -/
theorem subscriptsLt_of_topSubscriptsLt_allD0Lt {N : ℕ} {B : Term}
    (hB_le : TLE B [.D (.fin (N + 2)) []]) :
    (∀ x : PTerm, IsOTP x → PTerm.TopSubscriptsLt (.fin (N + 1)) x → PAllD0Lt B x →
      PTerm.SubscriptsLt (.fin (N + 2)) x) ∧
    (∀ t : Term, IsOT t → Term.TopSubscriptsLt (.fin (N + 1)) t → AllD0Lt B t →
      Term.SubscriptsLt (.fin (N + 2)) t) := by
  have hw0 : OrdIdx.fin 0 < .fin (N + 2) := (OrdIdx.fin_lt_fin 0 (N + 2)).2 (Nat.zero_lt_succ _)
  have hw12 : OrdIdx.fin (N + 1) < .fin (N + 2) := (OrdIdx.fin_lt_fin (N + 1) (N + 2)).2 (Nat.lt_succ_self _)
  have hp : ∀ x : PTerm, IsOTP x → PTerm.TopSubscriptsLt (.fin (N + 1)) x → PAllD0Lt B x →
      PTerm.SubscriptsLt (.fin (N + 2)) x := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        IsOT t → Term.TopSubscriptsLt (.fin (N + 1)) t → AllD0Lt B t →
          Term.SubscriptsLt (.fin (N + 2)) t) with
    | D u a iha =>
      intro hx htop hall
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1)
      | fin k =>
        cases k with
        | zero =>
          have ha_lt : TLT a [.D (.fin (N + 2)) []] := tlt_of_tlt_of_tle hall.1 hB_le
          have ha_ord : Term.ord a < .fin (N + 2) := ord_lt_of_TLT_D_zero hw0 ha_lt
          exact (lemma_4_2_1 hw0 hx ha_ord).2
        | succ m =>
          exact ⟨OrdIdx.lt_trans htop.1 hw12, iha hx.1 htop.2 hall⟩
    | nil => trivial
    | cons y ys ihy ihys ht htop hall =>
      exact ⟨ihy ht.1 htop.1 hall.1, ihys ht.2.1 htop.2 hall.2⟩
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _ _ _; trivial
  | cons y ys ih =>
    intro ht htop hall
    exact ⟨hp y ht.1 htop.1 hall.1, ih ht.2.1 htop.2 hall.2⟩

theorem subscriptsLt_fin_lt_omegaCut {M : ℕ} {t : Term}
    (ht : Term.SubscriptsLt (.fin M) t) : TLT [.D (.fin 0) t] omegaCut := by
  change TLT [.D (.fin 0) t] [.D (.fin 0) [.D .omega []]]
  rw [TLT_cons_cons]
  left
  rw [PLT_iff]
  right
  refine ⟨rfl, TLT_of_ord_lt ?_⟩
  cases t with
  | nil => exact OrdIdx.fin_lt_omega 0
  | cons x xs =>
    cases x with
    | D u a =>
      have hu : u < .fin M := ht.1.1
      exact OrdIdx.lt_trans hu (OrdIdx.fin_lt_omega M)

/-- **Uniform `D_{N+1}` reflection witness step (all `N : ℕ`):**
Given `B` ending in `last > .D (.fin (N + 1)) s'` with `[.D 0 B] ≤ level (N + 1)`,
`s'` valid with `TopSubscriptsLt (.fin (N + 1)) s'` and `AllD0Lt B s'`, and
`x < index [.D 0 B]`, produces `w' = q ++ [.D (.fin (N + 1)) s']` with
`SubscriptsLt (.fin (N + 2)) w'`, `IsOTP (.D 0 w')`, and
`x < index [.D 0 w'] < index [.D 0 B]`. -/
theorem step_witness_D_succ (N : ℕ) {B s' : Term}
    (hB_ot : IsOT [.D (.fin 0) B]) (hB_lt : TLT [.D (.fin 0) B] omegaCut)
    (hB_le : TLE [.D (.fin 0) B] (level (N + 1)).val)
    (hB_ends : ∃ pre last, B = pre ++ [last] ∧ PLT (.D (.fin (N + 1)) s') last)
    (hs'_ot : IsOT s') (hs'_top : Term.TopSubscriptsLt (.fin (N + 1)) s') (hs'_all : AllD0Lt B s')
    {x : O} (hx : x < index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩) :
    ∃ (w' : Term) (hw'_ot : IsOT w') (hw'_sub : Term.SubscriptsLt (.fin (N + 2)) w')
      (hw'_otp : IsOTP (.D (.fin 0) w')),
      (∃ q : Term, w' = q ++ [.D (.fin (N + 1)) s']) ∧
      x < index ⟨[.D (.fin 0) w'], ⟨hw'_otp, trivial, fun _ h => by simp at h⟩,
        subscriptsLt_fin_lt_omegaCut hw'_sub⟩ ∧
      index ⟨[.D (.fin 0) w'], ⟨hw'_otp, trivial, fun _ h => by simp at h⟩,
        subscriptsLt_fin_lt_omegaCut hw'_sub⟩ <
      index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩ := by
  obtain ⟨pre, last, hB_eq, hp_lt_last⟩ := hB_ends
  have hB_ne : B ≠ [] := by rw [hB_eq]; simp
  obtain ⟨rx, hrx_otp, hrx_lt_B, hrx_gt⟩ := witness_arg_of_lt_D0 hB_ne hB_ot hB_lt hx
  have hB_le_D : TLE B [.D (.fin (N + 2)) []] := by
    rcases hB_le with h1 | h2
    · change TLT [.D (.fin 0) B] [.D (.fin 0) [.D (.fin (N + 2)) []]] at h1
      rw [TLT_cons_cons] at h1
      rcases h1 with hp | ⟨_, hnil⟩
      · rw [PLT_iff] at hp
        exact Or.inl ((hp.resolve_left (OrdIdx.lt_irrefl _)).2)
      · exact False.elim (not_TLT_nil [] hnil)
    · injection h2 with hhd _
      injection hhd with _ hBeq
      exact Or.inr hBeq
  have hw0 : OrdIdx.fin 0 < .fin (N + 2) := (OrdIdx.fin_lt_fin 0 (N + 2)).2 (Nat.zero_lt_succ _)
  have hw01 : OrdIdx.fin 0 < .fin (N + 1) := (OrdIdx.fin_lt_fin 0 (N + 1)).2 (Nat.zero_lt_succ _)
  have hrx_sub : Term.SubscriptsLt (.fin (N + 2)) rx :=
    (lemma_4_2_1 hw0 hrx_otp (ord_lt_of_TLT_D_zero hw0 (tlt_of_tlt_of_tle hrx_lt_B hB_le_D))).2.2
  have hs'_sub : Term.SubscriptsLt (.fin (N + 2)) s' :=
    (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le_D).2 s' hs'_ot hs'_top hs'_all
  let r := maxTerm rx (maxD0Arg s')
  have hr_otp : IsOTP (.D (.fin 0) r) := by
    unfold r maxTerm; split_ifs
    · exact maxD0Arg_isOTP_D0_both.2 s' hs'_ot
    · exact hrx_otp
  have hr_sub : Term.SubscriptsLt (.fin (N + 2)) r :=
    maxTerm_subscriptsLt hrx_sub (maxD0Arg_subscriptsLt_both.2 s' hs'_sub)
  have hr_lt_B : TLT r B :=
    maxTerm_lt hrx_lt_B ((maxD0Arg_lt_both hB_ne).2 s' hs'_all)
  let p := PTerm.D (.fin (N + 1)) s'
  let q := dropLt p r
  let w' := q ++ [p]
  obtain ⟨rem, hr_eq, hq_ge, hrem_lt⟩ := dropLt_spec p r hr_otp.1
  have hq_ot : IsOT q := isOT_prefix (hr_eq ▸ hr_otp.1)
  have hq_sub : Term.SubscriptsLt (.fin (N + 2)) q := (subscriptsLt_append.mp (hr_eq ▸ hr_sub)).1
  have hp_otp : IsOTP p := isOTP_D_succ_of_topSubscriptsLt N hs'_ot hs'_top
  have hp_ot : IsOT [p] := ⟨hp_otp, trivial, fun _ h => by simp at h⟩
  have hp_sub : Term.SubscriptsLt (.fin (N + 2)) [p] :=
    ⟨⟨(OrdIdx.fin_lt_fin (N + 1) (N + 2)).2 (Nat.lt_succ_self _), hs'_sub⟩, trivial⟩
  have hw'_ot : IsOT w' :=
    isOT_append hq_ot hp_ot fun a ha b hb => by
      simp only [List.mem_singleton] at hb; rw [hb]; exact hq_ge a ha
  have hw'_sub : Term.SubscriptsLt (.fin (N + 2)) w' :=
    subscriptsLt_append.mpr ⟨hq_sub, hp_sub⟩
  have hr_lt_w' : TLT r w' := by
    rw [hr_eq]
    apply TLT_append_cancel
    cases rem with
    | nil => exact TLT_nil_cons _ _
    | cons z zs =>
      exact (TLT_cons_cons _ _ _ _).2 (Or.inl (hrem_lt z List.mem_cons_self))
  have hp_le_w' : TLE [p] w' := tle_singleton_of_all_ge hq_ge
  have hw'_otp : IsOTP (.D (.fin 0) w') := by
    refine ⟨hw'_ot, fun c hc => ?_⟩
    rw [Term.G_append, List.mem_append] at hc
    rcases hc with hcq | hcp
    · have hc_r : c ∈ Term.G (.fin 0) r := by
        rw [hr_eq, Term.G_append]; exact List.mem_append_left _ hcq
      exact TLT_trans (hr_otp.2 c hc_r) hr_lt_w'
    · simp only [Term.G, List.append_nil] at hcp
      have hG0p : PTerm.G (.fin 0) p = s' :: Term.G (.fin 0) s' := by
        have hnot : ¬ (OrdIdx.fin (N + 1) < .fin 0) := by simp
        simp [p, PTerm.G, hnot]
      rw [hG0p, List.mem_cons] at hcp
      rcases hcp with rfl | hcs'
      · have hc_lt_p : TLT c [p] := TLT_of_ord_lt (topSubscriptsLt_ord_lt hw01 hs'_top)
        exact tlt_of_tlt_of_tle hc_lt_p hp_le_w'
      · rcases G0_le_maxD0Arg_or_topSubscriptsLt_both.2 s' hs'_ot hs'_top c hcs' with hle_max | hc_top
        · exact tlt_of_tle_of_tlt (TLE_trans hle_max (tle_maxTerm_right rx (maxD0Arg s'))) hr_lt_w'
        · have hc_lt_p : TLT c [p] := TLT_of_ord_lt (topSubscriptsLt_ord_lt hw01 hc_top)
          exact tlt_of_tlt_of_tle hc_lt_p hp_le_w'
  have hq_lt_B : TLT q B := tlt_of_tle_of_tlt (hr_eq ▸ tle_append_left q rem) hr_lt_B
  have hw'_lt_B : TLT w' B :=
    tlt_append_singleton_of_ends_gt hB_ot.1.1 hq_lt_B hB_eq hp_lt_last
  have hrx_lt_w' : TLT rx w' := tlt_of_tle_of_tlt (tle_maxTerm_left rx (maxD0Arg s')) hr_lt_w'
  have hw'_ot1 : IsOT [.D (.fin 0) w'] := ⟨hw'_otp, trivial, fun _ h => by simp at h⟩
  have hw'_lt1 : TLT [.D (.fin 0) w'] omegaCut := subscriptsLt_fin_lt_omegaCut hw'_sub
  refine ⟨w', hw'_ot, hw'_sub, hw'_otp, ⟨q, rfl⟩,
    hrx_gt w' hw'_ot1 hw'_lt1 hrx_lt_w',
    index_lt_iff.mpr ((TLT_cons_cons _ _ _ _).2
      (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hw'_lt_B⟩))))⟩

end UniformStepWitness


/-! ### Section 3: 2-Cardinal Valuation `val2` on `TopSubscriptsLt (.fin 3)` and Strict Monotonicity -/

section Val2

mutual
/-- Structural weight of a principal term. -/
def pWt : PTerm → ℕ
  | .D _ a => tWt a + 1

/-- Structural weight of a term. -/
def tWt : Term → ℕ
  | [] => 0
  | x :: xs => pWt x + tWt xs + 1
end

theorem tWt_append (s t : Term) : tWt (s ++ t) = tWt s + tWt t := by
  induction s with
  | nil => simp [tWt]
  | cons x xs ih => simp [tWt, ih]; omega

theorem tWt_lt_of_mem_G1_both :
    (∀ x : PTerm, ∀ c ∈ PTerm.G (.fin 1) x, tWt c < pWt x) ∧
    (∀ t : Term, ∀ c ∈ Term.G (.fin 1) t, tWt c < tWt t) := by
  have hp : ∀ x : PTerm, ∀ c ∈ PTerm.G (.fin 1) x, tWt c < pWt x := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        ∀ c ∈ Term.G (.fin 1) t, tWt c < tWt t) with
    | D u a iha =>
      intro c hc
      by_cases hu : u < .fin 1
      · simp [PTerm.G, hu] at hc
      · simp only [PTerm.G, hu, ↓reduceIte, List.mem_cons] at hc
        rcases hc with rfl | hca
        · simp [pWt]
        · exact Nat.lt_trans (iha c hca) (by simp [pWt])
    | nil => rename_i c hc; cases hc
    | cons y ys ihy ihys c hc =>
      rw [Term.G, List.mem_append] at hc
      rcases hc with hcy | hcys
      · exact Nat.lt_of_lt_of_le (ihy c hcy) (by simp [tWt]; omega)
      · exact Nat.lt_of_lt_of_le (ihys c hcys) (by simp [tWt]; omega)
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro c hc; cases hc
  | cons y ys ih =>
    intro c hc
    rw [Term.G, List.mem_append] at hc
    rcases hc with hcy | hcys
    · exact Nat.lt_of_lt_of_le (hp y c hcy) (by simp [tWt]; omega)
    · exact Nat.lt_of_lt_of_le (ih c hcys) (by simp [tWt]; omega)

/-- Predicate asserting every principal summand of a term is a `D_2`-term. -/
def AllD2 : Term → Prop
  | [] => True
  | (.D (.fin 2) _) :: xs => AllD2 xs
  | _ :: _ => False

theorem allD2_append {s t : Term} : AllD2 (s ++ t) ↔ AllD2 s ∧ AllD2 t := by
  induction s with
  | nil => simp [AllD2]
  | cons x xs ih =>
    cases x with
    | D u a =>
      cases u with
      | omega => simp [AllD2]
      | fin k =>
        cases k with
        | zero => simp [AllD2]
        | succ m =>
          cases m with
          | zero => simp [AllD2]
          | succ r =>
            cases r with
            | zero => simp [AllD2, ih]
            | succ _ => simp [AllD2]

/-- Split a term into its leading `D_2`-prefix `hi` and trailing `< D_2`-suffix `lo`. -/
def splitD2 : Term → Term × Term
  | [] => ([], [])
  | (.D (.fin 2) a) :: xs =>
    let p := splitD2 xs
    (.D (.fin 2) a :: p.1, p.2)
  | x :: xs => ([], x :: xs)

theorem splitD2_append (t : Term) : (splitD2 t).1 ++ (splitD2 t).2 = t := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | D u a =>
      cases u with
      | omega => rfl
      | fin k =>
        cases k with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ r =>
            cases r with
            | zero => simp [splitD2, ih]
            | succ _ => rfl

theorem splitD2_allD2 (t : Term) : AllD2 (splitD2 t).1 := by
  induction t with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | D u a =>
      cases u with
      | omega => trivial
      | fin k =>
        cases k with
        | zero => trivial
        | succ m =>
          cases m with
          | zero => trivial
          | succ r =>
            cases r with
            | zero => exact ih
            | succ _ => trivial

theorem splitD2_lo_ord_lt {t : Term} (htop : Term.TopSubscriptsLt (.fin 3) t) :
    Term.ord (splitD2 t).2 < .fin 2 := by
  induction t with
  | nil => exact (OrdIdx.fin_lt_fin 0 2).2 (by omega)
  | cons x xs ih =>
    cases x with
    | D u a =>
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1.1)
      | fin k =>
        cases k with
        | zero => exact (OrdIdx.fin_lt_fin 0 2).2 (by omega)
        | succ m =>
          cases m with
          | zero => exact (OrdIdx.fin_lt_fin 1 2).2 (by omega)
          | succ r =>
            cases r with
            | zero =>
              change Term.ord (splitD2 xs).2 < .fin 2
              exact ih htop.2
            | succ r' =>
              have hlt := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1.1
              omega

theorem allD2_lt_iff_append_lo {hi₁ hi₂ lo₁ : Term}
    (h1 : AllD2 hi₁) (h2 : AllD2 hi₂) (hlo : Term.ord lo₁ < .fin 2)
    (hlt : TLT hi₁ hi₂) : TLT (hi₁ ++ lo₁) hi₂ := by
  induction hi₁ generalizing hi₂ with
  | nil =>
    cases hi₂ with
    | nil => exact False.elim (not_TLT_nil [] hlt)
    | cons y ys =>
      cases y with
      | D v b =>
        cases v with
        | omega => cases h2
        | fin k =>
          cases k with
          | zero => cases h2
          | succ m =>
            cases m with
            | zero => cases h2
            | succ r =>
              cases r with
              | zero =>
                simp only [List.nil_append]
                exact TLT_of_ord_lt hlo
              | succ _ => cases h2
  | cons x xs ih =>
    cases hi₂ with
    | nil => exact False.elim (not_TLT_nil _ hlt)
    | cons y ys =>
      cases x with
      | D u a =>
        cases u with
        | omega => cases h1
        | fin k =>
          cases k with
          | zero => cases h1
          | succ m =>
            cases m with
            | zero => cases h1
            | succ r =>
              cases r with
              | zero =>
                cases y with
                | D v b =>
                  cases v with
                  | omega => cases h2
                  | fin j =>
                    cases j with
                    | zero => cases h2
                    | succ m' =>
                      cases m' with
                      | zero => cases h2
                      | succ r' =>
                        cases r' with
                        | zero =>
                          rw [List.cons_append, TLT_cons_cons]
                          rw [TLT_cons_cons] at hlt
                          rcases hlt with hp | ⟨heq, hxs⟩
                          · exact Or.inl hp
                          · exact Or.inr ⟨heq, ih h1 h2 hxs⟩
                        | succ _ => cases h2
              | succ _ => cases h1

theorem allD2_lt_of_append_lo_lt {hi₁ hi₂ lo₁ : Term}
    (hlt : TLT (hi₁ ++ lo₁) hi₂) : TLT hi₁ hi₂ := by
  rcases TLT_trichotomy hi₁ hi₂ with hlt' | rfl | hgt
  · exact hlt'
  · exact False.elim ((TLT_irrefl hi₁) (tlt_of_tle_of_tlt (tle_append_left hi₁ lo₁) hlt))
  · have h21 : TLT hi₂ (hi₁ ++ lo₁) := tlt_of_tlt_of_tle hgt (tle_append_left hi₁ lo₁)
    exact False.elim (TLT_irrefl hi₂ (TLT_trans h21 hlt))

/-- Whether a term starts with a `D_2`-summand. -/
def hasD2 : Term → Bool
  | (.D (.fin 2) _) :: _ => true
  | _ => false

theorem hasD2_eq_true_iff (t : Term) : hasD2 t = true ↔ (splitD2 t).1 ≠ [] := by
  cases t with
  | nil => simp [hasD2, splitD2]
  | cons x xs =>
    cases x with
    | D u a =>
      cases u with
      | omega => simp [hasD2, splitD2]
      | fin k =>
        cases k with
        | zero => simp [hasD2, splitD2]
        | succ m =>
          cases m with
          | zero => simp [hasD2, splitD2]
          | succ r =>
            cases r with
            | zero => simp [hasD2, splitD2]
            | succ _ => simp [hasD2, splitD2]

theorem hasD2_eq_false_iff (t : Term) : hasD2 t = false ↔ (splitD2 t).1 = [] := by
  rw [← Bool.not_eq_true, hasD2_eq_true_iff, not_not]

noncomputable def indexD0 (a : Term) : O :=
  open Classical in
  if h : IsOT [.D (.fin 0) a] ∧ TLT [.D (.fin 0) a] omegaCut then
    index ⟨[.D (.fin 0) a], h.1, h.2⟩
  else 0

mutual
/-- 2-cardinal ordinal valuation on principal terms with `TopSubscriptsLt (.fin 3)`. -/
noncomputable def val2P : PTerm → O
  | .D (.fin 0) a => indexD0 a
  | .D (.fin 1) a =>
    if hasD2 a then
      ω ^ (psiN 2 1 (val2Hi a - 1) + val2Lo a)
    else
      ω ^ (ΩN 1 + val2 a)
  | .D (.fin 2) a => ω ^ (ΩN 2 + val2 a)
  | .D _ _ => 0

/-- 2-cardinal ordinal valuation on terms with `TopSubscriptsLt (.fin 3)`. -/
noncomputable def val2 : Term → O
  | [] => 0
  | x :: xs => val2P x + val2 xs

/-- Leading `D_2`-prefix exponent sum `∑ ω ^ (val2 aᵢ)`. -/
noncomputable def val2Hi : Term → O
  | (.D (.fin 2) a) :: xs => ω ^ (val2 a) + val2Hi xs
  | _ => 0

/-- Valuation of the trailing `< D_2`-suffix. -/
noncomputable def val2Lo : Term → O
  | [] => 0
  | (.D (.fin 2) _) :: xs => val2Lo xs
  | x :: xs => val2P x + val2 xs
end

theorem val2_append (s t : Term) : val2 (s ++ t) = val2 s + val2 t := by
  induction s with
  | nil => simp [val2]
  | cons x xs ih => simp [val2, ih, add_assoc]

theorem val2Hi_append {s t : Term} (hs : AllD2 s) :
    val2Hi (s ++ t) = val2Hi s + val2Hi t := by
  induction s with
  | nil => simp [val2Hi]
  | cons x xs ih =>
    cases x with
    | D u a =>
      cases u with
      | omega => cases hs
      | fin k =>
        cases k with
        | zero => cases hs
        | succ m =>
          cases m with
          | zero => cases hs
          | succ r =>
            cases r with
            | zero => simp [val2Hi, ih hs, add_assoc]
            | succ _ => cases hs

theorem val2Hi_splitD2 (t : Term) : val2Hi t = val2Hi (splitD2 t).1 := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | D u a =>
      cases u with
      | omega => rfl
      | fin k =>
        cases k with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ r =>
            cases r with
            | zero => simp [splitD2, val2Hi, ih]
            | succ _ => rfl

theorem val2Lo_splitD2 (t : Term) : val2Lo t = val2 (splitD2 t).2 := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | D u a =>
      cases u with
      | omega => rfl
      | fin k =>
        cases k with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ r =>
            cases r with
            | zero => simp [splitD2, val2Lo, ih]
            | succ _ => rfl

theorem val2P_D0_eq {a : Term} (ha_otp : IsOTP (.D (.fin 0) a))
    (ha_sub : Term.SubscriptsLt (.fin 4) a) :
    val2P (.D (.fin 0) a) =
      index ⟨[.D (.fin 0) a], ⟨ha_otp, trivial, fun _ h => by simp at h⟩,
        subscriptsLt_fin_lt_omegaCut ha_sub⟩ := by
  have hot : IsOT [.D (.fin 0) a] := ⟨ha_otp, trivial, fun _ h => by simp at h⟩
  have hlt : TLT [.D (.fin 0) a] omegaCut := subscriptsLt_fin_lt_omegaCut ha_sub
  simp only [val2P, indexD0, dif_pos (And.intro hot hlt)]

theorem indexD0_lt_omegaN_one (a : Term) : indexD0 a < ΩN 1 := by
  unfold indexD0
  split_ifs with h
  · rw [omegaN_one]; exact index_lt_omega_one ⟨[.D (.fin 0) a], h.1, h.2⟩
  · exact omegaN_pos 1

theorem val2P_isPrincipal_add {x : PTerm} (hx : IsOTP x)
    (htop : PTerm.TopSubscriptsLt (.fin 3) x) (hsub : PTerm.SubscriptsLt (.fin 4) x) :
    Ordinal.IsPrincipal (· + ·) (val2P x) := by
  cases x with
  | D u a =>
    cases u with
    | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1)
    | fin k =>
      cases k with
      | zero =>
        rw [val2P_D0_eq hx hsub.2]
        exact index_singleton_isPrincipal_add ⟨hx, trivial, fun _ h => by simp at h⟩
          (subscriptsLt_fin_lt_omegaCut hsub.2)
      | succ m =>
        cases m with
        | zero =>
          simp only [val2P]
          split_ifs <;> exact isPrincipal_add_omega0_opow _
        | succ r =>
          cases r with
          | zero =>
            simp only [val2P]
            exact isPrincipal_add_omega0_opow _
          | succ r' =>
            have hlt := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1
            omega

theorem val2P_pos {x : PTerm} (hx : IsOTP x)
    (htop : PTerm.TopSubscriptsLt (.fin 3) x) (hsub : PTerm.SubscriptsLt (.fin 4) x) :
    (0 : O) < val2P x := by
  cases x with
  | D u a =>
    cases u with
    | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1)
    | fin k =>
      cases k with
      | zero =>
        rw [val2P_D0_eq hx hsub.2, ← index_zeroCut]
        exact index_lt_iff.mpr (TLT_nil_cons _ _)
      | succ m =>
        cases m with
        | zero =>
          simp only [val2P]
          split_ifs <;> exact opow_pos _ omega0_pos
        | succ r =>
          cases r with
          | zero =>
            simp only [val2P]
            exact opow_pos _ omega0_pos
          | succ r' =>
            have hlt := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1
            omega

theorem val2P_ge_one {x : PTerm} (hx : IsOTP x)
    (htop : PTerm.TopSubscriptsLt (.fin 3) x) (hsub : PTerm.SubscriptsLt (.fin 4) x) :
    (1 : O) ≤ val2P x :=
  Order.one_le_iff_pos.mpr (val2P_pos hx htop hsub)

theorem val2_pos_of_ne_nil {t : Term} (ht : IsOT t)
    (htop : Term.TopSubscriptsLt (.fin 3) t) (hsub : Term.SubscriptsLt (.fin 4) t)
    (hne : t ≠ []) : (0 : O) < val2 t := by
  cases t with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    exact lt_of_lt_of_le (val2P_pos ht.1 htop.1 hsub.1) le_self_add

theorem val2Hi_ge_one {hi : Term} (h : AllD2 hi) (hne : hi ≠ []) : (1 : O) ≤ val2Hi hi := by
  cases hi with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    cases x with
    | D u a =>
      cases u with
      | omega => cases h
      | fin k =>
        cases k with
        | zero => cases h
        | succ m =>
          cases m with
          | zero => cases h
          | succ r =>
            cases r with
            | zero =>
              change (1 : O) ≤ ω ^ val2 a + val2Hi xs
              exact (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)).trans le_self_add
            | succ _ => cases h

theorem one_add_sub_one {α : O} (h : (1 : O) ≤ α) : 1 + (α - 1) = α :=
  Ordinal.add_sub_cancel_of_le h

theorem sub_one_lt_sub_one {α β : O} (hα : (1 : O) ≤ α) (hβ : (1 : O) ≤ β) (hlt : α < β) :
    α - 1 < β - 1 := by
  by_contra h
  have hle : β - 1 ≤ α - 1 := not_lt.mp h
  have : β ≤ α := by
    calc β = 1 + (β - 1) := (one_add_sub_one hβ).symm
      _ ≤ 1 + (α - 1) := add_le_add_right hle 1
      _ = α := one_add_sub_one hα
  exact (not_le_of_gt hlt) this

/-- Upper bounds: `val2P` of `D_0` is `< Ω₁`, `D_1` is `< Ω₂`, `val2Lo < Ω₂`, and `val2 < capN 2`. -/
theorem val2_bounds_both :
    (∀ x : PTerm, IsOTP x → PTerm.TopSubscriptsLt (.fin 3) x →
      val2P x < capN 2 ∧ (x.ord < .fin 2 → val2P x < ΩN 2)) ∧
    (∀ t : Term, IsOT t → Term.TopSubscriptsLt (.fin 3) t →
      val2 t < capN 2 ∧ val2Lo t < ΩN 2 ∧ (Term.ord t < .fin 2 → val2 t < ΩN 2)) := by
  have hO12 : ΩN 1 < ΩN 2 := omegaN_strictMono (by omega)
  have hO2c : ΩN 2 < capN 2 := baseN_lt_capN 2
  have hEc : E (capN 2) := capN_E 2
  have hp : ∀ x : PTerm, IsOTP x → PTerm.TopSubscriptsLt (.fin 3) x →
      val2P x < capN 2 ∧ (x.ord < .fin 2 → val2P x < ΩN 2) := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        IsOT t → Term.TopSubscriptsLt (.fin 3) t →
          val2 t < capN 2 ∧ val2Lo t < ΩN 2 ∧ (Term.ord t < .fin 2 → val2 t < ΩN 2)) with
    | D u a iha =>
      intro hx htop
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1)
      | fin k =>
        cases k with
        | zero =>
          have hlt1 : val2P (.D (.fin 0) a) < ΩN 1 := indexD0_lt_omegaN_one a
          exact ⟨hlt1.trans (hO12.trans hO2c), fun _ => hlt1.trans hO12⟩
        | succ m =>
          cases m with
          | zero =>
            have hlt2 : val2P (.D (.fin 1) a) < ΩN 2 := by
              simp only [val2P]
              split_ifs with hd
              · exact omegaN_succ_pow (omegaN_succ_add (psiN_spec 2 1 _).2.1 (iha hx.1 htop.2).2.1)
              · have hord_a : Term.ord a < .fin 2 := by
                  have hnil : (splitD2 a).1 = [] := (hasD2_eq_false_iff a).mp (by simpa using hd)
                  have heq : (splitD2 a).2 = a := by
                    have h := splitD2_append a; rw [hnil, List.nil_append] at h; exact h
                  rw [← heq]; exact splitD2_lo_ord_lt htop.2
                exact omegaN_succ_pow (omegaN_succ_add hO12 ((iha hx.1 htop.2).2.2 hord_a))
            exact ⟨hlt2.trans hO2c, fun _ => hlt2⟩
          | succ r =>
            cases r with
            | zero =>
              have ha_lt : val2 a < capN 2 := (iha hx.1 htop.2).1
              have hltc : val2P (.D (.fin 2) a) < capN 2 := by
                simp only [val2P]
                exact pow hEc (plus hEc hO2c ha_lt)
              exact ⟨hltc, fun hord => False.elim ((OrdIdx.lt_irrefl _) hord)⟩
            | succ r' =>
              have hlt := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1
              omega
    | nil =>
      exact ⟨ep hEc, omegaN_pos 2, fun _ => omegaN_pos 2⟩
    | cons y ys ihy ihys ht htop =>
      have hy_res := ihy ht.1 htop.1
      have hys_res := ihys ht.2.1 htop.2
      have hlt_ord : Term.ord (y :: ys) < .fin 2 → val2 (y :: ys) < ΩN 2 := by
        intro hord
        have hy_lt : val2P y < ΩN 2 := hy_res.2 hord
        have hys_lt : val2 ys < ΩN 2 := by
          cases ys with
          | nil => exact omegaN_pos 2
          | cons z zs =>
            have hz_le := ord_le_of_PLE (ht.2.2 z List.mem_cons_self)
            have hz_lt : z.ord < .fin 2 := by
              rcases hz_le with h1 | h2
              · exact OrdIdx.lt_trans h1 hord
              · exact h2 ▸ hord
            exact hys_res.2.2 hz_lt
        exact omegaN_succ_add hy_lt hys_lt
      have hlo_lt : val2Lo (y :: ys) < ΩN 2 := by
        cases y with
        | D u a =>
          cases u with
          | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1.1)
          | fin k =>
            cases k with
            | zero => exact hlt_ord ((OrdIdx.fin_lt_fin 0 2).2 (by omega))
            | succ m =>
              cases m with
              | zero => exact hlt_ord ((OrdIdx.fin_lt_fin 1 2).2 (by omega))
              | succ r =>
                cases r with
                | zero => exact hys_res.2.1
                | succ r' =>
                  have hlt := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1.1
                  omega
      exact ⟨plus hEc hy_res.1 hys_res.1, hlo_lt, hlt_ord⟩
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _ _; exact ⟨ep hEc, omegaN_pos 2, fun _ => omegaN_pos 2⟩
  | cons y ys ih =>
    intro ht htop
    have hy_res := hp y ht.1 htop.1
    have hys_res := ih ht.2.1 htop.2
    have hlt_ord : Term.ord (y :: ys) < .fin 2 → val2 (y :: ys) < ΩN 2 := by
      intro hord
      have hy_lt : val2P y < ΩN 2 := hy_res.2 hord
      have hys_lt : val2 ys < ΩN 2 := by
        cases ys with
        | nil => exact omegaN_pos 2
        | cons z zs =>
          have hz_le := ord_le_of_PLE (ht.2.2 z List.mem_cons_self)
          have hz_lt : z.ord < .fin 2 := by
            rcases hz_le with h1 | h2
            · exact OrdIdx.lt_trans h1 hord
            · exact h2 ▸ hord
          exact hys_res.2.2 hz_lt
      exact omegaN_succ_add hy_lt hys_lt
    have hlo_lt : val2Lo (y :: ys) < ΩN 2 := by
      cases y with
      | D u a =>
        cases u with
        | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1.1)
        | fin k =>
          cases k with
          | zero => exact hlt_ord ((OrdIdx.fin_lt_fin 0 2).2 (by omega))
          | succ m =>
            cases m with
            | zero => exact hlt_ord ((OrdIdx.fin_lt_fin 1 2).2 (by omega))
            | succ r =>
              cases r with
              | zero => exact hys_res.2.1
              | succ r' =>
                have hlt := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1.1
                omega
    exact ⟨plus hEc hy_res.1 hys_res.1, hlo_lt, hlt_ord⟩

/-- If every `D_1`-subterm of `t` (outside `D_0`-subterms) has `val2P < δ` (where `ΩN 1 < δ`),
then `val2 t ∈ GenHull [ΩN 2] [] δ`. -/
theorem val2_mem_genHull_of_D1_lt_both {δ : O} (hO1 : ΩN 1 < δ) :
    (∀ x : PTerm, IsOTP x → PTerm.TopSubscriptsLt (.fin 3) x → PTerm.SubscriptsLt (.fin 4) x →
      (∀ b ∈ PTerm.G (.fin 1) x, IsOTP (.D (.fin 1) b) →
        Term.TopSubscriptsLt (.fin 3) b → Term.SubscriptsLt (.fin 4) b →
        val2P (.D (.fin 1) b) < δ) →
      GenHull [ΩN 2] [] δ (val2P x)) ∧
    (∀ t : Term, IsOT t → Term.TopSubscriptsLt (.fin 3) t → Term.SubscriptsLt (.fin 4) t →
      (∀ b ∈ Term.G (.fin 1) t, IsOTP (.D (.fin 1) b) →
        Term.TopSubscriptsLt (.fin 3) b → Term.SubscriptsLt (.fin 4) b →
        val2P (.D (.fin 1) b) < δ) →
      GenHull [ΩN 2] [] δ (val2 t)) := by
  have hp : ∀ x : PTerm, IsOTP x → PTerm.TopSubscriptsLt (.fin 3) x → PTerm.SubscriptsLt (.fin 4) x →
      (∀ b ∈ PTerm.G (.fin 1) x, IsOTP (.D (.fin 1) b) →
        Term.TopSubscriptsLt (.fin 3) b → Term.SubscriptsLt (.fin 4) b →
        val2P (.D (.fin 1) b) < δ) →
      GenHull [ΩN 2] [] δ (val2P x) := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        IsOT t → Term.TopSubscriptsLt (.fin 3) t → Term.SubscriptsLt (.fin 4) t →
          (∀ b ∈ Term.G (.fin 1) t, IsOTP (.D (.fin 1) b) →
            Term.TopSubscriptsLt (.fin 3) b → Term.SubscriptsLt (.fin 4) b →
            val2P (.D (.fin 1) b) < δ) →
          GenHull [ΩN 2] [] δ (val2 t)) with
    | D u a iha =>
      intro hx htop hsub hG
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1)
      | fin k =>
        cases k with
        | zero =>
          exact GenHull.old ((indexD0_lt_omegaN_one a).trans hO1)
        | succ m =>
          cases m with
          | zero =>
            have ha_mem : a ∈ PTerm.G (.fin 1) (.D (.fin 1) a) := by
              simp [PTerm.G, OrdIdx.lt_irrefl]
            exact GenHull.old (hG a ha_mem hx htop.2 hsub.2)
          | succ r =>
            cases r with
            | zero =>
              have hGa : ∀ b ∈ Term.G (.fin 1) a, b ∈ PTerm.G (.fin 1) (.D (.fin 2) a) := by
                intro b hb
                have hnot : ¬ (OrdIdx.fin 2 < .fin 1) := by simp
                simp [PTerm.G, hnot, hb]
              have ha_hull : GenHull [ΩN 2] [] δ (val2 a) :=
                iha hx.1 htop.2 hsub.2 (fun b hb => hG b (hGa b hb))
              simp only [val2P]
              exact GenHull.exp (GenHull.add (GenHull.c (List.mem_singleton_self _)) ha_hull)
            | succ r' =>
              have hlt := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1
              omega
    | nil =>
      exact GenHull.old ((omegaN_pos 1).trans hO1)
    | cons y ys ihy ihys ht htop hsub hG =>
      have hy_hull := ihy ht.1 htop.1 hsub.1 fun b hb =>
        hG b (by rw [Term.G]; exact List.mem_append_left _ hb)
      have hys_hull := ihys ht.2.1 htop.2 hsub.2 fun b hb =>
        hG b (by rw [Term.G]; exact List.mem_append_right _ hb)
      exact GenHull.add hy_hull hys_hull
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _ _ _ _; exact GenHull.old ((omegaN_pos 1).trans hO1)
  | cons y ys ih =>
    intro ht htop hsub hG
    have hy_hull := hp y ht.1 htop.1 hsub.1 fun b hb =>
      hG b (by rw [Term.G]; exact List.mem_append_left _ hb)
    have hys_hull := ih ht.2.1 htop.2 hsub.2 fun b hb =>
      hG b (by rw [Term.G]; exact List.mem_append_right _ hb)
    exact GenHull.add hy_hull hys_hull

theorem val2Hi_mem_genHull_of_D1_lt {δ : O} (hO1 : ΩN 1 < δ) {hi : Term}
    (hall : AllD2 hi) (hot : IsOT hi) (htop : Term.TopSubscriptsLt (.fin 3) hi)
    (hsub : Term.SubscriptsLt (.fin 4) hi)
    (hG : ∀ b ∈ Term.G (.fin 1) hi, IsOTP (.D (.fin 1) b) →
      Term.TopSubscriptsLt (.fin 3) b → Term.SubscriptsLt (.fin 4) b →
      val2P (.D (.fin 1) b) < δ) :
    GenHull [ΩN 2] [] δ (val2Hi hi) := by
  induction hi with
  | nil => exact GenHull.old ((omegaN_pos 1).trans hO1)
  | cons x xs ih =>
    cases x with
    | D u a =>
      cases u with
      | omega => cases hall
      | fin k =>
        cases k with
        | zero => cases hall
        | succ m =>
          cases m with
          | zero => cases hall
          | succ r =>
            cases r with
            | zero =>
              have hGa : ∀ b ∈ Term.G (.fin 1) a, b ∈ Term.G (.fin 1) (.D (.fin 2) a :: xs) := by
                intro b hb
                rw [Term.G]; apply List.mem_append_left
                have hnot : ¬ (OrdIdx.fin 2 < .fin 1) := by simp
                simp [PTerm.G, hnot, hb]
              have ha_hull : GenHull [ΩN 2] [] δ (val2 a) :=
                (val2_mem_genHull_of_D1_lt_both hO1).2 a hot.1.1 htop.1.2 hsub.1.2
                  (fun b hb => hG b (hGa b hb))
              have hxs_hull : GenHull [ΩN 2] [] δ (val2Hi xs) :=
                ih hall hot.2.1 htop.2 hsub.2 fun b hb =>
                  hG b (by rw [Term.G]; exact List.mem_append_right _ hb)
              change GenHull [ΩN 2] [] δ (ω ^ val2 a + val2Hi xs)
              exact GenHull.add (GenHull.exp ha_hull) hxs_hull
            | succ _ => cases hall

theorem val2Hi_sub_one_mem_genHull_of_D1_lt {δ : O} (hO1 : ΩN 1 < δ) {hi : Term}
    (hall : AllD2 hi) (hot : IsOT hi) (htop : Term.TopSubscriptsLt (.fin 3) hi)
    (hsub : Term.SubscriptsLt (.fin 4) hi)
    (hG : ∀ b ∈ Term.G (.fin 1) hi, IsOTP (.D (.fin 1) b) →
      Term.TopSubscriptsLt (.fin 3) b → Term.SubscriptsLt (.fin 4) b →
      val2P (.D (.fin 1) b) < δ) :
    GenHull [ΩN 2] [] δ (val2Hi hi - 1) := by
  by_cases hlt : val2Hi hi < ω
  · apply GenHull.old
    exact (Ordinal.sub_le_self (val2Hi hi) 1).trans_lt (hlt.trans ((omega0_lt_omegaN_succ 0).trans hO1))
  · have hge : ω ≤ val2Hi hi := not_lt.mp hlt
    have h1w : (1 : O) + ω = ω := by simp
    have h1add : 1 + val2Hi hi = val2Hi hi := by
      calc 1 + val2Hi hi = 1 + (ω + (val2Hi hi - ω)) := by rw [Ordinal.add_sub_cancel_of_le hge]
        _ = (1 + ω) + (val2Hi hi - ω) := (add_assoc 1 ω _).symm
        _ = ω + (val2Hi hi - ω) := by rw [h1w]
        _ = val2Hi hi := Ordinal.add_sub_cancel_of_le hge
    have hsub_eq : val2Hi hi - 1 = val2Hi hi := by
      have h1 : (1 : O) ≤ val2Hi hi :=
        (by rw [← Nat.cast_one]; exact (Ordinal.natCast_lt_omega0 1).le : (1 : O) ≤ ω).trans hge
      have hcancel : 1 + (val2Hi hi - 1) = 1 + val2Hi hi := by
        rw [one_add_sub_one h1, h1add]
      exact add_left_cancel hcancel
    rw [hsub_eq]
    exact val2Hi_mem_genHull_of_D1_lt hO1 hall hot htop hsub hG

/-- Helper: `IsOTP (.D (.fin 1) b)` propagates to every `b' ∈ Term.G (.fin 1) t`?
Wait: for any `b'` that is the argument of a `D_1` subterm inside `t`, `IsOTP (.D (.fin 1) b')`,
`TopSubscriptsLt (.fin 3) b'`, and `SubscriptsLt (.fin 4) b'` hold automatically from `IsOT t`. -/
theorem val2_strictMono_aux : ∀ n : ℕ,
    (∀ x y : PTerm, pWt x + pWt y ≤ n → IsOTP x → IsOTP y →
      PTerm.TopSubscriptsLt (.fin 3) x → PTerm.TopSubscriptsLt (.fin 3) y →
      PTerm.SubscriptsLt (.fin 4) x → PTerm.SubscriptsLt (.fin 4) y →
      PLT x y → val2P x < val2P y) ∧
    (∀ s t : Term, tWt s + tWt t ≤ n → IsOT s → IsOT t →
      Term.TopSubscriptsLt (.fin 3) s → Term.TopSubscriptsLt (.fin 3) t →
      Term.SubscriptsLt (.fin 4) s → Term.SubscriptsLt (.fin 4) t →
      TLT s t → val2 s < val2 t) ∧
    (∀ hi₁ hi₂ : Term, tWt hi₁ + tWt hi₂ ≤ n → AllD2 hi₁ → AllD2 hi₂ →
      IsOT hi₁ → IsOT hi₂ →
      Term.TopSubscriptsLt (.fin 3) hi₁ → Term.TopSubscriptsLt (.fin 3) hi₂ →
      Term.SubscriptsLt (.fin 4) hi₁ → Term.SubscriptsLt (.fin 4) hi₂ →
      TLT hi₁ hi₂ → val2Hi hi₁ < val2Hi hi₂) ∧
    (∀ b hi : Term, tWt b + tWt hi ≤ n → AllD2 hi → hi ≠ [] →
      IsOTP (.D (.fin 1) b) → IsOT hi →
      Term.TopSubscriptsLt (.fin 3) b → Term.TopSubscriptsLt (.fin 3) hi →
      Term.SubscriptsLt (.fin 4) b → Term.SubscriptsLt (.fin 4) hi →
      TLT b hi → val2P (.D (.fin 1) b) < psiN 2 1 (val2Hi hi - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hO12 : ΩN 1 < ΩN 2 := omegaN_strictMono (by omega)
    have hE2 : E (ΩN 2) := omegaN_succ_E 1
    -- Helper: if `val2P y < δ` for every `y` in `lo` (where `E δ`, `ΩN 1 < δ`, `Term.ord lo < .fin 2`),
    -- and every `D_1 b` in `lo` has `b < hi`, then `val2 lo < δ`.
    have hlo_lt_psi : ∀ (lo hi : Term),
        tWt lo + tWt hi < n → AllD2 hi → hi ≠ [] →
        IsOT lo → IsOT hi →
        Term.TopSubscriptsLt (.fin 3) lo → Term.TopSubscriptsLt (.fin 3) hi →
        Term.SubscriptsLt (.fin 4) lo → Term.SubscriptsLt (.fin 4) hi →
        Term.ord lo < .fin 2 →
        (∀ b ∈ Term.G (.fin 1) lo, TLT b hi) →
        val2 lo < psiN 2 1 (val2Hi hi - 1) := by
      intro lo hi hwt hhi_d2 hhi_ne hlo_ot hhi_ot hlo_top hhi_top hlo_sub hhi_sub hlo_ord hG1
      have hEpsi : E (psiN 2 1 (val2Hi hi - 1)) := psiN_E 2 1 _
      have hO1_psi : ΩN 1 < psiN 2 1 (val2Hi hi - 1) := (psiN_spec 2 1 _).1
      induction lo with
      | nil => exact ep hEpsi
      | cons z zs ihz =>
        have hz_lt : val2P z < psiN 2 1 (val2Hi hi - 1) := by
          cases z with
          | D u c =>
            cases u with
            | omega => exact False.elim (OrdIdx.not_omega_lt _ hlo_top.1.1)
            | fin k =>
              cases k with
              | zero =>
                exact (indexD0_lt_omegaN_one c).trans hO1_psi
              | succ m =>
                cases m with
                | zero =>
                  have hc_mem : c ∈ Term.G (.fin 1) (.D (.fin 1) c :: zs) := by
                    rw [Term.G]; apply List.mem_append_left
                    simp [PTerm.G, OrdIdx.lt_irrefl]
                  have hc_lt_hi : TLT c hi := hG1 c hc_mem
                  have hc_wt : tWt c + tWt hi < n := by
                    simp [tWt, pWt] at hwt; omega
                  exact (ih (tWt c + tWt hi) hc_wt).2.2.2 c hi le_rfl hhi_d2 hhi_ne
                    hlo_ot.1 hhi_ot hlo_top.1.2 hhi_top hlo_sub.1.2 hhi_sub hc_lt_hi
                | succ r =>
                  have hlt := (OrdIdx.fin_lt_fin (r + 2) 2).1 hlo_ord
                  omega
        have hzs_lt : val2 zs < psiN 2 1 (val2Hi hi - 1) := by
          have hzs_wt : tWt zs + tWt hi < n := by simp [tWt] at hwt; omega
          have hzs_ord : Term.ord zs < .fin 2 := by
            cases zs with
            | nil => exact (OrdIdx.fin_lt_fin 0 2).2 (by omega)
            | cons w ws =>
              have hw_le := ord_le_of_PLE (hlo_ot.2.2 w List.mem_cons_self)
              change w.ord < .fin 2
              rcases hw_le with h1 | h2
              · exact OrdIdx.lt_trans h1 hlo_ord
              · rw [h2]; exact hlo_ord
          exact ihz hzs_wt hlo_ot.2.1 hlo_top.2 hlo_sub.2 hzs_ord fun b hb =>
            hG1 b (by rw [Term.G]; exact List.mem_append_right _ hb)
        exact plus hEpsi hz_lt hzs_lt
    -- Clause 1: `val2P x < val2P y` for `pWt x + pWt y ≤ n`
    have h1 : ∀ x y : PTerm, pWt x + pWt y ≤ n → IsOTP x → IsOTP y →
        PTerm.TopSubscriptsLt (.fin 3) x → PTerm.TopSubscriptsLt (.fin 3) y →
        PTerm.SubscriptsLt (.fin 4) x → PTerm.SubscriptsLt (.fin 4) y →
        PLT x y → val2P x < val2P y := by
      intro x y hwt hx hy hx_top hy_top hx_sub hy_sub hxy
      cases x with | D u a =>
      cases y with | D v b =>
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hx_top.1)
      | fin ku =>
      cases v with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hy_top.1)
      | fin kv =>
      have hku : ku < 3 := by
        cases ku with
        | zero => omega
        | succ m => exact (OrdIdx.fin_lt_fin (m + 1) 3).1 hx_top.1
      have hkv : kv < 3 := by
        cases kv with
        | zero => omega
        | succ m => exact (OrdIdx.fin_lt_fin (m + 1) 3).1 hy_top.1
      rw [PLT_iff] at hxy
      rcases hxy with huv | ⟨heq, hab⟩
      · -- `u < v`, so `ku < kv`
        have hlt_k : ku < kv := (OrdIdx.fin_lt_fin ku kv).1 huv
        have hku_cases : ku = 0 ∨ ku = 1 := by omega
        rcases hku_cases with rfl | rfl
        · -- `ku = 0`, `kv ∈ {1, 2}`
          have hlt1 : val2P (.D (.fin 0) a) < ΩN 1 := indexD0_lt_omegaN_one a
          have hkv_cases : kv = 1 ∨ kv = 2 := by omega
          rcases hkv_cases with rfl | rfl
          · -- `D_0 a < D_1 b`
            have hge : ΩN 1 ≤ val2P (.D (.fin 1) b) := by
              simp only [val2P]
              split_ifs
              · exact (psiN_spec 2 1 _).1.le.trans (le_self_add.trans (right_le_opow _ one_lt_omega0))
              · exact le_self_add.trans (right_le_opow _ one_lt_omega0)
            exact hlt1.trans_le hge
          · -- `D_0 a < D_2 b`
            have hge : ΩN 2 ≤ val2P (.D (.fin 2) b) := by
              simp only [val2P]
              exact le_self_add.trans (right_le_opow _ one_lt_omega0)
            exact (hlt1.trans hO12).trans_le hge
        · -- `ku = 1`, `kv = 2`
          have hkv2 : kv = 2 := by omega
          subst hkv2
          have hlt2 : val2P (.D (.fin 1) a) < ΩN 2 :=
            (val2_bounds_both.1 (.D (.fin 1) a) hx hx_top).2 ((OrdIdx.fin_lt_fin 1 2).2 (by omega))
          have hge : ΩN 2 ≤ val2P (.D (.fin 2) b) := by
            simp only [val2P]
            exact le_self_add.trans (right_le_opow _ one_lt_omega0)
          exact hlt2.trans_le hge
      · -- `u = v`, `TLT a b`
        injection heq with heq_k
        subst heq_k
        have hku_cases : ku = 0 ∨ ku = 1 ∨ ku = 2 := by omega
        rcases hku_cases with rfl | rfl | rfl
        · -- `D_0 a < D_0 b`
          rw [val2P_D0_eq hx hx_sub.2, val2P_D0_eq hy hy_sub.2]
          exact index_lt_iff.mpr ((TLT_cons_cons _ _ _ _).2
            (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hab⟩))))
        · -- `D_1 a < D_1 b`
          have hab_wt : tWt a + tWt b < n := by simp [pWt] at hwt; omega
          simp only [val2P]
          by_cases hda : hasD2 a = true <;> by_cases hdb : hasD2 b = true
          · -- Both have `D_2`-prefix
            simp only [hda, hdb, ↓reduceIte]
            apply (isNormal_opow one_lt_omega0).strictMono
            let hi₁ := (splitD2 a).1; let lo₁ := (splitD2 a).2
            let hi₂ := (splitD2 b).1; let lo₂ := (splitD2 b).2
            have ha_eq : hi₁ ++ lo₁ = a := splitD2_append a
            have hb_eq : hi₂ ++ lo₂ = b := splitD2_append b
            have hhi1_d2 : AllD2 hi₁ := splitD2_allD2 a
            have hhi2_d2 : AllD2 hi₂ := splitD2_allD2 b
            have hhi1_ne : hi₁ ≠ [] := (hasD2_eq_true_iff a).mp hda
            have hhi2_ne : hi₂ ≠ [] := (hasD2_eq_true_iff b).mp hdb
            have hhi1_ot : IsOT hi₁ := isOT_prefix (ha_eq ▸ hx.1)
            have hlo1_ot : IsOT lo₁ := isOT_suffix (ha_eq ▸ hx.1)
            have hhi2_ot : IsOT hi₂ := isOT_prefix (hb_eq ▸ hy.1)
            have hlo2_ot : IsOT lo₂ := isOT_suffix (hb_eq ▸ hy.1)
            have hhi1_top : Term.TopSubscriptsLt (.fin 3) hi₁ := (topSubscriptsLt_append.mp (ha_eq ▸ hx_top.2)).1
            have hlo1_top : Term.TopSubscriptsLt (.fin 3) lo₁ := (topSubscriptsLt_append.mp (ha_eq ▸ hx_top.2)).2
            have hhi2_top : Term.TopSubscriptsLt (.fin 3) hi₂ := (topSubscriptsLt_append.mp (hb_eq ▸ hy_top.2)).1
            have hlo2_top : Term.TopSubscriptsLt (.fin 3) lo₂ := (topSubscriptsLt_append.mp (hb_eq ▸ hy_top.2)).2
            have hhi1_sub : Term.SubscriptsLt (.fin 4) hi₁ := (subscriptsLt_append.mp (ha_eq ▸ hx_sub.2)).1
            have hlo1_sub : Term.SubscriptsLt (.fin 4) lo₁ := (subscriptsLt_append.mp (ha_eq ▸ hx_sub.2)).2
            have hhi2_sub : Term.SubscriptsLt (.fin 4) hi₂ := (subscriptsLt_append.mp (hb_eq ▸ hy_sub.2)).1
            have hlo2_sub : Term.SubscriptsLt (.fin 4) lo₂ := (subscriptsLt_append.mp (hb_eq ▸ hy_sub.2)).2
            have hlo1_ord : Term.ord lo₁ < .fin 2 := splitD2_lo_ord_lt hx_top.2
            have hlo2_ord : Term.ord lo₂ < .fin 2 := splitD2_lo_ord_lt hy_top.2
            rw [val2Hi_splitD2 a, val2Lo_splitD2 a, val2Hi_splitD2 b, val2Lo_splitD2 b]
            change psiN 2 1 (val2Hi hi₁ - 1) + val2 lo₁ < psiN 2 1 (val2Hi hi₂ - 1) + val2 lo₂
            rcases TLT_trichotomy hi₁ hi₂ with hlt_hi | heq_hi | hgt_hi
            · -- `hi₁ < hi₂`: show `psiN 2 1 (val2Hi hi₁ - 1) + val2 lo₁ < psiN 2 1 (val2Hi hi₂ - 1)`
              have ha_lt_hi2 : TLT a hi₂ := ha_eq ▸ allD2_lt_iff_append_lo hhi1_d2 hhi2_d2 hlo1_ord hlt_hi
              have hhi_wt : tWt hi₁ + tWt hi₂ < n := by
                have h1w : tWt hi₁ ≤ tWt a := by rw [← ha_eq, tWt_append]; omega
                have h2w : tWt hi₂ ≤ tWt b := by rw [← hb_eq, tWt_append]; omega
                omega
              have hv_lt : val2Hi hi₁ < val2Hi hi₂ :=
                (ih (tWt hi₁ + tWt hi₂) hhi_wt).2.2.1 hi₁ hi₂ le_rfl hhi1_d2 hhi2_d2
                  hhi1_ot hhi2_ot hhi1_top hhi2_top hhi1_sub hhi2_sub hlt_hi
              have hsub_lt : val2Hi hi₁ - 1 < val2Hi hi₂ - 1 :=
                sub_one_lt_sub_one (val2Hi_ge_one hhi1_d2 hhi1_ne) (val2Hi_ge_one hhi2_d2 hhi2_ne) hv_lt
              have hG1_hi1 : ∀ c ∈ Term.G (.fin 1) hi₁, IsOTP (.D (.fin 1) c) →
                  Term.TopSubscriptsLt (.fin 3) c → Term.SubscriptsLt (.fin 4) c →
                  val2P (.D (.fin 1) c) < psiN 2 1 (val2Hi hi₂ - 1) := by
                intro c hc hc_otp hc_top hc_sub
                have hc_a : c ∈ Term.G (.fin 1) a := by
                  rw [← ha_eq, Term.G_append]; exact List.mem_append_left _ hc
                have hc_lt_hi2 : TLT c hi₂ := TLT_trans (hx.2 c hc_a) ha_lt_hi2
                have hc_wt : tWt c + tWt hi₂ < n := by
                  have h1w : tWt c < tWt a := tWt_lt_of_mem_G1_both.2 a c hc_a
                  have h2w : tWt hi₂ ≤ tWt b := by rw [← hb_eq, tWt_append]; omega
                  omega
                exact (ih (tWt c + tWt hi₂) hc_wt).2.2.2 c hi₂ le_rfl hhi2_d2 hhi2_ne
                  hc_otp hhi2_ot hc_top hhi2_top hc_sub hhi2_sub hc_lt_hi2
              have hpsi_lt : psiN 2 1 (val2Hi hi₁ - 1) < psiN 2 1 (val2Hi hi₂ - 1) :=
                psiN_lt_of_hull hsub_lt
                  (val2Hi_sub_one_mem_genHull_of_D1_lt (psiN_spec 2 1 _).1 hhi1_d2 hhi1_ot
                    hhi1_top hhi1_sub hG1_hi1)
              have hlo1_wt : tWt lo₁ + tWt hi₂ < n := by
                have h1w : tWt lo₁ ≤ tWt a := by rw [← ha_eq, tWt_append]; omega
                have h2w : tWt hi₂ ≤ tWt b := by rw [← hb_eq, tWt_append]; omega
                omega
              have hlo1_lt : val2 lo₁ < psiN 2 1 (val2Hi hi₂ - 1) :=
                hlo_lt_psi lo₁ hi₂ hlo1_wt hhi2_d2 hhi2_ne hlo1_ot hhi2_ot
                  hlo1_top hhi2_top hlo1_sub hhi2_sub hlo1_ord fun c hc =>
                    TLT_trans (hx.2 c (by rw [← ha_eq, Term.G_append]; exact List.mem_append_right _ hc)) ha_lt_hi2
              exact (plus (psiN_E 2 1 _) hpsi_lt hlo1_lt).trans_le le_self_add
            · -- `hi₁ = hi₂`: `lo₁ < lo₂`
              rw [heq_hi]
              have hlo_lt : TLT lo₁ lo₂ := by
                have hab' : TLT (hi₂ ++ lo₁) (hi₂ ++ lo₂) := by
                  rw [← heq_hi, ha_eq]; rw [heq_hi, hb_eq]; exact hab
                rcases TLT_trichotomy lo₁ lo₂ with hlt | heq_lo | hgt
                · exact hlt
                · rw [heq_lo] at hab'; exact False.elim (TLT_irrefl _ hab')
                · exact False.elim (TLT_irrefl _ (TLT_trans hab' (TLT_append_cancel hgt)))
              have hlo_wt : tWt lo₁ + tWt lo₂ < n := by
                have h1w : tWt lo₁ ≤ tWt a := by rw [← ha_eq, tWt_append]; omega
                have h2w : tWt lo₂ ≤ tWt b := by rw [← hb_eq, tWt_append]; omega
                omega
              have hv_lo : val2 lo₁ < val2 lo₂ :=
                (ih (tWt lo₁ + tWt lo₂) hlo_wt).2.1 lo₁ lo₂ le_rfl hlo1_ot hlo2_ot
                  hlo1_top hlo2_top hlo1_sub hlo2_sub hlo_lt
              exact add_lt_add_right hv_lo _
            · -- `hi₂ < hi₁`: impossible since `a < b`
              have hb_lt_hi1 : TLT b hi₁ := hb_eq ▸ allD2_lt_iff_append_lo hhi2_d2 hhi1_d2 hlo2_ord hgt_hi
              have hb_lt_a : TLT b a := tlt_of_tlt_of_tle hb_lt_hi1 (ha_eq ▸ tle_append_left hi₁ lo₁)
              exact False.elim (TLT_irrefl a (TLT_trans hab hb_lt_a))
          · -- `hasD2 a = true`, `hasD2 b = false`: impossible since `a < b`
            have hnil_b : (splitD2 b).1 = [] := (hasD2_eq_false_iff b).mp (by simpa using hdb)
            have hb_lo : (splitD2 b).2 = b := by
              have h := splitD2_append b; rw [hnil_b, List.nil_append] at h; exact h
            have hb_ord : Term.ord b < .fin 2 := hb_lo ▸ splitD2_lo_ord_lt hy_top.2
            have ha_ord : Term.ord a = .fin 2 := by
              cases a with
              | nil => simp [hasD2] at hda
              | cons z zs =>
                cases z with
                | D w c =>
                  cases w with
                  | omega => simp [hasD2] at hda
                  | fin j =>
                    cases j with
                    | zero => simp [hasD2] at hda
                    | succ m =>
                      cases m with
                      | zero => simp [hasD2] at hda
                      | succ r =>
                        cases r with
                        | zero => rfl
                        | succ _ => simp [hasD2] at hda
            have hb_lt_a : TLT b a := TLT_of_ord_lt (ha_ord ▸ hb_ord)
            exact False.elim (TLT_irrefl a (TLT_trans hab hb_lt_a))
          · -- `hasD2 a = false`, `hasD2 b = true`
            simp only [hda, hdb, ↓reduceIte]
            apply (isNormal_opow one_lt_omega0).strictMono
            let hi₂ := (splitD2 b).1; let lo₂ := (splitD2 b).2
            have hb_eq : hi₂ ++ lo₂ = b := splitD2_append b
            have hhi2_d2 : AllD2 hi₂ := splitD2_allD2 b
            have hhi2_ne : hi₂ ≠ [] := (hasD2_eq_true_iff b).mp hdb
            have hhi2_ot : IsOT hi₂ := isOT_prefix (hb_eq ▸ hy.1)
            have hhi2_top : Term.TopSubscriptsLt (.fin 3) hi₂ := (topSubscriptsLt_append.mp (hb_eq ▸ hy_top.2)).1
            have hhi2_sub : Term.SubscriptsLt (.fin 4) hi₂ := (subscriptsLt_append.mp (hb_eq ▸ hy_sub.2)).1
            have hnil_a : (splitD2 a).1 = [] := (hasD2_eq_false_iff a).mp (by simpa using hda)
            have ha_lo : (splitD2 a).2 = a := by
              have h := splitD2_append a; rw [hnil_a, List.nil_append] at h; exact h
            have ha_ord : Term.ord a < .fin 2 := ha_lo ▸ splitD2_lo_ord_lt hx_top.2
            have ha_lt_hi2 : TLT a hi₂ := by
              have hhi2_ord : Term.ord hi₂ = .fin 2 := by
                generalize h_eq : hi₂ = l at hhi2_ne hhi2_d2
                cases l with
                | nil => exact False.elim (hhi2_ne rfl)
                | cons z zs =>
                  cases z with
                  | D w c =>
                    cases w with
                    | omega => cases hhi2_d2
                    | fin j =>
                      cases j with
                      | zero => cases hhi2_d2
                      | succ m =>
                        cases m with
                        | zero => cases hhi2_d2
                        | succ r =>
                          cases r with
                          | zero => rfl
                          | succ _ => cases hhi2_d2
              exact TLT_of_ord_lt (hhi2_ord ▸ ha_ord)
            have ha_wt : tWt a + tWt hi₂ < n := by
              have h2w : tWt hi₂ ≤ tWt b := by rw [← hb_eq, tWt_append]; omega
              omega
            rw [val2Hi_splitD2 b]
            have ha_lt_psi : val2 a < psiN 2 1 (val2Hi hi₂ - 1) :=
              hlo_lt_psi a hi₂ ha_wt hhi2_d2 hhi2_ne hx.1 hhi2_ot hx_top.2 hhi2_top
                hx_sub.2 hhi2_sub ha_ord fun c hc => TLT_trans (hx.2 c hc) ha_lt_hi2
            exact (plus (psiN_E 2 1 _) (psiN_spec 2 1 _).1 ha_lt_psi).trans_le le_self_add
          · -- Both `hasD2 = false`
            simp only [hda, hdb]
            apply (isNormal_opow one_lt_omega0).strictMono
            exact add_lt_add_right
              ((ih (tWt a + tWt b) hab_wt).2.1 a b le_rfl hx.1 hy.1 hx_top.2 hy_top.2 hx_sub.2 hy_sub.2 hab) _
        · -- `D_2 a < D_2 b`
          have hab_wt : tWt a + tWt b < n := by simp [pWt] at hwt; omega
          simp only [val2P]
          apply (isNormal_opow one_lt_omega0).strictMono
          exact add_lt_add_right
            ((ih (tWt a + tWt b) hab_wt).2.1 a b le_rfl hx.1 hy.1 hx_top.2 hy_top.2 hx_sub.2 hy_sub.2 hab) _
    -- Clause 2: `val2 s < val2 t` for `tWt s + tWt t ≤ n`
    have h2 : ∀ s t : Term, tWt s + tWt t ≤ n → IsOT s → IsOT t →
        Term.TopSubscriptsLt (.fin 3) s → Term.TopSubscriptsLt (.fin 3) t →
        Term.SubscriptsLt (.fin 4) s → Term.SubscriptsLt (.fin 4) t →
        TLT s t → val2 s < val2 t := by
      intro s t hwt hs ht hs_top ht_top hs_sub ht_sub hst
      cases s with
      | nil =>
        cases t with
        | nil => exact False.elim (not_TLT_nil [] hst)
        | cons y ys =>
          exact lt_of_lt_of_le (val2P_pos ht.1 ht_top.1 ht_sub.1) le_self_add
      | cons x xs =>
        cases t with
        | nil => exact False.elim (not_TLT_nil _ hst)
        | cons y ys =>
          rw [TLT_cons_cons] at hst
          rcases hst with hxy | ⟨rfl, hxs_ys⟩
          · -- `PLT x y`
            have hxy_wt : pWt x + pWt y ≤ n := by simp [tWt] at hwt; omega
            have hvx : val2P x < val2P y := h1 x y hxy_wt hs.1 ht.1 hs_top.1 ht_top.1 hs_sub.1 ht_sub.1 hxy
            have hvxs : val2 xs < val2P y := by
              have hpr := val2P_isPrincipal_add ht.1 ht_top.1 ht_sub.1
              have hpos := val2P_pos ht.1 ht_top.1 ht_sub.1
              have hsub_le : ∀ zs : Term, IsOT zs → Term.TopSubscriptsLt (.fin 3) zs →
                  Term.SubscriptsLt (.fin 4) zs → (∀ z ∈ zs, PLE z x) →
                  tWt zs + pWt y ≤ n → val2 zs < val2P y := by
                intro zs hzs hzs_top hzs_sub hzs_le hzs_wt
                induction zs with
                | nil => exact hpos
                | cons w ws ihw =>
                  have hw_lt : PLT w y := by
                    rcases hzs_le w List.mem_cons_self with hwx | rfl
                    · exact PLT_trans hwx hxy
                    · exact hxy
                  have hw_wt : pWt w + pWt y ≤ n := by simp [tWt] at hzs_wt; omega
                  have hvw : val2P w < val2P y :=
                    h1 w y hw_wt hzs.1 ht.1 hzs_top.1 ht_top.1 hzs_sub.1 ht_sub.1 hw_lt
                  have hvws : val2 ws < val2P y :=
                    ihw hzs.2.1 hzs_top.2 hzs_sub.2
                      (fun z hz => hzs_le z (List.mem_cons_of_mem _ hz))
                      (by simp [tWt] at hzs_wt; omega)
                  exact hpr hvw hvws
              exact hsub_le xs hs.2.1 hs_top.2 hs_sub.2 hs.2.2 (by simp [tWt] at hwt; omega)
            have hpr := val2P_isPrincipal_add ht.1 ht_top.1 ht_sub.1
            exact (hpr hvx hvxs).trans_le le_self_add
          · -- `x = y`, `TLT xs ys`
            have hxs_wt : tWt xs + tWt ys < n := by simp [tWt] at hwt; omega
            exact add_lt_add_right
              ((ih (tWt xs + tWt ys) hxs_wt).2.1 xs ys le_rfl hs.2.1 ht.2.1 hs_top.2 ht_top.2 hs_sub.2 ht_sub.2 hxs_ys) _
    -- Clause 3: `val2Hi hi₁ < val2Hi hi₂` for `tWt hi₁ + tWt hi₂ ≤ n`
    have h3 : ∀ hi₁ hi₂ : Term, tWt hi₁ + tWt hi₂ ≤ n → AllD2 hi₁ → AllD2 hi₂ →
        IsOT hi₁ → IsOT hi₂ →
        Term.TopSubscriptsLt (.fin 3) hi₁ → Term.TopSubscriptsLt (.fin 3) hi₂ →
        Term.SubscriptsLt (.fin 4) hi₁ → Term.SubscriptsLt (.fin 4) hi₂ →
        TLT hi₁ hi₂ → val2Hi hi₁ < val2Hi hi₂ := by
      intro hi₁ hi₂ hwt h1d h2d hot1 hot2 htop1 htop2 hsub1 hsub2 hlt
      cases hi₁ with
      | nil =>
        cases hi₂ with
        | nil => exact False.elim (not_TLT_nil [] hlt)
        | cons y ys =>
          exact lt_of_lt_of_le zero_lt_one (val2Hi_ge_one h2d (List.cons_ne_nil _ _))
      | cons x xs =>
        cases hi₂ with
        | nil => exact False.elim (not_TLT_nil _ hlt)
        | cons y ys =>
          cases x with | D u a =>
          cases u with | omega => cases h1d | fin ku =>
          cases ku with | zero => cases h1d | succ mu =>
          cases mu with | zero => cases h1d | succ ru =>
          cases ru with | succ _ => cases h1d | zero =>
          cases y with | D v b =>
          cases v with | omega => cases h2d | fin kv =>
          cases kv with | zero => cases h2d | succ mv =>
          cases mv with | zero => cases h2d | succ rv =>
          cases rv with | succ _ => cases h2d | zero =>
          rw [TLT_cons_cons] at hlt
          rcases hlt with hxy | ⟨heq, hxs_ys⟩
          · -- `PLT (D_2 a) (D_2 b)`, so `TLT a b`
            rw [PLT_iff] at hxy
            have hab : TLT a b := (hxy.resolve_left (OrdIdx.lt_irrefl _)).2
            have hab_wt : tWt a + tWt b < n := by simp [tWt, pWt] at hwt; omega
            have hva : val2 a < val2 b :=
              (ih (tWt a + tWt b) hab_wt).2.1 a b le_rfl hot1.1.1 hot2.1.1 htop1.1.2 htop2.1.2 hsub1.1.2 hsub2.1.2 hab
            have hwa : ω ^ val2 a < ω ^ val2 b := (isNormal_opow one_lt_omega0).strictMono hva
            have hpr := isPrincipal_add_omega0_opow (val2 b)
            have hvxs : val2Hi xs < ω ^ val2 b := by
              have hsub_le : ∀ zs : Term, AllD2 zs → IsOT zs → Term.TopSubscriptsLt (.fin 3) zs →
                  Term.SubscriptsLt (.fin 4) zs → (∀ z ∈ zs, PLE z (.D (.fin 2) a)) →
                  tWt zs + tWt b < n → val2Hi zs < ω ^ val2 b := by
                intro zs hzd hzs hzs_top hzs_sub hzs_le hzs_wt
                induction zs with
                | nil => exact opow_pos _ omega0_pos
                | cons w ws ihw =>
                  cases w with | D u' c =>
                  cases u' with | omega => cases hzd | fin k' =>
                  cases k' with | zero => cases hzd | succ m' =>
                  cases m' with | zero => cases hzd | succ r' =>
                  cases r' with | succ _ => cases hzd | zero =>
                  have hcb : TLT c b := by
                    have hwc : PLT (.D (.fin 2) c) (.D (.fin 2) b) := by
                      rcases hzs_le (.D (.fin 2) c) List.mem_cons_self with hlt' | heq'
                      · exact PLT_trans hlt' ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hab⟩))
                      · rw [heq']; exact (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hab⟩)
                    rw [PLT_iff] at hwc
                    exact (hwc.resolve_left (OrdIdx.lt_irrefl _)).2
                  have hc_wt : tWt c + tWt b < n := by simp [tWt, pWt] at hzs_wt; omega
                  have hvc : val2 c < val2 b :=
                    (ih (tWt c + tWt b) hc_wt).2.1 c b le_rfl hzs.1.1 hot2.1.1 hzs_top.1.2 htop2.1.2 hzs_sub.1.2 hsub2.1.2 hcb
                  have hwc_lt : ω ^ val2 c < ω ^ val2 b := (isNormal_opow one_lt_omega0).strictMono hvc
                  have hvws : val2Hi ws < ω ^ val2 b :=
                    ihw hzd hzs.2.1 hzs_top.2 hzs_sub.2
                      (fun z hz => hzs_le z (List.mem_cons_of_mem _ hz))
                      (by simp [tWt] at hzs_wt; omega)
                  exact hpr hwc_lt hvws
              exact hsub_le xs h1d hot1.2.1 htop1.2 hsub1.2 hot1.2.2 (by simp [tWt, pWt] at hwt; omega)
            change ω ^ val2 a + val2Hi xs < ω ^ val2 b + val2Hi ys
            exact (hpr hwa hvxs).trans_le le_self_add
          · -- `a = b`, `TLT xs ys`
            injection heq with _ hab_eq
            subst hab_eq
            have hxs_wt : tWt xs + tWt ys < n := by simp [tWt] at hwt; omega
            change ω ^ val2 a + val2Hi xs < ω ^ val2 a + val2Hi ys
            exact add_lt_add_right
              ((ih (tWt xs + tWt ys) hxs_wt).2.2.1 xs ys le_rfl h1d h2d hot1.2.1 hot2.2.1
                htop1.2 htop2.2 hsub1.2 hsub2.2 hxs_ys) _
    -- Clause 4: `val2P (.D (.fin 1) b) < psiN 2 1 (val2Hi hi - 1)` for `tWt b + tWt hi ≤ n`
    have h4 : ∀ b hi : Term, tWt b + tWt hi ≤ n → AllD2 hi → hi ≠ [] →
        IsOTP (.D (.fin 1) b) → IsOT hi →
        Term.TopSubscriptsLt (.fin 3) b → Term.TopSubscriptsLt (.fin 3) hi →
        Term.SubscriptsLt (.fin 4) b → Term.SubscriptsLt (.fin 4) hi →
        TLT b hi → val2P (.D (.fin 1) b) < psiN 2 1 (val2Hi hi - 1) := by
      intro b hi hwt hhi_d2 hhi_ne hb_otp hhi_ot hb_top hhi_top hb_sub hhi_sub hb_lt_hi
      have hEpsi : E (psiN 2 1 (val2Hi hi - 1)) := psiN_E 2 1 _
      have hO1_psi : ΩN 1 < psiN 2 1 (val2Hi hi - 1) := (psiN_spec 2 1 _).1
      simp only [val2P]
      by_cases hdb : hasD2 b = true
      · simp only [hdb, ↓reduceIte]
        apply pow hEpsi
        let hi_b := (splitD2 b).1; let lo_b := (splitD2 b).2
        have hb_eq : hi_b ++ lo_b = b := splitD2_append b
        have hhib_d2 : AllD2 hi_b := splitD2_allD2 b
        have hhib_ne : hi_b ≠ [] := (hasD2_eq_true_iff b).mp hdb
        have hhib_ot : IsOT hi_b := isOT_prefix (hb_eq ▸ hb_otp.1)
        have hlob_ot : IsOT lo_b := isOT_suffix (hb_eq ▸ hb_otp.1)
        have hhib_top : Term.TopSubscriptsLt (.fin 3) hi_b := (topSubscriptsLt_append.mp (hb_eq ▸ hb_top)).1
        have hlob_top : Term.TopSubscriptsLt (.fin 3) lo_b := (topSubscriptsLt_append.mp (hb_eq ▸ hb_top)).2
        have hhib_sub : Term.SubscriptsLt (.fin 4) hi_b := (subscriptsLt_append.mp (hb_eq ▸ hb_sub)).1
        have hlob_sub : Term.SubscriptsLt (.fin 4) lo_b := (subscriptsLt_append.mp (hb_eq ▸ hb_sub)).2
        have hlob_ord : Term.ord lo_b < .fin 2 := splitD2_lo_ord_lt hb_top
        have hhib_lt_hi : TLT hi_b hi :=
          allD2_lt_of_append_lo_lt (hb_eq ▸ hb_lt_hi)
        have hhib_wt : tWt hi_b + tWt hi ≤ n := by
          have : tWt hi_b ≤ tWt b := by rw [← hb_eq, tWt_append]; omega
          omega
        have hv_lt : val2Hi hi_b < val2Hi hi :=
          h3 hi_b hi hhib_wt hhib_d2 hhi_d2 hhib_ot hhi_ot hhib_top hhi_top hhib_sub hhi_sub hhib_lt_hi
        have hsub_lt : val2Hi hi_b - 1 < val2Hi hi - 1 :=
          sub_one_lt_sub_one (val2Hi_ge_one hhib_d2 hhib_ne) (val2Hi_ge_one hhi_d2 hhi_ne) hv_lt
        have hG1_hib : ∀ c ∈ Term.G (.fin 1) hi_b, IsOTP (.D (.fin 1) c) →
            Term.TopSubscriptsLt (.fin 3) c → Term.SubscriptsLt (.fin 4) c →
            val2P (.D (.fin 1) c) < psiN 2 1 (val2Hi hi - 1) := by
          intro c hc hc_otp hc_top hc_sub
          have hc_b : c ∈ Term.G (.fin 1) b := by
            rw [← hb_eq, Term.G_append]; exact List.mem_append_left _ hc
          have hc_lt_hi : TLT c hi := TLT_trans (hb_otp.2 c hc_b) hb_lt_hi
          have hc_wt : tWt c + tWt hi < n := by
            have : tWt c < tWt b := tWt_lt_of_mem_G1_both.2 b c hc_b
            omega
          exact (ih (tWt c + tWt hi) hc_wt).2.2.2 c hi le_rfl hhi_d2 hhi_ne
            hc_otp hhi_ot hc_top hhi_top hc_sub hhi_sub hc_lt_hi
        have hpsi_lt : psiN 2 1 (val2Hi hi_b - 1) < psiN 2 1 (val2Hi hi - 1) :=
          psiN_lt_of_hull hsub_lt
            (val2Hi_sub_one_mem_genHull_of_D1_lt hO1_psi hhib_d2 hhib_ot hhib_top hhib_sub hG1_hib)
        have hlob_wt : tWt lo_b + tWt hi < n := by
          have hne_wt : 0 < tWt hi_b := by
            cases h_eq : hi_b with
            | nil => exact False.elim (hhib_ne h_eq)
            | cons _ _ => simp [tWt]
          have : tWt hi_b + tWt lo_b = tWt b := by rw [← tWt_append, hb_eq]
          omega
        have hlob_lt : val2 lo_b < psiN 2 1 (val2Hi hi - 1) :=
          hlo_lt_psi lo_b hi hlob_wt hhi_d2 hhi_ne hlob_ot hhi_ot hlob_top hhi_top
            hlob_sub hhi_sub hlob_ord fun c hc =>
              TLT_trans (hb_otp.2 c (by rw [← hb_eq, Term.G_append]; exact List.mem_append_right _ hc)) hb_lt_hi
        rw [val2Hi_splitD2 b, val2Lo_splitD2 b]
        exact plus hEpsi hpsi_lt hlob_lt
      · simp only [hdb]
        apply pow hEpsi
        have hnil_b : (splitD2 b).1 = [] := (hasD2_eq_false_iff b).mp (by simpa using hdb)
        have hb_lo : (splitD2 b).2 = b := by
          have h := splitD2_append b; rw [hnil_b, List.nil_append] at h; exact h
        have hb_ord : Term.ord b < .fin 2 := hb_lo ▸ splitD2_lo_ord_lt hb_top
        have hb_val_lt : val2 b < psiN 2 1 (val2Hi hi - 1) := by
          have haux : ∀ zs : Term, tWt zs + tWt hi ≤ n → IsOT zs →
              Term.TopSubscriptsLt (.fin 3) zs → Term.SubscriptsLt (.fin 4) zs →
              Term.ord zs < .fin 2 → (∀ c ∈ Term.G (.fin 1) zs, TLT c hi) →
              val2 zs < psiN 2 1 (val2Hi hi - 1) := by
            intro zs hzs_wt hzs_ot hzs_top hzs_sub hzs_ord hzs_G
            induction zs with
            | nil => exact ep hEpsi
            | cons z zs' ihz =>
              have hz_lt : val2P z < psiN 2 1 (val2Hi hi - 1) := by
                cases z with | D u c =>
                cases u with
                | omega => exact False.elim (OrdIdx.not_omega_lt _ hzs_top.1.1)
                | fin k =>
                  cases k with
                  | zero =>
                    exact (indexD0_lt_omegaN_one c).trans hO1_psi
                  | succ m =>
                    cases m with
                    | zero =>
                      have hc_mem : c ∈ Term.G (.fin 1) (.D (.fin 1) c :: zs') := by
                        rw [Term.G]; apply List.mem_append_left; simp [PTerm.G, OrdIdx.lt_irrefl]
                      have hc_wt : tWt c + tWt hi < n := by
                        simp [tWt, pWt] at hzs_wt; omega
                      exact (ih (tWt c + tWt hi) hc_wt).2.2.2 c hi le_rfl hhi_d2 hhi_ne
                        hzs_ot.1 hhi_ot hzs_top.1.2 hhi_top hzs_sub.1.2 hhi_sub (hzs_G c hc_mem)
                    | succ r =>
                      have hlt := (OrdIdx.fin_lt_fin (r + 2) 2).1 hzs_ord; omega
              have hzs'_ord : Term.ord zs' < .fin 2 := by
                cases zs' with
                | nil => exact (OrdIdx.fin_lt_fin 0 2).2 (by omega)
                | cons w ws =>
                  have hw_le := ord_le_of_PLE (hzs_ot.2.2 w List.mem_cons_self)
                  change w.ord < .fin 2
                  rcases hw_le with h1 | h2
                  · exact OrdIdx.lt_trans h1 hzs_ord
                  · rw [h2]; exact hzs_ord
              have hzs'_lt := ihz (by simp [tWt] at hzs_wt; omega) hzs_ot.2.1 hzs_top.2 hzs_sub.2 hzs'_ord
                fun c hc => hzs_G c (by rw [Term.G]; exact List.mem_append_right _ hc)
              exact plus hEpsi hz_lt hzs'_lt
          exact haux b hwt hb_otp.1 hb_top hb_sub hb_ord fun c hc => TLT_trans (hb_otp.2 c hc) hb_lt_hi
        exact plus hEpsi hO1_psi hb_val_lt
    exact ⟨h1, h2, h3, h4⟩

theorem val2P_strictMono {x y : PTerm} (hx : IsOTP x) (hy : IsOTP y)
    (hx_top : PTerm.TopSubscriptsLt (.fin 3) x) (hy_top : PTerm.TopSubscriptsLt (.fin 3) y)
    (hx_sub : PTerm.SubscriptsLt (.fin 4) x) (hy_sub : PTerm.SubscriptsLt (.fin 4) y)
    (hxy : PLT x y) : val2P x < val2P y :=
  (val2_strictMono_aux (pWt x + pWt y)).1 x y le_rfl hx hy hx_top hy_top hx_sub hy_sub hxy

theorem val2_strictMono {s t : Term} (hs : IsOT s) (ht : IsOT t)
    (hs_top : Term.TopSubscriptsLt (.fin 3) s) (ht_top : Term.TopSubscriptsLt (.fin 3) t)
    (hs_sub : Term.SubscriptsLt (.fin 4) s) (ht_sub : Term.SubscriptsLt (.fin 4) t)
    (hst : TLT s t) : val2 s < val2 t :=
  (val2_strictMono_aux (tWt s + tWt t)).2.1 s t le_rfl hs ht hs_top ht_top hs_sub ht_sub hst

theorem val2_strictMono_iff {s t : Term} (hs : IsOT s) (ht : IsOT t)
    (hs_top : Term.TopSubscriptsLt (.fin 3) s) (ht_top : Term.TopSubscriptsLt (.fin 3) t)
    (hs_sub : Term.SubscriptsLt (.fin 4) s) (ht_sub : Term.SubscriptsLt (.fin 4) t) :
    TLT s t ↔ val2 s < val2 t := by
  constructor
  · exact val2_strictMono hs ht hs_top ht_top hs_sub ht_sub
  · intro hlt
    rcases TLT_trichotomy s t with h | rfl | h
    · exact h
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (lt_asymm hlt (val2_strictMono ht hs ht_top hs_top ht_sub hs_sub h))

end Val2


/-! ### Section 4: Surjectivity of `val2` onto `GenHull [ΩN 2] (fsN 2 0) a ∩ Iio (capN 2)` -/

section Val2Surj

theorem psiN_mono (N k : ℕ) : Monotone (psiN N k) := by
  intro γ₁ γ₂ hle
  have hs := psiN_spec N k γ₂
  exact genPsi_le hs.1 (hs.2.2.down hle)

theorem add_eq_right_of_isPrincipal {a b : O}
    (hb : Ordinal.IsPrincipal (· + ·) b) (hab : a < b) : a + b = b := by
  have hsub : b - a = b := by
    apply le_antisymm (Ordinal.sub_le_self b a) (le_of_not_gt fun hlt => ?_)
    have hlt' : a + (b - a) < b := hb hab hlt
    rw [Ordinal.add_sub_cancel_of_le hab.le] at hlt'
    exact lt_irrefl b hlt'
  calc a + b = a + (b - a) := by rw [hsub]
    _ = b := Ordinal.add_sub_cancel_of_le hab.le

theorem lt_add_of_pos_right' (a : O) {b : O} (hb : 0 < b) : a < a + b := by
  simpa using add_lt_add_right hb a

theorem lt_opow_omega2_add {x : O} (hx : x < capN 2) : x < ω ^ (ΩN 2 + x) := by
  by_cases hle : x ≤ ΩN 2
  · by_cases hx0 : x = 0
    · rw [hx0]; exact opow_pos _ omega0_pos
    · have hpos : (0 : O) < x := pos_iff_ne_zero.mpr hx0
      have hlt : ΩN 2 < ΩN 2 + x := lt_add_of_pos_right' _ hpos
      calc x ≤ ΩN 2 := hle
        _ = ω ^ ΩN 2 := (omegaN_succ_E 1).symm
        _ < ω ^ (ΩN 2 + x) := (isNormal_opow one_lt_omega0).strictMono hlt
  · have hgt : ΩN 2 < x := not_le.mp hle
    have hnotE : ¬ E x := by
      intro hEx
      obtain ⟨α, hα⟩ := (Ordinal.mem_range_deriv (isNormal_opow one_lt_omega0)).mpr hEx
      rw [← Ordinal.epsilon_eq_deriv] at hα
      have hE2 : ε_ (ΩN 2) = ΩN 2 := by
        simpa [omegaN_two] using epsilon_omegaN_succ 1
      have hmono := (Ordinal.isNormal_deriv (fun x : O => ω ^ x)).strictMono
      have hlt1 : ΩN 2 < α := by
        refine hmono.lt_iff_lt.mp ?_
        rw [← Ordinal.epsilon_eq_deriv, ← Ordinal.epsilon_eq_deriv, hE2, hα]; exact hgt
      have hlt2 : α < ΩN 2 + 1 := by
        refine hmono.lt_iff_lt.mp ?_
        rw [← Ordinal.epsilon_eq_deriv, ← Ordinal.epsilon_eq_deriv, hα]
        simpa [capN, baseN] using hx
      exact (Order.add_one_le_of_lt hlt1).not_gt hlt2
    have hlt_pow : x < ω ^ x := lt_of_le_of_ne (right_le_opow _ one_lt_omega0) (fun h => hnotE h.symm)
    exact hlt_pow.trans_le ((isNormal_opow one_lt_omega0).monotone le_add_self)

/-- Representability of an ordinal `α` by an `IsOT` term with `TopSubscriptsLt (.fin 3)` and
`AllD0Lt B`. -/
def Rep (B : Term) (α : O) : Prop :=
  ∃ t : Term, IsOT t ∧ Term.TopSubscriptsLt (.fin 3) t ∧ AllD0Lt B t ∧ val2 t = α

theorem rep_zero (B : Term) : Rep B 0 :=
  ⟨[], trivial, trivial, trivial, rfl⟩

theorem rep_omega2 (B : Term) : Rep B (ΩN 2) := by
  refine ⟨[.D (.fin 2) []], ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨trivial, fun _ h => by simp [Term.G] at h⟩, trivial, fun _ h => by simp at h⟩
  · exact ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), trivial⟩, trivial⟩
  · exact ⟨trivial, trivial⟩
  · simp [val2, val2P, omegaN_succ_E 1]

/-- Any `α < index [D_0 B]` is representable by a `D_0`-only term with `AllD0Lt B`. -/
theorem rep_of_lt_D0 {B : Term} (hB_ot : IsOT [.D (.fin 0) B])
    (hB_lt : TLT [.D (.fin 0) B] omegaCut)
    {α : O} (hα : α < index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩) :
    Rep B α := by
  obtain ⟨c, hc_lt, hc_eq⟩ := index_surj hα
  have hc_ord : Term.ord c.val = .fin 0 := by
    have hlt' : TLT c.val [.D (.fin 0) B] := hc_lt
    cases hcv : c.val with
    | nil => rfl
    | cons x xs =>
      rw [hcv, TLT_cons_cons] at hlt'
      rcases hlt' with hp | ⟨rfl, _⟩
      · cases x with | D u d =>
        rw [PLT_iff] at hp
        rcases hp with hu | ⟨hu, _⟩
        · cases u with | omega => cases hu | fin k => simp at hu
        · exact hu
      · rfl
  have hc_top : Term.TopSubscriptsLt (.fin 3) c.val := topSubscriptsLt_of_ord_zero c.2.1 hc_ord
  have hc_all : AllD0Lt B c.val := by
    apply allD0Lt_of_G0
    -- Every element of `c.val` is `.D (.fin 0) d` with `TLT d B` (since `c.val < [D_0 B]`),
    -- and every `e ∈ Term.G (.fin 0) d` has `TLT e d < B` by `IsOTP (.D (.fin 0) d)`.
    have haux : ∀ l : Term, IsOT l → TLT l [.D (.fin 0) B] → ∀ e ∈ Term.G (.fin 0) l, TLT e B := by
      intro l hl hlt
      induction l with
      | nil => intro _ he; cases he
      | cons x xs ih =>
        intro e he
        rw [Term.G, List.mem_append] at he
        have hx_lt : PLT x (.D (.fin 0) B) := by
          rw [TLT_cons_cons] at hlt
          rcases hlt with hp | ⟨rfl, hnil⟩
          · exact hp
          · exact False.elim (not_TLT_nil _ hnil)
        rcases he with hex | hexs
        · cases x with | D u d =>
          rw [PLT_iff] at hx_lt
          have hu0 : u = .fin 0 := by
            rcases hx_lt with hu | ⟨hu, _⟩
            · cases u with | omega => cases hu | fin k => simp at hu
            · exact hu
          subst hu0
          have hd_lt : TLT d B := (hx_lt.resolve_left (OrdIdx.lt_irrefl _)).2
          have hGx : PTerm.G (.fin 0) (.D (.fin 0) d) = d :: Term.G (.fin 0) d := by
            simp [PTerm.G, OrdIdx.lt_irrefl]
          rw [hGx, List.mem_cons] at hex
          rcases hex with rfl | hed
          · exact hd_lt
          · exact TLT_trans (hl.1.2 e hed) hd_lt
        · have hxs_lt : TLT xs [.D (.fin 0) B] := by
            cases xs with
            | nil => exact TLT_nil_cons _ _
            | cons y ys =>
              have hy_lt : PLT y (.D (.fin 0) B) := by
                rcases hl.2.2 y List.mem_cons_self with hlt' | rfl
                · exact PLT_trans hlt' hx_lt
                · exact hx_lt
              exact (TLT_cons_cons _ _ _ _).2 (Or.inl hy_lt)
          exact ih hl.2.1 hxs_lt e hexs
    exact haux c.val c.2.1 hc_lt
  have hc_val : val2 c.val = index c := by
    have haux : ∀ (l : Term) (hl : IsOT l) (hll : TLT l omegaCut),
        Term.ord l = .fin 0 → val2 l = index ⟨l, hl, hll⟩ := by
      intro l
      induction l with
      | nil => intro _ _ _; exact index_zeroCut.symm
      | cons x xs ih =>
        intro hl hll hord
        cases x with | D u d =>
        have hu0 : u = .fin 0 := hord
        subst hu0
        rw [index_cons hl hll]
        have hx1 : IsOT [.D (.fin 0) d] ∧ TLT [.D (.fin 0) d] omegaCut :=
          cut_singleton_of_cons hl hll
        have hxs_cut : IsOT xs ∧ TLT xs omegaCut := cut_tail_of_cons hl hll
        have hxs_ord : Term.ord xs = .fin 0 := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hle := ord_le_of_PLE (hl.2.2 y List.mem_cons_self)
            cases y with | D v e =>
            cases v with
            | omega =>
              rcases hle with h1 | h2
              · simp [PTerm.ord] at h1
              · simp [PTerm.ord] at h2
            | fin k =>
              rcases hle with h1 | h2
              · simp [PTerm.ord] at h1
              · exact h2
        have hval_hd : val2P (.D (.fin 0) d) = index ⟨[.D (.fin 0) d], hx1.1, hx1.2⟩ := by
          simp only [val2P, indexD0, dif_pos hx1]
        change val2P (.D (.fin 0) d) + val2 xs = _
        rw [hval_hd, ih hxs_cut.1 hxs_cut.2 hxs_ord]
    exact haux c.val c.2.1 c.2.2 hc_ord
  exact ⟨c.val, c.2.1, hc_top, hc_all, hc_val.trans hc_eq⟩

theorem val2_termAdd {s t : Term} (hs : IsOT s) (ht : IsOT t)
    (hs_top : Term.TopSubscriptsLt (.fin 3) s) (ht_top : Term.TopSubscriptsLt (.fin 3) t)
    (hs_sub : Term.SubscriptsLt (.fin 4) s) (ht_sub : Term.SubscriptsLt (.fin 4) t) :
    IsOT (termAdd s t) ∧ Term.TopSubscriptsLt (.fin 3) (termAdd s t) ∧
    (∀ B, AllD0Lt B s → AllD0Lt B t → AllD0Lt B (termAdd s t)) ∧
    val2 (termAdd s t) = val2 s + val2 t := by
  cases t with
  | nil =>
    refine ⟨hs, hs_top, fun _ h1 _ => h1, by simp [termAdd, val2]⟩
  | cons y ys =>
    obtain ⟨rem, hs_eq, hq_ge, hrem_lt⟩ := dropLt_spec y s hs
    have hq_ot : IsOT (dropLt y s) := isOT_prefix (hs_eq ▸ hs)
    have hrem_ot : IsOT rem := isOT_suffix (hs_eq ▸ hs)
    have hq_top : Term.TopSubscriptsLt (.fin 3) (dropLt y s) := (topSubscriptsLt_append.mp (hs_eq ▸ hs_top)).1
    have hrem_top : Term.TopSubscriptsLt (.fin 3) rem := (topSubscriptsLt_append.mp (hs_eq ▸ hs_top)).2
    have hq_sub : Term.SubscriptsLt (.fin 4) (dropLt y s) := (subscriptsLt_append.mp (hs_eq ▸ hs_sub)).1
    have hrem_sub : Term.SubscriptsLt (.fin 4) rem := (subscriptsLt_append.mp (hs_eq ▸ hs_sub)).2
    have hot : IsOT (dropLt y s ++ (y :: ys)) := by
      apply isOT_append hq_ot ht
      intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hbys
      · exact hq_ge a ha
      · exact PLE_trans (ht.2.2 b hbys) (hq_ge a ha)
    have htop : Term.TopSubscriptsLt (.fin 3) (dropLt y s ++ (y :: ys)) :=
      topSubscriptsLt_append.mpr ⟨hq_top, ht_top⟩
    have hall : ∀ B, AllD0Lt B s → AllD0Lt B (y :: ys) → AllD0Lt B (dropLt y s ++ (y :: ys)) :=
      fun B h1 h2 => allD0Lt_append.mpr ⟨(allD0Lt_append.mp (hs_eq ▸ h1)).1, h2⟩
    have hrem_val_lt : val2 rem < val2P y := by
      have hpr := val2P_isPrincipal_add ht.1 ht_top.1 ht_sub.1
      have hpos := val2P_pos ht.1 ht_top.1 ht_sub.1
      have haux : ∀ l : Term, IsOT l → Term.TopSubscriptsLt (.fin 3) l →
          Term.SubscriptsLt (.fin 4) l → (∀ z ∈ l, PLT z y) → val2 l < val2P y := by
        intro l
        induction l with
        | nil => intro _ _ _ _; exact hpos
        | cons z zs ihz =>
          intro hl hl_top hl_sub hlt
          have hz_lt : val2P z < val2P y :=
            val2P_strictMono hl.1 ht.1 hl_top.1 ht_top.1 hl_sub.1 ht_sub.1 (hlt z List.mem_cons_self)
          have hzs_lt : val2 zs < val2P y :=
            ihz hl.2.1 hl_top.2 hl_sub.2 fun w hw => hlt w (List.mem_cons_of_mem _ hw)
          exact hpr hz_lt hzs_lt
      exact haux rem hrem_ot hrem_top hrem_sub hrem_lt
    have habsorb : val2 rem + val2P y = val2P y :=
      add_eq_right_of_isPrincipal (val2P_isPrincipal_add ht.1 ht_top.1 ht_sub.1) hrem_val_lt
    have hval : val2 (dropLt y s ++ (y :: ys)) = val2 s + val2 (y :: ys) := by
      calc val2 (dropLt y s ++ (y :: ys))
          = val2 (dropLt y s) + (val2P y + val2 ys) := by rw [val2_append]; rfl
        _ = val2 (dropLt y s) + ((val2 rem + val2P y) + val2 ys) := by rw [habsorb]
        _ = (val2 (dropLt y s) + val2 rem) + (val2P y + val2 ys) := by simp only [add_assoc]
        _ = val2 s + val2 (y :: ys) := by rw [← val2_append, ← hs_eq]; rfl
    exact ⟨hot, htop, hall, hval⟩

theorem rep_add {B : Term} (hB_le : TLE B [.D (.fin 4) []]) {α β : O}
    (hα : Rep B α) (hβ : Rep B β) : Rep B (α + β) := by
  obtain ⟨s, hs_ot, hs_top, hs_all, rfl⟩ := hα
  obtain ⟨t, ht_ot, ht_top, ht_all, rfl⟩ := hβ
  have hs_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 s hs_ot hs_top hs_all
  have ht_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 t ht_ot ht_top ht_all
  obtain ⟨hot, htop, hall, hval⟩ := val2_termAdd hs_ot ht_ot hs_top ht_top hs_sub ht_sub
  exact ⟨termAdd s t, hot, htop, hall B hs_all ht_all, hval⟩

/-- If `val2 t < ΩN 1` and `AllD0Lt B t` with `E (index [D_0 B])`, then `val2 t < index [D_0 B]`. -/
theorem val2_lt_D0_of_lt_omega1 {B : Term} (hB_ot : IsOT [.D (.fin 0) B])
    (hB_lt : TLT [.D (.fin 0) B] omegaCut)
    (hB_E : E (index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩))
    (hB_le : TLE B [.D (.fin 4) []])
    {t : Term} (ht : IsOT t) (ht_top : Term.TopSubscriptsLt (.fin 3) t)
    (ht_all : AllD0Lt B t) (hlt : val2 t < ΩN 1) :
    val2 t < index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩ := by
  have ht_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 t ht ht_top ht_all
  induction t with
  | nil => exact ep hB_E
  | cons x xs ih =>
    have hx_lt1 : val2P x < ΩN 1 := lt_of_le_of_lt le_self_add hlt
    have hx_lt_a : val2P x < index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩ := by
      cases x with | D u d =>
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ ht_top.1.1)
      | fin k =>
        cases k with
        | zero =>
          rw [val2P_D0_eq ht.1 ht_sub.1.2]
          exact index_lt_iff.mpr ((TLT_cons_cons _ _ _ _).2
            (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, ht_all.1.1⟩))))
        | succ m =>
          cases m with
          | zero =>
            have hge : ΩN 1 ≤ val2P (.D (.fin 1) d) := by
              simp only [val2P]; split_ifs
              · exact (psiN_spec 2 1 _).1.le.trans (le_self_add.trans (right_le_opow _ one_lt_omega0))
              · exact le_self_add.trans (right_le_opow _ one_lt_omega0)
            exact False.elim (hx_lt1.not_ge hge)
          | succ r =>
            cases r with
            | zero =>
              have hge : ΩN 1 ≤ val2P (.D (.fin 2) d) := by
                have hO12 : ΩN 1 ≤ ΩN 2 := (omegaN_strictMono (by omega)).le
                simp only [val2P]
                exact hO12.trans (le_self_add.trans (right_le_opow _ one_lt_omega0))
              exact False.elim (hx_lt1.not_ge hge)
            | succ r' =>
              have hlt' := (OrdIdx.fin_lt_fin (r' + 3) 3).1 ht_top.1.1; omega
    have hxs_lt1 : val2 xs < ΩN 1 := lt_of_le_of_lt le_add_self hlt
    have hxs_lt_a := ih ht.2.1 ht_top.2 ht_all.2 hxs_lt1 ht_sub.2
    exact plus hB_E hx_lt_a hxs_lt_a

/-- Closure of `Rep B` under `ω ^ ·`. -/
theorem rep_exp {B : Term} (hB_ot : IsOT [.D (.fin 0) B])
    (hB_lt : TLT [.D (.fin 0) B] omegaCut)
    (hB_E : E (index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩))
    (hB_le : TLE B [.D (.fin 4) []])
    {α : O} (hα : Rep B α) : Rep B (ω ^ α) := by
  obtain ⟨t, ht_ot, ht_top, ht_all, rfl⟩ := hα
  have ht_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 t ht_ot ht_top ht_all
  have hlt_cap : val2 t < capN 2 := (val2_bounds_both.2 t ht_ot ht_top).1
  by_cases h1 : val2 t < ΩN 1
  · -- Case 1: `val2 t < ΩN 1`, hence `val2 t < index [D_0 B]`, hence `ω ^ (val2 t) < index [D_0 B]`.
    have hlt_a := val2_lt_D0_of_lt_omega1 hB_ot hB_lt hB_E hB_le ht_ot ht_top ht_all h1
    exact rep_of_lt_D0 hB_ot hB_lt (pow hB_E hlt_a)
  · have hge1 : ΩN 1 ≤ val2 t := not_lt.mp h1
    by_cases h2 : val2 t < ΩN 2
    · -- Case 2: `ΩN 1 ≤ val2 t < ΩN 2`, so `t` starts with `D_1 a₀` and has `Term.ord t < .fin 2`.
      cases t with
      | nil => exact False.elim ((omegaN_pos 1).not_ge hge1)
      | cons x xs =>
        have hx_ne_D2 : ∀ d, x ≠ .D (.fin 2) d := by
          intro d hxeq
          subst hxeq
          have hge2 : ΩN 2 ≤ val2 (.D (.fin 2) d :: xs) := by
            change ΩN 2 ≤ ω ^ (ΩN 2 + val2 d) + val2 xs
            exact (le_self_add.trans (right_le_opow _ one_lt_omega0)).trans le_self_add
          exact h2.not_ge hge2
        have hx_eq_D1 : ∃ a₀, x = .D (.fin 1) a₀ := by
          cases x with | D u d =>
          cases u with
          | omega => exact False.elim (OrdIdx.not_omega_lt _ ht_top.1.1)
          | fin k =>
            cases k with
            | zero =>
              -- If head is `D_0`, then `Term.ord = .fin 0`, so every element is `D_0`, so `val2 < ΩN 1`!
              have hlt1 : val2 (.D (.fin 0) d :: xs) < ΩN 1 := by
                have haux : ∀ l : Term, IsOT l → Term.ord l = .fin 0 → val2 l < ΩN 1 := by
                  intro l
                  induction l with
                  | nil => intro _ _; exact omegaN_pos 1
                  | cons y ys ihy =>
                    intro hl hord
                    cases y with | D v e =>
                    have hv0 : v = .fin 0 := hord; subst hv0
                    have hys_ord : Term.ord ys = .fin 0 := by
                      cases ys with
                      | nil => rfl
                      | cons z zs =>
                        have hle := ord_le_of_PLE (hl.2.2 z List.mem_cons_self)
                        cases z with | D w f =>
                        cases w with
                        | omega =>
                          rcases hle with h1' | h2'
                          · simp [PTerm.ord] at h1'
                          · simp [PTerm.ord] at h2'
                        | fin j =>
                          rcases hle with h1' | h2'
                          · simp [PTerm.ord] at h1'
                          · exact h2'
                    exact omegaN_succ_add (indexD0_lt_omegaN_one e) (ihy hl.2.1 hys_ord)
                exact haux (.D (.fin 0) d :: xs) ht_ot rfl
              exact False.elim (hlt1.not_ge hge1)
            | succ m =>
              cases m with
              | zero => exact ⟨d, rfl⟩
              | succ r =>
                cases r with
                | zero => exact False.elim (hx_ne_D2 d rfl)
                | succ r' => have hlt' := (OrdIdx.fin_lt_fin (r' + 3) 3).1 ht_top.1.1; omega
        obtain ⟨a₀, rfl⟩ := hx_eq_D1
        by_cases hda : hasD2 a₀ = true
        · -- Subcase 2b: `hasD2 a₀ = true`
          let hi := (splitD2 a₀).1; let lo₀ := (splitD2 a₀).2
          have ha0_eq : hi ++ lo₀ = a₀ := splitD2_append a₀
          have hhi_d2 : AllD2 hi := splitD2_allD2 a₀
          have hhi_ne : hi ≠ [] := (hasD2_eq_true_iff a₀).mp hda
          have hhi_ot : IsOT hi := isOT_prefix (ha0_eq ▸ ht_ot.1.1)
          have hlo0_ot : IsOT lo₀ := isOT_suffix (ha0_eq ▸ ht_ot.1.1)
          have hhi_top : Term.TopSubscriptsLt (.fin 3) hi := (topSubscriptsLt_append.mp (ha0_eq ▸ ht_top.1.2)).1
          have hhi_all : AllD0Lt B hi := (allD0Lt_append.mp (ha0_eq ▸ ht_all.1)).1
          have hhi_sub : Term.SubscriptsLt (.fin 4) hi := (subscriptsLt_append.mp (ha0_eq ▸ ht_sub.1.2)).1
          have hlo0_sub : Term.SubscriptsLt (.fin 4) lo₀ := (subscriptsLt_append.mp (ha0_eq ▸ ht_sub.1.2)).2
          have hlo0_top : Term.TopSubscriptsLt (.fin 3) lo₀ := (topSubscriptsLt_append.mp (ha0_eq ▸ ht_top.1.2)).2
          have hxs_le_D1 : ∀ y ∈ xs, PLE y (.D (.fin 1) a₀) := ht_ot.2.2
          have hall_lt_D2 : ∀ l : Term, (∀ y ∈ l, PLE y (.D (.fin 1) a₀)) →
              ∀ x ∈ hi, ∀ y ∈ l, PLE y x := by
            intro l hl x hx y hy
            have hx_ord : x.ord = .fin 2 := by
              have haux : ∀ m : Term, AllD2 m → ∀ z ∈ m, z.ord = .fin 2 := by
                intro m hm
                induction m with
                | nil => intro z hz; simp at hz
                | cons w ws ihw =>
                  intro z hz
                  cases w with | D u c =>
                  cases u with | omega => cases hm | fin k =>
                  cases k with | zero => cases hm | succ m' =>
                  cases m' with | zero => cases hm | succ r' =>
                  cases r' with | succ _ => cases hm | zero =>
                  rcases List.mem_cons.mp hz with rfl | hzs
                  · rfl
                  · exact ihw hm z hzs
              exact haux hi hhi_d2 x hx
            have hy_le := ord_le_of_PLE (hl y hy)
            have hy_lt : y.ord < .fin 2 := by
              rcases hy_le with h1' | h2'
              · exact OrdIdx.lt_trans h1' ((OrdIdx.fin_lt_fin 1 2).2 (by omega))
              · rw [h2']; exact (OrdIdx.fin_lt_fin 1 2).2 (by omega)
            left; cases y with | D v b => cases x with | D u c =>
            rw [PLT_iff]; left
            have hu2 : u = .fin 2 := hx_ord
            rw [hu2]; exact hy_lt
          have hsplit_append : ∀ l : Term, (∀ y ∈ l, PLE y (.D (.fin 1) a₀)) →
              hasD2 (hi ++ l) = true ∧ val2Hi (hi ++ l) = val2Hi hi ∧ val2Lo (hi ++ l) = val2 l := by
            intro l hl
            have h1' : hasD2 (hi ++ l) = true := by
              generalize h_eq : hi = m at hhi_ne hhi_d2
              cases m with
              | nil => exact False.elim (hhi_ne rfl)
              | cons w ws =>
                cases w with | D u c =>
                cases u with | omega => cases hhi_d2 | fin k =>
                cases k with | zero => cases hhi_d2 | succ m' =>
                cases m' with | zero => cases hhi_d2 | succ r' =>
                cases r' with | succ _ => cases hhi_d2 | zero => rfl
            have h2' : val2Hi (hi ++ l) = val2Hi hi := by
              rw [val2Hi_append hhi_d2]
              have hl_hi : val2Hi l = 0 := by
                cases l with
                | nil => rfl
                | cons y ys =>
                  have hy_le := ord_le_of_PLE (hl y List.mem_cons_self)
                  cases y with | D v b =>
                  cases v with
                  | omega =>
                    rcases hy_le with h1'' | h2''
                    · simp [PTerm.ord] at h1''
                    · simp [PTerm.ord] at h2''
                  | fin k =>
                    cases k with
                    | zero => rfl
                    | succ m' =>
                      cases m' with
                      | zero => rfl
                      | succ r' =>
                        rcases hy_le with h1'' | h2''
                        · have := (OrdIdx.fin_lt_fin (r' + 2) 1).1 h1''; omega
                        · injection h2'' with h2'''; omega
              rw [hl_hi, add_zero]
            have h3' : val2Lo (hi ++ l) = val2 l := by
              have haux : ∀ m : Term, AllD2 m → val2Lo (m ++ l) = val2Lo l := by
                intro m hm
                induction m with
                | nil => rfl
                | cons w ws ihw =>
                  cases w with | D u c =>
                  cases u with | omega => cases hm | fin k =>
                  cases k with | zero => cases hm | succ m' =>
                  cases m' with | zero => cases hm | succ r' =>
                  cases r' with | succ _ => cases hm | zero =>
                  exact ihw hm
              rw [haux hi hhi_d2]
              cases l with
              | nil => rfl
              | cons y ys =>
                have hy_le := ord_le_of_PLE (hl y List.mem_cons_self)
                cases y with | D v b =>
                cases v with
                | omega =>
                  rcases hy_le with h1'' | h2''
                  · simp [PTerm.ord] at h1''
                  · simp [PTerm.ord] at h2''
                | fin k =>
                  cases k with
                  | zero => rfl
                  | succ m' =>
                    cases m' with
                    | zero => rfl
                    | succ r' =>
                      rcases hy_le with h1'' | h2''
                      · have := (OrdIdx.fin_lt_fin (r' + 2) 1).1 h1''; omega
                      · injection h2'' with h2'''; omega
            exact ⟨h1', h2', h3'⟩
          -- Helper: for any `c ∈ Term.G (.fin 1) l` where `∀ y ∈ l, PLE y (D_1 a₀)`, `TLE c a₀`.
          have hG1_le_a0 : ∀ l : Term, IsOT l → (∀ y ∈ l, PLE y (.D (.fin 1) a₀)) →
              ∀ c ∈ Term.G (.fin 1) l, TLE c a₀ := by
            intro l hl hle
            induction l with
            | nil => intro _ hc; cases hc
            | cons y ys ihy =>
              intro c hc
              rw [Term.G, List.mem_append] at hc
              rcases hc with hcy | hcys
              · have hy_le := hle y List.mem_cons_self
                cases y with | D v b =>
                cases v with
                | omega =>
                  have := ord_le_of_PLE hy_le
                  rcases this with h1'' | h2''
                  · simp [PTerm.ord] at h1''
                  · simp [PTerm.ord] at h2''
                | fin k =>
                  cases k with
                  | zero =>
                    have h01 : OrdIdx.fin 0 < .fin 1 := (OrdIdx.fin_lt_fin 0 1).2 (by omega)
                    simp [PTerm.G, h01] at hcy
                  | succ m' =>
                    cases m' with
                    | zero =>
                      have hb_le : TLE b a₀ := by
                        rcases hy_le with hlt' | heq'
                        · rw [PLT_iff] at hlt'
                          exact Or.inl ((hlt'.resolve_left (OrdIdx.lt_irrefl _)).2)
                        · injection heq' with _ hbeq; exact Or.inr hbeq
                      simp only [PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at hcy
                      rcases hcy with rfl | hcb
                      · exact hb_le
                      · exact TLE_trans (Or.inl (hl.1.2 c hcb)) hb_le
                    | succ r' =>
                      have := ord_le_of_PLE hy_le
                      rcases this with h1'' | h2''
                      · have := (OrdIdx.fin_lt_fin (r' + 2) 1).1 h1''; omega
                      · injection h2'' with h2'''; omega
              · exact ihy hl.2.1 (fun z hz => hle z (List.mem_cons_of_mem _ hz)) c hcys
          by_cases hlo0 : lo₀ = []
          · -- Sub-subcase 2b(i): `lo₀ = []`, so `a₀ = hi` and `u = hi ++ xs`!
            have ha0_hi : a₀ = hi := by rw [← ha0_eq, hlo0, List.append_nil]
            let u := hi ++ xs
            have hu_ot : IsOT u := isOT_append hhi_ot ht_ot.2.1 (hall_lt_D2 xs hxs_le_D1)
            have hu_top : Term.TopSubscriptsLt (.fin 3) u := topSubscriptsLt_append.mpr ⟨hhi_top, ht_top.2⟩
            have hu_all : AllD0Lt B u := allD0Lt_append.mpr ⟨hhi_all, ht_all.2⟩
            have hu_otp : IsOTP (.D (.fin 1) u) := by
              refine ⟨hu_ot, fun c hc => ?_⟩
              rw [Term.G_append, List.mem_append] at hc
              rcases hc with hchi | hcxs
              · have hc_lt_hi : TLT c hi := ha0_hi ▸ ht_ot.1.2 c (ha0_hi.symm ▸ hchi)
                exact tlt_of_tlt_of_tle hc_lt_hi (tle_append_left hi xs)
              · have hc_le_hi : TLE c hi := ha0_hi ▸ hG1_le_a0 xs ht_ot.2.1 hxs_le_D1 c hcxs
                have hxs_ne : xs ≠ [] := by
                  intro hnil; rw [hnil] at hcxs; cases hcxs
                exact tlt_of_tle_of_tlt hc_le_hi (TLT_append_left hxs_ne)
            obtain ⟨hu_hd, hu_hi, hu_lo⟩ := hsplit_append xs hxs_le_D1
            have hval_u : val2 [.D (.fin 1) u] = ω ^ val2 (.D (.fin 1) a₀ :: xs) := by
              dsimp only [u]
              simp only [val2, add_zero, val2P, hu_hd, ↓reduceIte, hu_hi, hu_lo, hda]
              rw [val2Hi_splitD2 a₀, val2Lo_splitD2 a₀]
              change ω ^ (psiN 2 1 (val2Hi hi - 1) + val2 xs) =
                ω ^ (ω ^ (psiN 2 1 (val2Hi hi - 1) + val2 lo₀) + val2 xs)
              rw [hlo0]; simp only [val2, add_zero, psiN_E 2 1 _]
            exact ⟨[.D (.fin 1) u], ⟨hu_otp, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 1 3).2 (by omega), hu_top⟩, trivial⟩, ⟨hu_all, trivial⟩, hval_u⟩
          · -- Sub-subcase 2b(ii): `lo₀ ≠ []`, so `u = hi ++ (.D (.fin 1) a₀ :: xs)`!
            let t' := PTerm.D (.fin 1) a₀ :: xs
            have ht'_le_D1 : ∀ y ∈ t', PLE y (.D (.fin 1) a₀) := by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hys
              · exact Or.inr rfl
              · exact hxs_le_D1 y hys
            let u := hi ++ t'
            have hu_ot : IsOT u := isOT_append hhi_ot ht_ot (hall_lt_D2 t' ht'_le_D1)
            have hu_top : Term.TopSubscriptsLt (.fin 3) u := topSubscriptsLt_append.mpr ⟨hhi_top, ht_top⟩
            have hu_all : AllD0Lt B u := allD0Lt_append.mpr ⟨hhi_all, ht_all⟩
            have hlo0_lt_t' : TLT lo₀ t' := by
              cases hlo_eq : lo₀ with
              | nil => exact False.elim (hlo0 hlo_eq)
              | cons z zs =>
                rw [TLT_cons_cons]; left
                have hz_ord : z.ord < .fin 2 := by
                  have h := splitD2_lo_ord_lt ht_top.1.2
                  change Term.ord lo₀ < .fin 2 at h
                  rw [hlo_eq] at h; exact h
                cases z with | D v b =>
                cases v with
                | omega => exact False.elim (OrdIdx.not_omega_lt _ hz_ord)
                | fin k =>
                  cases k with
                  | zero => rw [PLT_iff]; left; exact (OrdIdx.fin_lt_fin 0 1).2 (by omega)
                  | succ m' =>
                    cases m' with
                    | zero =>
                      have hb_mem : b ∈ Term.G (.fin 1) a₀ := by
                        rw [← ha0_eq, Term.G_append]; apply List.mem_append_right
                        rw [hlo_eq, Term.G]; apply List.mem_append_left
                        simp [PTerm.G, OrdIdx.lt_irrefl]
                      rw [PLT_iff]; right; exact ⟨rfl, ht_ot.1.2 b hb_mem⟩
                    | succ r' => have := (OrdIdx.fin_lt_fin (r' + 2) 2).1 hz_ord; omega
            have ha0_lt_u : TLT a₀ u := by
              rw [← ha0_eq]; exact TLT_append_cancel hlo0_lt_t'
            have hu_otp : IsOTP (.D (.fin 1) u) := by
              refine ⟨hu_ot, fun c hc => ?_⟩
              rw [Term.G_append, List.mem_append] at hc
              rcases hc with hchi | hct'
              · have hc_a0 : c ∈ Term.G (.fin 1) a₀ := by
                  rw [← ha0_eq, Term.G_append]; exact List.mem_append_left _ hchi
                exact TLT_trans (ht_ot.1.2 c hc_a0) ha0_lt_u
              · exact tlt_of_tle_of_tlt (hG1_le_a0 t' ht_ot ht'_le_D1 c hct') ha0_lt_u
            obtain ⟨hu_hd, hu_hi, hu_lo⟩ := hsplit_append t' ht'_le_D1
            have hpsi_lt_hd : psiN 2 1 (val2Hi hi - 1) < val2P (.D (.fin 1) a₀) := by
              simp only [val2P, hda, ↓reduceIte]
              rw [val2Hi_splitD2 a₀, val2Lo_splitD2 a₀]
              have hlo_pos : (0 : O) < val2 lo₀ := val2_pos_of_ne_nil hlo0_ot hlo0_top hlo0_sub hlo0
              calc psiN 2 1 (val2Hi hi - 1)
                  = ω ^ psiN 2 1 (val2Hi hi - 1) := (psiN_E 2 1 _).symm
                _ < ω ^ (psiN 2 1 (val2Hi hi - 1) + val2 lo₀) :=
                    (isNormal_opow one_lt_omega0).strictMono (lt_add_of_pos_right' _ hlo_pos)
            have habsorb : psiN 2 1 (val2Hi hi - 1) + val2 t' = val2 t' := by
              change psiN 2 1 (val2Hi hi - 1) + (val2P (.D (.fin 1) a₀) + val2 xs) =
                val2P (.D (.fin 1) a₀) + val2 xs
              rw [← add_assoc,
                add_eq_right_of_isPrincipal (val2P_isPrincipal_add ht_ot.1 ht_top.1 ht_sub.1) hpsi_lt_hd]
            have hval_u : val2 [.D (.fin 1) u] = ω ^ val2 t' := by
              dsimp only [u]
              simp only [val2, add_zero, val2P, hu_hd, ↓reduceIte, hu_hi, hu_lo]
              rw [habsorb]
            exact ⟨[.D (.fin 1) u], ⟨hu_otp, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 1 3).2 (by omega), hu_top⟩, trivial⟩, ⟨hu_all, trivial⟩, hval_u⟩
        · -- Subcase 2a: `hasD2 a₀ = false`
          have hxs_noD2 : hasD2 xs = false := by
            cases xs with
            | nil => rfl
            | cons y ys =>
              have hy_le := ord_le_of_PLE (ht_ot.2.2 y List.mem_cons_self)
              cases y with | D v b =>
              cases v with
              | omega =>
                rcases hy_le with h1'' | h2''
                · simp [PTerm.ord] at h1''
                · simp [PTerm.ord] at h2''
              | fin k =>
                cases k with
                | zero => rfl
                | succ m' =>
                  cases m' with
                  | zero => rfl
                  | succ r' =>
                    rcases hy_le with h1'' | h2''
                    · have := (OrdIdx.fin_lt_fin (r' + 2) 1).1 h1''; omega
                    · injection h2'' with h2'''; omega
          by_cases ha0_nil : a₀ = []
          · -- `t = D_1 [] :: xs`, so `val2 t = ΩN 1 + val2 xs`; use `u = xs`!
            subst ha0_nil
            have hxs_otp : IsOTP (.D (.fin 1) xs) := by
              refine ⟨ht_ot.2.1, fun c hc => ?_⟩
              -- Every `D_1 b` in `xs` has `PLE (D_1 b) (D_1 [])`, so `b = []`!
              have hc_nil : c = [] := by
                have haux : ∀ l : Term, IsOT l → (∀ y ∈ l, PLE y (.D (.fin 1) [])) →
                    ∀ e ∈ Term.G (.fin 1) l, e = [] := by
                  intro l hl hle
                  induction l with
                  | nil => intro _ he; cases he
                  | cons y ys ihy =>
                    intro e he
                    rw [Term.G, List.mem_append] at he
                    rcases he with hey | heys
                    · have hy_le := hle y List.mem_cons_self
                      cases y with | D v b =>
                      cases v with
                      | omega =>
                        rcases ord_le_of_PLE hy_le with h1'' | h2''
                        · simp [PTerm.ord] at h1''
                        · simp [PTerm.ord] at h2''
                      | fin k =>
                        cases k with
                        | zero =>
                          have h01 : OrdIdx.fin 0 < .fin 1 := (OrdIdx.fin_lt_fin 0 1).2 (by omega)
                          simp [PTerm.G, h01] at hey
                        | succ m' =>
                          cases m' with
                          | zero =>
                            have hb_nil : b = [] := by
                              rcases hy_le with hlt' | heq'
                              · rw [PLT_iff] at hlt'
                                exact False.elim (not_TLT_nil _ (hlt'.resolve_left (OrdIdx.lt_irrefl _)).2)
                              · injection heq'
                            subst hb_nil
                            simp [PTerm.G, OrdIdx.lt_irrefl, Term.G] at hey
                            exact hey
                          | succ r' =>
                            rcases ord_le_of_PLE hy_le with h1'' | h2''
                            · have := (OrdIdx.fin_lt_fin (r' + 2) 1).1 h1''; omega
                            · injection h2'' with h2'''; omega
                    · exact ihy hl.2.1 (fun z hz => hle z (List.mem_cons_of_mem _ hz)) e heys
                exact haux xs ht_ot.2.1 ht_ot.2.2 c hc
              rw [hc_nil]
              cases xs with
              | nil => cases hc
              | cons _ _ => exact TLT_nil_cons _ _
            have hval_xs : val2 [.D (.fin 1) xs] = ω ^ val2 (.D (.fin 1) [] :: xs) := by
              simp only [val2, add_zero, val2P, hxs_noD2, Bool.false_eq_true, ↓reduceIte]
              have h0 : hasD2 [] = false := rfl
              simp only [h0, Bool.false_eq_true, ↓reduceIte, omegaN_succ_E 0]
            exact ⟨[.D (.fin 1) xs], ⟨hxs_otp, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 1 3).2 (by omega), ht_top.2⟩, trivial⟩, ⟨ht_all.2, trivial⟩, hval_xs⟩
          · -- `a₀ ≠ []` and `hasD2 a₀ = false`, so `ΩN 1 < val2P (D_1 a₀)`, use `u = t`!
            let t' := PTerm.D (.fin 1) a₀ :: xs
            have ht'_noD2 : hasD2 t' = false := rfl
            have ha0_lt_t' : TLT a₀ t' := by
              -- `a₀` has `Term.ord a₀ < .fin 2`, and every `D_1 b` in `a₀` has `b < a₀`, so every element of `a₀` is `< D_1 a₀`!
              cases ha0_eq : a₀ with
              | nil => exact False.elim (ha0_nil ha0_eq)
              | cons z zs =>
                rw [TLT_cons_cons]; left
                have hnil_a0 : (splitD2 a₀).1 = [] := (hasD2_eq_false_iff a₀).mp (by simpa using hda)
                have ha0_lo : (splitD2 a₀).2 = a₀ := by
                  have h := splitD2_append a₀; rw [hnil_a0, List.nil_append] at h; exact h
                have hz_ord : z.ord < .fin 2 := by
                  have h := ha0_lo ▸ splitD2_lo_ord_lt ht_top.1.2
                  rw [ha0_eq] at h; exact h
                cases z with | D v b =>
                cases v with
                | omega => exact False.elim (OrdIdx.not_omega_lt _ hz_ord)
                | fin k =>
                  cases k with
                  | zero => rw [PLT_iff]; left; exact (OrdIdx.fin_lt_fin 0 1).2 (by omega)
                  | succ m' =>
                    cases m' with
                    | zero =>
                      have hb_mem : b ∈ Term.G (.fin 1) a₀ := by
                        rw [ha0_eq, Term.G]; apply List.mem_append_left
                        simp [PTerm.G, OrdIdx.lt_irrefl]
                      rw [PLT_iff]; right; exact ⟨rfl, ht_ot.1.2 b hb_mem⟩
                    | succ r' => have := (OrdIdx.fin_lt_fin (r' + 2) 2).1 hz_ord; omega
            have ht'_otp : IsOTP (.D (.fin 1) t') := by
              refine ⟨ht_ot, fun c hc => ?_⟩
              -- Every `c ∈ Term.G (.fin 1) t'` has `TLE c a₀`, hence `TLT c t'`!
              have hc_le_a0 : TLE c a₀ := by
                have haux : ∀ l : Term, IsOT l → (∀ y ∈ l, PLE y (.D (.fin 1) a₀)) →
                    ∀ e ∈ Term.G (.fin 1) l, TLE e a₀ := by
                  intro l hl hle
                  induction l with
                  | nil => intro _ he; cases he
                  | cons y ys ihy =>
                    intro e he
                    rw [Term.G, List.mem_append] at he
                    rcases he with hey | heys
                    · have hy_le := hle y List.mem_cons_self
                      cases y with | D v b =>
                      cases v with
                      | omega =>
                        rcases ord_le_of_PLE hy_le with h1'' | h2''
                        · simp [PTerm.ord] at h1''
                        · simp [PTerm.ord] at h2''
                      | fin k =>
                        cases k with
                        | zero =>
                          have h01 : OrdIdx.fin 0 < .fin 1 := (OrdIdx.fin_lt_fin 0 1).2 (by omega)
                          simp [PTerm.G, h01] at hey
                        | succ m' =>
                          cases m' with
                          | zero =>
                            have hb_le : TLE b a₀ := by
                              rcases hy_le with hlt' | heq'
                              · rw [PLT_iff] at hlt'; exact Or.inl ((hlt'.resolve_left (OrdIdx.lt_irrefl _)).2)
                              · injection heq' with _ hbeq; exact Or.inr hbeq
                            simp only [PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at hey
                            rcases hey with rfl | heb
                            · exact hb_le
                            · exact TLE_trans (Or.inl (hl.1.2 e heb)) hb_le
                          | succ r' =>
                            rcases ord_le_of_PLE hy_le with h1'' | h2''
                            · have := (OrdIdx.fin_lt_fin (r' + 2) 1).1 h1''; omega
                            · injection h2'' with h2'''; omega
                    · exact ihy hl.2.1 (fun z hz => hle z (List.mem_cons_of_mem _ hz)) e heys
                exact haux t' ht_ot (fun y hy => by
                  rcases List.mem_cons.mp hy with rfl | hys
                  · exact Or.inr rfl
                  · exact ht_ot.2.2 y hys) c hc
              exact tlt_of_tle_of_tlt hc_le_a0 ha0_lt_t'
            have hO1_lt_hd : ΩN 1 < val2P (.D (.fin 1) a₀) := by
              simp only [val2P, hda]
              have ha0_pos : (0 : O) < val2 a₀ := val2_pos_of_ne_nil ht_ot.1.1 ht_top.1.2 ht_sub.1.2 ha0_nil
              calc ΩN 1 = ω ^ ΩN 1 := (omegaN_succ_E 0).symm
                _ < ω ^ (ΩN 1 + val2 a₀) :=
                    (isNormal_opow one_lt_omega0).strictMono (lt_add_of_pos_right' _ ha0_pos)
            have habsorb : ΩN 1 + val2 t' = val2 t' := by
              change ΩN 1 + (val2P (.D (.fin 1) a₀) + val2 xs) = val2P (.D (.fin 1) a₀) + val2 xs
              rw [← add_assoc,
                add_eq_right_of_isPrincipal (val2P_isPrincipal_add ht_ot.1 ht_top.1 ht_sub.1) hO1_lt_hd]
            have hval_t' : val2 [.D (.fin 1) t'] = ω ^ val2 t' := by
              simp only [val2, add_zero, val2P, ht'_noD2, Bool.false_eq_true, ↓reduceIte]
              rw [habsorb]
            exact ⟨[.D (.fin 1) t'], ⟨ht'_otp, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 1 3).2 (by omega), ht_top⟩, trivial⟩, ⟨ht_all, trivial⟩, hval_t'⟩
    · -- Case 3: `ΩN 2 ≤ val2 t < capN 2`, so `t` starts with `D_2 a₀`!
      have hge2 : ΩN 2 ≤ val2 t := not_lt.mp h2
      cases t with
      | nil => exact False.elim ((omegaN_pos 2).not_ge hge2)
      | cons x xs =>
        have hx_eq_D2 : ∃ a₀, x = .D (.fin 2) a₀ := by
          cases x with | D u d =>
          cases u with
          | omega => exact False.elim (OrdIdx.not_omega_lt _ ht_top.1.1)
          | fin k =>
            cases k with
            | zero =>
              have hlt2 := (val2_bounds_both.2 (.D (.fin 0) d :: xs) ht_ot ht_top).2.2
                ((OrdIdx.fin_lt_fin 0 2).2 (by omega))
              exact False.elim (hlt2.not_ge hge2)
            | succ m =>
              cases m with
              | zero =>
                have hlt2 := (val2_bounds_both.2 (.D (.fin 1) d :: xs) ht_ot ht_top).2.2
                  ((OrdIdx.fin_lt_fin 1 2).2 (by omega))
                exact False.elim (hlt2.not_ge hge2)
              | succ r =>
                cases r with
                | zero => exact ⟨d, rfl⟩
                | succ r' => have hlt' := (OrdIdx.fin_lt_fin (r' + 3) 3).1 ht_top.1.1; omega
        obtain ⟨a₀, rfl⟩ := hx_eq_D2
        by_cases ha0_nil : a₀ = []
        · -- `t = D_2 [] :: xs`, use `u = xs`!
          subst ha0_nil
          have hxs_otp : IsOTP (.D (.fin 2) xs) := by
            refine ⟨ht_ot.2.1, fun c hc => ?_⟩
            have hc_nil : c = [] := by
              have haux : ∀ l : Term, IsOT l → (∀ y ∈ l, PLE y (.D (.fin 2) [])) →
                  ∀ e ∈ Term.G (.fin 2) l, e = [] := by
                intro l hl hle
                induction l with
                | nil => intro _ he; cases he
                | cons y ys ihy =>
                  intro e he
                  rw [Term.G, List.mem_append] at he
                  rcases he with hey | heys
                  · have hy_le := hle y List.mem_cons_self
                    cases y with | D v b =>
                    cases v with
                    | omega =>
                      rcases ord_le_of_PLE hy_le with h1'' | h2''
                      · simp [PTerm.ord] at h1''
                      · simp [PTerm.ord] at h2''
                    | fin k =>
                      cases k with
                      | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 0 2).2 (by omega)] at hey
                      | succ m' =>
                        cases m' with
                        | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 1 2).2 (by omega)] at hey
                        | succ r' =>
                          cases r' with
                          | zero =>
                            have hb_nil : b = [] := by
                              rcases hy_le with hlt' | heq'
                              · rw [PLT_iff] at hlt'
                                exact False.elim (not_TLT_nil _ (hlt'.resolve_left (OrdIdx.lt_irrefl _)).2)
                              · injection heq'
                            subst hb_nil
                            simp [PTerm.G, OrdIdx.lt_irrefl, Term.G] at hey
                            exact hey
                          | succ r'' =>
                            rcases ord_le_of_PLE hy_le with h1'' | h2''
                            · have := (OrdIdx.fin_lt_fin (r'' + 3) 2).1 h1''; omega
                            · injection h2'' with h2'''; omega
                  · exact ihy hl.2.1 (fun z hz => hle z (List.mem_cons_of_mem _ hz)) e heys
              exact haux xs ht_ot.2.1 ht_ot.2.2 c hc
            rw [hc_nil]
            cases xs with
            | nil => cases hc
            | cons _ _ => exact TLT_nil_cons _ _
          have hval_xs : val2 [.D (.fin 2) xs] = ω ^ val2 (.D (.fin 2) [] :: xs) := by
            simp only [val2, add_zero, val2P, omegaN_succ_E 1]
          exact ⟨[.D (.fin 2) xs], ⟨hxs_otp, trivial, fun _ h => by simp at h⟩,
            ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), ht_top.2⟩, trivial⟩, ⟨ht_all.2, trivial⟩, hval_xs⟩
        · -- `a₀ ≠ []`, use `u = t`!
          let t' := PTerm.D (.fin 2) a₀ :: xs
          have ha0_lt_t' : TLT a₀ t' := by
            have ha0_val_lt : val2 a₀ < val2 t' := by
              have h1' : val2 a₀ < ω ^ (ΩN 2 + val2 a₀) :=
                lt_opow_omega2_add (val2_bounds_both.2 a₀ ht_ot.1.1 ht_top.1.2).1
              exact h1'.trans_le le_self_add
            exact (val2_strictMono_iff ht_ot.1.1 ht_ot ht_top.1.2 ht_top ht_sub.1.2 ht_sub).mpr ha0_val_lt
          have ht'_otp : IsOTP (.D (.fin 2) t') := by
            refine ⟨ht_ot, fun c hc => ?_⟩
            have hc_le_a0 : TLE c a₀ := by
              have haux : ∀ l : Term, IsOT l → (∀ y ∈ l, PLE y (.D (.fin 2) a₀)) →
                  ∀ e ∈ Term.G (.fin 2) l, TLE e a₀ := by
                intro l hl hle
                induction l with
                | nil => intro _ he; cases he
                | cons y ys ihy =>
                  intro e he
                  rw [Term.G, List.mem_append] at he
                  rcases he with hey | heys
                  · have hy_le := hle y List.mem_cons_self
                    cases y with | D v b =>
                    cases v with
                    | omega =>
                      rcases ord_le_of_PLE hy_le with h1'' | h2''
                      · simp [PTerm.ord] at h1''
                      · simp [PTerm.ord] at h2''
                    | fin k =>
                      cases k with
                      | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 0 2).2 (by omega)] at hey
                      | succ m' =>
                        cases m' with
                        | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 1 2).2 (by omega)] at hey
                        | succ r' =>
                          cases r' with
                          | zero =>
                            have hb_le : TLE b a₀ := by
                              rcases hy_le with hlt' | heq'
                              · rw [PLT_iff] at hlt'; exact Or.inl ((hlt'.resolve_left (OrdIdx.lt_irrefl _)).2)
                              · injection heq' with _ hbeq; exact Or.inr hbeq
                            simp only [PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at hey
                            rcases hey with rfl | heb
                            · exact hb_le
                            · exact TLE_trans (Or.inl (hl.1.2 e heb)) hb_le
                          | succ r'' =>
                            rcases ord_le_of_PLE hy_le with h1'' | h2''
                            · have := (OrdIdx.fin_lt_fin (r'' + 3) 2).1 h1''; omega
                            · injection h2'' with h2'''; omega
                  · exact ihy hl.2.1 (fun z hz => hle z (List.mem_cons_of_mem _ hz)) e heys
              exact haux t' ht_ot (fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hys
                · exact Or.inr rfl
                · exact ht_ot.2.2 y hys) c hc
            exact tlt_of_tle_of_tlt hc_le_a0 ha0_lt_t'
          have hO2_lt_hd : ΩN 2 < val2P (.D (.fin 2) a₀) := by
            simp only [val2P]
            have ha0_pos : (0 : O) < val2 a₀ := val2_pos_of_ne_nil ht_ot.1.1 ht_top.1.2 ht_sub.1.2 ha0_nil
            calc ΩN 2 = ω ^ ΩN 2 := (omegaN_succ_E 1).symm
              _ < ω ^ (ΩN 2 + val2 a₀) :=
                  (isNormal_opow one_lt_omega0).strictMono (lt_add_of_pos_right' _ ha0_pos)
          have habsorb : ΩN 2 + val2 t' = val2 t' := by
            change ΩN 2 + (val2P (.D (.fin 2) a₀) + val2 xs) = val2P (.D (.fin 2) a₀) + val2 xs
            rw [← add_assoc,
              add_eq_right_of_isPrincipal (val2P_isPrincipal_add ht_ot.1 ht_top.1 ht_sub.1) hO2_lt_hd]
          have hval_t' : val2 [.D (.fin 2) t'] = ω ^ val2 t' := by
            simp only [val2, add_zero, val2P]
            rw [habsorb]
          exact ⟨[.D (.fin 2) t'], ⟨ht'_otp, trivial, fun _ h => by simp at h⟩,
            ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), ht_top⟩, trivial⟩, ⟨ht_all, trivial⟩, hval_t'⟩

theorem genHull_two_zero_lt_capN2 {a α : O} (ha1 : a < ΩN 1)
    (h : GenHull [ΩN 2] (fsN 2 0) a α) : α < capN 2 := by
  have ha_cap : a < capN 2 :=
    (ha1.trans (omegaN_strictMono (by omega : 1 < 2))).trans (baseN_lt_capN 2)
  induction h with
  | old hlt => exact hlt.trans ha_cap
  | c hc =>
    rw [List.mem_singleton] at hc; subst hc
    exact baseN_lt_capN 2
  | add _ _ ih1 ih2 => exact plus (capN_E 2) ih1 ih2
  | exp _ ih => exact pow (capN_E 2) ih
  | app hf _ _ =>
    rw [fsN_two_zero_eq, List.mem_singleton] at hf; subst hf
    exact (psiN_spec 2 1 _).2.1.trans (baseN_lt_capN 2)

theorem genHull_two_zero_decomp {a α : O} (h : GenHull [ΩN 2] (fsN 2 0) a α) :
    α < a ∨ α = ΩN 2 ∨
    (∃ x y, x < α ∧ y < α ∧ GenHull [ΩN 2] (fsN 2 0) a x ∧ GenHull [ΩN 2] (fsN 2 0) a y ∧ x + y = α) ∨
    (∃ β, β < α ∧ GenHull [ΩN 2] (fsN 2 0) a β ∧ ω ^ β = α) ∨
    (∃ γ, GenHull [ΩN 2] (fsN 2 0) a γ ∧ psiN 2 1 γ = α) := by
  induction h with
  | old hlt => exact Or.inl hlt
  | c hc =>
    rw [List.mem_singleton] at hc; exact Or.inr (Or.inl hc)
  | add hx hy ihx ihy =>
    rename_i x y
    by_cases hy0 : y = 0
    · rw [hy0, add_zero]; exact ihx
    · have hy_pos : (0 : O) < y := pos_iff_ne_zero.mpr hy0
      have hx_lt : x < x + y := lt_add_of_pos_right' x hy_pos
      by_cases hy_lt : y < x + y
      · exact Or.inr (Or.inr (Or.inl ⟨x, y, hx_lt, hy_lt, hx, hy, rfl⟩))
      · have heq : x + y = y := le_antisymm (not_lt.mp hy_lt) le_add_self
        rw [heq]; exact ihy
  | exp hx ihx =>
    rename_i x
    by_cases hlt : x < ω ^ x
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hlt, hx, rfl⟩)))
    · have heq : ω ^ x = x := le_antisymm (not_lt.mp hlt) (right_le_opow x one_lt_omega0)
      rw [heq]; exact ihx
  | app hf hx _ =>
    rw [fsN_two_zero_eq, List.mem_singleton] at hf; subst hf
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hx, rfl⟩)))

mutual
/-- `PTerm.G1Safe α p`: every `D_1` subterm reachable from `p` without descending into `D_0`
has `val2P < α`. -/
def PTerm.G1Safe (α : O) : PTerm → Prop
  | .D (.fin 0) _ => True
  | .D (.fin 1) a => val2P (.D (.fin 1) a) < α
  | .D (.fin 2) a => Term.G1Safe α a
  | .D _ _ => True

def Term.G1Safe (α : O) : Term → Prop
  | [] => True
  | x :: xs => PTerm.G1Safe α x ∧ Term.G1Safe α xs
end

theorem g1Safe_append {α : O} {t₁ t₂ : Term} :
    Term.G1Safe α (t₁ ++ t₂) ↔ Term.G1Safe α t₁ ∧ Term.G1Safe α t₂ := by
  induction t₁ with
  | nil => simp [Term.G1Safe]
  | cons x xs ih => simp [Term.G1Safe, ih, and_assoc]

theorem g1Safe_termAdd {α : O} {t₁ t₂ : Term} (h1 : Term.G1Safe α t₁) (h2 : Term.G1Safe α t₂) :
    Term.G1Safe α (termAdd t₁ t₂) := by
  cases t₂ with
  | nil => simpa [termAdd] using h1
  | cons y ys =>
    simp only [termAdd]
    rw [g1Safe_append]
    refine ⟨?_, h2⟩
    induction t₁ with
    | nil => trivial
    | cons x xs ih =>
      simp only [dropLt]
      split_ifs
      · trivial
      · exact ⟨h1.1, ih h1.2⟩

theorem g1Safe_of_val2_lt {α : O} (hα2 : α < ΩN 2) {t : Term}
    (ht_top : Term.TopSubscriptsLt (.fin 3) t) (hval : val2 t < α) :
    Term.G1Safe α t := by
  induction t with
  | nil => trivial
  | cons x xs ih =>
    have hx_le : val2P x ≤ val2 (x :: xs) := le_self_add
    have hxs_le : val2 xs ≤ val2 (x :: xs) := le_add_self
    refine ⟨?_, ih ht_top.2 (hxs_le.trans_lt hval)⟩
    cases x with | D u a =>
    cases u with
    | omega => trivial
    | fin k =>
      cases k with
      | zero => trivial
      | succ m =>
        cases m with
        | zero => exact hx_le.trans_lt hval
        | succ r =>
          cases r with
          | zero =>
            have hge : ΩN 2 ≤ val2P (.D (.fin 2) a) := by
              simp only [val2P]
              calc ΩN 2 = ω ^ ΩN 2 := (omegaN_succ_E 1).symm
                _ ≤ ω ^ (ΩN 2 + val2 a) := (isNormal_opow one_lt_omega0).monotone le_self_add
            exact False.elim ((hge.trans (hx_le.trans hval.le)).not_gt hα2)
          | succ _ => trivial

theorem allD2_termAdd {t₁ t₂ : Term} (h1 : AllD2 t₁) (h2 : AllD2 t₂) :
    AllD2 (termAdd t₁ t₂) := by
  cases t₂ with
  | nil => simpa [termAdd] using h1
  | cons y ys =>
    simp only [termAdd]
    rw [allD2_append]
    refine ⟨?_, h2⟩
    induction t₁ with
    | nil => trivial
    | cons x xs ih =>
      cases x with | D u a =>
      cases u with
      | omega => cases h1
      | fin k =>
        cases k with
        | zero => cases h1
        | succ m =>
          cases m with
          | zero => cases h1
          | succ r =>
            cases r with
            | succ _ => cases h1
            | zero =>
              simp only [dropLt]
              split_ifs
              · trivial
              · exact ih h1

theorem val2Hi_termAdd {t₁ t₂ : Term}
    (h1_ot : IsOT t₁) (h1_top : Term.TopSubscriptsLt (.fin 3) t₁) (h1_sub : Term.SubscriptsLt (.fin 4) t₁)
    (h1_d2 : AllD2 t₁)
    (h2_ot : IsOT t₂) (h2_top : Term.TopSubscriptsLt (.fin 3) t₂) (h2_sub : Term.SubscriptsLt (.fin 4) t₂)
    (h2_d2 : AllD2 t₂) :
    val2Hi (termAdd t₁ t₂) = val2Hi t₁ + val2Hi t₂ := by
  cases t₂ with
  | nil => simp [termAdd, val2Hi]
  | cons y ys =>
    simp only [termAdd]
    obtain ⟨suf, h1_eq, _, hsuf_lt⟩ := dropLt_spec y t₁ h1_ot
    set pre := dropLt y t₁
    replace h1_eq : pre ++ suf = t₁ := h1_eq.symm
    have hsuf_absorb : val2Hi suf + val2Hi (y :: ys) = val2Hi (y :: ys) := by
      cases y with | D uy b =>
      cases uy with
      | omega => cases h2_d2
      | fin ky =>
        cases ky with
        | zero => cases h2_d2
        | succ my =>
          cases my with
          | zero => cases h2_d2
          | succ ry =>
            cases ry with
            | succ _ => cases h2_d2
            | zero =>
              have hsuf_top : Term.TopSubscriptsLt (.fin 3) suf :=
                (topSubscriptsLt_append.mp (h1_eq ▸ h1_top)).2
              have hsuf_sub : Term.SubscriptsLt (.fin 4) suf :=
                (subscriptsLt_append.mp (h1_eq ▸ h1_sub)).2
              have hsuf_ot : IsOT suf := isOT_suffix (h1_eq.symm ▸ h1_ot)
              have hsuf_d2 : AllD2 suf := (allD2_append.mp (h1_eq ▸ h1_d2)).2
              have hsuf_val_lt : val2Hi suf < ω ^ val2 b := by
                have haux : ∀ l : Term, IsOT l → Term.TopSubscriptsLt (.fin 3) l →
                    Term.SubscriptsLt (.fin 4) l → AllD2 l →
                    (∀ x ∈ l, PLT x (.D (.fin 2) b)) → val2Hi l < ω ^ val2 b := by
                  intro l hl_ot hl_top hl_sub hl_d2 hl_lt
                  induction l with
                  | nil => simp [val2Hi, Ordinal.opow_pos _ omega0_pos]
                  | cons x xs ih =>
                    cases x with | D ux a =>
                    cases ux with
                    | omega => cases hl_d2
                    | fin kx =>
                      cases kx with
                      | zero => cases hl_d2
                      | succ mx =>
                        cases mx with
                        | zero => cases hl_d2
                        | succ rx =>
                          cases rx with
                          | succ _ => cases hl_d2
                          | zero =>
                            have hax : TLT a b := by
                              have hlt := hl_lt (.D (.fin 2) a) List.mem_cons_self
                              rw [PLT_iff] at hlt
                              exact (hlt.resolve_left (OrdIdx.lt_irrefl _)).2
                            have hva : val2 a < val2 b :=
                              val2_strictMono hl_ot.1.1 h2_ot.1.1 hl_top.1.2 h2_top.1.2
                                hl_sub.1.2 h2_sub.1.2 hax
                            have h1' : ω ^ val2 a < ω ^ val2 b :=
                              (isNormal_opow one_lt_omega0).strictMono hva
                            have h2' : val2Hi xs < ω ^ val2 b :=
                              ih hl_ot.2.1 hl_top.2 hl_sub.2 hl_d2
                                (fun z hz => hl_lt z (List.mem_cons_of_mem _ hz))
                            exact isPrincipal_add_omega0_opow (val2 b) h1' h2'
                exact haux suf hsuf_ot hsuf_top hsuf_sub hsuf_d2 hsuf_lt
              change val2Hi suf + (ω ^ val2 b + val2Hi ys) = ω ^ val2 b + val2Hi ys
              rw [← add_assoc, add_eq_right_of_isPrincipal (isPrincipal_add_omega0_opow _) hsuf_val_lt]
    have hpre_d2 : AllD2 pre := (allD2_append.mp (h1_eq ▸ h1_d2)).1
    rw [val2Hi_append hpre_d2]
    conv_rhs => rw [← h1_eq, val2Hi_append hpre_d2, add_assoc]
    rw [hsuf_absorb]

theorem val2Hi_lt_of_allD2_tlt {u v : Term}
    (hu_ot : IsOT u) (hu_top : Term.TopSubscriptsLt (.fin 3) u) (hu_sub : Term.SubscriptsLt (.fin 4) u)
    (hu_d2 : AllD2 u)
    (hv_ot : IsOT v) (hv_top : Term.TopSubscriptsLt (.fin 3) v) (hv_sub : Term.SubscriptsLt (.fin 4) v)
    (hv_d2 : AllD2 v)
    (hlt : TLT u v) : val2Hi u < val2Hi v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact False.elim (not_TLT_nil [] hlt)
    | cons y ys =>
      cases y with | D uy b =>
      cases uy with
      | omega => cases hv_d2
      | fin ky =>
        cases ky with
        | zero => cases hv_d2
        | succ my =>
          cases my with
          | zero => cases hv_d2
          | succ ry =>
            cases ry with
            | succ _ => cases hv_d2
            | zero =>
              simp only [val2Hi]
              exact (Ordinal.opow_pos (val2 b) omega0_pos).trans_le le_self_add
  | cons x xs ih =>
    cases v with
    | nil => exact False.elim (not_TLT_nil _ hlt)
    | cons y ys =>
      cases x with | D ux a =>
      cases ux with
      | omega => cases hu_d2
      | fin kx =>
        cases kx with
        | zero => cases hu_d2
        | succ mx =>
          cases mx with
          | zero => cases hu_d2
          | succ rx =>
            cases rx with
            | succ _ => cases hu_d2
            | zero =>
              cases y with | D uy b =>
              cases uy with
              | omega => cases hv_d2
              | fin ky =>
                cases ky with
                | zero => cases hv_d2
                | succ my =>
                  cases my with
                  | zero => cases hv_d2
                  | succ ry =>
                    cases ry with
                    | succ _ => cases hv_d2
                    | zero =>
                      rw [TLT_cons_cons] at hlt
                      rcases hlt with hp | ⟨heq, hxs⟩
                      · rw [PLT_iff] at hp
                        have hab : TLT a b := (hp.resolve_left (OrdIdx.lt_irrefl _)).2
                        have hvab : val2 a < val2 b :=
                          val2_strictMono hu_ot.1.1 hv_ot.1.1 hu_top.1.2 hv_top.1.2
                            hu_sub.1.2 hv_sub.1.2 hab
                        have hpow : ω ^ val2 a < ω ^ val2 b :=
                          (isNormal_opow one_lt_omega0).strictMono hvab
                        have hxs_lt : val2Hi xs < ω ^ val2 b := by
                          have haux : ∀ l : Term, IsOT l → Term.TopSubscriptsLt (.fin 3) l →
                              Term.SubscriptsLt (.fin 4) l → AllD2 l →
                              (∀ z ∈ l, PLE z (.D (.fin 2) a)) → val2Hi l < ω ^ val2 b := by
                            intro l hl_ot hl_top hl_sub hl_d2 hl_le
                            induction l with
                            | nil => simp [val2Hi, Ordinal.opow_pos _ omega0_pos]
                            | cons z zs ihz =>
                              cases z with | D uz c =>
                              cases uz with
                              | omega => cases hl_d2
                              | fin kz =>
                                cases kz with
                                | zero => cases hl_d2
                                | succ mz =>
                                  cases mz with
                                  | zero => cases hl_d2
                                  | succ rz =>
                                    cases rz with
                                    | succ _ => cases hl_d2
                                    | zero =>
                                      have hcb : TLT c b := by
                                        have hle := hl_le (.D (.fin 2) c) List.mem_cons_self
                                        rcases hle with hlt' | heq'
                                        · rw [PLT_iff] at hlt'
                                          exact TLT_trans (hlt'.resolve_left (OrdIdx.lt_irrefl _)).2 hab
                                        · injection heq' with _ hca; rw [hca]; exact hab
                                      have h1' : ω ^ val2 c < ω ^ val2 b :=
                                        (isNormal_opow one_lt_omega0).strictMono
                                          (val2_strictMono hl_ot.1.1 hv_ot.1.1 hl_top.1.2 hv_top.1.2
                                            hl_sub.1.2 hv_sub.1.2 hcb)
                                      have h2' : val2Hi zs < ω ^ val2 b :=
                                        ihz hl_ot.2.1 hl_top.2 hl_sub.2 hl_d2
                                          (fun w hw => hl_le w (List.mem_cons_of_mem _ hw))
                                      exact isPrincipal_add_omega0_opow (val2 b) h1' h2'
                          exact haux xs hu_ot.2.1 hu_top.2 hu_sub.2 hu_d2 hu_ot.2.2
                        change ω ^ val2 a + val2Hi xs < ω ^ val2 b + val2Hi ys
                        exact (isPrincipal_add_omega0_opow (val2 b) hpow hxs_lt).trans_le le_self_add
                      · injection heq with _ hab; subst hab
                        change ω ^ val2 a + val2Hi xs < ω ^ val2 a + val2Hi ys
                        exact (add_lt_add_iff_left _).mpr
                          (ih hu_ot.2.1 hu_top.2 hu_sub.2 hu_d2
                            hv_ot.2.1 hv_top.2 hv_sub.2 hv_d2 hxs)

theorem val2Hi_mono_of_allD2 {u v : Term}
    (hu_ot : IsOT u) (hu_top : Term.TopSubscriptsLt (.fin 3) u) (hu_sub : Term.SubscriptsLt (.fin 4) u)
    (hu_d2 : AllD2 u)
    (hv_ot : IsOT v) (hv_top : Term.TopSubscriptsLt (.fin 3) v) (hv_sub : Term.SubscriptsLt (.fin 4) v)
    (hv_d2 : AllD2 v)
    (hle : TLE u v) : val2Hi u ≤ val2Hi v := by
  rcases hle with hlt | rfl
  · exact (val2Hi_lt_of_allD2_tlt hu_ot hu_top hu_sub hu_d2 hv_ot hv_top hv_sub hv_d2 hlt).le
  · exact le_rfl

/-- Subterms in `Term.G (.fin 1)` of a term with `TopSubscriptsLt (.fin 3)` and `SubscriptsLt (.fin 4)`
inherit `IsOT`, `TopSubscriptsLt (.fin 3)`, and `SubscriptsLt (.fin 4)`. -/
theorem mem_G1_props_both :
    (∀ p : PTerm, IsOTP p → PTerm.TopSubscriptsLt (.fin 3) p → PTerm.SubscriptsLt (.fin 4) p →
      ∀ c ∈ PTerm.G (.fin 1) p, IsOT c ∧ Term.TopSubscriptsLt (.fin 3) c ∧ Term.SubscriptsLt (.fin 4) c) ∧
    (∀ t : Term, IsOT t → Term.TopSubscriptsLt (.fin 3) t → Term.SubscriptsLt (.fin 4) t →
      ∀ c ∈ Term.G (.fin 1) t, IsOT c ∧ Term.TopSubscriptsLt (.fin 3) c ∧ Term.SubscriptsLt (.fin 4) c) := by
  have hp : ∀ p : PTerm, IsOTP p → PTerm.TopSubscriptsLt (.fin 3) p → PTerm.SubscriptsLt (.fin 4) p →
      ∀ c ∈ PTerm.G (.fin 1) p, IsOT c ∧ Term.TopSubscriptsLt (.fin 3) c ∧ Term.SubscriptsLt (.fin 4) c := by
    intro p
    refine PTerm.rec
      (motive_1 := fun p => IsOTP p → PTerm.TopSubscriptsLt (.fin 3) p → PTerm.SubscriptsLt (.fin 4) p →
        ∀ c ∈ PTerm.G (.fin 1) p, IsOT c ∧ Term.TopSubscriptsLt (.fin 3) c ∧ Term.SubscriptsLt (.fin 4) c)
      (motive_2 := fun t => IsOT t → Term.TopSubscriptsLt (.fin 3) t → Term.SubscriptsLt (.fin 4) t →
        ∀ c ∈ Term.G (.fin 1) t, IsOT c ∧ Term.TopSubscriptsLt (.fin 3) c ∧ Term.SubscriptsLt (.fin 4) c)
      ?_ ?_ ?_ p
    · intro u a iha hp htop hsub c hc
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1)
      | fin k =>
        cases k with
        | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 0 1).2 (by omega)] at hc
        | succ m =>
          have hnot : ¬ (OrdIdx.fin (m + 1) < .fin 1) := by
            intro h; have := (OrdIdx.fin_lt_fin (m + 1) 1).1 h; omega
          simp only [PTerm.G, hnot, ↓reduceIte, List.mem_cons] at hc
          rcases hc with rfl | hca
          · exact ⟨hp.1, htop.2, hsub.2⟩
          · exact iha hp.1 htop.2 hsub.2 c hca
    · intro _ _ _ _ hc; cases hc
    · intro x xs ihx ihxs ht htop hsub c hc
      rw [Term.G, List.mem_append] at hc
      rcases hc with hcx | hcxs
      · exact ihx ht.1 htop.1 hsub.1 c hcx
      · exact ihxs ht.2.1 htop.2 hsub.2 c hcxs
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _ _ _ _ hc; cases hc
  | cons x xs ihxs =>
    intro ht htop hsub c hc
    rw [Term.G, List.mem_append] at hc
    rcases hc with hcx | hcxs
    · exact hp x ht.1 htop.1 hsub.1 c hcx
    · exact ihxs ht.2.1 htop.2 hsub.2 c hcxs

/-- Every `c ∈ Term.G (.fin 1) t` for a `G1Safe α` term `t` satisfies either `val2 c < val2 t`
or `TLE c d` for some `D_1 d` with `val2P (D_1 d) < α`. -/
theorem mem_G1_dichotomy {α : O} :
    ∀ t : Term, IsOT t → Term.TopSubscriptsLt (.fin 3) t → Term.SubscriptsLt (.fin 4) t →
    Term.G1Safe α t →
    ∀ c ∈ Term.G (.fin 1) t,
      val2 c < val2 t ∨
      ∃ d : Term, IsOTP (.D (.fin 1) d) ∧ Term.TopSubscriptsLt (.fin 3) d ∧
        Term.SubscriptsLt (.fin 4) d ∧ TLE c d ∧ val2P (.D (.fin 1) d) < α := by
  have hp : ∀ p : PTerm, IsOTP p → PTerm.TopSubscriptsLt (.fin 3) p → PTerm.SubscriptsLt (.fin 4) p →
      PTerm.G1Safe α p →
      ∀ c ∈ PTerm.G (.fin 1) p,
        val2 c < val2P p ∨
        ∃ d : Term, IsOTP (.D (.fin 1) d) ∧ Term.TopSubscriptsLt (.fin 3) d ∧
          Term.SubscriptsLt (.fin 4) d ∧ TLE c d ∧ val2P (.D (.fin 1) d) < α := by
    intro p
    refine PTerm.rec
      (motive_1 := fun p => IsOTP p → PTerm.TopSubscriptsLt (.fin 3) p → PTerm.SubscriptsLt (.fin 4) p →
        PTerm.G1Safe α p →
        ∀ c ∈ PTerm.G (.fin 1) p,
          val2 c < val2P p ∨
          ∃ d : Term, IsOTP (.D (.fin 1) d) ∧ Term.TopSubscriptsLt (.fin 3) d ∧
            Term.SubscriptsLt (.fin 4) d ∧ TLE c d ∧ val2P (.D (.fin 1) d) < α)
      (motive_2 := fun t => IsOT t → Term.TopSubscriptsLt (.fin 3) t → Term.SubscriptsLt (.fin 4) t →
        Term.G1Safe α t →
        ∀ c ∈ Term.G (.fin 1) t,
          val2 c < val2 t ∨
          ∃ d : Term, IsOTP (.D (.fin 1) d) ∧ Term.TopSubscriptsLt (.fin 3) d ∧
            Term.SubscriptsLt (.fin 4) d ∧ TLE c d ∧ val2P (.D (.fin 1) d) < α)
      ?_ ?_ ?_ p
    · intro u a iha hp htop hsub hsafe c hc
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1)
      | fin k =>
        cases k with
        | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 0 1).2 (by omega)] at hc
        | succ m =>
          cases m with
          | zero =>
            simp only [PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at hc
            rcases hc with rfl | hca
            · exact Or.inr ⟨c, hp, htop.2, hsub.2, Or.inr rfl, hsafe⟩
            · exact Or.inr ⟨a, hp, htop.2, hsub.2, Or.inl (hp.2 c hca), hsafe⟩
          | succ r =>
            cases r with
            | zero =>
              have hnot : ¬ (OrdIdx.fin 2 < .fin 1) := by
                intro h; have := (OrdIdx.fin_lt_fin 2 1).1 h; omega
              simp only [PTerm.G, hnot, ↓reduceIte, List.mem_cons] at hc
              have ha_cap : val2 a < capN 2 := (val2_bounds_both.2 a hp.1 htop.2).1
              have ha_lt_p : val2 a < val2P (.D (.fin 2) a) := by
                simp only [val2P]; exact lt_opow_omega2_add ha_cap
              rcases hc with rfl | hca
              · exact Or.inl ha_lt_p
              · rcases iha hp.1 htop.2 hsub.2 hsafe c hca with hlt | hbd
                · exact Or.inl (hlt.trans ha_lt_p)
                · exact Or.inr hbd
            | succ r' =>
              have := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1; omega
    · intro _ _ _ _ _ hc; cases hc
    · intro x xs ihx ihxs ht htop hsub hsafe c hc
      rw [Term.G, List.mem_append] at hc
      rcases hc with hcx | hcxs
      · rcases ihx ht.1 htop.1 hsub.1 hsafe.1 c hcx with hlt | hbd
        · exact Or.inl (hlt.trans_le le_self_add)
        · exact Or.inr hbd
      · rcases ihxs ht.2.1 htop.2 hsub.2 hsafe.2 c hcxs with hlt | hbd
        · exact Or.inl (hlt.trans_le le_add_self)
        · exact Or.inr hbd
  intro t
  induction t with
  | nil => intro _ _ _ _ _ hc; cases hc
  | cons x xs ihxs =>
    intro ht htop hsub hsafe c hc
    rw [Term.G, List.mem_append] at hc
    rcases hc with hcx | hcxs
    · rcases hp x ht.1 htop.1 hsub.1 hsafe.1 c hcx with hlt | hbd
      · exact Or.inl (hlt.trans_le le_self_add)
      · exact Or.inr hbd
    · rcases ihxs ht.2.1 htop.2 hsub.2 hsafe.2 c hcxs with hlt | hbd
      · exact Or.inl (hlt.trans_le le_add_self)
      · exact Or.inr hbd

/-- Key `IsOTP (D_1 hi)` criterion: if `hi` is a nonempty `AllD2` term with `G1Safe (psiN 2 1 γ') hi`
and `val2Hi hi = 1 + γ'`, then `IsOTP (.D (.fin 1) hi)`. -/
theorem isOTP_D1_of_allD2_g1Safe {γ' : O} {hi : Term}
    (hhi_ot : IsOT hi) (hhi_top : Term.TopSubscriptsLt (.fin 3) hi)
    (hhi_sub : Term.SubscriptsLt (.fin 4) hi) (hhi_d2 : AllD2 hi) (hhi_ne : hi ≠ [])
    (hhi_safe : Term.G1Safe (psiN 2 1 γ') hi) (hhi_val : val2Hi hi = 1 + γ') :
    IsOTP (.D (.fin 1) hi) := by
  refine ⟨hhi_ot, fun c hc => ?_⟩
  obtain ⟨hc_ot, hc_top, hc_sub⟩ := mem_G1_props_both.2 hi hhi_ot hhi_top hhi_sub c hc
  rcases mem_G1_dichotomy hi hhi_ot hhi_top hhi_sub hhi_safe c hc with hlt | ⟨d, hd_otp, hd_top, hd_sub, hcd, hd_lt⟩
  · exact (val2_strictMono_iff hc_ot hhi_ot hc_top hhi_top hc_sub hhi_sub).mpr hlt
  · by_contra hnot
    have hhi_le_c : TLE hi c := by
      rcases TLT_trichotomy hi c with h1 | rfl | h2
      · exact Or.inl h1
      · exact Or.inr rfl
      · exact False.elim (hnot h2)
    have hhi_le_d : TLE hi d := TLE_trans hhi_le_c hcd
    set hd_hi := (splitD2 d).1
    set hd_lo := (splitD2 d).2
    have hd_eq : hd_hi ++ hd_lo = d := splitD2_append d
    have hd_d2 : AllD2 hd_hi := splitD2_allD2 d
    have hd_lo_ord : Term.ord hd_lo < .fin 2 := splitD2_lo_ord_lt hd_top
    have hd_hi_ot : IsOT hd_hi := isOT_prefix (hd_eq ▸ hd_otp.1)
    have hd_hi_top : Term.TopSubscriptsLt (.fin 3) hd_hi := (topSubscriptsLt_append.mp (hd_eq ▸ hd_top)).1
    have hd_hi_sub : Term.SubscriptsLt (.fin 4) hd_hi := (subscriptsLt_append.mp (hd_eq ▸ hd_sub)).1
    have hhi_le_hd_hi : TLE hi hd_hi := by
      rcases TLT_trichotomy hi hd_hi with h1 | rfl | hd_hi_lt_hi
      · exact Or.inl h1
      · exact Or.inr rfl
      · have hd_lt_hi : TLT d hi := by
          rw [← hd_eq]
          exact allD2_lt_iff_append_lo hd_d2 hhi_d2 hd_lo_ord hd_hi_lt_hi
        exact False.elim (TLT_irrefl hi (tlt_of_tle_of_tlt hhi_le_d hd_lt_hi))
    have hd_hi_ne : hd_hi ≠ [] := by
      intro hnil
      rw [hnil] at hhi_le_hd_hi
      rcases hhi_le_hd_hi with h1 | h2
      · exact not_TLT_nil _ h1
      · exact hhi_ne h2
    have hhasD2_d : hasD2 d = true := by
      rw [← hd_eq]
      cases h_eq : hd_hi with
      | nil => exact False.elim (hd_hi_ne h_eq)
      | cons w ws =>
        cases w with | D u b =>
        cases u with
        | omega => rw [h_eq] at hd_d2; cases hd_d2
        | fin k =>
          cases k with
          | zero => rw [h_eq] at hd_d2; cases hd_d2
          | succ m =>
            cases m with
            | zero => rw [h_eq] at hd_d2; cases hd_d2
            | succ r =>
              cases r with
              | zero => rfl
              | succ _ => rw [h_eq] at hd_d2; cases hd_d2
    have hvalHi_le : val2Hi hi ≤ val2Hi d := by
      have h1 := val2Hi_mono_of_allD2 hhi_ot hhi_top hhi_sub hhi_d2
        hd_hi_ot hd_hi_top hd_hi_sub hd_d2 hhi_le_hd_hi
      have h2 : val2Hi d = val2Hi hd_hi := val2Hi_splitD2 d
      rwa [h2]
    have hsub_le : γ' ≤ val2Hi d - 1 := by
      have h1 : 1 + γ' ≤ val2Hi d := hhi_val ▸ hvalHi_le
      have h1_le_d : (1 : O) ≤ val2Hi d := le_self_add.trans h1
      by_contra hlt'
      have hgt : val2Hi d - 1 < γ' := not_le.mp hlt'
      have h2 : val2Hi d < 1 + γ' := by
        rw [← Ordinal.add_sub_cancel_of_le h1_le_d]
        exact (add_lt_add_iff_left 1).mpr hgt
      exact h2.not_ge h1
    have hpsi_le : psiN 2 1 γ' ≤ val2P (.D (.fin 1) d) := by
      simp only [val2P, hhasD2_d, ↓reduceIte]
      calc psiN 2 1 γ' ≤ psiN 2 1 (val2Hi d - 1) := psiN_mono 2 1 hsub_le
        _ ≤ psiN 2 1 (val2Hi d - 1) + val2Lo d := le_self_add
        _ ≤ ω ^ (psiN 2 1 (val2Hi d - 1) + val2Lo d) := right_le_opow _ one_lt_omega0
    exact hd_lt.not_ge hpsi_le

/-- `rep_exp` for `ΩN 2 ≤ val2 t`, additionally preserving `G1Safe α`. -/
theorem rep_exp_ge_omega2_g1Safe {B t : Term} {α : O}
    (ht_ot : IsOT t) (ht_top : Term.TopSubscriptsLt (.fin 3) t)
    (ht_all : AllD0Lt B t) (ht_sub : Term.SubscriptsLt (.fin 4) t)
    (ht_safe : Term.G1Safe α t) (hge : ΩN 2 ≤ val2 t) :
    ∃ u : Term, IsOT u ∧ Term.TopSubscriptsLt (.fin 3) u ∧ AllD0Lt B u ∧
      Term.G1Safe α u ∧ val2 u = ω ^ val2 t := by
  cases t with
  | nil => exact False.elim ((omegaN_pos 2).not_ge (by simpa [val2] using hge))
  | cons x xs =>
    cases x with | D u a₀ =>
    cases u with
    | omega => exact False.elim (OrdIdx.not_omega_lt _ ht_top.1.1)
    | fin k =>
      cases k with
      | zero =>
        have hlt2 : val2 (.D (.fin 0) a₀ :: xs) < ΩN 2 :=
          (val2_bounds_both.2 _ ht_ot ht_top).2.2
            ((OrdIdx.fin_lt_fin 0 2).2 (by omega))
        exact False.elim (hlt2.not_ge hge)
      | succ m =>
        cases m with
        | zero =>
          have hlt2 : val2 (.D (.fin 1) a₀ :: xs) < ΩN 2 :=
            (val2_bounds_both.2 _ ht_ot ht_top).2.2
              ((OrdIdx.fin_lt_fin 1 2).2 (by omega))
          exact False.elim (hlt2.not_ge hge)
        | succ r =>
          cases r with
          | succ r' =>
            have := (OrdIdx.fin_lt_fin (r' + 3) 3).1 ht_top.1.1; omega
          | zero =>
            by_cases ha0_nil : a₀ = []
            · subst ha0_nil
              have hxs_otp : IsOTP (.D (.fin 2) xs) := by
                refine ⟨ht_ot.2.1, fun c hc => ?_⟩
                have hc_nil : c = [] := by
                  have haux : ∀ l : Term, IsOT l → (∀ y ∈ l, PLE y (.D (.fin 2) [])) →
                      ∀ e ∈ Term.G (.fin 2) l, e = [] := by
                    intro l hl hle
                    induction l with
                    | nil => intro _ he; cases he
                    | cons y ys ihy =>
                      intro e he
                      rw [Term.G, List.mem_append] at he
                      rcases he with hey | heys
                      · have hy_le := hle y List.mem_cons_self
                        cases y with | D v b =>
                        cases v with
                        | omega =>
                          rcases ord_le_of_PLE hy_le with h1'' | h2''
                          · simp [PTerm.ord] at h1''
                          · simp [PTerm.ord] at h2''
                        | fin k =>
                          cases k with
                          | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 0 2).2 (by omega)] at hey
                          | succ m' =>
                            cases m' with
                            | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 1 2).2 (by omega)] at hey
                            | succ r' =>
                              cases r' with
                              | zero =>
                                have hb_nil : b = [] := by
                                  rcases hy_le with hlt' | heq'
                                  · rw [PLT_iff] at hlt'
                                    exact False.elim (not_TLT_nil b (hlt'.resolve_left (OrdIdx.lt_irrefl _)).2)
                                  · injection heq'
                                subst hb_nil
                                simp only [PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at hey
                                rcases hey with rfl | hnil'
                                · rfl
                                · cases hnil'
                              | succ r'' =>
                                rcases ord_le_of_PLE hy_le with h1'' | h2''
                                · have := (OrdIdx.fin_lt_fin (r'' + 3) 2).1 h1''; omega
                                · injection h2'' with h2'''; omega
                      · exact ihy hl.2.1 (fun z hz => hle z (List.mem_cons_of_mem _ hz)) e heys
                  exact haux xs ht_ot.2.1 ht_ot.2.2 c hc
                rw [hc_nil]
                cases xs with
                | nil => cases hc
                | cons _ _ => exact TLT_nil_cons _ _
              have hval_xs : val2 [.D (.fin 2) xs] = ω ^ val2 (.D (.fin 2) [] :: xs) := by
                simp only [val2, add_zero, val2P, omegaN_succ_E 1]
              exact ⟨[.D (.fin 2) xs], ⟨hxs_otp, trivial, fun _ h => by simp at h⟩,
                ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), ht_top.2⟩, trivial⟩,
                ⟨ht_all.2, trivial⟩, ⟨ht_safe.2, trivial⟩, hval_xs⟩
            · let t' := PTerm.D (.fin 2) a₀ :: xs
              have ha0_lt_t' : TLT a₀ t' := by
                cases ha0_eq : a₀ with
                | nil => exact False.elim (ha0_nil ha0_eq)
                | cons z zs =>
                  rw [TLT_cons_cons]; left
                  have hz_top : PTerm.TopSubscriptsLt (.fin 3) z := (ha0_eq ▸ ht_top.1.2).1
                  cases z with | D v b =>
                  cases v with
                  | omega => exact False.elim (OrdIdx.not_omega_lt _ hz_top.1)
                  | fin k =>
                    cases k with
                    | zero => rw [PLT_iff]; left; exact (OrdIdx.fin_lt_fin 0 2).2 (by omega)
                    | succ m' =>
                      cases m' with
                      | zero => rw [PLT_iff]; left; exact (OrdIdx.fin_lt_fin 1 2).2 (by omega)
                      | succ r' =>
                        cases r' with
                        | zero =>
                          rw [PLT_iff]; right; refine ⟨rfl, ?_⟩
                          have hb_mem : b ∈ Term.G (.fin 2) a₀ := by
                            rw [ha0_eq, Term.G]
                            exact List.mem_append_left _ (by simp [PTerm.G])
                          exact ht_ot.1.2 b hb_mem
                        | succ r'' =>
                          have := (OrdIdx.fin_lt_fin (r'' + 3) 3).1 hz_top.1; omega
              have ht'_otp : IsOTP (.D (.fin 2) t') := by
                refine ⟨ht_ot, fun c hc => ?_⟩
                have hc_le_a0 : TLE c a₀ := by
                  have haux : ∀ l : Term, IsOT l → (∀ y ∈ l, PLE y (.D (.fin 2) a₀)) →
                      ∀ e ∈ Term.G (.fin 2) l, TLE e a₀ := by
                    intro l hl hle
                    induction l with
                    | nil => intro _ he; cases he
                    | cons y ys ihy =>
                      intro e he
                      rw [Term.G, List.mem_append] at he
                      rcases he with hey | heys
                      · have hy_le := hle y List.mem_cons_self
                        cases y with | D v b =>
                        cases v with
                        | omega =>
                          rcases ord_le_of_PLE hy_le with h1'' | h2''
                          · simp [PTerm.ord] at h1''
                          · simp [PTerm.ord] at h2''
                        | fin k =>
                          cases k with
                          | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 0 2).2 (by omega)] at hey
                          | succ m' =>
                            cases m' with
                            | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 1 2).2 (by omega)] at hey
                            | succ r' =>
                              cases r' with
                              | zero =>
                                have hb_le : TLE b a₀ := by
                                  rcases hy_le with hlt' | heq'
                                  · rw [PLT_iff] at hlt'; exact Or.inl ((hlt'.resolve_left (OrdIdx.lt_irrefl _)).2)
                                  · injection heq' with _ hbeq; exact Or.inr hbeq
                                simp only [PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at hey
                                rcases hey with rfl | heb
                                · exact hb_le
                                · exact TLE_trans (Or.inl (hl.1.2 e heb)) hb_le
                              | succ r'' =>
                                rcases ord_le_of_PLE hy_le with h1'' | h2''
                                · have := (OrdIdx.fin_lt_fin (r'' + 3) 2).1 h1''; omega
                                · injection h2'' with h2'''; omega
                      · exact ihy hl.2.1 (fun z hz => hle z (List.mem_cons_of_mem _ hz)) e heys
                  exact haux t' ht_ot (fun y hy => by
                    rcases List.mem_cons.mp hy with rfl | hys
                    · exact Or.inr rfl
                    · exact ht_ot.2.2 y hys) c hc
                exact tlt_of_tle_of_tlt hc_le_a0 ha0_lt_t'
              have hO2_lt_hd : ΩN 2 < val2P (.D (.fin 2) a₀) := by
                simp only [val2P]
                have ha0_pos : (0 : O) < val2 a₀ :=
                  val2_pos_of_ne_nil ht_ot.1.1 ht_top.1.2 ht_sub.1.2 ha0_nil
                calc ΩN 2 = ω ^ ΩN 2 := (omegaN_succ_E 1).symm
                  _ < ω ^ (ΩN 2 + val2 a₀) :=
                      (isNormal_opow one_lt_omega0).strictMono (lt_add_of_pos_right' _ ha0_pos)
              have habsorb : ΩN 2 + val2 t' = val2 t' := by
                change ΩN 2 + (val2P (.D (.fin 2) a₀) + val2 xs) = val2P (.D (.fin 2) a₀) + val2 xs
                rw [← add_assoc,
                  add_eq_right_of_isPrincipal (val2P_isPrincipal_add ht_ot.1 ht_top.1 ht_sub.1) hO2_lt_hd]
              have hval_t' : val2 [.D (.fin 2) t'] = ω ^ val2 t' := by
                simp only [val2, add_zero, val2P]; rw [habsorb]
              exact ⟨[.D (.fin 2) t'], ⟨ht'_otp, trivial, fun _ h => by simp at h⟩,
                ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), ht_top⟩, trivial⟩,
                ⟨ht_all, trivial⟩, ⟨ht_safe, trivial⟩, hval_t'⟩

/-- **Surjectivity of `val2` onto `GenHull [ΩN 2] (fsN 2 0) (index [D_0 B])`:**
every ordinal in the 2-cardinal collapsing hull at `a := index [D_0 B]` is the `val2`-value of an
`IsOT` term with `TopSubscriptsLt (.fin 3)` and `AllD0Lt B`. -/
theorem val2_surj_hull {B : Term}
    (hB_ot : IsOT [.D (.fin 0) B]) (hB_lt : TLT [.D (.fin 0) B] omegaCut)
    (hB_le : TLE B [.D (.fin 4) []])
    (hB_E : E (index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩)) :
    ∀ α : O, GenHull [ΩN 2] (fsN 2 0) (index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩) α → Rep B α := by
  set a := index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩
  have ha1 : a < ΩN 1 := by
    simpa [omegaN_one] using index_lt_omega_one ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩
  have ha_pos : 0 < a := ep hB_E
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases genHull_two_zero_decomp hα with
      hlt_a | rfl | ⟨x, y, hx_lt, hy_lt, hx_h, hy_h, rfl⟩ |
      ⟨β, hβ_lt, hβ_h, rfl⟩ | ⟨γ, hγ_h, rfl⟩
    · exact rep_of_lt_D0 hB_ot hB_lt hlt_a
    · exact rep_omega2 B
    · exact rep_add hB_le (ih x hx_lt hx_h) (ih y hy_lt hy_h)
    · exact rep_exp hB_ot hB_lt hB_E hB_le (ih β hβ_lt hβ_h)
    · -- Case 5: `α = psiN 2 1 γ`
      have hγ_cap : γ < capN 2 := genHull_two_zero_lt_capN2 ha1 hγ_h
      obtain ⟨γ', _, hγ'_cap, hγ'_in, hγ'_eq⟩ :=
        exists_hull1In0_normalForm ha_pos ha1 hγ_cap hγ_h
      set b := psiN 2 1 γ
      have hb_E : E b := (psiN_spec 2 1 γ).2.2.e
      have hb_pos : 0 < b := (omegaN_pos 1).trans (psiN_spec 2 1 γ).1
      have hb2 : b < ΩN 2 := (psiN_spec 2 1 γ).2.1
      -- Helper 1: for any `δ < b` in `GenHull [ΩN 2] (fsN 2 0) a`, we have `RepLt` (with `G1Safe b`).
      have hRepLt_lt : ∀ δ < b, GenHull [ΩN 2] (fsN 2 0) a δ →
          ∃ t : Term, IsOT t ∧ Term.TopSubscriptsLt (.fin 3) t ∧ AllD0Lt B t ∧
            Term.G1Safe b t ∧ val2 t = δ := by
        intro δ hδ_lt hδ_h
        obtain ⟨t, ht_ot, ht_top, ht_all, ht_val⟩ := ih δ hδ_lt hδ_h
        exact ⟨t, ht_ot, ht_top, ht_all, g1Safe_of_val2_lt hb2 ht_top (ht_val.symm ▸ hδ_lt), ht_val⟩
      -- Helper 2: for any `δ < b` in `GenHull [ΩN 2] (fsN 2 0) a`, we have `RepD2` (AllD2 + `G1Safe b`).
      have hG2_nil_of_lt2 : ∀ t : Term, IsOT t → Term.TopSubscriptsLt (.fin 3) t →
          val2 t < ΩN 2 → Term.G (.fin 2) t = [] := by
        intro t ht_ot ht_top hlt2
        have hord : Term.ord t < .fin 2 := by
          cases t with
          | nil => exact (OrdIdx.fin_lt_fin 0 2).2 (by omega)
          | cons x xs =>
            cases x with | D u c =>
            cases u with
            | omega => exact False.elim (OrdIdx.not_omega_lt _ ht_top.1.1)
            | fin k =>
              cases k with
              | zero => exact (OrdIdx.fin_lt_fin 0 2).2 (by omega)
              | succ m =>
                cases m with
                | zero => exact (OrdIdx.fin_lt_fin 1 2).2 (by omega)
                | succ r =>
                  cases r with
                  | zero =>
                    have hge : ΩN 2 ≤ val2 (.D (.fin 2) c :: xs) := by
                      simp only [val2, val2P]
                      calc ΩN 2 = ω ^ ΩN 2 := (omegaN_succ_E 1).symm
                        _ ≤ ω ^ (ΩN 2 + val2 c) := (isNormal_opow one_lt_omega0).monotone le_self_add
                        _ ≤ ω ^ (ΩN 2 + val2 c) + val2 xs := le_self_add
                    exact False.elim (hlt2.not_ge hge)
                  | succ r' => have := (OrdIdx.fin_lt_fin (r' + 3) 3).1 ht_top.1.1; omega
        have haux : ∀ l : Term, IsOT l → Term.ord l < .fin 2 → Term.G (.fin 2) l = [] := by
          intro l hl hord'
          induction l with
          | nil => rfl
          | cons y ys ihy =>
            cases y with | D v d =>
            have hv : v < .fin 2 := hord'
            have hys_ord : Term.ord ys < .fin 2 := by
              cases ys with
              | nil => exact (OrdIdx.fin_lt_fin 0 2).2 (by omega)
              | cons z zs =>
                rcases ord_le_of_PLE (hl.2.2 z List.mem_cons_self) with h1 | h2
                · exact OrdIdx.lt_trans h1 hv
                · change z.ord < .fin 2; rw [h2]; exact hv
            simp [Term.G, PTerm.G, hv, ihy hl.2.1 hys_ord]
        exact haux t ht_ot hord
      have hRepD2_lt : ∀ δ < b, GenHull [ΩN 2] (fsN 2 0) a δ →
          ∃ hi : Term, IsOT hi ∧ Term.TopSubscriptsLt (.fin 3) hi ∧ AllD0Lt B hi ∧
            AllD2 hi ∧ Term.G1Safe b hi ∧ val2Hi hi = δ := by
        intro δ
        induction δ using WellFoundedLT.induction with
        | ind δ ihδ =>
          intro hδ_lt hδ_h
          rcases genHull_two_zero_decomp hδ_h with
            hlt_a' | rfl | ⟨x, y, hx_lt, hy_lt, hx_h, hy_h, rfl⟩ |
            ⟨β, hβ_lt, hβ_h, rfl⟩ | ⟨γ0, hγ0_h, rfl⟩
          · by_cases hδ0 : δ = 0
            · subst hδ0; exact ⟨[], trivial, trivial, trivial, trivial, trivial, rfl⟩
            · have hδ_pos : (0 : O) < δ := pos_iff_ne_zero.mpr hδ0
              by_cases hEδ : E δ
              · obtain ⟨t, ht_ot, ht_top, ht_all, ht_safe, ht_val⟩ := hRepLt_lt δ hδ_lt hδ_h
                have hnoD2 := hG2_nil_of_lt2 t ht_ot ht_top (ht_val.symm ▸ (hδ_lt.trans hb2))
                have hotp : IsOTP (.D (.fin 2) t) := ⟨ht_ot, fun c hc => by rw [hnoD2] at hc; cases hc⟩
                exact ⟨[.D (.fin 2) t], ⟨hotp, trivial, fun _ h => by simp at h⟩,
                  ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), ht_top⟩, trivial⟩,
                  ⟨ht_all, trivial⟩, trivial, ⟨ht_safe, trivial⟩,
                  by simp [val2Hi, ht_val, hEδ]⟩
              · set e := Ordinal.log ω δ
                set r := δ - ω ^ e
                have he_lt : e < δ := lt_of_le_of_ne (Ordinal.log_le_self ω δ) fun h => by
                  have hle : ω ^ e ≤ δ := Ordinal.opow_log_le_self ω hδ_pos.ne'
                  rw [h] at hle
                  exact hEδ (le_antisymm hle (right_le_opow δ one_lt_omega0))
                have hr_lt : r < δ := sub_opow_log_lt_self hδ_pos
                have he_h : GenHull [ΩN 2] (fsN 2 0) a e := .old (he_lt.trans hlt_a')
                have hr_h : GenHull [ΩN 2] (fsN 2 0) a r := .old (hr_lt.trans hlt_a')
                obtain ⟨te, hte_ot, hte_top, hte_all, hte_safe, hte_val⟩ := hRepLt_lt e (he_lt.trans hδ_lt) he_h
                obtain ⟨hr, hhr_ot, hhr_top, hhr_all, hhr_d2, hhr_safe, hhr_val⟩ :=
                  ihδ r hr_lt (hr_lt.trans hδ_lt) hr_h
                have hte_noD2 := hG2_nil_of_lt2 te hte_ot hte_top (hte_val.symm ▸ (he_lt.trans (hδ_lt.trans hb2)))
                have h1_ot : IsOT [.D (.fin 2) te] :=
                  ⟨⟨hte_ot, fun c hc => by rw [hte_noD2] at hc; cases hc⟩, trivial, fun _ h => by simp at h⟩
                have h1_top : Term.TopSubscriptsLt (.fin 3) [.D (.fin 2) te] :=
                  ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), hte_top⟩, trivial⟩
                have h1_all : AllD0Lt B [.D (.fin 2) te] := ⟨hte_all, trivial⟩
                have h1_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ h1_ot h1_top h1_all
                have hhr_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ hhr_ot hhr_top hhr_all
                obtain ⟨hot', htop', hall', _⟩ :=
                  val2_termAdd h1_ot hhr_ot h1_top hhr_top h1_sub hhr_sub
                refine ⟨termAdd [.D (.fin 2) te] hr, hot', htop', hall' B h1_all hhr_all,
                  allD2_termAdd trivial hhr_d2, g1Safe_termAdd ⟨hte_safe, trivial⟩ hhr_safe, ?_⟩
                rw [val2Hi_termAdd h1_ot h1_top h1_sub trivial hhr_ot hhr_top hhr_sub hhr_d2]
                simp only [val2Hi, add_zero, hte_val, hhr_val]
                exact Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hδ_pos.ne')
          · exact False.elim (hδ_lt.not_ge hb2.le)
          · obtain ⟨hx, hhx_ot, hhx_top, hhx_all, hhx_d2, hhx_safe, hhx_val⟩ :=
              ihδ x hx_lt (hx_lt.trans hδ_lt) hx_h
            obtain ⟨hy, hhy_ot, hhy_top, hhy_all, hhy_d2, hhy_safe, hhy_val⟩ :=
              ihδ y hy_lt (hy_lt.trans hδ_lt) hy_h
            have hhx_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ hhx_ot hhx_top hhx_all
            have hhy_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ hhy_ot hhy_top hhy_all
            obtain ⟨hot', htop', hall', _⟩ :=
              val2_termAdd hhx_ot hhy_ot hhx_top hhy_top hhx_sub hhy_sub
            refine ⟨termAdd hx hy, hot', htop', hall' B hhx_all hhy_all,
              allD2_termAdd hhx_d2 hhy_d2, g1Safe_termAdd hhx_safe hhy_safe, ?_⟩
            rw [val2Hi_termAdd hhx_ot hhx_top hhx_sub hhx_d2 hhy_ot hhy_top hhy_sub hhy_d2,
              hhx_val, hhy_val]
          · obtain ⟨t, ht_ot, ht_top, ht_all, ht_safe, ht_val⟩ :=
              hRepLt_lt β (hβ_lt.trans hδ_lt) hβ_h
            have hnoD2 := hG2_nil_of_lt2 t ht_ot ht_top (ht_val.symm ▸ (hβ_lt.trans (hδ_lt.trans hb2)))
            exact ⟨[.D (.fin 2) t],
              ⟨⟨ht_ot, fun c hc => by rw [hnoD2] at hc; cases hc⟩, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), ht_top⟩, trivial⟩,
              ⟨ht_all, trivial⟩, trivial, ⟨ht_safe, trivial⟩,
              by simp [val2Hi, ht_val]⟩
          · -- `δ = psiN 2 1 γ0 < b`, so `E δ` holds!
            obtain ⟨t, ht_ot, ht_top, ht_all, ht_safe, ht_val⟩ := hRepLt_lt _ hδ_lt hδ_h
            have hnoD2 := hG2_nil_of_lt2 t ht_ot ht_top (ht_val.symm ▸ (hδ_lt.trans hb2))
            exact ⟨[.D (.fin 2) t],
              ⟨⟨ht_ot, fun c hc => by rw [hnoD2] at hc; cases hc⟩, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), ht_top⟩, trivial⟩,
              ⟨ht_all, trivial⟩, trivial, ⟨ht_safe, trivial⟩,
              by simp [val2Hi, ht_val, (psiN_spec 2 1 γ0).2.2.e]⟩
      -- Helper 3: Simultaneous structural induction on `Hull1In0 a b δ` giving BOTH `RepLt` and `RepD2`!
      have hHull1_both : ∀ δ, Hull1In0 a b δ →
          (∃ t : Term, IsOT t ∧ Term.TopSubscriptsLt (.fin 3) t ∧ AllD0Lt B t ∧
            Term.G1Safe b t ∧ val2 t = δ) ∧
          (∃ hi : Term, IsOT hi ∧ Term.TopSubscriptsLt (.fin 3) hi ∧ AllD0Lt B hi ∧
            AllD2 hi ∧ Term.G1Safe b hi ∧ val2Hi hi = δ) := by
        intro δ hδ
        induction hδ with
        | old hlt h0 =>
          exact ⟨hRepLt_lt _ hlt h0, hRepD2_lt _ hlt h0⟩
        | omega2 =>
          refine ⟨⟨[.D (.fin 2) []],
              ⟨⟨trivial, fun _ hc => by cases hc⟩, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), trivial⟩, trivial⟩,
              ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
              by simp [val2, val2P, omegaN_succ_E 1]⟩,
            ⟨[.D (.fin 2) [.D (.fin 2) []]],
              ⟨⟨⟨⟨trivial, fun _ hc => by cases hc⟩, trivial, fun _ h => by simp at h⟩,
                fun c hc => by
                  simp only [Term.G, PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.append_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hc
                  rw [hc]; exact TLT_nil_cons _ _⟩, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega),
                ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), trivial⟩, trivial⟩⟩, trivial⟩,
              ⟨⟨trivial, trivial⟩, trivial⟩, trivial, ⟨⟨trivial, trivial⟩, trivial⟩,
              by simp [val2Hi, val2, val2P, omegaN_succ_E 1]⟩⟩
        | add hx hy ihx ihy =>
          obtain ⟨⟨tx, htx_ot, htx_top, htx_all, htx_safe, htx_val⟩,
            ⟨hix, hhix_ot, hhix_top, hhix_all, hhix_d2, hhix_safe, hhix_val⟩⟩ := ihx
          obtain ⟨⟨ty, hty_ot, hty_top, hty_all, hty_safe, hty_val⟩,
            ⟨hiy, hhiy_ot, hhiy_top, hhiy_all, hhiy_d2, hhiy_safe, hhiy_val⟩⟩ := ihy
          have htx_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ htx_ot htx_top htx_all
          have hty_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ hty_ot hty_top hty_all
          have hhix_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ hhix_ot hhix_top hhix_all
          have hhiy_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ hhiy_ot hhiy_top hhiy_all
          obtain ⟨ht_ot', ht_top', ht_all', ht_val'⟩ :=
            val2_termAdd htx_ot hty_ot htx_top hty_top htx_sub hty_sub
          obtain ⟨hhi_ot', hhi_top', hhi_all', _⟩ :=
            val2_termAdd hhix_ot hhiy_ot hhix_top hhiy_top hhix_sub hhiy_sub
          exact ⟨⟨termAdd tx ty, ht_ot', ht_top', ht_all' B htx_all hty_all,
              g1Safe_termAdd htx_safe hty_safe,
              by rw [ht_val', htx_val, hty_val]⟩,
            ⟨termAdd hix hiy, hhi_ot', hhi_top', hhi_all' B hhix_all hhiy_all,
              allD2_termAdd hhix_d2 hhiy_d2, g1Safe_termAdd hhix_safe hhiy_safe,
              by rw [val2Hi_termAdd hhix_ot hhix_top hhix_sub hhix_d2
                  hhiy_ot hhiy_top hhiy_sub hhiy_d2, hhix_val, hhiy_val]⟩⟩
        | @exp x hx ihx =>
          obtain ⟨⟨tx, htx_ot, htx_top, htx_all, htx_safe, htx_val⟩, _⟩ := ihx
          have htx_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 _ htx_ot htx_top htx_all
          -- First build `RepD2` for `ω ^ x`:
          have hRepD2_exp : ∃ hi : Term, IsOT hi ∧ Term.TopSubscriptsLt (.fin 3) hi ∧
              AllD0Lt B hi ∧ AllD2 hi ∧ Term.G1Safe b hi ∧ val2Hi hi = ω ^ x := by
            -- Note: `c ∈ Term.G (.fin 2) tx` has `val2 c < val2 tx` because `val2P (D_2 c) > val2 c`!
            have htx_otp2 : IsOTP (.D (.fin 2) tx) := by
              refine ⟨htx_ot, fun c hc => ?_⟩
              have hG2_p : ∀ p : PTerm, IsOTP p → PTerm.TopSubscriptsLt (.fin 3) p →
                  PTerm.SubscriptsLt (.fin 4) p →
                  ∀ e ∈ PTerm.G (.fin 2) p,
                    IsOT e ∧ Term.TopSubscriptsLt (.fin 3) e ∧ Term.SubscriptsLt (.fin 4) e ∧
                    val2 e < val2P p := by
                intro p
                refine PTerm.rec
                  (motive_1 := fun p => IsOTP p → PTerm.TopSubscriptsLt (.fin 3) p →
                    PTerm.SubscriptsLt (.fin 4) p →
                    ∀ e ∈ PTerm.G (.fin 2) p,
                      IsOT e ∧ Term.TopSubscriptsLt (.fin 3) e ∧ Term.SubscriptsLt (.fin 4) e ∧
                      val2 e < val2P p)
                  (motive_2 := fun l => IsOT l → Term.TopSubscriptsLt (.fin 3) l →
                    Term.SubscriptsLt (.fin 4) l →
                    ∀ e ∈ Term.G (.fin 2) l,
                      IsOT e ∧ Term.TopSubscriptsLt (.fin 3) e ∧ Term.SubscriptsLt (.fin 4) e ∧
                      val2 e < val2 l)
                  ?_ ?_ ?_ p
                · intro u a iha hp htop hsub e he
                  cases u with
                  | omega => exact False.elim (OrdIdx.not_omega_lt _ htop.1)
                  | fin k =>
                    cases k with
                    | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 0 2).2 (by omega)] at he
                    | succ m =>
                      cases m with
                      | zero => simp [PTerm.G, (OrdIdx.fin_lt_fin 1 2).2 (by omega)] at he
                      | succ r =>
                        cases r with
                        | zero =>
                          simp only [PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at he
                          have ha_lt : val2 a < val2P (.D (.fin 2) a) := by
                            simp only [val2P]
                            exact lt_opow_omega2_add (val2_bounds_both.2 a hp.1 htop.2).1
                          rcases he with rfl | hea
                          · exact ⟨hp.1, htop.2, hsub.2, ha_lt⟩
                          · obtain ⟨h1, h2, h3, h4⟩ := iha hp.1 htop.2 hsub.2 e hea
                            exact ⟨h1, h2, h3, h4.trans ha_lt⟩
                        | succ r' =>
                          have := (OrdIdx.fin_lt_fin (r' + 3) 3).1 htop.1; omega
                · intro _ _ _ _ he; cases he
                · intro y ys ihy ihys hl htop hsub e he
                  rw [Term.G, List.mem_append] at he
                  rcases he with hey | heys
                  · obtain ⟨h1, h2, h3, h4⟩ := ihy hl.1 htop.1 hsub.1 e hey
                    exact ⟨h1, h2, h3, h4.trans_le le_self_add⟩
                  · obtain ⟨h1, h2, h3, h4⟩ := ihys hl.2.1 htop.2 hsub.2 e heys
                    exact ⟨h1, h2, h3, h4.trans_le le_add_self⟩
              have hG2_lt : ∀ l : Term, IsOT l → Term.TopSubscriptsLt (.fin 3) l →
                  Term.SubscriptsLt (.fin 4) l →
                  ∀ e ∈ Term.G (.fin 2) l,
                    IsOT e ∧ Term.TopSubscriptsLt (.fin 3) e ∧ Term.SubscriptsLt (.fin 4) e ∧
                    val2 e < val2 l := by
                intro l
                induction l with
                | nil => intro _ _ _ _ he; cases he
                | cons y ys ihys =>
                  intro hl htop hsub e he
                  rw [Term.G, List.mem_append] at he
                  rcases he with hey | heys
                  · obtain ⟨h1, h2, h3, h4⟩ := hG2_p y hl.1 htop.1 hsub.1 e hey
                    exact ⟨h1, h2, h3, h4.trans_le le_self_add⟩
                  · obtain ⟨h1, h2, h3, h4⟩ := ihys hl.2.1 htop.2 hsub.2 e heys
                    exact ⟨h1, h2, h3, h4.trans_le le_add_self⟩
              obtain ⟨hc_ot, hc_top, hc_sub, hc_lt⟩ := hG2_lt tx htx_ot htx_top htx_sub c hc
              exact (val2_strictMono_iff hc_ot htx_ot hc_top htx_top hc_sub htx_sub).mpr hc_lt
            exact ⟨[.D (.fin 2) tx], ⟨htx_otp2, trivial, fun _ h => by simp at h⟩,
              ⟨⟨(OrdIdx.fin_lt_fin 2 3).2 (by omega), htx_top⟩, trivial⟩,
              ⟨htx_all, trivial⟩, trivial, ⟨htx_safe, trivial⟩,
              by simp [val2Hi, htx_val]⟩
          -- Now build `RepLt` for `ω ^ x`:
          have hRepLt_exp : ∃ t : Term, IsOT t ∧ Term.TopSubscriptsLt (.fin 3) t ∧
              AllD0Lt B t ∧ Term.G1Safe b t ∧ val2 t = ω ^ x := by
            by_cases hx_lt : x < b
            · exact hRepLt_lt (ω ^ x) (pow hb_E hx_lt) (GenHull.exp hx.to_genHull0)
            · have hx_ge : ΩN 2 ≤ x := by
                by_contra hlt2
                exact hx_lt (genHull_level1_inter_Iio_omega2 hb_E hx.to_genHull1 (not_le.mp hlt2))
              have hge_tx : ΩN 2 ≤ val2 tx := htx_val.symm ▸ hx_ge
              obtain ⟨u, hu_ot, hu_top, hu_all, hu_safe, hu_val⟩ :=
                rep_exp_ge_omega2_g1Safe htx_ot htx_top htx_all htx_sub htx_safe hge_tx
              exact ⟨u, hu_ot, hu_top, hu_all, hu_safe, hu_val.trans (by rw [htx_val])⟩
          exact ⟨hRepLt_exp, hRepD2_exp⟩
      -- Apply `hHull1_both` to `1 + γ'`:
      have h1_in : Hull1In0 a b 1 := by
        have h0_lt : (0 : O) < b := hb_pos
        have h0_h : GenHull [ΩN 2] (fsN 2 0) a 0 := .old ha_pos
        simpa [opow_zero] using Hull1In0.exp (Hull1In0.old h0_lt h0_h)
      obtain ⟨_, ⟨hi, hhi_ot, hhi_top, hhi_all, hhi_d2, hhi_safe, hhi_val⟩⟩ :=
        hHull1_both (1 + γ') (.add h1_in hγ'_in)
      have hhi_sub := (subscriptsLt_of_topSubscriptsLt_allD0Lt hB_le).2 hi hhi_ot hhi_top hhi_all
      have hhi_ne : hi ≠ [] := by
        intro hnil; rw [hnil] at hhi_val
        have h1_pos : (0 : O) < 1 + γ' := (zero_lt_one).trans_le le_self_add
        exact h1_pos.ne hhi_val
      have hhi_hasD2 : hasD2 hi = true := by
        cases h_eq : hi with
        | nil => exact False.elim (hhi_ne h_eq)
        | cons w ws =>
          cases w with | D u c =>
          cases u with
          | omega => rw [h_eq] at hhi_d2; cases hhi_d2
          | fin k =>
            cases k with
            | zero => rw [h_eq] at hhi_d2; cases hhi_d2
            | succ m =>
              cases m with
              | zero => rw [h_eq] at hhi_d2; cases hhi_d2
              | succ r =>
                cases r with
                | zero => rfl
                | succ _ => rw [h_eq] at hhi_d2; cases hhi_d2
      have hhi_lo : val2Lo hi = 0 := by
        have haux : ∀ l : Term, AllD2 l → val2Lo l = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons w ws ihw =>
            cases w with | D u c =>
            cases u with
            | omega => cases hl
            | fin k =>
              cases k with
              | zero => cases hl
              | succ m =>
                cases m with
                | zero => cases hl
                | succ r =>
                  cases r with
                  | zero => simpa [val2Lo] using ihw hl
                  | succ _ => cases hl
        exact haux hi hhi_d2
      have hhi_otp : IsOTP (.D (.fin 1) hi) :=
        isOTP_D1_of_allD2_g1Safe hhi_ot hhi_top hhi_sub hhi_d2 hhi_ne
          (hγ'_eq.symm ▸ hhi_safe) hhi_val
      refine ⟨[.D (.fin 1) hi], ⟨hhi_otp, trivial, fun _ h => by simp at h⟩,
        ⟨⟨(OrdIdx.fin_lt_fin 1 3).2 (by omega), hhi_top⟩, trivial⟩,
        ⟨hhi_all, trivial⟩, ?_⟩
      simp only [val2, add_zero, val2P, hhi_hasD2, ↓reduceIte, hhi_lo, add_zero, hhi_val]
      have hsub : (1 + γ') - 1 = γ' := by
        rw [Ordinal.add_sub_cancel]
      rw [hsub, hγ'_eq]
      exact (psiN_spec 2 1 γ).2.2.e

end Val2Surj

/-! ### Section 5: 2-Cardinal Reflection Lower Bound `psiN 2 0 (capN 2) ≤ index (level 3)` -/

section ReflectionLowerBound2

theorem subscriptsLt_lt_D4 {w : Term} (hw : Term.SubscriptsLt (.fin 4) w) :
    TLT w [.D (.fin 4) []] := by
  cases w with
  | nil => exact TLT_nil_cons _ _
  | cons x xs =>
    cases x with | D u a =>
    exact (TLT_cons_cons _ _ _ _).2 (Or.inl ((PLT_iff _ _ _ _).2 (Or.inl hw.1.1)))

/-- Every `D_0 w` whose argument `w` ends in `D_3 s` (with `SubscriptsLt (.fin 4) w` and
`TopSubscriptsLt (.fin 3) s`) reflects `val2 s` in the 2-cardinal collapsing hierarchy
`GenReflect [ΩN 2] (fsN 2 0)`. -/
theorem reflect_of_ends_D3 :
    ∀ (u : O) (w s : Term)
      (hw_ot : IsOT w) (hw_sub : Term.SubscriptsLt (.fin 4) w)
      (hw_otp : IsOTP (.D (.fin 0) w))
      (hs_ot : IsOT s) (hs_top : Term.TopSubscriptsLt (.fin 3) s)
      (hs_sub : Term.SubscriptsLt (.fin 4) s)
      (hw_ends : ∃ pre : Term, w = pre ++ [.D (.fin 3) s])
      (hval_s : val2 s = u),
      GenReflect [ΩN 2] (fsN 2 0)
        (index ⟨[.D (.fin 0) w], ⟨hw_otp, trivial, fun _ h => by simp at h⟩,
          subscriptsLt_fin_lt_omegaCut hw_sub⟩) u := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro w s hw_ot hw_sub hw_otp hs_ot hs_top hs_sub hw_ends hval_s
    obtain ⟨pre, hw_eq⟩ := hw_ends
    have hw_ot1 : IsOT [.D (.fin 0) w] := ⟨hw_otp, trivial, fun _ h => by simp at h⟩
    have hw_lt1 : TLT [.D (.fin 0) w] omegaCut := subscriptsLt_fin_lt_omegaCut hw_sub
    have hw_ne : w ≠ [] := by rw [hw_eq]; simp
    have hw_pos : ∀ z ∈ w, OrdIdx.fin 0 < z.ord := by
      intro z hz
      have hlast_le : PLE (.D (.fin 3) s) z := by
        have haux : ∀ l : Term, IsOT l → ∀ last : PTerm, l.getLast? = some last →
            ∀ a ∈ l, PLE last a := by
          intro l
          induction l with
          | nil => intro _ _ h; simp at h
          | cons a as iha =>
            intro hl last hlast b hb
            cases as with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast
              simp only [List.mem_singleton] at hb
              rw [hb, hlast]; exact PLE_refl last
            | cons c cs =>
              rw [List.getLast?_cons_cons] at hlast
              rcases List.mem_cons.mp hb with rfl | hbs
              · exact PLE_trans (iha hl.2.1 last hlast c List.mem_cons_self)
                  (hl.2.2 c List.mem_cons_self)
              · exact iha hl.2.1 last hlast b hbs
        have hgl : w.getLast? = some (.D (.fin 3) s) := by rw [hw_eq]; simp
        exact haux w hw_ot (.D (.fin 3) s) hgl z hz
      have h03 : OrdIdx.fin 0 < OrdIdx.fin 3 := (OrdIdx.fin_lt_fin 0 3).2 (by omega)
      cases z with | D v a =>
      rcases hlast_le with h1 | h2
      · rw [PLT_iff] at h1
        rcases h1 with hlt | ⟨rfl, _⟩
        · exact OrdIdx.lt_trans h03 hlt
        · exact h03
      · injection h2 with hv _; rw [← hv]; exact h03
    have hE : E (index ⟨[.D (.fin 0) w], hw_ot1, hw_lt1⟩) :=
      E_index_D0_of_pos_tail hw_ne hw_pos hw_ot1 hw_lt1
    have hw_le_D4 : TLE w [.D (.fin 4) []] := Or.inl (subscriptsLt_lt_D4 hw_sub)
    have hw_le_l3 : TLE [.D (.fin 0) w] [.D (.fin 0) [.D (.fin 4) []]] :=
      Or.inl ((TLT_cons_cons _ _ _ _).2
        (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, subscriptsLt_lt_D4 hw_sub⟩))))
    rw [GenReflect]
    refine ⟨hE, fun u' hu'_lt hu'_hull x hx => ?_⟩
    obtain ⟨s', hs'_ot, hs'_top, hs'_all, hs'_val⟩ :=
      val2_surj_hull hw_ot1 hw_lt1 hw_le_D4 hE u' hu'_hull
    have hs'_sub : Term.SubscriptsLt (.fin 4) s' :=
      (subscriptsLt_of_topSubscriptsLt_allD0Lt hw_le_D4).2 s' hs'_ot hs'_top hs'_all
    have hs'_lt_s : TLT s' s :=
      (val2_strictMono_iff hs'_ot hs_ot hs'_top hs_top hs'_sub hs_sub).mpr
        (by rw [hs'_val, hval_s]; exact hu'_lt)
    have hp_lt : PLT (.D (.fin 3) s') (.D (.fin 3) s) :=
      (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hs'_lt_s⟩)
    obtain ⟨w', hw'_ot, hw'_sub, hw'_otp, hw'_ends, hx_lt_b, hb_lt_a⟩ :=
      step_witness_D_succ (N := 2)
        (hB_ot := hw_ot1) (hB_lt := hw_lt1) (hB_le := hw_le_l3)
        (hB_ends := ⟨pre, .D (.fin 3) s, hw_eq, hp_lt⟩)
        (hs'_ot := hs'_ot) (hs'_top := hs'_top) (hs'_all := hs'_all) (hx := hx)
    exact ⟨_, hx_lt_b, hb_lt_a,
      ih u' hu'_lt w' s' hw'_ot hw'_sub hw'_otp hs'_ot hs'_top hs'_sub hw'_ends hs'_val⟩

/-- `index (level 3)` reflects `capN 2` (`ε_(Ω₂ + 1)`) in the 2-cardinal collapsing hierarchy
`GenReflect [ΩN 2] (fsN 2 0)`. -/
theorem reflect_level3_capN2 : GenReflect [ΩN 2] (fsN 2 0) (index (level 3)) (capN 2) := by
  have hE : E (index (level 3)) := E_index_level 3
  have hl3_ot : IsOT [.D (.fin 0) [.D (.fin 4) []]] := (level 3).2.1
  have hl3_lt : TLT [.D (.fin 0) [.D (.fin 4) []]] omegaCut := (level 3).2.2
  rw [GenReflect]
  refine ⟨hE, fun u _ hu_hull x hx => ?_⟩
  obtain ⟨s, hs_ot, hs_top, hs_all, hs_val⟩ :=
    val2_surj_hull hl3_ot hl3_lt (Or.inr rfl) hE u hu_hull
  have hs_sub : Term.SubscriptsLt (.fin 4) s :=
    (subscriptsLt_of_topSubscriptsLt_allD0Lt (Or.inr rfl)).2 s hs_ot hs_top hs_all
  have hp_lt : PLT (.D (.fin 3) s) (.D (.fin 4) []) :=
    (PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin 3 4).2 (by omega)))
  obtain ⟨w', hw'_ot, hw'_sub, hw'_otp, hw'_ends, hx_lt_b, hb_lt_a⟩ :=
    step_witness_D_succ (N := 2)
      (hB_ot := hl3_ot) (hB_lt := hl3_lt) (hB_le := Or.inr rfl)
      (hB_ends := ⟨[], .D (.fin 4) [], rfl, hp_lt⟩)
      (hs'_ot := hs_ot) (hs'_top := hs_top) (hs'_all := hs_all) (hx := hx)
  exact ⟨_, hx_lt_b, hb_lt_a,
    reflect_of_ends_D3 u w' s hw'_ot hw'_sub hw'_otp hs_ot hs_top hs_sub hw'_ends hs_val⟩

/-- **Main 2-cardinal Buchholz lower bound:**
`psiN 2 0 (capN 2) ≤ index (level 3)`. -/
theorem psiN_two_le_index_level3 : psiN 2 0 (capN 2) ≤ index (level 3) :=
  genPsi_le (by simpa [baseN] using ep (E_index_level 3)) reflect_level3_capN2

/-- **Two-sided sandwich for `psiN 2 0 (capN 2)`:**
`index (level 2) ≤ psiN 2 0 (capN 2) ≤ index (level 3) < DotBuchholzReference.O`. -/
theorem index_level2_le_psiN_two_le_index_level3 :
    index (level 2) ≤ psiN 2 0 (capN 2) ∧
    psiN 2 0 (capN 2) ≤ index (level 3) ∧
    index (level 3) < DotBuchholzReference.O :=
  ⟨index_level_le_psiN (N := 2) (by omega),
   psiN_two_le_index_level3,
   Ordinal.typein_lt_type CutLt (level 3)⟩

end ReflectionLowerBound2

/-! ### Section 6: Axiom Audit -/

#print axioms exists_hull_mem_eq_psiN
#print axioms exists_hull1In0_normalForm
#print axioms step_witness_D_succ
#print axioms val2_strictMono
#print axioms val2_surj_hull
#print axioms reflect_of_ends_D3
#print axioms reflect_level3_capN2
#print axioms psiN_two_le_index_level3
#print axioms index_level2_le_psiN_two_le_index_level3

end LogicUnity.CrossRepo.ConeBuchholzLevel2Lower

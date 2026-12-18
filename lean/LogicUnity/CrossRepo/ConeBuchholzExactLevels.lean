import LogicUnity.CrossRepo.ConeBuchholzLevels
import LogicUnity.CrossRepo.ConeBuchholzLower
import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import R1Calculator

/-!
# CONE: Exact Uniform Multi-Cardinal Buchholz Calibration of All Cut Levels

Advances `ROADMAP.md` Active target `CONE` (`DotBuchholzReferenceCompare.calibration_cut_iff`,
A-R1524) by proving the **exact** multi-cardinal Buchholz (1986) collapsing calibration of
every Carlson–Buchholz cut level `DotBuchholzReference.level M` (`M : ℕ`):

1. **Uniform Buchholz collapsing functions `(bCl M, bPsi M)`** over the regular cardinals
   `Ω_1, ..., Ω_{M+1}` for every `M : ℕ`, defined simultaneously by transfinite recursion
   (`WellFounded.fix`) unconditionally in ZFC:
   - `ΩB v ≤ bPsi M α v < ΩN (v + 1)` via cardinality bound `#{x | bCl M α v x} < lift ℵ_{v+1}`,
   - `bPsi_isPrincipal_add`: every `bPsi M α v` is additively principal,
   - `bCl_inter_lt_eq`: `bCl M α v ∩ Iio (ΩN (v + 1)) = Iio (bPsi M α v)`,
   - `bPsi_strictMono_normal`: strict monotonicity on normal arguments (`β ∈ bCl M β v`),
   - `bPsi_lt_capN`: `α < capN M → bPsi M α u < capN M`.
2. **Additive principal decomposition and `bCl` inversion** (`bCl_principal_mem`, `bPsi_mem_bCl_imp`):
   every principal summand of `x ∈ bCl M α v` lies in `bCl M α v`, and
   `bPsi M β u ∈ bCl M α v` (with `v ≤ u`, `β ∈ bCl M β u`) implies `β < α ∧ β ∈ bCl M α v`.
3. **Exact semantic isomorphism for every level `M : ℕ`**:
   - `oM_strictMono`: strict monotonicity of the Buchholz evaluator `oM M` on `IsOTBelow (.fin (M + 1))`,
   - `oM_mem_bCl_iff`: `bCl M α v (oM M t) ↔ ∀ c ∈ Term.G (.fin v.val) t, oM M c < α`,
   - `levelOrderIso M : {a : Cut // CutLt a (level M)} ≃o Set.Iio (bPsi M (capN M) 0)`,
   - `index_level_eq_bPsi (M : ℕ) : index (level M) = bPsi M (capN M) 0`,
   - `O_eq_iSup_bPsi : O = ⨆ n : ℕ, bPsi n (capN n) 0`,
   - `bPsi_zero_eq_epsilon0 : bPsi 0 (capN 0) 0 = ε_ 0`,
   - `bPsi_one_eq_howard : bPsi 1 (capN 1) 0 = howardThreshold`,
   - `bPsi_le_psiN (hM : 1 ≤ M) : bPsi M (capN M) 0 ≤ psiN M 0 (capN M)`.
-/

namespace LogicUnity.CrossRepo.ConeBuchholzExactLevels

open Ordinal Order Cardinal
open LogicUnity.CrossRepo.DotBuchholzReferenceSource
open LogicUnity.CrossRepo.DotBuchholzReference
open LogicUnity.CrossRepo.ConeBuchholzLevels (cutLt_level_iff_subscriptsLt index_level_zero
  index_level_one_le_howard)
open LogicUnity.CrossRepo.ConeBuchholzLower (index_lt_iff index_le_iff index_injective
  index_surj isOT_append isOT_prefix isOT_suffix dropLt dropLt_spec termAdd
  howardThreshold_le_index_level1)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal (ΩN baseN capN omegaN_strictMono omegaN_pos
  omegaN_zero omega0_lt_omegaN_succ baseN_lt_omegaN_succ aleph_succ_isRegular
  aleph0_lt_aleph_succ lt_omegaN_iff_card_lt omegaN_succ_add psiN index_level_le_psiN)
open LogicUnity.CrossRepo (howardThreshold)
open scoped Ordinal Cardinal

abbrev Ord0 := Ordinal.{0}

/-! ### Section 1: Buchholz's (1986) Multi-Cardinal Collapsing Functions `(bCl M, bPsi M)` -/

section BuchholzPsi

/-- Buchholz base ordinal: `ΩB 0 = 1`, `ΩB (k + 1) = ω_{k+1}`. -/
noncomputable def ΩB : ℕ → Ord0
  | 0 => 1
  | k + 1 => ΩN (k + 1)

theorem omegaB_pos (k : ℕ) : (0 : Ord0) < ΩB k := by
  cases k with
  | zero => exact zero_lt_one
  | succ k => exact omegaN_pos (k + 1)

theorem omegaB_strictMono : StrictMono ΩB := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 hab)
    | succ b => exact one_lt_omega0.trans (omega0_lt_omegaN_succ b)
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ hab)
    | succ b => exact omegaN_strictMono hab

theorem omegaB_mono : Monotone ΩB := omegaB_strictMono.monotone

theorem omegaB_lt_omegaN_succ (k : ℕ) : ΩB k < ΩN (k + 1) := by
  cases k with
  | zero => exact one_lt_omega0.trans (omega0_lt_omegaN_succ 0)
  | succ k => exact omegaN_strictMono (Nat.lt_succ_self (k + 1))

theorem omegaN_succ_le_omegaB {u v : ℕ} (huv : u < v) : ΩN (u + 1) ≤ ΩB v := by
  cases v with
  | zero => exact False.elim (Nat.not_lt_zero _ huv)
  | succ v =>
    change ΩN (u + 1) ≤ ΩN (v + 1)
    exact omegaN_strictMono.monotone (Nat.succ_le_succ (Nat.lt_succ_iff.mp huv))

/-- One-step inductive closure `C_v(α)` given `ψ` and `C` at all ordinals `β < α`. -/
inductive bClStep (M : ℕ) (α : Ord0)
    (ψ_prev : ∀ β < α, Fin (M + 1) → Ord0)
    (C_prev : ∀ β < α, Fin (M + 1) → Ord0 → Prop)
    (v : Fin (M + 1)) : Ord0 → Prop
  | old {x : Ord0} : x < ΩB v.val → bClStep M α ψ_prev C_prev v x
  | add {x y : Ord0} : bClStep M α ψ_prev C_prev v x → bClStep M α ψ_prev C_prev v y →
      bClStep M α ψ_prev C_prev v (x + y)
  | psi {u : Fin (M + 1)} {β : Ord0} (hβα : β < α) :
      bClStep M α ψ_prev C_prev v β →
      C_prev β hβα u β →
      bClStep M α ψ_prev C_prev v (ψ_prev β hβα u)

/-- Simultaneous transfinite definition of `(bCl M α, bPsi M α)`. -/
noncomputable def bPair (M : ℕ) : Ord0 → (Fin (M + 1) → Ord0 → Prop) × (Fin (M + 1) → Ord0) :=
  WellFounded.fix wellFounded_lt fun α ih =>
    let C : Fin (M + 1) → Ord0 → Prop :=
      bClStep M α (fun β hβα => (ih β hβα).2) (fun β hβα => (ih β hβα).1)
    (C, fun v => sInf {ξ : Ord0 | ¬ C v ξ})

/-- Buchholz closure set `C_v(α)` for level parameter `M`. -/
def bCl (M : ℕ) (α : Ord0) (v : Fin (M + 1)) (x : Ord0) : Prop :=
  (bPair M α).1 v x

/-- Buchholz collapsing function `ψ_v(α)` for level parameter `M`. -/
noncomputable def bPsi (M : ℕ) (α : Ord0) (v : Fin (M + 1)) : Ord0 :=
  (bPair M α).2 v

theorem bCl_eq (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    bCl M α v = bClStep M α (fun β _ => bPsi M β) (fun β _ => bCl M β) v := by
  unfold bCl bPsi bPair
  rw [WellFounded.fix_eq]

theorem bPsi_eq (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    bPsi M α v = sInf {ξ : Ord0 | ¬ bCl M α v ξ} := by
  unfold bPsi bCl bPair
  rw [WellFounded.fix_eq]

theorem bCl_old {M : ℕ} {α : Ord0} {v : Fin (M + 1)} {x : Ord0} (hx : x < ΩB v.val) :
    bCl M α v x := by
  rw [bCl_eq]; exact .old hx

theorem bCl_zero {M : ℕ} {α : Ord0} {v : Fin (M + 1)} : bCl M α v 0 :=
  bCl_old (omegaB_pos v.val)

theorem bCl_add {M : ℕ} {α : Ord0} {v : Fin (M + 1)} {x y : Ord0}
    (hx : bCl M α v x) (hy : bCl M α v y) : bCl M α v (x + y) := by
  rw [bCl_eq] at hx hy ⊢; exact .add hx hy

theorem bCl_psi {M : ℕ} {α β : Ord0} {v u : Fin (M + 1)}
    (hβα : β < α) (hβv : bCl M α v β) (hβu : bCl M β u β) :
    bCl M α v (bPsi M β u) := by
  rw [bCl_eq] at hβv ⊢; exact .psi hβα hβv hβu

theorem bCl_rec {M : ℕ} {α : Ord0} {v : Fin (M + 1)} {P : Ord0 → Prop}
    (hold : ∀ {x}, x < ΩB v.val → P x)
    (hadd : ∀ {x y}, bCl M α v x → bCl M α v y → P x → P y → P (x + y))
    (hpsi : ∀ {u : Fin (M + 1)} {β : Ord0}, β < α → bCl M α v β → bCl M β u β →
      P β → P (bPsi M β u))
    {x : Ord0} (hx : bCl M α v x) : P x := by
  rw [bCl_eq] at hx
  induction hx with
  | old h => exact hold h
  | add hx hy ihx ihy => exact hadd (by rwa [bCl_eq]) (by rwa [bCl_eq]) ihx ihy
  | psi hβα hβv hβu ihβ => exact hpsi hβα (by rwa [bCl_eq]) hβu ihβ

/-! #### Cardinality bound and basic properties of `bCl` and `bPsi` -/

private noncomputable def bStage (M : ℕ) (α : Ord0) (v : Fin (M + 1)) : ℕ → Set Ord0
  | 0 => Set.Iio (ΩB v.val)
  | n + 1 =>
    bStage M α v n ∪
    ((fun p : Ord0 × Ord0 => p.1 + p.2) '' (bStage M α v n ×ˢ bStage M α v n)) ∪
    ⋃ u : Fin (M + 1), (fun β => bPsi M β u) '' bStage M α v n

private theorem bStage_mono (M : ℕ) (α : Ord0) (v : Fin (M + 1)) {m n : ℕ} (h : m ≤ n) :
    bStage M α v m ⊆ bStage M α v n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (Set.subset_union_left.trans Set.subset_union_left)

private theorem bCl_subset_iUnion_bStage (M : ℕ) (α : Ord0) (v : Fin (M + 1)) {x : Ord0}
    (hx : bCl M α v x) : ∃ n : ℕ, x ∈ bStage M α v n := by
  refine bCl_rec (M := M) (α := α) (v := v) (P := fun x => ∃ n : ℕ, x ∈ bStage M α v n) ?_ ?_ ?_ hx
  · intro x hx; exact ⟨0, hx⟩
  · intro x y _ _ ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n + 1, Or.inl (Or.inr ⟨(x, y), ⟨?_, ?_⟩, rfl⟩)⟩
    · exact bStage_mono M α v (le_max_left m n) hm
    · exact bStage_mono M α v (le_max_right m n) hn
  · intro u β _ _ _ ⟨n, hn⟩
    exact ⟨n + 1, Or.inr (Set.mem_iUnion.mpr ⟨u, β, hn, rfl⟩)⟩

private theorem mk_bStage_lt (M : ℕ) (α : Ord0) (v : Fin (M + 1)) (n : ℕ) :
    #(bStage M α v n) < Cardinal.lift.{1, 0} (ℵ_ ((v.val + 1 : ℕ) : Ord0)) := by
  set κ : Cardinal.{1} := Cardinal.lift.{1, 0} (ℵ_ ((v.val + 1 : ℕ) : Ord0))
  have hκ_inf : ℵ₀ ≤ κ := by
    have h0 : (ℵ₀ : Cardinal.{0}) < ℵ_ ((v.val + 1 : ℕ) : Ord0) := aleph0_lt_aleph_succ v.val
    exact (Cardinal.lift_aleph0.{1, 0} ▸ Cardinal.lift_le.mpr h0.le)
  induction n with
  | zero =>
    change #(Set.Iio (ΩB v.val)) < κ
    rw [Cardinal.mk_Iio_ordinal]
    exact Cardinal.lift_lt.mpr (lt_omegaN_iff_card_lt.mp (omegaB_lt_omegaN_succ v.val))
  | succ n ih =>
    have h1 : #((fun p : Ord0 × Ord0 => p.1 + p.2) '' (bStage M α v n ×ˢ bStage M α v n)) < κ := by
      calc #((fun p : Ord0 × Ord0 => p.1 + p.2) '' (bStage M α v n ×ˢ bStage M α v n))
          ≤ #(bStage M α v n ×ˢ bStage M α v n) := Cardinal.mk_image_le
        _ = #(bStage M α v n) * #(bStage M α v n) := by
            rw [Cardinal.mk_congr (Equiv.Set.prod _ _), Cardinal.mk_prod]
            simp
        _ < κ := Cardinal.mul_lt_of_lt hκ_inf ih ih
    have h2 : #(⋃ u : Fin (M + 1), (fun β => bPsi M β u) '' bStage M α v n) < κ := by
      have hfin : #(ULift.{1} (Fin (M + 1))) < κ := by
        rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
        exact (Cardinal.natCast_lt_aleph0 (n := M + 1)).trans_le hκ_inf
      have hle_sum : #(⋃ u : Fin (M + 1), (fun β => bPsi M β u) '' bStage M α v n) ≤
          #(ULift.{1} (Fin (M + 1))) * #(bStage M α v n) := by
        have heq : (⋃ u : Fin (M + 1), (fun β => bPsi M β u) '' bStage M α v n) =
            ⋃ u : ULift.{1} (Fin (M + 1)), (fun β => bPsi M β u.down) '' bStage M α v n := by
          ext y; simp
        rw [heq]
        calc #(⋃ u : ULift.{1} (Fin (M + 1)), (fun β => bPsi M β u.down) '' bStage M α v n)
            ≤ Cardinal.sum (fun u : ULift.{1} (Fin (M + 1)) =>
                #((fun β => bPsi M β u.down) '' bStage M α v n)) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : ULift.{1} (Fin (M + 1)) => #(bStage M α v n)) :=
              Cardinal.sum_le_sum _ _ (fun _ => Cardinal.mk_image_le)
          _ = #(ULift.{1} (Fin (M + 1))) * #(bStage M α v n) := by
              rw [Cardinal.sum_const]; simp
      exact hle_sum.trans_lt (Cardinal.mul_lt_of_lt hκ_inf hfin ih)
    set S1 : Set Ord0 := bStage M α v n
    set S2 : Set Ord0 := (fun p : Ord0 × Ord0 => p.1 + p.2) '' (bStage M α v n ×ˢ bStage M α v n)
    set S3 : Set Ord0 := ⋃ u : Fin (M + 1), (fun β => bPsi M β u) '' bStage M α v n
    calc #(S1 ∪ S2 ∪ S3 : Set Ord0)
        ≤ #(S1 ∪ S2 : Set Ord0) + #S3 := Cardinal.mk_union_le _ _
      _ ≤ (#S1 + #S2) + #S3 := add_le_add (Cardinal.mk_union_le _ _) le_rfl
      _ < κ := Cardinal.add_lt_of_lt hκ_inf (Cardinal.add_lt_of_lt hκ_inf ih h1) h2

theorem mk_bCl_lt (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    #({x : Ord0 | bCl M α v x} : Set Ord0) <
      Cardinal.lift.{1, 0} (ℵ_ ((v.val + 1 : ℕ) : Ord0)) := by
  set κ : Cardinal.{1} := Cardinal.lift.{1, 0} (ℵ_ ((v.val + 1 : ℕ) : Ord0))
  have hsub : ({x : Ord0 | bCl M α v x} : Set Ord0) ⊆
      ⋃ n : ULift.{1} ℕ, bStage M α v n.down := fun x hx => by
    obtain ⟨n, hn⟩ := bCl_subset_iUnion_bStage M α v hx
    exact Set.mem_iUnion.mpr ⟨ULift.up n, hn⟩
  have hreg : κ.IsRegular := (aleph_succ_isRegular v.val).lift
  have hnat_lt : #(ULift.{1} ℕ) < κ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_aleph0.{1, 0} ▸ Cardinal.lift_lt.mpr (aleph0_lt_aleph_succ v.val)
  have hsup : (⨆ n : ULift.{1} ℕ, #(bStage M α v n.down)) < κ := by
    apply Cardinal.lift_iSup_lt_of_lt_cof_ord
    · simpa [hreg.cof_ord] using hnat_lt
    · intro n; exact mk_bStage_lt M α v n.down
  have hκ_inf : ℵ₀ ≤ κ := by
    have h0 : (ℵ₀ : Cardinal.{0}) < ℵ_ ((v.val + 1 : ℕ) : Ord0) := aleph0_lt_aleph_succ v.val
    exact (Cardinal.lift_aleph0.{1, 0} ▸ Cardinal.lift_le.mpr h0.le)
  calc #({x : Ord0 | bCl M α v x} : Set Ord0)
      ≤ #(⋃ n : ULift.{1} ℕ, bStage M α v n.down) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(ULift.{1} ℕ) * ⨆ n : ULift.{1} ℕ, #(bStage M α v n.down) := Cardinal.mk_iUnion_le _
    _ < κ := Cardinal.mul_lt_of_lt hκ_inf hnat_lt hsup

theorem bCl_not_all_lt_omegaN (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    ∃ ξ < ΩN (v.val + 1), ¬ bCl M α v ξ := by
  by_contra h
  push Not at h
  have hsub : Set.Iio (ΩN (v.val + 1)) ⊆ {x : Ord0 | bCl M α v x} := fun ξ hξ => h ξ hξ
  have hle : #(Set.Iio (ΩN (v.val + 1))) ≤ #({x : Ord0 | bCl M α v x} : Set Ord0) :=
    Cardinal.mk_le_mk_of_subset hsub
  rw [Cardinal.mk_Iio_ordinal, ΩN, Ordinal.card_omega] at hle
  exact (hle.trans_lt (mk_bCl_lt M α v)).false

theorem bPsi_not_mem_bCl (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    ¬ bCl M α v (bPsi M α v) := by
  rw [bPsi_eq]
  obtain ⟨ξ, _, hξ⟩ := bCl_not_all_lt_omegaN M α v
  exact csInf_mem (s := {ξ : Ord0 | ¬ bCl M α v ξ}) ⟨ξ, hξ⟩

theorem bCl_of_lt_bPsi {M : ℕ} {α : Ord0} {v : Fin (M + 1)} {x : Ord0}
    (hx : x < bPsi M α v) : bCl M α v x := by
  by_contra hnot
  rw [bPsi_eq] at hx
  exact (csInf_le' (s := {ξ : Ord0 | ¬ bCl M α v ξ}) hnot).not_gt hx

theorem bPsi_le_of_not_mem {M : ℕ} {α : Ord0} {v : Fin (M + 1)} {ξ : Ord0}
    (hξ : ¬ bCl M α v ξ) : bPsi M α v ≤ ξ := by
  rw [bPsi_eq]
  exact csInf_le' hξ

theorem omegaB_le_bPsi (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    ΩB v.val ≤ bPsi M α v := by
  by_contra h
  push Not at h
  exact bPsi_not_mem_bCl M α v (bCl_old h)

theorem bPsi_pos (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    (0 : Ord0) < bPsi M α v :=
  (omegaB_pos v.val).trans_le (omegaB_le_bPsi M α v)

theorem bPsi_lt_omegaN_succ (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    bPsi M α v < ΩN (v.val + 1) := by
  obtain ⟨ξ, hξlt, hξnot⟩ := bCl_not_all_lt_omegaN M α v
  exact (bPsi_le_of_not_mem hξnot).trans_lt hξlt

theorem bCl_mono_alpha {M : ℕ} {α₁ α₂ : Ord0} (hα : α₁ ≤ α₂) {v : Fin (M + 1)} {x : Ord0}
    (hx : bCl M α₁ v x) : bCl M α₂ v x := by
  refine bCl_rec (M := M) (α := α₁) (v := v) ?_ ?_ ?_ hx
  · intro x hx; exact bCl_old hx
  · intro x y _ _ ihx ihy; exact bCl_add ihx ihy
  · intro u β hβα _ hβu ihβ; exact bCl_psi (hβα.trans_le hα) ihβ hβu

theorem bCl_mono_v {M : ℕ} {α : Ord0} {v₁ v₂ : Fin (M + 1)} (hv : v₁ ≤ v₂) {x : Ord0}
    (hx : bCl M α v₁ x) : bCl M α v₂ x := by
  refine bCl_rec (M := M) (α := α) (v := v₁) ?_ ?_ ?_ hx
  · intro x hx; exact bCl_old (hx.trans_le (omegaB_mono hv))
  · intro x y _ _ ihx ihy; exact bCl_add ihx ihy
  · intro u β hβα _ hβu ihβ; exact bCl_psi hβα ihβ hβu

theorem bPsi_mono_alpha {M : ℕ} {α₁ α₂ : Ord0} (hα : α₁ ≤ α₂) (v : Fin (M + 1)) :
    bPsi M α₁ v ≤ bPsi M α₂ v :=
  bPsi_le_of_not_mem fun h => bPsi_not_mem_bCl M α₂ v (bCl_mono_alpha hα h)

theorem bPsi_isPrincipal_add (M : ℕ) (α : Ord0) (v : Fin (M + 1)) :
    Ordinal.IsPrincipal (· + ·) (bPsi M α v) := by
  intro x y hx hy
  by_contra hge
  push Not at hge
  have hxle : x ≤ bPsi M α v := hx.le
  set z := bPsi M α v - x
  have hxz : x + z = bPsi M α v := Ordinal.add_sub_cancel_of_le hxle
  have hzlt : z < bPsi M α v := by
    have hzle : z ≤ y := by
      rw [← add_le_add_iff_left x, hxz]
      exact hge
    exact hzle.trans_lt hy
  have hmem : bCl M α v (bPsi M α v) := by
    rw [← hxz]
    exact bCl_add (bCl_of_lt_bPsi hx) (bCl_of_lt_bPsi hzlt)
  exact bPsi_not_mem_bCl M α v hmem

/-- Buchholz (1986) Lemma 2 / Theorem 1: `bCl M α v ∩ Iio (ΩN (v + 1)) = Iio (bPsi M α v)`. -/
theorem bCl_inter_lt_eq {M : ℕ} {α : Ord0} {v : Fin (M + 1)} {x : Ord0}
    (hx : bCl M α v x) (hlt : x < ΩN (v.val + 1)) : x < bPsi M α v := by
  refine bCl_rec (M := M) (α := α) (v := v)
    (P := fun x => x < ΩN (v.val + 1) → x < bPsi M α v) ?_ ?_ ?_ hx hlt
  · intro x hx _; exact hx.trans_le (omegaB_le_bPsi M α v)
  · intro x y _ _ ihx ihy hxy
    exact bPsi_isPrincipal_add M α v
      (ihx (le_self_add.trans_lt hxy))
      (ihy (le_add_self.trans_lt hxy))
  · intro u β hβα hβv hβu _ hlt_psi
    have huv : u.val ≤ v.val := by
      by_contra hgt
      push Not at hgt
      have h1 : ΩN (v.val + 1) ≤ ΩB u.val := omegaN_succ_le_omegaB hgt
      exact (h1.trans (omegaB_le_bPsi M β u)).not_gt hlt_psi
    rcases huv.lt_or_eq with hlt_uv | heq_uv
    · exact (bPsi_lt_omegaN_succ M β u).trans_le
        ((omegaN_succ_le_omegaB hlt_uv).trans (omegaB_le_bPsi M α v))
    · have hu_eq : u = v := Fin.ext heq_uv
      subst hu_eq
      have hle : bPsi M β u ≤ bPsi M α u := bPsi_mono_alpha hβα.le u
      have hne : bPsi M β u ≠ bPsi M α u := fun heq =>
        bPsi_not_mem_bCl M α u (heq ▸ bCl_psi hβα hβv hβu)
      exact lt_of_le_of_ne hle hne

theorem bPsi_strictMono_normal {M : ℕ} {α β : Ord0} {v : Fin (M + 1)}
    (hβα : β < α) (hβv : bCl M α v β) (hβself : bCl M β v β) :
    bPsi M β v < bPsi M α v :=
  bCl_inter_lt_eq (bCl_psi hβα hβv hβself) (bPsi_lt_omegaN_succ M β v)

/-- Upper bound on the top-cardinal collapsing function: `bPsi M α ⟨M, _⟩ ≤ ω ^ (baseN M + α)`. -/
theorem bPsi_top_le_opow (M : ℕ) (α : Ord0) :
    bPsi M α ⟨M, Nat.lt_succ_self M⟩ ≤ ω ^ (baseN M + α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply bPsi_le_of_not_mem
    intro hmem
    have hlt : ∀ x, bCl M α ⟨M, Nat.lt_succ_self M⟩ x → x < ω ^ (baseN M + α) := by
      intro x hx
      refine bCl_rec (M := M) (α := α) (v := ⟨M, Nat.lt_succ_self M⟩)
        (P := fun x => x < ω ^ (baseN M + α)) ?_ ?_ ?_ hx
      · intro x hx
        cases M with
        | zero =>
          have hx0 : x = 0 := by simpa [ΩB] using hx
          rw [hx0]; exact opow_pos _ omega0_pos
        | succ m =>
          have h1 : x < baseN (m + 1) := hx
          have h2 : baseN (m + 1) ≤ ω ^ (baseN (m + 1) + α) :=
            (le_self_add (a := baseN (m + 1)) (b := α)).trans
              (Ordinal.right_le_opow _ one_lt_omega0)
          exact h1.trans_le h2
      · intro x y _ _ ihx ihy
        exact isPrincipal_add_omega0_opow (baseN M + α) ihx ihy
      · intro u β hβα _ _ _
        rcases (Nat.lt_succ_iff.mp u.isLt).lt_or_eq with hu_lt | hu_eq
        · have h1 : bPsi M β u < ΩN (u.val + 1) := bPsi_lt_omegaN_succ M β u
          have h2 : ΩN (u.val + 1) ≤ baseN M := by
            cases M with
            | zero => exact False.elim (Nat.not_lt_zero _ hu_lt)
            | succ m => exact omegaN_strictMono.monotone (Nat.succ_le_succ (Nat.lt_succ_iff.mp hu_lt))
          have h3 : baseN M ≤ ω ^ (baseN M + α) :=
            (le_self_add (a := baseN M) (b := α)).trans (Ordinal.right_le_opow _ one_lt_omega0)
          exact h1.trans_le (h2.trans h3)
        · have hu_fin : u = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hu_eq
          subst hu_fin
          exact (ih β hβα).trans_lt
            ((isNormal_opow one_lt_omega0).strictMono ((add_lt_add_iff_left (baseN M)).mpr hβα))
    exact (hlt _ hmem).false

theorem capN_isPrincipal_add (M : ℕ) : Ordinal.IsPrincipal (· + ·) (capN M) := by
  unfold capN
  split_ifs
  · rw [← Ordinal.omega0_opow_epsilon 0]
    exact Ordinal.isPrincipal_add_omega0_opow (ε_ 0)
  · rw [← Ordinal.omega0_opow_epsilon (baseN M + 1)]
    exact Ordinal.isPrincipal_add_omega0_opow (ε_ (baseN M + 1))

theorem capN_pos (M : ℕ) : (0 : Ord0) < capN M := by
  unfold capN
  split_ifs
  · exact Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 0)
  · exact Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon (baseN M + 1))

theorem bPsi_lt_capN {M : ℕ} {α : Ord0} (hα : α < capN M) (u : Fin (M + 1)) :
    bPsi M α u < capN M := by
  rcases (Nat.lt_succ_iff.mp u.isLt).lt_or_eq with hu_lt | hu_eq
  · cases M with
    | zero => exact False.elim (Nat.not_lt_zero _ hu_lt)
    | succ m =>
      have h1 : bPsi (m + 1) α u < ΩN (u.val + 1) := bPsi_lt_omegaN_succ (m + 1) α u
      have h2 : ΩN (u.val + 1) ≤ baseN (m + 1) :=
        omegaN_strictMono.monotone (Nat.succ_le_succ (Nat.lt_succ_iff.mp hu_lt))
      have h3 : baseN (m + 1) < capN (m + 1) := ConeBuchholzNCardinal.baseN_lt_capN (m + 1)
      exact h1.trans_le h2 |>.trans h3
  · have hu_fin : u = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hu_eq
    subst hu_fin
    refine (bPsi_top_le_opow M α).trans_lt ?_
    cases M with
    | zero =>
      simp only [baseN, zero_add, capN, ↓reduceIte] at hα ⊢
      calc ω ^ α < ω ^ (ε_ 0) := (isNormal_opow one_lt_omega0).strictMono hα
        _ = ε_ 0 := Ordinal.omega0_opow_epsilon 0
    | succ m =>
      have hbm : baseN (m + 1) < capN (m + 1) := ConeBuchholzNCardinal.baseN_lt_capN (m + 1)
      have hprinc : Ordinal.IsPrincipal (· + ·) (capN (m + 1)) := capN_isPrincipal_add (m + 1)
      have hcapE : ω ^ capN (m + 1) = capN (m + 1) := ConeBuchholzNCardinal.capN_E (m + 1)
      calc ω ^ (baseN (m + 1) + α)
          < ω ^ (capN (m + 1)) :=
            (isNormal_opow one_lt_omega0).strictMono (hprinc hbm hα)
        _ = capN (m + 1) := hcapE

end BuchholzPsi

/-! ### Section 2: Additive Principal Decomposition and `bCl` Inversion -/

section PrincipalDecomp

/-- A list of positive additively principal ordinals in non-increasing order. -/
def IsPrincList (ps : List Ord0) : Prop :=
  (∀ p ∈ ps, 0 < p ∧ Ordinal.IsPrincipal (· + ·) p) ∧ ps.Pairwise (· ≥ ·)

theorem princList_sum_lt {ps : List Ord0} {q : Ord0}
    (hq_pos : 0 < q) (hq : Ordinal.IsPrincipal (· + ·) q)
    (hlt : ∀ p ∈ ps, p < q) : ps.sum < q := by
  induction ps with
  | nil => simpa using hq_pos
  | cons p ps ih =>
    simp only [List.sum_cons]
    exact hq (hlt p List.mem_cons_self) (ih fun r hr => hlt r (List.mem_cons_of_mem p hr))

theorem mem_le_list_sum {ps : List Ord0} {p : Ord0} (hp : p ∈ ps) : p ≤ ps.sum := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hxs
    · exact le_self_add
    · exact (ih hxs).trans le_add_self

theorem isPrincipal_add_eq_opow {p : Ord0} (hp_pos : 0 < p) (hp : Ordinal.IsPrincipal (· + ·) p) :
    p = ω ^ Ordinal.log ω p := by
  have hle : ω ^ Ordinal.log ω p ≤ p := Ordinal.opow_log_le_self ω hp_pos.ne'
  rcases hle.lt_or_eq with hlt | heq
  · have hlt2 : p < ω ^ (Ordinal.log ω p + 1) :=
      Ordinal.lt_opow_succ_log_self one_lt_omega0 p
    have hmul : ω ^ (Ordinal.log ω p + 1) = ω ^ Ordinal.log ω p * ω := by
      rw [Ordinal.opow_add, Ordinal.opow_one]
    rw [hmul] at hlt2
    have hdiv : p / ω ^ Ordinal.log ω p < ω :=
      (Ordinal.lt_mul_iff_div_lt (opow_pos _ omega0_pos).ne').mp hlt2
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
    have hmul_le : ω ^ Ordinal.log ω p * (n : Ord0) ≤ p := by
      rw [← hn]; exact Ordinal.mul_div_le p _
    have hrem_lt : p % ω ^ Ordinal.log ω p < ω ^ Ordinal.log ω p :=
      Ordinal.mod_lt p (opow_pos _ omega0_pos).ne'
    have hdecomp : ω ^ Ordinal.log ω p * (n : Ord0) + p % ω ^ Ordinal.log ω p = p := by
      rw [← hn]; exact Ordinal.div_add_mod p _
    have hmul_lt : ∀ k : ℕ, ω ^ Ordinal.log ω p * (k : Ord0) < p := by
      intro k
      induction k with
      | zero => simpa using hp_pos
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one]
        exact hp ihk hlt
    have hsum_lt : ω ^ Ordinal.log ω p * (n : Ord0) + p % ω ^ Ordinal.log ω p < p :=
      hp (hmul_lt n) (hrem_lt.trans hlt)
    rw [hdecomp] at hsum_lt
    exact False.elim (lt_irrefl p hsum_lt)
  · exact heq.symm

theorem exists_princ_decomp (x : Ord0) : ∃ ps : List Ord0, IsPrincList ps ∧ ps.sum = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_lt_of_le (zero_le (a := x)) with hx0 | hxpos
    · exact ⟨[], ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩, hx0⟩
    · set p : Ord0 := ω ^ Ordinal.log ω x
      have hp_pos : 0 < p := opow_pos _ omega0_pos
      have hp_princ : Ordinal.IsPrincipal (· + ·) p := isPrincipal_add_omega0_opow _
      have hp_le : p ≤ x := Ordinal.opow_log_le_self ω hxpos.ne'
      set r : Ord0 := x - p
      have hpr : p + r = x := Ordinal.add_sub_cancel_of_le hp_le
      have hr_lt : r < x := by
        by_contra hge
        push Not at hge
        have h1 : x < p * ω := by
          rw [← Ordinal.opow_one ω, ← Ordinal.opow_add]
          exact Ordinal.lt_opow_succ_log_self one_lt_omega0 x
        have h2 : p + x ≤ p + r := add_le_add le_rfl hge
        rw [hpr] at h2
        have hdiv : x / p < ω := (Ordinal.lt_mul_iff_div_lt hp_pos.ne').mp h1
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
        have hx_eq : p * (n : Ord0) + x % p = x := by
          rw [← hn]; exact Ordinal.div_add_mod x p
        have hgt : x < p + x := by
          rw [← hx_eq, ← add_assoc]
          have hrem : x % p < p := Ordinal.mod_lt x hp_pos.ne'
          have h1' : p * (n : Ord0) + x % p < p * (n : Ord0) + p :=
            (add_lt_add_iff_left _).mpr hrem
          have h2' : p * (n : Ord0) + p = p + p * (n : Ord0) := by
            have hL : p * (n : Ord0) + p = p * ((n : Ord0) + 1) := by rw [mul_add, mul_one]
            have hR : p + p * (n : Ord0) = p * (1 + (n : Ord0)) := by rw [mul_add, mul_one]
            rw [hL, hR]
            congr 1
            norm_cast; omega
          exact h1'.trans_le (h2' ▸ le_self_add)
        exact hgt.not_ge h2
      obtain ⟨qs, ⟨hqs_p, hqs_pw⟩, hqs_sum⟩ := ih r hr_lt
      have hqs_le : ∀ q ∈ qs, p ≥ q := by
        intro q hq
        have hq_le_x : q ≤ x := (mem_le_list_sum hq).trans (hqs_sum.symm ▸ hr_lt.le)
        have hq_eq : q = ω ^ Ordinal.log ω q :=
          isPrincipal_add_eq_opow (hqs_p q hq).1 (hqs_p q hq).2
        rw [hq_eq]
        exact Ordinal.opow_le_opow_right omega0_pos (Ordinal.log_mono_right ω hq_le_x)
      refine ⟨p :: qs, ⟨?_, List.pairwise_cons.mpr ⟨hqs_le, hqs_pw⟩⟩, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact ⟨hp_pos, hp_princ⟩
        · exact hqs_p q hqs
      · simp [hqs_sum, hpr]

theorem princ_decomp_unique {ps qs : List Ord0}
    (hp : IsPrincList ps) (hq : IsPrincList qs) (hsum : ps.sum = qs.sum) : ps = qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      simp only [List.sum_nil, List.sum_cons] at hsum
      have hqpos : 0 < q := (hq.1 q List.mem_cons_self).1
      exact False.elim ((hqpos.trans_le le_self_add).ne hsum)
  | cons p ps ih =>
    cases qs with
    | nil =>
      simp only [List.sum_nil, List.sum_cons] at hsum
      have hppos : 0 < p := (hp.1 p List.mem_cons_self).1
      exact False.elim ((hppos.trans_le le_self_add).ne hsum.symm)
    | cons q qs =>
      have hpq : p = q := by
        rcases lt_trichotomy p q with hlt | heq | hgt
        · have hps_lt : ∀ r ∈ p :: ps, r < q := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hrs
            · exact hlt
            · exact ((List.pairwise_cons.mp hp.2).1 r hrs).trans_lt hlt
          have h1 : (p :: ps).sum < q :=
            princList_sum_lt (hq.1 q List.mem_cons_self).1 (hq.1 q List.mem_cons_self).2 hps_lt
          exact False.elim ((h1.trans_le (le_self_add (a := q) (b := qs.sum))).ne hsum)
        · exact heq
        · have hqs_lt : ∀ r ∈ q :: qs, r < p := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hrs
            · exact hgt
            · exact ((List.pairwise_cons.mp hq.2).1 r hrs).trans_lt hgt
          have h1 : (q :: qs).sum < p :=
            princList_sum_lt (hp.1 p List.mem_cons_self).1 (hp.1 p List.mem_cons_self).2 hqs_lt
          exact False.elim ((h1.trans_le (le_self_add (a := p) (b := ps.sum))).ne hsum.symm)
      subst hpq
      simp only [List.sum_cons] at hsum
      have htail : ps.sum = qs.sum := add_left_cancel hsum
      congr 1
      exact ih
        ⟨fun r hr => hp.1 r (List.mem_cons_of_mem p hr), (List.pairwise_cons.mp hp.2).2⟩
        ⟨fun r hr => hq.1 r (List.mem_cons_of_mem p hr), (List.pairwise_cons.mp hq.2).2⟩
        htail

theorem princ_add_absorb {a b : Ord0} (hb : Ordinal.IsPrincipal (· + ·) b) (hab : a < b) :
    a + b = b := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hlt : b - a < b := by
      have h1 : b - a ≤ b := Ordinal.sub_le_self b a
      rcases h1.lt_or_eq with hlt | heq
      · exact hlt
      · exact False.elim (by
          have hba : a + (b - a) = b := Ordinal.add_sub_cancel_of_le hab.le
          rw [heq] at hba
          exact hgt.ne' hba)
    have h2 : a + (b - a) < b := hb hab hlt
    rw [Ordinal.add_sub_cancel_of_le hab.le] at h2
    exact lt_irrefl b h2
  · exact le_add_self

private noncomputable def takeGe (q : Ord0) : List Ord0 → List Ord0
  | [] => []
  | x :: xs => if q ≤ x then x :: takeGe q xs else []

private noncomputable def dropGe (q : Ord0) : List Ord0 → List Ord0
  | [] => []
  | x :: xs => if q ≤ x then dropGe q xs else x :: xs

private theorem takeGe_append_dropGe (q : Ord0) (xs : List Ord0) :
    takeGe q xs ++ dropGe q xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold takeGe dropGe
    split_ifs <;> simp [ih]

private theorem mem_takeGe {q : Ord0} {xs : List Ord0} {x : Ord0} (hx : x ∈ takeGe q xs) :
    x ∈ xs ∧ q ≤ x := by
  induction xs with
  | nil => simp [takeGe] at hx
  | cons y ys ih =>
    unfold takeGe at hx
    split_ifs at hx with h
    · rcases List.mem_cons.mp hx with rfl | hys
      · exact ⟨List.mem_cons_self, h⟩
      · exact ⟨List.mem_cons_of_mem y (ih hys).1, (ih hys).2⟩
    · simp at hx

private theorem takeGe_pairwise {q : Ord0} {xs : List Ord0} (hpw : xs.Pairwise (· ≥ ·)) :
    (takeGe q xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    unfold takeGe
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih (List.pairwise_cons.mp hpw).2⟩
      exact (List.pairwise_cons.mp hpw).1 z (mem_takeGe hz).1
    · exact List.Pairwise.nil

private theorem dropGe_lt {q : Ord0} {xs : List Ord0} (hpw : xs.Pairwise (· ≥ ·))
    {x : Ord0} (hx : x ∈ dropGe q xs) : x < q := by
  induction xs with
  | nil => simp [dropGe] at hx
  | cons y ys ih =>
    unfold dropGe at hx
    split_ifs at hx with h
    · exact ih (List.pairwise_cons.mp hpw).2 hx
    · push Not at h
      rcases List.mem_cons.mp hx with rfl | hys
      · exact h
      · exact ((List.pairwise_cons.mp hpw).1 x hys).trans_lt h

/-- Every positive additively principal summand of `x ∈ bCl M α v` belongs to `bCl M α v`. -/
theorem bCl_principal_mem {M : ℕ} {α : Ord0} {v : Fin (M + 1)} {x : Ord0}
    (hx : bCl M α v x) :
    ∀ {ps : List Ord0}, IsPrincList ps → ps.sum = x → ∀ p ∈ ps, bCl M α v p := by
  refine bCl_rec (M := M) (α := α) (v := v)
    (P := fun x => ∀ {ps : List Ord0}, IsPrincList ps → ps.sum = x → ∀ p ∈ ps, bCl M α v p)
    ?_ ?_ ?_ hx
  · intro x hx ps _ hsum p hp
    exact bCl_old ((mem_le_list_sum hp).trans_lt (hsum.symm ▸ hx))
  · intro x y _ _ ihx ihy ps hps hsum p hp
    obtain ⟨xs, hxs_p, hxs_sum⟩ := exists_princ_decomp x
    obtain ⟨ys, hys_p, hys_sum⟩ := exists_princ_decomp y
    cases ys with
    | nil =>
      have hy0 : y = 0 := by simpa using hys_sum.symm
      rw [hy0, add_zero] at hsum
      exact ihx hps hsum p hp
    | cons q qs =>
      set merged := takeGe q xs ++ (q :: qs)
      have hmerged_p : IsPrincList merged := by
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · exact hxs_p.1 r (mem_takeGe h1).1
          · exact hys_p.1 r h2
        · refine List.pairwise_append.mpr ⟨takeGe_pairwise hxs_p.2, hys_p.2, fun a ha b hb => ?_⟩
          have haq : q ≤ a := (mem_takeGe ha).2
          have hbq : b ≤ q := by
            rcases List.mem_cons.mp hb with rfl | hqs
            · exact le_rfl
            · exact (List.pairwise_cons.mp hys_p.2).1 b hqs
          exact hbq.trans haq
      have hmerged_sum : merged.sum = x + y := by
        have hdrop_lt : (dropGe q xs).sum < q :=
          princList_sum_lt (hys_p.1 q List.mem_cons_self).1 (hys_p.1 q List.mem_cons_self).2
            (fun r hr => dropGe_lt hxs_p.2 hr)
        calc merged.sum
            = (takeGe q xs).sum + (q + qs.sum) := by simp [merged]
          _ = (takeGe q xs).sum + (((dropGe q xs).sum + q) + qs.sum) := by
              rw [princ_add_absorb (hys_p.1 q List.mem_cons_self).2 hdrop_lt]
          _ = ((takeGe q xs).sum + (dropGe q xs).sum) + (q + qs.sum) := by
              simp only [add_assoc]
          _ = xs.sum + (q :: qs).sum := by
              rw [← List.sum_append, takeGe_append_dropGe]; rfl
          _ = x + y := by rw [hxs_sum, hys_sum]
      have hpeq : ps = merged := princ_decomp_unique hps hmerged_p (hsum.trans hmerged_sum.symm)
      rw [hpeq] at hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact ihx hxs_p hxs_sum p (mem_takeGe h1).1
      · exact ihy hys_p hys_sum p h2
  · intro u β hβα hβv hβu _ ps hps hsum p hp
    have hsingle : IsPrincList [bPsi M β u] :=
      ⟨fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact ⟨bPsi_pos M β u, bPsi_isPrincipal_add M β u⟩,
       List.pairwise_singleton _ _⟩
    have hpeq : ps = [bPsi M β u] :=
      princ_decomp_unique hps hsingle (by simpa using hsum)
    rw [hpeq, List.mem_singleton] at hp
    rw [hp]
    exact bCl_psi hβα hβv hβu

/-- Injectivity of `bPsi` on normal arguments `(β, u)` with `β ∈ bCl M β u`. -/
theorem bPsi_eq_iff_of_normal {M : ℕ} {β γ : Ord0} {u w : Fin (M + 1)}
    (hβ : bCl M β u β) (hγ : bCl M γ w γ) (heq : bPsi M β u = bPsi M γ w) :
    u = w ∧ β = γ := by
  have huw : u = w := by
    apply Fin.ext
    rcases lt_trichotomy u.val w.val with hlt | h | hgt
    · have h1 : bPsi M β u < ΩN (u.val + 1) := bPsi_lt_omegaN_succ M β u
      have h2 : ΩN (u.val + 1) ≤ ΩB w.val := omegaN_succ_le_omegaB hlt
      have h3 : ΩB w.val ≤ bPsi M γ w := omegaB_le_bPsi M γ w
      exact False.elim ((h1.trans_le (h2.trans h3)).ne heq)
    · exact h
    · have h1 : bPsi M γ w < ΩN (w.val + 1) := bPsi_lt_omegaN_succ M γ w
      have h2 : ΩN (w.val + 1) ≤ ΩB u.val := omegaN_succ_le_omegaB hgt
      have h3 : ΩB u.val ≤ bPsi M β u := omegaB_le_bPsi M β u
      exact False.elim ((h1.trans_le (h2.trans h3)).ne heq.symm)
  subst huw
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy β γ with hlt | h | hgt
  · have hlt_psi : bPsi M β u < bPsi M γ u :=
      bPsi_strictMono_normal hlt (bCl_mono_alpha hlt.le hβ) hβ
    exact False.elim (hlt_psi.ne heq)
  · exact h
  · have hlt_psi : bPsi M γ u < bPsi M β u :=
      bPsi_strictMono_normal hgt (bCl_mono_alpha hgt.le hγ) hγ
    exact False.elim (hlt_psi.ne heq.symm)

/-- Buchholz (1986) Lemma 3(b): if `bPsi M β u ∈ bCl M α v` with `v ≤ u` and `β ∈ bCl M β u`,
then `β < α` and `β ∈ bCl M α v`. -/
theorem bPsi_mem_bCl_imp {M : ℕ} {α β : Ord0} {v u : Fin (M + 1)}
    (hvu : v ≤ u) (hβ : bCl M β u β) (hmem : bCl M α v (bPsi M β u)) :
    β < α ∧ bCl M α v β := by
  have haux : ∀ x, bCl M α v x → x = bPsi M β u → β < α ∧ bCl M α v β := by
    intro x hx
    refine bCl_rec (M := M) (α := α) (v := v)
      (P := fun x => x = bPsi M β u → β < α ∧ bCl M α v β) ?_ ?_ ?_ hx
    · intro x hx heq
      rw [heq] at hx
      exact False.elim (((omegaB_mono hvu).trans (omegaB_le_bPsi M β u)).not_gt hx)
    · intro x y _ _ ihx ihy heq
      have hxle : x ≤ bPsi M β u := heq ▸ le_self_add
      have hyle : y ≤ bPsi M β u := heq ▸ le_add_self
      rcases hxle.lt_or_eq with hxlt | hxeq
      · rcases hyle.lt_or_eq with hylt | hyeq
        · exact False.elim ((bPsi_isPrincipal_add M β u hxlt hylt).ne heq)
        · exact ihy hyeq
      · exact ihx hxeq
    · intro w γ hγα hγv hγw _ heq
      obtain ⟨rfl, rfl⟩ := bPsi_eq_iff_of_normal hγw hβ heq
      exact ⟨hγα, hγv⟩
  exact haux _ hmem rfl

end PrincipalDecomp

/-! ### Section 3: Semantic Evaluator `oM` on `IsOTBelow (.fin (M + 1))` -/

section SemanticEvaluator

mutual
/-- Buchholz semantic evaluator on principal terms with subscripts `< M + 1`. -/
noncomputable def oMP (M : ℕ) : PTerm → Ord0
  | .D (.fin u) a =>
      if h : u < M + 1 then bPsi M (oM M a) ⟨u, h⟩ else 0
  | .D .omega _ => 0

/-- Buchholz semantic evaluator on terms with subscripts `< M + 1`. -/
noncomputable def oM (M : ℕ) : Term → Ord0
  | [] => 0
  | x :: xs => oMP M x + oM M xs
end

theorem oM_nil (M : ℕ) : oM M [] = 0 := rfl

theorem oM_cons (M : ℕ) (x : PTerm) (xs : Term) : oM M (x :: xs) = oMP M x + oM M xs := rfl

theorem oM_append (M : ℕ) (a b : Term) : oM M (a ++ b) = oM M a + oM M b := by
  induction a with
  | nil => simp [oM]
  | cons x xs ih => simp [oM, ih, add_assoc]

theorem oMP_pos (M : ℕ) {x : PTerm} (hx : x.SubscriptsLt (.fin (M + 1))) : 0 < oMP M x := by
  cases x with | D u a =>
  cases u with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.1)
  | fin k =>
    have hk : k < M + 1 := (OrdIdx.fin_lt_fin k (M + 1)).1 hx.1
    simp only [oMP, dif_pos hk]
    exact bPsi_pos M (oM M a) ⟨k, hk⟩

theorem oMP_isPrincipal_add (M : ℕ) {x : PTerm} (hx : x.SubscriptsLt (.fin (M + 1))) :
    Ordinal.IsPrincipal (· + ·) (oMP M x) := by
  cases x with | D u a =>
  cases u with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.1)
  | fin k =>
    have hk : k < M + 1 := (OrdIdx.fin_lt_fin k (M + 1)).1 hx.1
    simp only [oMP, dif_pos hk]
    exact bPsi_isPrincipal_add M (oM M a) ⟨k, hk⟩

theorem oM_lt_of_forall_lt (M : ℕ) {α : Ord0} (hα : Ordinal.IsPrincipal (· + ·) α)
    (hpos : 0 < α) {t : Term} (ht : ∀ x ∈ t, oMP M x < α) : oM M t < α := by
  induction t with
  | nil => exact hpos
  | cons x xs ih =>
    exact hα (ht x List.mem_cons_self) (ih fun y hy => ht y (List.mem_cons_of_mem x hy))

private theorem isOT_mem {t : Term} (ht : IsOT t) {x : PTerm} (hx : x ∈ t) : IsOTP x := by
  induction t with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact ht.1
    · exact ih ht.2.1 hys

private theorem subscriptsLt_mem {w : OrdIdx} {t : Term} (ht : Term.SubscriptsLt w t)
    {x : PTerm} (hx : x ∈ t) : x.SubscriptsLt w := by
  induction t with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact ht.1
    · exact ih ht.2 hys

private theorem subscriptsLt_append {w : OrdIdx} {a b : Term} :
    Term.SubscriptsLt w (a ++ b) ↔ Term.SubscriptsLt w a ∧ Term.SubscriptsLt w b := by
  induction a with
  | nil => simp [Term.SubscriptsLt]
  | cons x xs ih => simp [Term.SubscriptsLt, ih, and_assoc]

/-- Every term in `Term.G u t` inherits `IsOTBelow w` and has strictly smaller weight. -/
private theorem isOTBelow_mem_G_aux (w : OrdIdx) : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → IsOTP x → x.SubscriptsLt w →
      ∀ u c, c ∈ x.G u → IsOTBelow w c ∧ Term.wt c < x.wt) ∧
    (∀ t : Term, Term.wt t ≤ n → IsOTBelow w t →
      ∀ u c, c ∈ Term.G u t → IsOTBelow w c ∧ Term.wt c < Term.wt t) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ u c hc => ?_⟩
    cases t with
    | nil => simp [Term.G] at hc
    | cons _ _ => simp [Term.wt] at ht
  | succ n ih =>
    constructor
    · intro x hx hot hsub u c hc
      cases x with | D v a =>
      simp only [PTerm.wt] at hx ⊢
      simp only [PTerm.G] at hc
      split_ifs at hc with hvu
      · simp at hc
      · rcases List.mem_cons.mp hc with rfl | hca
        · exact ⟨⟨hot.1, hsub.2⟩, by omega⟩
        · have ⟨h1, h2⟩ := ih.2 a (by omega) ⟨hot.1, hsub.2⟩ u c hca
          exact ⟨h1, by omega⟩
    · intro t ht htot u c hc
      cases t with
      | nil => simp [Term.G] at hc
      | cons x xs =>
        simp only [Term.wt] at ht ⊢
        simp only [Term.G, List.mem_append] at hc
        rcases hc with hcx | hcxs
        · have ⟨h1, h2⟩ := ih.1 x (by omega) htot.1.1 htot.2.1 u c hcx
          exact ⟨h1, by omega⟩
        · have ⟨h1, h2⟩ := ih.2 xs (by omega) ⟨htot.1.2.1, htot.2.2⟩ u c hcxs
          exact ⟨h1, by omega⟩

theorem isOTBelow_of_mem_G {w u : OrdIdx} {t c : Term}
    (ht : IsOTBelow w t) (hc : c ∈ Term.G u t) : IsOTBelow w c :=
  (isOTBelow_mem_G_aux w (Term.wt t)).2 t le_rfl ht u c hc |>.1

theorem wt_lt_of_mem_G {w u : OrdIdx} {t c : Term}
    (ht : IsOTBelow w t) (hc : c ∈ Term.G u t) : Term.wt c < Term.wt t :=
  (isOTBelow_mem_G_aux w (Term.wt t)).2 t le_rfl ht u c hc |>.2

/-- Strict monotonicity of `oM M` and `oMP M` on `IsOTBelow (.fin (M + 1))`. -/
private theorem oM_strictMono_aux (M : ℕ) : ∀ n,
    (∀ x y : PTerm, x.wt ≤ n → y.wt ≤ n →
      IsOTP x ∧ x.SubscriptsLt (.fin (M + 1)) →
      IsOTP y ∧ y.SubscriptsLt (.fin (M + 1)) →
      PLT x y → oMP M x < oMP M y) ∧
    (∀ a b : Term, Term.wt a ≤ n → Term.wt b ≤ n →
      IsOTBelow (.fin (M + 1)) a → IsOTBelow (.fin (M + 1)) b →
      TLT a b → oM M a < oM M b) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x _ hx => by cases x; simp [PTerm.wt] at hx,
            fun a b ha hb _ _ hlt => ?_⟩
    cases a with
    | nil =>
      cases b with
      | nil => exact False.elim (not_TLT_nil [] hlt)
      | cons _ _ => simp [Term.wt] at hb
    | cons _ _ => simp [Term.wt] at ha
  | succ n ih =>
    -- Helper: for any term `t` of weight ≤ n with `∀ c ∈ t.G (.fin v), oM M c < α`,
    -- `oM M t ∈ bCl M α v`.
    have bCl_of_wt : ∀ m,
        (∀ x : PTerm, x.wt ≤ m → x.wt ≤ n →
          IsOTP x ∧ x.SubscriptsLt (.fin (M + 1)) →
          ∀ (α : Ord0) (v : Fin (M + 1)),
          (∀ c ∈ x.G (.fin v.val), oM M c < α) → bCl M α v (oMP M x)) ∧
        (∀ t : Term, Term.wt t ≤ m → Term.wt t ≤ n →
          IsOTBelow (.fin (M + 1)) t →
          ∀ (α : Ord0) (v : Fin (M + 1)),
          (∀ c ∈ Term.G (.fin v.val) t, oM M c < α) → bCl M α v (oM M t)) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ _ α v _ => ?_⟩
        cases t with
        | nil => exact bCl_zero
        | cons _ _ => simp [Term.wt] at ht
      | succ m ihm =>
        constructor
        · intro x hxm hxn hx α v hG
          cases x with | D w d =>
          simp only [PTerm.wt] at hxm hxn
          cases w with
          | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.2.1)
          | fin kw =>
            have hkw : kw < M + 1 := (OrdIdx.fin_lt_fin kw (M + 1)).1 hx.2.1
            simp only [oMP, dif_pos hkw]
            by_cases hlt_wv : kw < v.val
            · exact bCl_old ((bPsi_lt_omegaN_succ M (oM M d) ⟨kw, hkw⟩).trans_le
                (omegaN_succ_le_omegaB hlt_wv))
            · have hnotlt : ¬ (OrdIdx.fin kw < OrdIdx.fin v.val) := by
                intro h; exact hlt_wv ((OrdIdx.fin_lt_fin kw v.val).1 h)
              have hd_lt : oM M d < α := hG d (by simp [PTerm.G, hnotlt])
              have hd_bCl_v : bCl M α v (oM M d) :=
                ihm.2 d (by omega) (by omega) ⟨hx.1.1, hx.2.2⟩ α v
                  (fun c hc => hG c (by simp [PTerm.G, hnotlt, hc]))
              have hd_bCl_self : bCl M (oM M d) ⟨kw, hkw⟩ (oM M d) := by
                refine ihm.2 d (by omega) (by omega) ⟨hx.1.1, hx.2.2⟩ (oM M d) ⟨kw, hkw⟩ ?_
                intro c hc
                have hc_ot : IsOTBelow (.fin (M + 1)) c :=
                  isOTBelow_of_mem_G ⟨hx.1.1, hx.2.2⟩ hc
                have hc_wt : Term.wt c < Term.wt d :=
                  wt_lt_of_mem_G ⟨hx.1.1, hx.2.2⟩ hc
                have hc_tlt : TLT c d := hx.1.2 c hc
                exact ih.2 c d (by omega) (by omega) hc_ot ⟨hx.1.1, hx.2.2⟩ hc_tlt
              exact bCl_psi hd_lt hd_bCl_v hd_bCl_self
        · intro t htm htn ht α v hG
          cases t with
          | nil => exact bCl_zero
          | cons x xs =>
            simp only [Term.wt] at htm htn
            exact bCl_add
              (ihm.1 x (by omega) (by omega) ⟨ht.1.1, ht.2.1⟩ α v
                (fun c hc => hG c (by simp [Term.G, hc])))
              (ihm.2 xs (by omega) (by omega) ⟨ht.1.2.1, ht.2.2⟩ α v
                (fun c hc => hG c (by simp [Term.G, hc])))
    have hP : ∀ x y : PTerm, x.wt ≤ n + 1 → y.wt ≤ n + 1 →
        IsOTP x ∧ x.SubscriptsLt (.fin (M + 1)) →
        IsOTP y ∧ y.SubscriptsLt (.fin (M + 1)) →
        PLT x y → oMP M x < oMP M y := by
      intro x y hxwt hywt hx hy hlt
      cases x with | D u as =>
      cases y with | D v bs =>
      simp only [PTerm.wt] at hxwt hywt
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.2.1)
      | fin ku =>
      cases v with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hy.2.1)
      | fin kv =>
        have hku : ku < M + 1 := (OrdIdx.fin_lt_fin ku (M + 1)).1 hx.2.1
        have hkv : kv < M + 1 := (OrdIdx.fin_lt_fin kv (M + 1)).1 hy.2.1
        simp only [oMP, dif_pos hku, dif_pos hkv]
        rw [PLT_iff] at hlt
        rcases hlt with huv | ⟨heq, hab⟩
        · have hkuv : ku < kv := (OrdIdx.fin_lt_fin ku kv).1 huv
          exact (bPsi_lt_omegaN_succ M (oM M as) ⟨ku, hku⟩).trans_le
            ((omegaN_succ_le_omegaB hkuv).trans (omegaB_le_bPsi M (oM M bs) ⟨kv, hkv⟩))
        · injection heq with hkuv
          subst hkuv
          have has_bs : oM M as < oM M bs :=
            ih.2 as bs (by omega) (by omega) ⟨hx.1.1, hx.2.2⟩ ⟨hy.1.1, hy.2.2⟩ hab
          have has_self : bCl M (oM M as) ⟨ku, hku⟩ (oM M as) := by
            refine (bCl_of_wt (Term.wt as)).2 as le_rfl (by omega)
              ⟨hx.1.1, hx.2.2⟩ (oM M as) ⟨ku, hku⟩ ?_
            intro c hc
            have hc_ot : IsOTBelow (.fin (M + 1)) c :=
              isOTBelow_of_mem_G ⟨hx.1.1, hx.2.2⟩ hc
            have hc_wt : Term.wt c < Term.wt as :=
              wt_lt_of_mem_G ⟨hx.1.1, hx.2.2⟩ hc
            exact ih.2 c as (by omega) (by omega) hc_ot ⟨hx.1.1, hx.2.2⟩ (hx.1.2 c hc)
          exact bPsi_strictMono_normal has_bs (bCl_mono_alpha has_bs.le has_self) has_self
    refine ⟨hP, fun a b hawt hbwt ha hb hlt => ?_⟩
    cases a with
    | nil =>
      cases b with
      | nil => exact False.elim (not_TLT_nil [] hlt)
      | cons y ys => exact (oMP_pos M hb.2.1).trans_le le_self_add
    | cons x xs =>
      cases b with
      | nil => exact False.elim (not_TLT_nil _ hlt)
      | cons y ys =>
        simp only [Term.wt] at hawt hbwt
        rw [TLT_cons_cons] at hlt
        rcases hlt with hxy | ⟨rfl, hxs⟩
        · have hxy_val : oMP M x < oMP M y :=
            hP x y (by omega) (by omega) ⟨ha.1.1, ha.2.1⟩ ⟨hb.1.1, hb.2.1⟩ hxy
          have hxs_lt : oM M xs < oMP M y := by
            apply oM_lt_of_forall_lt M (oMP_isPrincipal_add M hb.2.1) (oMP_pos M hb.2.1)
            intro z hz
            have hz_sub : z.SubscriptsLt (.fin (M + 1)) := subscriptsLt_mem ha.2.2 hz
            have hz_ot : IsOTP z := isOT_mem ha.1.2.1 hz
            have hz_le : PLE z x := ha.1.2.2 z hz
            have hz_lt : PLT z y := by
              rcases hz_le with hzx | rfl
              · exact PLT_trans hzx hxy
              · exact hxy
            have hz_wt : z.wt ≤ Term.wt xs := by
              clear hz_sub hz_ot hz_le hz_lt hxy hxy_val ha hb hawt hbwt
              induction xs with
              | nil => simp at hz
              | cons w ws ihw =>
                rcases List.mem_cons.mp hz with rfl | hz'
                · simp [Term.wt]; omega
                · have := ihw hz'; simp [Term.wt]; omega
            exact hP z y (by omega) (by omega) ⟨hz_ot, hz_sub⟩ ⟨hb.1.1, hb.2.1⟩ hz_lt
          exact (oMP_isPrincipal_add M hb.2.1 hxy_val hxs_lt).trans_le le_self_add
        · exact (add_lt_add_iff_left (oMP M x)).mpr
            (ih.2 xs ys (by omega) (by omega) ⟨ha.1.2.1, ha.2.2⟩ ⟨hb.1.2.1, hb.2.2⟩ hxs)

theorem oMP_strictMono (M : ℕ) {x y : PTerm}
    (hx : IsOTP x ∧ x.SubscriptsLt (.fin (M + 1)))
    (hy : IsOTP y ∧ y.SubscriptsLt (.fin (M + 1)))
    (hlt : PLT x y) : oMP M x < oMP M y :=
  (oM_strictMono_aux M (max x.wt y.wt)).1 x y (le_max_left _ _) (le_max_right _ _) hx hy hlt

theorem oM_strictMono (M : ℕ) {a b : Term}
    (ha : IsOTBelow (.fin (M + 1)) a) (hb : IsOTBelow (.fin (M + 1)) b)
    (hlt : TLT a b) : oM M a < oM M b :=
  (oM_strictMono_aux M (max (Term.wt a) (Term.wt b))).2 a b
    (le_max_left _ _) (le_max_right _ _) ha hb hlt

theorem oMP_mono (M : ℕ) {x y : PTerm}
    (hx : IsOTP x ∧ x.SubscriptsLt (.fin (M + 1)))
    (hy : IsOTP y ∧ y.SubscriptsLt (.fin (M + 1)))
    (hle : PLE x y) : oMP M x ≤ oMP M y := by
  rcases hle with hlt | rfl
  · exact (oMP_strictMono M hx hy hlt).le
  · exact le_rfl

/-- Exact characterization of `bCl` membership on `oM M`-images of `IsOTBelow (.fin (M + 1))`. -/
private theorem oM_mem_bCl_iff_aux (M : ℕ) : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → IsOTP x ∧ x.SubscriptsLt (.fin (M + 1)) →
      ∀ (α : Ord0) (v : Fin (M + 1)),
      bCl M α v (oMP M x) ↔ ∀ c ∈ x.G (.fin v.val), oM M c < α) ∧
    (∀ t : Term, Term.wt t ≤ n → IsOTBelow (.fin (M + 1)) t →
      ∀ (α : Ord0) (v : Fin (M + 1)),
      bCl M α v (oM M t) ↔ ∀ c ∈ Term.G (.fin v.val) t, oM M c < α) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ α v => ?_⟩
    cases t with
    | nil =>
      constructor
      · intro _ c hc; simp [Term.G] at hc
      · intro _; exact bCl_zero
    | cons _ _ => simp [Term.wt] at ht
  | succ n ih =>
    have hP : ∀ x : PTerm, x.wt ≤ n + 1 → IsOTP x ∧ x.SubscriptsLt (.fin (M + 1)) →
        ∀ (α : Ord0) (v : Fin (M + 1)),
        bCl M α v (oMP M x) ↔ ∀ c ∈ x.G (.fin v.val), oM M c < α := by
      intro x hxwt hx α v
      cases x with | D w d =>
      simp only [PTerm.wt] at hxwt
      cases w with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hx.2.1)
      | fin kw =>
        have hkw : kw < M + 1 := (OrdIdx.fin_lt_fin kw (M + 1)).1 hx.2.1
        simp only [oMP, dif_pos hkw]
        have hd_self : bCl M (oM M d) ⟨kw, hkw⟩ (oM M d) := by
          rw [ih.2 d (by omega) ⟨hx.1.1, hx.2.2⟩ (oM M d) ⟨kw, hkw⟩]
          intro c hc
          exact oM_strictMono M (isOTBelow_of_mem_G ⟨hx.1.1, hx.2.2⟩ hc)
            ⟨hx.1.1, hx.2.2⟩ (hx.1.2 c hc)
        by_cases hlt_wv : kw < v.val
        · have hlt_idx : OrdIdx.fin kw < OrdIdx.fin v.val := (OrdIdx.fin_lt_fin kw v.val).2 hlt_wv
          constructor
          · intro _ c hc; simp [PTerm.G, hlt_idx] at hc
          · intro _
            exact bCl_old ((bPsi_lt_omegaN_succ M (oM M d) ⟨kw, hkw⟩).trans_le
              (omegaN_succ_le_omegaB hlt_wv))
        · have hnotlt : ¬ (OrdIdx.fin kw < OrdIdx.fin v.val) := by
            intro h; exact hlt_wv ((OrdIdx.fin_lt_fin kw v.val).1 h)
          have hvu : v ≤ ⟨kw, hkw⟩ := Nat.le_of_not_lt hlt_wv
          constructor
          · intro hmem c hc
            obtain ⟨hd_lt, hd_bCl⟩ := bPsi_mem_bCl_imp hvu hd_self hmem
            simp only [PTerm.G, if_neg hnotlt, List.mem_cons] at hc
            rcases hc with rfl | hcd
            · exact hd_lt
            · exact (ih.2 d (by omega) ⟨hx.1.1, hx.2.2⟩ α v).1 hd_bCl c hcd
          · intro hG
            have hd_lt : oM M d < α := hG d (by simp [PTerm.G, hnotlt])
            have hd_bCl : bCl M α v (oM M d) :=
              (ih.2 d (by omega) ⟨hx.1.1, hx.2.2⟩ α v).2 fun c hc =>
                hG c (by simp [PTerm.G, hnotlt, hc])
            exact bCl_psi hd_lt hd_bCl hd_self
    refine ⟨hP, fun t htwt ht α v => ?_⟩
    constructor
    · intro hmem
      have hprinc : IsPrincList (t.map (oMP M)) := by
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨x, hxt, rfl⟩ := List.mem_map.mp hp
          have hxsub : x.SubscriptsLt (.fin (M + 1)) := subscriptsLt_mem ht.2 hxt
          exact ⟨oMP_pos M hxsub, oMP_isPrincipal_add M hxsub⟩
        · clear hmem htwt
          induction t with
          | nil => exact List.Pairwise.nil
          | cons x xs ihxs =>
            simp only [List.map_cons, List.pairwise_cons]
            refine ⟨fun p hp => ?_, ihxs ⟨ht.1.2.1, ht.2.2⟩⟩
            obtain ⟨y, hys, rfl⟩ := List.mem_map.mp hp
            exact oMP_mono M ⟨isOT_mem ht.1.2.1 hys, subscriptsLt_mem ht.2.2 hys⟩
              ⟨ht.1.1, ht.2.1⟩ (ht.1.2.2 y hys)
      have hsum : (t.map (oMP M)).sum = oM M t := by
        clear hmem htwt ht hprinc
        induction t with
        | nil => rfl
        | cons x xs ihxs => simp [oM, ihxs]
      have hmem_each : ∀ x ∈ t, bCl M α v (oMP M x) := fun x hxt =>
        bCl_principal_mem hmem hprinc hsum (oMP M x) (List.mem_map_of_mem hxt)
      intro c hc
      clear hmem hprinc hsum
      induction t with
      | nil => simp [Term.G] at hc
      | cons x xs ihxs =>
        simp only [Term.wt] at htwt
        simp only [Term.G, List.mem_append] at hc
        rcases hc with hcx | hcxs
        · exact (hP x (by omega) ⟨ht.1.1, ht.2.1⟩ α v).1
            (hmem_each x List.mem_cons_self) c hcx
        · exact ihxs (by omega) ⟨ht.1.2.1, ht.2.2⟩
            (fun y hy => hmem_each y (List.mem_cons_of_mem x hy)) hcxs
    · intro hG
      cases t with
      | nil => exact bCl_zero
      | cons x xs =>
        simp only [Term.wt] at htwt
        exact bCl_add
          ((hP x (by omega) ⟨ht.1.1, ht.2.1⟩ α v).2 fun c hc => hG c (by simp [Term.G, hc]))
          ((ih.2 xs (by omega) ⟨ht.1.2.1, ht.2.2⟩ α v).2 fun c hc => hG c (by simp [Term.G, hc]))

theorem oM_mem_bCl_iff (M : ℕ) {t : Term} (ht : IsOTBelow (.fin (M + 1)) t)
    (α : Ord0) (v : Fin (M + 1)) :
    bCl M α v (oM M t) ↔ ∀ c ∈ Term.G (.fin v.val) t, oM M c < α :=
  (oM_mem_bCl_iff_aux M (Term.wt t)).2 t le_rfl ht α v

/-- Every `SubscriptsLt (.fin (M + 1))` term has `oM M t < capN M`. -/
theorem oM_lt_capN_aux (M : ℕ) : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → x.SubscriptsLt (.fin (M + 1)) → oMP M x < capN M) ∧
    (∀ t : Term, Term.wt t ≤ n → Term.SubscriptsLt (.fin (M + 1)) t → oM M t < capN M) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ => ?_⟩
    cases t with
    | nil => exact capN_pos M
    | cons _ _ => simp [Term.wt] at ht
  | succ n ih =>
    constructor
    · intro x hx hsub
      cases x with | D u a =>
      simp only [PTerm.wt] at hx
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ hsub.1)
      | fin k =>
        have hk : k < M + 1 := (OrdIdx.fin_lt_fin k (M + 1)).1 hsub.1
        simp only [oMP, dif_pos hk]
        exact bPsi_lt_capN (ih.2 a (by omega) hsub.2) ⟨k, hk⟩
    · intro t ht hsub
      cases t with
      | nil => exact capN_pos M
      | cons x xs =>
        simp only [Term.wt] at ht
        exact capN_isPrincipal_add M (ih.1 x (by omega) hsub.1) (ih.2 xs (by omega) hsub.2)

theorem oM_lt_capN (M : ℕ) {t : Term} (ht : Term.SubscriptsLt (.fin (M + 1)) t) :
    oM M t < capN M :=
  (oM_lt_capN_aux M (Term.wt t)).2 t le_rfl ht

/-- Term addition preserves `IsOTBelow (.fin (M + 1))` and commutes with `oM M`. -/
theorem termAdd_oM_props (M : ℕ) {t₁ t₂ : Term}
    (h1 : IsOTBelow (.fin (M + 1)) t₁) (h2 : IsOTBelow (.fin (M + 1)) t₂) :
    IsOTBelow (.fin (M + 1)) (termAdd t₁ t₂) ∧ oM M (termAdd t₁ t₂) = oM M t₁ + oM M t₂ := by
  cases t₂ with
  | nil => exact ⟨h1, by simp [termAdd, oM]⟩
  | cons y ys =>
    obtain ⟨rem, heq, hge, hlt⟩ := dropLt_spec y t₁ h1.1
    have hpref_ot : IsOT (dropLt y t₁) := isOT_prefix (heq ▸ h1.1)
    have hrem_ot : IsOT rem := isOT_suffix (heq ▸ h1.1)
    have hpref_sub : Term.SubscriptsLt (.fin (M + 1)) (dropLt y t₁) :=
      (subscriptsLt_append.mp (heq ▸ h1.2)).1
    have hrem_sub : Term.SubscriptsLt (.fin (M + 1)) rem :=
      (subscriptsLt_append.mp (heq ▸ h1.2)).2
    have hadd_ot : IsOT (dropLt y t₁ ++ (y :: ys)) := by
      refine isOT_append hpref_ot h2.1 fun a ha b hb => ?_
      have hby : PLE b y := by
        rcases List.mem_cons.mp hb with hby_eq | hbys
        · rw [hby_eq]; exact PLE_refl y
        · exact h2.1.2.2 b hbys
      exact PLE_trans hby (hge a ha)
    have hy_princ : Ordinal.IsPrincipal (· + ·) (oMP M y) := oMP_isPrincipal_add M h2.2.1
    have hrem_lt_y : oM M rem < oMP M y := by
      apply oM_lt_of_forall_lt M hy_princ (oMP_pos M h2.2.1)
      intro z hz
      exact oMP_strictMono M ⟨isOT_mem hrem_ot hz, subscriptsLt_mem hrem_sub hz⟩
        ⟨h2.1.1, h2.2.1⟩ (hlt z hz)
    refine ⟨⟨hadd_ot, subscriptsLt_append.mpr ⟨hpref_sub, h2.2⟩⟩, ?_⟩
    show oM M (dropLt y t₁ ++ (y :: ys)) = oM M t₁ + oM M (y :: ys)
    calc oM M (dropLt y t₁ ++ (y :: ys))
        = oM M (dropLt y t₁) + (oMP M y + oM M ys) := by rw [oM_append]; rfl
      _ = oM M (dropLt y t₁) + ((oM M rem + oMP M y) + oM M ys) := by
          rw [princ_add_absorb hy_princ hrem_lt_y]
      _ = (oM M (dropLt y t₁) + oM M rem) + (oMP M y + oM M ys) := by
          simp only [add_assoc]
      _ = oM M t₁ + oM M (y :: ys) := by
          rw [← oM_append, ← heq]; rfl

/-- Surjectivity of `oM M` onto `bCl M (capN M) 0` from `IsOTBelow (.fin (M + 1))`. -/
theorem bCl_capN_surj (M : ℕ) {x : Ord0}
    (hx : bCl M (capN M) ⟨0, Nat.zero_lt_succ M⟩ x) :
    ∃ t : Term, IsOTBelow (.fin (M + 1)) t ∧ oM M t = x := by
  refine bCl_rec (M := M) (α := capN M) (v := ⟨0, Nat.zero_lt_succ M⟩)
    (P := fun x => ∃ t : Term, IsOTBelow (.fin (M + 1)) t ∧ oM M t = x) ?_ ?_ ?_ hx
  · intro x hx
    have hx0 : x = 0 := by simpa [ΩB] using hx
    exact ⟨[], ⟨trivial, trivial⟩, hx0.symm⟩
  · intro x y _ _ ⟨t₁, h1, heq1⟩ ⟨t₂, h2, heq2⟩
    obtain ⟨hadd, hval⟩ := termAdd_oM_props M h1 h2
    exact ⟨termAdd t₁ t₂, hadd, by rw [hval, heq1, heq2]⟩
  · intro u β _ _ hβu ⟨t, ht, hteq⟩
    have ht_G : ∀ c ∈ Term.G (.fin u.val) t, TLT c t := by
      intro c hc
      have hlt_ord : oM M c < oM M t :=
        (oM_mem_bCl_iff M ht (oM M t) u).1 (hteq.symm ▸ hβu) c hc
      have hc_ot : IsOTBelow (.fin (M + 1)) c := isOTBelow_of_mem_G ht hc
      rcases TLT_trichotomy c t with hlt | rfl | hgt
      · exact hlt
      · exact False.elim (lt_irrefl _ hlt_ord)
      · exact False.elim ((oM_strictMono M ht hc_ot hgt).not_gt hlt_ord)
    have hD_ot : IsOTP (.D (.fin u.val) t) := ⟨ht.1, ht_G⟩
    have hD_sub : (PTerm.D (.fin u.val) t).SubscriptsLt (.fin (M + 1)) :=
      ⟨(OrdIdx.fin_lt_fin u.val (M + 1)).2 u.isLt, ht.2⟩
    refine ⟨[.D (.fin u.val) t], ⟨⟨hD_ot, trivial, fun _ hm => False.elim (List.not_mem_nil hm)⟩,
      ⟨hD_sub, trivial⟩⟩, ?_⟩
    simp only [oM, oMP, dif_pos u.isLt, add_zero, hteq]

end SemanticEvaluator

/-! ### Section 4: Exact Uniform Calibration of All Buchholz Cut Levels -/

section ExactLevelCalibration

private theorem subscriptsLt_mono_omega (M : ℕ) : ∀ n,
    (∀ x : PTerm, x.wt ≤ n → x.SubscriptsLt (.fin (M + 1)) → x.SubscriptsLt .omega) ∧
    (∀ t : Term, Term.wt t ≤ n → Term.SubscriptsLt (.fin (M + 1)) t → Term.SubscriptsLt .omega t) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun x hx => by cases x; simp [PTerm.wt] at hx, fun t ht _ => ?_⟩
    cases t with
    | nil => trivial
    | cons _ _ => simp [Term.wt] at ht
  | succ n ih =>
    constructor
    · intro x hx h
      cases x with | D u a =>
      simp only [PTerm.wt] at hx
      cases u with
      | fin k => exact ⟨OrdIdx.fin_lt_omega k, ih.2 a (by omega) h.2⟩
      | omega => exact False.elim (OrdIdx.not_omega_lt _ h.1)
    · intro t ht h
      cases t with
      | nil => trivial
      | cons x xs =>
        simp only [Term.wt] at ht
        exact ⟨ih.1 x (by omega) h.1, ih.2 xs (by omega) h.2⟩

private theorem tlt_omegaCut_of_oM_lt_omega1 {M : ℕ} {t : Term}
    (ht : IsOTBelow (.fin (M + 1)) t) (hlt : oM M t < ΩN 1) :
    TLT t omegaCut := by
  have ht_ord : Term.ord t = .fin 0 := by
    cases t with
    | nil => rfl
    | cons x xs =>
      cases x with | D u d =>
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ ht.2.1.1)
      | fin k =>
        have hk : k < M + 1 := (OrdIdx.fin_lt_fin k (M + 1)).1 ht.2.1.1
        have hkx : ΩB k < ΩN 1 := by
          have h1 : ΩB k ≤ bPsi M (oM M d) ⟨k, hk⟩ := omegaB_le_bPsi M (oM M d) ⟨k, hk⟩
          have h2 : bPsi M (oM M d) ⟨k, hk⟩ ≤ oM M (.D (.fin k) d :: xs) := by
            simp only [oM, oMP, dif_pos hk]; exact le_self_add
          exact (h1.trans h2).trans_lt hlt
        have hk0 : k = 0 := by
          cases k with
          | zero => rfl
          | succ k' =>
            have hge : ΩN 1 ≤ ΩB (k' + 1) :=
              omegaN_strictMono.monotone (Nat.succ_le_succ (Nat.zero_le k'))
            exact False.elim (hge.not_gt hkx)
        subst hk0; rfl
  have ht_sub_omega : Term.SubscriptsLt .omega t :=
    (subscriptsLt_mono_omega M (Term.wt t)).2 t le_rfl ht.2
  exact (finite_subscripts_iff ht.1).2 ⟨ht_ord, ht.1, ht_sub_omega⟩

private theorem oM_lt_omega1_of_cut {M : ℕ} {a : Cut} (ha : CutLt a (level M)) :
    oM M a.val < ΩN 1 := by
  have hsub : Term.SubscriptsLt (.fin (M + 1)) a.val := (cutLt_level_iff_subscriptsLt M a).1 ha
  have hord0 : Term.ord a.val = .fin 0 := ((finite_subscripts_iff a.2.1).1 a.2.2).1
  have hord : ∀ x ∈ a.val, x.ord = .fin 0 := by
    cases h : a.val with
    | nil => intro x hx; simp at hx
    | cons y ys =>
      have hy0 : y.ord = .fin 0 := by simpa [h, Term.ord] using hord0
      intro x hx
      have hxle : x.ord ≤ y.ord := by
        rcases List.mem_cons.mp hx with rfl | hys
        · exact OrdIdx.le_refl _
        · exact ord_le_of_PLE ((h ▸ a.2.1).2.2 x hys)
      rw [hy0] at hxle
      cases hxo : x.ord with
      | fin k =>
        rw [hxo] at hxle
        rcases hxle with hlt | heq
        · exact False.elim (by have := (OrdIdx.fin_lt_fin k 0).1 hlt; omega)
        · exact heq
      | omega =>
        rw [hxo] at hxle
        rcases hxle with hlt | heq
        · exact False.elim (OrdIdx.not_omega_lt _ hlt)
        · cases heq
  have haux : ∀ t : Term, Term.SubscriptsLt (.fin (M + 1)) t →
      (∀ x ∈ t, x.ord = .fin 0) → oM M t < ΩN 1 := by
    intro t
    induction t with
    | nil => intro _ _; exact omegaN_pos 1
    | cons x xs ih =>
      intro hts hto
      cases x with | D u d =>
      have hu : u = .fin 0 := hto (.D u d) List.mem_cons_self
      subst hu
      have hx_lt : oMP M (.D (.fin 0) d) < ΩN 1 := by
        simp only [oMP, dif_pos (Nat.zero_lt_succ M)]
        exact bPsi_lt_omegaN_succ M (oM M d) ⟨0, Nat.zero_lt_succ M⟩
      exact omegaN_succ_add hx_lt (ih hts.2 fun y hy => hto y (List.mem_cons_of_mem _ hy))
  exact haux a.val hsub hord

theorem oM_lt_bPsi_capN_of_cutLt {M : ℕ} {a : Cut} (ha : CutLt a (level M)) :
    oM M a.val < bPsi M (capN M) ⟨0, Nat.zero_lt_succ M⟩ := by
  have hsub : Term.SubscriptsLt (.fin (M + 1)) a.val := (cutLt_level_iff_subscriptsLt M a).1 ha
  have hot : IsOTBelow (.fin (M + 1)) a.val := ⟨a.2.1, hsub⟩
  have hmem : bCl M (capN M) ⟨0, Nat.zero_lt_succ M⟩ (oM M a.val) := by
    rw [oM_mem_bCl_iff M hot]
    intro c hc
    exact oM_lt_capN M (isOTBelow_of_mem_G hot hc).2
  exact bCl_inter_lt_eq hmem (oM_lt_omega1_of_cut ha)

theorem exists_cut_oM (M : ℕ) {α : Ord0}
    (hα : α < bPsi M (capN M) ⟨0, Nat.zero_lt_succ M⟩) :
    ∃ c : Cut, CutLt c (level M) ∧ oM M c.val = α := by
  have hmem : bCl M (capN M) ⟨0, Nat.zero_lt_succ M⟩ α := bCl_of_lt_bPsi hα
  obtain ⟨t, ht, hteq⟩ := bCl_capN_surj M hmem
  have hlt_om1 : oM M t < ΩN 1 :=
    hteq.symm ▸ hα.trans (bPsi_lt_omegaN_succ M (capN M) ⟨0, Nat.zero_lt_succ M⟩)
  have ht_cut : TLT t omegaCut := tlt_omegaCut_of_oM_lt_omega1 ht hlt_om1
  let c : Cut := ⟨t, ht.1, ht_cut⟩
  have hc_lt : CutLt c (level M) := (cutLt_level_iff_subscriptsLt M c).2 ht.2
  exact ⟨c, hc_lt, hteq⟩

private theorem index_le_oM (M : ℕ) : ∀ a : Cut, CutLt a (level M) → index a ≤ oM M a.val := by
  intro a
  refine cut_wf.induction (C := fun a => CutLt a (level M) → index a ≤ oM M a.val) a fun a ih ha => ?_
  apply le_of_not_gt
  intro hgt
  obtain ⟨b, hba, hbeq⟩ := index_surj hgt
  have hblev : CutLt b (level M) := TLT_trans hba ha
  have hbo : index b ≤ oM M b.val := ih b hba hblev
  have hlt : oM M b.val < oM M a.val :=
    oM_strictMono M
      ⟨b.2.1, (cutLt_level_iff_subscriptsLt M b).1 hblev⟩
      ⟨a.2.1, (cutLt_level_iff_subscriptsLt M a).1 ha⟩
      hba
  exact (hbo.trans_lt hlt).ne hbeq

private theorem oM_le_index (M : ℕ) {α : Ord0}
    (hα : α < bPsi M (capN M) ⟨0, Nat.zero_lt_succ M⟩) :
    ∀ c : Cut, CutLt c (level M) → oM M c.val = α → α ≤ index c := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro c hc hev
    by_contra! hlt
    obtain ⟨b, hbM, hbev⟩ := exists_cut_oM M (hlt.trans hα)
    have hbc : CutLt b c := by
      have hb_ot : IsOTBelow (.fin (M + 1)) b.val :=
        ⟨b.2.1, (cutLt_level_iff_subscriptsLt M b).1 hbM⟩
      have hc_ot : IsOTBelow (.fin (M + 1)) c.val :=
        ⟨c.2.1, (cutLt_level_iff_subscriptsLt M c).1 hc⟩
      rcases CutLt.trichotomy b c with h1 | rfl | h3
      · exact h1
      · rw [hev] at hbev; exact (hlt.ne hbev.symm).elim
      · have := oM_strictMono M hc_ot hb_ot h3
        rw [hev, hbev] at this
        exact (lt_asymm hlt this).elim
    have hle : index c ≤ index b := ih (index c) hlt (hlt.trans hα) b hbM hbev
    exact hle.not_gt ((Ordinal.typein_lt_typein CutLt).2 hbc)

/-- Exact evaluation identity on every cut below `level M`: `index a = oM M a.val`. -/
theorem index_eq_oM (M : ℕ) {a : Cut} (ha : CutLt a (level M)) :
    index a = oM M a.val :=
  le_antisymm (index_le_oM M a ha)
    (oM_le_index M (oM_lt_bPsi_capN_of_cutLt ha) a ha rfl)

/-- Exact relation isomorphism between `{a : Cut // CutLt a (level M)}` with `CutLt`
and `Set.Iio (bPsi M (capN M) 0)` with `<`, for every `M : ℕ`. -/
noncomputable def levelRelIso (M : ℕ) :
    RelIso (Subrel CutLt {a : Cut | CutLt a (level M)})
           (Subrel (· < ·) (Set.Iio (bPsi M (capN M) ⟨0, Nat.zero_lt_succ M⟩))) := by
  let f : {a : Cut // CutLt a (level M)} → Set.Iio (bPsi M (capN M) ⟨0, Nat.zero_lt_succ M⟩) :=
    fun a => ⟨oM M a.1.val, oM_lt_bPsi_capN_of_cutLt a.2⟩
  have hiff : ∀ a b : {a : Cut // CutLt a (level M)},
      Subrel (· < ·) (Set.Iio (bPsi M (capN M) ⟨0, Nat.zero_lt_succ M⟩)) (f a) (f b) ↔
      Subrel CutLt {a : Cut | CutLt a (level M)} a b := by
    intro a b
    change oM M a.1.val < oM M b.1.val ↔ CutLt a.1 b.1
    rw [← index_eq_oM M a.2, ← index_eq_oM M b.2]
    exact index_lt_iff
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : index a.1 = index b.1 := by
      rw [index_eq_oM M a.2, index_eq_oM M b.2]
      exact congrArg Subtype.val hab
    exact Subtype.ext (index_injective hval)
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨c, hc, hce⟩ := exists_cut_oM M hx
    exact ⟨⟨c, hc⟩, Subtype.ext hce⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {a b} => hiff a b⟩

/-- Exact ordinal index of every Carlson–Buchholz cut level `level M` (`M : ℕ`):
`index (level M) = bPsi M (capN M) 0`. -/
theorem index_level_eq_bPsi (M : ℕ) :
    index (level M) = bPsi M (capN M) ⟨0, Nat.zero_lt_succ M⟩ := by
  apply le_antisymm
  · apply le_of_not_gt
    intro hgt
    obtain ⟨c, hc, hceq⟩ := index_surj hgt
    exact (oM_lt_bPsi_capN_of_cutLt hc).ne (index_eq_oM M hc ▸ hceq)
  · by_contra! hlt
    obtain ⟨c, hcM, hcev⟩ := exists_cut_oM M hlt
    have hle : index (level M) ≤ index c := oM_le_index M hlt c hcM hcev
    exact hle.not_gt ((Ordinal.typein_lt_typein CutLt).2 hcM)

/-- Exact uniform representation of Carlson's Buchholz ordinal `O`:
`O = ⨆ n : ℕ, bPsi n (capN n) 0`. -/
theorem O_eq_iSup_bPsi :
    DotBuchholzReference.O = ⨆ n : ℕ, bPsi n (capN n) ⟨0, Nat.zero_lt_succ n⟩ := by
  rw [level_sup]
  congr 1
  funext n
  exact index_level_eq_bPsi n

/-- Level-0 calibration: `bPsi 0 (capN 0) 0 = ε_ 0`. -/
theorem bPsi_zero_eq_epsilon0 :
    bPsi 0 (capN 0) ⟨0, Nat.zero_lt_succ 0⟩ = ε_ 0 := by
  rw [← index_level_eq_bPsi 0, index_level_zero]

/-- Level-1 calibration: `bPsi 1 (capN 1) 0 = howardThreshold` (Bachmann–Howard ordinal). -/
theorem bPsi_one_eq_howard :
    bPsi 1 (capN 1) ⟨0, Nat.zero_lt_succ 1⟩ = howardThreshold := by
  rw [← index_level_eq_bPsi 1]
  exact le_antisymm index_level_one_le_howard howardThreshold_le_index_level1

/-- Comparison with `ConeBuchholzNCardinal.psiN`: for all `M ≥ 1`,
`bPsi M (capN M) 0 ≤ psiN M 0 (capN M)`. -/
theorem bPsi_le_psiN {M : ℕ} (hM : 1 ≤ M) :
    bPsi M (capN M) ⟨0, Nat.zero_lt_succ M⟩ ≤ psiN M 0 (capN M) := by
  rw [← index_level_eq_bPsi M]
  exact index_level_le_psiN hM

/-! #### `R1Calculator` kernel check below `ε_ 0` (`bPsi 0 (capN 0) 0`) -/

/-- `R1Calculator` kernel check: `endpoint (ω) = ω + 1` and `intervalCheck ω (ω + 1) = true`,
corroborating the Cantor normal form arithmetic below `ε_ 0 = bPsi 0 (capN 0) 0`. -/
example : R1Calculator.endpoint
    (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero) =
    ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero) := by
  decide

example : R1Calculator.intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero, by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero),
      by decide⟩ = true := by
  decide

end ExactLevelCalibration

#print axioms levelRelIso
#print axioms index_eq_oM
#print axioms index_level_eq_bPsi
#print axioms O_eq_iSup_bPsi
#print axioms bPsi_zero_eq_epsilon0
#print axioms bPsi_one_eq_howard
#print axioms bPsi_le_psiN

end LogicUnity.CrossRepo.ConeBuchholzExactLevels

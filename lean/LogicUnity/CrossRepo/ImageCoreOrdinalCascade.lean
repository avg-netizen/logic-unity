import LogicUnity.CrossRepo.ImageCoreOrdinalExponent

/-!
# Veblen ε-cascade across width levels and the ζ₀ = φ(2, 0) bound for wide triples

Using `Width.exp_wdepth` and `Width.wforces_exp` from `ImageCoreOrdinalExponent`,
this module proves that every step down in width level cascades by the normal
enumeration of ε-numbers (`epsEnum`):

  `WDepth reg (n + 1) β a → WDepth reg n (epsEnum β) a`

Consequently:
- `Width reg 2 a b` already forces `Depth reg epsZero a` (finite support of 5 points).
- `Width reg (n + 1) a b` forces `Depth reg (epsEnum^[n] 1) a` (finite support of
  `≤ n + 4` points).
- `Wide reg a b` (hence any triple `Fact [a, b, z] 1` with a limit roof `z`)
  forces `Depth reg zetaZero a` where `zetaZero = ⨆ n, epsEnum^[n] 1 = φ(2, 0)`
  is the least fixed point of `epsEnum` above `0`, giving
  `position p + zetaZero ≤ position a` for every `p < a`.
-/

namespace LogicUnity.CrossRepo.ImageCoreOrdinal

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Ordinal
open scoped Ordinal

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t w x y : Ω} {l n m : ℕ}
variable {A F G K L R H : Finset Ω} {f g h : Ω → Ω}
variable {α β γ θ δ η : Ordinal.{u}}
variable (reg : Reg Ω)
local notation "O" => botI reg

/-! ## Part 1: Iterated ω-exponentiation, `nextEps`, `epsEnum`, `epsZero`, `zetaZero` -/

/-- `k`-fold ω-exponentiation starting from `α`. -/
noncomputable def iterOpow : ℕ → Ordinal.{u} → Ordinal.{u}
  | 0, α => α
  | k + 1, α => ω ^ iterOpow k α

theorem iterOpow_zero (α : Ordinal.{u}) : iterOpow 0 α = α := rfl

theorem iterOpow_succ (k : ℕ) (α : Ordinal.{u}) :
    iterOpow (k + 1) α = ω ^ iterOpow k α := rfl

theorem succ_lt_opow_succ (α : Ordinal.{u}) : α + 1 < (ω : Ordinal.{u}) ^ (α + 1) := by
  have hle : α + 1 ≤ (ω : Ordinal.{u}) ^ (α + 1) :=
    (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)).strictMono.id_le _
  refine hle.lt_of_ne fun heq => ?_
  have hlim : Order.IsSuccLimit ((ω : Ordinal.{u}) ^ (α + 1)) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
      (bot_le.trans_lt (Order.lt_succ α)).ne'
  rw [← heq, ← Order.succ_eq_add_one] at hlim
  exact Order.not_isSuccLimit_succ α hlim

theorem iterOpow_step_lt (α : Ordinal.{u}) (k : ℕ) :
    iterOpow k (α + 1) < iterOpow (k + 1) (α + 1) := by
  induction k with
  | zero => exact succ_lt_opow_succ α
  | succ k ih =>
    exact (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)).strictMono ih

theorem iterOpow_strictMono (α : Ordinal.{u}) :
    StrictMono (fun k : ℕ => iterOpow k (α + 1)) :=
  strictMono_nat_of_lt_succ (iterOpow_step_lt α)

/-- Least ε-number strictly greater than `α`. -/
noncomputable def nextEps (α : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ k : ℕ, iterOpow k (α + 1)

theorem iterOpow_le_nextEps (α : Ordinal.{u}) (k : ℕ) :
    iterOpow k (α + 1) ≤ nextEps α :=
  Ordinal.le_iSup (fun j : ℕ => iterOpow j (α + 1)) k

theorem lt_nextEps_iff {α γ : Ordinal.{u}} :
    γ < nextEps α ↔ ∃ k : ℕ, γ < iterOpow k (α + 1) := by
  simpa only [nextEps] using Ordinal.lt_iSup_iff (f := fun k : ℕ => iterOpow k (α + 1))

theorem lt_nextEps (α : Ordinal.{u}) : α < nextEps α :=
  (Order.lt_succ α).trans_le (by
    rw [Order.succ_eq_add_one]
    exact iterOpow_le_nextEps α 0)

theorem isSuccLimit_nextEps (α : Ordinal.{u}) : Order.IsSuccLimit (nextEps α) := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(bot_le.trans_lt (lt_nextEps α)).ne', fun γ hγ => ?_⟩
  obtain ⟨k, hk⟩ := lt_nextEps_iff.mp hγ.1
  exact hγ.2 hk ((iterOpow_step_lt α k).trans_le (iterOpow_le_nextEps α (k + 1)))

theorem opow_nextEps (α : Ordinal.{u}) : (ω : Ordinal.{u}) ^ nextEps α = nextEps α := by
  have hN := Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)
  refine le_antisymm ?_ (hN.strictMono.id_le _)
  rw [hN.apply_of_isSuccLimit (isSuccLimit_nextEps α)]
  refine Ordinal.iSup_le fun ⟨β, hβ⟩ => ?_
  obtain ⟨k, hk⟩ := lt_nextEps_iff.mp hβ
  exact (hN.strictMono hk).le.trans (iterOpow_le_nextEps α (k + 1))

/-- Normal enumeration of ε-numbers starting with `epsEnum 0 = 0`, `epsEnum 1 = ε₀`,
`epsEnum (β + 1) = nextEps (epsEnum β)`, and continuous at limits. -/
noncomputable def epsEnum (β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn β 0 (fun _ r => nextEps r) (fun _ _ f => ⨆ γ : Set.Iio _, f γ.1 γ.2)

theorem epsEnum_zero : epsEnum (0 : Ordinal.{u}) = 0 :=
  Ordinal.limitRecOn_zero _ _ _

theorem epsEnum_add_one (β : Ordinal.{u}) : epsEnum (β + 1) = nextEps (epsEnum β) := by
  rw [epsEnum, Ordinal.limitRecOn_add_one]
  rfl

theorem epsEnum_limit {β : Ordinal.{u}} (h : Order.IsSuccLimit β) :
    epsEnum β = ⨆ γ : Set.Iio β, epsEnum γ.1 := by
  rw [epsEnum, Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

theorem epsEnum_strictMono : StrictMono (epsEnum : Ordinal.{u} → Ordinal.{u}) := by
  intro α β h
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => exact (not_lt_of_ge bot_le h).elim
  | add_one β ih =>
    rw [epsEnum_add_one]
    rcases (Order.le_of_lt_succ h).lt_or_eq with hlt | rfl
    · exact (ih hlt).trans (lt_nextEps _)
    · exact lt_nextEps _
  | limit β hlim ih =>
    rw [epsEnum_limit hlim]
    have hsucc : Order.succ α < β := hlim.succ_lt h
    exact (ih (Order.succ α) hsucc (Order.lt_succ α)).trans_le
      (Ordinal.le_iSup (fun γ : Set.Iio β => epsEnum γ.1) ⟨Order.succ α, hsucc⟩)

theorem epsEnum_isNormal : Order.IsNormal (epsEnum : Ordinal.{u} → Ordinal.{u}) :=
  Order.isNormal_iff.mpr ⟨epsEnum_strictMono, fun β hlim γ hγ => by
    rw [epsEnum_limit hlim]
    exact Ordinal.iSup_le fun ⟨δ, hδ⟩ => hγ δ hδ⟩

theorem opow_epsEnum_of_pos {β : Ordinal.{u}} (hβ : 0 < β) :
    (ω : Ordinal.{u}) ^ epsEnum β = epsEnum β := by
  induction β using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl _ hβ).elim
  | add_one β _ =>
    rw [epsEnum_add_one]
    exact opow_nextEps _
  | limit β hlim ih =>
    have hN := Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)
    refine le_antisymm ?_ (hN.strictMono.id_le _)
    have hlimE : Order.IsSuccLimit (epsEnum β) := by
      refine Ordinal.isSuccLimit_iff.mpr ⟨?_, fun γ hγ => ?_⟩
      · have h0 : (0 : Ordinal.{u}) < epsEnum β := by
          rw [← epsEnum_zero]; exact epsEnum_strictMono hβ
        exact h0.ne'
      · obtain ⟨δ, hδβ, hγδ⟩ := (epsEnum_isNormal.lt_iff_exists_lt hlim).mp hγ.1
        exact hγ.2 hγδ (epsEnum_strictMono hδβ)
    rw [hN.apply_of_isSuccLimit hlimE]
    refine Ordinal.iSup_le fun ⟨γ, hγ⟩ => ?_
    obtain ⟨δ, hδβ, hγδ⟩ := (epsEnum_isNormal.lt_iff_exists_lt hlim).mp hγ
    have hδ1 : δ + 1 < β := by
      rw [← Order.succ_eq_add_one]; exact hlim.succ_lt hδβ
    have hpos : 0 < δ + 1 := bot_le.trans_lt (Order.lt_succ δ)
    have hle : γ ≤ epsEnum (δ + 1) := hγδ.le.trans (epsEnum_strictMono (Order.lt_succ δ)).le
    calc
      (ω : Ordinal.{u}) ^ γ ≤ ω ^ epsEnum (δ + 1) := hN.monotone hle
      _ = epsEnum (δ + 1) := ih (δ + 1) hδ1 hpos
      _ ≤ epsEnum β := (epsEnum_strictMono hδ1).le

/-- `ε₀ = epsEnum 1 = nextEps 0`. -/
noncomputable def epsZero : Ordinal.{u} := epsEnum 1

theorem epsZero_eq_nextEps_zero : epsZero.{u} = nextEps 0 := by
  simpa only [epsZero, zero_add, epsEnum_zero] using epsEnum_add_one (0 : Ordinal.{u})

theorem opow_epsZero : (ω : Ordinal.{u}) ^ epsZero.{u} = epsZero.{u} :=
  opow_epsEnum_of_pos zero_lt_one

theorem one_lt_epsZero : (1 : Ordinal.{u}) < epsZero.{u} := by
  rw [epsZero_eq_nextEps_zero]
  have h01 : (1 : Ordinal.{u}) = iterOpow 0 (0 + 1) := by simp [iterOpow]
  rw [h01]
  exact (iterOpow_step_lt 0 0).trans_le (iterOpow_le_nextEps 0 1)

theorem iter_epsEnum_step_lt (n : ℕ) :
    epsEnum^[n] (1 : Ordinal.{u}) < epsEnum^[n + 1] (1 : Ordinal.{u}) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_add, Function.iterate_zero, Function.iterate_one, id_eq, epsZero] using
      one_lt_epsZero
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using epsEnum_strictMono ih

theorem iter_epsEnum_strictMono :
    StrictMono (fun n : ℕ => epsEnum^[n] (1 : Ordinal.{u})) :=
  strictMono_nat_of_lt_succ iter_epsEnum_step_lt

/-- `ζ₀ = φ(2, 0)`: the least fixed point of `epsEnum` above `0`. -/
noncomputable def zetaZero : Ordinal.{u} :=
  ⨆ n : ℕ, epsEnum^[n] (1 : Ordinal.{u})

theorem iter_epsEnum_le_zetaZero (n : ℕ) :
    epsEnum^[n] (1 : Ordinal.{u}) ≤ zetaZero.{u} :=
  Ordinal.le_iSup (fun k : ℕ => epsEnum^[k] (1 : Ordinal.{u})) n

theorem lt_zetaZero_iff {γ : Ordinal.{u}} :
    γ < zetaZero.{u} ↔ ∃ n : ℕ, γ < epsEnum^[n] (1 : Ordinal.{u}) := by
  simpa only [zetaZero] using Ordinal.lt_iSup_iff (f := fun k : ℕ => epsEnum^[k] (1 : Ordinal.{u}))

theorem one_lt_zetaZero : (1 : Ordinal.{u}) < zetaZero.{u} :=
  one_lt_epsZero.trans_le (by simpa only [Function.iterate_one, epsZero] using iter_epsEnum_le_zetaZero 1)

theorem epsZero_lt_zetaZero : epsZero.{u} < zetaZero.{u} := by
  have h1 : epsZero.{u} = epsEnum^[1] 1 := by simp [epsZero]
  rw [h1]
  exact (iter_epsEnum_step_lt 1).trans_le (iter_epsEnum_le_zetaZero 2)

theorem isSuccLimit_zetaZero : Order.IsSuccLimit zetaZero.{u} := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(zero_lt_one.trans one_lt_zetaZero).ne', fun γ hγ => ?_⟩
  obtain ⟨n, hn⟩ := lt_zetaZero_iff.mp hγ.1
  exact hγ.2 hn ((iter_epsEnum_step_lt n).trans_le (iter_epsEnum_le_zetaZero (n + 1)))

theorem epsEnum_zetaZero : epsEnum zetaZero.{u} = zetaZero.{u} := by
  refine le_antisymm ?_ (epsEnum_isNormal.strictMono.id_le _)
  rw [epsEnum_isNormal.apply_of_isSuccLimit isSuccLimit_zetaZero]
  refine Ordinal.iSup_le fun ⟨β, hβ⟩ => ?_
  obtain ⟨n, hn⟩ := lt_zetaZero_iff.mp hβ
  have hstep : epsEnum (epsEnum^[n] (1 : Ordinal.{u})) = epsEnum^[n + 1] 1 := by
    rw [Function.iterate_succ_apply']
  exact (epsEnum_strictMono hn).le.trans (hstep.le.trans (iter_epsEnum_le_zetaZero (n + 1)))

theorem opow_zetaZero : (ω : Ordinal.{u}) ^ zetaZero.{u} = zetaZero.{u} :=
  opow_epsEnum_of_pos (zero_lt_one.trans one_lt_zetaZero) |>.trans epsEnum_zetaZero |> fun h => by
    rwa [epsEnum_zetaZero] at h

/-! ## Part 2: The ε-cascade across width levels -/

/-- **Width-level ε-cascade:** dropping one unit of width upgrades `WDepth` by `epsEnum`. -/
theorem WDepth.lower_eps (n : ℕ) (β : Ordinal.{u}) :
    ∀ a : Ω, WDepth reg (n + 1) β a → WDepth reg n (epsEnum β) a := by
  classical
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro a _
    rw [epsEnum_zero]
    exact WDepth.zero reg n a
  | add_one β ih =>
    intro a ha
    rw [epsEnum_add_one]
    have stepM : ∀ m : ℕ, ∀ p < a, ∃ r, p < r ∧ r < a ∧ Width reg (n + 1) r a ∧
        ∃ H : Finset Ω, (∀ y ∈ H, y < a) ∧
          WForces reg n (iterOpow m (epsEnum β + 1)) r H := by
      intro m
      induction m with
      | zero =>
        intro p hp
        obtain ⟨r₁, pr₁, r₁a, wr₁a, H₁, ltH₁, hH₁⟩ :=
          (wdepth_iff reg).mp ha β (Order.lt_succ β) p hp
        have hH₁n : WForces reg n (epsEnum β) r₁ H₁ :=
          ⟨hH₁.1, fun f kf => ih (f r₁) (hH₁.2 f kf)⟩
        have neH₁ : H₁.Nonempty := ⟨r₁, hH₁.1⟩
        let q₁ := H₁.max' neH₁
        have hq₁ : q₁ < a := ltH₁ q₁ (H₁.max'_mem neH₁)
        have hpos : (0 : Ordinal.{u}) < β + 1 := bot_le.trans_lt (Order.lt_succ β)
        obtain ⟨r₂, q₁r₂, r₂a, wr₂a, _, _, _⟩ :=
          (wdepth_iff reg).mp ha 0 hpos q₁ hq₁
        obtain ⟨r₃, r₂r₃, r₃a, wr₃a, _, _, _⟩ :=
          (wdepth_iff reg).mp ha 0 hpos r₂ r₂a
        have r₁r₂ : r₁ < r₂ := (H₁.le_max' r₁ hH₁.1).trans_lt q₁r₂
        have wr₁₂ : Width reg (n + 1) r₁ r₂ := wr₁a.tree wr₂a r₁r₂
        have hfac : Fact [r₁, r₂, run reg r₂ (n + 2)] 1 := wr₁₂.row
        have hrtz : run reg r₂ (n + 1) < run reg r₂ (n + 2) := (run_cov reg r₂ (n + 1)).1
        have hF := Width.wforces_exp reg hfac hrtz (WForces.zero reg n r₂) hH₁n
          (fun y hy => (H₁.le_max' y hy).trans_lt q₁r₂)
        rw [Ordinal.opow_zero] at hF
        refine ⟨r₁, pr₁, r₁a, wr₁a, _, ?_, hF⟩
        intro y hy
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with (hy | rfl) | rfl | hy
        · exact ltH₁ y hy
        · exact r₂a
        · exact (run_lt_of_limit reg r₂r₃ wr₃a.pin.no_prev (n + 2)).trans r₃a
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact (run_lt_of_limit reg r₂r₃ wr₃a.pin.no_prev i).trans r₃a
      | succ m ihm =>
        intro p hp
        have hpos : (0 : Ordinal.{u}) < β + 1 := bot_le.trans_lt (Order.lt_succ β)
        obtain ⟨r₁, pr₁, r₁a, wr₁a, _, _, _⟩ :=
          (wdepth_iff reg).mp ha 0 hpos p hp
        obtain ⟨r₂, r₁r₂, r₂a, wr₂a, K, ltK, hK⟩ := ihm r₁ r₁a
        obtain ⟨r₃, r₂r₃, r₃a, wr₃a, _, _, _⟩ :=
          (wdepth_iff reg).mp ha 0 hpos r₂ r₂a
        have wr₁₂ : Width reg (n + 1) r₁ r₂ := wr₁a.tree wr₂a r₁r₂
        have hfac : Fact [r₁, r₂, run reg r₂ (n + 2)] 1 := wr₁₂.row
        have hrtz : run reg r₂ (n + 1) < run reg r₂ (n + 2) := (run_cov reg r₂ (n + 1)).1
        have hF := Width.wforces_exp reg hfac hrtz hK (WForces.zero reg n r₁)
          (by simp [r₁r₂])
        rw [zero_add] at hF
        refine ⟨r₁, pr₁, r₁a, wr₁a, _, ?_, hF⟩
        intro y hy
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with (rfl | hy) | rfl | hy
        · exact r₁a
        · exact ltK y hy
        · exact (run_lt_of_limit reg r₂r₃ wr₃a.pin.no_prev (n + 2)).trans r₃a
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact (run_lt_of_limit reg r₂r₃ wr₃a.pin.no_prev i).trans r₃a
    rw [wdepth_iff]
    intro η hη p hp
    obtain ⟨m, hm⟩ := lt_nextEps_iff.mp hη
    obtain ⟨r, pr, ra, wra, H, ltH, hH⟩ := stepM m p hp
    exact ⟨r, pr, ra, wra.mono (Nat.le_succ n), H, ltH, hH.mono reg hm.le⟩
  | limit β hlim ih =>
    intro a ha
    apply WDepth.of_forall_lt
    intro η hη
    obtain ⟨γ, hγβ, hηγ⟩ := (epsEnum_isNormal.lt_iff_exists_lt hlim).mp hη
    exact ⟨epsEnum γ, epsEnum_strictMono hγβ, hηγ, ih γ hγβ a (ha.mono reg hγβ.le)⟩

/-- Iterated ε-cascade all the way down to level 0 (`Depth`). -/
theorem WDepth.lower_iter_eps (n : ℕ) (β : Ordinal.{u}) (a : Ω)
    (h : WDepth reg n β a) : Depth reg (epsEnum^[n] β) a := by
  induction n generalizing β with
  | zero => exact (wdepth_zero_iff reg β a).mp h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (epsEnum β) (WDepth.lower_eps reg n β a h)

/-! ## Part 3: Concrete depth & forcing for `Width (n + 1)` and `Wide` -/

/-- Every `Width reg (n + 1) a b` yields `WDepth reg n 1 a` (cofinal incoming width-`n` pins). -/
theorem Width.wdepth_one (w : Width reg (n + 1) a b) : WDepth reg n 1 a := by
  rw [wdepth_iff]
  intro β hβ p hp
  have hβ0 : β = 0 := Order.lt_one_iff.mp hβ
  subst hβ0
  obtain ⟨r, ra, pr, wra⟩ := w.incoming {p} (by simpa using hp)
  exact ⟨r, pr p (Finset.mem_singleton_self p), ra, wra, {r}, by simp [ra], WForces.zero reg n r⟩

/-- **`Width reg (n + 1) a b` forces `Depth reg (epsEnum^[n] 1) a`.**
In particular `Width reg 2 a b` already gives `Depth reg epsZero a`. -/
theorem Width.depth_iter_eps (w : Width reg (n + 1) a b) :
    Depth reg (epsEnum^[n] (1 : Ordinal.{u})) a :=
  WDepth.lower_iter_eps reg n 1 a (Width.wdepth_one reg w)

theorem Width.depth_two_epsZero (w : Width reg 2 a b) : Depth reg epsZero.{u} a := by
  simpa only [Function.iterate_one, epsZero] using Width.depth_iter_eps reg w

/-- Finite support forcing `Depth reg (epsEnum^[n] 1) a` on `≤ n + 4` points. -/
theorem Width.forces_iter_eps [DecidableEq Ω] (h : Fact [a, b, z] 1) (rtz : run reg b (n + 1) < z) :
    Forces reg (epsEnum^[n] (1 : Ordinal.{u})) a
      (insert a (insert z ((Finset.range (n + 2)).image (run reg b)))) := by
  let S₀ : Finset Ω := insert a (insert z ((Finset.range (n + 2)).image (run reg b)))
  have haS : a ∈ S₀ := Finset.mem_insert_self _ _
  have hzS : z ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ir : ∀ i ≤ n + 1, run reg b i ∈ S₀ := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (run reg b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  have hbS : b ∈ S₀ := ir 0 (Nat.zero_le _)
  refine ⟨haS, fun g kg => ?_⟩
  have kg' : PosCopy O S₀ g := kg
  have hfac : Fact [g a, g b, g z] 1 := by
    simpa only [List.map_cons, List.map_nil] using
      kg'.2.2 [a, b, z] 1 (by simp [haS, hbS, hzS]) h
  have hrun : run reg (g b) (n + 1) ≤ g (run reg b (n + 1)) :=
    run_le_of_map reg (fun i hi =>
      kg.1 _ (ir i hi.le) _ (ir (i + 1) hi) (run_cov reg b i).1) le_rfl
  exact Width.depth_iter_eps reg (show Width reg (n + 1) (g a) (g b) from
    ⟨g z, hrun.trans_lt (kg.1 _ (ir (n + 1) le_rfl) _ hzS rtz), hfac⟩)

/-- **`Wide reg a b` reaches `Depth reg zetaZero a` (`ζ₀ = φ(2, 0)`).** -/
theorem Wide.depth_zetaZero (v : Wide reg a b) : Depth reg zetaZero.{u} a := by
  rw [depth_iff]
  intro β hβ p hp
  obtain ⟨n, hn⟩ := lt_zetaZero_iff.mp hβ
  exact (depth_iff reg).mp (Width.depth_iter_eps reg (v (n + 1))) β hn p hp

/-- **Height bound for `Wide reg a b`:** `position p + ζ₀ ≤ position a` for every `p < a`. -/
theorem Wide.height_zetaZero (v : Wide reg a b) (pa : p < a) :
    position p + zetaZero.{u} ≤ position a := by
  have h := (Wide.depth_zetaZero reg v).height reg pa
  rwa [opow_zetaZero] at h

#print axioms opow_nextEps
#print axioms epsEnum_isNormal
#print axioms epsEnum_zetaZero
#print axioms opow_zetaZero
#print axioms WDepth.lower_eps
#print axioms Width.depth_iter_eps
#print axioms Width.forces_iter_eps
#print axioms Wide.depth_zetaZero
#print axioms Wide.height_zetaZero

end LogicUnity.CrossRepo.ImageCoreOrdinal

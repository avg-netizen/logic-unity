import LogicUnity.CrossRepo.AppReverseF
import LogicUnity.CrossRepo.BOQiFloorEnvelope

/-! # Where a converse family would have to live in the BO floor hierarchy

`AppReverseF` shows that no fixed stable tape realizes the converse
`F(r) < g(f(P_r, r+c+1))` with a primitive recursive `g`. Here the
floor stages `Floor.bare n` (all ranked, all valid and stable) are
used to quantify how fast a family `P_r = Floor.bare (h r)` would have
to climb:

* `ack_bare_lt_F`: under total F, if `n + M + 1 ≤ 2^x + 1` and
  `c + 11 ≤ 2^x`, then `ack M (f(bare n, x+c+8)) < F(x+7)`.
* `no_slow_bo_supplier` (no F hypothesis): if for every `K` eventually
  `h r + K ≤ 2^(r-7)`, then `fun r => Floor.bare (h r)` is not a supplier
  for any shift and any primitive recursive `g`.
* `no_constant_bo_supplier`, `no_constant_floor_supplier`: p_BO and the
  five-row floor are not constant suppliers either.

The stage index `2^(r-7)+1` is exactly the stage that p_BO itself takes
at input `r-7`. -/
namespace LogicUnity.CrossRepo.AppReverseFBO

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open RawBLPWellFormed BOGainLimit BOQiGrowth BOQiGrowthHierarchy QiEvaluator
open LaverFBridge AppDyadicCritical AppReverseF BOQiFloorEnvelope

/-- The floor stage function, padded by `1` at input `0`. -/
noncomputable def σ (n x : ℕ) : ℕ := if x = 0 then 1 else ρ n x

theorem σ_pos_eq {n x : ℕ} (hx : 0 < x) : σ n x = ρ n x := by
  simp [σ, hx.ne']

theorem σ_good (n : ℕ) : Good (σ n) := by
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · by_cases x0 : x = 0
    · subst x0
      by_cases y0 : y = 0
      · subst y0; exact le_rfl
      · have := (run_ρ n (Nat.pos_of_ne_zero y0)).input_lt_output
        simp only [σ, if_true, y0, if_false]; omega
    · have y0 : y ≠ 0 := by omega
      simp only [σ, x0, y0, if_false]
      exact mono_ρ n h
  · by_cases x0 : x = 0
    · simp [σ, x0]
    · simp only [σ, x0, if_false]
      exact (run_ρ n (Nat.pos_of_ne_zero x0)).input_lt_output

private theorem bare_prefix' {a b : ℕ} (le : a ≤ b) : Floor.bare a <+: Floor.bare b := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    exact ih.trans (by simp only [Floor.bare,Named.pairs,←List.append_assoc];exact List.prefix_append ..)

theorem σ_index_mono {a b : ℕ} (le : a ≤ b) (x : ℕ) : σ a x ≤ σ b x := by
  by_cases x0 : x = 0
  · simp [σ, x0]
  · have xp := Nat.pos_of_ne_zero x0
    rw [σ_pos_eq xp, σ_pos_eq xp]
    obtain ⟨y,h,bd,_⟩ := (run_ρ b xp).prefix_input_down
      (Two.bare_under b).2.1 (Two.bare_under b).2.2 (bare_prefix' le)
      (Two.bare_under a).2.1.base_len xp le_rfl
    exact ((run_ρ a xp).functional h) ▸ bd

theorem it_le_of_le {f g : ℕ → ℕ} (mg : Monotone g) (le : ∀ x, f x ≤ g x) :
    ∀ k x, it f k x ≤ it g k x
  | 0, _ => le_rfl
  | k+1, x => (le _).trans (mg (it_le_of_le mg le k x))

theorem it_σ_eq (m : ℕ) {x : ℕ} (hx : 0 < x) : ∀ k, it (σ m) k x = iter (ρ m) k x
  | 0 => rfl
  | k+1 => by
    have ih := it_σ_eq m hx k
    have pos : 0 < iter (ρ m) k x :=
      hx.trans_le (iter_count_mono (ρ_expansive m) x (Nat.zero_le k))
    simp only [it, ih, iter_succ, σ_pos_eq pos]

theorem σ_step (m x : ℕ) : it (σ m) (2^x) x ≤ σ (m+1) x := by
  by_cases x0 : x = 0
  · subst x0; simp [it, σ]
  · have xp := Nat.pos_of_ne_zero x0
    rw [it_σ_eq m xp, σ_pos_eq xp]
    exact iterate_previous_le m xp

/-- The successor tower over a floor stage stays below the floor stages. -/
theorem tower_σ_le (n : ℕ) : ∀ k x, tower (σ n) k x ≤ σ (n+k) x
  | 0, _ => le_rfl
  | k+1, x =>
    (it_le_of_le (σ_good (n+k)).mono (tower_σ_le n k) (2^x) x).trans (σ_step (n+k) x)

/-- **Rate bound in the floor hierarchy.** -/
theorem ack_bare_lt_F (H : Leveled) {c M n x w : ℕ} (hx : 0 < x) (pow : c + 11 ≤ 2^x)
    (idx : n + M + 1 ≤ 2^x + 1) (run : Computes (Floor.bare n) (x+c+8) w) :
    ack M w < sig H (uL (x+7)) := by
  have hw : w = σ n (x+(c+8)) := by
    rw [σ_pos_eq (by omega)]; exact run.functional (run_ρ n (by omega))
  obtain ⟨b,bo⟩ := computes_of_rank BOCutSeries.bo_exact_series x hx
  have hb : b = σ (2^x+1) x := by
    rw [σ_pos_eq hx]; exact (bo_is_bare bo).functional (run_ρ _ hx)
  have valid : Valid Named.bo := valid_iff_syntax.mpr (by decide)
  have F := AppDyadicOutputBound.pow_output_le_F H valid hx bo
  have len : Named.bo.length = 7 := by decide
  rw [len] at F
  have key := ack_after_shift_lt (σ_good n) M (c+8) x (by omega)
  have up : tower (σ n) (M+1) x ≤ b :=
    hb ▸ (tower_σ_le n (M+1) x).trans (σ_index_mono (by omega) x)
  rw [hw]
  exact key.trans_le (up.trans (Nat.lt_two_pow_self.le.trans F))

/-- **Slow floor families are not suppliers** (unconditional). -/
theorem no_slow_bo_supplier {h : ℕ → ℕ} {c : ℕ} {g : ℕ → ℕ} (pr : Nat.Primrec g)
    (slow : ∀ K, ∃ r0, ∀ r ≥ r0, h r + K ≤ 2^(r-7))
    (S : Supplier (fun r => Floor.bare (h r)) c g) : False := by
  have FT := ftotal_of_ranked_supplier S (fun r => by
    cases e : h r with
    | zero => exact ⟨0, HasRankRaw.zero (by decide)⟩
    | succ n => exact ⟨_, BOStageMatchedRanks.every_positive_bare_stage_exact n⟩)
  have H := leveled_of_F FT
  obtain ⟨M,hM⟩ := exists_lt_ack_of_nat_primrec pr
  obtain ⟨r0,hr0⟩ := slow (M + c + 11)
  obtain ⟨r,hr⟩ : ∃ r, r = max r0 8 := ⟨_, rfl⟩
  have bd := hr0 r (hr ▸ le_max_left _ _)
  have r8 : 8 ≤ r := hr ▸ le_max_right _ _
  obtain ⟨x,hxr⟩ : ∃ x, r = x + 7 := ⟨r-7, by omega⟩
  subst hxr
  have hx : 0 < x := by omega
  rw [Nat.add_sub_cancel] at bd
  obtain ⟨w,run⟩ := (total_of_leveled H (S.valid (x+7)) (Nat.succ_pos (x+7+c))).exists
  have up := F_lt_of_supplier H S run
  have run' : Computes (Floor.bare (h (x+7))) (x+c+8) w := by
    have e : x + 7 + c + 1 = x + c + 8 := by omega
    simpa [e] using run
  have down := ack_bare_lt_F H (M := M) hx (by omega) (by omega) run'
  have := hM w
  omega

theorem bo_stable : Stable Named.bo := stable_of_local (by decide)

/-- p_BO is not a constant supplier (unconditional). -/
theorem no_constant_bo_supplier {c : ℕ} {g : ℕ → ℕ} (pr : Nat.Primrec g)
    (S : Supplier (fun _ => Named.bo) c g) : False :=
  no_constant_supplier (valid_iff_syntax.mpr (by decide)) bo_stable
    (fun m hm => computes_of_rank BOCutSeries.bo_exact_series m hm) pr S

/-- The five-row floor is not a constant supplier (unconditional). -/
theorem no_constant_floor_supplier {c : ℕ} {g : ℕ → ℕ} (pr : Nat.Primrec g)
    (S : Supplier (fun _ => Floor.F) c g) : False := by
  obtain ⟨a,rank⟩ := Two.Param.floor_ranked
  exact no_constant_supplier (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
    (fun m hm => computes_of_rank rank m hm) pr S

end LogicUnity.CrossRepo.AppReverseFBO

#print axioms LogicUnity.CrossRepo.AppReverseFBO.tower_σ_le
#print axioms LogicUnity.CrossRepo.AppReverseFBO.ack_bare_lt_F
#print axioms LogicUnity.CrossRepo.AppReverseFBO.no_slow_bo_supplier
#print axioms LogicUnity.CrossRepo.AppReverseFBO.bo_stable
#print axioms LogicUnity.CrossRepo.AppReverseFBO.no_constant_bo_supplier
#print axioms LogicUnity.CrossRepo.AppReverseFBO.no_constant_floor_supplier

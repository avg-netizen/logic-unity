import LogicUnity.CrossRepo.RelativeKappaWallRecurrence

/-! The relative second recurrence across a witnessed fixed index.
The proof is the relative κ/wall induction from A-R1575, factored
so that its sole strict-arithmetic dependency is discharged by a
certified boundary case rather than a global below-the-first-ε premise.
The helper proofs are taken from that module (where they are private).
-/
namespace LogicUnity.CrossRepo.DotRelativeWitnessedRecurrence

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1
  rel1_refl rel1_between proper_rel1_dvd rel1_laws rel1_closed no_proper_rel1_below_first_limit)
open RnKappaIndex (Laws Closed Min1 Wall IsLh BoundedReach root IsKappaIndex
  wall_of_isLh exists_isLh root_le root_min root_mem isLeast_wall_ge)
open RnKappaRecursion (min1_zero min1_succ_of_wall isLeast_min1_gt_wall isLeast_min1_gt_of_isLh)
open RnCarlson2016Part1Sec2 (AddIndec fOp fOp_zero fOp_zero_le fOp_zero_eq_self_iff_dvd
  rem rem_lt div_add_rem rem_eq_zero_iff_dvd div_rem_unique
  IsRhoClosed IsRhoEmb IsRhoCovering lemma_2_2_3_f0 lemma_2_4_1_imp_2 lemma_2_4_2_imp_3)
open LogicUnity.CrossRepo.DotWilkenHeight (MinBelow relativeIndex relativeIndex_eq_typein
  relativeIndex_monotone relativeIndex_strict relativeIndex_cofinal
  rel2_refl relative_fOp_shift_grid relative_grid_restart successor_multiple_no_proper_first)
open LogicUnity.CrossRepo.RelativeMinShift (rel2_eq_of_min1 no_rel1_across_min1
  no_rel2_across_min1 min1_shift reach_offset_wall)


open RelativeKappaWallRecurrence

def RecData (ρ ξ : O) : Prop :=
HasRelKappa ρ ξ ∧
      BoundedReach (rel1 ρ) (relKappa ρ ξ) ∧
      RelWitnessed ρ (relLh ρ (relKappa ρ ξ)) ∧
      (∀ q₀ β, 0 < β → ξ = ρ * (q₀ + (ω : O) ^ β) →
        relLh ρ (relKappa ρ ξ) = relKappa ρ ξ + relLh ρ (relKappa ρ β)) ∧
      (∀ β, ξ = ρ * (ω : O) ^ β →
        relLh ρ (relKappa ρ ξ) = relKappa ρ ξ + relLh ρ (relKappa ρ β))

def WitnessedExceptions (ρ ξ : O) : Prop :=
  ∀ i≤ξ, ρ*(ω:O)^i=i → RecData ρ i

theorem exceptions_of_le {ρ i j : O} (E : WitnessedExceptions ρ j) (h : i≤j) :
    WitnessedExceptions ρ i := fun k ki=>E k (ki.trans h)

private theorem isSuccLimit_add_right (a : O) {b : O} (hb : Order.IsSuccLimit b) :
    Order.IsSuccLimit (a + b) :=
  Ordinal.isSuccLimit_add a hb

private theorem isSuccLimit_mul_right {a b : O} (ha : 0 < a) (hb : Order.IsSuccLimit b) :
    Order.IsSuccLimit (a * b) := by
  refine ⟨not_isMin_iff.2 ⟨0, mul_pos ha (pos_iff_ne_zero.2 hb.ne_bot)⟩, fun c hc => ?_⟩
  have hdiv : c / a < b := (Ordinal.lt_mul_iff_div_lt ha.ne').1 hc.lt
  have hdiv1 : c / a + 1 < b := by simpa [Order.succ_eq_add_one] using hb.succ_lt hdiv
  have hlt1 : c < a * (c / a + 1) := (Ordinal.lt_mul_iff_div_lt ha.ne').2 (lt_add_one _)
  exact hc.2 hlt1 ((mul_lt_mul_iff_right₀ ha).2 hdiv1)

private theorem isSuccLimit_one_lt {a : O} (ha : Order.IsSuccLimit a) : (1 : O) < a := by
  have h0 : (0 : O) < a := pos_iff_ne_zero.2 ha.ne_bot
  simpa [Order.succ_eq_add_one] using ha.succ_lt h0


private theorem isRhoClosed_insert_image_add {ρ κ : O} (hρ : 0 < ρ) (hDvd : ρ ∣ κ)
    {S : Finset O} (hScl : IsRhoClosed ρ (↑S : Set O)) :
    IsRhoClosed ρ (↑(insert κ (S.image (fun s => κ + s))) : Set O) := by
  refine (lemma_2_2_3_f0 hρ).2 fun x hx => ?_
  rcases Finset.mem_insert.1 hx with rfl | hx_im
  · rw [(fOp_zero_eq_self_iff_dvd hρ).2 hDvd]
    exact Finset.mem_insert_self _ _
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx_im
    rw [relative_fOp_shift_grid hρ hDvd]
    exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ ((lemma_2_2_3_f0 hρ).1 hScl s hs))


private theorem limit_cnf_last_term : ∀ q : O, Order.IsSuccLimit q →
    (∃ β : O, 0 < β ∧ q = (ω : O) ^ β) ∨
    (∃ q₀ β : O, 0 < β ∧ q₀ < q ∧ (ω : O) ^ β < q ∧ q = q₀ + (ω : O) ^ β) := by
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro hlim
    have hq0 : q ≠ 0 := hlim.ne_bot
    set β := Ordinal.log ω q
    have hpow_pos : 0 < (ω : O) ^ β := Ordinal.opow_pos β Ordinal.omega0_pos
    have hpow_le : (ω : O) ^ β ≤ q := Ordinal.opow_log_le_self ω hq0
    have hq_lt : q < (ω : O) ^ (β + 1) := by
      simpa [Order.succ_eq_add_one] using Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 q
    have hβ0 : 0 < β := by
      by_contra h0
      have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [h0', zero_add, Ordinal.opow_one] at hq_lt
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hq_lt
      cases n with
      | zero => exact hq0 rfl
      | succ k =>
        have hlt_succ : (k : O) < ((k + 1 : ℕ) : O) := by
          rw [Nat.cast_succ]; exact lt_add_one (k : O)
        have hbad := hlim.succ_lt hlt_succ
        rw [Order.succ_eq_add_one, ← Nat.cast_succ] at hbad
        exact lt_irrefl _ hbad
    -- Divide `q` by `ω^β`: `q = ω^β * d + r` with `r < ω^β` and `0 < d < ω`.
    have hd_lt_ω : q / (ω : O) ^ β < ω := by
      have h1 : q < (ω : O) ^ β * ω := by
        simpa [Ordinal.opow_add, Ordinal.opow_one] using hq_lt
      exact (Ordinal.lt_mul_iff_div_lt hpow_pos.ne').1 h1
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hd_lt_ω
    have hn_pos : 0 < n := by
      by_contra h0
      have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.cast_zero] at hn
      have hlt : q < (ω : O) ^ β := by
        have hdiv := Ordinal.div_add_mod q ((ω : O) ^ β)
        rw [hn, mul_zero, zero_add] at hdiv
        exact hdiv ▸ Ordinal.mod_lt q hpow_pos.ne'
      exact hlt.not_ge hpow_le
    set r := q % (ω : O) ^ β
    have hr_lt : r < (ω : O) ^ β := Ordinal.mod_lt q hpow_pos.ne'
    have hdiv_eq : (ω : O) ^ β * (n : O) + r = q := by
      rw [← hn]; exact Ordinal.div_add_mod q ((ω : O) ^ β)
    rcases eq_zero_or_pos r with hr0 | hr_pos
    · -- `r = 0`, so `q = ω^β * n`
      rw [hr0, add_zero] at hdiv_eq
      rcases Nat.eq_or_lt_of_le hn_pos with rfl | h1lt
      · left; exact ⟨β, hβ0, by simpa using hdiv_eq.symm⟩
      · right
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn_pos).symm⟩
        have hk_pos : 0 < k := by omega
        have hq₀_lt : (ω : O) ^ β * (k : O) < q := by
          rw [← hdiv_eq]
          exact (mul_lt_mul_iff_right₀ hpow_pos).2 (by exact_mod_cast Nat.lt_succ_self k)
        have hpow_lt : (ω : O) ^ β < q := by
          rw [← hdiv_eq]
          calc (ω : O) ^ β = (ω : O) ^ β * 1 := (mul_one _).symm
            _ < (ω : O) ^ β * ((k + 1 : ℕ) : O) :=
                (mul_lt_mul_iff_right₀ hpow_pos).2 (by exact_mod_cast h1lt)
        refine ⟨(ω : O) ^ β * (k : O), β, hβ0, hq₀_lt, hpow_lt, ?_⟩
        rw [← hdiv_eq, Nat.cast_succ, mul_add, mul_one]
    · -- `0 < r < ω^β ≤ q`: `r` must be a limit ordinal since `q = ω^β * n + r` is a limit!
      have hr_lim : Order.IsSuccLimit r := by
        refine ⟨not_isMin_iff.2 ⟨0, hr_pos⟩, fun b hb => ?_⟩
        have hlt_q : (ω : O) ^ β * (n : O) + b < q := by
          rw [← hdiv_eq]; exact (add_lt_add_iff_left _).2 hb.lt
        have hsucc_lt : (ω : O) ^ β * (n : O) + b + 1 < q := by
          simpa [Order.succ_eq_add_one] using hlim.succ_lt hlt_q
        rw [add_assoc, ← hdiv_eq, add_lt_add_iff_left] at hsucc_lt
        exact hb.2 (lt_add_one b) hsucc_lt
      have hr_lt_q : r < q := hr_lt.trans_le hpow_le
      rcases ih r hr_lt_q hr_lim with ⟨β', hβ'0, hr_eq⟩ | ⟨r₀, β', hβ'0, hr₀_lt, hpow'_lt, hr_eq⟩
      · right
        have hq₀_lt : (ω : O) ^ β * (n : O) < q := by
          rw [← hdiv_eq]; exact lt_add_of_pos_right _ hr_pos
        exact ⟨(ω : O) ^ β * (n : O), β', hβ'0, hq₀_lt, hr_eq ▸ hr_lt_q,
          by rw [← hdiv_eq, hr_eq]⟩
      · right
        have hq₀_lt : (ω : O) ^ β * (n : O) + r₀ < q := by
          rw [← hdiv_eq]; exact (add_lt_add_iff_left _).2 hr₀_lt
        exact ⟨(ω : O) ^ β * (n : O) + r₀, β', hβ'0, hq₀_lt, hpow'_lt.trans hr_lt_q,
          by rw [← hdiv_eq, hr_eq, add_assoc]⟩


private theorem relWitnessed_opow_top {ρ β : O} (hρ : AddIndec ρ) (_hβ0 : 0 < β)
    (hα : HasRelKappa ρ (ρ * (ω : O) ^ β)) (hbα : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ β)))
    (_hβ : HasRelKappa ρ β) (_hbβ : BoundedReach (rel1 ρ) (relKappa ρ β))
    (hLh_eq : relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) =
      relKappa ρ (ρ * (ω : O) ^ β) + relLh ρ (relKappa ρ β))
    (hWit_w : RelWitnessed ρ (relLh ρ (relKappa ρ β)))
    (hsmaller : ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
      relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < relLh ρ (relKappa ρ β)) :
    RelWitnessed ρ (relLh ρ (relKappa ρ (ρ * (ω : O) ^ β))) := by
  set κ := relKappa ρ (ρ * (ω : O) ^ β)
  set w := relLh ρ (relKappa ρ β)
  have hMin : Min1 (rel1 ρ) κ := relKappa_min1 hα
  have hDvd : ρ ∣ κ := (relKappa_dvd_iff hρ _ hα).2 ⟨_, rfl⟩
  obtain ⟨Sw, hSw_cl, hwSw, hSw_max, hSw_wit⟩ := hWit_w
  let S : Finset O := insert κ (Sw.image (fun s => κ + s))
  have hScl : IsRhoClosed ρ (↑S : Set O) := isRhoClosed_insert_image_add hρ.pos hDvd hSw_cl
  have hmem_top : κ + w ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwSw)
  have hSmax : ∀ s ∈ S, s ≤ κ + w := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs_im
    · exact le_self_add
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs_im
      exact (add_le_add_iff_left κ).2 (hSw_max t ht)
  have hreachSw : ∀ s ∈ Sw, rel1 ρ κ (κ + s) := fun s hs =>
    rel1_between le_self_add
      (by rw [hLh_eq]; exact (add_le_add_iff_left κ).2 (hSw_max s hs))
      (relLh_spec hρ.pos hbα).1
  rw [hLh_eq]
  refine ⟨S, hScl, hmem_top, hSmax, fun f hf => ?_⟩
  obtain ⟨hMin', hDvd', hreach', hgc⟩ := shift_covering_of_min1 hρ.pos hMin hDvd hSw_cl hreachSw hf
  set κ' := root (rel1 ρ) (f κ)
  have hw_le : w ≤ f (κ + w) - κ' := hSw_wit (fun s => f (κ + s) - κ') hgc
  have hκ'w_le : κ' + w ≤ f (κ + w) := by
    calc κ' + w ≤ κ' + (f (κ + w) - κ') := (add_le_add_iff_left κ').2 hw_le
      _ = f (κ + w) := (hreach' w hwSw).2
  have hκ_le_κ' : κ ≤ κ' := by
    by_contra hlt
    have hκ'_lt : κ' < κ := lt_of_not_ge hlt
    obtain ⟨ξ', _, hidx'⟩ := exists_isKappaIndex_of_min1 hMin'
    have hξ'_lt : ξ' < ρ * (ω : O) ^ β := isKappaIndex_strictMono hidx' (relKappa_spec hα) hκ'_lt
    have hκ'_eq : relKappa ρ ξ' = κ' := relKappa_eq_of_isKappaIndex hidx'
    have hdξ' : ρ ∣ ξ' := (relKappa_dvd_iff hρ ξ' ⟨κ', hidx'⟩).1 (hκ'_eq.symm ▸ hDvd')
    have hb' : BoundedReach (rel1 ρ) κ' := hκ'_eq ▸ boundedReach_of_lt_hasRelKappa hα hξ'_lt
    have hle_lh' : f (κ + w) ≤ relLh ρ κ' := (relLh_spec hρ.pos hb').2 (hreach' w hwSw).1
    have hsub_le : w ≤ relLh ρ κ' - κ' := by
      have h1 : κ' + w ≤ κ' + (relLh ρ κ' - κ') := by
        rw [Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hb')]
        exact hκ'w_le.trans hle_lh'
      exact (add_le_add_iff_left κ').1 h1
    exact (hsmaller ξ' hξ'_lt hdξ').not_ge (hκ'_eq ▸ hsub_le)
  exact (add_le_add_left hκ_le_κ' w).trans hκ'w_le

/-- Helper: lifting `RelWitnessed` to a shifted component `κ = d₀ + relKappa ρ (ρ * ω^β)`. -/
private theorem relWitnessed_shifted_opow_top {ρ q₀ β : O} (hρ : AddIndec ρ) (hβ0 : 0 < β)
    (hq₀ : HasRelKappa ρ (ρ * q₀)) (hbq₀ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * q₀)))
    (hWit_d₀ : RelWitnessed ρ (relKappa ρ (ρ * (q₀ + 1))))
    (hpow : HasRelKappa ρ (ρ * (ω : O) ^ β))
    (hbpow : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ β)))
    (_hβ : HasRelKappa ρ β) (_hbβ : BoundedReach (rel1 ρ) (relKappa ρ β))
    (hLh_pow : relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) =
      relKappa ρ (ρ * (ω : O) ^ β) + relLh ρ (relKappa ρ β))
    (hWit_w : RelWitnessed ρ (relLh ρ (relKappa ρ β)))
    (hsmaller : ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
      relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < relLh ρ (relKappa ρ β)) :
    RelWitnessed ρ (relLh ρ (relKappa ρ (ρ * (q₀ + (ω : O) ^ β)))) := by
  have hend := relKappa_cell_endpoint hρ hq₀ hbq₀
  have h1eq : ρ * q₀ + ρ = ρ * (q₀ + 1) := by rw [mul_add, mul_one]
  rw [h1eq] at hend
  set d₀ := relKappa ρ (ρ * (q₀ + 1))
  have hd₀_dvd : ρ ∣ d₀ := by rw [hend.2.1]; exact hend.2.2.1
  have hd₀_wall : Wall (rel1 ρ) d₀ := by rw [hend.2.1]; exact hend.2.2.2.2
  have hsh_κ := relKappa_mul_add_opow_shift hρ hβ0 hq₀ hbq₀
  have hsh_lh := relLh_mul_add_opow_shift hρ hβ0 hq₀ hbq₀ hpow hbpow
  have hξ : HasRelKappa ρ (ρ * (q₀ + (ω : O) ^ β)) := hsh_κ.1.2 hpow
  set κ := relKappa ρ (ρ * (q₀ + (ω : O) ^ β))
  set w := relLh ρ (relKappa ρ β)
  have hκ_eq : κ = d₀ + relKappa ρ (ρ * (ω : O) ^ β) := hsh_κ.2 hpow
  have hLh_eq : relLh ρ κ = κ + w := by
    rw [hsh_lh.1, hLh_pow, hκ_eq, add_assoc]
  have hMin : Min1 (rel1 ρ) κ := relKappa_min1 hξ
  have hDvd : ρ ∣ κ := (relKappa_dvd_iff hρ _ hξ).2 ⟨_, rfl⟩
  have hbκ : BoundedReach (rel1 ρ) κ := by
    rw [hκ_eq]
    exact (rel_boundedReach_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall).2 hbpow
  have hd₀_lt_κ : d₀ < κ := by
    have h1_lt : (1 : O) < (ω : O) ^ β := by
      calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero _).symm
        _ < (ω : O) ^ β := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ0
    exact relKappa_strictMono hξ ((mul_lt_mul_iff_right₀ hρ.pos).2 ((add_lt_add_iff_left q₀).2 h1_lt))
  obtain ⟨S₀, hS₀_cl, hd₀S₀, hS₀_max, hS₀_wit⟩ := hWit_d₀
  obtain ⟨Sw, hSw_cl, hwSw, hSw_max, hSw_wit⟩ := hWit_w
  let S₁ : Finset O := insert κ (Sw.image (fun s => κ + s))
  let S : Finset O := S₀ ∪ S₁
  have hS₁_cl : IsRhoClosed ρ (↑S₁ : Set O) := isRhoClosed_insert_image_add hρ.pos hDvd hSw_cl
  have hScl : IsRhoClosed ρ (↑S : Set O) := by
    rw [Finset.coe_union]; exact RnCarlson2016Part1Sec2.lemma_2_2_4_union hS₀_cl hS₁_cl
  have hmem_top : κ + w ∈ S :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwSw))
  have hSmax : ∀ s ∈ S, s ≤ κ + w := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs₀ | hs₁
    · exact (hS₀_max s hs₀).trans (hd₀_lt_κ.le.trans le_self_add)
    · rcases Finset.mem_insert.1 hs₁ with rfl | hs_im
      · exact le_self_add
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs_im
        exact (add_le_add_iff_left κ).2 (hSw_max t ht)
  have hreachSw : ∀ s ∈ Sw, rel1 ρ κ (κ + s) := fun s hs =>
    rel1_between le_self_add
      (by rw [hLh_eq]; exact (add_le_add_iff_left κ).2 (hSw_max s hs))
      (relLh_spec hρ.pos hbκ).1
  rw [hLh_eq]
  refine ⟨S, hScl, hmem_top, hSmax, fun f hf => ?_⟩
  have hf₀ : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S₀ : Set O) f :=
    ⟨hS₀_cl, ⟨hf.2.1.1.mono (Finset.coe_subset.2 Finset.subset_union_left),
      fun a ha b hb i hi => hf.2.1.2 a (Finset.mem_union_left _ ha) b
        (Finset.mem_union_left _ hb) i hi⟩,
      fun a ha b hb => hf.2.2 a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb)⟩
  have hf₁ : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S₁ : Set O) f :=
    ⟨hS₁_cl, ⟨hf.2.1.1.mono (Finset.coe_subset.2 Finset.subset_union_right),
      fun a ha b hb i hi => hf.2.1.2 a (Finset.mem_union_right _ ha) b
        (Finset.mem_union_right _ hb) i hi⟩,
      fun a ha b hb => hf.2.2 a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)⟩
  have hd₀_le_fd₀ : d₀ ≤ f d₀ := hS₀_wit f hf₀
  have hd₀_lt_fκ : d₀ < f κ :=
    hd₀_le_fd₀.trans_lt (hf.2.1.1 (Finset.mem_union_left _ hd₀S₀)
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) hd₀_lt_κ)
  obtain ⟨hMin', hDvd', hreach', hgc⟩ := shift_covering_of_min1 hρ.pos hMin hDvd hSw_cl hreachSw hf₁
  set κ' := root (rel1 ρ) (f κ)
  have hw_le : w ≤ f (κ + w) - κ' := hSw_wit (fun s => f (κ + s) - κ') hgc
  have hκ'w_le : κ' + w ≤ f (κ + w) := by
    calc κ' + w ≤ κ' + (f (κ + w) - κ') := (add_le_add_iff_left κ').2 hw_le
      _ = f (κ + w) := (hreach' w hwSw).2
  -- Because `Wall (rel1 ρ) d₀` and `d₀ < f κ`, `root (rel1 ρ) (f κ)` must satisfy `d₀ < κ'`.
  have hd₀_lt_κ' : d₀ < κ' := by
    by_contra hle
    exact hd₀_wall κ' (not_lt.1 hle) (f κ) hd₀_lt_fκ (root_mem (rel1_laws hρ.pos) (f κ))
  have hκ_le_κ' : κ ≤ κ' := by
    by_contra hlt
    have hκ'_lt : κ' < κ := lt_of_not_ge hlt
    set κ₁' := κ' - d₀
    have hκ'_add : d₀ + κ₁' = κ' := Ordinal.add_sub_cancel_of_le hd₀_lt_κ'.le
    have hκ₁'_pos : 0 < κ₁' := by
      by_contra h0
      have h0' : κ₁' = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [h0', add_zero] at hκ'_add; exact hd₀_lt_κ'.ne hκ'_add
    have hκ₁'_lt : κ₁' < relKappa ρ (ρ * (ω : O) ^ β) := by
      apply (add_lt_add_iff_left d₀).1
      rw [hκ'_add, ← hκ_eq]; exact hκ'_lt
    have hMin₁' : Min1 (rel1 ρ) κ₁' :=
      (rel_min1_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall hκ₁'_pos).1 (hκ'_add.symm ▸ hMin')
    obtain ⟨ξ', _, hidx'⟩ := exists_isKappaIndex_of_min1 hMin₁'
    have hξ'_lt : ξ' < ρ * (ω : O) ^ β := isKappaIndex_strictMono hidx' (relKappa_spec hpow) hκ₁'_lt
    have hκ₁'_eq : relKappa ρ ξ' = κ₁' := relKappa_eq_of_isKappaIndex hidx'
    have hDvd₁' : ρ ∣ κ₁' := by
      obtain ⟨a, ha⟩ := hd₀_dvd
      obtain ⟨b, hb⟩ := hDvd'
      have hle_ab : a ≤ b := by
        by_contra hgt
        have := (mul_lt_mul_iff_right₀ hρ.pos).2 (lt_of_not_ge hgt)
        rw [← ha, ← hb] at this; exact this.not_ge hd₀_lt_κ'.le
      refine ⟨b - a, ?_⟩
      apply (add_right_inj d₀).1
      rw [hκ'_add, ha, hb, ← mul_add, Ordinal.add_sub_cancel_of_le hle_ab]
    have hdξ' : ρ ∣ ξ' := (relKappa_dvd_iff hρ ξ' ⟨κ₁', hidx'⟩).1 (hκ₁'_eq.symm ▸ hDvd₁')
    have hb₁' : BoundedReach (rel1 ρ) κ₁' := hκ₁'_eq ▸ boundedReach_of_lt_hasRelKappa hpow hξ'_lt
    have hb' : BoundedReach (rel1 ρ) κ' :=
      hκ'_add ▸ (rel_boundedReach_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall).2 hb₁'
    have hLh'_eq : relLh ρ κ' = d₀ + relLh ρ κ₁' := by
      rw [← hκ'_add]
      exact relLh_eq_of_isLh ((rel_isLh_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall).2
        (relLh_spec hρ.pos hb₁'))
    have hle_lh' : f (κ + w) ≤ relLh ρ κ' := (relLh_spec hρ.pos hb').2 (hreach' w hwSw).1
    have hsub_le : w ≤ relLh ρ κ₁' - κ₁' := by
      have h1 : d₀ + (κ₁' + w) ≤ d₀ + (κ₁' + (relLh ρ κ₁' - κ₁')) := by
        rw [Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hb₁'), ← hLh'_eq,
          ← add_assoc, hκ'_add]
        exact hκ'w_le.trans hle_lh'
      exact (add_le_add_iff_left κ₁').1 ((add_le_add_iff_left d₀).1 h1)
    exact (hsmaller ξ' hξ'_lt hdξ').not_ge (hκ₁'_eq ▸ hsub_le)
  exact (add_le_add_left hκ_le_κ' w).trans hκ'w_le

/-- The recurrence needs incoming data only at fixed points of
`ξ ↦ ρ·ω^ξ`. No successor immediately after such a point is excluded. -/
theorem master_with_witnessed_exceptions {ρ : O} (hρ : AddIndec ρ) :
    ∀ ξ,WitnessedExceptions ρ ξ → RecData ρ ξ := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hEps
    by_cases hfix : ρ*(ω:O)^ξ=ξ
    · exact hEps ξ le_rfl hfix
    unfold RecData
    -- Helper: length strictly below `w = relLh ρ (relKappa ρ β)` for all divisible `ξ' < ρ * ω^β`.
    have hsmaller_of_ih : ∀ β, ρ * (ω : O) ^ β ≤ ξ → 0 < β →
        (∀ η < ρ * (ω : O) ^ β, HasRelKappa ρ η ∧ BoundedReach (rel1 ρ) (relKappa ρ η) ∧
          (∀ q₀ β', 0 < β' → η = ρ * (q₀ + (ω : O) ^ β') →
            relLh ρ (relKappa ρ η) = relKappa ρ η + relLh ρ (relKappa ρ β')) ∧
          (∀ β', η = ρ * (ω : O) ^ β' →
            relLh ρ (relKappa ρ η) = relKappa ρ η + relLh ρ (relKappa ρ β'))) →
        HasRelKappa ρ β → BoundedReach (rel1 ρ) (relKappa ρ β) →
        ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
          relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < relLh ρ (relKappa ρ β) := by
      intro β _ hβ0 hlt_ih hβ hbβ ξ' hξ'_lt hdξ'
      have hw_pos : 0 < relLh ρ (relKappa ρ β) := by
        have h0lt : relLh ρ (relKappa ρ 0) < relLh ρ (relKappa ρ β) :=
          relLh_strictMono_kappa hρ.pos hβ hbβ hβ0
        rwa [relKappa_zero, relLh_zero hρ.pos] at h0lt
      obtain ⟨q', hq'⟩ := hdξ'
      rcases Ordinal.zero_or_succ_or_isSuccLimit q' with rfl | ⟨q₀', rfl⟩ | hq'_lim
      · rw [hq', mul_zero, relKappa_zero, relLh_zero hρ.pos, Ordinal.sub_self]; exact hw_pos
      · rw [Order.succ_eq_add_one] at hq'
        have hq₀'_lt : ρ * q₀' < ρ * (ω : O) ^ β := by
          calc ρ * q₀' < ρ * (q₀' + 1) := (mul_lt_mul_iff_right₀ hρ.pos).2 (lt_add_one q₀')
            _ = ξ' := hq'.symm
            _ < ρ * (ω : O) ^ β := hξ'_lt
        have hend := relKappa_cell_endpoint hρ (hlt_ih _ hq₀'_lt).1 (hlt_ih _ hq₀'_lt).2.1
        have h1eq : ρ * q₀' + ρ = ξ' := by rw [hq', mul_add, mul_one]
        rw [h1eq] at hend
        have hlh_self : relLh ρ (relKappa ρ ξ') = relKappa ρ ξ' := by
          rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
        rw [hlh_self, Ordinal.sub_self]; exact hw_pos
      · have hq'_lt_pow : q' < (ω : O) ^ β := (mul_lt_mul_iff_right₀ hρ.pos).1 (hq' ▸ hξ'_lt)
        rcases limit_cnf_last_term q' hq'_lim with ⟨β', hβ'0, hq'_eq⟩ | ⟨q₀', β', hβ'0, _, hpow'_lt, hq'_eq⟩
        · have hβ'_lt : β' < β :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (hq'_eq ▸ hq'_lt_pow)
          have hLh' := (hlt_ih ξ' hξ'_lt).2.2.2 β' (hq'.trans (congrArg (ρ * ·) hq'_eq))
          rw [hLh', Ordinal.add_sub_cancel]
          exact relLh_strictMono_kappa hρ.pos hβ hbβ hβ'_lt
        · have hβ'_lt : β' < β :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (hpow'_lt.trans hq'_lt_pow)
          have hLh' := (hlt_ih ξ' hξ'_lt).2.2.1 q₀' β' hβ'0 (hq'.trans (congrArg (ρ * ·) hq'_eq))
          rw [hLh', Ordinal.add_sub_cancel]
          exact relLh_strictMono_kappa hρ.pos hβ hbβ hβ'_lt
    -- Split on `rem ρ ξ`
    have hdiv := div_add_rem ρ ξ
    rcases eq_zero_or_pos (rem ρ ξ) with hr0 | hr_pos
    · -- `ρ ∣ ξ`: write `ξ = ρ * q`
      set q := ξ / ρ
      have hξ_eq : ξ = ρ * q := by rw [← hdiv, hr0, add_zero]
      rcases Ordinal.zero_or_succ_or_isSuccLimit q with hq0 | ⟨q₀, hq⟩ | hqlim
      · -- `q = 0`, `ξ = 0`
        have hξ0 : ξ = 0 := by rw [hξ_eq, hq0, mul_zero]
        subst hξ0
        refine ⟨hasRelKappa_zero ρ, ?_, ?_, ?_, ?_⟩
        · rw [relKappa_zero]; exact (rel_isLh_zero hρ.pos).boundedReach (rel1_laws hρ.pos)
        · rw [relKappa_zero, relLh_zero hρ.pos]; exact relWitnessed_zero hρ.pos
        · intro q₀ β _ h0
          have hpos : 0 < ρ * (q₀ + (ω : O) ^ β) :=
            mul_pos hρ.pos (lt_of_le_of_lt zero_le
              (lt_of_lt_of_le (Ordinal.opow_pos β Ordinal.omega0_pos) le_add_self))
          exact (hpos.ne h0).elim
        · intro β h0
          exact ((mul_pos hρ.pos (Ordinal.opow_pos β Ordinal.omega0_pos)).ne h0).elim
      · -- `q = q₀ + 1`, `ξ = ρ * q₀ + ρ`
        have hξ_eq' : ξ = ρ * q₀ + ρ := by
          rw [hξ_eq, ← hq, Order.succ_eq_add_one, mul_add, mul_one]
        have hlt : ρ * q₀ < ξ := by rw [hξ_eq']; exact lt_add_of_pos_right _ hρ.pos
        have ih0 := ih (ρ * q₀) hlt (exceptions_of_le hEps hlt.le)
        have hend := relKappa_cell_endpoint hρ ih0.1 ih0.2.1
        rw [← hξ_eq'] at hend
        have hLheq : relLh ρ (relKappa ρ ξ) = relKappa ρ ξ := by
          rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
        refine ⟨hend.1, ?_, ?_, ?_, ?_⟩
        · rw [hend.2.1]; exact hend.2.2.2.1.boundedReach (rel1_laws hρ.pos)
        · rw [hLheq, hend.2.1]; exact relWitnessed_add_rho hρ ih0.2.2.1
        · intro q₁ β hβ0 heq
          have hq_eq : q₀ + 1 = q₁ + (ω : O) ^ β :=
            (mul_right_inj' hρ.ne_zero).1 (by rw [hξ_eq, ← hq, Order.succ_eq_add_one] at heq; exact heq)
          have hlim_rhs : Order.IsSuccLimit (q₁ + (ω : O) ^ β) :=
            isSuccLimit_add_right q₁ (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hβ0.ne')
          rw [← hq_eq] at hlim_rhs
          have hbad := hlim_rhs.succ_lt (lt_add_one q₀)
          rw [Order.succ_eq_add_one] at hbad
          exact (lt_irrefl _ hbad).elim
        · intro β heq
          have hq_eq : q₀ + 1 = (ω : O) ^ β :=
            (mul_right_inj' hρ.ne_zero).1 (by rw [hξ_eq, ← hq, Order.succ_eq_add_one] at heq; exact heq)
          rcases eq_zero_or_pos β with rfl | hβ0
          · rw [relKappa_zero, relLh_zero hρ.pos, add_zero]; exact hLheq
          · have hlim_rhs : Order.IsSuccLimit ((ω : O) ^ β) :=
              Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hβ0.ne'
            rw [← hq_eq] at hlim_rhs
            have hbad := hlim_rhs.succ_lt (lt_add_one q₀)
            rw [Order.succ_eq_add_one] at hbad
            exact (lt_irrefl _ hbad).elim
      · -- `q` is a limit ordinal
        have hlimξ : Order.IsSuccLimit ξ := hξ_eq ▸ isSuccLimit_mul_right hρ.pos hqlim
        have hξ_has : HasRelKappa ρ ξ := hasRelKappa_limit hlimξ fun η hη =>
          (ih η hη (exceptions_of_le hEps hη.le)).1
        -- Split `q` by `limit_cnf_last_term`
        rcases limit_cnf_last_term q hqlim with ⟨β, hβ0, hq_eq⟩ | ⟨q₀, β, hβ0, hq₀_lt, hpow_lt, hq_eq⟩
        · -- Subcase A: `ξ = ρ * ω^β` with `0 < β`
          have hξ_pow : ξ = ρ * (ω : O) ^ β := hξ_eq.trans (congrArg (ρ * ·) hq_eq)
          -- Any non-exceptional current point has a strictly smaller recursive argument.
          have hβ_le_ξ : β ≤ ξ := by
            rw [hξ_pow]
            exact (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans
              (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hρ.pos))
          have hβ_lt_ξ : β < ξ := by
            refine hβ_le_ξ.lt_of_ne (fun e=>hfix ?_)
            rw [←e]
            exact hξ_pow.symm.trans e.symm
          have ihβ := ih β hβ_lt_ξ (exceptions_of_le hEps hβ_lt_ξ.le)
          set κ := relKappa ρ ξ
          set w := relLh ρ (relKappa ρ β)
          have hMin : Min1 (rel1 ρ) κ := relKappa_min1 hξ_has
          have hDvd : ρ ∣ κ := (relKappa_dvd_iff hρ ξ hξ_has).2 ⟨q, hξ_eq⟩
          have hw_pos : 0 < w := by
            have h0lt := relLh_strictMono_kappa hρ.pos ihβ.1 ihβ.2.1 hβ0
            rwa [relKappa_zero, relLh_zero hρ.pos] at h0lt
          have hsmaller : ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
              relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < w :=
            hsmaller_of_ih β hξ_pow.ge hβ0
              (fun η hη => by
                have h := ih η (hη.trans_eq hξ_pow.symm)
                  (exceptions_of_le hEps (hη.trans_eq hξ_pow.symm).le)
                exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩)
              ihβ.1 ihβ.2.1
          -- Step 1: Upper bound `¬ rel1 ρ κ (κ + w + 1)` via Reflection Lemma!
          have hnot_reach : ¬ rel1 ρ κ (κ + w + 1) := by
            intro hr
            obtain ⟨κ', hκ'_lt, hMin', hDvd', _, y, hκ'y, hκ'w_le⟩ :=
              exists_smaller_component_ge_of_relWitnessed hρ.pos hMin hDvd hw_pos ihβ.2.2.1 hr
            obtain ⟨ξ', _, hidx'⟩ := exists_isKappaIndex_of_min1 hMin'
            have hξ'_lt : ξ' < ξ := isKappaIndex_strictMono hidx' (relKappa_spec hξ_has) hκ'_lt
            have hκ'_eq : relKappa ρ ξ' = κ' := relKappa_eq_of_isKappaIndex hidx'
            have hdξ' : ρ ∣ ξ' := (relKappa_dvd_iff hρ ξ' ⟨κ', hidx'⟩).1 (hκ'_eq.symm ▸ hDvd')
            have hb' : BoundedReach (rel1 ρ) κ' := hκ'_eq ▸ boundedReach_of_lt_hasRelKappa hξ_has hξ'_lt
            have hy_le : y ≤ relLh ρ κ' := (relLh_spec hρ.pos hb').2 hκ'y
            have hw_le : w ≤ relLh ρ κ' - κ' := by
              have h1 : κ' + w ≤ κ' + (relLh ρ κ' - κ') := by
                rw [Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hb')]
                exact hκ'w_le.trans hy_le
              exact (add_le_add_iff_left κ').1 h1
            exact (hsmaller ξ' (hξ_pow ▸ hξ'_lt) hdξ').not_ge (hκ'_eq ▸ hw_le)
          have hbξ : BoundedReach (rel1 ρ) κ :=
            ⟨κ + w + 1, le_self_add.trans_lt (lt_add_one _), hnot_reach⟩
          -- Step 2: Combine upper bound (`relLh ρ κ ≤ κ + w`) with unconditional lower bound!
          have hLh_le : relLh ρ κ ≤ κ + w := by
            by_contra hgt
            have hle : κ + w + 1 ≤ relLh ρ κ := Order.add_one_le_of_lt (lt_of_not_ge hgt)
            exact hnot_reach (rel1_between (le_self_add.trans le_self_add) hle (relLh_spec hρ.pos hbξ).1)
          have hlb := (relLh_le_relLh_sub_relKappa hρ β (hξ_pow ▸ hξ_has) (hξ_pow ▸ hbξ)).2.2
          have hLh_ge : κ + w ≤ relLh ρ κ := by
            rw [← hξ_pow] at hlb
            calc κ + w ≤ κ + (relLh ρ κ - κ) := (add_le_add_iff_left κ).2 hlb
              _ = relLh ρ κ := Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hbξ)
          have hLh_eq : relLh ρ κ = κ + w := le_antisymm hLh_le hLh_ge
          -- Step 3: Lift `RelWitnessed`!
          have hWit : RelWitnessed ρ (relLh ρ κ) := by
            dsimp only [κ] at hbξ hLh_eq ⊢
            rw [hξ_pow] at hξ_has hbξ hLh_eq ⊢
            exact relWitnessed_opow_top hρ hβ0 hξ_has hbξ ihβ.1 ihβ.2.1 hLh_eq ihβ.2.2.1 hsmaller
          refine ⟨hξ_has, hbξ, hWit, ?_, ?_⟩
          · intro q₁ β₁ hβ₁0 heq
            have hq_eq1 : (ω : O) ^ β = q₁ + (ω : O) ^ β₁ :=
              (mul_right_inj' hρ.ne_zero).1 (hξ_pow.symm.trans heq)
            -- Since `ω^β` is additively indecomposable, `β₁ = β`!
            have hβ₁_eq : β₁ = β := by
              rcases lt_trichotomy β₁ β with h1 | rfl | h2
              · have hpow1 : (ω : O) ^ β₁ < (ω : O) ^ β :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h1
                have hq₁_lt : q₁ < (ω : O) ^ β := by
                  rw [hq_eq1]; exact lt_add_of_pos_right q₁ (Ordinal.opow_pos β₁ Ordinal.omega0_pos)
                exact (Ordinal.isPrincipal_add_omega0_opow β hq₁_lt hpow1).ne hq_eq1.symm |>.elim
              · rfl
              · have hpow2 : (ω : O) ^ β < (ω : O) ^ β₁ :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h2
                exact (hpow2.trans_le (le_add_self.trans_eq hq_eq1.symm)).false.elim
            subst hβ₁_eq; exact hLh_eq
          · intro β₁ heq
            have hβ₁_eq : β₁ = β :=
              (Ordinal.opow_right_inj Ordinal.one_lt_omega0).1
                ((mul_right_inj' hρ.ne_zero).1 (hξ_pow.symm.trans heq)).symm
            subst hβ₁_eq; exact hLh_eq
        · -- Subcase B: `ξ = ρ * (q₀ + ω^β)` with `0 < β`, `q₀ < q`, `ω^β < q`
          have hξ_add : ξ = ρ * (q₀ + (ω : O) ^ β) := hξ_eq.trans (congrArg (ρ * ·) hq_eq)
          have hρq₀_lt : ρ * q₀ < ξ :=
            ((mul_lt_mul_iff_right₀ hρ.pos).2 hq₀_lt).trans_eq hξ_eq.symm
          have h1_lt_pow : (1 : O) < (ω : O) ^ β := by
            calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero _).symm
              _ < (ω : O) ^ β := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ0
          have hρq₀1_lt : ρ * (q₀ + 1) < ξ := by
            rw [hξ_add]; exact (mul_lt_mul_iff_right₀ hρ.pos).2 ((add_lt_add_iff_left q₀).2 h1_lt_pow)
          have hρpow_lt : ρ * (ω : O) ^ β < ξ :=
            ((mul_lt_mul_iff_right₀ hρ.pos).2 hpow_lt).trans_eq hξ_eq.symm
          have hβ_lt_ξ : β < ξ :=
            ((Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans
              (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hρ.pos))).trans_lt hρpow_lt
          have ih_q₀ := ih (ρ * q₀) hρq₀_lt (exceptions_of_le hEps hρq₀_lt.le)
          have ih_q₀1 := ih (ρ * (q₀ + 1)) hρq₀1_lt (exceptions_of_le hEps hρq₀1_lt.le)
          have ih_pow := ih (ρ * (ω : O) ^ β) hρpow_lt (exceptions_of_le hEps hρpow_lt.le)
          have ih_β := ih β hβ_lt_ξ (exceptions_of_le hEps hβ_lt_ξ.le)
          have hLh_pow : relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) =
              relKappa ρ (ρ * (ω : O) ^ β) + relLh ρ (relKappa ρ β) := ih_pow.2.2.2.2 β rfl
          have hsh_κ := relKappa_mul_add_opow_shift hρ hβ0 ih_q₀.1 ih_q₀.2.1
          have hsh_lh := relLh_mul_add_opow_shift hρ hβ0 ih_q₀.1 ih_q₀.2.1 ih_pow.1 ih_pow.2.1
          have hend := relKappa_cell_endpoint hρ ih_q₀.1 ih_q₀.2.1
          have h1eq : ρ * q₀ + ρ = ρ * (q₀ + 1) := by rw [mul_add, mul_one]
          rw [h1eq] at hend
          have hd₀_dvd : ρ ∣ relKappa ρ (ρ * (q₀ + 1)) := by rw [hend.2.1]; exact hend.2.2.1
          have hd₀_wall : Wall (rel1 ρ) (relKappa ρ (ρ * (q₀ + 1))) := by
            rw [hend.2.1]; exact hend.2.2.2.2
          have hbξ : BoundedReach (rel1 ρ) (relKappa ρ ξ) := by
            rw [hξ_add, hsh_κ.2 ih_pow.1]
            exact (rel_boundedReach_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall).2 ih_pow.2.1
          have hLh_eq : relLh ρ (relKappa ρ ξ) = relKappa ρ ξ + relLh ρ (relKappa ρ β) := by
            rw [hξ_add, hsh_lh.1, hsh_κ.2 ih_pow.1, hLh_pow, add_assoc]
          have hWit_d₀ : RelWitnessed ρ (relKappa ρ (ρ * (q₀ + 1))) := by
            have h1 := ih_q₀1.2.2.1
            have hLhd₀ : relLh ρ (relKappa ρ (ρ * (q₀ + 1))) = relKappa ρ (ρ * (q₀ + 1)) := by
              rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
            rwa [hLhd₀] at h1
          have hsmaller : ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
              relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < relLh ρ (relKappa ρ β) :=
            hsmaller_of_ih β hρpow_lt.le hβ0
              (fun η hη => by
                have h := ih η (hη.trans hρpow_lt) (exceptions_of_le hEps (hη.trans hρpow_lt).le)
                exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩)
              ih_β.1 ih_β.2.1
          have hWit : RelWitnessed ρ (relLh ρ (relKappa ρ ξ)) := by
            rw [hξ_add]
            exact relWitnessed_shifted_opow_top hρ hβ0 ih_q₀.1 ih_q₀.2.1 hWit_d₀
              ih_pow.1 ih_pow.2.1 ih_β.1 ih_β.2.1 hLh_pow ih_β.2.2.1 hsmaller
          refine ⟨hξ_has, hbξ, hWit, ?_, ?_⟩
          · intro q₁ β₁ hβ₁0 heq
            have hq_eq1 : q₀ + (ω : O) ^ β = q₁ + (ω : O) ^ β₁ :=
              (mul_right_inj' hρ.ne_zero).1 (hξ_add.symm.trans heq)
            -- Both `q₀ + ω^β` and `q₁ + ω^{β₁}` have the same trailing additive-principal exponent:
            -- use `relLh_mul_add_opow_shift` if needed, or observe `β₁ = β`!
            have hβ₁_eq : β₁ = β := by
              rcases lt_trichotomy β₁ β with h1 | rfl | h2
              · -- `β₁ < β`: then `q₁ + ω^{β₁} = q₀ + ω^β`, contradicting `q₀ + ω^β` divisible by `ω^β`...
                -- Actually simpler: `ω^β ∣ (q₀ + ω^β)` is FALSE if `q₀` isn't a multiple of `ω^β`,
                -- wait: `q₀` IS a multiple of `ω^β`? Not necessarily! E.g. `q₀ = ω^2`, `β = 1`: `ω^2 + ω`!
                -- Wait: `(ω^2 + 1) + ω = ω^2 + ω`, so `β₁` IS uniquely determined by the trailing CNF term!
                have hpow1 : (ω : O) ^ β₁ < (ω : O) ^ β :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h1
                have hq₁_lt : q₁ < q₀ + (ω : O) ^ β := by
                  rw [hq_eq1]; exact lt_add_of_pos_right q₁ (Ordinal.opow_pos β₁ Ordinal.omega0_pos)
                rcases lt_or_ge q₁ q₀ with hq1 | hq1
                · have hbad' : q₁ + (ω : O) ^ β₁ < q₀ + (ω : O) ^ β :=
                    (add_le_add_left hq1.le _).trans_lt ((add_lt_add_iff_left q₀).2 hpow1)
                  exact hbad'.ne hq_eq1.symm |>.elim
                · have hsub : q₀ + (q₁ - q₀) = q₁ := Ordinal.add_sub_cancel_of_le hq1
                  have hlt_pow : q₁ - q₀ < (ω : O) ^ β := by
                    rw [← add_lt_add_iff_left q₀, hsub]; exact hq₁_lt
                  have hsum_lt : (q₁ - q₀) + (ω : O) ^ β₁ < (ω : O) ^ β :=
                    Ordinal.isPrincipal_add_omega0_opow β hlt_pow hpow1
                  have hbad : q₁ + (ω : O) ^ β₁ < q₀ + (ω : O) ^ β := by
                    rw [← hsub, add_assoc]; exact (add_lt_add_iff_left q₀).2 hsum_lt
                  exact hbad.ne hq_eq1.symm |>.elim
              · rfl
              · have hpow2 : (ω : O) ^ β < (ω : O) ^ β₁ :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h2
                have hq₀_lt' : q₀ < q₁ + (ω : O) ^ β₁ := by
                  rw [← hq_eq1]; exact lt_add_of_pos_right q₀ (Ordinal.opow_pos β Ordinal.omega0_pos)
                rcases lt_or_ge q₀ q₁ with hq0 | hq0
                · have hbad' : q₀ + (ω : O) ^ β < q₁ + (ω : O) ^ β₁ :=
                    (add_le_add_left hq0.le _).trans_lt ((add_lt_add_iff_left q₁).2 hpow2)
                  exact hbad'.ne hq_eq1 |>.elim
                · have hsub : q₁ + (q₀ - q₁) = q₀ := Ordinal.add_sub_cancel_of_le hq0
                  have hlt_pow : q₀ - q₁ < (ω : O) ^ β₁ := by
                    rw [← add_lt_add_iff_left q₁, hsub]; exact hq₀_lt'
                  have hsum_lt : (q₀ - q₁) + (ω : O) ^ β < (ω : O) ^ β₁ :=
                    Ordinal.isPrincipal_add_omega0_opow β₁ hlt_pow hpow2
                  have hbad : q₀ + (ω : O) ^ β < q₁ + (ω : O) ^ β₁ := by
                    rw [← hsub, add_assoc]; exact (add_lt_add_iff_left q₁).2 hsum_lt
                  exact hbad.ne hq_eq1 |>.elim
            subst hβ₁_eq; exact hLh_eq
          · intro β₁ heq
            have hq_eq1 : q = (ω : O) ^ β₁ := (mul_right_inj' hρ.ne_zero).1 (hξ_eq.symm.trans heq)
            rw [hq_eq1] at hq₀_lt hpow_lt hq_eq
            exact (Ordinal.isPrincipal_add_omega0_opow β₁ hq₀_lt hpow_lt).ne hq_eq.symm |>.elim
    · -- `0 < rem ρ ξ < ρ`: cell interior
      have hlt : ρ * (ξ / ρ) < ξ :=
        (lt_add_of_pos_right (ρ * (ξ / ρ)) hr_pos).trans_eq hdiv
      have ih_q := ih (ρ * (ξ / ρ)) hlt (exceptions_of_le hEps hlt.le)
      have hint := relKappa_cell_interior hρ ih_q.1 ih_q.2.1 (rem ρ ξ) hr_pos (rem_lt hρ.pos ξ)
      rw [hdiv] at hint
      have hLheq : relLh ρ (relKappa ρ ξ) = relKappa ρ ξ := by
        rw [hint.2.1]; exact relLh_eq_of_isLh hint.2.2.2.1
      have hnd : ¬ ρ ∣ ξ := fun hd => hr_pos.ne' ((rem_eq_zero_iff_dvd hρ.pos).2 hd)
      refine ⟨hint.1, ?_, ?_, ?_, ?_⟩
      · rw [hint.2.1]; exact hint.2.2.2.1.boundedReach (rel1_laws hρ.pos)
      · rw [hLheq, hint.2.1]
        exact relWitnessed_add_rem hρ ih_q.2.2.1 hr_pos (rem_lt hρ.pos ξ)
      · intro q₀ β _ heq; exact (hnd ⟨_, heq⟩).elim
      · intro β heq; exact (hnd ⟨_, heq⟩).elim


#print axioms master_with_witnessed_exceptions
end LogicUnity.CrossRepo.DotRelativeWitnessedRecurrence

import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.ImageCoreStages
import R1Calculator.Correctness

/-! # Stage-1 `E 1` Parameter-Closure Equivalence and Transfinite Parameter Threshold (`ω`) on `E` and `I`

Unconditional ZFC results advancing `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`):

1. **Index-0 parameter-lowering law (`E_lower_param`)** and **single-roof `E 1` characterization**:
   For `FixedParam a p := ∀ b, a ≤ b → E 1 (cons p (fun _ => a)) (cons p (fun _ => b))`:
   - `FixedParam a` is downward-closed in `p`.
   - For `a ≤ c` with `Core c` and `p < a`, `FixedParam a p ↔ E 1 (cons p (fun _ => a)) (cons p (fun _ => c))`.
   - For any `a` with a strict predecessor (`∃ p₀, p₀ < a`) and `Core c` with `a ≤ c`,
     `Core a ↔ ∀ p < a, E 1 (cons p (fun _ => a)) (cons p (fun _ => c))`.
   - In particular, `S_E = C_E ↔ ∀ p < S_E, E 1 (cons p (fun _ => S_E)) (cons p (fun _ => C_E))`.
2. **Bottom-parameter closure on `E` and `S_min` parameter threshold (`ω * 2`)**:
   - In general `OmegaRegular Ω`, `FixedParam S_E (botElem hreg)` holds unconditionally, so any
     parameter witnessing `S_E < C_E` satisfies `botElem hreg < p < S_E`.
   - Whenever `∀ q ≤ p, PinnedBelow q`, `FixedParam (coordMinBound hreg) p` holds.
   - On `Ordinal.{0}`, `FixedParam S_min p` (hence `E 1 (p, S_min) (p, C_E)`) holds for all
     `p < ω * 2`, so any parameter witnessing `S_min < C_E` satisfies `ω * 2 ≤ p < S_min`.
3. **Parallel results on `I` (`SubtleOmega.Fact` / `ImageCore`)**:
   - Length `l + 1` facts are vacuous: `Shape zs l → zs.length = l + 1 → SubtleOmega.Fact zs l`.
   - Nontrivial (`l + 2 ≤ zs.length`) facts live at or above `ω`:
     `SubtleOmega.Fact zs l → l + 2 ≤ zs.length → ∀ x ∈ zs, ω ≤ x`.
   - Exact base triple calibration: `SubtleOmega.Fact [ω, ω + 1, ω + 2] 1` and
     `¬ SubtleOmega.Fact [ω, ω + 1, ω + 3] 1`.
   - Transfinite parameter threshold on `I`: `Covers ω (ImageCore.next (0 : Ordinal.{0}))`.
   - `PinnedDownI (ω * 2)` and `Covers (ω * 2) S_min_I` unconditionally in ZFC.
5. **`R1Calculator` checks (`by decide`)** on `0, 1, 2, ω, ω + 1, ω + 2`.
-/

namespace LogicUnity.CrossRepo.JointPinsStageOneParamThreshold

open Ordinal
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne

set_option linter.unusedSectionVars false

universe u

/-! ### 1. Index-0 parameter-lowering law and single-roof `E 1` characterization -/

section ParamLowering

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Index-0 parameter-lowering law:** replacing a fixed parameter at index `0` by any smaller
or equal parameter preserves `JointPins.E`. -/
theorem E_lower_param {m : ℕ} {p q : Ω} {x y : ℕ → Ω} (hqp : q ≤ p)
    (hE : E (m + 1) (cons p x) (cons p y)) :
    E (m + 1) (cons q x) (cons q y) := by
  have hs := hE.shape
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j ij jm
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simpa [cons] using hqp.trans_lt (hs.left 0 (j' + 1) (by omega) jm)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact hs.left (i' + 1) (j' + 1) ij jm
  · intro i j ij jm
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simpa [cons] using hqp.trans_lt (hs.right 0 (j' + 1) (by omega) jm)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact hs.right (i' + 1) (j' + 1) ij jm
  · intro i hi
    cases i with
    | zero => exact le_rfl
    | succ i' => exact hs.le (i' + 1) hi
  · obtain ⟨f, R⟩ := hE.respond F low
    refine ⟨f, R.mono, ?_, ?_, R.bound, R.keep⟩
    · intro r hr rq
      exact R.fix r hr (rq.trans_le hqp)
    · intro i hi hmem
      cases i with
      | zero =>
        rcases hqp.eq_or_lt with rfl | hlt
        · exact R.pin 0 (by omega) hmem
        · exact R.fix q hmem hlt
      | succ i' =>
        exact R.pin (i' + 1) hi hmem

/-- `FixedParam a p`: `a` reflects every `b ≥ a` with fixed parameter `p` at index `0`. -/
def FixedParam (a p : Ω) : Prop :=
  ∀ b, a ≤ b → E 1 (cons p (fun _ => a)) (cons p (fun _ => b))

theorem FixedParam.mono_left {a p q : Ω} (hqp : q ≤ p) (h : FixedParam a p) :
    FixedParam a q :=
  fun b hab => E_lower_param hqp (h b hab)

/-- Single-roof reduction: relative to any core point `c ≥ a`, `FixedParam a p` is equivalent to
the single width-1 relation `E 1 (p, a) (p, c)`. -/
theorem fixedParam_iff_at_core {a c p : Ω} (hc : Core c) (hac : a ≤ c) (hpa : p < a) :
    FixedParam a p ↔ E 1 (cons p (fun _ => a)) (cons p (fun _ => c)) := by
  constructor
  · intro h
    exact h c hac
  · intro hE b hab
    rcases le_total b c with hbc | hcb
    · have hw := hE.weaken (e := a) (c := b) le_rfl hab hbc (by simp [cons]; exact hpa.trans_le hab)
        (Or.inl (by omega))
      refine hw.congr (fun i hi => ?_) (fun i hi => ?_)
      · cases i with
        | zero => rfl
        | succ i' =>
          have : i' = 0 := by omega
          subst this; simp [Function.update, cons]
      · cases i with
        | zero => rfl
        | succ i' =>
          have : i' = 0 := by omega
          subst this; simp [Function.update, cons]
    · rcases hcb.eq_or_lt with rfl | hlt
      · exact hE
      · have hr : Reach c b := hc b hlt
        have hlift := hE.lift hr
        refine hlift.congr (fun _ _ => rfl) (fun i hi => ?_)
        cases i with
        | zero => rfl
        | succ i' =>
          have : i' = 0 := by omega
          subst this; simp [Function.update, cons]

/-- **Core characterization via `E 1`:** any point `a` with a strict predecessor is a core point
iff `FixedParam a p` holds for every `p < a`. -/
theorem core_iff_forall_fixedParam {a : Ω} (hbot : ∃ p₀, p₀ < a) :
    Core a ↔ ∀ p < a, FixedParam a p := by
  constructor
  · intro hcore p hpa b hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact E.refl (fun i j ij jm => by
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' => simpa [cons] using hpa
        | succ _ => omega)
    · exact (hcore b hlt).param hpa
  · intro hfp b hab
    refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => hab.le⟩, fun F low => ?_⟩
    classical
    let Flow := F.filter (· < a)
    rcases Flow.eq_empty_or_nonempty with hempty | hne
    · obtain ⟨p₀, hp₀⟩ := hbot
      obtain ⟨f, R⟩ := (hfp p₀ hp₀ b hab.le).respond F low
      refine ⟨f, R.mono, ?_, ?_, R.bound, R.keep⟩
      · intro r hr hra
        have hmem : r ∈ Flow := Finset.mem_filter.mpr ⟨hr, hra⟩
        rw [hempty] at hmem
        exact absurd hmem (Finset.notMem_empty r)
      · intro i hi hmem
        have : i = 0 := by omega
        subst this
        exact absurd (low _ hmem) (lt_irrefl _)
    · let p := Flow.max' hne
      have hpFlow : p ∈ Flow := Finset.max'_mem Flow hne
      have hpF : p ∈ F := (Finset.mem_filter.mp hpFlow).1
      have hpa : p < a := (Finset.mem_filter.mp hpFlow).2
      obtain ⟨f, R⟩ := (hfp p hpa b hab.le).respond F low
      refine ⟨f, R.mono, ?_, ?_, R.bound, R.keep⟩
      · intro r hr hra
        have hrFlow : r ∈ Flow := Finset.mem_filter.mpr ⟨hr, hra⟩
        rcases (Finset.le_max' Flow r hrFlow).eq_or_lt with heq | hlt
        · rw [heq]
          exact R.pin 0 (by omega) hpF
        · exact R.fix r hr hlt
      · intro i hi hmem
        have : i = 0 := by omega
        subst this
        exact absurd (low _ hmem) (lt_irrefl _)

/-- **Single-roof core criterion:** for any `a ≤ c` with `Core c` and a strict predecessor of `a`,
`Core a` holds iff `E 1 (p, a) (p, c)` holds for every `p < a`. -/
theorem core_iff_forall_E1_at_core {a c : Ω} (hc : Core c) (hac : a ≤ c) (hbot : ∃ p₀, p₀ < a) :
    Core a ↔ ∀ p < a, E 1 (cons p (fun _ => a)) (cons p (fun _ => c)) := by
  rw [core_iff_forall_fixedParam hbot]
  exact forall₂_congr fun p hpa => fixedParam_iff_at_core hc hac hpa

theorem botElem_lt_stageOne (hreg : OmegaRegular Ω) :
    botElem hreg < (iterCore hreg 1).1 := by
  have hlt : LeastTop (∅ : PosDemand 1) (botElem hreg) :=
    ⟨⟨fun _ => botElem hreg, ⟨fun i j h => by omega, by simp⟩, rfl⟩,
      fun w _ => botElem_le hreg _⟩
  have hmem : botElem hreg ∈ Set.Iio (iterCore hreg 1).1 := by
    rw [Iio_iterCore_one_eq_leastTops hreg]
    exact Set.mem_iUnion.mpr ⟨⟨0, ∅⟩, botElem hreg, hlt, le_rfl⟩
  exact hmem

/-- **Single-roof stage-1 stopping criterion:** `S_E = C_E` iff `E 1 (p, S_E) (p, C_E)` holds for
every `p < S_E`. -/
theorem stageOne_eq_coreLimit_iff_forall_E1 (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔
      ∀ p < (iterCore hreg 1).1,
        E 1 (cons p (fun _ => (iterCore hreg 1).1)) (cons p (fun _ => coreLimit hreg)) := by
  rw [iterCore_eq_coreLimit_iff_core hreg 1]
  exact core_iff_forall_E1_at_core (coreLimit_isCore hreg)
    (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
    ⟨botElem hreg, botElem_lt_stageOne hreg⟩

end ParamLowering

/-! ### 2. Transfinite parameter threshold (`ω`) on `E` -/

section TransfiniteThresholdE

/-- No `E` row in any well-order can move the minimum element `botElem`. -/
private theorem botElem_no_move {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    (hreg : OmegaRegular Ω) {m : ℕ} {u v : ℕ → Ω} (hE : E m u v)
    {i : ℕ} (hi : i ≤ m) (hu : u i = botElem hreg) : v i = botElem hreg := by
  classical
  by_contra hne
  have hlt : botElem hreg < v i := lt_of_le_of_ne (botElem_le hreg (v i)) (Ne.symm hne)
  rcases hi.eq_or_lt with rfl | him
  · obtain ⟨f, R⟩ := hE.respond {botElem hreg} (by simp [hlt])
    have hbd : f (botElem hreg) < botElem hreg := by
      have := R.bound (botElem hreg) (by simp)
      rwa [hu] at this
    exact (not_lt_of_ge (botElem_le hreg _)) hbd
  · have hltm : v i < v m := hE.shape.right i m him le_rfl
    obtain ⟨f, R⟩ := hE.respond {botElem hreg, v i} (by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      exacts [hlt.trans hltm, hltm])
    have hpin : f (v i) = botElem hreg := hu ▸ R.pin i hi (by simp)
    have hmono := R.mono (botElem hreg) (by simp) (v i) (by simp) hlt
    rw [hpin] at hmono
    exact (not_lt_of_ge (botElem_le hreg _)) hmono

/-- In any `OmegaRegular Ω`, `FixedParam S_E (botElem hreg)` holds unconditionally in ZFC. -/
theorem fixedParam_stageOne_bot {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    (hreg : OmegaRegular Ω) :
    FixedParam (iterCore hreg 1).1 (botElem hreg) := by
  classical
  set s := (iterCore hreg 1).1
  set b0 := botElem hreg
  have hb0s : b0 < s := botElem_lt_stageOne hreg
  intro b hsb
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j ij jm
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' => simpa [cons] using hb0s
    | succ _ => omega
  · intro i j ij jm
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' => simpa [cons] using hb0s.trans_le hsb
    | succ _ => omega
  · intro i hi
    cases i with
    | zero => exact le_rfl
    | succ i' => simpa [cons] using hsb
  · let G : Finset Ω := insert b0 F
    have hneG : G.Nonempty := ⟨b0, Finset.mem_insert_self _ _⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneG)
    let e : Fin (k + 1) ↪o Ω := G.orderEmbOfFin hk
    have memG (i : Fin (k + 1)) : e i ∈ G := Finset.orderEmbOfFin_mem G hk i
    have surjG : ∀ r ∈ G, ∃ i : Fin (k + 1), e i = r := by
      intro r hr
      have : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
      exact this
    have he0 : e 0 = b0 := by
      obtain ⟨i, hi⟩ := surjG b0 (Finset.mem_insert_self _ _)
      exact le_antisymm (hi ▸ e.monotone (Fin.zero_le i)) (botElem_le hreg _)
    let DG : PosDemand (k + 1) :=
      Finset.univ.filter (fun r : RowReq (k + 1) =>
        E r.1.1 (padIdx e (e ⟨0, Nat.zero_lt_succ k⟩) r.2.1)
          (padIdx e (e ⟨0, Nat.zero_lt_succ k⟩) r.2.2))
    have realE : Realizes DG e := ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
    obtain ⟨t, ht⟩ := exists_leastTop ⟨e, realE⟩
    obtain ⟨v, hv, hvt⟩ := ht.1
    have hts : t < s := by
      have hmem : t ∈ Set.Iio s := by
        rw [Iio_iterCore_one_eq_leastTops hreg]
        exact Set.mem_iUnion.mpr ⟨⟨k, DG⟩, t, ht, le_rfl⟩
      exact hmem
    let v' : Fin (k + 1) → Ω := fun i => if i = 0 then b0 else v i
    have hv'_le (i : Fin (k + 1)) : v' i ≤ v i := by
      by_cases hi : i = 0
      · simp only [v', if_pos hi]; exact botElem_le hreg _
      · simp only [v', if_neg hi]; exact le_rfl
    have hv'_mono : StrictMono v' := by
      intro i j ij
      by_cases hi : i = 0
      · have hj : j ≠ 0 := by intro h; subst hi; subst h; exact lt_irrefl _ ij
        simp only [v', if_pos hi, if_neg hj]
        exact (botElem_le hreg (v 0)).trans_lt (hv.1 (hi ▸ ij))
      · have hj : j ≠ 0 := by
          intro h; subst h; exact (not_lt_of_ge (Fin.zero_le i)) ij
        simp only [v', if_neg hi, if_neg hj]
        exact hv.1 ij
    have hv'_real : Realizes DG v' := by
      refine ⟨hv'_mono, fun r hr => ?_⟩
      rcases r with ⟨⟨m, hmk⟩, u, w⟩
      have hEv := hv.2 ⟨⟨m, hmk⟩, u, w⟩ hr
      have hEe := realE.2 ⟨⟨m, hmk⟩, u, w⟩ hr
      by_cases hu0 : u ⟨0, Nat.zero_lt_succ m⟩ = 0
      · have hew0 : e (w ⟨0, Nat.zero_lt_succ m⟩) = b0 := by
          have := botElem_no_move hreg hEe (i := 0) (Nat.zero_le _)
            (by simp only [padIdx, dif_pos (Nat.zero_lt_succ m)]; exact congrArg e hu0 |>.trans he0)
          simpa only [padIdx, dif_pos (Nat.zero_lt_succ m)] using this
        have hw0 : w ⟨0, Nat.zero_lt_succ m⟩ = 0 := e.injective (hew0.trans he0.symm)
        cases m with
        | zero =>
          refine (E.refl (n := 0) (x := fun _ => b0) (by omega)).congr (fun i hi => ?_) (fun i hi => ?_)
          · have : i = 0 := by omega
            subst this; simp only [padIdx, dif_pos (Nat.zero_lt_succ 0), hu0, v', if_pos rfl]
          · have : i = 0 := by omega
            subst this; simp only [padIdx, dif_pos (Nat.zero_lt_succ 0), hw0, v', if_pos rfl]
        | succ m' =>
          have hcons : E (m' + 1)
              (cons (v 0) (fun j => padIdx v (v ⟨0, Nat.zero_lt_succ k⟩) u (j + 1)))
              (cons (v 0) (fun j => padIdx v (v ⟨0, Nat.zero_lt_succ k⟩) w (j + 1))) := by
            refine hEv.congr (fun i hi => ?_) (fun i hi => ?_)
            · cases i with
              | zero => simp only [cons, padIdx, dif_pos (Nat.zero_lt_succ _), hu0]
              | succ i' => rfl
            · cases i with
              | zero => simp only [cons, padIdx, dif_pos (Nat.zero_lt_succ _), hw0]
              | succ i' => rfl
          have hlow := E_lower_param (botElem_le hreg (v 0)) hcons
          refine hlow.congr (fun i hi => ?_) (fun i hi => ?_)
          · cases i with
            | zero => simp only [cons, padIdx, dif_pos (Nat.zero_lt_succ _), hu0, v', if_pos rfl]; rfl
            | succ i' =>
              have hne : u ⟨i' + 1, Nat.lt_succ_of_le hi⟩ ≠ 0 := by
                intro h
                have hlt := hEe.shape.left 0 (i' + 1) (by omega) hi
                simp only [padIdx, dif_pos (Nat.zero_lt_succ _), dif_pos (Nat.lt_succ_of_le hi), hu0, h] at hlt
                exact lt_irrefl _ hlt
              simp only [cons, padIdx, dif_pos (Nat.lt_succ_of_le hi), v', if_neg hne]
          · cases i with
            | zero => simp only [cons, padIdx, dif_pos (Nat.zero_lt_succ _), hw0, v', if_pos rfl]; rfl
            | succ i' =>
              have hne : w ⟨i' + 1, Nat.lt_succ_of_le hi⟩ ≠ 0 := by
                intro h
                have hlt := hEe.shape.right 0 (i' + 1) (by omega) hi
                simp only [padIdx, dif_pos (Nat.zero_lt_succ _), dif_pos (Nat.lt_succ_of_le hi), hw0, h] at hlt
                exact lt_irrefl _ hlt
              simp only [cons, padIdx, dif_pos (Nat.lt_succ_of_le hi), v', if_neg hne]
      · refine hEv.congr (fun i hi => ?_) (fun i hi => ?_)
        · have hne : u ⟨i, Nat.lt_succ_of_le hi⟩ ≠ 0 := by
            intro h
            rcases Nat.eq_zero_or_pos i with rfl | ipos
            · exact hu0 h
            · have hlt := hEe.shape.left 0 i ipos hi
              have hle : b0 ≤ e (u ⟨0, Nat.zero_lt_succ m⟩) := botElem_le hreg _
              simp only [padIdx, dif_pos (Nat.zero_lt_succ m), dif_pos (Nat.lt_succ_of_le hi), h, he0] at hlt
              exact (not_lt_of_ge hle) hlt
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), v', if_neg hne]
        · have hne : w ⟨i, Nat.lt_succ_of_le hi⟩ ≠ 0 := by
            intro h
            have hle_uw := hEe.shape.le i hi
            simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), h, he0] at hle_uw
            have hu_eq : u ⟨i, Nat.lt_succ_of_le hi⟩ = 0 :=
              e.injective ((le_antisymm hle_uw (botElem_le hreg _)).trans he0.symm)
            rcases Nat.eq_zero_or_pos i with rfl | ipos
            · exact hu0 hu_eq
            · have hlt := hEe.shape.left 0 i ipos hi
              have hle : b0 ≤ e (u ⟨0, Nat.zero_lt_succ m⟩) := botElem_le hreg _
              simp only [padIdx, dif_pos (Nat.zero_lt_succ m), dif_pos (Nat.lt_succ_of_le hi), hu_eq, he0] at hlt
              exact (not_lt_of_ge hle) hlt
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), v', if_neg hne]
    let h : Ω → Ω := fun r => if hr : r ∈ G then v' (surjG r hr).choose else r
    have he (i : Fin (k + 1)) : h (e i) = v' i := by
      have hp : e i ∈ G := memG i
      simp only [h, dif_pos hp]
      rw [e.injective (surjG (e i) hp).choose_spec]
    have hF_sub_G : F ⊆ G := Finset.subset_insert b0 F
    refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp q hq pq
      obtain ⟨i, rfl⟩ := surjG p (hF_sub_G hp)
      obtain ⟨j, rfl⟩ := surjG q (hF_sub_G hq)
      rw [he i, he j]
      exact hv'_mono (e.strictMono.lt_iff_lt.mp pq)
    · intro r _ rlt
      exact absurd rlt (not_lt_of_ge (botElem_le hreg r))
    · intro i hi hmem
      cases i with
      | zero =>
        change h b0 = b0
        rw [← he0, he 0]
        simp only [v', if_pos rfl, he0]
      | succ i' =>
        have : i' = 0 := by omega
        subst this
        exact absurd (low _ hmem) (lt_irrefl _)
    · intro r hr
      obtain ⟨i, rfl⟩ := surjG r (hF_sub_G hr)
      rw [he i]
      exact ((hv'_le i).trans (hv.1.monotone (Fin.le_last i))).trans_lt (hvt.symm ▸ hts)
    · intro m u w hE inF
      have inG : ∀ i ≤ m, u i ∈ G ∧ w i ∈ G := fun i hi =>
        ⟨hF_sub_G (inF i hi).1, hF_sub_G (inF i hi).2⟩
      have mk : m < k + 1 := by
        let g : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
        have ginj : Function.Injective g := by
          intro i j hij
          have eq1 := (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
          have eq2 := (surjG (u j.1) (inG j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
          have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
          by_contra hne'
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
          · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
          · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
        simpa using Fintype.card_le_of_injective g ginj
      let φ : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
      let ψ : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (w i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).2).choose
      have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
        (surjG (u i) (inG i hi).1).choose_spec
      have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = w i :=
        (surjG (w i) (inG i hi).2).choose_spec
      let r : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
      have hr : r ∈ DG := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
        refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
      refine (hv'_real.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
        rw [← eφ i hi, he]
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
        rw [← eψ i hi, he]

/-- Helper: no strictly monotone function maps `{0, ..., k}` strictly below `(k : Ordinal.{0})`. -/
private theorem no_strictMono_lt_nat_local {k : ℕ} {f : ℕ → Ordinal.{0}}
    (hmono : ∀ a b, a < b → b ≤ k → f a < f b) (hlt : f k < (k : Ordinal.{0})) : False := by
  have hge : ∀ d ≤ k, (d : Ordinal.{0}) ≤ f d := by
    intro d
    induction d with
    | zero => intro _; exact zero_le
    | succ d ih =>
      intro hd
      have h1 : (d : Ordinal.{0}) < f (d + 1) :=
        (ih (by omega)).trans_lt (hmono d (d + 1) (by omega) hd)
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt h1
  exact (not_lt_of_ge (hge k le_rfl)) hlt

/-- Corollary: `E 1 (botElem hreg, S_E) (botElem hreg, C_E)` holds unconditionally in ZFC. -/
theorem stageOne_E1_coreLimit_bot {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    (hreg : OmegaRegular Ω) :
    E 1 (cons (botElem hreg) (fun _ => (iterCore hreg 1).1))
      (cons (botElem hreg) (fun _ => coreLimit hreg)) :=
  fixedParam_stageOne_bot hreg (coreLimit hreg)
    (iterCore_le_core hreg (coreLimit_isCore hreg) 1)

/-- If `S_E < C_E`, any parameter witnessing the failure of `E 1 (p, S_E) (p, C_E)` must be
strictly above `botElem hreg`. -/
theorem stageOne_lt_coreLimit_exists_gt_bot_param {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    (hreg : OmegaRegular Ω) (hlt : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ p : Ω, botElem hreg < p ∧ p < (iterCore hreg 1).1 ∧
      ¬ E 1 (cons p (fun _ => (iterCore hreg 1).1)) (cons p (fun _ => coreLimit hreg)) := by
  have hne : ¬ ((iterCore hreg 1).1 = coreLimit hreg) := hlt.ne
  rw [stageOne_eq_coreLimit_iff_forall_E1 hreg] at hne
  push Not at hne
  obtain ⟨p, hps, hnot⟩ := hne
  refine ⟨p, ?_, hps, hnot⟩
  rcases (botElem_le hreg p).eq_or_lt with heq | hgt
  · exact absurd (heq ▸ stageOne_E1_coreLimit_bot hreg) hnot
  · exact hgt

end TransfiniteThresholdE

/-! ### 3. `S_min` parameter closure from `PinnedBelow` -/

section SMinParamClosure

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Localized `CoordMinimal` parameter closure:** if `p < S_min` and every `q ≤ p` is
`PinnedBelow`, then `FixedParam S_min p` holds unconditionally (no `PLAll` needed). -/
theorem fixedParam_coordMinBound_of_pinnedLe (hreg : OmegaRegular Ω) {p : Ω}
    (hp : p < coordMinBound hreg) (hpin : ∀ q ≤ p, PinnedBelow q) :
    FixedParam (coordMinBound hreg) p := by
  classical
  set s := coordMinBound hreg
  intro b hsb
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j ij jm
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ _ => simpa [cons] using hp
    | succ _ => omega
  · intro i j ij jm
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ _ => simpa [cons] using hp.trans_le hsb
    | succ _ => omega
  · intro i hi
    cases i with
    | zero => exact le_rfl
    | succ _ => simpa [cons] using hsb
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp, by simp, by simp, fun _ _ _ h _ => h⟩
    · let Flow := F.filter (· ≤ p)
      have witness (q : {x // x ∈ Flow}) :
          ∃ (k : ℕ) (D : PosDemand (k + 1)) (v : Fin (k + 1) → Ω) (i : Fin (k + 1)),
            Realizes D v ∧ v i = q.1 ∧ ∀ u, Realizes D u → q.1 ≤ u i := by
        obtain ⟨k, D, i, ⟨v, hv, hvi⟩, hmin⟩ := hpin q.1 (Finset.mem_filter.mp q.2).2
        exact ⟨k, D, v, i, hv, hvi, hmin⟩
      choose kp Dp vp ip hRp heqp hminp using witness
      let G : Finset Ω := F ∪ Flow.attach.biUnion (fun q => Finset.univ.image (vp q))
      have F_sub_G : F ⊆ G := Finset.subset_union_left
      have vp_sub_G (q : {x // x ∈ Flow}) (j : Fin (kp q + 1)) : vp q j ∈ G :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨q, Finset.mem_attach _ q, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      have hneG : G.Nonempty := hne.mono F_sub_G
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneG)
      let e : Fin (k + 1) ↪o Ω := G.orderEmbOfFin hk
      have memG (i : Fin (k + 1)) : e i ∈ G := Finset.orderEmbOfFin_mem G hk i
      have surjG : ∀ r ∈ G, ∃ i : Fin (k + 1), e i = r := by
        intro r hr
        have : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
        exact this
      let DG : PosDemand (k + 1) :=
        Finset.univ.filter (fun r : RowReq (k + 1) =>
          E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
            (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
      have realE : Realizes DG e := ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
      obtain ⟨w, hwMin, hwle⟩ := exists_coordMinimal_le realE
      let h : Ω → Ω := fun r => if hr : r ∈ G then w (surjG r hr).choose else r
      have he (i : Fin (k + 1)) : h (e i) = w i := by
        have hp' : e i ∈ G := memG i
        simp only [h, dif_pos hp']
        rw [e.injective (surjG (e i) hp').choose_spec]
      have hle (r : Ω) (hr : r ∈ G) : h r ≤ r := by
        obtain ⟨i, rfl⟩ := surjG r hr
        rw [he i]
        exact hwle i
      have hmonoG : ∀ a ∈ G, ∀ c ∈ G, a < c → h a < h c := by
        intro a ha c hc ac
        obtain ⟨i, rfl⟩ := surjG a ha
        obtain ⟨j, rfl⟩ := surjG c hc
        rw [he i, he j]
        exact hwMin.1.1 (e.strictMono.lt_iff_lt.mp ac)
      have hkeepG : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ G ∧ v i ∈ G) → E m (h ∘ u) (h ∘ v) := by
        intro m u v hE inG
        have mk : m < k + 1 := by
          let g : Fin (m + 1) → Fin (k + 1) :=
            fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
          have ginj : Function.Injective g := by
            intro i j hij
            have eq1 := (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
            have eq2 := (surjG (u j.1) (inG j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
            have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
            by_contra hne'
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
            · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
            · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
          simpa using Fintype.card_le_of_injective g ginj
        let φ : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
        let ψ : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjG (v i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).2).choose
        have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
          (surjG (u i) (inG i hi).1).choose_spec
        have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = v i :=
          (surjG (v i) (inG i hi).2).choose_spec
        let r : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
        have hr : r ∈ DG := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
          · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
          · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
        refine (hwMin.1.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
          rw [← eφ i hi, he]
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
          rw [← eψ i hi, he]
      have hfix_le : ∀ r ∈ F, r ≤ p → h r = r := by
        intro r hr hrp
        have hrFlow : r ∈ Flow := Finset.mem_filter.mpr ⟨hr, hrp⟩
        let q : {x // x ∈ Flow} := ⟨r, hrFlow⟩
        have hrealq : Realizes (Dp q) (h ∘ vp q) :=
          (hRp q).map (vp_sub_G q) hmonoG hkeepG
        have hge : r ≤ h r := by
          have := hminp q (h ∘ vp q) hrealq
          simpa [Function.comp_apply, heqp q] using this
        exact le_antisymm (hle r (F_sub_G hr)) hge
      refine ⟨h, fun a ha c hc ac => hmonoG a (F_sub_G ha) c (F_sub_G hc) ac, ?_, ?_, ?_,
        fun m u v hE inF =>
          hkeepG m u v hE fun i hi => ⟨F_sub_G (inF i hi).1, F_sub_G (inF i hi).2⟩⟩
      · intro r hr hrp
        exact hfix_le r hr hrp.le
      · intro i hi hmem
        cases i with
        | zero => exact hfix_le p hmem le_rfl
        | succ i' =>
          have : i' = 0 := by omega
          subst this
          exact absurd (low _ hmem) (lt_irrefl _)
      · intro r hr
        obtain ⟨i, rfl⟩ := surjG r (F_sub_G hr)
        rw [he i]
        have hmem : w i ∈ coordMinSet :=
          Set.mem_iUnion.mpr ⟨⟨k, DG⟩, w, hwMin, hwMin.1.1.monotone (Fin.le_last i)⟩
        rw [← Iio_coordMinBound_eq hreg] at hmem
        exact hmem

/-- Corollary on `Ordinal.{0}`: `FixedParam S_min p` (and hence `E 1 (p, S_min) (p, C_E)`)
holds for every `p < ω * 2` unconditionally in ZFC. -/
theorem fixedParam_coordMinBound_lt_omega_mul_two {p : Ordinal.{0}} (hp : p < ω * 2) :
    FixedParam (coordMinBound ordinal_omegaRegular) p := by
  have hp_lt_s : p < coordMinBound ordinal_omegaRegular :=
    (pinnedBelow_lt_stageOne ordinal_omegaRegular (pinnedDown_omega_mul_two p hp)).trans_le
      (stageOne_le_coordMinBound ordinal_omegaRegular)
  exact fixedParam_coordMinBound_of_pinnedLe ordinal_omegaRegular hp_lt_s
    (fun q hqp => pinnedDown_omega_mul_two q (hqp.trans_lt hp))

theorem coordMinBound_E1_coreLimit_lt_omega_mul_two {p : Ordinal.{0}} (hp : p < ω * 2) :
    E 1 (cons p (fun _ => coordMinBound ordinal_omegaRegular))
      (cons p (fun _ => coreLimit ordinal_omegaRegular)) :=
  fixedParam_coordMinBound_lt_omega_mul_two hp (coreLimit ordinal_omegaRegular)
    (coordMinBound_le_coreLimit ordinal_omegaRegular)

/-- Single-roof characterization for `S_min = C_E`: `S_min = C_E` iff `E 1 (p, S_min) (p, C_E)`
for every `p < S_min`. -/
theorem coordMinBound_eq_coreLimit_iff_forall_E1 (hreg : OmegaRegular Ω) :
    coordMinBound hreg = coreLimit hreg ↔
      ∀ p < coordMinBound hreg,
        E 1 (cons p (fun _ => coordMinBound hreg)) (cons p (fun _ => coreLimit hreg)) := by
  have hiff : coordMinBound hreg = coreLimit hreg ↔ Core (coordMinBound hreg) :=
    ⟨fun h => h ▸ coreLimit_isCore hreg,
      fun hc => le_antisymm (coordMinBound_le_coreLimit hreg) (coreLimit_least hreg hc)⟩
  rw [hiff]
  exact core_iff_forall_E1_at_core (coreLimit_isCore hreg) (coordMinBound_le_coreLimit hreg)
    ⟨botElem hreg, (botElem_lt_stageOne hreg).trans_le (stageOne_le_coordMinBound hreg)⟩

/-- If `S_min < C_E` on `Ordinal.{0}`, any parameter witnessing the failure of
`E 1 (p, S_min) (p, C_E)` must satisfy `ω * 2 ≤ p < S_min`. -/
theorem coordMinBound_lt_coreLimit_exists_omega_mul_two_le_param
    (hlt : coordMinBound ordinal_omegaRegular < coreLimit ordinal_omegaRegular) :
    ∃ p : Ordinal.{0}, ω * 2 ≤ p ∧ p < coordMinBound ordinal_omegaRegular ∧
      ¬ E 1 (cons p (fun _ => coordMinBound ordinal_omegaRegular))
          (cons p (fun _ => coreLimit ordinal_omegaRegular)) := by
  have hne : ¬ (coordMinBound ordinal_omegaRegular = coreLimit ordinal_omegaRegular) := hlt.ne
  rw [coordMinBound_eq_coreLimit_iff_forall_E1 ordinal_omegaRegular] at hne
  push Not at hne
  obtain ⟨p, hps, hnot⟩ := hne
  refine ⟨p, ?_, hps, hnot⟩
  by_contra hlt2
  exact hnot (coordMinBound_E1_coreLimit_lt_omega_mul_two (lt_of_not_ge hlt2))

end SMinParamClosure

/-! ### 4. Parallel results on `I` (`SubtleOmega.Fact` and `ImageCore`) -/

section ImageSystemThreshold

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore

/-- Every strictly increasing list of length `l + 1` with `0 < l` is vacuously a `SubtleOmega.Fact`
(the `pin` clause of `Refl` has no index `i + l < l`, and `Suitable` requires `2 ≤ l` and
`length = 2 * l + 1`). -/
theorem fact_of_len_eq_succ {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {zs : List Ω} {l : ℕ} (hinc : zs.Pairwise (· < ·)) (hl : 0 < l) (hlen : zs.length = l + 1) :
    SubtleOmega.Fact zs l := by
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  refine fact_of_basic hc ⟨⟨hinc, hl, by omega⟩, ?_, ?_⟩ ?_
  · intro F low
    refine ⟨id, fun _ _ _ _ lt => lt, fun _ _ _ => rfl, ?_, fun ys m hR _ => by simpa using hR⟩
    intro i a b _ hbi _
    have hdl : zs.dropLast.length = l := by simp [hlen]
    have hlt := (List.getElem?_eq_some_iff.mp hbi).1
    omega
  · intro hl3 hlen6
    omega
  · rintro ⟨hlen2, hl2⟩
    omega

/-- In `Ordinal.{0}`, every nontrivial `SubtleOmega.Fact zs l` (`l + 2 ≤ zs.length`) lies
entirely at or above `ω`. -/
theorem fact_omega_le_of_nontrivial {zs : List Ordinal.{0}} {l : ℕ}
    (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length) :
    ∀ x ∈ zs, (ω : Ordinal.{0}) ≤ x := by
  classical
  have hsh := fact_shape hf
  have hpos : 0 < zs.length := by omega
  have hne : zs ≠ [] := List.ne_nil_of_length_pos hpos
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  have h0_le : ∀ x ∈ zs, zs[0] ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsh.1 _ _ hpos hj jp).le
  have h0_ge_omega : (ω : Ordinal.{0}) ≤ zs[0] := by
    by_contra hltw
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge hltw)
    have hdl_len : zs.dropLast.length = zs.length - 1 := List.length_dropLast
    have hl_lt_dl : l < zs.dropLast.length := by omega
    have h0_lt_dl : 0 < zs.dropLast.length := by omega
    have hlast_eq : zs[zs.length - 1]'(by omega) = c := by
      have := List.getLast?_eq_getElem? (l := zs)
      rw [hc, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hzl_lt_c : zs[l]'(by omega) < c := by
      rw [← hlast_eq]
      exact List.pairwise_iff_getElem.mp hsh.1 _ _ (by omega) (by omega) (by omega)
    have h0_lt_zl : (k : Ordinal.{0}) < zs[l]'(by omega) := by
      rw [← hk]
      exact List.pairwise_iff_getElem.mp hsh.1 _ _ hpos (by omega) hsh.2.1
    let F : Finset Ordinal.{0} :=
      insert (zs[l]'(by omega)) ((Finset.range (k + 1)).image (fun d : ℕ => (d : Ordinal.{0})))
    have hlow : ∀ y ∈ F, y < c := by
      intro y hy
      simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hy
      rcases hy with rfl | ⟨d, hd, rfl⟩
      · exact hzl_lt_c
      · have hdk : (d : Ordinal.{0}) ≤ (k : Ordinal.{0}) := by exact_mod_cast (by omega : d ≤ k)
        exact (hdk.trans_lt h0_lt_zl).trans hzl_lt_c
    obtain ⟨h, hmono, _, hpin, _⟩ := (fact_unfold hc hf).1.2.1 F hlow
    have memF (d : ℕ) (hd : d ≤ k) : (d : Ordinal.{0}) ∈ F :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), rfl⟩)
    have hdl0 : zs.dropLast[0]? = some (zs[0]) := by
      rw [List.getElem?_eq_getElem h0_lt_dl, List.getElem_dropLast]
    have hdll : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
      simp only [Nat.zero_add]
      rw [List.getElem?_eq_getElem hl_lt_dl, List.getElem_dropLast]
    have hpinned : h (zs[l]'(by omega)) = (k : Ordinal.{0}) := by
      rw [← hk]
      exact hpin 0 (zs[0]) (zs[l]'(by omega)) hdl0 hdll (Finset.mem_insert_self _ _)
    have hlt_k : h (k : Ordinal.{0}) < (k : Ordinal.{0}) :=
      calc h (k : Ordinal.{0})
          < h (zs[l]'(by omega)) :=
            hmono (k : Ordinal.{0}) (memF k le_rfl) (zs[l]'(by omega))
              (Finset.mem_insert_self _ _) h0_lt_zl
        _ = (k : Ordinal.{0}) := hpinned
    exact no_strictMono_lt_nat_local (k := k) (f := fun d => h (d : Ordinal.{0}))
      (fun a b ab bk => hmono _ (memF a (by omega)) _ (memF b bk) (by exact_mod_cast ab))
      hlt_k
  exact fun x hx => h0_ge_omega.trans (h0_le x hx)

/-- **Exact base triple in `SubtleOmega.Fact`:** `Fact [ω, ω + 1, ω + 2] 1` holds in `Ordinal.{0}`. -/
theorem fact_omega_triple :
    SubtleOmega.Fact [(ω : Ordinal.{0}), ω + 1, ω + 2] 1 := by
  classical
  have hlt01 : (ω : Ordinal.{0}) < ω + 1 := lt_add_one ω
  have hlt12 : (ω : Ordinal.{0}) + 1 < ω + 2 := by
    have : (1 : Ordinal.{0}) < 2 := by norm_num
    exact (add_lt_add_iff_left ω).mpr this
  have hlt02 : (ω : Ordinal.{0}) < ω + 2 := hlt01.trans hlt12
  refine fact_of_basic (c := (ω : Ordinal.{0}) + 2) (by rfl)
    ⟨⟨by simp [hlt01, hlt12, hlt02], by omega, by simp⟩, ?_, by omega⟩ ?_
  · intro F low
    have hfin : ∀ y ∈ F.filter (· < ω), ∃ n : ℕ, y = (n : Ordinal.{0}) := fun y hy =>
      Ordinal.lt_omega0.mp (Finset.mem_filter.mp hy).2
    choose fN hfN using hfin
    let M : ℕ := (F.filter (· < ω)).attach.sup (fun p => fN p.1 p.2 + 1)
    let h : Ordinal.{0} → Ordinal.{0} := fun y =>
      if y < ω then y else if y = ω then (M : Ordinal.{0}) else ω
    have hltM : ∀ y ∈ F, y < ω → y < (M : Ordinal.{0}) := by
      intro y hy yw
      have hyf : y ∈ F.filter (· < ω) := Finset.mem_filter.mpr ⟨hy, yw⟩
      rw [hfN y hyf]
      have hle : fN y hyf + 1 ≤ M :=
        Finset.le_sup (f := fun q : {x // x ∈ F.filter (· < ω)} => fN q.1 q.2 + 1)
          (Finset.mem_attach _ ⟨y, hyf⟩)
      exact_mod_cast (by omega : fN y hyf < M)
    have hcases : ∀ y ∈ F, y < ω ∨ y = ω ∨ y = ω + 1 := by
      intro y hy
      have hylt : y < ω + 2 := low y hy
      have hyle : y ≤ ω + 1 := by
        have hsucc : Order.succ ((ω : Ordinal.{0}) + 1) = ω + 2 := by
          rw [Order.succ_eq_add_one, add_assoc]; norm_num
        exact Order.le_of_lt_succ (hsucc.symm ▸ hylt)
      rcases lt_or_ge y ω with h1 | h2
      · exact Or.inl h1
      · rcases h2.eq_or_lt with rfl | hgt
        · exact Or.inr (Or.inl rfl)
        · have hge1 : ω + 1 ≤ y := by
            rw [← Order.succ_eq_add_one]
            exact Order.succ_le_of_lt hgt
          exact Or.inr (Or.inr (le_antisymm hyle hge1))
    have hmono : ∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z := by
      intro y hy z hz yz
      rcases hcases y hy with hyw | rfl | rfl <;> rcases hcases z hz with hzw | rfl | rfl
      · simp only [h, if_pos hyw, if_pos hzw]; exact yz
      · simp only [h, if_pos hyw, if_neg (lt_irrefl ω), if_true]; exact hltM y hy hyw
      · simp only [h, if_pos hyw, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']; exact hyw
      · exact absurd (yz.trans hzw) (lt_irrefl _)
      · exact absurd yz (lt_irrefl _)
      · simp only [h, if_neg (lt_irrefl ω), if_true,
          if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']
        exact Ordinal.natCast_lt_omega0 M
      · exact absurd (hlt01.trans (yz.trans hzw)) (lt_irrefl _)
      · exact absurd (hlt01.trans yz) (lt_irrefl _)
      · exact absurd yz (lt_irrefl _)
    have hbound : ∀ y ∈ F, h y < ω + 2 := by
      intro y hy
      rcases hcases y hy with hyw | rfl | rfl
      · simp only [h, if_pos hyw]; exact hyw.trans hlt02
      · simp only [h, if_neg (lt_irrefl ω), if_true]
        exact (Ordinal.natCast_lt_omega0 M).trans hlt02
      · simp only [h, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']; exact hlt02
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro y hy hlt
      have hyw : y < ω := hlt ω (by simp)
      simp only [h, if_pos hyw]
    · intro i a b ha hb _
      have hi : i = 0 := by
        have hlen := (List.getElem?_eq_some_iff.mp hb).1
        simp at hlen; omega
      subst hi
      simp at ha hb
      subst ha; subst hb
      simp only [h, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']
    · intro ys m ⟨hf, _⟩ inF
      have hsh := fact_shape hf
      have hlen_le : ys.length ≤ m + 1 := by
        by_contra hgt
        have hge : m + 2 ≤ ys.length := by omega
        have hge_w := fact_omega_le_of_nontrivial hf hge
        -- Every element of `ys` is in `F` and `≥ ω`, so it is `ω` or `ω + 1`; hence `ys.length ≤ 2`
        have h2 : ys.length ≤ 2 := by
          by_contra h3
          have h0 : 0 < ys.length := by omega
          have h1 : 1 < ys.length := by omega
          have h2' : 2 < ys.length := by omega
          have hw0 : (ω : Ordinal.{0}) ≤ ys[0] := hge_w ys[0] (List.getElem_mem h0)
          have hlt01' : ys[0] < ys[1] := List.pairwise_iff_getElem.mp hsh.1 0 1 h0 h1 (by omega)
          have hlt12' : ys[1] < ys[2] := List.pairwise_iff_getElem.mp hsh.1 1 2 h1 h2' (by omega)
          have hy2F : ys[2] ∈ F := inF _ (List.getElem_mem h2')
          rcases hcases ys[2] hy2F with h2w | h2eq | h2eq1
          · exact (not_lt_of_ge hw0) (hlt01'.trans (hlt12'.trans h2w))
          · exact (not_lt_of_ge hw0) (h2eq ▸ hlt01'.trans hlt12')
          · have hge1 : Order.succ (ω : Ordinal.{0}) ≤ ys[1] :=
              Order.succ_le_of_lt (hw0.trans_lt hlt01')
            rw [Order.succ_eq_add_one] at hge1
            rw [h2eq1] at hlt12'
            exact (not_lt_of_ge hge1) hlt12'
        have hmpos := hsh.2.1
        omega
      have hlen_eq : ys.length = m + 1 := by have := hsh.2.2; omega
      have hinc_map : (ys.map h).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact hsh.1.imp_of_mem fun {a b} ha hb ab => hmono a (inF a ha) b (inF b hb) ab
      refine ⟨fact_of_len_eq_succ hinc_map hsh.2.1 (by simp [hlen_eq]), fun d hd => ?_⟩
      have hd_mem : d ∈ ys.map h := List.mem_of_getLast? hd
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd_mem
      exact hbound y (inF y hy)
  · rintro ⟨_, hl2⟩
    omega

/-- **Gap exclusion at `ω + 3`:** `¬ SubtleOmega.Fact [ω, ω + 1, ω + 3] 1` in `Ordinal.{0}`. -/
theorem not_fact_omega_triple_gap :
    ¬ SubtleOmega.Fact [(ω : Ordinal.{0}), ω + 1, ω + 3] 1 := by
  intro hf
  have hlt01 : (ω : Ordinal.{0}) < ω + 1 := lt_add_one ω
  have hlt12 : (ω : Ordinal.{0}) + 1 < ω + 2 := by
    have : (1 : Ordinal.{0}) < 2 := by norm_num
    exact (add_lt_add_iff_left ω).mpr this
  have hlt23 : (ω : Ordinal.{0}) + 2 < ω + 3 := by
    have : (2 : Ordinal.{0}) < 3 := by norm_num
    exact (add_lt_add_iff_left ω).mpr this
  let F : Finset Ordinal.{0} := {ω, ω + 1, ω + 2}
  have hlow : ∀ y ∈ F, y < ω + 3 := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hlt01.trans (hlt12.trans hlt23), hlt12.trans hlt23, hlt23]
  obtain ⟨h, hmono, _, hpin, hkeep⟩ := (fact_unfold (c := ω + 3) (by rfl) hf).1.2.1 F hlow
  have hw1 : h (ω + 1) = ω := hpin 0 ω (ω + 1) (by rfl) (by rfl) (by simp [F])
  have hw0_lt : h ω < ω :=
    calc h ω < h (ω + 1) := hmono ω (by simp [F]) (ω + 1) (by simp [F]) hlt01
      _ = ω := hw1
  have hbelow : BelowR SubtleOmega.Fact (ω + 3) [ω, ω + 1, ω + 2] 1 :=
    ⟨fact_omega_triple, fun d hd => by simp at hd; subst hd; exact hlt23⟩
  have hmapped : SubtleOmega.Fact ([ω, ω + 1, ω + 2].map h) 1 :=
    (hkeep [ω, ω + 1, ω + 2] 1 hbelow (fun y hy => by simp [F] at hy ⊢; exact hy)).1
  have hge := fact_omega_le_of_nontrivial hmapped (by simp) (h ω) (by simp)
  exact (not_lt_of_ge hge) hw0_lt

/-- **Transfinite parameter threshold on `I`:** `Covers ω S_I` holds unconditionally in ZFC on
`Ordinal.{0}`, where `S_I = ImageCore.next 0`. Thus any witness to `S_I < C_I` requires a
parameter `p ∈ [ω, S_I)`. -/
theorem covers_omega_stageOneI :
    Covers (ω : Ordinal.{0}) (ImageCore.next (0 : Ordinal.{0})) := by
  classical
  have hc0 : (Set.Iio (0 : Ordinal.{0})).Countable := by
    have : Set.Iio (0 : Ordinal.{0}) = ∅ := by ext x; simp
    rw [this]; exact Set.countable_empty
  have hcov0 : Covers (0 : Ordinal.{0}) (ImageCore.next (0 : Ordinal.{0})) :=
    (next_spec reg_ordinal hc0).2.1
  intro F
  have hfin : ∀ p ∈ F.filter (· < ω), ∃ n : ℕ, p = (n : Ordinal.{0}) := fun p hp =>
    Ordinal.lt_omega0.mp (Finset.mem_filter.mp hp).2
  choose fN hfN using hfin
  let M : ℕ := (F.filter (· < ω)).attach.sup (fun p => fN p.1 p.2 + 1)
  let G : Finset Ordinal.{0} := F ∪ (Finset.range (M + 1)).image (fun d : ℕ => (d : Ordinal.{0}))
  obtain ⟨g, cg, hglt⟩ := hcov0 G
  have memG_nat (d : ℕ) (hd : d ≤ M) : (d : Ordinal.{0}) ∈ G :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), rfl⟩)
  have hg_ge : ∀ d ≤ M, (d : Ordinal.{0}) ≤ g (d : Ordinal.{0}) := by
    intro d
    induction d with
    | zero => intro _; exact zero_le
    | succ d ih =>
      intro hd
      have h1 : (d : Ordinal.{0}) < g ((d + 1 : ℕ) : Ordinal.{0}) :=
        (ih (by omega)).trans_lt (cg.1 _ (memG_nat d (by omega)) _ (memG_nat (d + 1) hd)
          (by exact_mod_cast (by omega : d < d + 1)))
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt h1
  let h : Ordinal.{0} → Ordinal.{0} := fun p => if p < ω then p else g p
  have hltM : ∀ p ∈ F, p < ω → p < (M : Ordinal.{0}) := by
    intro p hp pw
    have hpf : p ∈ F.filter (· < ω) := Finset.mem_filter.mpr ⟨hp, pw⟩
    rw [hfN p hpf]
    have hle : fN p hpf + 1 ≤ M :=
      Finset.le_sup (f := fun q : {x // x ∈ F.filter (· < ω)} => fN q.1 q.2 + 1)
        (Finset.mem_attach _ ⟨p, hpf⟩)
    exact_mod_cast (by omega : fN p hpf < M)
  have hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
    intro p hp q hq pq
    by_cases hpw : p < ω <;> by_cases hqw : q < ω
    · simp only [h, if_pos hpw, if_pos hqw]; exact pq
    · simp only [h, if_pos hpw, if_neg hqw]
      have hpm : p < (M : Ordinal.{0}) := hltM p hp hpw
      have hmg : (M : Ordinal.{0}) ≤ g (M : Ordinal.{0}) := hg_ge M le_rfl
      have hmq : (M : Ordinal.{0}) < q := (Ordinal.natCast_lt_omega0 M).trans_le (not_lt.mp hqw)
      have hgmq : g (M : Ordinal.{0}) < g q :=
        cg.1 _ (memG_nat M le_rfl) q (Finset.mem_union_left _ hq) hmq
      exact (hpm.trans_le hmg).trans hgmq
    · exact absurd (pq.trans hqw) hpw
    · simp only [h, if_neg hpw, if_neg hqw]
      exact cg.1 p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq) pq
  refine ⟨h, ⟨hmono, fun p _ pw => by simp [h, if_pos pw], ?_⟩, ?_⟩
  · intro ys l inF
    by_cases hall : ∀ y ∈ ys, (ω : Ordinal.{0}) ≤ y
    · have hmap : ys.map h = ys.map g := List.map_congr_left fun y hy => by
        simp [h, if_neg (not_lt.mpr (hall y hy))]
      rw [hmap]
      exact cg.2.2 ys l (fun y hy => Finset.mem_union_left _ (inF y hy))
    · push Not at hall
      obtain ⟨y0, hy0, hy0w⟩ := hall
      by_cases hlen : l + 2 ≤ ys.length
      · constructor
        · intro hf
          exact absurd (fact_omega_le_of_nontrivial hf hlen y0 hy0) (not_le.mpr hy0w)
        · intro hf_map
          have hmem : y0 ∈ ys.map h := by
            have : h y0 = y0 := by simp [h, if_pos hy0w]
            rw [← this]; exact List.mem_map_of_mem hy0
          exact absurd (fact_omega_le_of_nontrivial hf_map (by simpa using hlen) y0 hmem)
            (not_le.mpr hy0w)
      · constructor
        · intro hf
          have hsh := fact_shape hf
          have hlen_eq : ys.length = l + 1 := by have := hsh.2.2; omega
          have hinc_map : (ys.map h).Pairwise (· < ·) := by
            rw [List.pairwise_map]
            exact hsh.1.imp_of_mem fun {a b} ha hb ab => hmono a (inF a ha) b (inF b hb) ab
          exact fact_of_len_eq_succ hinc_map hsh.2.1 (by simp [hlen_eq])
        · intro hf_map
          have hsh := fact_shape hf_map
          have hlen_eq : ys.length = l + 1 := by have := hsh.2.2; simp at this; omega
          have hinc : ys.Pairwise (· < ·) := by
            have hpw := List.pairwise_map.mp hsh.1
            exact hpw.imp_of_mem fun {a b} ha hb hab => by
              by_contra hge
              rcases (not_lt.mp hge).eq_or_lt with rfl | hba
              · exact lt_irrefl _ hab
              · exact lt_asymm hab (hmono b (inF b hb) a (inF a ha) hba)
          exact fact_of_len_eq_succ hinc hsh.2.1 hlen_eq
  · intro p hp
    by_cases hpw : p < ω
    · simp only [h, if_pos hpw]
      have hpm : p < (M : Ordinal.{0}) := hltM p hp hpw
      exact (hpm.trans_le (hg_ge M le_rfl)).trans (hglt _ (memG_nat M le_rfl))
    · simp only [h, if_neg hpw]
      exact hglt p (Finset.mem_union_left _ hp)

/-! #### `CoordMinimalI`, `PinnedDownI`, `S_min_I`, and `Covers (ω * 2) S_min_I` -/

/-- A finite signed (both positive and negative) `SubtleOmega.Fact` demand on `k` ordered points. -/
structure FactDemand (k : ℕ) where
  pos : List (List (Fin k) × ℕ)
  neg : List (List (Fin k) × ℕ)

def RealizesI {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {k : ℕ}
    (D : FactDemand k) (v : Fin k → Ω) : Prop :=
  StrictMono v ∧
    (∀ q ∈ D.pos, SubtleOmega.Fact (q.1.map v) q.2) ∧
    (∀ q ∈ D.neg, ¬ SubtleOmega.Fact (q.1.map v) q.2)

def CoordMinimalI {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {k : ℕ}
    (D : FactDemand k) (w : Fin k → Ω) : Prop :=
  RealizesI D w ∧ ∀ u : Fin k → Ω, RealizesI D u → (∀ i, u i ≤ w i) → u = w

theorem exists_coordMinimalI_le {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {k : ℕ} {D : FactDemand k} {e : Fin k → Ω} (he : RealizesI D e) :
    ∃ w : Fin k → Ω, CoordMinimalI D w ∧ ∀ i, w i ≤ e i := by
  let S : Set (Fin k → Ω) := {u | RealizesI D u ∧ ∀ i, u i ≤ e i}
  have hne : S.Nonempty := ⟨e, he, fun _ => le_rfl⟩
  obtain ⟨w, ⟨hwR, hwle⟩, hmin⟩ := (coordLt_wf (Ω := Ω) k).has_min S hne
  refine ⟨w, ⟨hwR, fun u hu ule => ?_⟩, hwle⟩
  funext i
  apply le_antisymm (ule i)
  by_contra! hlt
  exact hmin u ⟨hu, fun j => (ule j).trans (hwle j)⟩ ⟨ule, i, hlt⟩

def LeastCoordI {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {k : ℕ}
    (D : FactDemand k) (i : Fin k) (p : Ω) : Prop :=
  (∃ v, RealizesI D v ∧ v i = p) ∧ ∀ w, RealizesI D w → p ≤ w i

def PinnedBelowI {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (p : Ω) : Prop :=
  ∃ (k : ℕ) (D : FactDemand (k + 1)) (i : Fin (k + 1)), LeastCoordI D i p

def PinnedDownI {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (s : Ω) : Prop :=
  ∀ p, p < s → PinnedBelowI p

/-- Every coordinatewise-minimal `I`-copy lies strictly below every `CoreI` point. -/
theorem coordMinimalI_lt_coreI {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {a : Ω} (core : CoreI a) {k : ℕ} {D : FactDemand k} {w : Fin k → Ω}
    (hw : CoordMinimalI D w) : ∀ i, w i < a := by
  classical
  let F : Finset Ω := Finset.univ.image w
  have sub (i : Fin k) : w i ∈ F := Finset.mem_image_of_mem w (Finset.mem_univ i)
  obtain ⟨h, ch, hlt⟩ := core F
  have hR : RealizesI D (h ∘ w) := by
    refine ⟨fun i j ij => ch.1 _ (sub i) _ (sub j) (hw.1.1 ij), ?_, ?_⟩
    · intro q hq
      have hsub : ∀ y ∈ q.1.map w, y ∈ F := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
        exact sub i
      rw [← List.map_map]
      exact (ch.2.2 (q.1.map w) q.2 hsub).mp (hw.1.2.1 q hq)
    · intro q hq
      have hsub : ∀ y ∈ q.1.map w, y ∈ F := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
        exact sub i
      rw [← List.map_map]
      exact fun hf => hw.1.2.2 q hq ((ch.2.2 (q.1.map w) q.2 hsub).mpr hf)
  have hle : ∀ i, (h ∘ w) i ≤ w i := by
    intro i
    by_cases hwa : w i < a
    · simp only [Function.comp_apply, ch.2.1 (w i) (sub i) hwa, le_rfl]
    · exact ((hlt (w i) (sub i)).trans_le (not_lt.mp hwa)).le
  have heq : h ∘ w = w := hw.2 (h ∘ w) hR hle
  intro i
  have : h (w i) = w i := congrFun heq i
  rw [← this]
  exact hlt (w i) (sub i)

/-- Downward-closed set of points at or below the top of a `CoordMinimalI` copy. -/
def coordMinSetI {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] : Set Ω :=
  ⋃ (p : Σ k : ℕ, FactDemand (k + 1)),
    {x : Ω | ∃ w, CoordMinimalI p.2 w ∧ x ≤ w (Fin.last p.1)}

/-- `S_min_I` on `Ordinal.{0}`: least strict upper bound of all tops of `CoordMinimalI` copies. -/
theorem coordMinSetI_countable : (coordMinSetI (Ω := Ordinal.{0})).Countable := by
  obtain ⟨c, hcore, hcnt, -⟩ := exists_least_core reg_ordinal.{0}
  refine hcnt.mono fun x hx => ?_
  obtain ⟨⟨k, D⟩, w, hw, xw⟩ := Set.mem_iUnion.mp hx
  exact xw.trans_lt (coordMinimalI_lt_coreI hcore hw (Fin.last k))

noncomputable def coordMinBoundI : Ordinal.{0} :=
  leastStrictBound ordinal_omegaRegular coordMinSetI_countable

theorem Iio_coordMinBoundI_eq : Set.Iio coordMinBoundI = coordMinSetI :=
  Iio_leastStrictBound_eq ordinal_omegaRegular coordMinSetI_countable fun hx yx => by
    obtain ⟨p, w, hw, xw⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨p, w, hw, yx.trans xw⟩

/-- **Localized `Covers` at `S_min_I` from `PinnedDownI`:** if `PinnedDownI a` holds, then
`Covers a coordMinBoundI` holds unconditionally in ZFC. -/
theorem covers_coordMinBoundI_of_pinnedDownI {a : Ordinal.{0}} (hpd : PinnedDownI a) :
    Covers a coordMinBoundI := by
  classical
  intro F
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, ⟨by simp, by simp, fun ys l _ => by simp⟩, by simp⟩
  · let Flow := F.filter (· < a)
    have witness (q : {x // x ∈ Flow}) :
        ∃ (k : ℕ) (D : FactDemand (k + 1)) (v : Fin (k + 1) → Ordinal.{0}) (i : Fin (k + 1)),
          RealizesI D v ∧ v i = q.1 ∧ ∀ u, RealizesI D u → q.1 ≤ u i := by
      obtain ⟨k, D, i, ⟨v, hv, hvi⟩, hmin⟩ := hpd q.1 (Finset.mem_filter.mp q.2).2
      exact ⟨k, D, v, i, hv, hvi, hmin⟩
    choose kp Dp vp ip hRp heqp hminp using witness
    let G : Finset Ordinal.{0} := F ∪ Flow.attach.biUnion (fun q => Finset.univ.image (vp q))
    have F_sub_G : F ⊆ G := Finset.subset_union_left
    have vp_sub_G (q : {x // x ∈ Flow}) (j : Fin (kp q + 1)) : vp q j ∈ G :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_attach _ q, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hneG : G.Nonempty := hne.mono F_sub_G
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneG)
    let e : Fin (k + 1) ↪o Ordinal.{0} := G.orderEmbOfFin hk
    have memG (i : Fin (k + 1)) : e i ∈ G := Finset.orderEmbOfFin_mem G hk i
    have surjG : ∀ r ∈ G, ∃ i : Fin (k + 1), e i = r := by
      intro r hr
      have : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
      exact this
    -- All strictly increasing index lists `xs` with step `l < xs.length`
    let allIdxs : List (List (Fin (k + 1)) × ℕ) :=
      ((List.finRange (k + 1)).sublists.product (List.range (k + 1)))
    let DG : FactDemand (k + 1) :=
      { pos := allIdxs.filter (fun q => decide (SubtleOmega.Fact (q.1.map e) q.2))
        neg := allIdxs.filter (fun q => decide (¬ SubtleOmega.Fact (q.1.map e) q.2)) }
    have realE : RealizesI DG e := by
      refine ⟨e.strictMono, ?_, ?_⟩
      · intro q hq; simpa using (List.mem_filter.mp hq).2
      · intro q hq; simpa using (List.mem_filter.mp hq).2
    obtain ⟨w, hwMin, hwle⟩ := exists_coordMinimalI_le realE
    let h : Ordinal.{0} → Ordinal.{0} := fun r => if hr : r ∈ G then w (surjG r hr).choose else r
    have he (i : Fin (k + 1)) : h (e i) = w i := by
      have hp : e i ∈ G := memG i
      simp only [h, dif_pos hp]
      rw [e.injective (surjG (e i) hp).choose_spec]
    have hle (r : Ordinal.{0}) (hr : r ∈ G) : h r ≤ r := by
      obtain ⟨i, rfl⟩ := surjG r hr
      rw [he i]; exact hwle i
    have hmonoG : ∀ x ∈ G, ∀ y ∈ G, x < y → h x < h y := by
      intro x hx y hy xy
      obtain ⟨i, rfl⟩ := surjG x hx
      obtain ⟨j, rfl⟩ := surjG y hy
      rw [he i, he j]
      exact hwMin.1.1 (e.strictMono.lt_iff_lt.mp xy)
    have hfactG : ∀ ys l, (∀ y ∈ ys, y ∈ G) → (SubtleOmega.Fact ys l ↔ SubtleOmega.Fact (ys.map h) l) := by
      intro ys l inG
      by_cases hsh_ys : ys.Pairwise (· < ·) ∧ 0 < l ∧ l < ys.length
      · -- Map `ys` back to a strictly increasing sublist of `List.finRange (k + 1)`
        let idxOf : Ordinal.{0} → Fin (k + 1) := fun r =>
          if hr : r ∈ G then (surjG r hr).choose else ⟨0, Nat.zero_lt_succ k⟩
        let xs : List (Fin (k + 1)) := ys.map idxOf
        have hmap_e : xs.map e = ys := by
          rw [List.map_map]
          have hcongr : ∀ y ∈ ys, (e ∘ idxOf) y = y := fun y hy => by
            simp only [Function.comp_apply, idxOf, dif_pos (inG y hy)]
            exact (surjG y (inG y hy)).choose_spec
          rw [List.map_congr_left hcongr]
          exact List.map_id' ys
        have hmap_w : xs.map w = ys.map h := by
          rw [List.map_map]
          refine List.map_congr_left fun y hy => ?_
          simp only [Function.comp_apply, idxOf, h, dif_pos (inG y hy)]
        have hxs_inc : xs.Pairwise (· < ·) := by
          rw [List.pairwise_map]
          exact hsh_ys.1.imp_of_mem fun {a b} ha hb ab => by
            apply e.strictMono.lt_iff_lt.mp
            have ea : e (idxOf a) = a := by
              simp only [idxOf, dif_pos (inG a ha)]
              exact (surjG a (inG a ha)).choose_spec
            have eb : e (idxOf b) = b := by
              simp only [idxOf, dif_pos (inG b hb)]
              exact (surjG b (inG b hb)).choose_spec
            rw [ea, eb]; exact ab
        have hxs_sub : List.Sublist xs (List.finRange (k + 1)) := by
          have haux : ∀ (l1 l2 : List (Fin (k + 1))), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
              (∀ x ∈ l1, x ∈ l2) → List.Sublist l1 l2 := by
            intro l1
            induction l1 with
            | nil => intro _ _ _ _; exact List.nil_sublist _
            | cons a t ih =>
              intro l2 h1 h2 hmem
              induction l2 with
              | nil => exact absurd (hmem a (by simp)) (by simp)
              | cons b u ih2 =>
                rcases lt_trichotomy a b with hab | rfl | hba
                · rcases List.mem_cons.mp (hmem a (by simp)) with rfl | hau
                  · exact absurd hab (lt_irrefl _)
                  · have hb_lt_a := (List.pairwise_cons.mp h2).1 a hau
                    exact absurd (hab.trans hb_lt_a) (lt_irrefl _)
                · exact List.Sublist.cons_cons a (ih u (List.pairwise_cons.mp h1).2
                    (List.pairwise_cons.mp h2).2 fun x hx => by
                      rcases List.mem_cons.mp (hmem x (List.mem_cons_of_mem a hx)) with rfl | hxu
                      · exact absurd ((List.pairwise_cons.mp h1).1 x hx) (lt_irrefl _)
                      · exact hxu)
                · exact List.Sublist.cons b (ih2 (List.pairwise_cons.mp h2).2 fun x hx => by
                    rcases List.mem_cons.mp (hmem x hx) with rfl | hxu
                    · rcases List.mem_cons.mp hx with rfl | hxt
                      · exact absurd hba (lt_irrefl _)
                      · exact absurd (hba.trans ((List.pairwise_cons.mp h1).1 x hxt)) (lt_irrefl _)
                    · exact hxu)
          exact haux xs (List.finRange (k + 1)) hxs_inc (List.pairwise_lt_finRange _)
            (fun x _ => List.mem_finRange x)
        have hxs_len_le : xs.length ≤ k + 1 := by
          have := hxs_sub.length_le; simpa using this
        have hl_lt : l < k + 1 := by
          have : xs.length = ys.length := List.length_map _
          omega
        have hq_all : (xs, l) ∈ allIdxs :=
          List.mem_product.mpr ⟨List.mem_sublists.mpr hxs_sub, List.mem_range.mpr hl_lt⟩
        rw [← hmap_w, ← hmap_e]
        constructor
        · intro hfe
          have hpos : (xs, l) ∈ DG.pos :=
            List.mem_filter.mpr ⟨hq_all, by simpa using hfe⟩
          exact hwMin.1.2.1 (xs, l) hpos
        · intro hfw
          by_contra hne_e
          have hneg : (xs, l) ∈ DG.neg :=
            List.mem_filter.mpr ⟨hq_all, by simpa using hne_e⟩
          exact hwMin.1.2.2 (xs, l) hneg hfw
      · -- Neither `ys` nor `ys.map h` has `Shape`
        constructor
        · intro hf
          exact absurd (fact_shape hf) hsh_ys
        · intro hf_map
          have hsh_map := fact_shape hf_map
          have hinc_ys : ys.Pairwise (· < ·) := by
            have hpw := List.pairwise_map.mp hsh_map.1
            exact hpw.imp_of_mem fun {a b} ha hb hab => by
              by_contra hge
              rcases (not_lt.mp hge).eq_or_lt with rfl | hba
              · exact lt_irrefl _ hab
              · exact lt_asymm hab (hmonoG b (inG b hb) a (inG a ha) hba)
          exact absurd ⟨hinc_ys, hsh_map.2.1, by simpa using hsh_map.2.2⟩ hsh_ys
    refine ⟨h, ⟨fun x hx y hy xy => hmonoG x (F_sub_G hx) y (F_sub_G hy) xy, ?_,
      fun ys l inF => hfactG ys l fun y hy => F_sub_G (inF y hy)⟩, ?_⟩
    · intro r hr hra
      have hrFlow : r ∈ Flow := Finset.mem_filter.mpr ⟨hr, hra⟩
      let q : {x // x ∈ Flow} := ⟨r, hrFlow⟩
      have hrealq : RealizesI (Dp q) (h ∘ vp q) := by
        refine ⟨fun i j ij => hmonoG _ (vp_sub_G q i) _ (vp_sub_G q j) ((hRp q).1 ij), ?_, ?_⟩
        · intro row hrow
          have hsub : ∀ y ∈ row.1.map (vp q), y ∈ G := fun y hy => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
            exact vp_sub_G q i
          rw [← List.map_map]
          exact (hfactG (row.1.map (vp q)) row.2 hsub).mp ((hRp q).2.1 row hrow)
        · intro row hrow
          have hsub : ∀ y ∈ row.1.map (vp q), y ∈ G := fun y hy => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
            exact vp_sub_G q i
          rw [← List.map_map]
          exact fun hf => (hRp q).2.2 row hrow ((hfactG (row.1.map (vp q)) row.2 hsub).mpr hf)
      have hge : r ≤ h r := by
        have := hminp q (h ∘ vp q) hrealq
        simpa [Function.comp_apply, heqp q] using this
      exact le_antisymm (hle r (F_sub_G hr)) hge
    · intro r hr
      obtain ⟨i, rfl⟩ := surjG r (F_sub_G hr)
      rw [he i]
      have hmem : w i ∈ coordMinSetI :=
        Set.mem_iUnion.mpr ⟨⟨k, DG⟩, w, hwMin, hwMin.1.1.monotone (Fin.le_last i)⟩
      rw [← Iio_coordMinBoundI_eq] at hmem
      exact hmem

/-- Every finite ordinal `n < ω` is `PinnedBelowI`. -/
theorem pinnedBelowI_nat (n : ℕ) : PinnedBelowI (n : Ordinal.{0}) := by
  refine ⟨n, ⟨[], []⟩, Fin.last n, ⟨fun i => (i.1 : Ordinal.{0}),
    ⟨fun i j ij => Nat.cast_lt.mpr ij, by simp, by simp⟩, rfl⟩, fun w hw => ?_⟩
  have hge : ∀ d (hd : d ≤ n), (d : Ordinal.{0}) ≤ w ⟨d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; exact zero_le
    | succ d ih =>
      intro hd
      have h1 : (d : Ordinal.{0}) < w ⟨d + 1, by omega⟩ :=
        (ih (by omega)).trans_lt (hw.1 (by show d < d + 1; omega))
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt h1
  simpa [Fin.last] using hge n le_rfl

/-- Every `ω + n` (`n : ℕ`) is `PinnedBelowI`, witnessed by `Fact [v 0, v 1, v 2] 1`. -/
theorem pinnedBelowI_omega_add (n : ℕ) : PinnedBelowI ((ω : Ordinal.{0}) + n) := by
  let k := max 2 n
  have hk0 : 0 < k + 1 := by omega
  have hk1 : 1 < k + 1 := by omega
  have hk2 : 2 < k + 1 := by omega
  have hkn : n < k + 1 := by omega
  let D : FactDemand (k + 1) := ⟨[([⟨0, hk0⟩, ⟨1, hk1⟩, ⟨2, hk2⟩], 1)], []⟩
  refine ⟨k, D, ⟨n, hkn⟩, ⟨fun i => (ω : Ordinal.{0}) + (i.1 : Ordinal.{0}), ?_, rfl⟩, fun w hw => ?_⟩
  · refine ⟨fun i j ij => (add_lt_add_iff_left ω).mpr (Nat.cast_lt.mpr ij), ?_, by simp [D]⟩
    intro q hq
    simp only [D, List.mem_singleton] at hq
    subst hq
    simpa [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] using fact_omega_triple
  · have hwf : SubtleOmega.Fact [w ⟨0, hk0⟩, w ⟨1, hk1⟩, w ⟨2, hk2⟩] 1 :=
      hw.2.1 ([⟨0, hk0⟩, ⟨1, hk1⟩, ⟨2, hk2⟩], 1) (by simp [D])
    have hw0 : (ω : Ordinal.{0}) ≤ w ⟨0, hk0⟩ :=
      fact_omega_le_of_nontrivial hwf (by simp) (w ⟨0, hk0⟩) (by simp)
    have hge : ∀ d (hd : d ≤ n), (ω : Ordinal.{0}) + (d : Ordinal.{0}) ≤ w ⟨d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; simpa using hw0
      | succ d ih =>
        intro hd
        have h1 : (ω : Ordinal.{0}) + (d : Ordinal.{0}) < w ⟨d + 1, by omega⟩ :=
          (ih (by omega)).trans_lt (hw.1 (by show d < d + 1; omega))
        rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt h1
    exact hge n le_rfl

/-- **`PinnedDownI (ω * 2)` unconditionally in ZFC.** -/
theorem pinnedDownI_omega_mul_two : PinnedDownI ((ω : Ordinal.{0}) * 2) := by
  intro p hp
  rcases lt_or_ge p ω with hlt | hge
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
    exact pinnedBelowI_nat n
  · have hsub : p - ω < ω := by
      have h2 : (ω : Ordinal.{0}) * 2 = ω + ω := by
        rw [← one_add_one_eq_two, mul_add, mul_one]
      rw [h2] at hp
      exact Ordinal.sub_lt_of_lt_add hp Ordinal.omega0_pos
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
    have heq : p = ω + (n : Ordinal.{0}) := by rw [← hn, Ordinal.add_sub_cancel_of_le hge]
    rw [heq]
    exact pinnedBelowI_omega_add n

/-- **`Covers (ω * 2) S_min_I` unconditionally in ZFC.** -/
theorem covers_omega_mul_two_coordMinBoundI :
    Covers ((ω : Ordinal.{0}) * 2) coordMinBoundI :=
  covers_coordMinBoundI_of_pinnedDownI pinnedDownI_omega_mul_two

end ImageSystemThreshold

/-! ### 5. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo

/-- `R1Calculator.intervalCheck` checks (`by decide`) corroborating the finite/transfinite
threshold behavior in pure `R₁`: `0 <₁ 1` and `1 <₁ 2` both fail, `ω ≤₁ ω + 1` holds,
and `ω ≤₁ ω + 2` fails. -/
theorem r1_threshold_checks :
    intervalCheck ⟨oZero, by decide⟩ ⟨oOne, by decide⟩ = false ∧
    intervalCheck ⟨oOne, by decide⟩ ⟨oTwo, by decide⟩ = false ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsStageOneParamThreshold

#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.E_lower_param
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.fixedParam_iff_at_core
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.core_iff_forall_E1_at_core
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.stageOne_eq_coreLimit_iff_forall_E1
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.fixedParam_stageOne_bot
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.stageOne_E1_coreLimit_bot
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.stageOne_lt_coreLimit_exists_gt_bot_param
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.fixedParam_coordMinBound_of_pinnedLe
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.fixedParam_coordMinBound_lt_omega_mul_two
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.coordMinBound_eq_coreLimit_iff_forall_E1
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.coordMinBound_lt_coreLimit_exists_omega_mul_two_le_param
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.fact_of_len_eq_succ
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.fact_omega_le_of_nontrivial
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.fact_omega_triple
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.not_fact_omega_triple_gap
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.covers_omega_stageOneI
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.covers_coordMinBoundI_of_pinnedDownI
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.pinnedDownI_omega_mul_two
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.covers_omega_mul_two_coordMinBoundI
#print axioms LogicUnity.CrossRepo.JointPinsStageOneParamThreshold.r1_threshold_checks

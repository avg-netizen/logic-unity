import LogicUnity.CrossRepo.JointPinsCleanRankCalibration
import LogicUnity.CrossRepo.JointPinsCountable
import LogicUnity.CrossRepo.RoadmapAudit3
import LogicUnity.CrossRepo.ImageCoreSeeds
import R1Calculator.Correctness

namespace LogicUnity.CrossRepo.JointPinsFullDemandReduction

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsCleanRankCalibration
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageInvariance
open LogicUnity.CrossRepo.CompletionLos
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed

set_option linter.unusedSectionVars false

/-! ### Part 1: Single-Family Reduction on `E` (`FullDemand k` and `S_E`) -/

section FullDemandE

/-- An index-comparable `E`-row requirement on `k` points: both index tuples are strictly
increasing and the left tuple is pointwise `≤` the right tuple. -/
def comparableReq (k : ℕ) (r : RowReq k) : Prop :=
  StrictMono r.2.1 ∧ StrictMono r.2.2 ∧ ∀ i, r.2.1 i ≤ r.2.2 i

/-- The full positive `E`-demand on `k + 1` points: all index-comparable row requirements. -/
noncomputable def FullDemand (k : ℕ) : PosDemand (k + 1) := by
  classical
  exact Finset.univ.filter (comparableReq (k + 1))

theorem mem_fullDemand_iff {k : ℕ} {r : RowReq (k + 1)} :
    r ∈ FullDemand k ↔ comparableReq (k + 1) r := by
  classical
  simp [FullDemand]

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every row requirement in a realizable positive demand is index-comparable. -/
theorem comparableReq_of_realizes {k : ℕ} {D : PosDemand (k + 1)} {u : Fin (k + 1) → Ω}
    (hu : Realizes D u) {r : RowReq (k + 1)} (hr : r ∈ D) :
    comparableReq (k + 1) r := by
  have hE := hu.2 r hr
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hlt := hE.shape.left i.1 j.1 (Fin.lt_def.mp hij) (Nat.le_of_lt_succ j.2)
    simp only [padIdx, dif_pos i.2, dif_pos j.2] at hlt
    exact hu.1.lt_iff_lt.mp hlt
  · intro i j hij
    have hlt := hE.shape.right i.1 j.1 (Fin.lt_def.mp hij) (Nat.le_of_lt_succ j.2)
    simp only [padIdx, dif_pos i.2, dif_pos j.2] at hlt
    exact hu.1.lt_iff_lt.mp hlt
  · intro i
    have hle := hE.shape.le i.1 (Nat.le_of_lt_succ i.2)
    simp only [padIdx, dif_pos i.2] at hle
    exact hu.1.le_iff_le.mp hle

/-- **Dominance of `FullDemand k`:** if `D : PosDemand (k + 1)` is realizable, then every
realization of `FullDemand k` realizes `D`. -/
theorem realizes_of_fullDemand {k : ℕ} {D : PosDemand (k + 1)}
    (hD : ∃ u : Fin (k + 1) → Ω, Realizes D u) {v : Fin (k + 1) → Ω}
    (hv : Realizes (FullDemand k) v) : Realizes D v := by
  obtain ⟨u, hu⟩ := hD
  refine ⟨hv.1, fun r hr => hv.2 r (mem_fullDemand_iff.mpr (comparableReq_of_realizes hu hr))⟩

/-- Every `Full` chart realizes `FullDemand k` on its first `k + 1` points. -/
theorem fullDemand_realizable_of_full {X : ℕ → Ω} (hX : JointPins.Full X) (k : ℕ) :
    Realizes (FullDemand k) (fun i : Fin (k + 1) => X i.1) := by
  refine ⟨fun i j hij => hX.1 (Fin.lt_def.mp hij), fun r hr => ?_⟩
  obtain ⟨hφ, hψ, hle⟩ := mem_fullDemand_iff.mp hr
  let I : ℕ → ℕ := fun i => if hi : i < r.1.1 + 1 then (r.2.1 ⟨i, hi⟩).1 else i + (k + 1)
  let K : ℕ → ℕ := fun i => if hi : i < r.1.1 + 1 then (r.2.2 ⟨i, hi⟩).1 else i + (k + 1)
  have hI : ∀ i j, i < j → j ≤ r.1.1 → I i < I j := by
    intro i j hij hj
    have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le hij hj)
    have hj' : j < r.1.1 + 1 := Nat.lt_succ_of_le hj
    simp only [I, dif_pos hi', dif_pos hj']
    exact Fin.lt_def.mp (hφ (Fin.mk_lt_mk.mpr hij))
  have hK : ∀ i j, i < j → j ≤ r.1.1 → K i < K j := by
    intro i j hij hj
    have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le hij hj)
    have hj' : j < r.1.1 + 1 := Nat.lt_succ_of_le hj
    simp only [K, dif_pos hi', dif_pos hj']
    exact Fin.lt_def.mp (hψ (Fin.mk_lt_mk.mpr hij))
  have hIK : ∀ i ≤ r.1.1, I i ≤ K i := by
    intro i hi
    have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
    simp only [I, K, dif_pos hi']
    exact Fin.le_def.mp (hle ⟨i, hi'⟩)
  have hE := hX.2 r.1.1 I K hI hK hIK
  refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
  · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
    simp only [I, padIdx, dif_pos hi']
  · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
    simp only [K, padIdx, dif_pos hi']

/-- Under a `NormalMeasure` anywhere, `FullDemand k` is realizable in `Ordinal.{0}` for every `k`. -/
theorem fullDemand_realizable_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) (k : ℕ) :
    ∃ v : Fin (k + 1) → Ordinal.{0}, Realizes (FullDemand k) v := by
  haveI : Uncountable Ordinal.{0} := ordinal_omegaRegular.uncountable
  obtain ⟨X, hX⟩ := JointPins.chart_everywhere (Λ := Ordinal.{0}) M
  exact ⟨fun i => X i.1, fullDemand_realizable_of_full hX k⟩

/-- Restriction of a realization of `FullDemand (k + 1)` to its first `k + 1` coordinates
realizes `FullDemand k`. -/
theorem realizes_fullDemand_castSucc {k : ℕ} {v : Fin (k + 2) → Ω}
    (hv : Realizes (FullDemand (k + 1)) v) :
    Realizes (FullDemand k) (fun i : Fin (k + 1) => v i.castSucc) := by
  refine ⟨fun i j hij => hv.1 (Fin.castSucc_lt_castSucc_iff.mpr hij), fun r hr => ?_⟩
  obtain ⟨hφ, hψ, hle⟩ := mem_fullDemand_iff.mp hr
  let r' : RowReq (k + 2) :=
    ⟨⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩,
      (fun i => (r.2.1 i).castSucc, fun i => (r.2.2 i).castSucc)⟩
  have hr' : r' ∈ FullDemand (k + 1) := by
    refine mem_fullDemand_iff.mpr ⟨?_, ?_, ?_⟩
    · intro i j hij; exact Fin.castSucc_lt_castSucc_iff.mpr (hφ hij)
    · intro i j hij; exact Fin.castSucc_lt_castSucc_iff.mpr (hψ hij)
    · intro i; exact Fin.castSucc_le_castSucc_iff.mpr (hle i)
  have hE := hv.2 r' hr'
  refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
  · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
    simp only [r', padIdx, dif_pos hi']
  · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
    simp only [r', padIdx, dif_pos hi']

/-- Least top of `FullDemand k` given realizability. -/
noncomputable def fullLeastTop (hreal : ∀ k, ∃ v : Fin (k + 1) → Ω, Realizes (FullDemand k) v)
    (k : ℕ) : Ω :=
  (exists_leastTop (hreal k)).choose

theorem fullLeastTop_spec (hreal : ∀ k, ∃ v : Fin (k + 1) → Ω, Realizes (FullDemand k) v)
    (k : ℕ) : LeastTop (FullDemand k) (fullLeastTop hreal k) :=
  (exists_leastTop (hreal k)).choose_spec

theorem leastTop_unique {k : ℕ} {D : PosDemand (k + 1)} {t₁ t₂ : Ω}
    (h₁ : LeastTop D t₁) (h₂ : LeastTop D t₂) : t₁ = t₂ := by
  obtain ⟨v₁, hv₁, rfl⟩ := h₁.1
  obtain ⟨v₂, hv₂, rfl⟩ := h₂.1
  exact le_antisymm (h₁.2 v₂ hv₂) (h₂.2 v₁ hv₁)

theorem fullLeastTop_irrel
    (h₁ h₂ : ∀ k, ∃ v : Fin (k + 1) → Ω, Realizes (FullDemand k) v) (k : ℕ) :
    fullLeastTop h₁ k = fullLeastTop h₂ k :=
  leastTop_unique (fullLeastTop_spec h₁ k) (fullLeastTop_spec h₂ k)

/-- Every realizable `(k + 1)`-point demand has its least top `≤ fullLeastTop k`. -/
theorem leastTop_le_fullLeastTop
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ω, Realizes (FullDemand k) v)
    {k : ℕ} {D : PosDemand (k + 1)} {t : Ω} (ht : LeastTop D t) :
    t ≤ fullLeastTop hreal k := by
  obtain ⟨v, hv, hvt⟩ := (fullLeastTop_spec hreal k).1
  have hD : ∃ u, Realizes D u := let ⟨u, hu, _⟩ := ht.1; ⟨u, hu⟩
  exact hvt ▸ ht.2 v (realizes_of_fullDemand hD hv)

/-- `fullLeastTop` is strictly increasing in `k`. -/
theorem fullLeastTop_lt_succ
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ω, Realizes (FullDemand k) v) (k : ℕ) :
    fullLeastTop hreal k < fullLeastTop hreal (k + 1) := by
  obtain ⟨v, hv, hvt⟩ := (fullLeastTop_spec hreal (k + 1)).1
  have hv' := realizes_fullDemand_castSucc hv
  have hle : fullLeastTop hreal k ≤ v (Fin.last k).castSucc :=
    (fullLeastTop_spec hreal k).2 (fun i => v i.castSucc) hv'
  have hlt : v (Fin.last k).castSucc < v (Fin.last (k + 1)) :=
    hv.1 (Fin.castSucc_lt_last (Fin.last k))
  exact hle.trans_lt (hvt ▸ hlt)

theorem fullLeastTop_strictMono
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ω, Realizes (FullDemand k) v) :
    StrictMono (fullLeastTop hreal) :=
  strictMono_nat_of_lt_succ (fullLeastTop_lt_succ hreal)

/-- **Single-family characterization of `S_E` in `Ordinal.{0}`:**
whenever `FullDemand k` is realizable for all `k` (in particular under a `NormalMeasure`),
stage 1 `(iterCore ordinal_omegaRegular 1).1` equals `⨆ k, fullLeastTop hreal k`. -/
theorem stageOne_eq_iSup_fullLeastTop
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ordinal.{0}, Realizes (FullDemand k) v) :
    (iterCore ordinal_omegaRegular 1).1 = ⨆ k : ℕ, fullLeastTop hreal k := by
  apply le_antisymm
  · by_contra! hlt
    have hmem : (⨆ k : ℕ, fullLeastTop hreal k) ∈ Set.Iio (iterCore ordinal_omegaRegular 1).1 := hlt
    rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular] at hmem
    obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, t, ht, hle⟩ := hmem
    have h1 : t ≤ fullLeastTop hreal k := leastTop_le_fullLeastTop hreal ht
    have h2 : fullLeastTop hreal k < fullLeastTop hreal (k + 1) := fullLeastTop_lt_succ hreal k
    have h3 : fullLeastTop hreal (k + 1) ≤ ⨆ n : ℕ, fullLeastTop hreal n :=
      Ordinal.le_iSup (fullLeastTop hreal) (k + 1)
    exact (hle.trans h1 |>.trans_lt h2 |>.trans_le h3).false
  · refine Ordinal.iSup_le fun k => ?_
    have hlt : fullLeastTop hreal k < (iterCore ordinal_omegaRegular 1).1 := by
      change fullLeastTop hreal k ∈ Set.Iio (iterCore ordinal_omegaRegular 1).1
      rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular]
      exact Set.mem_iUnion.mpr ⟨⟨k, FullDemand k⟩, fullLeastTop hreal k,
        fullLeastTop_spec hreal k, le_rfl⟩
    exact hlt.le

/-- **Tightened upper bound on `R_clean` (`cleanRankSup ≤ S_E`):**
under a `NormalMeasure` anywhere, `cleanRankSup ≤ (iterCore ordinal_omegaRegular 1).1`. -/
theorem cleanRankSup_le_stageOne_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) :
    cleanRankSup ≤ (iterCore ordinal_omegaRegular 1).1 := by
  haveI : Uncountable Ordinal.{0} := ordinal_omegaRegular.uncountable
  obtain ⟨X, hX⟩ := JointPins.chart_everywhere (Λ := Ordinal.{0}) M
  refine Ordinal.iSup_le fun p => ?_
  have hcert : ∃ θ, CleanRows.Cert (JointPins.system Ordinal.{0}) p.1 θ :=
    ⟨X, JointPins.cert_of_rows hX p.2.1⟩
  obtain ⟨α, hα, hlt⟩ := JointPinsCoreLocation.clean_rank_first p.2.1 p.2.2.1 hcert
  have heq : Classical.choose p.2.2.2 = α :=
    hasRankRaw_unique (Classical.choose_spec p.2.2.2) hα
  rw [heq]
  exact hlt.le

/-- **Single-family criterion for `R_clean = S_E`:**
under a `NormalMeasure` anywhere, `cleanRankSup = S_E` iff every `fullLeastTop k` is bounded
by `cleanRankSup`. -/
theorem cleanRankSup_eq_stageOne_iff {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) :
    cleanRankSup = (iterCore ordinal_omegaRegular 1).1 ↔
      ∀ k : ℕ, fullLeastTop (fullDemand_realizable_of_normalMeasure M) k ≤ cleanRankSup := by
  have hsup := stageOne_eq_iSup_fullLeastTop (fullDemand_realizable_of_normalMeasure M)
  constructor
  · intro heq k
    rw [heq, hsup]
    exact Ordinal.le_iSup _ k
  · intro hbound
    apply le_antisymm (cleanRankSup_le_stageOne_of_normalMeasure M)
    rw [hsup]
    exact Ordinal.iSup_le hbound

/-- **Exact decomposition of `R_clean = C_E`:**
under a `NormalMeasure` anywhere, `cleanRankSup = C_E` iff stage 1 already reaches `C_E`
(`S_E = C_E`) AND `cleanRankSup` bounds every `fullLeastTop k`. -/
theorem cleanRankSup_eq_coreLimit_iff {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) :
    cleanRankSup = coreLimit ordinal_omegaRegular ↔
      ((iterCore ordinal_omegaRegular 1).1 = coreLimit ordinal_omegaRegular ∧
        ∀ k : ℕ, fullLeastTop (fullDemand_realizable_of_normalMeasure M) k ≤ cleanRankSup) := by
  have h1le : (iterCore ordinal_omegaRegular 1).1 ≤ coreLimit ordinal_omegaRegular :=
    iterCore_le_core ordinal_omegaRegular (coreLimit_isCore ordinal_omegaRegular) 1
  have hclean : cleanRankSup ≤ (iterCore ordinal_omegaRegular 1).1 :=
    cleanRankSup_le_stageOne_of_normalMeasure M
  constructor
  · intro heq
    have hstage : (iterCore ordinal_omegaRegular 1).1 = coreLimit ordinal_omegaRegular :=
      le_antisymm h1le (heq ▸ hclean)
    refine ⟨hstage, (cleanRankSup_eq_stageOne_iff M).mp (heq.trans hstage.symm)⟩
  · rintro ⟨hstage, hbound⟩
    exact ((cleanRankSup_eq_stageOne_iff M).mpr hbound).trans hstage

end FullDemandE

/-! ### Part 2: Image System `I` — Positive Stage `S_I^+`, `FullFactDemand k`, and `Fact` Barrier -/

section PositiveImageStage

local notation "Fct" => SubtleOmega.Fact

/-- A single positive `Fact`-requirement on `k` points: an index list and a step `l`. -/
abbrev FactReq (k : ℕ) := List (Fin k) × ℕ

/-- A finite positive `Fact`-demand on `k` points. -/
abbrev PosFactDemand (k : ℕ) := Finset (FactReq k)

/-- `v : Fin k → Ω` realizes the finite positive `Fact`-demand `D`. -/
def RealizesFact {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {k : ℕ}
    (D : PosFactDemand k) (v : Fin k → Ω) : Prop :=
  StrictMono v ∧ ∀ r ∈ D, Fct (r.1.map v) r.2

/-- `t` is the least top among all realizations of `D`. -/
def LeastTopFact {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {k : ℕ}
    (D : PosFactDemand (k + 1)) (t : Ω) : Prop :=
  (∃ v, RealizesFact D v ∧ v (Fin.last k) = t) ∧ ∀ v, RealizesFact D v → t ≤ v (Fin.last k)

theorem exists_leastTopFact {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {k : ℕ}
    {D : PosFactDemand (k + 1)} (h : ∃ v : Fin (k + 1) → Ω, RealizesFact D v) :
    ∃ t : Ω, LeastTopFact D t := by
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨t, ⟨v, hv, rfl⟩, min⟩ := (@wellFounded_lt Ω _ _).has_min
    {t : Ω | ∃ v, RealizesFact D v ∧ v (Fin.last k) = t} ⟨v₀ (Fin.last k), v₀, hv₀, rfl⟩
  exact ⟨v (Fin.last k), ⟨v, hv, rfl⟩, fun w hw => not_lt.mp (min _ ⟨w, hw, rfl⟩)⟩

theorem leastTopFact_unique {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {k : ℕ}
    {D : PosFactDemand (k + 1)} {t₁ t₂ : Ω}
    (h₁ : LeastTopFact D t₁) (h₂ : LeastTopFact D t₂) : t₁ = t₂ := by
  obtain ⟨v₁, hv₁, rfl⟩ := h₁.1
  obtain ⟨v₂, hv₂, rfl⟩ := h₂.1
  exact le_antisymm (h₁.2 v₂ hv₂) (h₂.2 v₁ hv₁)

/-- Positive stage-1 supremum `S_I^+` in `Ordinal.{0}`: the least strict upper bound of all
realizable finite positive `Fact`-demand least tops. -/
noncomputable def posStageOneI : Ordinal.{0} :=
  ⨆ (q : {p : (Σ k : ℕ, PosFactDemand (k + 1)) // ∃ t : Ordinal.{0}, LeastTopFact p.2 t}),
    Classical.choose q.2 + 1

theorem leastTopFact_lt_posStageOneI {k : ℕ} {D : PosFactDemand (k + 1)} {t : Ordinal.{0}}
    (ht : LeastTopFact D t) : t < posStageOneI := by
  let q : {p : (Σ k : ℕ, PosFactDemand (k + 1)) // ∃ t : Ordinal.{0}, LeastTopFact p.2 t} :=
    ⟨⟨k, D⟩, ⟨t, ht⟩⟩
  have heq : Classical.choose q.2 = t := leastTopFact_unique (Classical.choose_spec q.2) ht
  have hle : Classical.choose q.2 + 1 ≤ posStageOneI := Ordinal.le_iSup _ q
  rw [heq] at hle
  exact (lt_add_one t).trans_le hle

theorem lt_posStageOneI_iff {x : Ordinal.{0}} :
    x < posStageOneI ↔
      ∃ (k : ℕ) (D : PosFactDemand (k + 1)) (t : Ordinal.{0}), LeastTopFact D t ∧ x ≤ t := by
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := Ordinal.lt_iSup_iff.mp hx
    exact ⟨q.1.1, q.1.2, Classical.choose q.2, Classical.choose_spec q.2,
      Order.lt_add_one_iff.mp hq⟩
  · rintro ⟨k, D, t, ht, hxt⟩
    exact hxt.trans_lt (leastTopFact_lt_posStageOneI ht)

/-- The full positive `Fact`-demand on `k + 1` points: all strictly increasing index lists
in `Fin (k + 1)` with `0 < l < length`. -/
noncomputable def FullFactDemand (k : ℕ) : PosFactDemand (k + 1) := by
  classical
  exact (((Finset.univ : Finset (Finset (Fin (k + 1)))).image (fun s => s.sort (· ≤ ·))) ×ˢ
    Finset.range (k + 2)).filter (fun r => 0 < r.2 ∧ r.2 < r.1.length)

private theorem pairwise_lt_eq_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).mp (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | heq | hgt
      · rcases List.mem_cons.mp ((h a).mp (by simp)) with rfl | ha2
        · exact absurd hlt (lt_irrefl _)
        · exact absurd ((List.rel_of_pairwise_cons h₂ ha2).trans hlt) (lt_irrefl _)
      · exact heq
      · rcases List.mem_cons.mp ((h b).mpr (by simp)) with rfl | hb1
        · exact absurd hgt (lt_irrefl _)
        · exact absurd ((List.rel_of_pairwise_cons h₁ hb1).trans hgt) (lt_irrefl _)
    subst hab
    congr 1
    refine pairwise_lt_eq_of_mem_iff (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
      fun x => ?_
    have hax₁ : x ∈ l₁ → x ≠ a := fun hx hxa => (hxa ▸ List.rel_of_pairwise_cons h₁ hx).false
    have hax₂ : x ∈ l₂ → x ≠ a := fun hx hxa => (hxa ▸ List.rel_of_pairwise_cons h₂ hx).false
    constructor
    · intro hx
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx)) with rfl | hx2
      · exact absurd rfl (hax₁ hx)
      · exact hx2
    · intro hx
      rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx1
      · exact absurd rfl (hax₂ hx)
      · exact hx1

private theorem pairwise_lt_eq_sort {k : ℕ} {L : List (Fin (k + 1))}
    (hL : L.Pairwise (· < ·)) : L.toFinset.sort (· ≤ ·) = L :=
  pairwise_lt_eq_of_mem_iff (Finset.sortedLT_sort L.toFinset).pairwise hL (fun x => by
    simp [Finset.mem_sort, List.mem_toFinset])

theorem mem_fullFactDemand_iff {k : ℕ} {r : FactReq (k + 1)} :
    r ∈ FullFactDemand k ↔ r.1.Pairwise (· < ·) ∧ 0 < r.2 ∧ r.2 < r.1.length := by
  classical
  simp only [FullFactDemand, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨s, hs⟩, _⟩, hpos, hlen⟩
    rw [← hs]
    exact ⟨(Finset.sortedLT_sort s).pairwise, hpos, by simpa [hs] using hlen⟩
  · rintro ⟨hp, hpos, hlen⟩
    have hnodup : r.1.Nodup := hp.imp (fun h => ne_of_lt h)
    have hcard : r.1.length ≤ k + 1 := by
      simpa using hnodup.length_le_card
    exact ⟨⟨⟨r.1.toFinset, pairwise_lt_eq_sort hp⟩, by omega⟩, hpos, hlen⟩

/-- **Dominance of `FullFactDemand k`:** if `D : PosFactDemand (k + 1)` is realizable, then
every realization of `FullFactDemand k` realizes `D`. -/
theorem realizesFact_of_fullFactDemand {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {k : ℕ} {D : PosFactDemand (k + 1)}
    (hD : ∃ u : Fin (k + 1) → Ω, RealizesFact D u) {v : Fin (k + 1) → Ω}
    (hv : RealizesFact (FullFactDemand k) v) : RealizesFact D v := by
  obtain ⟨u, hu⟩ := hD
  refine ⟨hv.1, fun r hr => ?_⟩
  have hsh := SubtleOmega.fact_shape (hu.2 r hr)
  have hinc : r.1.Pairwise (· < ·) := by
    have hmap := List.pairwise_map.mp hsh.1
    exact hmap.imp fun h => hu.1.lt_iff_lt.mp h
  have hlen : r.2 < r.1.length := by simpa using hsh.2.2
  exact hv.2 r (mem_fullFactDemand_iff.mpr ⟨hinc, hsh.2.1, hlen⟩)

/-- Under a `NormalMeasure` on a `Type`-level well-order `Ω`, `FullFactDemand k` is
realizable in `Ordinal.{0}` for every `k`. -/
theorem fullFactDemand_realizable_of_normalMeasure {Ω : Type} [LinearOrder Ω] [WellFoundedLT Ω]
    (M : NormalMeasure Ω) (k : ℕ) :
    ∃ v : Fin (k + 1) → Ordinal.{0}, RealizesFact (FullFactDemand k) v := by
  classical
  let s : Fin (k + 1) → TriplesMeasureSeeds.IterUlt M := fun i => TriplesMeasureSeeds.seed (M := M) i.1
  let F : Finset (TriplesMeasureSeeds.IterUlt M) := Finset.univ.image s
  obtain ⟨g, gm, -, gf⟩ := ImageCore.seed_copy (M := M) F
  have hreg : ImageCore.Reg Ω := normalMeasure_omegaRegular M
  let v : Fin (k + 1) → Ordinal.{0} := fun i => ImageCore.pos (g (s i))
  refine ⟨v, fun i j hij => ?_, fun r hr => ?_⟩
  · apply ImageCore.pos_mono
    apply gm (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i))
      (s j) (Finset.mem_image_of_mem s (Finset.mem_univ j))
    exact TriplesMeasureSeeds.seed_strictMono M (Fin.lt_def.mp hij)
  · obtain ⟨hp, hpos, hlen⟩ := mem_fullFactDemand_iff.mp hr
    have hL : (r.1.map Fin.val).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hp.imp fun h => Fin.lt_def.mp h
    have hsf : Fct ((r.1.map Fin.val).map (TriplesMeasureSeeds.seed (M := M))) r.2 :=
      CompletionLos.seed_fact hL hpos (by simpa using hlen)
    have hsf' : Fct (r.1.map s) r.2 := by
      simpa [s, List.map_map, Function.comp_def] using hsf
    have hsub : ∀ y ∈ r.1.map s, y ∈ F := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem s (Finset.mem_univ i)
    have hgf : Fct ((r.1.map s).map g) r.2 := (gf (r.1.map s) r.2 hsub).mp hsf'
    have hpf := (ImageInvariance.fact_initial ImageCore.pos_mono ImageCore.pos_init
      (ImageCore.reg_nomax hreg) ((r.1.map s).map g) r.2).mp hgf
    rw [List.map_map, List.map_map] at hpf
    exact hpf

/-- Restriction of a realization of `FullFactDemand (k + 1)` to its first `k + 1` coordinates
realizes `FullFactDemand k`. -/
theorem realizesFact_fullFactDemand_castSucc {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {k : ℕ} {v : Fin (k + 2) → Ω} (hv : RealizesFact (FullFactDemand (k + 1)) v) :
    RealizesFact (FullFactDemand k) (fun i : Fin (k + 1) => v i.castSucc) := by
  refine ⟨fun i j hij => hv.1 (Fin.castSucc_lt_castSucc_iff.mpr hij), fun r hr => ?_⟩
  obtain ⟨hp, hpos, hlen⟩ := mem_fullFactDemand_iff.mp hr
  let r' : FactReq (k + 2) := (r.1.map Fin.castSucc, r.2)
  have hr' : r' ∈ FullFactDemand (k + 1) := by
    refine mem_fullFactDemand_iff.mpr ⟨?_, hpos, by simpa [r'] using hlen⟩
    rw [List.pairwise_map]
    exact hp.imp fun h => Fin.castSucc_lt_castSucc_iff.mpr h
  have hf := hv.2 r' hr'
  simpa [r', List.map_map, Function.comp_def] using hf

/-- Least top of `FullFactDemand k` in `Ordinal.{0}` given realizability. -/
noncomputable def fullFactTop
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ordinal.{0}, RealizesFact (FullFactDemand k) v)
    (k : ℕ) : Ordinal.{0} :=
  (exists_leastTopFact (hreal k)).choose

theorem fullFactTop_spec
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ordinal.{0}, RealizesFact (FullFactDemand k) v)
    (k : ℕ) : LeastTopFact (FullFactDemand k) (fullFactTop hreal k) :=
  (exists_leastTopFact (hreal k)).choose_spec

theorem leastTopFact_le_fullFactTop
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ordinal.{0}, RealizesFact (FullFactDemand k) v)
    {k : ℕ} {D : PosFactDemand (k + 1)} {t : Ordinal.{0}} (ht : LeastTopFact D t) :
    t ≤ fullFactTop hreal k := by
  obtain ⟨v, hv, hvt⟩ := (fullFactTop_spec hreal k).1
  have hD : ∃ u, RealizesFact D u := let ⟨u, hu, _⟩ := ht.1; ⟨u, hu⟩
  exact hvt ▸ ht.2 v (realizesFact_of_fullFactDemand hD hv)

theorem fullFactTop_lt_succ
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ordinal.{0}, RealizesFact (FullFactDemand k) v) (k : ℕ) :
    fullFactTop hreal k < fullFactTop hreal (k + 1) := by
  obtain ⟨v, hv, hvt⟩ := (fullFactTop_spec hreal (k + 1)).1
  have hv' := realizesFact_fullFactDemand_castSucc hv
  have hle : fullFactTop hreal k ≤ v (Fin.last k).castSucc :=
    (fullFactTop_spec hreal k).2 (fun i => v i.castSucc) hv'
  have hlt : v (Fin.last k).castSucc < v (Fin.last (k + 1)) :=
    hv.1 (Fin.castSucc_lt_last (Fin.last k))
  exact hle.trans_lt (hvt ▸ hlt)

theorem fullFactTop_strictMono
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ordinal.{0}, RealizesFact (FullFactDemand k) v) :
    StrictMono (fullFactTop hreal) :=
  strictMono_nat_of_lt_succ (fullFactTop_lt_succ hreal)

/-- **Single-family characterization of `S_I^+` in `Ordinal.{0}`:**
whenever `FullFactDemand k` is realizable for all `k` (in particular under a `NormalMeasure`),
`posStageOneI = ⨆ k, fullFactTop hreal k`. -/
theorem posStageOneI_eq_iSup_fullFactTop
    (hreal : ∀ k, ∃ v : Fin (k + 1) → Ordinal.{0}, RealizesFact (FullFactDemand k) v) :
    posStageOneI = ⨆ k : ℕ, fullFactTop hreal k := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨k, D, t, ht, hle⟩ := lt_posStageOneI_iff.mp hlt
    have h1 : t ≤ fullFactTop hreal k := leastTopFact_le_fullFactTop hreal ht
    have h2 : fullFactTop hreal k < fullFactTop hreal (k + 1) := fullFactTop_lt_succ hreal k
    have h3 : fullFactTop hreal (k + 1) ≤ ⨆ n : ℕ, fullFactTop hreal n :=
      Ordinal.le_iSup (fullFactTop hreal) (k + 1)
    exact (hle.trans h1 |>.trans_lt h2 |>.trans_le h3).false
  · exact Ordinal.iSup_le fun k => (leastTopFact_lt_posStageOneI (fullFactTop_spec hreal k)).le

/-- The supremum `R_all` of raw ranks of all ranked valid Qi patterns (completion included)
in `Ordinal.{0}`. -/
noncomputable def allRankSup : Ordinal.{0} :=
  ⨆ (p : {P : Pat // Valid P ∧ ∃ α : Ordinal.{0}, HasRankRaw P α}),
    Classical.choose p.2.2

/-- **Unconditional ZFC inequality `S_I^+ ≤ S_I`:**
the positive stage-1 supremum `posStageOneI` is at most the signed stage 1 `ImageCore.next 0`. -/
theorem posStageOneI_le_stageOneI :
    posStageOneI ≤ ImageCore.next (0 : Ordinal.{0}) := by
  classical
  have z : (Set.Iio (0 : Ordinal.{0})).Countable := by simp
  have cov : ImageCore.Covers (0 : Ordinal.{0}) (ImageCore.next (0 : Ordinal.{0})) :=
    (ImageCore.next_spec ImageCore.reg_ordinal z).2.1
  refine Ordinal.iSup_le fun q => ?_
  have ht : LeastTopFact q.1.2 (Classical.choose q.2) := Classical.choose_spec q.2
  obtain ⟨v, hv, hvt⟩ := ht.1
  let F : Finset Ordinal.{0} := Finset.univ.image v
  have sub (i : Fin (q.1.1 + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
  obtain ⟨h, ch, hlt⟩ := cov F
  have hv' : RealizesFact q.1.2 (h ∘ v) := by
    refine ⟨fun i j hij => ch.1 _ (sub i) _ (sub j) (hv.1 hij), fun r hr => ?_⟩
    have hf := hv.2 r hr
    have hsub : ∀ y ∈ r.1.map v, y ∈ F := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact sub i
    have hmap := (ch.2.2 (r.1.map v) r.2 hsub).mp hf
    rwa [List.map_map] at hmap
  have hle : Classical.choose q.2 ≤ h (v (Fin.last q.1.1)) := ht.2 (h ∘ v) hv'
  exact Order.add_one_le_of_lt (hle.trans_lt (hlt _ (sub (Fin.last q.1.1))))

/-- Every certified valid pattern in `imageSystem Ordinal.{0}` has a certificate strictly below
`posStageOneI` (`S_I^+`). -/
theorem cert_below_posStageOneI {P : Pat} (v : Valid P) {θ : ℕ → Ordinal.{0}}
    (c : Cert (imageSystem Ordinal.{0}).toSys P θ) :
    ∃ θ' : ℕ → Ordinal.{0}, Cert (imageSystem Ordinal.{0}).toSys P θ' ∧
      ∀ i ≤ P.length + 1, θ' i < posStageOneI := by
  classical
  let N : ℕ := P.length + 1
  let v₀ : Fin (N + 1) → Ordinal.{0} := fun i => θ i.1
  have hv₀_mono : StrictMono v₀ := fun i j hij =>
    c.mono i.1 j.1 (Fin.lt_def.mp hij) (Nat.le_of_lt_succ j.2)
  have row_lt : ∀ r ∈ P, ∀ x ∈ r.1, x < N + 1 := by
    intro r hr x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have := (v.rows k hk).entry_le hx
    omega
  let toReq (r : List ℕ × ℕ) (hr : r ∈ P) : FactReq (N + 1) :=
    (r.1.pmap (fun x (hx : x < N + 1) => (⟨x, hx⟩ : Fin (N + 1))) (fun x hx => row_lt r hr x hx), r.2)
  let D : PosFactDemand (N + 1) :=
    P.attach.toFinset.image (fun r => toReq r.1 r.2)
  have hv₀ : RealizesFact D v₀ := by
    refine ⟨hv₀_mono, fun req hreq => ?_⟩
    obtain ⟨⟨r, hr⟩, -, rfl⟩ := Finset.mem_image.mp hreq
    have hmap : (toReq r hr).1.map v₀ = r.1.map θ := by
      simp [toReq, v₀, List.map_pmap]
    rw [hmap]
    exact c.rows r hr
  obtain ⟨t, ht⟩ := exists_leastTopFact ⟨v₀, hv₀⟩
  obtain ⟨w, hw, hwt⟩ := ht.1
  have ht_lt : t < posStageOneI := leastTopFact_lt_posStageOneI ht
  let θ' : ℕ → Ordinal.{0} := fun i => if hi : i < N + 1 then w ⟨i, hi⟩ else t
  refine ⟨θ', ⟨?_, ?_⟩, ?_⟩
  · intro i j hij hj
    have hi : i < N + 1 := by omega
    have hj' : j < N + 1 := by omega
    simp only [θ', dif_pos hi, dif_pos hj']
    exact hw.1 (Fin.mk_lt_mk.mpr hij)
  · intro r hr
    have hmem : toReq r hr ∈ D :=
      Finset.mem_image.mpr ⟨⟨r, hr⟩, List.mem_toFinset.mpr (List.mem_attach P ⟨r, hr⟩), rfl⟩
    have hfact := hw.2 (toReq r hr) hmem
    have hmap : r.1.map θ' = (toReq r hr).1.map w := by
      apply List.ext_getElem
      · simp [toReq]
      · intro i hi₁ hi₂
        have hi : i < r.1.length := by simpa using hi₁
        simp only [toReq, List.getElem_map, List.getElem_pmap]
        dsimp only [θ']
        rw [dif_pos (row_lt r hr r.1[i] (List.getElem_mem hi))]
    change Fct (r.1.map θ') r.2
    rw [hmap]
    exact hfact
  · intro i hi
    have hi' : i < N + 1 := by omega
    simp only [θ', dif_pos hi']
    rcases (Fin.le_last (⟨i, hi'⟩ : Fin (N + 1))).eq_or_lt with heq | hlt
    · rw [heq, hwt]; exact ht_lt
    · exact (hw.1 hlt).trans (hwt ▸ ht_lt)

/-- Every pattern certified in `imageSystem Ordinal.{0}` has raw rank strictly below `S_I^+`. -/
theorem rank_lt_posStageOneI {P : Pat} (v : Valid P) {θ : ℕ → Ordinal.{0}}
    (c : Cert (imageSystem Ordinal.{0}).toSys P θ) :
    ∃ α : Ordinal.{0}, HasRankRaw P α ∧ α < posStageOneI := by
  obtain ⟨θ', c', hlt⟩ := cert_below_posStageOneI v c
  obtain ⟨α, hr⟩ := ranked_of_imageCert (imageSystem Ordinal.{0}) v c'
  exact ⟨α, hr,
    (ImageCore.hasRankRaw_le_top _ (imageSystem Ordinal.{0}).chainImage hr v c').trans_lt
      (hlt (P.length + 1) le_rfl)⟩

/-- **Tightened upper bound on `R_all` (`R_all ≤ S_I^+ ≤ S_I`):**
under a `NormalMeasure` on a `Type`-level well-order `Ω`, every valid pattern has rank `< S_I^+`,
hence `allRankSup ≤ posStageOneI`. -/
theorem allRankSup_le_posStageOneI_of_normalMeasure {Ω : Type} [LinearOrder Ω] [WellFoundedLT Ω]
    (M : NormalMeasure Ω) :
    allRankSup ≤ posStageOneI := by
  obtain ⟨_, _, _, _, hcert⟩ := ImageCore.ordinal_core.{0}
  refine Ordinal.iSup_le fun p => ?_
  obtain ⟨θ, cθ, -⟩ := hcert M p.1 p.2.1
  obtain ⟨α, hα, hlt⟩ := rank_lt_posStageOneI p.2.1 cθ
  have heq : Classical.choose p.2.2 = α :=
    hasRankRaw_unique (Classical.choose_spec p.2.2) hα
  rw [heq]
  exact hlt.le

/-- **Single-family criterion for `R_all = S_I^+`:**
under a `NormalMeasure`, `allRankSup = posStageOneI` iff `allRankSup` bounds every `fullFactTop k`. -/
theorem allRankSup_eq_posStageOneI_iff {Ω : Type} [LinearOrder Ω] [WellFoundedLT Ω]
    (M : NormalMeasure Ω) :
    allRankSup = posStageOneI ↔
      ∀ k : ℕ, fullFactTop (fullFactDemand_realizable_of_normalMeasure M) k ≤ allRankSup := by
  have hsup := posStageOneI_eq_iSup_fullFactTop (fullFactDemand_realizable_of_normalMeasure M)
  constructor
  · intro heq k
    rw [heq, hsup]
    exact Ordinal.le_iSup _ k
  · intro hbound
    apply le_antisymm (allRankSup_le_posStageOneI_of_normalMeasure M)
    rw [hsup]
    exact Ordinal.iSup_le hbound

/-- **Unconditional ZFC `Fact` horizontal barrier at `S_I^+`:**
for any `Fact zs l` in `Ordinal.{0}`, if `zs[i]? = some a`, `zs[i + l]? = some b`, and
`i + l + 1 < zs.length` (so `b` is strictly below the top of `zs`, hence in `zs.dropLast`),
then `a < posStageOneI ↔ b < posStageOneI`. -/
theorem fact_horizontal_barrier_posStageOneI {zs : List Ordinal.{0}} {l i : ℕ}
    {a b : Ordinal.{0}} (hf : Fct zs l)
    (ha : zs[i]? = some a) (hb : zs[i + l]? = some b) (hdrop : i + l + 1 < zs.length) :
    a < posStageOneI ↔ b < posStageOneI := by
  classical
  have hsh := SubtleOmega.fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hdrop
  obtain ⟨top, htop⟩ : ∃ top, zs.getLast? = some top := by
    exact ⟨zs.getLast hne, List.getLast?_eq_some_getLast hne⟩
  have hab : a < b := by
    have hi : i < zs.length := by omega
    have hil : i + l < zs.length := by omega
    have hlt : i < i + l := Nat.lt_add_of_pos_right hsh.2.1
    have hp := List.pairwise_iff_getElem.mp hsh.1 i (i + l) hi hil hlt
    have ha' : zs[i] = a := Option.some.inj (by rwa [← List.getElem?_eq_getElem hi])
    have hb' : zs[i + l] = b := Option.some.inj (by rwa [← List.getElem?_eq_getElem hil])
    rwa [ha', hb'] at hp
  constructor
  · intro ha_lt
    by_contra hb_ge
    have hS_le_b : posStageOneI ≤ b := not_lt.mp hb_ge
    obtain ⟨k, D, t, ht, hat⟩ := lt_posStageOneI_iff.mp ha_lt
    have ht_lt_b : t < b := (leastTopFact_lt_posStageOneI ht).trans_le hS_le_b
    have hb_lt_top : b < top := by
      have hil : i + l < zs.length := by omega
      have hlast : zs.length - 1 < zs.length := by omega
      have hlt : i + l < zs.length - 1 := by omega
      have hp := List.pairwise_iff_getElem.mp hsh.1 (i + l) (zs.length - 1) hil hlast hlt
      have hb' : zs[i + l] = b := Option.some.inj (by rwa [← List.getElem?_eq_getElem hil])
      have htop' : zs[zs.length - 1] = top := by
        have := List.getLast_eq_getElem hne
        rw [List.getLast?_eq_some_getLast hne] at htop
        rw [← this]
        exact Option.some.inj htop
      rwa [hb', htop'] at hp
    obtain ⟨v, hv, hvt⟩ := ht.1
    let F : Finset Ordinal.{0} := insert b (Finset.univ.image v)
    have sub_v (j : Fin (k + 1)) : v j ∈ F :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ j))
    have mem_b : b ∈ F := Finset.mem_insert_self b _
    have hlow : ∀ y ∈ F, y < top := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hb_lt_top
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy'
        have hvj : v j ≤ t := by
          rw [← hvt]
          exact hv.1.monotone (Fin.le_last j)
        exact hvj.trans_lt (ht_lt_b.trans hb_lt_top)
    obtain ⟨h, hmono, -, hpin, hkeep⟩ := (SubtleOmega.fact_unfold htop hf).1.2.1 F hlow
    have ha_drop : zs.dropLast[i]? = some a := by
      have hi_drop : i < zs.dropLast.length := by simp; omega
      rw [List.getElem?_eq_getElem hi_drop, List.getElem_dropLast]
      rw [← List.getElem?_eq_getElem (by omega : i < zs.length), ha]
    have hb_drop : zs.dropLast[i + l]? = some b := by
      have hil_drop : i + l < zs.dropLast.length := by simp; omega
      rw [List.getElem?_eq_getElem hil_drop, List.getElem_dropLast]
      rw [← List.getElem?_eq_getElem (by omega : i + l < zs.length), hb]
    have hhb : h b = a := hpin i a b ha_drop hb_drop mem_b
    have hv' : RealizesFact D (h ∘ v) := by
      refine ⟨fun j₁ j₂ hj => hmono _ (sub_v j₁) _ (sub_v j₂) (hv.1 hj), fun r hr => ?_⟩
      have hfr := hv.2 r hr
      have hinF : ∀ y ∈ r.1.map v, y ∈ F := by
        intro y hy
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
        exact sub_v j
      have hbelow := SubtleOmega.below_map hlow hkeep (r.1.map v) r.2 hfr hinF
      rwa [List.map_map] at hbelow
    have hle : t ≤ h (v (Fin.last k)) := ht.2 (h ∘ v) hv'
    have hlt_a : h (v (Fin.last k)) < a := by
      rw [← hhb]
      exact hmono _ (sub_v (Fin.last k)) _ mem_b (hvt ▸ ht_lt_b)
    exact (hle.trans_lt (hlt_a.trans_le hat)).false
  · intro hb_lt
    exact hab.trans hb_lt

end PositiveImageStage

/-! ### Part 3: `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator in
/-- Kernel-verified `R1Calculator` checks at `ω`, `ω^2`, `ω^ω`, and `ω^(ω + 1)` below `ε₀`. -/
theorem r1check_below_eps0 :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaSq := ONote.oadd oTwo 1 0
    let oOmegaOmega := ONote.oadd oOmega 1 0
    let oOmegaPlusOne := ONote.oadd oOne 1 oOne
    let oOmegaOmegaPlusOne := ONote.oadd oOmegaPlusOne 1 0
    endpoint oOmega = oOmegaPlusOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    endpoint oOmegaOmega = .oadd oOmega 1 oOmegaPlusOne ∧
    endpoint oOmegaOmegaPlusOne = .oadd oOmegaPlusOne 1 (.oadd oOne 1 oTwo) ∧
    intervalCheck ⟨oOmegaOmega, by decide⟩ ⟨.oadd oOmega 1 oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaOmegaPlusOne, by decide⟩
      ⟨.oadd oOmegaPlusOne 1 (.oadd oOne 1 oTwo), by decide⟩ = true ∧
    intervalCheck ⟨oOmegaOmegaPlusOne, by decide⟩
      ⟨.oadd oOmegaPlusOne 1 (.oadd oOne 1 (.oadd 0 3 0)), by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsFullDemandReduction

#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.realizes_of_fullDemand
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.fullDemand_realizable_of_normalMeasure
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.fullLeastTop_strictMono
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.stageOne_eq_iSup_fullLeastTop
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.cleanRankSup_le_stageOne_of_normalMeasure
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.cleanRankSup_eq_stageOne_iff
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.cleanRankSup_eq_coreLimit_iff
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.realizesFact_of_fullFactDemand
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.fullFactDemand_realizable_of_normalMeasure
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.fullFactTop_strictMono
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.posStageOneI_eq_iSup_fullFactTop
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.posStageOneI_le_stageOneI
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.cert_below_posStageOneI
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.rank_lt_posStageOneI
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.allRankSup_le_posStageOneI_of_normalMeasure
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.allRankSup_eq_posStageOneI_iff
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.fact_horizontal_barrier_posStageOneI
#print axioms LogicUnity.CrossRepo.JointPinsFullDemandReduction.r1check_below_eps0

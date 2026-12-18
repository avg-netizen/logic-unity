import LogicUnity.CrossRepo.JointPinsCoreLocation

/-! Stage-one closure, `Min1E`/`HardWallE` stage structure, and `S_clean ≤ S_top ≤ C_E` coupling
for the joint-pin relation `E` (active target `JOINTPINS` Question 1 in `ROADMAP.md`).

Main results (all in ZFC unless `NormalMeasure` is explicitly assumed):
1. **Reachability and hard-wall horizon:** Every non-core point `a` has a greatest reachable point
   `H = lh_E(a)` which is a hard wall (`not_core_iff_exists_lh`).
2. **Stage-by-stage `iterCore` structure and Question (1) equivalence:**
   - Every stage `(iterCore hreg n).1` and `coreLimit hreg` satisfies `Min1E`
     (`iterCore_min1E`, `coreLimit_min1E`).
   - `(iterCore hreg (n + 1)).1 = (iterCore hreg n).1 ↔ Core (iterCore hreg n).1`
     (`iterCore_stabilizes_iff_core`), and the sequence `iterCore` either hits `C_E` at a finite
     stage and stabilizes or is strictly increasing (`iterCore_strictMono_or_hits_core`).
   - Whenever `¬ Core (iterCore hreg n).1`, the horizon `H_n = lh_E(iterCore n)` satisfies
     `(iterCore hreg n).1 ≤ H_n < (iterCore hreg (n + 1)).1` (`lh_iterCore_lt_next`).
   - Six-way equivalence `stage_one_tfae` characterizing Question (1) (`S_top = C_E`).
3. **Exact `certDemand` and stage-one bound on clean Qi ranks (coupling Questions 1 and 2):**
   - Each valid Qi pattern `P` is encoded by an unparameterized finite positive demand
     `certDemand P : PosDemand (P.length + 2)` (`realizes_certDemand_iff_cert`).
   - Consequently every certified valid clean Qi pattern has raw rank strictly below stage 1
     `S_top = (iterCore ordinal_omegaRegular 1).1` (`hasRankRaw_lt_stage_one`,
     `clean_rank_lt_stage_one_of_normalMeasure`).
   - Hence `S_clean ≤ S_top ≤ C_E`: if `S_clean = C_E` then closure stops at stage 1 (`S_top = C_E`);
     contrapositively, if `S_top < C_E` then `S_clean < C_E`.
4. **Uniqueness of `C_E` and club structure of `Core` in `ω₁` (ZFC):**
   - `C_E` is the unique point that is both `Core` and `Min1E` (`core_and_min1E_iff_eq_coreLimit`).
   - `Core` is closed under nonempty suprema (`core_of_isLUB`) and unbounded below `ω₁`
     (`exists_core_above_countable`, `core_unbounded_lt_omega1`), hence a club in `ω₁` in ZFC. -/

namespace LogicUnity.CrossRepo.JointPinsStageOneClosure

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ReflectionCertificates.CleanRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawAffineTransient
open LogicUnity.Lanes.AstraA8
open Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ### 1. Reachability, `Min1E`, `HardWallE`, and the horizon `lh_E` -/

section ReachHorizon
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- No strictly smaller point reaches `a`. -/
def Min1E (a : Ω) : Prop := ∀ x < a, ¬ Reach x a

/-- `a` reaches no strictly larger point. -/
def HardWallE (a : Ω) : Prop := ∀ y, a < y → ¬ Reach a y

theorem reach_refl (a : Ω) : Reach a a :=
  unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => le_rfl⟩, fun _ low =>
    ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl,
      fun _ _ ha => absurd (low _ ha) (lt_irrefl _),
      fun p hp => low p hp, fun _ _ _ h _ => h⟩⟩

theorem reach_le {a b : Ω} (h : Reach a b) : a ≤ b :=
  h.shape.le 0 le_rfl

theorem reach_trans {a b c : Ω} (hab : Reach a b) (hbc : Reach b c) : Reach a c :=
  (hab.lift hbc).congr (fun _ _ => rfl) fun i hi => by
    obtain rfl : i = 0 := by omega
    simp

/-- Right limit closure of `Reach`: if `c` is a limit point (`∀ x < c, ∃ b, x < b ∧ b < c`)
above `a` and `a` reaches every `b ∈ [a, c)`, then `a` reaches `c`. -/
theorem reach_right_limit {a c : Ω} (ac : a ≤ c) (hlim : ∀ x < c, ∃ b, x < b ∧ b < c)
    (h : ∀ b, a ≤ b → b < c → Reach a b) : Reach a c := by
  classical
  rcases ac.eq_or_lt with rfl | ac_lt
  · exact reach_refl a
  · refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => ac_lt.le⟩, fun F low => ?_⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp, by simp, by simp, fun _ _ _ h' _ => h'⟩
    · let m := max a (F.max' hne)
      have mc : m < c := max_lt ac_lt (low _ (Finset.max'_mem F hne))
      obtain ⟨b, mb, bc⟩ := hlim m mc
      have ab : a ≤ b := (le_max_left a _).trans mb.le
      have lowb : ∀ p ∈ F, p < b := fun p hp =>
        ((Finset.le_max' F p hp).trans (le_max_right a _)).trans_lt mb
      obtain ⟨g, rg⟩ := (h b ab bc).respond F lowb
      exact ⟨g, rg.mono, rg.fix,
        fun _ _ hcF => absurd (low _ hcF) (lt_irrefl _), rg.bound, rg.keep⟩

/-- Every non-core point `a` has a greatest reachable point `H` (its horizon `lh_E(a)`), which
is a hard wall `HardWallE H` with `a ≤ H`. Conversely, having a greatest reachable point implies
`¬ Core a` whenever `Ω` has no maximum element. -/
theorem not_core_iff_exists_lh [NoMaxOrder Ω] {a : Ω} :
    ¬ Core a ↔ ∃ H : Ω, IsGreatest {z : Ω | Reach a z} H ∧ HardWallE H ∧ a ≤ H := by
  constructor
  · intro hnc
    unfold Core at hnc
    push Not at hnc
    obtain ⟨c₀, ⟨ac₀, hnr₀⟩, hmin⟩ :=
      wellFounded_lt.has_min {c : Ω | a < c ∧ ¬ Reach a c} hnc
    have hnotlim : ¬ ∀ x < c₀, ∃ b, x < b ∧ b < c₀ := by
      intro hlim
      apply hnr₀
      refine reach_right_limit ac₀.le hlim fun b ab bc₀ => ?_
      rcases ab.eq_or_lt with rfl | ab_lt
      · exact reach_refl a
      · by_contra hnb
        exact hmin b ⟨ab_lt, hnb⟩ bc₀
    push Not at hnotlim
    obtain ⟨H, Hc₀, hmaxH⟩ := hnotlim
    have aH : a ≤ H := by
      by_contra! Ha
      exact (not_lt_of_ge (hmaxH a Ha)) ac₀
    have raH : Reach a H := by
      rcases aH.eq_or_lt with rfl | aH_lt
      · exact reach_refl a
      · by_contra hnrH
        exact hmin H ⟨aH_lt, hnrH⟩ Hc₀
    refine ⟨H, ⟨raH, fun z hz => ?_⟩, ?_, aH⟩
    · by_contra! Hz
      exact hnr₀ (Reach.lower hz ac₀.le (hmaxH z Hz))
    · intro y Hy hHy
      exact hnr₀ (Reach.lower (reach_trans raH hHy) ac₀.le (hmaxH y Hy))
  · rintro ⟨H, hH, -, -⟩ hcore
    obtain ⟨c, Hc⟩ := exists_gt H
    have ac : a < c := (reach_le hH.1).trans_lt Hc
    exact (not_lt_of_ge (hH.2 (hcore c ac))) Hc

end ReachHorizon

/-! ### 2. Stage-by-stage `iterCore` structure and Question (1) equivalence -/

section StageOne
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem botElem_min1E (hreg : OmegaRegular Ω) : Min1E (botElem hreg) :=
  fun x hx => absurd hx (not_lt_of_ge (botElem_le hreg x))

/-- One-step `stepCore` preserves `Min1E`. -/
theorem stepCore_min1E (hreg : OmegaRegular Ω) {a : Ω} (ha : (Set.Iio a).Countable)
    (hmin : Min1E a) : Min1E (stepCore hreg a ha).1 := by
  classical
  haveI : Uncountable Ω := hreg.uncountable
  intro x hx hreach
  by_cases xa : x < a
  · exact hmin x xa (hreach.lower xa.le (le_stepCore hreg a ha))
  · push Not at xa
    have hxmem : x ∈ stepCoreSet a := by
      have hIio := Iio_leastStrictBound_eq hreg (stepCoreSet_countable ha)
        (fun h1 h2 => stepCoreSet_downward h1 h2)
      rwa [← hIio]
    rcases hxmem with hxa | hq
    · exact absurd hxa (not_lt_of_ge xa)
    · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, xt⟩ := hq
      have tb : t < (stepCore hreg a ha).1 :=
        leastStrictBound_gt hreg (stepCoreSet_countable ha) t
          (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q⟩, t, ht, le_rfl⟩))
      obtain ⟨v, hv, hvt⟩ := ht.1
      let F : Finset Ω := Finset.univ.image v
      have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
      have low : ∀ p ∈ F, p < (stepCore hreg a ha).1 := by
        intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        have vile : v i ≤ t := by
          rw [← hvt]
          rcases (Fin.le_last i).eq_or_lt with rfl | ilt
          · exact le_rfl
          · exact (hv.1.1 ilt).le
        exact vile.trans_lt tb
      obtain ⟨h, rh⟩ := hreach.respond F low
      have hv' : RealizesParam q (h ∘ v) := by
        refine ⟨hv.1.map sub rh.mono rh.keep, fun i p hp => ?_⟩
        have eq := hv.2 i p hp
        change h (v i) = p.1
        rw [eq]
        exact rh.fix p.1 (eq ▸ sub i) (p.2.trans_le xa)
      have hle : t ≤ h (v (Fin.last k)) := ht.2 (h ∘ v) hv'
      have hlt : h (v (Fin.last k)) < x := rh.bound _ (sub (Fin.last k))
      exact (not_lt_of_ge (xt.trans hle)) hlt

/-- Every finite stage of `iterCore` satisfies `Min1E`. -/
theorem iterCore_min1E (hreg : OmegaRegular Ω) : ∀ n : ℕ, Min1E (iterCore hreg n).1
  | 0 => botElem_min1E hreg
  | n + 1 => stepCore_min1E hreg (iterCore hreg n).2 (iterCore_min1E hreg n)

/-- The least core point `C_E = coreLimit hreg` satisfies `Min1E`. -/
theorem coreLimit_min1E (hreg : OmegaRegular Ω) : Min1E (coreLimit hreg) := by
  intro x hx hreach
  have hx' : x ∈ ⋃ n : ℕ, Set.Iio (iterCore hreg n).1 := by
    rw [← Iio_coreLimit_eq hreg]; exact hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx'
  exact iterCore_min1E hreg n x hn
    (hreach.lower hn.le (iterCore_le_core hreg (coreLimit_isCore hreg) n))

/-- `iterCore` stabilizes at stage `n` iff stage `n` is already a `Core` point. -/
theorem iterCore_stabilizes_iff_core (hreg : OmegaRegular Ω) (n : ℕ) :
    (iterCore hreg (n + 1)).1 = (iterCore hreg n).1 ↔ Core (iterCore hreg n).1 := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  haveI : Uncountable Ω := hreg.uncountable
  constructor
  · intro heq
    rw [core_iff_param_demands]
    intro k q t ht
    rw [← heq]
    exact leastStrictBound_gt hreg (stepCoreSet_countable (iterCore hreg n).2) t
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q⟩, t, ht, le_rfl⟩))
  · intro hc
    exact le_antisymm
      (stepCore_le_core hreg (iterCore hreg n).2 le_rfl hc)
      (le_stepCore hreg (iterCore hreg n).1 (iterCore hreg n).2)

/-- Stage `n` reaches `C_E` iff stage `n` is a `Core` point. -/
theorem iterCore_eq_coreLimit_iff_core (hreg : OmegaRegular Ω) (n : ℕ) :
    (iterCore hreg n).1 = coreLimit hreg ↔ Core (iterCore hreg n).1 :=
  ⟨fun h => h ▸ coreLimit_isCore hreg,
   fun hc => le_antisymm (iterCore_le_core hreg (coreLimit_isCore hreg) n)
     (coreLimit_least hreg hc)⟩

/-- Dichotomy for the `ω`-stage closure: either `iterCore` hits `C_E` at some finite stage `N`
and stays constant thereafter, or `iterCore` is strictly increasing through all finite stages. -/
theorem iterCore_strictMono_or_hits_core (hreg : OmegaRegular Ω) :
    (∃ N : ℕ, (iterCore hreg N).1 = coreLimit hreg ∧
      ∀ m ≥ N, (iterCore hreg m).1 = coreLimit hreg) ∨
    StrictMono (fun n => (iterCore hreg n).1) := by
  by_cases hex : ∃ N : ℕ, Core (iterCore hreg N).1
  · obtain ⟨N, hN⟩ := hex
    have hNeq : (iterCore hreg N).1 = coreLimit hreg :=
      (iterCore_eq_coreLimit_iff_core hreg N).mpr hN
    refine Or.inl ⟨N, hNeq, fun m hm => le_antisymm
      (iterCore_le_core hreg (coreLimit_isCore hreg) m)
      (hNeq ▸ iterCore_mono hreg hm)⟩
  · push Not at hex
    refine Or.inr (strictMono_nat_of_lt_succ fun n => ?_)
    have hle := le_stepCore hreg (iterCore hreg n).1 (iterCore hreg n).2
    refine lt_of_le_of_ne hle fun heq => hex n ?_
    exact (iterCore_stabilizes_iff_core hreg n).mp heq.symm

/-- Whenever stage `n` is not yet a `Core` point, its greatest reachable point `H_n = lh_E(a_n)`
is a hard wall strictly trapped between stage `n` and stage `n + 1`: `a_n ≤ H_n < a_{n+1}`. -/
theorem lh_iterCore_lt_next (hreg : OmegaRegular Ω) (n : ℕ)
    (hnc : ¬ Core (iterCore hreg n).1) :
    ∃ H : Ω, IsGreatest {z : Ω | Reach (iterCore hreg n).1 z} H ∧
      HardWallE H ∧ (iterCore hreg n).1 ≤ H ∧ H < (iterCore hreg (n + 1)).1 := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨H, hH, hwall, hle⟩ := not_core_iff_exists_lh.mp hnc
  have hlt_stage : (iterCore hreg n).1 < (iterCore hreg (n + 1)).1 :=
    lt_of_le_of_ne (le_stepCore hreg (iterCore hreg n).1 (iterCore hreg n).2)
      fun heq => hnc ((iterCore_stabilizes_iff_core hreg n).mp heq.symm)
  have hH_lt : H < (iterCore hreg (n + 1)).1 := by
    by_contra! hge
    exact iterCore_min1E hreg (n + 1) _ hlt_stage
      (Reach.lower hH.1 hlt_stage.le hge)
  exact ⟨H, hH, hwall, hle, hH_lt⟩

/-- **Question (1) equivalence (`S_top = C_E`)**: six equivalent characterizations of whether the
parameterized least-top closure stops at stage 1. -/
theorem stage_one_tfae (hreg : OmegaRegular Ω) :
    List.TFAE [
      (iterCore hreg 1).1 = coreLimit hreg,
      Core (iterCore hreg 1).1,
      (iterCore hreg 2).1 = (iterCore hreg 1).1,
      (∀ (k : ℕ) (q : ParamDemand (iterCore hreg 1).1 (k + 1)) (t : Ω),
        LeastTopParam q t → t < (iterCore hreg 1).1),
      (∀ (k : ℕ) (q : ParamDemand (iterCore hreg 1).1 (k + 1)) (t : Ω),
        LeastTopParam q t → ∃ (m : ℕ) (D : PosDemand (m + 1)) (t' : Ω), LeastTop D t' ∧ t ≤ t'),
      (¬ ∃ H : Ω, IsGreatest {z : Ω | Reach (iterCore hreg 1).1 z} H ∧
        HardWallE H ∧ (iterCore hreg 1).1 ≤ H)
    ] := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have h12 : (iterCore hreg 1).1 = coreLimit hreg ↔ Core (iterCore hreg 1).1 :=
    iterCore_eq_coreLimit_iff_core hreg 1
  have h23 : Core (iterCore hreg 1).1 ↔ (iterCore hreg 2).1 = (iterCore hreg 1).1 :=
    (iterCore_stabilizes_iff_core hreg 1).symm
  have h24 : Core (iterCore hreg 1).1 ↔
      ∀ k (q : ParamDemand (iterCore hreg 1).1 (k + 1)) t,
        LeastTopParam q t → t < (iterCore hreg 1).1 :=
    core_iff_param_demands
  have h45 : (∀ k (q : ParamDemand (iterCore hreg 1).1 (k + 1)) t,
        LeastTopParam q t → t < (iterCore hreg 1).1) ↔
      (∀ (k : ℕ) (q : ParamDemand (iterCore hreg 1).1 (k + 1)) (t : Ω),
        LeastTopParam q t → ∃ (m : ℕ) (D : PosDemand (m + 1)) (t' : Ω), LeastTop D t' ∧ t ≤ t') := by
    constructor <;> intro h k q t ht
    · have hmem : t ∈ Set.Iio (iterCore hreg 1).1 := h k q t ht
      rw [Iio_iterCore_one_eq_leastTops hreg] at hmem
      simpa only [Set.mem_iUnion, Set.mem_setOf_eq, Sigma.exists] using hmem
    · have hmem : t ∈ ⋃ (p : Σ m : ℕ, PosDemand (m + 1)),
          {x : Ω | ∃ t', LeastTop p.2 t' ∧ x ≤ t'} := by
        simpa only [Set.mem_iUnion, Set.mem_setOf_eq, Sigma.exists] using h k q t ht
      rwa [← Iio_iterCore_one_eq_leastTops hreg] at hmem
  have h26 : Core (iterCore hreg 1).1 ↔
      ¬ ∃ H : Ω, IsGreatest {z : Ω | Reach (iterCore hreg 1).1 z} H ∧
        HardWallE H ∧ (iterCore hreg 1).1 ≤ H := by
    rw [← not_core_iff_exists_lh, not_not]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_have 4 ↔ 5 := h45
  tfae_have 2 ↔ 6 := h26
  tfae_finish

end StageOne

/-! ### 3. Exact `certDemand` and stage-one bound on clean Qi ranks (Questions 1 & 2) -/

section CleanStageOne
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Pad a finite vector `Fin (k + 1) → Ω` to `ℕ → Ω`. -/
def padFin {k : ℕ} (w : Fin (k + 1) → Ω) (i : ℕ) : Ω :=
  if hi : i < k + 1 then w ⟨i, hi⟩ else w ⟨0, Nat.zero_lt_succ k⟩

/-- Main-row positive `E`-constraint for a Qi row `r` with `3 ≤ hd r`. -/
def rowReqMain (N : ℕ) (r : Row × ℕ) : Option (RowReq N) :=
  if h : 3 ≤ hd r ∧ 0 < r.2 ∧ r.2 < r.1.length ∧ r.1.length - r.2 - 1 < N ∧
      ∀ x ∈ r.1, x < N then
    let m : Fin N := ⟨r.1.length - r.2 - 1, h.2.2.2.1⟩
    let φ : Fin (m.1 + 1) → Fin N := fun i =>
      ⟨r.1[i.1]'(by have := i.2; dsimp [m] at this; omega), h.2.2.2.2 _ (List.getElem_mem _)⟩
    let ψ : Fin (m.1 + 1) → Fin N := fun i =>
      ⟨r.1[i.1 + r.2]'(by have := i.2; dsimp [m] at this; omega), h.2.2.2.2 _ (List.getElem_mem _)⟩
    some ⟨m, (φ, ψ)⟩
  else none

/-- Pointer-triple positive `E`-constraint for a Qi limit row `([0, 1, 2, p, i, j], 3)`. -/
def rowReqPtr (N : ℕ) (r : Row × ℕ) : Option (RowReq N) :=
  match r with
  | ([0, 1, 2, p, i, j], 3) =>
    if h : 1 < N ∧ p < N ∧ i < N ∧ j < N then
      let m : Fin N := ⟨1, h.1⟩
      let φ : Fin 2 → Fin N := fun t => if t.1 = 0 then ⟨p, h.2.1⟩ else ⟨i, h.2.2.1⟩
      let ψ : Fin 2 → Fin N := fun t => if t.1 = 0 then ⟨i, h.2.2.1⟩ else ⟨j, h.2.2.2⟩
      some ⟨m, (φ, ψ)⟩
    else none
  | _ => none

/-- The unparameterized finite positive `E`-demand encoding `Cert (system Ω) P`. -/
noncomputable def certDemand (P : Pat) : PosDemand (P.length + 2) := by
  classical
  exact (P.filterMap (rowReqMain (P.length + 2))).toFinset ∪
    (P.filterMap (rowReqPtr (P.length + 2))).toFinset

/-- Forward encoding: any `JointPins` certificate of `P` realizes `certDemand P`. -/
theorem realizes_certDemand_of_cert {P : Pat} {θ : ℕ → Ω}
    (c : Cert (system Ω) P θ) :
    Realizes (certDemand P) (fun i : Fin (P.length + 2) => θ i.1) := by
  classical
  refine ⟨fun i j ij => c.mono i.1 j.1 ij (Nat.le_of_lt_succ j.2), fun req hreq => ?_⟩
  simp only [certDemand, Finset.mem_union, List.mem_toFinset, List.mem_filterMap] at hreq
  rcases hreq with ⟨r, hrP, hmain⟩ | ⟨r, hrP, hptr⟩
  · unfold rowReqMain at hmain
    split_ifs at hmain with h
    cases Option.some.inj hmain
    obtain ⟨l0, n, w, heq, hE⟩ := (c.rows r hrP).1 h.1
    have hlen : r.1.length = n + r.2 + 1 := by
      have := congrArg List.length heq
      simpa using this
    have hnm : n = r.1.length - r.2 - 1 := by omega
    have hw (t : ℕ) (ht : t < r.1.length) : w t = θ r.1[t] := by
      have ht' : t < (List.range (n + r.2 + 1)).length := by rw [List.length_range]; omega
      have := congrArg (fun l => l[t]?) heq
      rw [List.getElem?_map, List.getElem?_eq_getElem ht,
        List.getElem?_map, List.getElem?_range (by omega)] at this
      exact (Option.some.inj this).symm
    subst hnm
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi)]
      exact hw i (by omega)
    · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi)]
      exact hw (i + r.2) (by omega)
  · unfold rowReqPtr at hptr
    split at hptr
    · rename_i _ p i j
      split_ifs at hptr with h
      cases Option.some.inj hptr
      obtain ⟨_, n, w, heq, hE⟩ := (c.rows ([0, 1, 2, p, i, j], 3) hrP).2 p i j rfl
      have hlen : 3 = n + 1 + 1 := by
        have := congrArg List.length heq
        simpa using this
      have hn1 : n = 1 := by omega
      subst hn1
      have hw0 : w 0 = θ p := by
        have := congrArg (fun l => l[0]?) heq
        simpa using this.symm
      have hw1 : w 1 = θ i := by
        have := congrArg (fun l => l[1]?) heq
        simpa using this.symm
      have hw2 : w 2 = θ j := by
        have := congrArg (fun l => l[2]?) heq
        simpa using this.symm
      refine hE.congr (fun t ht => ?_) (fun t ht => ?_)
      · rcases Nat.eq_zero_or_pos t with rfl | tpos
        · simp [padIdx, hw0]
        · obtain rfl : t = 1 := by omega
          simp [padIdx, hw1]
      · rcases Nat.eq_zero_or_pos t with rfl | tpos
        · simp [padIdx, hw1]
        · obtain rfl : t = 1 := by omega
          simp [padIdx, hw2]
    · cases hptr

/-- Backward decoding: for any valid Qi pattern `P`, every realization `w` of `certDemand P`
yields a `JointPins` certificate `Cert (system Ω) P (padFin w)`. -/
theorem cert_of_realizes_certDemand {P : Pat} (v : Valid P) {w : Fin (P.length + 2) → Ω}
    (hw : Realizes (certDemand P) w) :
    Cert (system Ω) P (padFin w) := by
  classical
  refine ⟨fun i j ij hj => ?_, fun r hrP => ?_⟩
  · have hi : i < P.length + 2 := by omega
    have hj' : j < P.length + 2 := by omega
    simp only [padFin, dif_pos hi, dif_pos hj']
    exact hw.1 (show (⟨i, hi⟩ : Fin (P.length + 2)) < ⟨j, hj'⟩ from ij)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hrP
    have row := v.rows k hk
    have ent_lt : ∀ x ∈ P[k].1, x < P.length + 2 := fun x hx => by
      have := row.entry_le hx; omega
    constructor
    · intro h3
      have hpos : 0 < P[k].2 := row.step_pos
      have hfit : P[k].2 < P[k].1.length := by have := row.step_fits; omega
      have hlen_le : P[k].1.length ≤ P.length + 2 := by
        let g : Fin P[k].1.length → Fin (P.length + 2) :=
          fun i => ⟨P[k].1[i.1], ent_lt _ (List.getElem_mem _)⟩
        have ginj : Function.Injective g := by
          intro a b hab
          have heq : P[k].1[a.1] = P[k].1[b.1] := congrArg Fin.val hab
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact (List.pairwise_iff_getElem.mp row.increasing a.1 b.1 a.2 b.2 hlt).ne heq
          · exact (List.pairwise_iff_getElem.mp row.increasing b.1 a.1 b.2 a.2 hlt).ne heq.symm
        simpa using Fintype.card_le_of_injective g ginj
      have hm_lt : P[k].1.length - P[k].2 - 1 < P.length + 2 := by omega
      have hcond : 3 ≤ hd P[k] ∧ 0 < P[k].2 ∧ P[k].2 < P[k].1.length ∧
          P[k].1.length - P[k].2 - 1 < P.length + 2 ∧ ∀ x ∈ P[k].1, x < P.length + 2 :=
        ⟨h3, hpos, hfit, hm_lt, ent_lt⟩
      let m : Fin (P.length + 2) := ⟨P[k].1.length - P[k].2 - 1, hm_lt⟩
      let φ : Fin (m.1 + 1) → Fin (P.length + 2) := fun i =>
        ⟨P[k].1[i.1]'(by have := i.2; dsimp [m] at this; omega), ent_lt _ (List.getElem_mem _)⟩
      let ψ : Fin (m.1 + 1) → Fin (P.length + 2) := fun i =>
        ⟨P[k].1[i.1 + P[k].2]'(by have := i.2; dsimp [m] at this; omega), ent_lt _ (List.getElem_mem _)⟩
      let req : RowReq (P.length + 2) := ⟨m, (φ, ψ)⟩
      have hreq_mem : req ∈ certDemand P := by
        simp only [certDemand, Finset.mem_union, List.mem_toFinset, List.mem_filterMap]
        refine Or.inl ⟨P[k], hrP, ?_⟩
        simp only [rowReqMain, dif_pos hcond, req, m, φ, ψ]
      have hE : E m.1 (padIdx w (w ⟨0, by omega⟩) φ) (padIdx w (w ⟨0, by omega⟩) ψ) :=
        hw.2 req hreq_mem
      let u : ℕ → Ω := fun t =>
        if ht : t < P[k].1.length then padFin w P[k].1[t] else w ⟨0, by omega⟩
      refine ⟨hpos, m.1, u, ?_, ?_⟩
      · apply List.ext_getElem
        · simp [m]; omega
        · intro t ht1 ht2
          simp only [List.getElem_map, List.getElem_range, u, dif_pos (by simpa using ht1)]
      · refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
        · have hi1 : i < m.1 + 1 := Nat.lt_succ_of_le hi
          have hi2 : i < P[k].1.length := by dsimp [m] at hi; omega
          simp only [padIdx, dif_pos hi1, u, dif_pos hi2, padFin,
            dif_pos (ent_lt _ (List.getElem_mem hi2)), φ]
        · have hi1 : i < m.1 + 1 := Nat.lt_succ_of_le hi
          have hi2 : i + P[k].2 < P[k].1.length := by dsimp [m] at hi; omega
          simp only [padIdx, dif_pos hi1, u, dif_pos hi2, padFin,
            dif_pos (ent_lt _ (List.getElem_mem hi2)), ψ]
    · intro p i j heq
      have hp : p < P.length + 2 := ent_lt p (by rw [heq]; simp)
      have hi : i < P.length + 2 := ent_lt i (by rw [heq]; simp)
      have hj : j < P.length + 2 := ent_lt j (by rw [heq]; simp)
      have h1 : 1 < P.length + 2 := by omega
      have hcond : 1 < P.length + 2 ∧ p < P.length + 2 ∧ i < P.length + 2 ∧ j < P.length + 2 :=
        ⟨h1, hp, hi, hj⟩
      let m : Fin (P.length + 2) := ⟨1, h1⟩
      let φ : Fin 2 → Fin (P.length + 2) := fun t => if t.1 = 0 then ⟨p, hp⟩ else ⟨i, hi⟩
      let ψ : Fin 2 → Fin (P.length + 2) := fun t => if t.1 = 0 then ⟨i, hi⟩ else ⟨j, hj⟩
      let req : RowReq (P.length + 2) := ⟨m, (φ, ψ)⟩
      have hreq_mem : req ∈ certDemand P := by
        simp only [certDemand, Finset.mem_union, List.mem_toFinset, List.mem_filterMap]
        refine Or.inr ⟨P[k], hrP, ?_⟩
        rw [heq]
        simp only [rowReqPtr, dif_pos hcond, req, m, φ, ψ]
      have hE : E 1 (padIdx w (w ⟨0, by omega⟩) φ) (padIdx w (w ⟨0, by omega⟩) ψ) :=
        hw.2 req hreq_mem
      let u : ℕ → Ω := fun t =>
        if t = 0 then padFin w p else if t = 1 then padFin w i else padFin w j
      refine ⟨by omega, 1, u, ?_, ?_⟩
      · simp [u, List.range_succ]
      · refine hE.congr (fun t ht => ?_) (fun t ht => ?_)
        · rcases Nat.eq_zero_or_pos t with rfl | tpos
          · simp [padIdx, u, padFin, hp, φ]
          · obtain rfl : t = 1 := by omega
            simp [padIdx, u, padFin, hi, φ]
        · rcases Nat.eq_zero_or_pos t with rfl | tpos
          · simp [padIdx, u, padFin, hi, ψ]
          · obtain rfl : t = 1 := by omega
            simp [padIdx, u, padFin, hj, ψ]

/-- **Exact stage-one bound for certified clean Qi patterns (ZFC)**:
every certified valid clean Qi pattern `P` has a least certificate top `t` of the unparameterized
demand `certDemand P` with `HasRankRaw P α` and `α ≤ t < S_top = (iterCore 1).1 ≤ C_E`. -/
theorem hasRankRaw_le_certDemand_leastTop {P : Pat} (v : Valid P) (cl : Clean P)
    (cert : ∃ θ, Cert (system Ordinal.{0}) P θ) :
    ∃ (α t : Ordinal.{0}), HasRankRaw P α ∧ LeastTop (certDemand P) t ∧
      α ≤ t ∧ t < (iterCore ordinal_omegaRegular 1).1 := by
  obtain ⟨θ, c⟩ := cert
  obtain ⟨t, ht⟩ := exists_leastTop
    ⟨fun i : Fin (P.length + 2) => θ i.1, realizes_certDemand_of_cert c⟩
  obtain ⟨w, hw, hwt⟩ := ht.1
  have c' : Cert (system Ordinal.{0}) P (padFin w) := cert_of_realizes_certDemand v hw
  obtain ⟨α, hα⟩ := clean_ranked_of_cert (system Ordinal.{0}) v cl c'
  have hle : α ≤ t := by
    have := hasRankRaw_le_cert_top hα v cl c'
    have htop : padFin w (P.length + 1) = t := by
      simp only [padFin, dif_pos (Nat.lt_succ_self (P.length + 1))]
      exact hwt
    rwa [htop] at this
  have ht_lt : t < (iterCore ordinal_omegaRegular 1).1 := by
    change t ∈ Set.Iio (iterCore ordinal_omegaRegular 1).1
    rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular]
    exact Set.mem_iUnion.mpr ⟨⟨P.length + 1, certDemand P⟩, t, ht, le_rfl⟩
  exact ⟨α, t, hα, ht, hle, ht_lt⟩

/-- **Sharpener of A-R1520 (`hasRankRaw_lt_core`)**: every certified valid clean Qi pattern has
raw rank strictly below stage 1 `S_top = (iterCore ordinal_omegaRegular 1).1`. -/
theorem hasRankRaw_lt_stage_one {P : Pat} (v : Valid P) (cl : Clean P)
    (cert : ∃ θ, Cert (system Ordinal.{0}) P θ) :
    ∃ α : Ordinal.{0}, HasRankRaw P α ∧ α < (iterCore ordinal_omegaRegular 1).1 := by
  obtain ⟨α, t, hα, -, hle, hlt⟩ := hasRankRaw_le_certDemand_leastTop v cl cert
  exact ⟨α, hα, hle.trans_lt hlt⟩

/-- **Under a normal measure anywhere, every valid clean Qi pattern has raw rank strictly below
stage 1 `S_top`** (sharpening `clean_rank_lt_least_core_of_normalMeasure`). -/
theorem clean_rank_lt_stage_one_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) {P : Pat} (v : Valid P) (cl : Clean P) :
    ∃ α : Ordinal.{0}, HasRankRaw P α ∧ α < (iterCore ordinal_omegaRegular 1).1 := by
  haveI : Uncountable Ordinal.{0} := ordinal_omegaRegular.uncountable
  obtain ⟨X, hX⟩ := cert_everywhere (Λ := Ordinal.{0}) M
  exact hasRankRaw_lt_stage_one v cl ⟨X, hX P v⟩

/-- **Supremum of certified valid clean Qi ranks** (`S_clean` in `Ordinal.{0}`). -/
noncomputable def cleanRankSup : Ordinal.{0} :=
  ⨆ (p : {P : Pat // Valid P ∧ Clean P ∧ ∃ θ, Cert (system Ordinal.{0}) P θ}),
    (hasRankRaw_lt_stage_one p.2.1 p.2.2.1 p.2.2.2).choose

/-- **Chain `S_clean ≤ S_top ≤ C_E` (ZFC)**. -/
theorem cleanRankSup_le_stage_one_le_core :
    cleanRankSup ≤ (iterCore ordinal_omegaRegular 1).1 ∧
    (iterCore ordinal_omegaRegular 1).1 ≤ coreLimit ordinal_omegaRegular :=
  ⟨Ordinal.iSup_le fun p => (hasRankRaw_lt_stage_one p.2.1 p.2.2.1 p.2.2.2).choose_spec.2.le,
   iterCore_le_core ordinal_omegaRegular (coreLimit_isCore ordinal_omegaRegular) 1⟩

/-- **Coupling between Questions (1) and (2)**: if `S_clean = C_E`, then the closure stops at
stage 1 (`S_top = C_E`). Contrapositively, if `S_top < C_E`, then `S_clean < C_E`. -/
theorem stage_one_of_cleanRankSup_eq_core
    (h : cleanRankSup = coreLimit ordinal_omegaRegular) :
    (iterCore ordinal_omegaRegular 1).1 = coreLimit ordinal_omegaRegular :=
  le_antisymm cleanRankSup_le_stage_one_le_core.2 (h ▸ cleanRankSup_le_stage_one_le_core.1)

theorem cleanRankSup_lt_core_of_stage_one_lt
    (h : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    cleanRankSup < coreLimit ordinal_omegaRegular :=
  cleanRankSup_le_stage_one_le_core.1.trans_lt h

end CleanStageOne

/-! ### 4. Uniqueness of `C_E` and club structure of `Core` in `ω₁` (ZFC) -/

section CoreClub
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **`C_E` is the unique point that is both `Core` and `Min1E`.** -/
theorem core_and_min1E_iff_eq_coreLimit (hreg : OmegaRegular Ω) (c : Ω) :
    Core c ∧ Min1E c ↔ c = coreLimit hreg := by
  constructor
  · rintro ⟨hc, hmin⟩
    have hle : coreLimit hreg ≤ c := coreLimit_least hreg hc
    rcases hle.eq_or_lt with heq | hlt
    · exact heq.symm
    · exact absurd (coreLimit_isCore hreg c hlt) (hmin _ hlt)
  · rintro rfl
    exact ⟨coreLimit_isCore hreg, coreLimit_min1E hreg⟩

/-- **`Core` is closed under suprema of nonempty sets.** -/
theorem core_of_isLUB {S : Set Ω} {b : Ω} (hne : S.Nonempty) (hS : ∀ a ∈ S, Core a)
    (hlub : IsLUB S b) : Core b := by
  classical
  intro c bc
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => bc.le⟩, fun F low => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨id, by simp, by simp, by simp, by simp, fun _ _ _ h _ => h⟩
  · let Flow := F.filter (· < b)
    rcases Flow.eq_empty_or_nonempty with hFlow | hFlow
    · obtain ⟨a, haS⟩ := hne
      have ab : a ≤ b := hlub.1 haS
      obtain ⟨h, rh⟩ := (hS a haS c (ab.trans_lt bc)).respond F low
      refine ⟨h, rh.mono, ?_, fun _ _ hcF => absurd (low _ hcF) (lt_irrefl _),
        fun p hp => (rh.bound p hp).trans_le ab, rh.keep⟩
      intro p hp pb
      have : p ∈ Flow := Finset.mem_filter.mpr ⟨hp, pb⟩
      rw [hFlow] at this
      exact absurd this (Finset.notMem_empty p)
    · let m := Flow.max' hFlow
      have hm_lt : m < b := (Finset.mem_filter.mp (Finset.max'_mem Flow hFlow)).2
      have hex : ∃ a ∈ S, m < a := by
        by_contra! hall
        exact (not_lt_of_ge (hlub.2 hall)) hm_lt
      obtain ⟨a, haS, ma⟩ := hex
      have ab : a ≤ b := hlub.1 haS
      obtain ⟨h, rh⟩ := (hS a haS c (ab.trans_lt bc)).respond F low
      refine ⟨h, rh.mono, ?_, fun _ _ hcF => absurd (low _ hcF) (lt_irrefl _),
        fun p hp => (rh.bound p hp).trans_le ab, rh.keep⟩
      intro p hp pb
      have hpFlow : p ∈ Flow := Finset.mem_filter.mpr ⟨hp, pb⟩
      exact rh.fix p hp ((Finset.le_max' Flow p hpFlow).trans_lt ma)

/-- `ω`-stage iteration of `stepCore` starting strictly above a given countable point `a`. -/
noncomputable def iterCoreFrom (hreg : OmegaRegular Ω) (a : Ω) (ha : (Set.Iio a).Countable) :
    ℕ → {b : Ω // (Set.Iio b).Countable}
  | 0 =>
      let hS : (Set.Iic a).Countable := by
        have : Set.Iic a = insert a (Set.Iio a) := by
          ext x; simp [le_iff_eq_or_lt]
        rw [this]; exact ha.insert a
      ⟨leastStrictBound hreg hS, by
        rw [Iio_leastStrictBound_eq hreg hS (fun hx yx => yx.trans hx)]
        exact hS⟩
  | n + 1 => stepCore hreg (iterCoreFrom hreg a ha n).1 (iterCoreFrom hreg a ha n).2

theorem iterCoreFrom_mono (hreg : OmegaRegular Ω) (a : Ω) (ha : (Set.Iio a).Countable) :
    Monotone (fun n => (iterCoreFrom hreg a ha n).1) :=
  monotone_nat_of_le_succ fun n =>
    le_stepCore hreg (iterCoreFrom hreg a ha n).1 (iterCoreFrom hreg a ha n).2

/-- **Unboundedness of countable `Core` points**: above any countable `a` in an `OmegaRegular`
well-order, there is a countable `Core` point `b > a`. -/
theorem exists_core_above_countable (hreg : OmegaRegular Ω) {a : Ω}
    (ha : (Set.Iio a).Countable) :
    ∃ b : Ω, a < b ∧ Core b ∧ (Set.Iio b).Countable := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  haveI : Uncountable Ω := hreg.uncountable
  let f := iterCoreFrom hreg a ha
  let hU : (⋃ n : ℕ, Set.Iio (f n).1).Countable := Set.countable_iUnion fun n => (f n).2
  let b : Ω := leastStrictBound hreg hU
  have hIio : Set.Iio b = ⋃ n : ℕ, Set.Iio (f n).1 := by
    refine Iio_leastStrictBound_eq hreg hU fun hx yx => ?_
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hx
    exact Set.mem_iUnion.mpr ⟨n, yx.trans_lt hxn⟩
  have ha_lt_f0 : a < (f 0).1 := by
    have hIic : (Set.Iic a).Countable := by
      have : Set.Iic a = insert a (Set.Iio a) := by ext x; simp [le_iff_eq_or_lt]
      rw [this]; exact ha.insert a
    exact leastStrictBound_gt hreg hIic a le_rfl
  have ha_lt_b : a < b := by
    change a ∈ Set.Iio b
    rw [hIio]
    exact Set.mem_iUnion.mpr ⟨0, ha_lt_f0⟩
  have hb_core : Core b := by
    rw [core_iff_param_demands]
    intro k q t ht
    have fin_stage : ∃ N : ℕ, ∀ i : Fin (k + 1), ∀ p, q.1 i = some p → p.1 < (f N).1 := by
      have each (i : Fin (k + 1)) : ∃ n : ℕ, ∀ p, q.1 i = some p → p.1 < (f n).1 := by
        cases hq : q.1 i with
        | none => exact ⟨0, by simp⟩
        | some p =>
          have hmem : p.1 ∈ ⋃ n : ℕ, Set.Iio (f n).1 := by rw [← hIio]; exact p.2
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
          exact ⟨n, fun p' hp' => by cases Option.some.inj hp'; exact hn⟩
      choose g hg using each
      refine ⟨Finset.univ.sup g, fun i p hp => ?_⟩
      exact (hg i p hp).trans_le (iterCoreFrom_mono hreg a ha (Finset.le_sup (Finset.mem_univ i)))
    obtain ⟨N, hN⟩ := fin_stage
    let qN : ParamDemand (f N).1 (k + 1) :=
      (fun i => match h : q.1 i with
        | none => none
        | some p => some ⟨p.1, hN i p h⟩, q.2)
    have hreal : ∀ v, RealizesParam q v ↔ RealizesParam qN v := by
      intro v
      constructor
      · rintro ⟨hv, hp⟩
        refine ⟨hv, fun i p' hp' => ?_⟩
        simp only [qN] at hp'
        split at hp'
        · cases hp'
        · rename_i p hq
          rw [← Option.some.inj hp']
          exact hp i p hq
      · rintro ⟨hv, hp⟩
        refine ⟨hv, fun i p hq => ?_⟩
        have hp' : qN.1 i = some ⟨p.1, hN i p hq⟩ := by
          dsimp only [qN]
          split
          · simp_all
          · rename_i p' heq'
            have hpeq : p' = p := Option.some.inj (heq'.symm.trans hq)
            subst hpeq
            rfl
        exact hp i ⟨p.1, hN i p hq⟩ hp'
    have htN : LeastTopParam qN t :=
      ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
       fun v hv => ht.2 v ((hreal v).mpr hv)⟩
    have t_lt_next : t < (f (N + 1)).1 :=
      leastStrictBound_gt hreg (stepCoreSet_countable (f N).2) t
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, qN⟩, t, htN, le_rfl⟩))
    have next_le : (f (N + 1)).1 ≤ b := by
      by_contra! lt
      exact lt_irrefl _ (leastStrictBound_gt hreg hU b (Set.mem_iUnion.mpr ⟨N + 1, lt⟩))
    exact t_lt_next.trans_le next_le
  exact ⟨b, ha_lt_b, hb_core, hIio ▸ hU⟩

/-- **`Core` is unbounded below `ω₁` in `Ordinal.{0}` (ZFC)** (combined with `core_of_isLUB`,
`Core ∩ ω₁` is a club in `ω₁` in ZFC). -/
theorem core_unbounded_lt_omega1 {a : Ordinal.{0}} (ha : a < (Cardinal.aleph 1).ord) :
    ∃ b : Ordinal.{0}, a < b ∧ b < (Cardinal.aleph 1).ord ∧ Core b := by
  have hcnt : (Set.Iio a).Countable := by
    induction a using Ordinal.inductionOn with
    | type α r =>
      have hlt : Cardinal.mk α < Cardinal.aleph 1 := by
        simpa [Ordinal.card_type] using Cardinal.lt_ord.mp ha
      have hcard : Cardinal.mk α ≤ Cardinal.aleph0 := by
        rw [show (1 : Ordinal) = 0 + 1 by simp, ← Cardinal.succ_aleph,
          Cardinal.aleph_zero] at hlt
        exact Order.lt_succ_iff.mp hlt
      haveI : Countable α := Cardinal.mk_le_aleph0_iff.mp hcard
      have hsub : Set.Iio (Ordinal.type r) ⊆ Set.range (Ordinal.typein r) := fun x hx =>
        ⟨Ordinal.enum r ⟨x, hx⟩, by simp⟩
      exact (Set.countable_range (Ordinal.typein r)).mono hsub
  obtain ⟨b, ab, hb, hbcnt⟩ := exists_core_above_countable ordinal_omegaRegular hcnt
  exact ⟨b, ab, lt_omega1_of_countable_Iio hbcnt, hb⟩

end CoreClub

end LogicUnity.CrossRepo.JointPinsStageOneClosure

#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.not_core_iff_exists_lh
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.iterCore_min1E
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.coreLimit_min1E
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.iterCore_stabilizes_iff_core
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.iterCore_strictMono_or_hits_core
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.lh_iterCore_lt_next
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.stage_one_tfae
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.realizes_certDemand_of_cert
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.cert_of_realizes_certDemand
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.hasRankRaw_le_certDemand_leastTop
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.hasRankRaw_lt_stage_one
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.clean_rank_lt_stage_one_of_normalMeasure
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.cleanRankSup_le_stage_one_le_core
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.stage_one_of_cleanRankSup_eq_core
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.core_and_min1E_iff_eq_coreLimit
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.core_of_isLUB
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.exists_core_above_countable
#print axioms LogicUnity.CrossRepo.JointPinsStageOneClosure.core_unbounded_lt_omega1

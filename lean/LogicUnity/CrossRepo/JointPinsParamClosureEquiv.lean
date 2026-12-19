import LogicUnity.CrossRepo.JointPinsOpusRestart
import LogicUnity.CrossRepo.JointPinsOpusLowerCut
import LogicUnity.CrossRepo.JointPinsOpusLowerToRestart
import LogicUnity.CrossRepo.JointPinsNoMovingPrefixShift
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): Local Parameter-Closure Equivalence, `NoCross C_E`, Width-1 `RelCut1`, and `ShiftIsoE` Absorption of `p*`

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side).
All results are unconditional in ZFC (no normal measure or large-cardinal hypothesis).
This file does **not** settle `S_E = C_E` or `RelCut S_E`; it establishes five general ZFC
structural laws governing stage-one closure and any putative gap `S_E < C_E`:

1. **Exact `NoCross` characterization of `S_E` among core points (`noCross_core_iff_eq_stageOne`,
   `stageOne_eq_coreLimit_iff_noCross_coreLimit`):**
   In any `OmegaRegular Ω`, for every `Core c`, `NoCross c ↔ c = S_E`. In particular,
   `S_E = C_E ↔ NoCross C_E` (and even width-1 non-crossing at `(⊥, ·, C_E)` is already
   equivalent to `S_E = C_E`).

2. **Exact local parameter-closure equivalence for every `B ≤ S_E` (`paramClosedBelow_tfae`):**
   In any `OmegaRegular Ω` and for every `B ≤ S_E`, the following four properties are equivalent:
   - `ParamClosedBelow hreg B`: every realizable `ParamDemand B (k + 1)` has least top `< S_E`;
   - `E1ClosedBelow hreg B`: `∀ p < B, E 1 (p, S_E) (p, C_E)`;
   - `FixedParamBelow hreg B`: `∀ p < B, FixedParam S_E p`;
   - `MultiFixedParamBelow hreg B`: for every finite strictly increasing prefix
     `q₀ < … < q_{r-1} < B` and every `b ≥ S_E`,
     `E r (q₀, …, q_{r-1}, S_E) (q₀, …, q_{r-1}, b)`.
   `ParamClosedBelow hreg` is downward-closed and closed under cofinal suprema below `S_E`.

3. **Width-1 `RelCut1` strictly sharpens `JointPinsOpusRestart.leastTopParam_lt_stageOne_of_relCut`:**
   Defining `RelCut1 D` as the width-1 (`n = 1, s = 1`) restriction of `RelCut D`:
   - `RelCut1 D → D ≤ S_E → ParamClosedBelow hreg D` unconditionally in ZFC — dropping
     `NoCross D`, `LimitOfTops D`, and all widths `n ≥ 2` from `JointPinsOpusRestart`.
   - `RelCut1 S_E → S_E = C_E`, and if `{D ≤ S_E | RelCut1 D}` is cofinal in `S_E`, then `S_E = C_E`.

4. **Exact initial-segment anatomy of the least failing parameter `p* < S_E` when `S_E < C_E`:**
   Whenever `S_E < C_E`, there is a unique least `p* < S_E` with `¬ FixedParam S_E p*`
   (`leastFailParam`). It satisfies:
   - `⊥ < p* < S_E`;
   - `FixedParam S_E q ↔ q < p*` for all `q < S_E` (exact initial-segment dichotomy);
   - `ParamClosedBelow hreg p*`;
   - for every `B` with `p* < B ≤ S_E`, `¬ ParamClosedBelow hreg B`, `¬ RelCut1 B`,
     `¬ RelCut B`, and `¬ LowerCut B`.

5. **`ShiftIsoE` translation invariance of `FixedParam S_E` and absorption of `p*` on `Ordinal.{0}`:**
   For any `D : Ordinal.{0}` with `ShiftIsoE D` and `D + S_E = S_E`:
   - `FixedParam S_E p ↔ FixedParam S_E (D + p)` for every `p < S_E`;
   - `FixedParam S_E (D * n)` for all `n : ℕ`, hence `ParamClosedBelow (D * ω)` and `D * ω ≤ S_E`;
   - whenever `S_E < C_E`, **`D + p* = p*`** and **`D * ω ≤ p*`**;
   - in particular, for EVERY `D₀ < p*` with `ShiftIsoE (D₀ + 1)`, **`(D₀ + 1) + p* = p*`**
     (and `(D₀ + 1) * ω ≤ p*`), yielding unconditionally `ω ≤ p*` (from `D₀ = 0`) and
     `ω^2 ≤ p*` (from `D₀ = ω + 1`), corroborated below `ε₀` with `R1Calculator`.
-/

namespace LogicUnity.CrossRepo.JointPinsParamClosureEquiv

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsStageTwoTest
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsOpusLowerCut
open LogicUnity.CrossRepo.JointPinsOpusLowerToRestart
open LogicUnity.CrossRepo.JointPinsNoMovingPrefixShift
open Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: Exact `NoCross` characterization of `S_E` among core points -/

section NoCrossCharacterization

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Among core points, `S_E` is the unique point satisfying `NoCross`. -/
theorem noCross_core_iff_eq_stageOne (hreg : OmegaRegular Ω) {c : Ω} (hc : Core c) :
    NoCross c ↔ c = (iterCore hreg 1).1 := by
  constructor
  · intro hnc
    have hle : (iterCore hreg 1).1 ≤ c := iterCore_le_core hreg hc 1
    refine le_antisymm ?_ hle
    by_contra hlt
    have hSc : (iterCore hreg 1).1 < c := not_le.mp hlt
    have hE1 : E 1 (cons (botElem hreg) (fun _ => (iterCore hreg 1).1))
                   (cons (botElem hreg) (fun _ => c)) :=
      fixedParam_stageOne_bot hreg c hle
    have hcross := hnc 1 _ _ hE1 1 le_rfl (by simpa [cons] using hSc)
    simp [cons] at hcross
  · rintro rfl
    exact noCross_stageOne hreg

/-- **Exact `NoCross` criterion for stage-one stopping:** `S_E = C_E ↔ NoCross C_E`. -/
theorem stageOne_eq_coreLimit_iff_noCross_coreLimit (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔ NoCross (coreLimit hreg) := by
  rw [eq_comm, noCross_core_iff_eq_stageOne hreg (coreLimit_isCore hreg)]

/-- Even width-1 non-crossing at `(⊥, ·, C_E)` is already equivalent to `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_iff_no_bot_E1_to_coreLimit (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔
      ∀ a < coreLimit hreg,
        ¬ E 1 (cons (botElem hreg) (fun _ => a))
              (cons (botElem hreg) (fun _ => coreLimit hreg)) := by
  constructor
  · intro heq a ha hE1
    have hnc : NoCross (coreLimit hreg) :=
      (stageOne_eq_coreLimit_iff_noCross_coreLimit hreg).mp heq
    have hlt := hnc 1 _ _ hE1 1 le_rfl (by simpa [cons] using ha)
    simp [cons] at hlt
  · intro hno
    have hle : (iterCore hreg 1).1 ≤ coreLimit hreg :=
      iterCore_le_core hreg (coreLimit_isCore hreg) 1
    refine le_antisymm hle ?_
    by_contra hlt
    exact hno (iterCore hreg 1).1 (not_le.mp hlt) (stageOne_E1_coreLimit_bot hreg)

end NoCrossCharacterization

/-! ## Part 2: Exact local parameter-closure equivalence for every `B ≤ S_E` -/

section LocalParamClosure

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every realizable finite positive demand with parameters strictly below `B` has least top `< S_E`. -/
def ParamClosedBelow (hreg : OmegaRegular Ω) (B : Ω) : Prop :=
  ∀ (k : ℕ) (q : ParamDemand B (k + 1)) (t : Ω),
    LeastTopParam q t → t < (iterCore hreg 1).1

/-- Single-roof `E 1` closure below `B`: `E 1 (p, S_E) (p, C_E)` for all `p < B`. -/
def E1ClosedBelow (hreg : OmegaRegular Ω) (B : Ω) : Prop :=
  ∀ p < B, E 1 (cons p (fun _ => (iterCore hreg 1).1))
               (cons p (fun _ => coreLimit hreg))

/-- Arbitrary-roof `FixedParam S_E` closure below `B`. -/
def FixedParamBelow (hreg : OmegaRegular Ω) (B : Ω) : Prop :=
  ∀ p < B, FixedParam (iterCore hreg 1).1 p

/-- Multi-parameter fixed-prefix closure below `B` for arbitrary width `r ≥ 1`. -/
def MultiFixedParamBelow (hreg : OmegaRegular Ω) (B : Ω) : Prop :=
  ∀ (r : ℕ) (q : ℕ → Ω), 0 < r →
    (∀ i j, i < j → j < r → q i < q j) →
    (∀ i < r, q i < B) →
    ∀ b, (iterCore hreg 1).1 ≤ b →
      E r (fun i => if i < r then q i else (iterCore hreg 1).1)
          (fun i => if i < r then q i else b)

/-- Prepend a strictly increasing fixed prefix of length `s` below `u 0` to any `E`-row in any
well-order `Ω`. -/
private theorem E_prepend_prefix {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] :
    ∀ (s : ℕ) {m : ℕ} {p u v : ℕ → Ω},
      (∀ i j, i < j → j < s → p i < p j) →
      (∀ i < s, p i < u 0) →
      E m u v →
      E (s + m) (fun i => if i < s then p i else u (i - s))
                (fun i => if i < s then p i else v (i - s))
  | 0, m, p, u, v, _, _, hE => by
      rw [Nat.zero_add]
      exact hE.congr (fun i _ => by simp) (fun i _ => by simp)
  | s + 1, m, p, u, v, hp_inc, hp_lt, hE => by
      have htail : E (s + m)
          (fun i => if i < s then p (i + 1) else u (i - s))
          (fun i => if i < s then p (i + 1) else v (i - s)) :=
        E_prepend_prefix s
          (fun i j hij hjs => hp_inc (i + 1) (j + 1) (by omega) (by omega))
          (fun i hi => hp_lt (i + 1) (by omega))
          hE
      have hp0_lt : p 0 < (fun i => if i < s then p (i + 1) else u (i - s)) 0 := by
        dsimp only
        split_ifs with hs
        · exact hp_inc 0 1 Nat.zero_lt_one (by omega)
        · simpa using hp_lt 0 (Nat.zero_lt_succ s)
      have hcons := htail.param hp0_lt
      have heq_idx : s + m + 1 = s + 1 + m := by omega
      rw [heq_idx] at hcons
      refine hcons.congr (fun i hi => ?_) (fun i hi => ?_)
      · cases i with
        | zero => simp [cons]
        | succ i =>
          simp only [cons]
          split_ifs with h1 h2 h2
          · rfl
          · omega
          · omega
          · congr 1; omega
      · cases i with
        | zero => simp [cons]
        | succ i =>
          simp only [cons]
          split_ifs with h1 h2 h2
          · rfl
          · omega
          · omega
          · congr 1; omega

/-- `(1) → (3)`: `ParamClosedBelow B` implies `FixedParamBelow B` whenever `B ≤ S_E`. -/
theorem fixedParamBelow_of_paramClosedBelow (hreg : OmegaRegular Ω) {B : Ω}
    (hBS : B ≤ (iterCore hreg 1).1) (hP : ParamClosedBelow hreg B) :
    FixedParamBelow hreg B := by
  classical
  set S := (iterCore hreg 1).1
  intro p hpB b hSb
  have hpS : p < S := hpB.trans_le hBS
  have hpb : p < b := hpS.trans_le hSb
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa [cons] using hpS
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa [cons] using hpb
  · intro i hi
    cases i with
    | zero => exact le_rfl
    | succ i' => simpa [cons] using hSb
  · let G : Finset Ω := insert p F
    have hneG : G.Nonempty := ⟨p, Finset.mem_insert_self _ _⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneG)
    let e : Fin (k + 1) ↪o Ω := G.orderEmbOfFin hk
    have memG (i : Fin (k + 1)) : e i ∈ G := Finset.orderEmbOfFin_mem G hk i
    have surjG : ∀ r ∈ G, ∃ i : Fin (k + 1), e i = r := by
      intro r hr
      have : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
      exact this
    let pinMap : Fin (k + 1) → Option {x : Ω // x < B} :=
      fun i => if hle : e i ≤ p then some ⟨e i, hle.trans_lt hpB⟩ else none
    let DG : PosDemand (k + 1) :=
      Finset.univ.filter (fun r : RowReq (k + 1) =>
        E r.1.1 (padIdx e (e ⟨0, Nat.zero_lt_succ k⟩) r.2.1)
          (padIdx e (e ⟨0, Nat.zero_lt_succ k⟩) r.2.2))
    let q : ParamDemand B (k + 1) := (pinMap, DG)
    have hreal_e : RealizesParam q e := by
      refine ⟨⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩, fun i x hx => ?_⟩
      dsimp only [q, pinMap] at hx
      split_ifs at hx with hle
      exact congrArg Subtype.val (Option.some.inj hx)
    obtain ⟨t, ht⟩ := exists_leastTopParam ⟨e, hreal_e⟩
    have htS : t < S := hP k q t ht
    obtain ⟨w, hw, hwt⟩ := ht.1
    let f : Ω → Ω := fun r => if hr : r ∈ G then w (surjG r hr).choose else r
    have hf_e (i : Fin (k + 1)) : f (e i) = w i := by
      have hi : e i ∈ G := memG i
      simp only [f, dif_pos hi]
      rw [e.injective (surjG (e i) hi).choose_spec]
    have hsubF : ∀ r ∈ F, r ∈ G := fun r hr => Finset.mem_insert_of_mem hr
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, rfl⟩ := surjG x (hsubF x hx)
      obtain ⟨j, rfl⟩ := surjG y (hsubF y hy)
      rw [hf_e i, hf_e j]
      exact hw.1.1 (e.strictMono.lt_iff_lt.mp hxy)
    · intro r hr hrp
      obtain ⟨i, rfl⟩ := surjG r (hsubF r hr)
      rw [hf_e i]
      have hle : e i ≤ p := (by simpa [cons] using hrp : e i < p).le
      have hpin : q.1 i = some ⟨e i, hle.trans_lt hpB⟩ := by
        simp only [q, pinMap, dif_pos hle]
        rfl
      exact hw.2 i ⟨e i, hle.trans_lt hpB⟩ hpin
    · intro i hi hyF
      cases i with
      | zero =>
        obtain ⟨j, hj⟩ := surjG p (Finset.mem_insert_self _ _)
        change f p = p
        rw [← hj, hf_e j]
        have hle : e j ≤ p := hj.le
        have hpin : q.1 j = some ⟨e j, hle.trans_lt hpB⟩ := by
          simp only [q, pinMap, dif_pos hle]
          rfl
        exact hw.2 j ⟨e j, hle.trans_lt hpB⟩ hpin
      | succ i' =>
        have hi0 : i' = 0 := by omega
        subst hi0
        exact absurd (low _ hyF) (lt_irrefl _)
    · intro r hr
      obtain ⟨i, rfl⟩ := surjG r (hsubF r hr)
      rw [hf_e i]
      have hwle : w i ≤ t := by
        rcases (Fin.le_last i).eq_or_lt with rfl | hlt
        · exact hwt.le
        · exact (hw.1.1 hlt).le.trans hwt.le
      simpa [cons] using hwle.trans_lt htS
    · intro m u v hE huv
      have hm_lt : m < k + 1 := by
        let idx : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjG (u i.1) (hsubF _ (huv i.1 (Nat.le_of_lt_succ i.2)).1)).choose
        have hinj : Function.Injective idx := by
          intro i j hij
          have h1 := (surjG (u i.1) (hsubF _ (huv i.1 (Nat.le_of_lt_succ i.2)).1)).choose_spec
          have h2 := (surjG (u j.1) (hsubF _ (huv j.1 (Nat.le_of_lt_succ j.2)).1)).choose_spec
          have hueq : u i.1 = u j.1 := by rw [← h1, ← h2]; exact congrArg e hij
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne hueq
          · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne hueq.symm
        simpa using Fintype.card_le_of_injective idx hinj
      let idxU : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (u i.1) (hsubF _ (huv i.1 (Nat.le_of_lt_succ i.2)).1)).choose
      let idxV : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (v i.1) (hsubF _ (huv i.1 (Nat.le_of_lt_succ i.2)).2)).choose
      have hU (i : Fin (m + 1)) : e (idxU i) = u i.1 :=
        (surjG (u i.1) (hsubF _ (huv i.1 (Nat.le_of_lt_succ i.2)).1)).choose_spec
      have hV (i : Fin (m + 1)) : e (idxV i) = v i.1 :=
        (surjG (v i.1) (hsubF _ (huv i.1 (Nat.le_of_lt_succ i.2)).2)).choose_spec
      let req : RowReq (k + 1) := ⟨⟨m, hm_lt⟩, idxU, idxV⟩
      have hreq_mem : req ∈ DG := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact hE.congr
          (fun i hi => by
            simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), req]
            exact (hU ⟨i, Nat.lt_succ_of_le hi⟩).symm)
          (fun i hi => by
            simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), req]
            exact (hV ⟨i, Nat.lt_succ_of_le hi⟩).symm)
      have hrow := hw.1.2 req hreq_mem
      exact hrow.congr
        (fun i hi => by
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), req, Function.comp_apply]
          rw [← hU ⟨i, Nat.lt_succ_of_le hi⟩, hf_e])
        (fun i hi => by
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), req, Function.comp_apply]
          rw [← hV ⟨i, Nat.lt_succ_of_le hi⟩, hf_e])

/-- `(3) → (4)`: `FixedParamBelow B` implies `MultiFixedParamBelow B` for all widths `r ≥ 1`. -/
theorem multiFixedParamBelow_of_fixedParamBelow (hreg : OmegaRegular Ω) {B : Ω}
    (hF : FixedParamBelow hreg B) :
    MultiFixedParamBelow hreg B := by
  intro r q hr_pos hq_inc hq_lt b hSb
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
  have h1 : E 1 (cons (q s) (fun _ => (iterCore hreg 1).1))
                (cons (q s) (fun _ => b)) :=
    hF (q s) (hq_lt s (Nat.lt_succ_self s)) b hSb
  have hpre := E_prepend_prefix s (p := q)
    (fun i j hij hjs => hq_inc i j hij (Nat.lt_succ_of_lt hjs))
    (fun i hi => by simpa [cons] using hq_inc i s hi (Nat.lt_succ_self s))
    h1
  refine hpre.congr (fun i hi => ?_) (fun i hi => ?_)
  · by_cases his : i < s
    · simp [his, Nat.lt_succ_of_lt his]
    · by_cases hiseq : i = s
      · subst hiseq; simp [cons]
      · have his' : i = s + 1 := by omega
        subst his'; simp [cons]
  · by_cases his : i < s
    · simp [his, Nat.lt_succ_of_lt his]
    · by_cases hiseq : i = s
      · subst hiseq; simp [cons]
      · have his' : i = s + 1 := by omega
        subst his'; simp [cons]

/-- `(4) → (2)`: `MultiFixedParamBelow B` specializes to `E1ClosedBelow B` at `r = 1, b = C_E`. -/
theorem e1ClosedBelow_of_multiFixedParamBelow (hreg : OmegaRegular Ω) {B : Ω}
    (hM : MultiFixedParamBelow hreg B) :
    E1ClosedBelow hreg B := by
  intro p hpB
  have hSC : (iterCore hreg 1).1 ≤ coreLimit hreg :=
    iterCore_le_core hreg (coreLimit_isCore hreg) 1
  have h1 := hM 1 (fun _ => p) Nat.zero_lt_one (fun _ _ hij hj => by omega)
    (fun _ _ => hpB) (coreLimit hreg) hSC
  refine h1.congr (fun i hi => ?_) (fun i hi => ?_)
  · cases i with
    | zero => simp [cons]
    | succ i' =>
      have : i' = 0 := by omega
      subst this; simp [cons]
  · cases i with
    | zero => simp [cons]
    | succ i' =>
      have : i' = 0 := by omega
      subst this; simp [cons]

/-- `(2) → (1)`: `E1ClosedBelow B` implies `ParamClosedBelow B` for every `B ≤ S_E`. -/
theorem paramClosedBelow_of_e1ClosedBelow (hreg : OmegaRegular Ω) {B : Ω}
    (hBS : B ≤ (iterCore hreg 1).1) (hE1 : E1ClosedBelow hreg B) :
    ParamClosedBelow hreg B := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  set S := (iterCore hreg 1).1
  set C := coreLimit hreg
  have hSC : S ≤ C := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  have hBC : B ≤ C := hBS.trans hSC
  intro k q t ht
  obtain ⟨v, hv, hvt⟩ := ht.1
  -- Step 1: reflect `v` below `C_E` fixing all parameters `< B ≤ C_E`.
  let F₀ : Finset Ω := Finset.univ.image v
  obtain ⟨b, hb⟩ := exists_gt (max C t)
  have hCb : C < b := (le_max_left C t).trans_lt hb
  have htb : t < b := (le_max_right C t).trans_lt hb
  have hF₀_lt : ∀ r ∈ F₀, r < b := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    have hvj : v j ≤ t := by
      rcases (Fin.le_last j).eq_or_lt with rfl | hlt
      · exact hvt.le
      · exact (hv.1.1 hlt).le.trans hvt.le
    exact hvj.trans_lt htb
  have hreach : Reach C b := coreLimit_isCore hreg b hCb
  obtain ⟨f₁, rf₁⟩ := hreach.respond F₀ hF₀_lt
  let v₁ : Fin (k + 1) → Ω := f₁ ∘ v
  have hv₁ : RealizesParam q v₁ := by
    refine ⟨hv.1.map (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j))
              rf₁.mono rf₁.keep, fun j p hjp => ?_⟩
    have hvj : v j = p.1 := hv.2 j p hjp
    change f₁ (v j) = p.1
    rw [hvj]
    exact rf₁.fix p.1 (hvj ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)) (p.2.trans_le hBC)
  have hv₁_lt_C : ∀ j : Fin (k + 1), v₁ j < C := fun j =>
    rf₁.bound (v j) (Finset.mem_image_of_mem v (Finset.mem_univ j))
  -- Step 2: respond to `E 1 (p_max, S_E) (p_max, C_E)` (or `⊥` if no parameters) on `image v₁`.
  let F₁ : Finset Ω := Finset.univ.image v₁
  have hF₁_lt : ∀ r ∈ F₁, r < C := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact hv₁_lt_C j
  let P : Finset Ω :=
    Finset.univ.biUnion (fun j : Fin (k + 1) =>
      match q.1 j with
      | none => ∅
      | some p => {p.1})
  have hP_lt_B : ∀ r ∈ P, r < B := by
    intro r hr
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hr
    cases hqj : q.1 j with
    | none => simp [hqj] at hj
    | some p =>
      simp only [hqj, Finset.mem_singleton] at hj
      exact hj ▸ p.2
  rcases P.eq_empty_or_nonempty with hP_empty | hP_ne
  · obtain ⟨f₂, rf₂⟩ := (stageOne_E1_coreLimit_bot hreg).respond F₁
      (fun r hr => by simpa [cons] using hF₁_lt r hr)
    let v₂ : Fin (k + 1) → Ω := f₂ ∘ v₁
    have hv₂ : RealizesParam q v₂ := by
      refine ⟨hv₁.1.map (fun j => Finset.mem_image_of_mem v₁ (Finset.mem_univ j))
                rf₂.mono rf₂.keep, fun j p hjp => ?_⟩
      have hpP : p.1 ∈ P :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [hjp]⟩
      rw [hP_empty] at hpP
      exact absurd hpP (Finset.notMem_empty _)
    have htle : t ≤ v₂ (Fin.last k) := ht.2 v₂ hv₂
    have hltS : v₂ (Fin.last k) < S := by
      simpa [cons, v₂] using rf₂.bound (v₁ (Fin.last k))
        (Finset.mem_image_of_mem v₁ (Finset.mem_univ (Fin.last k)))
    exact htle.trans_lt hltS
  · let pmax : Ω := P.max' hP_ne
    have hpmax_mem : pmax ∈ P := Finset.max'_mem P hP_ne
    have hpmax_lt_B : pmax < B := hP_lt_B pmax hpmax_mem
    obtain ⟨f₂, rf₂⟩ := (hE1 pmax hpmax_lt_B).respond F₁
      (fun r hr => by simpa [cons] using hF₁_lt r hr)
    let v₂ : Fin (k + 1) → Ω := f₂ ∘ v₁
    have hv₂ : RealizesParam q v₂ := by
      refine ⟨hv₁.1.map (fun j => Finset.mem_image_of_mem v₁ (Finset.mem_univ j))
                rf₂.mono rf₂.keep, fun j p hjp => ?_⟩
      have hv1j : v₁ j = p.1 := hv₁.2 j p hjp
      have hpF₁ : p.1 ∈ F₁ := hv1j ▸ Finset.mem_image_of_mem v₁ (Finset.mem_univ j)
      have hpP : p.1 ∈ P :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [hjp]⟩
      change f₂ (v₁ j) = p.1
      rw [hv1j]
      rcases (Finset.le_max' P p.1 hpP).eq_or_lt with heq | hlt
      · rw [heq]
        exact rf₂.pin 0 (Nat.zero_le _) (by simpa [cons, heq] using hpF₁)
      · exact rf₂.fix p.1 hpF₁ hlt
    have htle : t ≤ v₂ (Fin.last k) := ht.2 v₂ hv₂
    have hltS : v₂ (Fin.last k) < S := by
      simpa [cons, v₂] using rf₂.bound (v₁ (Fin.last k))
        (Finset.mem_image_of_mem v₁ (Finset.mem_univ (Fin.last k)))
    exact htle.trans_lt hltS

/-- **Exact Local Parameter-Closure Equivalence (`TFAE`):**
For every `B ≤ S_E` in any `OmegaRegular Ω`, parameter closure below `B`, single-roof `E 1`
closure below `B`, arbitrary-roof `FixedParam S_E` closure below `B`, and arbitrary-width
multi-parameter fixed-prefix closure below `B` are all equivalent in ZFC. -/
theorem paramClosedBelow_tfae (hreg : OmegaRegular Ω) {B : Ω}
    (hBS : B ≤ (iterCore hreg 1).1) :
    List.TFAE [
      ParamClosedBelow hreg B,
      E1ClosedBelow hreg B,
      FixedParamBelow hreg B,
      MultiFixedParamBelow hreg B
    ] := by
  tfae_have 1 → 3 := fixedParamBelow_of_paramClosedBelow hreg hBS
  tfae_have 3 → 4 := multiFixedParamBelow_of_fixedParamBelow hreg
  tfae_have 4 → 2 := e1ClosedBelow_of_multiFixedParamBelow hreg
  tfae_have 2 → 1 := paramClosedBelow_of_e1ClosedBelow hreg hBS
  tfae_finish

/-- Downward closure of `ParamClosedBelow`. -/
theorem paramClosedBelow_mono (hreg : OmegaRegular Ω) {A B : Ω} (hAB : A ≤ B)
    (hBS : B ≤ (iterCore hreg 1).1) (hB : ParamClosedBelow hreg B) :
    ParamClosedBelow hreg A := by
  have hFB : FixedParamBelow hreg B := fixedParamBelow_of_paramClosedBelow hreg hBS hB
  refine paramClosedBelow_of_e1ClosedBelow hreg (hAB.trans hBS) fun p hpA => ?_
  exact hFB p (hpA.trans_le hAB) (coreLimit hreg)
    (iterCore_le_core hreg (coreLimit_isCore hreg) 1)

/-- Cofinal-limit closure of `ParamClosedBelow` below `S_E`. -/
theorem paramClosedBelow_of_cofinal (hreg : OmegaRegular Ω) {B : Ω}
    (hBS : B ≤ (iterCore hreg 1).1)
    (hcof : ∀ a < B, ∃ D, a < D ∧ D ≤ B ∧ ParamClosedBelow hreg D) :
    ParamClosedBelow hreg B := by
  refine paramClosedBelow_of_e1ClosedBelow hreg hBS fun p hpB => ?_
  obtain ⟨D, hpD, hDB, hPD⟩ := hcof p hpB
  exact fixedParamBelow_of_paramClosedBelow hreg (hDB.trans hBS) hPD p hpD
    (coreLimit hreg) (iterCore_le_core hreg (coreLimit_isCore hreg) 1)

end LocalParamClosure

/-! ## Part 3: Width-1 `RelCut1` strictly sharpens `JointPinsOpusRestart` -/

section WidthOneRelCut

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Width-1 restriction (`n = 1, s = 1`) of `JointPinsOpusRestart.RelCut`. -/
def RelCut1 (D : Ω) : Prop :=
  ∀ (x y : ℕ → Ω), E 1 x y → y 0 < D → D ≤ y 1 →
    x 0 = y 0 ∧ ∀ w : Ω, y 0 < w → w < D →
      E 1 (cons w (fun _ => x 1)) (cons w (fun _ => y 1))

/-- Every `RelCut D` implies `RelCut1 D`. -/
theorem relCut1_of_relCut {D : Ω} (h : RelCut D) : RelCut1 D := by
  intro x y hE hy0 hy1
  obtain ⟨hfix, hrel⟩ := h 1 x y hE 1 le_rfl
    (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0]
      exact hy0) hy1
  refine ⟨hfix 0 Nat.zero_lt_one, fun w hlw hwD => ?_⟩
  have hr := hrel w (fun i hi => by
    have hi0 : i = 0 := by omega
    rw [hi0]
    exact hlw) hwD
  refine hr.congr (fun i hi => ?_) (fun i hi => ?_)
  · cases i with
    | zero => rfl
    | succ i' =>
      have : i' = 0 := by omega
      subst this; rfl
  · cases i with
    | zero => rfl
    | succ i' =>
      have : i' = 0 := by omega
      subst this; rfl

/-- `RelCut1 D` alone immediately yields `E1ClosedBelow D` for any `D ≤ S_E`. -/
theorem e1ClosedBelow_of_relCut1 (hreg : OmegaRegular Ω) {D : Ω}
    (hDS : D ≤ (iterCore hreg 1).1) (hR : RelCut1 D) :
    E1ClosedBelow hreg D := by
  intro p hpD
  have hbot : E 1 (cons (botElem hreg) (fun _ => (iterCore hreg 1).1))
                  (cons (botElem hreg) (fun _ => coreLimit hreg)) :=
    stageOne_E1_coreLimit_bot hreg
  rcases (botElem_le hreg p).eq_or_lt with hEq | hlt
  · rw [← hEq]; exact hbot
  · have hDC : D ≤ coreLimit hreg :=
      hDS.trans (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
    have hbot_lt_D : botElem hreg < D := hlt.trans hpD
    exact (hR _ _ hbot (by simpa [cons] using hbot_lt_D) (by simpa [cons] using hDC)).2
      p (by simpa [cons] using hlt) hpD

/-- **Sharp local `RelCut1` theorem (no `NoCross`, no `LimitOfTops`, no width `≥ 2`):**
For every `D ≤ S_E`, `RelCut1 D` already implies `ParamClosedBelow hreg D`. -/
theorem paramClosedBelow_of_relCut1 (hreg : OmegaRegular Ω) {D : Ω}
    (hDS : D ≤ (iterCore hreg 1).1) (hR : RelCut1 D) :
    ParamClosedBelow hreg D :=
  paramClosedBelow_of_e1ClosedBelow hreg hDS (e1ClosedBelow_of_relCut1 hreg hDS hR)

/-- **Strict sharpening of `JointPinsOpusRestart.leastTopParam_lt_stageOne_of_relCut`:**
`RelCut D` and `D ≤ S_E` alone imply `ParamClosedBelow hreg D`, without `NoCross D` or
`LimitOfTops D`. -/
theorem paramClosedBelow_of_relCut (hreg : OmegaRegular Ω) {D : Ω}
    (hDS : D ≤ (iterCore hreg 1).1) (hR : RelCut D) :
    ParamClosedBelow hreg D :=
  paramClosedBelow_of_relCut1 hreg hDS (relCut1_of_relCut hR)

/-- `RelCut1 S_E` suffices for `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_of_relCut1 (hreg : OmegaRegular Ω)
    (hR : RelCut1 (iterCore hreg 1).1) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  (stageOne_eq_coreLimit_iff_forall_E1 hreg).mpr
    (e1ClosedBelow_of_relCut1 hreg le_rfl hR)

/-- Cofinal `RelCut1` below `S_E` suffices for `S_E = C_E` (no `NoCross` or `LimitOfTops`). -/
theorem stageOne_eq_coreLimit_of_cofinal_relCut1 (hreg : OmegaRegular Ω)
    (hcof : ∀ a < (iterCore hreg 1).1, ∃ D, a < D ∧ D ≤ (iterCore hreg 1).1 ∧ RelCut1 D) :
    (iterCore hreg 1).1 = coreLimit hreg := by
  refine (stageOne_eq_coreLimit_iff_forall_E1 hreg).mpr fun p hp => ?_
  obtain ⟨D, hpD, hDS, hRD⟩ := hcof p hp
  exact e1ClosedBelow_of_relCut1 hreg hDS hRD p hpD

end WidthOneRelCut

/-! ## Part 4: Exact initial-segment anatomy of the least failing parameter `p* < S_E` -/

section LeastFailingParameter

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- When `S_E < C_E`, the set of failing parameters below `S_E` is nonempty. -/
theorem exists_failParam_of_stageOne_lt_coreLimit (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ p < (iterCore hreg 1).1, ¬ FixedParam (iterCore hreg 1).1 p := by
  by_contra hall
  push Not at hall
  have hE1 : ∀ p < (iterCore hreg 1).1,
      E 1 (cons p (fun _ => (iterCore hreg 1).1))
          (cons p (fun _ => coreLimit hreg)) :=
    fun p hp => hall p hp (coreLimit hreg) (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
  exact ne_of_lt hgap ((stageOne_eq_coreLimit_iff_forall_E1 hreg).mpr hE1)

/-- The unique least failing parameter `p* < S_E` when `S_E < C_E`. -/
noncomputable def leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) : Ω :=
  WellFounded.min wellFounded_lt
    {p : Ω | p < (iterCore hreg 1).1 ∧ ¬ FixedParam (iterCore hreg 1).1 p}
    (exists_failParam_of_stageOne_lt_coreLimit hreg hgap)

theorem leastFailParam_lt_stageOne (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    leastFailParam hreg hgap < (iterCore hreg 1).1 :=
  (WellFounded.min_mem wellFounded_lt _ (exists_failParam_of_stageOne_lt_coreLimit hreg hgap)).1

theorem leastFailParam_not_fixedParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ¬ FixedParam (iterCore hreg 1).1 (leastFailParam hreg hgap) :=
  (WellFounded.min_mem wellFounded_lt _ (exists_failParam_of_stageOne_lt_coreLimit hreg hgap)).2

theorem leastFailParam_not_E1 (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ¬ E 1 (cons (leastFailParam hreg hgap) (fun _ => (iterCore hreg 1).1))
          (cons (leastFailParam hreg hgap) (fun _ => coreLimit hreg)) := by
  intro hE1
  exact leastFailParam_not_fixedParam hreg hgap
    ((fixedParam_iff_at_core (coreLimit_isCore hreg)
      (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
      (leastFailParam_lt_stageOne hreg hgap)).mpr hE1)

theorem fixedParam_of_lt_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {q : Ω}
    (hq : q < leastFailParam hreg hgap) :
    FixedParam (iterCore hreg 1).1 q := by
  by_contra hnf
  exact WellFounded.not_lt_min wellFounded_lt
    {p : Ω | p < (iterCore hreg 1).1 ∧ ¬ FixedParam (iterCore hreg 1).1 p}
    (show q ∈ {p : Ω | p < (iterCore hreg 1).1 ∧ ¬ FixedParam (iterCore hreg 1).1 p} from
      ⟨hq.trans (leastFailParam_lt_stageOne hreg hgap), hnf⟩) hq

theorem botElem_lt_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    botElem hreg < leastFailParam hreg hgap := by
  refine lt_of_le_of_ne (botElem_le hreg _) fun heq => ?_
  exact leastFailParam_not_fixedParam hreg hgap (heq ▸ fixedParam_stageOne_bot hreg)

/-- **Exact initial-segment dichotomy:** when `S_E < C_E`, `FixedParam S_E q` holds iff `q < p*`
for every `q < S_E`. -/
theorem fixedParam_iff_lt_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {q : Ω} :
    FixedParam (iterCore hreg 1).1 q ↔ q < leastFailParam hreg hgap := by
  constructor
  · intro hfq
    by_contra hge
    exact leastFailParam_not_fixedParam hreg hgap (hfq.mono_left (not_lt.mp hge))
  · exact fixedParam_of_lt_leastFailParam hreg hgap

/-- `p*` is the exact upper boundary of `ParamClosedBelow`, `RelCut1`, `RelCut`, and `LowerCut`
below `S_E`: `ParamClosedBelow p*` holds, while all four fail for every `B ∈ (p*, S_E]`. -/
theorem paramClosedBelow_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ParamClosedBelow hreg (leastFailParam hreg hgap) :=
  paramClosedBelow_of_e1ClosedBelow hreg (leastFailParam_lt_stageOne hreg hgap).le
    (fun _ hq => fixedParam_of_lt_leastFailParam hreg hgap hq (coreLimit hreg)
      (iterCore_le_core hreg (coreLimit_isCore hreg) 1))

theorem not_paramClosedBelow_of_gt_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {B : Ω}
    (hB : leastFailParam hreg hgap < B) (hBS : B ≤ (iterCore hreg 1).1) :
    ¬ ParamClosedBelow hreg B := fun hP =>
  leastFailParam_not_fixedParam hreg hgap
    (fixedParamBelow_of_paramClosedBelow hreg hBS hP _ hB)

theorem not_relCut1_of_gt_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {B : Ω}
    (hB : leastFailParam hreg hgap < B) (hBS : B ≤ (iterCore hreg 1).1) :
    ¬ RelCut1 B := fun hR =>
  not_paramClosedBelow_of_gt_leastFailParam hreg hgap hB hBS
    (paramClosedBelow_of_relCut1 hreg hBS hR)

theorem not_relCut_of_gt_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {B : Ω}
    (hB : leastFailParam hreg hgap < B) (hBS : B ≤ (iterCore hreg 1).1) :
    ¬ RelCut B := fun hR =>
  not_relCut1_of_gt_leastFailParam hreg hgap hB hBS (relCut1_of_relCut hR)

theorem not_lowerCut_of_gt_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {B : Ω}
    (hB : leastFailParam hreg hgap < B) (hBS : B ≤ (iterCore hreg 1).1) :
    ¬ LowerCut B := fun hL =>
  not_relCut_of_gt_leastFailParam hreg hgap hB hBS (relCut_of_lowerCut hL)

end LeastFailingParameter

/-! ## Part 5: `ShiftIsoE` translation invariance of `FixedParam S_E` and absorption of `p*` -/

section ShiftIsoEAbsorption

private abbrev Ord0 := Ordinal.{0}

private lemma add_lt_stageOne_of_add_eq {D p : Ord0}
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1)
    (hp : p < (iterCore ordinal_omegaRegular 1).1) :
    D + p < (iterCore ordinal_omegaRegular 1).1 := by
  rw [← hDS]
  exact (add_lt_add_iff_left D).mpr hp

/-- **`ShiftIsoE` translation invariance of `FixedParam S_E`:**
If `ShiftIsoE D` and `D + S_E = S_E`, then `FixedParam S_E p ↔ FixedParam S_E (D + p)`
for every `p < S_E`. -/
theorem fixedParam_add_iff_of_shiftIsoE {D p : Ord0} (hD : ShiftIsoE D)
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1)
    (hp : p < (iterCore ordinal_omegaRegular 1).1) :
    FixedParam (iterCore ordinal_omegaRegular 1).1 p ↔
      FixedParam (iterCore ordinal_omegaRegular 1).1 (D + p) := by
  set S := (iterCore ordinal_omegaRegular 1).1
  set C := coreLimit ordinal_omegaRegular
  have hSC : S ≤ C := iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1
  have hS_pos : (0 : Ord0) < S := by
    have hb := botElem_lt_stageOne ordinal_omegaRegular
    exact lt_of_le_of_lt (_root_.zero_le) hb
  have hD_lt_S : D < S := by
    have h1 : D + 0 < D + S := (add_lt_add_iff_left D).mpr hS_pos
    rwa [add_zero, hDS] at h1
  have hDC : D + C = C := add_coreLimit_eq_of_shiftIsoE hD (hD_lt_S.trans_le hSC)
  have hDp_lt_S : D + p < S := add_lt_stageOne_of_add_eq hDS hp
  rw [fixedParam_iff_at_core (coreLimit_isCore _) hSC hp,
      fixedParam_iff_at_core (coreLimit_isCore _) hSC hDp_lt_S,
      ← hD 1 (cons p (fun _ => S)) (cons p (fun _ => C))]
  constructor <;> intro hE <;> refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
  · cases i with
    | zero => simp [cons]
    | succ i' =>
      have : i' = 0 := by omega
      subst this; simp [cons, hDS]
  · cases i with
    | zero => simp [cons]
    | succ i' =>
      have : i' = 0 := by omega
      subst this; simpa [cons, C] using hDC
  · cases i with
    | zero => simp [cons]
    | succ i' =>
      have : i' = 0 := by omega
      subst this; simp [cons, hDS]
  · cases i with
    | zero => simp [cons]
    | succ i' =>
      have : i' = 0 := by omega
      subst this; simpa [cons, C] using hDC.symm

/-- Any `D` with `ShiftIsoE D` and `D + S_E = S_E` satisfies `FixedParam S_E D`. -/
theorem fixedParam_of_shiftIsoE_add_stageOne {D : Ord0} (hD : ShiftIsoE D)
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1) :
    FixedParam (iterCore ordinal_omegaRegular 1).1 D := by
  have h0_lt : (0 : Ord0) < (iterCore ordinal_omegaRegular 1).1 :=
    lt_of_le_of_lt _root_.zero_le (botElem_lt_stageOne ordinal_omegaRegular)
  have hfp0 : FixedParam (iterCore ordinal_omegaRegular 1).1 (0 : Ord0) :=
    (fixedParam_stageOne_bot ordinal_omegaRegular).mono_left _root_.zero_le
  have h := (fixedParam_add_iff_of_shiftIsoE hD hDS h0_lt).mp hfp0
  simpa using h

/-- Iterating `D + S_E = S_E` over finite multiples `D * n`. -/
theorem mul_nat_add_stageOne_eq {D : Ord0}
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1) :
    ∀ n : ℕ, D * (n : Ord0) + (iterCore ordinal_omegaRegular 1).1 =
      (iterCore ordinal_omegaRegular 1).1
  | 0 => by simp
  | n + 1 => by
      have hmul : D * ((n + 1 : ℕ) : Ord0) = D * (n : Ord0) + D := by
        rw [Nat.cast_succ, mul_add_one]
      rw [hmul, add_assoc, hDS, mul_nat_add_stageOne_eq hDS n]

/-- Every finite multiple `D * n` satisfies `FixedParam S_E (D * n)` and `D * n < S_E`. -/
theorem fixedParam_mul_nat_of_shiftIsoE {D : Ord0} (hD : ShiftIsoE D)
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1)
    (n : ℕ) :
    FixedParam (iterCore ordinal_omegaRegular 1).1 (D * (n : Ord0)) :=
  fixedParam_of_shiftIsoE_add_stageOne (shiftIsoE_mul_nat hD n) (mul_nat_add_stageOne_eq hDS n)

/-- `D * ω ≤ S_E` and `ParamClosedBelow (D * ω)` whenever `ShiftIsoE D` and `D + S_E = S_E`. -/
theorem mul_omega_le_stageOne_of_shiftIsoE {D : Ord0}
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1) :
    D * ω ≤ (iterCore ordinal_omegaRegular 1).1 := by
  have hS_pos : (0 : Ord0) < (iterCore ordinal_omegaRegular 1).1 :=
    lt_of_le_of_lt _root_.zero_le (botElem_lt_stageOne ordinal_omegaRegular)
  have hlt : ∀ n : ℕ, D * (n : Ord0) < (iterCore ordinal_omegaRegular 1).1 := fun n => by
    have h1 : D * (n : Ord0) + 0 < D * (n : Ord0) + (iterCore ordinal_omegaRegular 1).1 :=
      (add_lt_add_iff_left _).mpr hS_pos
    rwa [add_zero, mul_nat_add_stageOne_eq hDS n] at h1
  rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup]
  exact ciSup_le fun n => (hlt n).le

theorem paramClosedBelow_mul_omega_of_shiftIsoE {D : Ord0} (hD : ShiftIsoE D)
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1) :
    ParamClosedBelow ordinal_omegaRegular (D * ω) := by
  refine paramClosedBelow_of_e1ClosedBelow ordinal_omegaRegular
    (mul_omega_le_stageOne_of_shiftIsoE hDS) fun p hp => ?_
  rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup] at hp
  obtain ⟨n, hpn⟩ := Ordinal.lt_iSup_iff.mp hp
  exact (fixedParam_mul_nat_of_shiftIsoE hD hDS n).mono_left hpn.le
    (coreLimit ordinal_omegaRegular) (iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1)

/-- **Absorption of `ShiftIsoE` shifts by `p*`:**
Whenever `S_E < C_E`, `ShiftIsoE D`, and `D + S_E = S_E`, we have `D + p* = p*` and `D * ω ≤ p*`. -/
theorem add_leastFailParam_eq_of_shiftIsoE
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {D : Ord0} (hD : ShiftIsoE D)
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1) :
    D + leastFailParam ordinal_omegaRegular hgap = leastFailParam ordinal_omegaRegular hgap := by
  set pstar := leastFailParam ordinal_omegaRegular hgap
  have hD_lt_pstar : D < pstar :=
    (fixedParam_iff_lt_leastFailParam ordinal_omegaRegular hgap).mp
      (fixedParam_of_shiftIsoE_add_stageOne hD hDS)
  refine le_antisymm ?_ le_add_self
  by_contra hlt
  have hpstar_lt : pstar < D + pstar := not_le.mp hlt
  let q : Ord0 := pstar - D
  have hDq : D + q = pstar := Ordinal.add_sub_cancel_of_le hD_lt_pstar.le
  have hq_lt : q < pstar := by
    rw [← add_lt_add_iff_left D, hDq]
    exact hpstar_lt
  have hfp_q : FixedParam (iterCore ordinal_omegaRegular 1).1 q :=
    fixedParam_of_lt_leastFailParam ordinal_omegaRegular hgap hq_lt
  have hfp_pstar : FixedParam (iterCore ordinal_omegaRegular 1).1 pstar := by
    rw [← hDq]
    exact (fixedParam_add_iff_of_shiftIsoE hD hDS
      (hq_lt.trans (leastFailParam_lt_stageOne ordinal_omegaRegular hgap))).mp hfp_q
  exact leastFailParam_not_fixedParam ordinal_omegaRegular hgap hfp_pstar

theorem mul_omega_le_leastFailParam_of_shiftIsoE
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {D : Ord0} (hD : ShiftIsoE D)
    (hDS : D + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1) :
    D * ω ≤ leastFailParam ordinal_omegaRegular hgap := by
  rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup]
  refine ciSup_le fun n => ?_
  exact ((fixedParam_iff_lt_leastFailParam ordinal_omegaRegular hgap).mp
    (fixedParam_mul_nat_of_shiftIsoE hD hDS n)).le

/-- **Local successor-shift absorption by `p*` (no `D + S_E = S_E` assumption needed!):**
For EVERY `D₀ < p*` with `ShiftIsoE (D₀ + 1)`, `(D₀ + 1) + p* = p*` and `(D₀ + 1) * ω ≤ p*`. -/
theorem add_succ_leastFailParam_eq_of_shiftIsoE
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    {D₀ : Ord0} (hD0 : D₀ < leastFailParam ordinal_omegaRegular hgap)
    (hS : ShiftIsoE (D₀ + 1)) :
    (D₀ + 1) + leastFailParam ordinal_omegaRegular hgap =
      leastFailParam ordinal_omegaRegular hgap ∧
    (D₀ + 1) * ω ≤ leastFailParam ordinal_omegaRegular hgap := by
  have hD0_lt_S : D₀ < (iterCore ordinal_omegaRegular 1).1 :=
    hD0.trans (leastFailParam_lt_stageOne ordinal_omegaRegular hgap)
  have hE1 : E 1 (cons D₀ (fun _ => (iterCore ordinal_omegaRegular 1).1))
                 (cons D₀ (fun _ => coreLimit ordinal_omegaRegular)) :=
    fixedParam_of_lt_leastFailParam ordinal_omegaRegular hgap hD0
      (coreLimit ordinal_omegaRegular)
      (iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1)
  have hDS : (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 =
      (iterCore ordinal_omegaRegular 1).1 :=
    add_stageOne_eq_of_shiftIsoE_and_E1 hD0_lt_S hS hE1
  exact ⟨add_leastFailParam_eq_of_shiftIsoE hgap hS hDS,
         mul_omega_le_leastFailParam_of_shiftIsoE hgap hS hDS⟩

/-- Concrete unconditional lower bounds on `p*` (when `S_E < C_E`): `ω ≤ p*` and `ω^2 ≤ p*`
(from `ShiftIsoE 1` and `ShiftIsoE (ω + 2)`). -/
theorem omega_sq_le_leastFailParam
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    ω ^ (2 : Ord0) ≤ leastFailParam ordinal_omegaRegular hgap := by
  have h2lt : (2 : Ord0) < ω := by
    simpa using Ordinal.natCast_lt_omega0 2
  have hDS : (ω + 1 + 1 : Ord0) + (iterCore ordinal_omegaRegular 1).1 =
      (iterCore ordinal_omegaRegular 1).1 := by
    have hlt : (ω + 1 + 1 : Ord0) < ω * ω := by
      have h1 : (ω : Ord0) * 2 < ω * ω :=
        (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono h2lt
      have h2 : (ω + 1 + 1 : Ord0) < ω * 2 := by
        rw [show (2 : Ord0) = 1 + 1 by norm_num, mul_add_one, mul_one, add_assoc]
        exact (add_lt_add_iff_left ω).mpr (by simpa [one_add_one_eq_two] using h2lt)
      exact h2.trans h1
    exact add_stageOne_eq_of_lt_omega_sq hlt
  have hmul := mul_omega_le_leastFailParam_of_shiftIsoE hgap shiftIsoE_omega_add_two hDS
  have hsq : ω ^ (2 : Ord0) ≤ (ω + 1 + 1 : Ord0) * ω := by
    rw [show (2 : Ord0) = ((2 : ℕ) : Ord0) by norm_num, Ordinal.opow_natCast, sq]
    exact mul_le_mul_left (le_self_add.trans le_self_add) ω
  exact hsq.trans hmul

end ShiftIsoEAbsorption

/-! ## Part 6: `R1Calculator` corroboration below `ε₀` (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero

/-- `R1Calculator.intervalCheck` checks (`by decide`) corroborating the shift-threshold
ordinals `0, 1, ω, ω + 2, ω^2` in pure `R₁`: `0 <₁ 1`, `ω ≤₁ ω + 2`, and `ω + 2 ≤₁ ω^2`
all fail, while `ω^2` is a fresh `R₁` limit wall. -/
theorem r1calc_shift_chain_check :
    intervalCheck ⟨oZero, by decide⟩ ⟨oOne, by decide⟩ = false ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaPlusTwo, by decide⟩ ⟨oOmegaSq, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsParamClosureEquiv

open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms noCross_core_iff_eq_stageOne
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms stageOne_eq_coreLimit_iff_noCross_coreLimit
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms stageOne_eq_coreLimit_iff_no_bot_E1_to_coreLimit
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms paramClosedBelow_tfae
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms paramClosedBelow_mono
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms paramClosedBelow_of_cofinal
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms relCut1_of_relCut
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms e1ClosedBelow_of_relCut1
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms paramClosedBelow_of_relCut1
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms paramClosedBelow_of_relCut
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms stageOne_eq_coreLimit_of_relCut1
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms stageOne_eq_coreLimit_of_cofinal_relCut1
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms leastFailParam_lt_stageOne
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms leastFailParam_not_fixedParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms leastFailParam_not_E1
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms botElem_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms fixedParam_iff_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms paramClosedBelow_leastFailParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms not_paramClosedBelow_of_gt_leastFailParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms not_relCut1_of_gt_leastFailParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms not_relCut_of_gt_leastFailParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms not_lowerCut_of_gt_leastFailParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms fixedParam_add_iff_of_shiftIsoE
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms fixedParam_of_shiftIsoE_add_stageOne
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms fixedParam_mul_nat_of_shiftIsoE
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms mul_omega_le_stageOne_of_shiftIsoE
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms paramClosedBelow_mul_omega_of_shiftIsoE
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms add_leastFailParam_eq_of_shiftIsoE
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms mul_omega_le_leastFailParam_of_shiftIsoE
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms add_succ_leastFailParam_eq_of_shiftIsoE
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms omega_sq_le_leastFailParam
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv in
#print axioms r1calc_shift_chain_check

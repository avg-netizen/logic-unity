import LogicUnity.CrossRepo.JointPinsStageOneBarriers
import LogicUnity.CrossRepo.JointPinsStageTwoTest
import LogicUnity.CrossRepo.JointPinsCutPrefixLowering
import LogicUnity.CrossRepo.JointPinsStageOneParamThreshold

/-!
# JOINTPINS (`E` side): a restart law that needs no pinning

`RelCut D` says that the structure restarts at `D`: every row whose roof is at least `D`

* fixes its coordinates below `D`, and
* stays a row when its part below `D` is replaced by any single point `w < D` lying above
  that part.

`NoCross D` says that no coordinate of a row crosses `D` upward (`x i < D → y i < D`).
At `S_E` this is `JointPinsStageTwoTest.E_lt_stageOne_iff`.

Main results (ZFC, any `OmegaRegular` well-order):

* `reflect_below_stageOne`: every finite set has an order- and row-preserving image below `S_E`
  (no parameters fixed).
* `leastTopParam_lt_stageOne_of_relCut`: if `RelCut D`, `NoCross D`, and least tops are cofinal
  below `D` with room above them (`LimitOfTops D`), then every demand with parameters below `D`
  has least top `< S_E`.  The proof is the soft argument of `A-R1590` with
  `reflect_below_stageOne` in the role of translation: the part of a realization at or above
  `D` is pulled below `S_E` together with one stand-in point `w` for the parameters, a least-top
  witness below `w` pushes the copy above the parameters, and the parameters are put back under
  the stand-in.  No pinning hypothesis is used.
* **`stageOne_eq_coreLimit_of_relCut`: `RelCut S_E → S_E = C_E`.**  The other two hypotheses hold
  at `S_E` unconditionally (`noCross_stageOne`, `limitOfTops_stageOne`).
* `stageOne_eq_coreLimit_iff_bot_rows`, `bot_rows_of_relCut`: the instances of `RelCut S_E` on
  the one family of rows `E 1 (⊥, S_E) (⊥, c)` are already equivalent to `S_E = C_E`.  So the
  hypothesis is sufficient, and on that family it is exactly the target.
-/

namespace LogicUnity.CrossRepo.JointPinsOpusRestart

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers (E_param_iter)

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The structure restarts at `D` (see the module docstring). -/
def RelCut (D : Ω) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → Ω), E n x y → ∀ s ≤ n, (∀ i < s, y i < D) → D ≤ y s →
    (∀ i < s, x i = y i) ∧
    ∀ w : Ω, (∀ i < s, y i < w) → w < D →
      E (n - s + 1) (cons w (fun j => x (s + j))) (cons w (fun j => y (s + j)))

/-- No coordinate of a row crosses `D` upward. -/
def NoCross (D : Ω) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → Ω), E n x y → ∀ i ≤ n, x i < D → y i < D

/-- Least tops are cofinal below `D`, each with a point strictly between it and `D`. -/
def LimitOfTops (D : Ω) : Prop :=
  ∀ a < D, ∃ t w : Ω, (∃ (k : ℕ) (Dt : PosDemand (k + 1)), LeastTop Dt t) ∧ a ≤ t ∧ t < w ∧ w < D

/-- `S_E` admits no upward crossing. -/
theorem noCross_stageOne (hreg : OmegaRegular Ω) : NoCross (iterCore hreg 1).1 :=
  fun _ _ _ hE i hi hx => (JointPinsStageTwoTest.E_lt_stageOne_iff hreg hE hi).mp hx

theorem leastTop_lt_stageOne (hreg : OmegaRegular Ω) {k : ℕ} {Dt : PosDemand (k + 1)} {t : Ω}
    (ht : LeastTop Dt t) : t < (iterCore hreg 1).1 := by
  have : t ∈ Set.Iio (iterCore hreg 1).1 := by
    rw [Iio_iterCore_one_eq_leastTops hreg]
    exact Set.mem_iUnion.mpr ⟨⟨k, Dt⟩, t, ht, le_rfl⟩
  exact this

/-- Least tops are cofinal below `S_E`, and `S_E` is not a successor. -/
theorem limitOfTops_stageOne (hreg : OmegaRegular Ω) : LimitOfTops (iterCore hreg 1).1 := by
  intro a ha
  have hmem : a ∈ Set.Iio (iterCore hreg 1).1 := ha
  rw [Iio_iterCore_one_eq_leastTops hreg] at hmem
  obtain ⟨⟨k, Dt⟩, t, ht, hat⟩ := Set.mem_iUnion.mp hmem
  have htS := leastTop_lt_stageOne hreg ht
  have hnc := JointPinsStageTwoTest.stageOne_not_covBy hreg t
  have : ∃ w, t < w ∧ w < (iterCore hreg 1).1 := by
    by_contra hno
    push Not at hno
    exact hnc ⟨htS, fun c htc hcS => (hno c htc).not_gt hcS⟩
  obtain ⟨w, htw, hwS⟩ := this
  exact ⟨t, w, ⟨k, Dt, ht⟩, hat, htw, hwS⟩

theorem le_stageOne_of_limitOfTops (hreg : OmegaRegular Ω) {D : Ω} (h : LimitOfTops D) :
    D ≤ (iterCore hreg 1).1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, w, ⟨k, Dt, ht⟩, hat, -, -⟩ := h _ hlt
  exact (hat.trans_lt (leastTop_lt_stageOne hreg ht)).false

/-- **Every finite set has a row-preserving image below `S_E`.** -/
theorem reflect_below_stageOne (hreg : OmegaRegular Ω) (G : Finset Ω) :
    ∃ g : Ω → Ω, (∀ p ∈ G, ∀ q ∈ G, p < q → g p < g q) ∧
      (∀ p ∈ G, g p < (iterCore hreg 1).1) ∧
      ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ G ∧ v i ∈ G) → E m (g ∘ u) (g ∘ v) := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, by simp, by simp, fun m u v hE inG => absurd (inG 0 (Nat.zero_le _)).1 (by simp)⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  let e : Fin (k + 1) ↪o Ω := G.orderEmbOfFin hk
  have memG (i : Fin (k + 1)) : e i ∈ G := Finset.orderEmbOfFin_mem G hk i
  have surjG : ∀ p ∈ G, ∃ i : Fin (k + 1), e i = p := by
    intro p hp
    have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
    exact hmem
  let DG : PosDemand (k + 1) :=
    Finset.univ.filter (fun r : RowReq (k + 1) =>
      E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
        (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
  have realE : JointPinsCoreLocation.Realizes DG e :=
    ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
  obtain ⟨t, ht⟩ := exists_leastTop ⟨e, realE⟩
  obtain ⟨w, hw, hwt⟩ := ht.1
  have htS := leastTop_lt_stageOne hreg ht
  let h : Ω → Ω := fun p => if hp : p ∈ G then w (surjG p hp).choose else p
  have he (i : Fin (k + 1)) : h (e i) = w i := by
    have hp : e i ∈ G := memG i
    simp only [h, dif_pos hp]
    rw [e.injective (surjG (e i) hp).choose_spec]
  have hmonoG : ∀ p ∈ G, ∀ q ∈ G, p < q → h p < h q := by
    intro p hp q hq pq
    obtain ⟨i, rfl⟩ := surjG p hp
    obtain ⟨j, rfl⟩ := surjG q hq
    rw [he i, he j]
    exact hw.1 (e.strictMono.lt_iff_lt.mp pq)
  refine ⟨h, hmonoG, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := surjG p hp
    rw [he i]
    exact ((hw.1.monotone (Fin.le_last i)).trans_eq hwt).trans_lt htS
  · intro m u v hE inG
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
    refine (hw.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
    · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
      rw [← eφ i hi, he]
    · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
      rw [← eψ i hi, he]

/-- Splice: a row with a fixed prefix `x 0 < … < x (s-1)` below a stand-in `g w` whose suffix,
headed by `g w`, is a row, is itself a row once the stand-in is dropped. -/
theorem splice {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) {x y : ℕ → Ω} {c : Ω}
    (hfix : ∀ i < s, x i = y i) (hmono : ∀ i j, i < j → j < s → x i < x j)
    (hlt : ∀ i < s, x i < c)
    (hE : E (n - s + 1) (cons c (fun j => x (s + j))) (cons c (fun j => y (s + j)))) :
    E n x y := by
  let U : ℕ → Ω := fun i => if i < s then x i else cons c (fun j => x (s + j)) (i - s)
  let V : ℕ → Ω := fun i => if i < s then y i else cons c (fun j => y (s + j)) (i - s)
  have hUV : E (s + (n - s + 1)) U V := by
    refine E_param_iter s (n - s + 1) U V (fun i hi => ?_) (fun i j hij hj => ?_)
      (fun i hi => ?_) ?_
    · simp only [U, V, if_pos hi]; exact hfix i hi
    · simp only [U, if_pos (hij.trans hj), if_pos hj]; exact hmono i j hij hj
    · simp only [U, if_pos hi, lt_irrefl, if_false, Nat.sub_self]; exact hlt i hi
    · refine hE.congr (fun j _ => ?_) (fun j _ => ?_)
      · simp only [U, show ¬ j + s < s by omega, if_false, show j + s - s = j by omega]
      · simp only [V, show ¬ j + s < s by omega, if_false, show j + s - s = j by omega]
  let φ : ℕ → ℕ := fun i => if i < s then i else i + 1
  have hres := hUV.restrict (m := n) (φ := φ)
    (by intro i j hij hj; simp only [φ]; split_ifs <;> omega)
    (by simp [φ, hs]) (by simp only [φ]; split_ifs <;> omega)
  refine hres.congr (fun i hi => ?_) (fun i hi => ?_)
  · by_cases his : i < s
    · simp [Function.comp_apply, φ, U, his]
    · have h1 : ¬ i + 1 < s := by omega
      have h2 : i + 1 - s = (i - s) + 1 := by omega
      simp only [Function.comp_apply, φ, U, if_neg his, if_neg h1, h2, cons]
      congr 1; omega
  · by_cases his : i < s
    · simp [Function.comp_apply, φ, V, his]
    · have h1 : ¬ i + 1 < s := by omega
      have h2 : i + 1 - s = (i - s) + 1 := by omega
      simp only [Function.comp_apply, φ, V, if_neg his, if_neg h1, h2, cons]
      congr 1; omega

/-- **Restart law.**  Under `RelCut D`, `NoCross D` and `LimitOfTops D`, every realizable demand
with parameters below `D` has its least top below `S_E`.  No pinning hypothesis. -/
theorem leastTopParam_lt_stageOne_of_relCut (hreg : OmegaRegular Ω) {D : Ω}
    (hD : RelCut D) (hnc : NoCross D) (hlim : LimitOfTops D) (hbot : ∃ x₀ : Ω, x₀ < D)
    {k : ℕ} (q : ParamDemand D (k + 1)) {T : Ω} (hT : LeastTopParam q T) :
    T < (iterCore hreg 1).1 := by
  classical
  set S := (iterCore hreg 1).1
  have hDS : D ≤ S := le_stageOne_of_limitOfTops hreg hlim
  obtain ⟨v, ⟨hvR, hvP⟩, hvT⟩ := hT.1
  obtain ⟨x₀, hx₀⟩ := hbot
  let V : Finset Ω := Finset.univ.image v
  have hvV (i : Fin (k + 1)) : v i ∈ V := Finset.mem_image_of_mem v (Finset.mem_univ i)
  let L : Finset Ω := insert x₀ (V.filter (· < D))
  have hLne : L.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
  let a : Ω := L.max' hLne
  have haD : a < D := by
    have hmem := L.max'_mem hLne
    rcases Finset.mem_insert.mp hmem with h | h
    · show L.max' hLne < D
      rw [h]; exact hx₀
    · exact (Finset.mem_filter.mp h).2
  have hle_a : ∀ i, v i < D → v i ≤ a := fun i hi =>
    L.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvV i, hi⟩))
  obtain ⟨t, w, ⟨kt, Dt, htLT⟩, hat, htw, hwD⟩ := hlim a haD
  obtain ⟨vt, hvt, hvtt⟩ := htLT.1
  let Wt : Finset Ω := Finset.univ.image vt
  have hvtW (i : Fin (kt + 1)) : vt i ∈ Wt := Finset.mem_image_of_mem vt (Finset.mem_univ i)
  let H : Finset Ω := V.filter (D ≤ ·)
  let G : Finset Ω := insert w (Wt ∪ H)
  have hwG : w ∈ G := Finset.mem_insert_self _ _
  have hWG {p} (hp : p ∈ Wt) : p ∈ G := Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
  have hHG {p} (hp : p ∈ H) : p ∈ G := Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)
  have hvH (i : Fin (k + 1)) (hi : D ≤ v i) : v i ∈ G := hHG (Finset.mem_filter.mpr ⟨hvV i, hi⟩)
  obtain ⟨g, gmono, gS, gkeep⟩ := reflect_below_stageOne hreg G
  -- the least-top witness pushes the stand-in above the parameters
  have hgt : t ≤ g t := by
    have hreal : JointPinsCoreLocation.Realizes Dt (g ∘ vt) :=
      hvt.map (fun i => hWG (hvtW i)) gmono gkeep
    have := htLT.2 (g ∘ vt) hreal
    simpa [Function.comp_apply, hvtt] using this
  have htG : t ∈ G := hvtt ▸ hWG (hvtW (Fin.last kt))
  have hagw : a < g w := hat.trans_lt (hgt.trans_lt (gmono t htG w hwG htw))
  have hwH : ∀ i, D ≤ v i → g w < g (v i) := fun i hi =>
    gmono w hwG (v i) (hvH i hi) (hwD.trans_le hi)
  let φ : Ω → Ω := fun p => if p < D then p else g p
  have hφlo {p} (hp : p < D) : φ p = p := if_pos hp
  have hφhi {p} (hp : D ≤ p) : φ p = g p := if_neg (not_lt.mpr hp)
  have hreal : RealizesParam q (φ ∘ v) := by
    refine ⟨⟨fun i j hij => ?_, fun r hr => ?_⟩, fun i p hip => ?_⟩
    · have hvij := hvR.1 hij
      simp only [Function.comp_apply]
      rcases lt_or_ge (v j) D with hj | hj
      · rw [hφlo hj, hφlo (hvij.trans hj)]; exact hvij
      · rw [hφhi hj]
        rcases lt_or_ge (v i) D with hi | hi
        · rw [hφlo hi]; exact (hle_a i hi).trans_lt (hagw.trans (hwH j hj))
        · rw [hφhi hi]; exact gmono _ (hvH i hi) _ (hvH j hj) hvij
    · -- one row of the demand
      set n := r.1.1
      let d0 : Fin (k + 1) := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩
      let X : ℕ → Ω := padIdx v (v d0) r.2.1
      let Y : ℕ → Ω := padIdx v (v d0) r.2.2
      have hE : E n X Y := hvR.2 r hr
      have hXv (i : ℕ) (hi : i ≤ n) : X i = v (r.2.1 ⟨i, Nat.lt_succ_of_le hi⟩) := by
        simp [X, padIdx, show i < r.1.1 + 1 by omega]
      have hYv (i : ℕ) (hi : i ≤ n) : Y i = v (r.2.2 ⟨i, Nat.lt_succ_of_le hi⟩) := by
        simp [Y, padIdx, show i < r.1.1 + 1 by omega]
      suffices hgoal : E n (φ ∘ X) (φ ∘ Y) by
        refine hgoal.congr (fun i hi => ?_) (fun i hi => ?_)
        · simp [X, padIdx, show i < r.1.1 + 1 by omega]
        · simp [Y, padIdx, show i < r.1.1 + 1 by omega]
      have hYle (i : ℕ) (hi : i ≤ n) : Y i ≤ Y n := by
        rcases hi.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (hE.shape.right i n hlt le_rfl).le
      rcases lt_or_ge (Y n) D with htop | htop
      · -- the whole row lies below `D`
        refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
        · exact (hφlo (((hE.shape.le i hi).trans (hYle i hi)).trans_lt htop)).symm
        · exact (hφlo ((hYle i hi).trans_lt htop)).symm
      · -- the row reaches `D`
        have hex : ∃ i, D ≤ Y i := ⟨n, htop⟩
        let s := Nat.find hex
        have hsn : s ≤ n := Nat.find_min' hex htop
        have hlow : ∀ i < s, Y i < D := fun i hi => not_le.mp (Nat.find_min hex hi)
        have hYs : D ≤ Y s := Nat.find_spec hex
        have hYhi : ∀ i, s ≤ i → i ≤ n → D ≤ Y i := by
          intro i hsi hin
          rcases hsi.eq_or_lt with rfl | hlt
          · exact hYs
          · exact hYs.trans (hE.shape.right s i hlt hin).le
        have hXhi : ∀ i, s ≤ i → i ≤ n → D ≤ X i := by
          intro i hsi hin
          by_contra hx
          exact (not_lt.mpr (hYhi i hsi hin)) (hnc n X Y hE i hin (not_le.mp hx))
        obtain ⟨hfix, hrel⟩ := hD n X Y hE s hsn hlow hYs
        have hXG (i : ℕ) (hsi : s ≤ i) (hin : i ≤ n) : X i ∈ G := by
          rw [hXv i hin]; exact hvH _ (hXv i hin ▸ hXhi i hsi hin)
        have hYG (i : ℕ) (hsi : s ≤ i) (hin : i ≤ n) : Y i ∈ G := by
          rw [hYv i hin]; exact hvH _ (hYv i hin ▸ hYhi i hsi hin)
        rcases Nat.eq_zero_or_pos s with hs0 | hs0
        · -- no coordinate below `D`
          have hrow := gkeep n X Y hE (fun i hi =>
            ⟨hXG i (by omega) hi, hYG i (by omega) hi⟩)
          refine hrow.congr (fun i hi => ?_) (fun i hi => ?_)
          · exact (hφhi (hXhi i (by omega) hi)).symm
          · exact (hφhi (hYhi i (by omega) hi)).symm
        · -- a fixed prefix below `D`, the rest pulled below `S_E` under the stand-in `w`
          have hYa : ∀ i < s, Y i ≤ a := by
            intro i hi
            have hin : i ≤ n := by omega
            have := hle_a (r.2.2 ⟨i, Nat.lt_succ_of_le hin⟩) (hYv i hin ▸ hlow i hi)
            rwa [← hYv i hin] at this
          have hrw := hrel w (fun i hi => (hYa i hi).trans_lt (hat.trans_lt htw)) hwD
          have hinG : ∀ i ≤ n - s + 1, cons w (fun j => X (s + j)) i ∈ G ∧
              cons w (fun j => Y (s + j)) i ∈ G := by
            intro i hi
            rcases i with _ | i
            · exact ⟨hwG, hwG⟩
            · exact ⟨hXG (s + i) (by omega) (by omega), hYG (s + i) (by omega) (by omega)⟩
          have hg := gkeep _ _ _ hrw hinG
          have hg' : E (n - s + 1) (cons (g w) (fun j => g (X (s + j))))
              (cons (g w) (fun j => g (Y (s + j)))) :=
            hg.congr (fun i _ => by rcases i with _ | i <;> rfl)
              (fun i _ => by rcases i with _ | i <;> rfl)
          have hsp := splice (x := fun i => if i < s then X i else g (X i))
            (y := fun i => if i < s then Y i else g (Y i)) (c := g w) hs0 hsn
            (fun i hi => by simp only [if_pos hi]; exact hfix i hi)
            (fun i j hij hj => by
              simp only [if_pos (hij.trans hj), if_pos hj]
              exact hE.shape.left i j hij (by omega))
            (fun i hi => by
              simp only [if_pos hi]
              rw [hfix i hi]; exact (hYa i hi).trans_lt hagw)
            (hg'.congr (fun i _ => by
                rcases i with _ | i
                · rfl
                · simp [cons, show ¬ s + i < s by omega])
              (fun i _ => by
                rcases i with _ | i
                · rfl
                · simp [cons, show ¬ s + i < s by omega]))
          refine hsp.congr (fun i hi => ?_) (fun i hi => ?_)
          · by_cases his : i < s
            · simp only [if_pos his, Function.comp_apply]
              rw [hfix i his]; exact (hφlo (hlow i his)).symm
            · simp only [if_neg his, Function.comp_apply]
              exact (hφhi (hXhi i (not_lt.mp his) hi)).symm
          · by_cases his : i < s
            · simp only [if_pos his, Function.comp_apply]
              exact (hφlo (hlow i his)).symm
            · simp only [if_neg his, Function.comp_apply]
              exact (hφhi (hYhi i (not_lt.mp his) hi)).symm
    · have hvi : v i = p.1 := hvP i p hip
      simp only [Function.comp_apply, hvi]
      exact hφlo p.2
  have hTle : T ≤ φ (v (Fin.last k)) := hT.2 (φ ∘ v) hreal
  refine hTle.trans_lt ?_
  rcases lt_or_ge (v (Fin.last k)) D with h | h
  · rw [hφlo h]; exact h.trans_le hDS
  · rw [hφhi h]; exact gS _ (hvH _ h)

/-- **The restart law at `S_E` itself.**  If the structure restarts at `S_E`, then `S_E = C_E`.
ZFC, any `OmegaRegular` well-order. -/
theorem stageOne_eq_coreLimit_of_relCut (hreg : OmegaRegular Ω)
    (hD : RelCut (iterCore hreg 1).1) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  (stageOne_eq_coreLimit_iff_param_closed hreg).mpr fun _ q _ ht =>
    leastTopParam_lt_stageOne_of_relCut hreg hD (noCross_stageOne hreg)
      (limitOfTops_stageOne hreg) ⟨botElem hreg, JointPinsStageTwoTest.stageOne_ne_bot hreg⟩ q ht

/-- Restart points cofinal below a point that has least tops cofinal below it also close it:
each restart point `D` closes its own parameters. -/
theorem stageOne_eq_coreLimit_of_cofinal_relCut (hreg : OmegaRegular Ω)
    (hcof : ∀ β < (iterCore hreg 1).1, ∃ D, β < D ∧ RelCut D ∧ NoCross D ∧ LimitOfTops D) :
    (iterCore hreg 1).1 = coreLimit hreg := by
  classical
  refine (stageOne_eq_coreLimit_iff_param_closed hreg).mpr fun k q T hT => ?_
  -- all parameters lie below some restart point
  let P : Finset Ω := Finset.univ.biUnion fun i =>
    match q.1 i with
    | none => ∅
    | some p => {p.1}
  have hP : ∀ p ∈ P, p < (iterCore hreg 1).1 := by
    intro p hp
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
    revert hi
    cases hq : q.1 i with
    | none => simp
    | some p' => simp only [Finset.mem_singleton]; rintro rfl; exact p'.2
  let β : Ω := (insert (botElem hreg) P).max' ⟨_, Finset.mem_insert_self _ _⟩
  have hβ : β < (iterCore hreg 1).1 := by
    have hmem := (insert (botElem hreg) P).max'_mem ⟨_, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.mp hmem with h | h
    · show (insert (botElem hreg) P).max' _ < _
      rw [h]; exact JointPinsStageTwoTest.stageOne_ne_bot hreg
    · exact hP _ h
  obtain ⟨D, hβD, hD, hnc, hlim⟩ := hcof β hβ
  have hpD : ∀ i p, q.1 i = some p → p.1 < D := by
    intro i p hip
    have : p.1 ∈ P := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hip]⟩
    exact ((insert (botElem hreg) P).le_max' _ (Finset.mem_insert_of_mem this)).trans_lt hβD
  let qD : ParamDemand D (k + 1) :=
    (fun i => match h : q.1 i with
      | none => none
      | some p => some ⟨p.1, hpD i p h⟩, q.2)
  have hreal : ∀ v, RealizesParam q v ↔ RealizesParam qD v := by
    intro v
    constructor
    · rintro ⟨hv, hp⟩
      refine ⟨hv, fun i p' hp' => ?_⟩
      simp only [qD] at hp'
      split at hp'
      · cases hp'
      · rename_i p hq
        have := Option.some.inj hp'
        rw [← this]
        exact hp i p hq
    · rintro ⟨hv, hp⟩
      refine ⟨hv, fun i p hq => ?_⟩
      have hp' : qD.1 i = some ⟨p.1, hpD i p hq⟩ := by
        dsimp only [qD]
        split
        · simp_all
        · rename_i p' heq'
          have hpeq : p' = p := Option.some.inj (heq'.symm.trans hq)
          subst hpeq
          rfl
      exact hp i ⟨p.1, hpD i p hq⟩ hp'
  have hTD : LeastTopParam qD T :=
    ⟨let ⟨v, hv, hvt⟩ := hT.1; ⟨v, (hreal v).mp hv, hvt⟩, fun v hv => hT.2 v ((hreal v).mpr hv)⟩
  exact leastTopParam_lt_stageOne_of_relCut hreg hD hnc hlim
    ⟨botElem hreg, (botElem_le hreg β).trans_lt hβD⟩ qD hTD

/-- The instances of `RelCut S_E` on the rows `E 1 (⊥, S_E) (⊥, c)`. -/
def BotRows (hreg : OmegaRegular Ω) : Prop :=
  ∀ c : Ω, E 1 (cons (botElem hreg) (fun _ => (iterCore hreg 1).1)) (cons (botElem hreg) (fun _ => c)) →
    ∀ w : Ω, botElem hreg < w → w < (iterCore hreg 1).1 →
      E 1 (cons w (fun _ => (iterCore hreg 1).1)) (cons w (fun _ => c))

theorem bot_rows_of_relCut (hreg : OmegaRegular Ω) (hD : RelCut (iterCore hreg 1).1) :
    BotRows hreg := by
  intro c hrow w hbw hwS
  have hSc : (iterCore hreg 1).1 ≤ c := by simpa [cons] using hrow.shape.le 1 le_rfl
  obtain ⟨-, hrel⟩ := hD 1 _ _ hrow 1 le_rfl
    (fun i hi => by obtain rfl : i = 0 := by omega
                    simpa [cons] using JointPinsStageTwoTest.stageOne_ne_bot hreg)
    (by simpa [cons] using hSc)
  have h := hrel w (fun i hi => by obtain rfl : i = 0 := by omega
                                   simpa [cons] using hbw) hwS
  refine h.congr (fun i hi => ?_) (fun i hi => ?_)
  · rcases i with _ | i
    · rfl
    · show cons _ _ (1 + i) = _
      rw [Nat.add_comm]; rfl
  · rcases i with _ | i
    · rfl
    · show cons _ _ (1 + i) = _
      rw [Nat.add_comm]; rfl

/-- **On the rows `E 1 (⊥, S_E) (⊥, c)` the restart condition is exactly the target.** -/
theorem stageOne_eq_coreLimit_iff_bot_rows (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔ BotRows hreg := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  constructor
  · intro heq c hrow w _ hwS
    have hSc : (iterCore hreg 1).1 ≤ c := by simpa [cons] using hrow.shape.le 1 le_rfl
    have hcore : Core (iterCore hreg 1).1 := heq ▸ coreLimit_isCore hreg
    have hreach : Reach (iterCore hreg 1).1 c := by
      rcases hSc.eq_or_lt with h | h
      · rw [← h]; exact JointPinsCoreHardWalls.reach_refl _
      · exact hcore c h
    exact hreach.param (p := w) hwS
  · intro hbot
    refine (JointPinsStageOneParamThreshold.stageOne_eq_coreLimit_iff_forall_E1 hreg).mpr
      fun p hp => ?_
    have hrow := JointPinsStageOneParamThreshold.stageOne_E1_coreLimit_bot hreg
    rcases (botElem_le hreg p).eq_or_lt with h | h
    · rw [← h]; exact hrow
    · exact hbot _ hrow p h hp

/-- **The stand-in must lie strictly below the restart point.**  If `B` reaches `c` and `b` is
the successor of `B` below `c`, then for every `p < B` the row `E 1 (p, b) (p, c)` holds, while
`E 1 (B, b) (B, c)` fails.  So "replace the low part by `B` itself" is false at every reach
source, in particular at `S_E` whenever `S_E = C_E`; `RelCut` uses stand-ins `w < B`. -/
theorem relativize_at_reach_source_fails {B b c p : Ω} (hreach : Reach B c) (hBb : B ⋖ b)
    (hbc : b < c) (hp : p < B) :
    E 1 (cons p (fun _ => b)) (cons p (fun _ => c)) ∧
      ¬ E 1 (cons B (fun _ => b)) (cons B (fun _ => c)) := by
  classical
  constructor
  · refine unfold_E.mpr ⟨⟨fun i j hij hj => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩,
      fun F low => ?_⟩
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact hp.trans hBb.lt
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact hp.trans (hBb.lt.trans hbc)
    · rcases i with _ | i
      · exact le_rfl
      · exact hbc.le
    · obtain ⟨f, rf⟩ := hreach.respond F low
      refine ⟨f, rf.mono, fun q hq hqp => rf.fix q hq (hqp.trans hp), fun i hi hyF => ?_,
        fun q hq => (rf.bound q hq).trans hBb.lt, rf.keep⟩
      rcases i with _ | i
      · exact rf.fix p hyF hp
      · exact absurd (low _ hyF) (lt_irrefl _)
  · intro hE
    have hBF : ∀ q ∈ ({B, b} : Finset Ω), q < (cons B (fun _ => c)) 1 := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hBb.lt.trans hbc
      · rw [Finset.mem_singleton.mp hq]; exact hbc
    obtain ⟨f, rf⟩ := hE.respond {B, b} hBF
    have hfB : f B = B := rf.pin 0 (Nat.zero_le _) (by simp [cons])
    have h1 : f B < f b := rf.mono B (by simp) b (by simp) hBb.lt
    have h2 : f b < b := rf.bound b (by simp)
    rw [hfB] at h1
    exact hBb.2 h1 h2

end LogicUnity.CrossRepo.JointPinsOpusRestart

open LogicUnity.CrossRepo.JointPinsOpusRestart in
#print axioms reflect_below_stageOne
open LogicUnity.CrossRepo.JointPinsOpusRestart in
#print axioms splice
open LogicUnity.CrossRepo.JointPinsOpusRestart in
#print axioms leastTopParam_lt_stageOne_of_relCut
open LogicUnity.CrossRepo.JointPinsOpusRestart in
#print axioms stageOne_eq_coreLimit_of_relCut
open LogicUnity.CrossRepo.JointPinsOpusRestart in
#print axioms stageOne_eq_coreLimit_of_cofinal_relCut
open LogicUnity.CrossRepo.JointPinsOpusRestart in
#print axioms stageOne_eq_coreLimit_iff_bot_rows
open LogicUnity.CrossRepo.JointPinsOpusRestart in
#print axioms bot_rows_of_relCut
open LogicUnity.CrossRepo.JointPinsOpusRestart in
#print axioms relativize_at_reach_source_fails

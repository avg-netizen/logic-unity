import LogicUnity.CrossRepo.JointPinsCore
import LogicUnity.CrossRepo.JointPinsStrength
import LogicUnity.CrossRepo.RnIndexCalibrationCore
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# JOINTPINS: Hard-wall / `lh_E` structure of `C_E`, `LeastTop` / width-0 least copies, and small-ordinal calibration of `E`

Active `ROADMAP.md` target `JOINTPINS` (continuing A-R1514 `JointPinsCore` and
`JointPinsCoreLocation`). All results are unconditional in ZFC (no normal measure
or large-cardinal hypothesis).

Main results:
1. **Right-limit closure & `lh_E` existence (`reach_right_limit`, `not_core_iff_exists_lh`,
   `lh_lt_of_core`)**: `Reach := E 0` is right-limit closed, so `¬ Core a` holds iff
   `{z | Reach a z}` has a greatest element `lh_E a`, and for any core point `c`,
   `a < c → ¬ Core a → lh_E a < c`.
2. **Exact hard-wall / `Min1E` structure of `C_E` (`hardWallE_iff_lh_min1E`,
   `min1E_of_least_core`, `hardWallE_cofinal_in_least_core`, `min1E_of_limit_hardWalls`)**:
   `HardWallE H ↔ ∃ κ, Min1E κ ∧ IsGreatest {z | Reach κ z} H`; the least core point `C_E`
   is `Min1E` and is a limit of `HardWallE`s (`HardWallE`s are cofinal in `C_E`).
3. **Finite positive `E`-demands (`leastTop_is_hardWallE`, `leastTopParam_rel_hardWallE`,
   `widthZero_pointwiseLeast`, `sTop_dichotomy`)**: Every unparameterized `LeastTop` is a
   `HardWallE`, every parameterized `LeastTopParam` above `a` is a relative hard wall above `a`,
   every realizable width-0 (`Reach`-only) positive demand has a unique pointwise-least copy,
   and if `S_top < C_E` then `lh_E S_top < C_E` is a `HardWallE` strictly above all
   unparameterized `LeastTop`s.
4. **Small-ordinal calibration of `JointPins.E` on `Ordinal.{0}` (`fin_no_move`,
   `reach_omega_succ`, `not_reach_omega_add_two`, `lh_omega`, `not_tri_omega`,
   `tri_start_limit_reach`, `reachPairDemand_pointwiseLeast`, `omega_add_one_lt_core`)**:
   No row of `E` of any width moves a finite ordinal; `lh_E n = n` for all `n : ℕ`;
   `lh_E ω = ω + 1` (with explicit `PointwiseLeast` demand witness `![ω, ω + 1]`);
   `¬ Tri ω (ω + 1) (ω + 2)` (separating `JointPins.Tri` from `RecursiveTriples.T`);
   every `Tri a b c` has `a` a limit of `Reach`-sources of `a` (hence `¬ Min1E a`);
   and `ω + 1 < c` for every `Core c`.
-/

namespace LogicUnity.CrossRepo.JointPinsCoreHardWalls

open LogicUnity.CrossRepo.JointPins
open Ordinal
open scoped Ordinal

section GeneralReach

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

theorem reach_refl (a : Ω) : Reach a a :=
  E.refl (by intro i j ij j0; omega)

theorem reach_trans {a b c : Ω} (h1 : Reach a b) (h2 : Reach b c) : Reach a c :=
  E.comp h1 h2

theorem reach_le {a b : Ω} (h : Reach a b) : a ≤ b :=
  h.shape.le 0 le_rfl

/-- **Right-limit closure of `Reach` (`E 0`).** If `L` has no immediate predecessor
above `a` and `Reach a w` holds for every `w ∈ [a, L)`, then `Reach a L`. -/
theorem reach_right_limit {a L : Ω} (aL : a < L)
    (hlim : ∀ w < L, ∃ w', w < w' ∧ w' < L)
    (h : ∀ w, a ≤ w → w < L → Reach a w) : Reach a L := by
  classical
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => aL.le⟩, fun F low => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨id, by simp, by simp, by simp, by simp, by
      intro m u v old inF
      exact False.elim (Finset.notMem_empty _ (inF 0 (Nat.zero_le _)).1)⟩
  · let m := max a (F.max' hF)
    have hmL : m < L := max_lt aL (low _ (Finset.max'_mem F hF))
    obtain ⟨w, mw, wL⟩ := hlim m hmL
    have aw : a ≤ w := (le_max_left _ _).trans mw.le
    obtain ⟨f, r⟩ := (h w aw wL).respond F (fun p hp =>
      ((Finset.le_max' F p hp).trans (le_max_right _ _)).trans_lt mw)
    exact ⟨f, r.mono, r.fix, fun i hi hy => by
      obtain rfl : i = 0 := by omega
      exact absurd (low _ hy) (lt_irrefl _), r.bound, r.keep⟩

/-- `¬ Core a` holds iff `{z | Reach a z}` has a greatest element `lh_E a`. -/
theorem not_core_iff_exists_lh [NoMaxOrder Ω] (a : Ω) :
    ¬ Core a ↔ ∃ y, IsGreatest {z : Ω | Reach a z} y := by
  constructor
  · intro hnc
    unfold Core at hnc
    push Not at hnc
    obtain ⟨c₀, ⟨ac₀, hnr⟩, hmin⟩ :=
      wellFounded_lt.has_min {c : Ω | a < c ∧ ¬ Reach a c} hnc
    have hnotlim : ¬ ∀ w < c₀, ∃ w', w < w' ∧ w' < c₀ := by
      intro hlim
      apply hnr
      refine reach_right_limit ac₀ hlim fun w aw wc₀ => ?_
      rcases aw.eq_or_lt with rfl | aw'
      · exact reach_refl a
      · by_contra hnw
        exact hmin w ⟨aw', hnw⟩ wc₀
    push Not at hnotlim
    obtain ⟨y, yc₀, hytop⟩ := hnotlim
    have ay : a ≤ y := by
      by_contra hya
      rw [not_le] at hya
      exact (hytop a hya).not_gt ac₀
    have hay : Reach a y := by
      rcases ay.eq_or_lt with rfl | ay'
      · exact reach_refl a
      · by_contra hny
        exact hmin y ⟨ay', hny⟩ yc₀
    refine ⟨y, hay, fun z hz => ?_⟩
    by_contra hzy
    rw [not_le] at hzy
    have hc₀z : c₀ ≤ z := hytop z hzy
    exact hnr (Reach.lower hz ac₀.le hc₀z)
  · rintro ⟨y, hy, hmax⟩ hc
    obtain ⟨c, yc⟩ := exists_gt y
    have ac : a < c := (reach_le hy).trans_lt yc
    exact yc.not_ge (hmax (hc c ac))

theorem core_of_reach_core {a c : Ω} (h : Reach a c) (hc : Core c) : Core a := by
  intro d ad
  rcases le_or_gt d c with dc | cd
  · exact h.lower ad.le dc
  · exact reach_trans h (hc d cd)

theorem lh_lt_of_core [NoMaxOrder Ω] {a y c : Ω}
    (hy : IsGreatest {z : Ω | Reach a z} y) (hc : Core c) (ac : a < c) : y < c := by
  by_contra hcy
  rw [not_lt] at hcy
  have hac : Reach a c := Reach.lower hy.1 ac.le hcy
  have hca : Core a := core_of_reach_core hac hc
  exact (not_core_iff_exists_lh a).mpr ⟨y, hy⟩ hca

/-! ### `Min1E` and `HardWallE` -/

/-- `κ` is `Reach`-minimal: no smaller ordinal reaches `κ` by width-zero `E`. -/
def Min1E (κ : Ω) : Prop := ∀ u < κ, ¬ Reach u κ

/-- `H` is a hard wall for `Reach`: no ordinal `≤ H` reaches strictly past `H`. -/
def HardWallE (H : Ω) : Prop := ∀ u ≤ H, ∀ c, H < c → ¬ Reach u c

/-- **Hard-wall / `lh_E` characterization:** `H` is a hard wall for `Reach` iff
`H = lh_E κ` for a `Reach`-minimal `κ`. -/
theorem hardWallE_iff_lh_min1E (H : Ω) :
    HardWallE H ↔ ∃ κ, Min1E κ ∧ IsGreatest {z : Ω | Reach κ z} H := by
  constructor
  · intro hH
    obtain ⟨κ, hκH, hmin⟩ :=
      wellFounded_lt.has_min {u : Ω | Reach u H} ⟨H, reach_refl H⟩
    refine ⟨κ, ?_, hκH, ?_⟩
    · intro u uκ huκ
      exact hmin u (reach_trans huκ hκH) uκ
    · intro z hκz
      by_contra hHz
      rw [not_le] at hHz
      exact hH κ (reach_le hκH) z hHz hκz
  · rintro ⟨κ, hmin, hκH, hmax⟩ u uH c Hc huc
    rcases le_or_gt κ u with κu | uκ
    · have hκu : Reach κ u := Reach.lower hκH κu uH
      exact Hc.not_ge (hmax (reach_trans hκu huc))
    · have κc : κ ≤ c := (reach_le hκH).trans Hc.le
      exact hmin u uκ (huc.lower uκ.le κc)

/-- The least core point `C_E` is `Reach`-minimal. -/
theorem min1E_of_least_core {c : Ω} (hc : Core c) (least : ∀ b, Core b → c ≤ b) :
    Min1E c := by
  intro u uc huc
  exact uc.not_ge (least u (core_of_reach_core huc hc))

theorem not_hardWallE_of_core [NoMaxOrder Ω] {a : Ω} (ha : Core a) : ¬ HardWallE a := by
  intro hH
  obtain ⟨c, ac⟩ := exists_gt a
  exact hH a le_rfl c ac (ha c ac)

/-- **`HardWallE`s are cofinal in the least core point `C_E`.** -/
theorem hardWallE_cofinal_in_least_core [NoMaxOrder Ω] {c : Ω}
    (hc : Core c) (least : ∀ b, Core b → c ≤ b) {a : Ω} (ac : a < c) :
    ∃ H, a ≤ H ∧ H < c ∧ HardWallE H := by
  obtain ⟨κ, hκa, hmin⟩ :=
    wellFounded_lt.has_min {u : Ω | Reach u a} ⟨a, reach_refl a⟩
  have hκmin : Min1E κ := fun u uκ huκ => hmin u (reach_trans huκ hκa) uκ
  have κc : κ < c := (reach_le hκa).trans_lt ac
  have hnc : ¬ Core κ := fun hck => κc.not_ge (least κ hck)
  obtain ⟨H, hH⟩ := (not_core_iff_exists_lh κ).mp hnc
  exact ⟨H, hH.2 hκa, lh_lt_of_core hH hc κc, (hardWallE_iff_lh_min1E H).mpr ⟨κ, hκmin, hH⟩⟩

/-- Any strict limit of `HardWallE`s is `Reach`-minimal. -/
theorem min1E_of_limit_hardWalls {L : Ω}
    (hlim : ∀ u < L, ∃ H, u ≤ H ∧ H < L ∧ HardWallE H) : Min1E L := by
  intro u uL huL
  obtain ⟨H, uH, HL, hH⟩ := hlim u uL
  exact hH u uH L HL huL

/-- The immediate successor of a `HardWallE` is `Reach`-minimal. -/
theorem min1E_of_hardWallE_covBy {H H' : Ω} (hH : HardWallE H) (cov : H ⋖ H') :
    Min1E H' := by
  intro u uH' huH'
  exact hH u (cov.le_of_lt uH') H' cov.lt huH'

/-! ### Finite positive `E`-demands, `LeastTop`, width-0 least copies, and `S_top` vs `C_E` -/

/-- A single positive `E`-row requirement on `k` variables. -/
structure RowReq (k : ℕ) where
  m : ℕ
  lhs : Fin (m + 1) → Fin k
  rhs : Fin (m + 1) → Fin k

/-- A finite positive `E`-demand on `k` variables. -/
abbrev PosDemand (k : ℕ) := Finset (RowReq k)

/-- Pad a `Fin (m + 1) → Ω` tuple to `ℕ → Ω` for `JointPins.E`. -/
def padTuple {m : ℕ} (v : Fin (m + 1) → Ω) (i : ℕ) : Ω :=
  if h : i ≤ m then v ⟨i, by omega⟩ else v ⟨m, by omega⟩

/-- `f : Fin k → Ω` realizes the finite positive `E`-demand `D`. -/
def Realizes {k : ℕ} (D : PosDemand k) (f : Fin k → Ω) : Prop :=
  StrictMono f ∧ ∀ r ∈ D, E r.m (padTuple (f ∘ r.lhs)) (padTuple (f ∘ r.rhs))

/-- `t` is the least top among all realizations of `D`. -/
def LeastTop {k : ℕ} (D : PosDemand (k + 1)) (t : Ω) : Prop :=
  (∃ f, Realizes D f ∧ f (Fin.last k) = t) ∧
  ∀ f, Realizes D f → t ≤ f (Fin.last k)

/-- `f` is a pointwise-least realization of `D`. -/
def PointwiseLeast {k : ℕ} (D : PosDemand k) (f : Fin k → Ω) : Prop :=
  Realizes D f ∧ ∀ g, Realizes D g → ∀ i, f i ≤ g i

/-- **Every unparameterized `LeastTop` of a finite positive `E`-demand is a `HardWallE`.** -/
theorem leastTop_is_hardWallE {k : ℕ} {D : PosDemand (k + 1)} {t : Ω}
    (ht : LeastTop D t) : HardWallE t := by
  classical
  intro u ut c tc huc
  obtain ⟨f, hf, hftop⟩ := ht.1
  let F : Finset Ω := Finset.univ.image f
  have hmem (i : Fin (k + 1)) : f i ∈ F := Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hlow : ∀ p ∈ F, p < c := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    have hle : f i ≤ f (Fin.last k) := hf.1.monotone (Fin.le_last i)
    exact (hle.trans_eq hftop).trans_lt tc
  obtain ⟨h, rh⟩ := huc.respond F hlow
  have hreal : Realizes D (h ∘ f) := by
    refine ⟨fun i j ij => rh.mono _ (hmem i) _ (hmem j) (hf.1 ij), fun r hr => ?_⟩
    have hkept := rh.keep r.m _ _ (hf.2 r hr) (fun i hi => by
      simp only [padTuple, dif_pos hi, Function.comp_apply]
      exact ⟨hmem _, hmem _⟩)
    refine hkept.congr (fun i hi => ?_) (fun i hi => ?_)
    · simp only [Function.comp_apply, padTuple, dif_pos hi]
    · simp only [Function.comp_apply, padTuple, dif_pos hi]
  have hle := ht.2 (h ∘ f) hreal
  have hlt : (h ∘ f) (Fin.last k) < t := (rh.bound _ (hmem (Fin.last k))).trans_le ut
  exact hlt.not_ge hle

/-- A finite positive `E`-demand with fixed parameters `P ⊆ Iio a`. -/
structure ParamDemand (a : Ω) (k : ℕ) where
  params : Finset Ω
  params_lt : ∀ p ∈ params, p < a
  demand : PosDemand k
  paramIdx : Fin k → Option Ω
  paramIdx_mem : ∀ i p, paramIdx i = some p → p ∈ params

/-- `f` realizes a parameterized demand `q` if it realizes `q.demand` and fixes all
parameter-assigned coordinates. -/
def RealizesParam {a : Ω} {k : ℕ} (q : ParamDemand a k) (f : Fin k → Ω) : Prop :=
  Realizes q.demand f ∧ ∀ i p, q.paramIdx i = some p → f i = p

def LeastTopParam {a : Ω} {k : ℕ} (q : ParamDemand a (k + 1)) (t : Ω) : Prop :=
  (∃ f, RealizesParam q f ∧ f (Fin.last k) = t) ∧
  ∀ f, RealizesParam q f → t ≤ f (Fin.last k)

/-- **Every parameterized `LeastTopParam` `t ≥ a` is a relative hard wall above `a`.** -/
theorem leastTopParam_rel_hardWallE {a : Ω} {k : ℕ} {q : ParamDemand a (k + 1)} {t : Ω}
    (ht : LeastTopParam q t) :
    ∀ u, a ≤ u → u ≤ t → ∀ c, t < c → ¬ Reach u c := by
  classical
  intro u au ut c tc huc
  obtain ⟨f, ⟨hf, hfp⟩, hftop⟩ := ht.1
  let F : Finset Ω := Finset.univ.image f
  have hmem (i : Fin (k + 1)) : f i ∈ F := Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hlow : ∀ p ∈ F, p < c := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact ((hf.1.monotone (Fin.le_last i)).trans_eq hftop).trans_lt tc
  obtain ⟨h, rh⟩ := huc.respond F hlow
  have hreal : RealizesParam q (h ∘ f) := by
    refine ⟨⟨fun i j ij => rh.mono _ (hmem i) _ (hmem j) (hf.1 ij), fun r hr => ?_⟩, ?_⟩
    · have hkept := rh.keep r.m _ _ (hf.2 r hr) (fun i hi => by
        simp only [padTuple, dif_pos hi, Function.comp_apply]
        exact ⟨hmem _, hmem _⟩)
      refine hkept.congr (fun i hi => ?_) (fun i hi => ?_)
      · simp only [Function.comp_apply, padTuple, dif_pos hi]
      · simp only [Function.comp_apply, padTuple, dif_pos hi]
    · intro i p hip
      have hfi : f i = p := hfp i p hip
      have hpu : p < u := (q.params_lt p (q.paramIdx_mem i p hip)).trans_le au
      simp only [Function.comp_apply, hfi]
      exact rh.fix p (hfi ▸ hmem i) hpu
  have hle := ht.2 (h ∘ f) hreal
  have hlt : (h ∘ f) (Fin.last k) < t := (rh.bound _ (hmem (Fin.last k))).trans_le ut
  exact hlt.not_ge hle

/-- Every unparameterized `LeastTop` lies strictly below every core point. -/
theorem leastTop_lt_core [NoMaxOrder Ω] {k : ℕ} {D : PosDemand (k + 1)} {t c : Ω}
    (ht : LeastTop D t) (hc : Core c) : t < c := by
  classical
  obtain ⟨f, hf, -⟩ := ht.1
  let F : Finset Ω := Finset.univ.image f
  have hmem (i : Fin (k + 1)) : f i ∈ F := Finset.mem_image_of_mem f (Finset.mem_univ i)
  obtain ⟨h, hmono, -, hbound, hkeep⟩ := hc.reflect F
  have hreal : Realizes D (h ∘ f) := by
    refine ⟨fun i j ij => hmono _ (hmem i) _ (hmem j) (hf.1 ij), fun r hr => ?_⟩
    have hkept := hkeep r.m _ _ (hf.2 r hr) (fun i hi => by
      simp only [padTuple, dif_pos hi, Function.comp_apply]
      exact ⟨hmem _, hmem _⟩)
    refine hkept.congr (fun i hi => ?_) (fun i hi => ?_)
    · simp only [Function.comp_apply, padTuple, dif_pos hi]
    · simp only [Function.comp_apply, padTuple, dif_pos hi]
  exact (ht.2 (h ∘ f) hreal).trans_lt (hbound _ (hmem (Fin.last k)))

/-- A width-zero (`Reach`-only) positive demand. -/
def WidthZero {k : ℕ} (D : PosDemand k) : Prop := ∀ r ∈ D, r.m = 0

/-- Width-zero positive `E`-demands are closed under coordinatewise `min`. -/
theorem widthZero_realizes_min {k : ℕ} {D : PosDemand k} (h0 : WidthZero D)
    {f g : Fin k → Ω} (hf : Realizes D f) (hg : Realizes D g) :
    Realizes D (fun i => min (f i) (g i)) := by
  refine ⟨fun i j ij => lt_min ((min_le_left ..).trans_lt (hf.1 ij))
    ((min_le_right ..).trans_lt (hg.1 ij)), fun r hr => ?_⟩
  have hrm : r.m = 0 := h0 r hr
  have hrf := hf.2 r hr
  have hrg := hg.2 r hr
  rcases r with ⟨m, lhs, rhs⟩
  dsimp only at hrm hrf hrg ⊢
  subst hrm
  have hrf0 : Reach (f (lhs 0)) (f (rhs 0)) :=
    hrf.congr (fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [padTuple])
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [padTuple])
  have hrg0 : Reach (g (lhs 0)) (g (rhs 0)) :=
    hrg.congr (fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [padTuple])
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [padTuple])
  have hmin : Reach (min (f (lhs 0)) (g (lhs 0))) (min (f (rhs 0)) (g (rhs 0))) := by
    rcases le_total (f (lhs 0)) (g (lhs 0)) with hle | hle
    · rw [min_eq_left hle]
      exact hrf0.lower (le_min (reach_le hrf0) (hle.trans (reach_le hrg0))) (min_le_left _ _)
    · rw [min_eq_right hle]
      exact hrg0.lower (le_min (hle.trans (reach_le hrf0)) (reach_le hrg0)) (min_le_right _ _)
  exact hmin.congr (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp [padTuple])
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp [padTuple])

private theorem finiteMeet_E {k : ℕ} {P : (Fin k → Ω) → Prop}
    (hne : ∃ f, P f) (hmeet : ∀ f g, P f → P g → P (fun i => min (f i) (g i))) :
    ∃ f, P f ∧ ∀ g, P g → ∀ i, f i ≤ g i := by
  classical
  have localMin (i : Fin k) : ∃ f, P f ∧ ∀ g, P g → f i ≤ g i := by
    obtain ⟨g, hg⟩ := hne
    obtain ⟨x, ⟨f, hf, rfl⟩, hmin⟩ :=
      wellFounded_lt.has_min {x : Ω | ∃ f, P f ∧ f i = x} ⟨g i, g, hg, rfl⟩
    exact ⟨f, hf, fun g hg => not_lt.mp (hmin (g i) ⟨g, hg, rfl⟩)⟩
  choose w hw hwmin using localMin
  have aux (I : Finset (Fin k)) : ∃ f, P f ∧ ∀ g, P g → ∀ i ∈ I, f i ≤ g i := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨f, hf⟩ := hne
      exact ⟨f, hf, by simp⟩
    | insert i I _ ih =>
      obtain ⟨f, hf, hminf⟩ := ih
      refine ⟨_, hmeet f (w i) hf (hw i), fun g hg j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (min_le_right ..).trans (hwmin j g hg)
      · exact (min_le_left ..).trans (hminf g hg j hj)
  obtain ⟨f, hf, hB⟩ := aux Finset.univ
  exact ⟨f, hf, fun g hg i => hB g hg i (Finset.mem_univ i)⟩

/-- **Every realizable width-zero (`Reach`-only) positive `E`-demand has a unique
pointwise-least copy.** -/
theorem widthZero_pointwiseLeast {k : ℕ} {D : PosDemand k} (h0 : WidthZero D)
    (hocc : ∃ f : Fin k → Ω, Realizes D f) : ∃ f : Fin k → Ω, PointwiseLeast D f :=
  finiteMeet_E (Ω := Ω) hocc (fun _ _ hf hg => widthZero_realizes_min h0 hf hg)

/-- `t` is the least top of some unparameterized finite positive `E`-demand. -/
def IsLeastTop (t : Ω) : Prop := ∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D t

/-- **`S_top` vs `C_E` dichotomy:** If `s` is the strict supremum of all unparameterized
`LeastTop`s and `c` is the least core point, then `s ≤ c`, `Min1E s`, `s = c ↔ Core s`,
and `s < c` yields a `HardWallE` `H < c` strictly above every unparameterized `LeastTop`. -/
theorem sTop_dichotomy [NoMaxOrder Ω] {s c : Ω}
    (hs_ub : ∀ t, IsLeastTop t → t < s)
    (hs_lub : ∀ u < s, ∃ t, IsLeastTop t ∧ u ≤ t)
    (hc : Core c) (hleast : ∀ b, Core b → c ≤ b) :
    s ≤ c ∧ Min1E s ∧ (s = c ↔ Core s) ∧
      (s < c → ∃ H, s ≤ H ∧ H < c ∧ HardWallE H ∧ ∀ t, IsLeastTop t → t < H) := by
  have hsc : s ≤ c := by
    by_contra hcs
    rw [not_le] at hcs
    obtain ⟨t, ⟨k, D, hD⟩, hct⟩ := hs_lub c hcs
    exact (leastTop_lt_core hD hc).not_ge hct
  have hsmin : Min1E s := min1E_of_limit_hardWalls fun u us => by
    obtain ⟨t, ht, ut⟩ := hs_lub u us
    obtain ⟨k, D, hD⟩ := ht
    exact ⟨t, ut, hs_ub t ⟨k, D, hD⟩, leastTop_is_hardWallE hD⟩
  have hiff : s = c ↔ Core s :=
    ⟨fun h => h ▸ hc, fun hs => le_antisymm hsc (hleast s hs)⟩
  refine ⟨hsc, hsmin, hiff, fun hslt => ?_⟩
  have hns : ¬ Core s := fun hs => hslt.ne (hiff.mpr hs)
  obtain ⟨H, hH⟩ := (not_core_iff_exists_lh s).mp hns
  have hsH : s ≤ H := reach_le hH.1
  have hHc : H < c := lh_lt_of_core hH hc hslt
  have hHW : HardWallE H := (hardWallE_iff_lh_min1E H).mpr ⟨s, hsmin, hH⟩
  exact ⟨H, hsH, hHc, hHW, fun t ht => (hs_ub t ht).trans_le hsH⟩

/-- Every `Tri a b c` has `a` a limit of `Reach`-sources of `a` (hence `¬ Min1E a`). -/
theorem tri_start_limit_reach {a b c : Ω} (h : Tri a b c) :
    ∀ p < a, ∃ z, p < z ∧ z < a ∧ Reach z a := by
  classical
  have hab : Reach a b := by
    have hfl := E.floor h (by
        intro i hi
        obtain rfl : i = 0 := by omega
        simp [lowEnd, highEnd])
      0 (Nat.zero_le 1)
    exact hfl.congr (fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [lowEnd])
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [highEnd])
  intro p pa
  let F : Finset Ω := {p, a, b}
  have hpF : p ∈ F := by simp [F]
  have haF : a ∈ F := by simp [F]
  have hbF : b ∈ F := by simp [F]
  obtain ⟨f, hmono, hfix, hpin, -, hkeep⟩ := h.respond F (by
    intro z hz
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [pa.trans (h.lt.1.trans h.lt.2), h.lt.1.trans h.lt.2, h.lt.2])
  have hfp : f p = p := hfix p hpF pa
  have hfb : f b = a := hpin hbF
  have hpfa : p < f a := hfp ▸ hmono p hpF a haF pa
  have hfaa : f a < a := hfb ▸ hmono a haF b hbF h.lt.1
  have hreach : Reach (f a) a := by
    have hk := hkeep 0 (fun _ => a) (fun _ => b) hab (fun _ _ => ⟨haF, hbF⟩)
    exact hk.congr (fun _ _ => rfl) (fun _ _ => hfb)
  exact ⟨f a, hpfa, hfaa, hreach⟩

theorem tri_start_not_min1E {a b c : Ω} (h : Tri a b c) : ¬ Min1E a := by
  intro hmin
  obtain ⟨p, pa⟩ := h.below
  obtain ⟨z, -, za, hza⟩ := tri_start_limit_reach h p pa
  exact hmin z za hza

end GeneralReach

/-! ### Exact small-ordinal calibration of `JointPins.E` on `Ordinal.{0}` -/

section SmallOrdinals

abbrev O := Ordinal.{0}

private theorem nat_le_of_strictMono_fin {k : ℕ} {h : O → O}
    (hmono : ∀ a ∈ (Finset.range (k + 1)).image (Nat.cast : ℕ → O),
             ∀ b ∈ (Finset.range (k + 1)).image (Nat.cast : ℕ → O), a < b → h a < h b) :
    ∀ j ≤ k, (j : O) ≤ h (j : O) := by
  intro j
  induction j with
  | zero => intro _; exact bot_le
  | succ j ih =>
    intro hjk
    have hj1 : (j : O) ∈ (Finset.range (k + 1)).image (Nat.cast : ℕ → O) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hj2 : ((j + 1 : ℕ) : O) ∈ (Finset.range (k + 1)).image (Nat.cast : ℕ → O) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hlt : h (j : O) < h ((j + 1 : ℕ) : O) :=
      hmono _ hj1 _ hj2 (by exact_mod_cast Nat.lt_succ_self j)
    have hle : (j : O) < h ((j + 1 : ℕ) : O) := (ih (by omega)).trans_lt hlt
    rw [Nat.cast_succ, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hle

/-- **No `JointPins.E` row of any width can move a finite ordinal.** -/
theorem fin_no_move {m : ℕ} {u v : ℕ → O} (h : E m u v) {i : ℕ} (hi : i ≤ m)
    (hfin : u i < ω) : u i = v i := by
  classical
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hfin
  by_contra hne
  have hlt : u i < v i := lt_of_le_of_ne (h.shape.le i hi) hne
  let G : Finset O := (Finset.range (k + 1)).image (Nat.cast : ℕ → O)
  have hkG : (k : O) ∈ G := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rcases hi.eq_or_lt with rfl | him
  · have hlow : ∀ p ∈ G, p < v i := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      have hjk : (j : O) ≤ (k : O) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (hjk.trans_eq hk.symm).trans_lt hlt
    obtain ⟨f, rf⟩ := h.respond G hlow
    have hge : (k : O) ≤ f (k : O) := nat_le_of_strictMono_fin rf.mono k le_rfl
    have hbd : f (k : O) < (k : O) := hk ▸ rf.bound (k : O) hkG
    exact hbd.not_ge hge
  · let G' := insert (v i) G
    have hlow : ∀ p ∈ G', p < v m := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h.shape.right i m him le_rfl
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
        have hjk : (j : O) ≤ (k : O) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact ((hjk.trans_eq hk.symm).trans_lt hlt).trans (h.shape.right i m him le_rfl)
    obtain ⟨f, rf⟩ := h.respond G' hlow
    have hsub (p : O) (hp : p ∈ G) : p ∈ G' := Finset.mem_insert_of_mem hp
    have hge : (k : O) ≤ f (k : O) :=
      nat_le_of_strictMono_fin (fun a ha b hb => rf.mono a (hsub a ha) b (hsub b hb)) k le_rfl
    have hfvi : f (v i) = (k : O) := (rf.pin i hi (Finset.mem_insert_self _ _)).trans hk
    have hbd : f (k : O) < (k : O) :=
      hfvi ▸ rf.mono (k : O) (hsub _ hkG) (v i) (Finset.mem_insert_self _ _) (hk ▸ hlt)
    exact hbd.not_ge hge

theorem not_reach_fin_of_lt {m : ℕ} {c : O} (hm : (m : O) < c) : ¬ Reach (m : O) c := by
  intro h
  have eq := fin_no_move h (i := 0) le_rfl (Ordinal.natCast_lt_omega0 m)
  exact hm.ne eq

theorem lh_fin (m : ℕ) : IsGreatest {z : O | Reach (m : O) z} (m : O) :=
  ⟨reach_refl (m : O), fun z hz => by
    by_contra hlt
    rw [not_le] at hlt
    exact not_reach_fin_of_lt hlt hz⟩

theorem hardWallE_fin (m : ℕ) : HardWallE (m : O) := by
  intro u um c mc huc
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (um.trans_lt (Ordinal.natCast_lt_omega0 m))
  exact not_reach_fin_of_lt (um.trans_lt mc) huc

/-- **`Reach ω (ω + 1)` holds in `Ordinal.{0}`.** -/
theorem reach_omega_succ : Reach (ω : O) (ω + 1) := by
  classical
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => (lt_add_one ω).le⟩, fun F low => ?_⟩
  let Flt := F.filter (· < ω)
  have hexN : ∃ N : ℕ, ∀ p ∈ Flt, p < (N : O) := by
    rcases Flt.eq_empty_or_nonempty with hE | hNE
    · exact ⟨0, by simp [hE]⟩
    · have hmax : Flt.max' hNE < ω := (Finset.mem_filter.mp (Finset.max'_mem Flt hNE)).2
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hmax
      refine ⟨k + 1, fun p hp => ?_⟩
      have hle : p ≤ (k : O) := hk ▸ Finset.le_max' Flt p hp
      exact hle.trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  obtain ⟨N, hN⟩ := hexN
  let h : O → O := fun p => if p < ω then p else (N : O)
  have hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
    intro p hp q hq pq
    have hqle : q ≤ ω := by
      have hqlt : q < Order.succ ω := by rw [Order.succ_eq_add_one]; exact low q hq
      exact Order.le_of_lt_succ hqlt
    have hpω : p < ω := pq.trans_le hqle
    by_cases hqω : q < ω
    · simp only [h, if_pos hpω, if_pos hqω]; exact pq
    · simp only [h, if_pos hpω, if_neg hqω]
      exact hN p (Finset.mem_filter.mpr ⟨hp, hpω⟩)
  refine ⟨h, hmono, fun p _ hp => by simp [h, hp], fun i hi hy => ?_, fun p _ => ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    exact absurd (low _ hy) (lt_irrefl _)
  · dsimp only [h]; split_ifs with hp
    · exact hp
    · exact Ordinal.natCast_lt_omega0 N
  · intro m u v huv inF
    have heq : ∀ i ≤ m, u i = v i := by
      intro i hi
      by_contra hne
      have hlt : u i < v i := lt_of_le_of_ne (huv.shape.le i hi) hne
      have hvle : v i ≤ ω := by
        have hvlt : v i < Order.succ ω := by rw [Order.succ_eq_add_one]; exact low _ (inF i hi).2
        exact Order.le_of_lt_succ hvlt
      exact hne (fin_no_move huv hi (hlt.trans_le hvle))
    refine (E.refl (x := h ∘ u) fun i j ij jm =>
      hmono _ (inF i (by omega)).1 _ (inF j jm).1 (huv.shape.left i j ij jm)).congr
      (fun _ _ => rfl) (fun i hi => by simp only [Function.comp_apply, heq i hi])

/-- **`¬ Reach ω (ω + 2)` in `Ordinal.{0}`.** -/
theorem not_reach_omega_add_two : ¬ Reach (ω : O) (ω + 2) := by
  classical
  intro h
  have h1 : (ω : O) < ω + 2 := lt_add_of_pos_right ω (by norm_num)
  have h2 : (ω : O) + 1 < ω + 2 := by
    have : (1 : O) < 2 := by norm_num
    exact (add_lt_add_iff_left ω).mpr this
  obtain ⟨f, rf⟩ := h.respond ({ω, ω + 1} : Finset O) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [h1, h2])
  have hkept : Reach (f ω) (f (ω + 1)) :=
    rf.keep 0 (fun _ => ω) (fun _ => ω + 1) reach_omega_succ (fun _ _ => ⟨by simp, by simp⟩)
  have hlt : f ω < f (ω + 1) := rf.mono ω (by simp) (ω + 1) (by simp) (lt_add_one ω)
  have hfin : f ω < ω := rf.bound ω (by simp)
  exact hlt.ne (fin_no_move hkept (i := 0) le_rfl hfin)

/-- **`lh_E ω = ω + 1` and `HardWallE (ω + 1)`.** -/
theorem lh_omega : IsGreatest {z : O | Reach (ω : O) z} (ω + 1) := by
  refine ⟨reach_omega_succ, fun z hz => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h2 : (ω : O) + 2 ≤ z := by
    have hs : Order.succ (ω + 1) ≤ z := Order.succ_le_of_lt hlt
    rw [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] at hs
    exact hs
  exact not_reach_omega_add_two (Reach.lower hz (lt_add_of_pos_right ω (by norm_num)).le h2)

theorem min1E_omega : Min1E (ω : O) := by
  intro u uω huω
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp uω
  exact not_reach_fin_of_lt uω huω

theorem hardWallE_omega_add_one : HardWallE ((ω : O) + 1) :=
  (hardWallE_iff_lh_min1E _).mpr ⟨ω, min1E_omega, lh_omega⟩

/-- **Separation of `JointPins.Tri` from `RecursiveTriples.T`:**
`¬ Tri ω (ω + 1) (ω + 2)` in `Ordinal.{0}` (whereas `T(ω, ω + 1, ω + 2)` is the first
triple of `RecursiveTriples.T`). -/
theorem not_tri_omega : ¬ Tri (ω : O) (ω + 1) (ω + 2) :=
  fun h => tri_start_not_min1E h min1E_omega

/-- Every core point of `JointPins.E` in `Ordinal.{0}` satisfies `ω + 1 < c`. -/
theorem omega_add_one_lt_core {c : O} (hc : Core c) : (ω : O) + 1 < c := by
  by_contra hle
  rw [not_lt] at hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact not_hardWallE_of_core hc hardWallE_omega_add_one
  · have hcω : c ≤ ω := Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])
    rcases hcω.eq_or_lt with rfl | hltω
    · exact not_reach_omega_add_two (hc (ω + 2) (lt_add_of_pos_right ω (by norm_num)))
    · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hltω
      exact not_reach_fin_of_lt (lt_add_one (k : O)) (hc _ (lt_add_one (k : O)))

/-- The two-variable width-0 demand `Reach v₀ v₁`. -/
def reachPairDemand : PosDemand 2 :=
  {⟨0, fun _ => (0 : Fin 2), fun _ => (1 : Fin 2)⟩}

/-- `![ω, ω + 1]` is the exact pointwise-least copy of `reachPairDemand`, and `ω + 1` is its
exact `LeastTop`. -/
theorem reachPairDemand_pointwiseLeast :
    PointwiseLeast (Ω := O) reachPairDemand ![ω, ω + 1] := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i; fin_cases i; exact lt_add_one ω
  · intro r hr
    rw [reachPairDemand, Finset.mem_singleton] at hr
    subst hr
    exact reach_omega_succ.congr (fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [padTuple])
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [padTuple])
  · intro g hg
    have hreach : Reach (g 0) (g 1) := by
      have h0 : E 0 (padTuple (g ∘ fun _ : Fin 1 => (0 : Fin 2)))
          (padTuple (g ∘ fun _ : Fin 1 => (1 : Fin 2))) :=
        hg.2 ⟨0, fun _ => 0, fun _ => 1⟩ (Finset.mem_singleton_self _)
      exact h0.congr (fun i hi => by
          obtain rfl : i = 0 := by omega
          simp [padTuple])
        (fun i hi => by
          obtain rfl : i = 0 := by omega
          simp [padTuple])
    have h01 : g 0 < g 1 := hg.1 (by decide : (0 : Fin 2) < 1)
    have hωg0 : ω ≤ g 0 := by
      by_contra hlt
      rw [not_le] at hlt
      exact h01.ne (fin_no_move hreach (i := 0) le_rfl hlt)
    intro i; fin_cases i
    · exact hωg0
    · exact (Order.succ_le_of_lt (hωg0.trans_lt h01)).trans_eq' (Order.succ_eq_add_one ω).symm

theorem reachPairDemand_leastTop :
    LeastTop (Ω := O) reachPairDemand (ω + 1) :=
  ⟨⟨![ω, ω + 1], reachPairDemand_pointwiseLeast.1, rfl⟩,
    fun g hg => reachPairDemand_pointwiseLeast.2 g hg (Fin.last 1)⟩

end SmallOrdinals

/-! ### `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

/-- `ω ≤₁ ω + 1` in pure `R₁`, matching `reach_omega_succ`. -/
example : intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero, by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero),
      by decide⟩ = true := by decide

/-- `¬ (ω ≤₁ ω + 2)` in pure `R₁`, matching `not_reach_omega_add_two`. -/
example : intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero, by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 2 ONote.zero),
      by decide⟩ = false := by decide

/-- `¬ (0 ≤₁ 1)` and `¬ (1 ≤₁ 2)` in pure `R₁`, matching `not_reach_fin_of_lt`. -/
example : intervalCheck
    ⟨ONote.zero, by decide⟩
    ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩ = false := by decide

example : intervalCheck
    ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
    ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩ = false := by decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsCoreHardWalls

#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.reach_right_limit
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.not_core_iff_exists_lh
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.lh_lt_of_core
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.hardWallE_iff_lh_min1E
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.min1E_of_least_core
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.hardWallE_cofinal_in_least_core
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.min1E_of_limit_hardWalls
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.leastTop_is_hardWallE
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.leastTopParam_rel_hardWallE
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.leastTop_lt_core
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.widthZero_pointwiseLeast
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.sTop_dichotomy
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.tri_start_limit_reach
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.fin_no_move
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.reach_omega_succ
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.not_reach_omega_add_two
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.lh_omega
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.hardWallE_omega_add_one
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.not_tri_omega
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.omega_add_one_lt_core
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.reachPairDemand_pointwiseLeast
#print axioms LogicUnity.CrossRepo.JointPinsCoreHardWalls.reachPairDemand_leastTop

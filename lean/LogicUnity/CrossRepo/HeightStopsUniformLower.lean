import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import LogicUnity.CrossRepo.HeightChainReachUpsilon
import LogicUnity.CrossRepo.HeightUniformLevels
import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.RnKappaRecursion
import R1Calculator

/-!
# HEIGHT (`Stops`): Uniform Open-Wall Exhaustion, Exact `nextOpenWall` Jump Operator,
SVO Open-Wall Ladder, and Exact Uniform-in-Level `Stops` Equivalences on Wilken's Tower

Advances `ROADMAP.md` Queue 1 (**HEIGHT**, `C = W`, prioritizing `Stops`):

1. **Unconditional `kappaVal` open-wall exhaustion of `coreBound` and SVO open-wall ladder
   (`svoWall d`, `svoWallSup`)**:
   - `kappaVal_openWall`: every `ξ < canonicalAnswer 2` produces a native `OpenWall`
     `kappaVal rows ξ` with `ξ ≤ kappaVal rows ξ < coreBound`.
   - `coreBound_eq_iSup_kappaVal`: `coreBound = ⨆ ξ : Set.Iio (canonicalAnswer 2), kappaVal rows ξ.1`.
   - `svoStep_strictMono`: `d ↦ svoStep d` is strictly increasing.
   - `svoWall d := kappaVal rows (theta stdΩ 2 0 (stdΩ 1 ^ (d + 1)))`: unconditionally
     strictly increasing, native `OpenWall` / `Min1`, `theta stdΩ 2 0 (stdΩ 1 ^ (d + 1)) ≤ svoWall d`,
     and `svoWall d < coreBound`.
   - `svoWallSup := ⨆ d : ℕ, svoWall d`: unconditionally a limit ordinal, `OpenWall`, `Min1`,
     `Stops rows svoWallSup`, `smallVeblenOrdinal ≤ svoWallSup ≤ coreBound`, with full structural
     profile (`rows 1 svoWallSup (svoWallSup + 1)`, `¬ HardWall rows svoWallSup`, no proper
     `<₂`-successor).
   - `stops_smallVeblenOrdinal_of_kappa_below`: conditional `Stops rows smallVeblenOrdinal`
     under the explicit cap `∀ d : ℕ, svoWall d < smallVeblenOrdinal`.

2. **Exact least native open-wall jump operator `nextOpenWall` below `coreBound`**:
   - For any `hR : presents (· ≤ 2) false R` and `x < coreBound`, let `r := root (R 1) x` be the
     `≤₁`-minimal root of `x`'s row-1 component. Then `componentEnd hR hx` is the unique
     `IsLh (R 1) r`-endpoint (a hard wall `< coreBound` with `x ≤ componentEnd hR hx`) and
     `nextOpenWall hR hx := componentEnd hR hx + 1`.
   - Unconditionally: `x < nextOpenWall hR hx < coreBound`, `HardWall R (componentEnd hR hx)`,
     `OpenWall R (nextOpenWall hR hx)`, `Min1 (R 1) (nextOpenWall hR hx)`, and **exact minimality**:
     `∀ κ, x < κ → Min1 (R 1) κ → nextOpenWall hR hx ≤ κ` (and same for `OpenWall R κ`).
   - Exact threshold law: for `x < coreBound` and `x < L`,
     `¬ R 1 (root (R 1) x) L ↔ nextOpenWall hR hx ≤ L`.

3. **Uniform-in-level `Stops` and `W ≤ C` exact equivalences on Wilken's tower (all `n : ℕ`)**:
   - `thetaSup_eq_bigTheta_succ_one`: `thetaSup stdΩ (n + 1) 0 = bigTheta stdΩ (n + 2) 1 0`.
   - `oneInf_eq_iSup_bigTheta_one`: `oneInf stdΩ = ⨆ n : ℕ, bigTheta stdΩ (n + 2) 1 0`.
   - `oneInf_le_coreBound_iff_forall_bigTheta_one_lt`,
     `oneInf_le_coreBound_iff_forall_level_lt_chainValue`,
     `oneInf_le_coreBound_iff_forall_level_exists_openWall`.
   - **`stops_oneInf_iff_forall_level_exists_openWall`** (exact formalization of the Queue 1
     `Stops` target): `Stops R (oneInf stdΩ) ↔ ∀ n : ℕ, ∃ X, thetaSup stdΩ (n + 1) 0 < X ∧
     X < oneInf stdΩ ∧ OpenWall R X` (and equivalent `Min1` / `HardWall` forms).
   - `stops_oneInf_iff_le_coreBound_and_nextOpenWall_lt` and
     `stops_oneInf_iff_not_rowOne_root_from_levels`.
   - `stops_oneInf_of_rich_and_domination`: if `Rich R (oneInf stdΩ)` and every finite level
     is dominated by some `chainValue (d + 2)`, then `coreBound = oneInf stdΩ ∧ Stops R (oneInf stdΩ)`.

4. **`R1Calculator` kernel checks (`by decide`) below `ε₀`** illustrating `endpoint` as the
   pure-`R₁` analogue of `componentEnd` and `endpoint + 1` as `nextOpenWall`.
-/

namespace LogicUnity.CrossRepo.HeightStopsUniformLower

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open Lanes.AstraA6 (smallVeblenOrdinal)
open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper internal_test)
open LogicUnity.CrossRepo.HeightWitnessSplit
  (min1_of_openWall min1_succ_of_hardWall stops_of_cofinal_openWall)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit stops_iff_openWall_of_isSuccLimit
   min1_iSup_of_strictMono openWall_iSup_of_strictMono
   thetaSup_strictMono_level thetaSup_lt_oneInf oneInf_isSuccLimit)
open LogicUnity.CrossRepo.HeightChainReachUpsilon
  (boundedReach_of_lt_coreBound le_coreBound_iff_forall_boundedReach
   le_coreBound_iff_forall_exists_isLh isLh_lt_coreBound
   chainValue_strictMono chainValue_hardWall chainValue_succ_openWall)
open LogicUnity.CrossRepo.HeightUniformLevels
  (coreBound_eq_iSup_chainValue)
open LogicUnity.CrossRepo.HeightThetaSvo
  (theta_std_two_zero_opow_nat theta_std_two_zero_opow_omega
   theta_std_two_zero_opow_nat_lt_canonicalAnswer)
open LogicUnity.CrossRepo.RnKappaIndex
  (Min1 IsLh BoundedReach exists_lh_iff_boundedReach laws
   root root_min root_le root_mem root_le_of wall_of_isLh)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound kappaVal_strictMono
   le_kappaVal lhVal_lt_coreBound)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
  (valueIndex valueIndex_lt_answer)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_isGreatest_min1)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking
  (not_rowTwo_of_min1 rowOne_succ_of_limit_min1)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.FiniteArityVeblen
  (svoStep svo_eq_iSup one_lt_svoStep V_lt_svoStep)
open LogicUnity.CrossRepo.Wilken2021
open scoped Ordinal

abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR0 : presents (· ≤ 2) false rows := RnWilken313.presents_rows

/-! ### 1. Unconditional `kappaVal` open-wall exhaustion and SVO open-wall ladder -/

section KappaAndSvoOpenWalls

/-- Every index `ξ < canonicalAnswer 2` yields a native `OpenWall` `kappaVal rows ξ`
satisfying `ξ ≤ kappaVal rows ξ < coreBound`. -/
theorem kappaVal_openWall {ξ : O} (hξ : ξ < canonicalAnswer 2) :
    OpenWall rows (kappaVal rows ξ) ∧ ξ ≤ kappaVal rows ξ ∧ kappaVal rows ξ < coreBound :=
  ⟨(min1_iff_openWall hR0 _).1 (kappaVal_spec hR0 hξ).1,
   le_kappaVal hR0 hξ,
   kappaVal_lt_coreBound hR0 hξ⟩

/-- Unconditionally in pure `R₂`, `coreBound` is the exact supremum of the native open walls
`kappaVal rows ξ` over `ξ < canonicalAnswer 2`. -/
theorem coreBound_eq_iSup_kappaVal :
    coreBound = ⨆ ξ : Set.Iio (canonicalAnswer 2), kappaVal rows ξ.1 := by
  apply le_antisymm
  · rw [coreBound_eq_iSup_chainValue]
    refine Ordinal.iSup_le fun d => ?_
    let v := RnChainVeblenCube.chainCanon (N := d + 2) (by omega)
    let v' := RnChainVeblenCube.chainCanon (N := d + 3) (by omega)
    have hvv' : v.1 < v'.1 := chainValue_strictMono (Nat.lt_succ_self d)
    have hidx : valueIndex v < valueIndex v' := (RnEncoderCore.idx_lt v v').2 hvv'
    have hξ1 : valueIndex v + 1 < canonicalAnswer 2 :=
      (Order.add_one_le_of_lt hidx).trans_lt (valueIndex_lt_answer v')
    have hlh : lhVal (valueIndex v) = chainValue (d + 2) :=
      RnKappaRecursion.lhVal_valueIndex v
    have hlt_k : chainValue (d + 2) < kappaVal rows (valueIndex v + 1) := by
      rw [RnKappaRecursion.kappaVal_succ hR0 hξ1, hlh]
      exact lt_add_one _
    exact hlt_k.le.trans
      (Ordinal.le_iSup (fun x : Set.Iio (canonicalAnswer 2) => kappaVal rows x.1)
        ⟨valueIndex v + 1, hξ1⟩)
  · refine Ordinal.iSup_le fun ξ => (kappaVal_lt_coreBound hR0 ξ.2).le

/-- The finite-arity Veblen ladder `d ↦ svoStep d` is strictly increasing. -/
theorem svoStep_strictMono : StrictMono svoStep := by
  refine strictMono_nat_of_lt_succ fun d => ?_
  have h1 : (1 : O) < svoStep (d + 1) := one_lt_svoStep (d + 1)
  have h0 : (0 : O) < svoStep (d + 1) := zero_lt_one.trans h1
  refine V_lt_svoStep (1 :: List.replicate d 0) 0 (d + 1) (by simp) ?_ h0
  intro c hc
  simp only [List.mem_cons, List.mem_replicate] at hc
  rcases hc with rfl | ⟨_, rfl⟩
  · exact h1
  · exact h0

/-- The native pure-`R₂` open wall indexed by the `d`-th finite-arity Veblen / Wilken collapse
`theta stdΩ 2 0 (Ω₁ ^ (d + 1)) = svoStep d`. -/
noncomputable def svoWall (d : ℕ) : O :=
  kappaVal rows (theta stdΩ 2 0 (stdΩ 1 ^ ((d + 1 : ℕ) : O)))

/-- `svoWall d` equals `kappaVal rows (svoStep d)`. -/
theorem svoWall_eq (d : ℕ) : svoWall d = kappaVal rows (svoStep d) := by
  rw [svoWall, theta_std_two_zero_opow_nat]

/-- `d ↦ svoWall d` is strictly increasing. -/
theorem svoWall_strictMono : StrictMono svoWall := by
  intro a b hab
  rw [svoWall_eq, svoWall_eq]
  have hb : svoStep b < canonicalAnswer 2 := by
    rw [← theta_std_two_zero_opow_nat]
    exact theta_std_two_zero_opow_nat_lt_canonicalAnswer b
  exact kappaVal_strictMono hR0 (svoStep_strictMono hab) hb

/-- Every `svoWall d` is a native `OpenWall` and `Min1` strictly below `coreBound`,
dominating `theta stdΩ 2 0 (Ω₁ ^ (d + 1)) = svoStep d`. -/
theorem svoWall_spec (d : ℕ) :
    OpenWall rows (svoWall d) ∧
    Min1 (rows 1) (svoWall d) ∧
    theta stdΩ 2 0 (stdΩ 1 ^ ((d + 1 : ℕ) : O)) ≤ svoWall d ∧
    svoWall d < coreBound := by
  have hξ := theta_std_two_zero_opow_nat_lt_canonicalAnswer d
  have hkw := kappaVal_openWall hξ
  exact ⟨hkw.1, (min1_iff_openWall hR0 _).2 hkw.1, hkw.2.1, hkw.2.2⟩

/-- The supremum of the SVO-indexed native open-wall ladder. -/
noncomputable def svoWallSup : O := ⨆ d : ℕ, svoWall d

theorem svoWall_lt_svoWallSup (d : ℕ) : svoWall d < svoWallSup :=
  (svoWall_strictMono (Nat.lt_succ_self d)).trans_le (Ordinal.le_iSup svoWall (d + 1))

theorem svoWallSup_isSuccLimit : IsSuccLimit svoWallSup := by
  have hpos : (0 : O) < svoWallSup :=
    lt_of_le_of_lt zero_le (svoWall_lt_svoWallSup 0)
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
  intro a ha
  obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 ha.lt
  exact ha.2 hd (svoWall_lt_svoWallSup d)

/-- **Unconditional SVO-above native open-wall & `Stops` theorem:**
`svoWallSup` is a limit ordinal with `smallVeblenOrdinal ≤ svoWallSup ≤ coreBound`,
satisfying `OpenWall`, `Min1`, `Stops`, and the full limit-`Min1` structural profile. -/
theorem svoWallSup_spec :
    smallVeblenOrdinal ≤ svoWallSup ∧
    svoWallSup ≤ coreBound ∧
    OpenWall rows svoWallSup ∧
    Min1 (rows 1) svoWallSup ∧
    Stops rows svoWallSup ∧
    rows 1 svoWallSup (svoWallSup + 1) ∧
    ¬ HardWall rows svoWallSup ∧
    ∀ y > svoWallSup, ¬ rows 2 svoWallSup y := by
  have hsvo : smallVeblenOrdinal ≤ svoWallSup := by
    rw [svo_eq_iSup]
    refine Ordinal.iSup_le fun d => ?_
    have hle : svoStep d ≤ svoWall d := by
      rw [← theta_std_two_zero_opow_nat]
      exact (svoWall_spec d).2.2.1
    exact hle.trans (Ordinal.le_iSup svoWall d)
  have hcore : svoWallSup ≤ coreBound :=
    Ordinal.iSup_le fun d => (svoWall_spec d).2.2.2.le
  have hopen : OpenWall rows svoWallSup :=
    openWall_iSup_of_strictMono hR0 svoWall_strictMono (fun d => (svoWall_spec d).1)
  have hmin : Min1 (rows 1) svoWallSup := (min1_iff_openWall hR0 _).2 hopen
  have hstops : Stops rows svoWallSup :=
    (stops_iff_min1_of_isSuccLimit hR0 svoWallSup_isSuccLimit).2 hmin
  have hsucc : rows 1 svoWallSup (svoWallSup + 1) :=
    rowOne_succ_of_limit_min1 hR0 svoWallSup_isSuccLimit hmin
  have hnhw : ¬ HardWall rows svoWallSup :=
    fun hw => hw _ le_rfl _ (lt_add_one _) hsucc
  have hnr2 : ∀ y > svoWallSup, ¬ rows 2 svoWallSup y :=
    fun y hy => not_rowTwo_of_min1 hR0 (by decide) (by decide) hmin hy
  exact ⟨hsvo, hcore, hopen, hmin, hstops, hsucc, hnhw, hnr2⟩

/-- **Conditional SVO `Stops` criterion:** if the native open walls `svoWall d` remain
below `smallVeblenOrdinal`, then `svoWallSup = smallVeblenOrdinal` and
`Stops rows smallVeblenOrdinal` (and `Stops rows (theta stdΩ 2 0 (Ω₁ ^ ω))`). -/
theorem stops_smallVeblenOrdinal_of_kappa_below
    (hcap : ∀ d : ℕ, svoWall d < smallVeblenOrdinal) :
    svoWallSup = smallVeblenOrdinal ∧
    Stops rows smallVeblenOrdinal ∧
    Stops rows (theta stdΩ 2 0 (stdΩ 1 ^ (ω : O))) := by
  have heq : svoWallSup = smallVeblenOrdinal :=
    le_antisymm (Ordinal.iSup_le fun d => (hcap d).le) svoWallSup_spec.1
  have hst : Stops rows smallVeblenOrdinal := heq ▸ svoWallSup_spec.2.2.2.2.1
  exact ⟨heq, hst, by rw [theta_std_two_zero_opow_omega]; exact hst⟩

end KappaAndSvoOpenWalls

/-! ### 2. Exact least native open-wall jump operator `nextOpenWall` below `coreBound` -/

section NextOpenWallOperator

variable {R : Rows} (hR : presents (· ≤ 2) false R)

/-- The unique hard-wall right endpoint `lh(root(x))` of the row-1 component containing `x`,
for any `x < coreBound`. -/
noncomputable def componentEnd {x : O} (hx : x < coreBound) : O :=
  Classical.choose
    ((exists_lh_iff_boundedReach hR).2
      (boundedReach_of_lt_coreBound hR ((root_le (laws hR) x).trans_lt hx)))

theorem componentEnd_spec {x : O} (hx : x < coreBound) :
    IsLh (R 1) (root (R 1) x) (componentEnd hR hx) :=
  Classical.choose_spec
    ((exists_lh_iff_boundedReach hR).2
      (boundedReach_of_lt_coreBound hR ((root_le (laws hR) x).trans_lt hx)))

theorem componentEnd_hardWall {x : O} (hx : x < coreBound) :
    HardWall R (componentEnd hR hx) :=
  wall_of_isLh (laws hR) (root_min (laws hR) x) (componentEnd_spec hR hx)

theorem le_componentEnd {x : O} (hx : x < coreBound) : x ≤ componentEnd hR hx :=
  (componentEnd_spec hR hx).2 (root_mem (laws hR) x)

theorem componentEnd_lt_coreBound {x : O} (hx : x < coreBound) :
    componentEnd hR hx < coreBound :=
  isLh_lt_coreBound hR ((root_le (laws hR) x).trans_lt hx) (componentEnd_spec hR hx)

/-- The **exact least native open wall strictly above `x`** for any `x < coreBound`:
`nextOpenWall hR hx := componentEnd hR hx + 1 = lh(root(x)) + 1`. -/
noncomputable def nextOpenWall {x : O} (hx : x < coreBound) : O :=
  componentEnd hR hx + 1

theorem lt_nextOpenWall {x : O} (hx : x < coreBound) : x < nextOpenWall hR hx :=
  (le_componentEnd hR hx).trans_lt (lt_add_one _)

theorem nextOpenWall_min1 {x : O} (hx : x < coreBound) : Min1 (R 1) (nextOpenWall hR hx) :=
  min1_succ_of_hardWall (componentEnd_hardWall hR hx)

theorem nextOpenWall_openWall {x : O} (hx : x < coreBound) : OpenWall R (nextOpenWall hR hx) :=
  (min1_iff_openWall hR _).1 (nextOpenWall_min1 hR hx)

theorem nextOpenWall_lt_coreBound {x : O} (hx : x < coreBound) : nextOpenWall hR hx < coreBound :=
  RnUnmarkedCore313.add_one_lt_coreBound (componentEnd_lt_coreBound hR hx)

/-- **Exact minimality of `nextOpenWall`:** every `Min1` point `κ > x` satisfies
`nextOpenWall hR hx ≤ κ`. -/
theorem nextOpenWall_le_of_min1 {x κ : O} (hx : x < coreBound)
    (hxκ : x < κ) (hmin : Min1 (R 1) κ) : nextOpenWall hR hx ≤ κ := by
  refine Order.add_one_le_of_lt ?_
  by_contra hge
  have hle : κ ≤ componentEnd hR hx := not_lt.1 hge
  have hrκ : root (R 1) x < κ := (root_le (laws hR) x).trans_lt hxκ
  exact hmin _ hrκ (rows1_between hR hrκ.le hle (componentEnd_spec hR hx).1)

/-- **Exact minimality of `nextOpenWall` (open-wall form):** every `OpenWall` `κ > x`
satisfies `nextOpenWall hR hx ≤ κ`. -/
theorem nextOpenWall_le_of_openWall {x κ : O} (hx : x < coreBound)
    (hxκ : x < κ) (hopen : OpenWall R κ) : nextOpenWall hR hx ≤ κ :=
  nextOpenWall_le_of_min1 hR hx hxκ ((min1_iff_openWall hR _).2 hopen)

/-- **Exact threshold law for `nextOpenWall`:** for any `x < coreBound` and `x < L`,
`¬ R 1 (root (R 1) x) L ↔ nextOpenWall hR hx ≤ L`. -/
theorem not_rowOne_root_iff_nextOpenWall_le {x L : O} (hx : x < coreBound) (hxL : x < L) :
    ¬ R 1 (root (R 1) x) L ↔ nextOpenWall hR hx ≤ L := by
  constructor
  · intro hnr
    by_contra hlt
    have hle : L ≤ componentEnd hR hx := Order.le_of_lt_add_one (not_le.1 hlt)
    have hrL : root (R 1) x ≤ L := (root_le (laws hR) x).trans hxL.le
    exact hnr (rows1_between hR hrL hle (componentEnd_spec hR hx).1)
  · intro hle hr
    exact (lt_of_lt_of_le (lt_add_one (componentEnd hR hx)) hle).not_ge
      ((componentEnd_spec hR hx).2 hr)

end NextOpenWallOperator

/-! ### 3. Uniform-in-level `Stops` and `W ≤ C` exact equivalences on Wilken's tower -/

section UniformTowerStops

/-- Uniform across all levels `n : ℕ`: `thetaSup stdΩ (n + 1) 0 = bigTheta stdΩ (n + 2) 1 0`. -/
theorem thetaSup_eq_bigTheta_succ_one (n : ℕ) :
    thetaSup stdΩ (n + 1) 0 = bigTheta stdΩ (n + 2) 1 0 :=
  (bigTheta_one_eq stdLadder 0 (Nat.succ_pos n)).symm

/-- `oneInf stdΩ` is the exact supremum of the level-`(n + 2)` first collapses
`bigTheta stdΩ (n + 2) 1 0`. -/
theorem oneInf_eq_iSup_bigTheta_one :
    oneInf stdΩ = ⨆ n : ℕ, bigTheta stdΩ (n + 2) 1 0 := by
  unfold oneInf
  refine iSup_congr fun n => thetaSup_eq_bigTheta_succ_one n

/-- `W ≤ C` iff every `bigTheta stdΩ (n + 2) 1 0` lies strictly below `coreBound`. -/
theorem oneInf_le_coreBound_iff_forall_bigTheta_one_lt :
    oneInf stdΩ ≤ coreBound ↔ ∀ n : ℕ, bigTheta stdΩ (n + 2) 1 0 < coreBound := by
  constructor
  · intro h n
    rw [← thetaSup_eq_bigTheta_succ_one n]
    exact (thetaSup_lt_oneInf n).trans_le h
  · intro hall
    rw [oneInf_eq_iSup_bigTheta_one]
    exact Ordinal.iSup_le fun n => (hall n).le

/-- **Uniform chain-domination equivalence for `W ≤ C`:**
`oneInf stdΩ ≤ coreBound` iff every finite Wilken level `thetaSup stdΩ (n + 1) 0` is strictly
dominated by some `(d + 2)`-point `<₂`-chain canonical value `chainValue (d + 2)`. -/
theorem oneInf_le_coreBound_iff_forall_level_lt_chainValue :
    oneInf stdΩ ≤ coreBound ↔
      ∀ n : ℕ, ∃ d : ℕ, thetaSup stdΩ (n + 1) 0 < chainValue (d + 2) := by
  constructor
  · intro h n
    have hlt : thetaSup stdΩ (n + 1) 0 < coreBound := (thetaSup_lt_oneInf n).trans_le h
    rw [coreBound_eq_iSup_chainValue] at hlt
    exact Ordinal.lt_iSup_iff.1 hlt
  · intro hall
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨d, hd⟩ := hall n
    exact hd.le.trans
      (RnKappaIndex.canonical_lt_coreBound
        (RnChainVeblenCube.chainCanon (N := d + 2) (by omega))).le

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- `W ≤ C` iff above every finite Wilken level there is some native `OpenWall` (not necessarily
below `W`). -/
theorem oneInf_le_coreBound_iff_forall_level_exists_openWall :
    oneInf stdΩ ≤ coreBound ↔
      ∀ n : ℕ, ∃ X : O, thetaSup stdΩ (n + 1) 0 < X ∧ OpenWall R X := by
  constructor
  · intro h n
    have hlt : thetaSup stdΩ (n + 1) 0 < coreBound := (thetaSup_lt_oneInf n).trans_le h
    exact ⟨nextOpenWall hR hlt, lt_nextOpenWall hR hlt, nextOpenWall_openWall hR hlt⟩
  · intro hall
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨X, hlt, hopen⟩ := hall n
    exact hlt.le.trans ((coreBound_isGreatest_min1 hR).2 ((min1_iff_openWall hR X).2 hopen))

/-- **Exact Queue 1 (`Stops`) equivalence (open-wall form):**
`Stops R (oneInf stdΩ)` holds iff above every finite Wilken level `thetaSup stdΩ (n + 1) 0`
there is a native `OpenWall` strictly below `oneInf stdΩ`. -/
theorem stops_oneInf_iff_forall_level_exists_openWall :
    Stops R (oneInf stdΩ) ↔
      ∀ n : ℕ, ∃ X : O, thetaSup stdΩ (n + 1) 0 < X ∧ X < oneInf stdΩ ∧ OpenWall R X := by
  constructor
  · intro hS n
    have hle : oneInf stdΩ ≤ coreBound := stops_upper hR (oneInf stdΩ) hS
    have hlt : thetaSup stdΩ (n + 1) 0 < coreBound := (thetaSup_lt_oneInf n).trans_le hle
    have hminW : Min1 (R 1) (oneInf stdΩ) :=
      (stops_iff_min1_of_isSuccLimit hR oneInf_isSuccLimit).1 hS
    have hrlt : root (R 1) (thetaSup stdΩ (n + 1) 0) < oneInf stdΩ :=
      (root_le (laws hR) _).trans_lt (thetaSup_lt_oneInf n)
    obtain ⟨y, hry, hyW, hnr⟩ := hS (root (R 1) (thetaSup stdΩ (n + 1) 0)) hrlt
    have hnext_le : nextOpenWall hR hlt ≤ y := by
      by_contra hlt'
      have hle' : y ≤ componentEnd hR hlt := Order.le_of_lt_add_one (not_le.1 hlt')
      exact hnr (rows1_between hR hry.le hle' (componentEnd_spec hR hlt).1)
    exact ⟨nextOpenWall hR hlt, lt_nextOpenWall hR hlt, hnext_le.trans_lt hyW,
      nextOpenWall_openWall hR hlt⟩
  · intro hall
    refine stops_of_cofinal_openWall fun x hx => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
    obtain ⟨X, hlt, hXW, hopen⟩ := hall n
    exact ⟨X, hn.trans hlt, hXW, hopen⟩

/-- **Exact Queue 1 (`Stops`) equivalence (`Min1` form).** -/
theorem stops_oneInf_iff_forall_level_exists_min1 :
    Stops R (oneInf stdΩ) ↔
      ∀ n : ℕ, ∃ X : O, thetaSup stdΩ (n + 1) 0 < X ∧ X < oneInf stdΩ ∧ Min1 (R 1) X := by
  rw [stops_oneInf_iff_forall_level_exists_openWall hR]
  simp only [min1_iff_openWall hR]

/-- **Exact Queue 1 (`Stops`) equivalence (`HardWall` form).** -/
theorem stops_oneInf_iff_forall_level_exists_hardWall :
    Stops R (oneInf stdΩ) ↔
      ∀ n : ℕ, ∃ H : O, thetaSup stdΩ (n + 1) 0 ≤ H ∧ H < oneInf stdΩ ∧ HardWall R H := by
  constructor
  · intro hS n
    have hle : oneInf stdΩ ≤ coreBound := stops_upper hR (oneInf stdΩ) hS
    have hlt : thetaSup stdΩ (n + 1) 0 < coreBound := (thetaSup_lt_oneInf n).trans_le hle
    obtain ⟨X, hltX, hXW, hopen⟩ := (stops_oneInf_iff_forall_level_exists_openWall hR).1 hS n
    have hnext_le : nextOpenWall hR hlt ≤ X := nextOpenWall_le_of_openWall hR hlt hltX hopen
    exact ⟨componentEnd hR hlt, le_componentEnd hR hlt,
      (lt_add_one _).trans (hnext_le.trans_lt hXW), componentEnd_hardWall hR hlt⟩
  · intro hall
    rw [stops_oneInf_iff_forall_level_exists_openWall hR]
    intro n
    obtain ⟨H, hleH, hHW, hhard⟩ := hall n
    refine ⟨H + 1, hleH.trans_lt (lt_add_one H), ?_,
      (min1_iff_openWall hR _).1 (min1_succ_of_hardWall hhard)⟩
    simpa [Order.succ_eq_add_one] using oneInf_isSuccLimit.succ_lt hHW

/-- **Exact `nextOpenWall` characterization of `Stops R (oneInf stdΩ)`:**
`Stops R (oneInf stdΩ)` holds iff `oneInf stdΩ ≤ coreBound` and `nextOpenWall` maps every
finite Wilken level strictly below `oneInf stdΩ`. -/
theorem stops_oneInf_iff_le_coreBound_and_nextOpenWall_lt :
    Stops R (oneInf stdΩ) ↔
      ∃ h : oneInf stdΩ ≤ coreBound,
        ∀ n : ℕ, nextOpenWall hR ((thetaSup_lt_oneInf n).trans_le h) < oneInf stdΩ := by
  constructor
  · intro hS
    have hle : oneInf stdΩ ≤ coreBound := stops_upper hR (oneInf stdΩ) hS
    refine ⟨hle, fun n => ?_⟩
    obtain ⟨X, hlt, hXW, hopen⟩ := (stops_oneInf_iff_forall_level_exists_openWall hR).1 hS n
    exact (nextOpenWall_le_of_openWall hR ((thetaSup_lt_oneInf n).trans_le hle) hlt hopen).trans_lt
      hXW
  · rintro ⟨hle, hnext⟩
    rw [stops_oneInf_iff_forall_level_exists_openWall hR]
    intro n
    have hlt := (thetaSup_lt_oneInf n).trans_le hle
    exact ⟨nextOpenWall hR hlt, lt_nextOpenWall hR hlt, hnext n, nextOpenWall_openWall hR hlt⟩

/-- **Exact row-1 root non-reachability test at finite levels:**
`Stops R (oneInf stdΩ)` holds iff no finite Wilken level's row-1 component root
`root (R 1) (thetaSup stdΩ (n + 1) 0)` reaches `oneInf stdΩ` in row 1. -/
theorem stops_oneInf_iff_not_rowOne_root_from_levels :
    Stops R (oneInf stdΩ) ↔
      ∀ n : ℕ, ¬ R 1 (root (R 1) (thetaSup stdΩ (n + 1) 0)) (oneInf stdΩ) := by
  rw [stops_iff_min1_of_isSuccLimit hR oneInf_isSuccLimit]
  constructor
  · intro hmin n hr
    exact hmin _ ((root_le (laws hR) _).trans_lt (thetaSup_lt_oneInf n)) hr
  · intro hall u hu hr
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hu
    have hu_level : R 1 u (thetaSup stdΩ (n + 1) 0) :=
      rows1_between hR hn.le (thetaSup_lt_oneInf n).le hr
    have hroot_le_u : root (R 1) (thetaSup stdΩ (n + 1) 0) ≤ u := root_le_of hu_level
    have hroot_u : R 1 (root (R 1) (thetaSup stdΩ (n + 1) 0)) u :=
      rows1_between hR hroot_le_u hn.le (root_mem (laws hR) _)
    exact hall n ((laws hR).trans hroot_u hr)

/-- **Uniform `Rich` + chain-domination collapse to `C = W` and `Stops`:**
if `Rich R (oneInf stdΩ)` and every finite Wilken level is dominated by some `chainValue (d + 2)`,
then `coreBound = oneInf stdΩ` and `Stops R (oneInf stdΩ)`. -/
theorem stops_oneInf_of_rich_and_domination
    (hRich : Rich R (oneInf stdΩ))
    (hDom : ∀ n : ℕ, ∃ d : ℕ, thetaSup stdΩ (n + 1) 0 < chainValue (d + 2)) :
    coreBound = oneInf stdΩ ∧ Stops R (oneInf stdΩ) := by
  have hle : coreBound ≤ oneInf stdΩ := (rich_iff hR _).1 hRich
  have hge : oneInf stdΩ ≤ coreBound :=
    (oneInf_le_coreBound_iff_forall_level_lt_chainValue).2 hDom
  have heq : coreBound = oneInf stdΩ := le_antisymm hle hge
  have hstops : Stops R (oneInf stdΩ) := by
    rw [← heq]
    exact (stops_iff_min1_of_isSuccLimit hR
      HeightCoreThetaDichotomy.coreBound_isSuccLimit).2
      (RnBeyondCore.coreBound_min1_of hR)
  exact ⟨heq, hstops⟩

end UniformTowerStops

/-! ### 4. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nOmegaSqPlus1 : NONote := ⟨.oadd nTwo.val 1 nOne.val, by decide⟩
private def nOmegaCube : NONote := ⟨.oadd nThree.val 1 .zero, by decide⟩
private def nPowOmegaSqPlus1 : NONote := ⟨.oadd nOmegaSqPlus1.val 1 .zero, by decide⟩
private def nPowOmegaCube : NONote := ⟨.oadd nOmegaCube.val 1 .zero, by decide⟩

/-- `lh(ω^(ω² + 1)) = ω^(ω² + 1) + ω² + 3` (`endpoint` check below `ε₀`). -/
theorem r1calc_endpoint_pow_omegaSq_plus_one :
    endpoint nPowOmegaSqPlus1.val =
      .oadd nOmegaSqPlus1.val 1 (.oadd nTwo.val 1 nThree.val) := by decide

theorem r1calc_interval_pow_omegaSq_plus_one :
    intervalCheck nPowOmegaSqPlus1
      ⟨.oadd nOmegaSqPlus1.val 1 (.oadd nTwo.val 1 nThree.val), by decide⟩ = true := by decide

/-- `ω^(ω² + 1) + ω² + 4` is the least pure-`R₁` open wall above `ω^(ω² + 1)`
(strictly beyond `endpoint`). -/
theorem r1calc_interval_pow_omegaSq_plus_one_past_wall :
    intervalCheck nPowOmegaSqPlus1
      ⟨.oadd nOmegaSqPlus1.val 1 (.oadd nTwo.val 1 nFour.val), by decide⟩ = false := by decide

/-- `lh(ω^(ω³)) = ω^(ω³) + ω³ + 3` (`endpoint` check below `ε₀`). -/
theorem r1calc_endpoint_pow_omegaCube :
    endpoint nPowOmegaCube.val =
      .oadd nOmegaCube.val 1 (.oadd nThree.val 1 nThree.val) := by decide

theorem r1calc_interval_pow_omegaCube :
    intervalCheck nPowOmegaCube
      ⟨.oadd nOmegaCube.val 1 (.oadd nThree.val 1 nThree.val), by decide⟩ = true := by decide

/-- `ω^(ω³) + ω³ + 4` is the least pure-`R₁` open wall above `ω^(ω³)`. -/
theorem r1calc_interval_pow_omegaCube_past_wall :
    intervalCheck nPowOmegaCube
      ⟨.oadd nOmegaCube.val 1 (.oadd nThree.val 1 nFour.val), by decide⟩ = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsUniformLower

#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.kappaVal_openWall
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.coreBound_eq_iSup_kappaVal
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.svoStep_strictMono
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.svoWall_strictMono
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.svoWall_spec
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.svoWallSup_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.svoWallSup_spec
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.stops_smallVeblenOrdinal_of_kappa_below
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.componentEnd_spec
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.componentEnd_hardWall
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.nextOpenWall_openWall
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.nextOpenWall_lt_coreBound
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.nextOpenWall_le_of_min1
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.nextOpenWall_le_of_openWall
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.not_rowOne_root_iff_nextOpenWall_le
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.thetaSup_eq_bigTheta_succ_one
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.oneInf_eq_iSup_bigTheta_one
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.oneInf_le_coreBound_iff_forall_bigTheta_one_lt
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.oneInf_le_coreBound_iff_forall_level_lt_chainValue
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.oneInf_le_coreBound_iff_forall_level_exists_openWall
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.stops_oneInf_iff_forall_level_exists_openWall
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.stops_oneInf_iff_forall_level_exists_min1
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.stops_oneInf_iff_forall_level_exists_hardWall
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.stops_oneInf_iff_le_coreBound_and_nextOpenWall_lt
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.stops_oneInf_iff_not_rowOne_root_from_levels
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.stops_oneInf_of_rich_and_domination
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.r1calc_endpoint_pow_omegaSq_plus_one
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.r1calc_interval_pow_omegaSq_plus_one
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.r1calc_interval_pow_omegaSq_plus_one_past_wall
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.r1calc_endpoint_pow_omegaCube
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.r1calc_interval_pow_omegaCube
#print axioms LogicUnity.CrossRepo.HeightStopsUniformLower.r1calc_interval_pow_omegaCube_past_wall

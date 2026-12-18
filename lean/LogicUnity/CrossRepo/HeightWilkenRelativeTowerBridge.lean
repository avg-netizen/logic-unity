import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.HeightStopsUniformLower
import LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu
import LogicUnity.CrossRepo.Wilken2021UpsilonInf
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import R1Calculator

/-!
# HEIGHT (`C = W`): All-Level Relative Wilken Tower Closure & Absorption,
# `smallVeblenOrdinal`–`svoWallSup`–`A` Trichotomy, Limit-Epsilon `κ`-Evaluation,
# and Uniform All-Level `Rich`/`Stops` Bridge

Advances `ROADMAP.md` Queue 1 (**HEIGHT**, `coreBound = Wilken2021.oneInf stdΩ`, both `Stops`
and `Rich` directions) unconditionally against the repository:

1. **All-level relative Wilken tower closure and absorption (`thetaSup (baseΩ α)` vs `towerID`):**
   - `thetaSup_mono_base0`: monotonicity of `thetaSup Ω n 0` in the base `Ω 0` when higher
     cardinals agree (`∀ k, Ω (k + 1) = Ω' (k + 1)`).
   - `thetaSup_baseΩ_eq_towerID_of_lt`: for every `m : ℕ` and every `IsE1 α` with
     `α < towerID (m + 1)`, **`thetaSup (baseΩ α) (m + 2) 0 = towerID (m + 1)`** (and
     `thetaSup (baseΩ α) (r + 1) 0 = towerID r` for all `r ≥ m + 1`).
   - `thetaSup_baseΩ_lt_towerID_succ`: for every `m : ℕ`, every `k ≤ m`, and every `IsE1 α`
     with `α < towerID (m + 1)`, **`thetaSup (baseΩ α) (k + 1) 0 < towerID (m + 1)`**
     (generalizing `HeightRichChain3Tower.nextEps_lt_towerID_succ` from `k = 0` to all `k ≤ m`).
   - `isEpsLimit_thetaSup_baseΩ_succ`: for every `IsE1 α` and `k : ℕ`,
     `thetaSup (baseΩ α) (k + 2) 0` is an epsilon limit (`IsEpsLimit`), strictly above
     `nextEps α` and `nextEps α * (ω + 1)`.
   - `thetaSup_baseΩ_le_towerID_succ_of_le`: for `α ≤ towerID m`,
     `thetaSup (baseΩ α) (m + 1) 0 < towerID (m + 1)`.

2. **Unconditional `smallVeblenOrdinal` vs `A` and `svoWallSup` vs `coreBound` trichotomy (`Stops`):**
   - `svoStep_le_nativeChainIndex`: `∀ d : ℕ, svoStep d ≤ nativeChainIndex d < A`
     (and `theta stdΩ 2 0 (stdΩ 1 ^ (d + 1)) ≤ nativeChainIndex d`).
   - `svoWall_le_nativeChainRoot`: `∀ d : ℕ, svoWall d ≤ nativeChainRoot rows d < chainValue (d + 2)`.
   - `svoWallSup_eq_kappaVal_of_svo_lt_A`: `smallVeblenOrdinal < A → svoWallSup = kappaVal rows smallVeblenOrdinal < coreBound`.
   - `svoWallSup_eq_coreBound_of_svo_eq_A`: `smallVeblenOrdinal = A → svoWallSup = coreBound`.
   - `svo_lt_A_iff_svoWallSup_lt_coreBound` and `smallVeblenOrdinal_trichotomy`: exact
     unconditional 3-way classification of `smallVeblenOrdinal` relative to `nativeChainIndex 1`
     and `A`.

3. **General limit-epsilon `κ`-evaluation and `Stops` transfer (`Stops`):**
   - `kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit`: for any `IsEpsLimit E` with `E < A`,
     `kappaVal R E = ⨆ β : {β : O // β < E ∧ (ω : O) ^ β = β}, lhVal β.1`.
   - `kappaVal_le_of_eps_lhVal_le_of_isEpsLimit` & `kappaVal_le_opow_of_isEpsLimit`: upper
     bounds on `kappaVal R E` solely from epsilon walls `< E`.
   - `stops_of_isEpsLimit_mu_lt_nextEps`: if `IsEpsLimit E`, `E < A`, and every epsilon
     `β < E` has `muVal R β < nextEps β`, then `kappaVal R E = E`, `TerminalCapClosed R E`,
     `Min1 (R 1) E`, `OpenWall R E`, `Stops R E`, and `E < coreBound`.

4. **Uniform all-level (`n : ℕ`) `HEIGHT` (`Stops` + `Rich`) `muVal`–`muBase` bridge:**
   - `no_muVal_ge_thetaSup_below_towerID_succ`: if `muVal R α ≤ muBase 1 α` on epsilons
     `< towerID (n + 1)` below `A`, then `∀ α < towerID (n + 1), α < A → ω^α = α → muVal R α < thetaSup (baseΩ α) (n + 1) 0`.
   - `chainValue_lt_towerID_succ_of_rel_lhVal_bound`: if `nativeChainIndex (n + 1) < towerID (n + 2)`
     and `lhVal (nativeChainIndex (n + 1)) < thetaSup (baseΩ (nativeChainIndex (n + 1))) (n + 2) 0`,
     then `chainValue (n + 3) < towerID (n + 2)`.
   - `rich_oneInf_of_uniform_rel_lhVal_bound`: uniform all-`n` criterion for
     `Rich R (oneInf stdΩ)` and `coreBound ≤ oneInf stdΩ`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge

open Classical Ordinal OriginalProblems.Patterns Set
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (towerID nativeChainIndex towerID_eq_thetaSup towerID_lt_W iSup_towerID
   nativeChainIndex_lt_A iSup_nativeChainIndex)
open LogicUnity.CrossRepo.DotWilkenHeightTowerDescent (nest_epsilon_generic)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
  (IsEpsLimit nextEps_mono stops_and_walls_of_eps_le_nativeChainIndex_one
   stops_or_chainValue_three_lt_smallVeblenOrdinal)
open LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
  (thetaSup_baseΩ_one_eq_nextEps muBase_one_lt_thetaSup_of_lt_towerID_succ
   towerID_succ_isLeast_muBase)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   kappaVal_eq_self_iff_terminalCapClosed stops_and_walls_of_terminalCapClosed_le)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (nativeChainRoot nativeChainRoot_stops_spec nativeChainRoot_interleaves_chainValue
   nativeChainIndex_isEps)
open LogicUnity.CrossRepo.HeightStopsUniformLower
  (svoWall svoWall_eq svoWallSup svoWallSup_spec)
open LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu
  (lhVal_lt_eps_opow_succ kappaVal_le_eps_opow_succ)
open LogicUnity.CrossRepo.HeightThetaSvo
  (theta_std_two_zero_opow_nat theta_std_two_zero_opow_omega
   svo_lt_bigTheta_std_two_three_zero bigTheta_std_two_three_zero_lt_thetaSup)
open LogicUnity.CrossRepo.HeightUniformLevels (coreBound_eq_iSup_chainValue)
open LogicUnity.CrossRepo.HeightRichChainUpper (chainValue_two_lt_gamma0
  rich_oneInf_iff_forall_exists_towerID_chainValue)
open LogicUnity.CrossRepo.NativeMuFirstLevel (eps_limit eps_principal nextEps_pos)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (wall_lt_eps_of_mu_lt_nextEps)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_strictMono lhVal_strictMono
   kappaVal_le_lhVal le_kappaVal kappaVal_lt_coreBound lhVal_lt_coreBound
   kappaVal_limit iSup_lhVal_eq_kappaVal_limit lhVal_valueIndex iSup_kappaVal_eq_coreBound)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue chainCanon)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal
  (svoStep_le_valueIndex_chain smallVeblenOrdinal_le_canonicalAnswer)
open LogicUnity.CrossRepo.FiniteArityVeblen (svoStep svo_eq_iSup svoStep_mono)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open LogicUnity.CrossRepo.NativeMuFirstLevel (nextEps_spec)

/-! ### Section 1: All-Level Relative Wilken Tower Closure & Absorption -/

section RelativeWilkenTower

section SharedHigherCardinals

variable {Ω Ω' : ℕ → O} (E : ∀ k, Ω (k + 1) = Ω' (k + 1)) {n : ℕ}
include E

private theorem highHull_local {m : ℕ} (hm : 0 < m) {a b x : O}
    (hi : ∀ k, m < k → k < n → theta Ω n k = theta Ω' n k)
    (lo : ∀ z < a, theta Ω n m z = theta Ω' n m z) (h : C Ω n m a b x) : C Ω' n m a b x := by
  induction h with
  | lowΩ u => exact .lowΩ (by cases m with | zero => contradiction | succ k => rwa [← E k])
  | lowβ u => exact .lowβ u
  | add _ _ i j => exact .add i j
  | @high k z mk kn u _ i =>
    rw [hi k mk kn]
    exact .high mk kn (by rw [← E (k + 1)]; exact u) i
  | @self z u _ i => rw [lo z u]; exact .self u i

private theorem highLe_local {m : ℕ} (hm : 0 < m) (mn : m < n) (a : O)
    (hi : ∀ k, m < k → k < n → theta Ω n k = theta Ω' n k)
    (lo : ∀ z < a, theta Ω n m z = theta Ω' n m z) : theta Ω n m a ≤ theta Ω' n m a := by
  by_cases l : theta Ω' n m a < Ω' (m + 1)
  · obtain ⟨_, cl, mem⟩ := theta_spec mn l
    refine theta_le_of_candidate mn ⟨by rwa [E], fun x hx lx => cl x (highHull_local E hm hi lo hx)
      (by rwa [← E]), ?_⟩
    exact highHull_local (fun k => (E k).symm) hm (fun k u v => (hi k u v).symm)
      (fun z u => (lo z u).symm) mem
  exact (theta_le mn).trans ((E m).le.trans (le_of_not_gt l))

private theorem highEq_local (m : ℕ) (hm : 0 < m) (mn : m < n) : theta Ω n m = theta Ω' n m := by
  have hi : ∀ k, m < k → k < n → theta Ω n k = theta Ω' n k := by
    intro k u v
    exact highEq_local k (hm.trans u) v
  funext a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    exact le_antisymm (highLe_local E hm mn a hi ih) (highLe_local (fun k => (E k).symm) hm mn a
      (fun k u v => (hi k u v).symm) (fun z u => (ih z u).symm))
termination_by n - m

private theorem backHull_local (L : Ladder Ω) (hn : 0 < n) {a b x : O} (a2 : a < Ω 2)
    (bl : b < Ω 1) (cl : ∀ y, C Ω n 0 a b y → y < Ω 1 → y < b)
    (h : C Ω n 0 a b x) (c : O) : C Ω' n 0 c b x := by
  induction h with
  | lowΩ u => exact .lowβ (cl _ (.lowΩ u) (u.trans (L.lt_succ 0)))
  | lowβ u => exact .lowβ u
  | add _ _ i j => exact .add i j
  | @high k z mk kn u _ i =>
    rw [highEq_local E k mk kn]
    exact .high mk kn (by rw [← E (k + 1)]; exact u) i
  | @self z u t _ =>
    exact .lowβ (cl _ (.self u t) (theta_lt_of_Tp L hn (Tp_of_lt_dom L
      (lt_dom L le_rfl hn bl.le t (u.trans a2)))))

private theorem shifted_local (L : Ladder Ω) (hn : 0 < n) {D : O} (d2 : D < Ω 2)
    (mem : ∀ a b, C Ω n 0 a b D) (pay : Ω' 0 ≤ theta Ω n 0 D) (dl : theta Ω n 0 D < Ω 1)
    (a : O) (a2 : a < Ω 2) (l : theta Ω n 0 (D + a) < Ω 1) :
    theta Ω' n 0 a ≤ theta Ω n 0 (D + a) := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    let b := theta Ω n 0 (D + a)
    have ab := L.principal 2 d2 a2
    obtain ⟨_, cl, ma⟩ := theta_spec hn l
    have base : Ω' 0 ≤ b := by
      by_cases e : a = 0
      · simpa [b, e] using pay
      exact pay.trans (theta_lt_theta hn (lt_add_of_pos_right D (pos_iff_ne_zero.mpr e)) l (mem _ _) dl).le
    have fwd : ∀ x, C Ω' n 0 a b x → C Ω n 0 (D + a) b x := by
      intro x hx
      induction hx with
      | lowΩ u => exact .lowβ (u.trans_le base)
      | lowβ u => exact .lowβ u
      | add _ _ i j => exact .add i j
      | @high k z mk kn u _ i =>
        rw [← highEq_local E k mk kn]
        exact .high mk kn (by rw [E (k + 1)]; exact u) i
      | @self z u _ i =>
        have dz : C Ω n 0 (D + a) b (D + z) := .add (mem _ _) i
        have v := add_lt_add_right u D
        have t := theta_lt_of_Tp L hn (Tp_of_lt_dom L (lt_dom L le_rfl hn l.le dz (v.trans ab)))
        exact .lowβ ((ih z u (u.trans a2) t).trans_lt (theta_lt_theta hn v l dz t))
    refine theta_le_of_candidate hn ⟨by rw [← E]; exact l, fun x hx lx => cl x (fwd x hx)
      (by rw [E]; exact lx), ?_⟩
    apply backHull_local E L hn ab l cl _ a
    exact mem_of_summands L fun e he => summand_mem L hn ma e (summand_add_right he)

/-- Monotonicity of `theta Ω n 0` in the base `Ω 0` when all higher cardinals agree. -/
theorem theta_zero_mono_base0 (L' : Ladder Ω') (hn : 0 < n) (h0 : Ω 0 ≤ Ω' 0)
    (a : O) (a2 : a < Ω' 2) :
    theta Ω n 0 a ≤ theta Ω' n 0 a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    by_cases l : theta Ω' n 0 a < Ω' 1
    · let b := theta Ω' n 0 a
      obtain ⟨_, cl', ma'⟩ := theta_spec hn l
      have hbase : Ω' 0 ≤ b := Omega_le_theta hn L'
      have fwd : ∀ x, C Ω n 0 a b x → C Ω' n 0 a b x := by
        intro x hx
        induction hx with
        | lowΩ u => exact .lowΩ (u.trans_le h0)
        | lowβ u => exact .lowβ u
        | add _ _ i j => exact .add i j
        | @high k z mk kn u _ i =>
          rw [highEq_local E k mk kn]
          exact .high mk kn (by rw [← E (k + 1)]; exact u) i
        | @self z u _ i =>
          have t' := theta_lt_of_Tp L' hn (Tp_of_lt_dom L' (lt_dom L' le_rfl hn l.le i (u.trans a2)))
          have hlt : theta Ω' n 0 z < b := cl' _ (.self u i) t'
          exact .lowβ ((ih z u (u.trans a2)).trans_lt hlt)
      refine theta_le_of_candidate hn ⟨by rw [E 0]; exact l,
        fun x hx lx => cl' x (fwd x hx) (by rw [← E 0]; exact lx), ?_⟩
      exact backHull_local (fun k => (E k).symm) L' hn a2 l cl' ma' a
    · exact (theta_le hn).trans ((E 0).le.trans (le_of_not_gt l))

/-- Monotonicity of `thetaSup Ω n 0` in the base `Ω 0` when all higher cardinals agree. -/
theorem thetaSup_mono_base0 (L : Ladder Ω) (L' : Ladder Ω') (hn : 0 < n) (h0 : Ω 0 ≤ Ω' 0) :
    thetaSup Ω n 0 ≤ thetaSup Ω' n 0 := by
  have hT : ∀ x, T Ω n 0 x → T Ω' n 0 x := by
    intro x hx
    induction hx with
    | lowΩ u => exact .lowΩ (u.trans_le h0)
    | lowβ u => exact (zero_le.not_gt u).elim
    | add _ _ i j => exact .add i j
    | @high k z mk kn u _ i =>
      rw [highEq_local E k mk kn]
      exact .high mk kn (by rw [← E (k + 1)]; exact u) i
    | @self z u _ i =>
      have z2 : z < Ω' 2 := by rw [← E 1]; exact u
      have hle : theta Ω n 0 z ≤ theta Ω' n 0 z := theta_zero_mono_base0 E L' hn h0 z z2
      have t' := theta_lt_of_Tp L' hn (Tp_of_lt_dom L' (lt_dom L' le_rfl hn zero_le i z2))
      have hlt' : theta Ω' n 0 z < thetaSup Ω' n 0 := (T_iff_lt_thetaSup L' hn t').mp (.self z2 i)
      exact (T_iff_lt_thetaSup L' hn (hle.trans_lt t')).mpr (hle.trans_lt hlt')
  refine le_of_forall_lt fun x hx => ?_
  have hx1 : x < Ω 1 := hx.trans (thetaSup_lt L hn)
  have hxT : T Ω n 0 x := (T_iff_lt_thetaSup L hn hx1).mpr hx
  have hx1' : x < Ω' 1 := by rw [← E 0]; exact hx1
  exact (T_iff_lt_thetaSup L' hn hx1').mp (hT x hxT)

/-- Generalized stage inclusion: if `Ω' 0 < thetaSup Ω (m + 2) 0`, then every `T Ω' (m + 2) 0`-term
lies in `T Ω (m + 2) 0`, hence `thetaSup Ω' (m + 2) 0 ≤ thetaSup Ω (m + 2) 0`. -/
theorem thetaSup_le_of_base0_lt_thetaSup (L : Ladder Ω) (L' : Ladder Ω') (m : ℕ)
    (hlt : Ω' 0 < thetaSup Ω (m + 2) 0) :
    thetaSup Ω' (m + 2) 0 ≤ thetaSup Ω (m + 2) 0 := by
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hlt
  let D := bigTheta Ω (m + 2) j 1
  have hn : 0 < m + 2 := Nat.zero_lt_succ _
  have h1 : 1 < m + 2 := by omega
  have dc := bigTheta_collapse L h1 j
  have d2 : D < Ω 2 := dc.1
  have mem : ∀ a b, C Ω (m + 2) 0 a b D := dc.2 0 (by decide)
  have eq : theta Ω (m + 2) 0 D = bigTheta Ω (m + 2) j 0 := (bigTheta_of_lt h1).symm
  have dl : theta Ω (m + 2) 0 D < Ω 1 :=
    eq.trans_lt ((Ordinal.le_iSup (fun k => bigTheta Ω (m + 2) k 0) j).trans_lt (thetaSup_lt L hn))
  have pay : Ω' 0 ≤ theta Ω (m + 2) 0 D := hj.le.trans eq.ge
  have hT : ∀ x, T Ω' (m + 2) 0 x → T Ω (m + 2) 0 x := by
    intro x hx
    induction hx with
    | lowΩ u =>
      exact (T_iff_lt_thetaSup L hn ((u.trans_le pay).trans dl)).mpr (u.trans hlt)
    | lowβ u => exact (zero_le.not_gt u).elim
    | add _ _ i j => exact .add i j
    | @high k z mk kn u _ i =>
      rw [← highEq_local E k mk kn]
      exact .high mk kn (by rw [E (k + 1)]; exact u) i
    | @self z u _ i =>
      have z2 : z < Ω 2 := by rw [E 1]; exact u
      have dz : T Ω (m + 2) 0 (D + z) := .add (mem _ _) i
      have v := L.principal 2 d2 z2
      have t := theta_lt_of_Tp L hn (Tp_of_lt_dom L (lt_dom L le_rfl hn zero_le dz v))
      have r := shifted_local E L hn d2 mem pay dl z z2 t
      exact (T_iff_lt_thetaSup L hn (r.trans_lt t)).mpr
        (r.trans_lt ((T_iff_lt_thetaSup L hn t).mp (.self v dz)))
  refine le_of_forall_lt fun x hx => ?_
  have hx1' : x < Ω' 1 := hx.trans (thetaSup_lt L' hn)
  have hx1 : x < Ω 1 := by rw [E 0]; exact hx1'
  exact (T_iff_lt_thetaSup L hn hx1).mp (hT x ((T_iff_lt_thetaSup L' hn hx1').mpr hx))

end SharedHigherCardinals

/-- For any `IsE1 α` with `α < ω₁`, `stdΩ` and `baseΩ α` agree at every positive cardinal level. -/
theorem stdΩ_succ_eq_baseΩ_succ {α : O} (hα1 : α < ω₁) (k : ℕ) :
    stdΩ (k + 1) = baseΩ α (k + 1) :=
  (baseΩ_succ_of_lt_omega1 hα1 k).symm

/-- **Exact Higher-Level Absorption of Wilken's Tower:**
for every `m : ℕ` and every `IsE1 α` with `α < towerID (m + 1)`, the relativized Wilken level
`thetaSup (baseΩ α) (m + 2) 0` equals `towerID (m + 1)` exactly. -/
theorem thetaSup_baseΩ_eq_towerID_of_lt {m : ℕ} {α : O}
    (hα : IsE1 α) (hlt : α < towerID (m + 1)) :
    thetaSup (baseΩ α) (m + 2) 0 = towerID (m + 1) := by
  have hW : α < oneInf stdΩ := hlt.trans (towerID_lt_W (m + 1))
  have hα1 : α < ω₁ := hW.trans (stdΩ_one ▸ oneInf_lt stdLadder)
  have hE : ∀ k, stdΩ (k + 1) = baseΩ α (k + 1) := stdΩ_succ_eq_baseΩ_succ hα1
  have hM := baseLadder hα
  have h0 : stdΩ 0 ≤ baseΩ α 0 := by
    rw [stdΩ_zero, baseΩ_zero]
    rcases hα with rfl | heps
    · exact le_rfl
    · exact (one_lt_of_eps heps).le
  rw [towerID_eq_thetaSup (m + 1)] at hlt ⊢
  apply le_antisymm
  · exact thetaSup_le_of_base0_lt_thetaSup hE stdLadder hM m (by simpa [baseΩ_zero] using hlt)
  · exact thetaSup_mono_base0 hE stdLadder hM (Nat.zero_lt_succ _) h0

/-- **All Higher Levels Are Absorbed:** for `IsE1 α` with `α < towerID (m + 1)` and any
`r ≥ m + 1`, `thetaSup (baseΩ α) (r + 1) 0 = towerID r`. -/
theorem thetaSup_baseΩ_eq_towerID_of_ge {m r : ℕ} {α : O}
    (hα : IsE1 α) (hlt : α < towerID (m + 1)) (hr : m + 1 ≤ r) :
    thetaSup (baseΩ α) (r + 1) 0 = towerID r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hmono : towerID (m + 1) ≤ towerID (r' + 1) := by
    rw [towerID_eq_thetaSup, towerID_eq_thetaSup]
    exact thetaSup_mono stdLadder (Nat.zero_lt_succ _) (by omega)
  exact thetaSup_baseΩ_eq_towerID_of_lt hα (hlt.trans_le hmono)

/-- **All-Level Relative Wilken Tower Closure:**
for every `m : ℕ`, every `k ≤ m`, and every `IsE1 α` with `α < towerID (m + 1)`,
the relativized `(k + 1)`-level Wilken collapse `thetaSup (baseΩ α) (k + 1) 0` stays strictly
below `towerID (m + 1)`. (At `k = 0`, this recovers `HeightRichChain3Tower.nextEps_lt_towerID_succ`.) -/
theorem thetaSup_baseΩ_lt_towerID_succ {m k : ℕ} {α : O}
    (hk : k ≤ m) (hα : IsE1 α) (hlt : α < towerID (m + 1)) :
    thetaSup (baseΩ α) (k + 1) 0 < towerID (m + 1) := by
  have hM := baseLadder hα
  have hlt_sup : thetaSup (baseΩ α) (k + 1) 0 < thetaSup (baseΩ α) (m + 2) 0 := by
    have h1 : thetaSup (baseΩ α) (k + 1) 0 ≤ thetaSup (baseΩ α) (m + 1) 0 :=
      thetaSup_mono hM (Nat.zero_lt_succ k) (by omega)
    exact h1.trans_lt (thetaSup_lt_succ hM (Nat.zero_lt_succ m))
  rwa [thetaSup_baseΩ_eq_towerID_of_lt hα hlt] at hlt_sup

/-- For every `m : ℕ` and every `IsE1 α` with `α ≤ towerID m`,
`thetaSup (baseΩ α) (m + 1) 0 < towerID (m + 1)`. -/
theorem thetaSup_baseΩ_lt_towerID_succ_of_le {m : ℕ} {α : O}
    (hα : IsE1 α) (hle : α ≤ towerID m) :
    thetaSup (baseΩ α) (m + 1) 0 < towerID (m + 1) := by
  have hlt : α < towerID (m + 1) := by
    refine hle.trans_lt ?_
    rw [towerID_eq_thetaSup, towerID_eq_thetaSup]
    exact thetaSup_lt_succ stdLadder (Nat.zero_lt_succ m)
  exact thetaSup_baseΩ_lt_towerID_succ le_rfl hα hlt

/-- Every positive relative Wilken tower level `thetaSup (baseΩ α) (k + 2) 0` (`IsE1 α`, `k : ℕ`)
is an epsilon limit (`IsEpsLimit`), strictly above `nextEps α` and `nextEps α * (ω + 1)`. -/
theorem isEpsLimit_thetaSup_baseΩ_succ {α : O} (hα : IsE1 α) (k : ℕ) :
    IsEpsLimit (thetaSup (baseΩ α) (k + 2) 0) := by
  have hM := baseLadder hα
  have hEps : (ω : O) ^ thetaSup (baseΩ α) (k + 2) 0 = thetaSup (baseΩ α) (k + 2) 0 := by
    rw [thetaSup_eq_nest hM (Nat.zero_lt_succ _)]
    exact (nest_epsilon_generic hM (Nat.zero_lt_succ _)).1
  refine ⟨hEps, fun β hβ => ?_⟩
  have hβ_lt : β < baseΩ α 1 := hβ.trans (thetaSup_lt hM (Nat.zero_lt_succ _))
  have hnest_gt : baseΩ α 1 < nest (baseΩ α) (k + 2) 1 := by
    have h1 := (nest_epsilon_generic hM (show 1 < k + 2 by omega)).2
    exact h1
  have hβ_lt_nest : β < nest (baseΩ α) (k + 2) 1 := hβ_lt.trans hnest_gt
  have hsum_lt_nest : baseΩ α 1 + β < nest (baseΩ α) (k + 2) 1 :=
    (principal_of_eps (nest_epsilon_generic hM (show 1 < k + 2 by omega)).1) hnest_gt hβ_lt_nest
  have hdom_nest : nest (baseΩ α) (k + 2) 1 < thetaLimSup (baseΩ α) 1 := by
    rw [nest_eq hM (by omega : 1 ≤ k + 2)]
    exact (lt_thetaSup hM (by omega : 1 < k + 2 + 1) 1).trans_le
      (by
        unfold thetaLimSup
        have X := Ordinal.le_iSup (fun d : ℕ => thetaSup (baseΩ α) (d + 1 + 1) 1) (k + 1)
        simpa only [show k + 1 + 1 + 1 = k + 2 + 1 by omega] using X)
  have hdom_sum : baseΩ α 1 + β < thetaLimSup (baseΩ α) 1 := hsum_lt_nest.trans hdom_nest
  have hβ_lt_e : β < thetaLim (baseΩ α) 0 (baseΩ α 1 + β) :=
    lt_thetaLim_add hM (dvd_refl (baseΩ α 1)) hβ_lt hdom_sum
  have he_eps : (ω : O) ^ thetaLim (baseΩ α) 0 (baseΩ α 1 + β) =
      thetaLim (baseΩ α) 0 (baseΩ α 1 + β) :=
    ((thetaLim_epsilon_iff (m := 0) hM hdom_sum).2 le_self_add).1
  have hT1 : TLim (baseΩ α) 1 (baseΩ α 1) := by
    rw [← thetaLim_zero hM 1]
    exact TLim.high le_rfl (hM.pos _) (TLim.lowΩ (hM.pos 1))
  have hstar_lt : starLim (baseΩ α) 0 (baseΩ α 1 + β) <
      thetaLim (baseΩ α) 0 (nest (baseΩ α) (k + 2) 1) := by
    have hle : starLim (baseΩ α) 0 (baseΩ α 1 + β) ≤ β := by
      have h1 := starLim_add_low hM hT1 hβ_lt
      rw [starLim_Omega1 hM, max_eq_right (zero_le : (0 : O) ≤ β)] at h1
      exact h1
    have hne : thetaSup (baseΩ α) (k + 2) 0 = thetaLim (baseΩ α) 0 (nest (baseΩ α) (k + 2) 1) := by
      rw [thetaSup_eq_nest hM (Nat.zero_lt_succ _), nest, if_pos (Nat.zero_lt_succ _)]
    rw [← hne]
    exact hle.trans_lt hβ
  have he_lt : thetaLim (baseΩ α) 0 (baseΩ α 1 + β) < thetaSup (baseΩ α) (k + 2) 0 := by
    have hne : thetaSup (baseΩ α) (k + 2) 0 = thetaLim (baseΩ α) 0 (nest (baseΩ α) (k + 2) 1) := by
      rw [thetaSup_eq_nest hM (Nat.zero_lt_succ _), nest, if_pos (Nat.zero_lt_succ _)]
    rw [hne]
    exact thetaLim_lt_of_lt (m := 0) hM hdom_sum hdom_nest hsum_lt_nest hstar_lt
  exact (nextEps_le_of_lt_eps hβ_lt_e he_eps).trans_lt he_lt

end RelativeWilkenTower

/-! ### Section 2: Unconditional `smallVeblenOrdinal`–`svoWallSup`–`A` Trichotomy (`Stops`) -/

section SvoWallDichotomy

private abbrev rows := RnWilken313.rows
private theorem hR0 : presents (· ≤ 2) false rows := RnWilken313.presents_rows

private theorem kappaVal_mono {R : Rows} (hR : presents (· ≤ 2) false R) {a b : O}
    (hab : a ≤ b) (hb : b < A) : kappaVal R a ≤ kappaVal R b := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact (kappaVal_strictMono hR hlt hb).le
  · exact le_rfl

/-- Every finite-arity Veblen step `svoStep d = theta stdΩ 2 0 (stdΩ 1 ^ (d + 1))` lies at or
below `nativeChainIndex d < A`. -/
theorem svoStep_le_nativeChainIndex (d : ℕ) :
    svoStep d ≤ nativeChainIndex d ∧ nativeChainIndex d < A :=
  ⟨svoStep_le_valueIndex_chain d, nativeChainIndex_lt_A d⟩

/-- Wilken-coordinate form of `svoStep_le_nativeChainIndex`. -/
theorem theta_opow_nat_le_nativeChainIndex (d : ℕ) :
    theta stdΩ 2 0 (stdΩ 1 ^ ((d + 1 : ℕ) : O)) ≤ nativeChainIndex d := by
  rw [theta_std_two_zero_opow_nat d]
  exact (svoStep_le_nativeChainIndex d).1

/-- Every SVO open wall `svoWall d = kappaVal rows (svoStep d)` is bounded by
`nativeChainRoot rows d < chainValue (d + 2)`. -/
theorem svoWall_le_nativeChainRoot (d : ℕ) :
    svoWall d ≤ nativeChainRoot rows d ∧ nativeChainRoot rows d < chainValue (d + 2) := by
  have hle : svoWall d ≤ nativeChainRoot rows d := by
    rw [svoWall_eq d]
    exact kappaVal_mono hR0 (svoStep_le_nativeChainIndex d).1 (nativeChainIndex_lt_A d)
  have hlt : nativeChainRoot rows d < chainValue (d + 2) :=
    (nativeChainRoot_interleaves_chainValue hR0 d).1
  exact ⟨hle, hlt⟩

/-- If `smallVeblenOrdinal < A`, then `svoWallSup` is exactly `kappaVal rows smallVeblenOrdinal`
(hence strictly below `coreBound`). -/
theorem svoWallSup_eq_kappaVal_of_svo_lt_A (hA : smallVeblenOrdinal < A) :
    svoWallSup = kappaVal rows smallVeblenOrdinal ∧ svoWallSup < coreBound := by
  have hlim : IsSuccLimit smallVeblenOrdinal := by
    have heps : (ω : O) ^ smallVeblenOrdinal = smallVeblenOrdinal := by
      have hne : smallVeblenOrdinal ≠ 0 := by
        have h1 : (1 : O) < svoStep 0 := FiniteArityVeblen.one_lt_svoStep 0
        exact ((zero_lt_one.trans h1).trans_le (svo_eq_iSup ▸ Ordinal.le_iSup svoStep 0)).ne'
      exact opow_eq_self_of_cofinal hne fun x hx => by
        rw [svo_eq_iSup] at hx
        obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 hx
        have he : (ω : O) ^ svoStep d = svoStep d := RnSmallVeblenOrdinal.omega0_opow_svoStep d
        exact ⟨svoStep d, he, hd, (Ordinal.le_iSup svoStep d).trans_eq svo_eq_iSup.symm⟩
    exact isSuccLimit_of_eps heps
  have heq : svoWallSup = kappaVal rows smallVeblenOrdinal := by
    apply le_antisymm
    · refine Ordinal.iSup_le fun d => ?_
      rw [svoWall_eq d]
      have hle : svoStep d ≤ smallVeblenOrdinal :=
        (Ordinal.le_iSup svoStep d).trans_eq svo_eq_iSup.symm
      exact kappaVal_mono hR0 hle hA
    · rw [kappaVal_limit hR0 hlim hA]
      refine Ordinal.iSup_le fun ⟨ξ, hξ⟩ => ?_
      rw [svo_eq_iSup] at hξ
      obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 hξ
      have h1 : kappaVal rows ξ ≤ svoWall d := by
        rw [svoWall_eq d]
        exact kappaVal_mono hR0 hd.le ((svoStep_le_nativeChainIndex d).1.trans_lt (nativeChainIndex_lt_A d))
      exact h1.trans (Ordinal.le_iSup svoWall d)
  exact ⟨heq, heq ▸ kappaVal_lt_coreBound hR0 hA⟩

/-- If `smallVeblenOrdinal = A`, then `svoWallSup = coreBound` (and `A < bigTheta stdΩ 2 3 0 < towerID 1`). -/
theorem svoWallSup_eq_coreBound_of_svo_eq_A (hA : smallVeblenOrdinal = A) :
    svoWallSup = coreBound ∧ A < bigTheta stdΩ 2 3 0 ∧ bigTheta stdΩ 2 3 0 < towerID 1 := by
  have heq : svoWallSup = coreBound := by
    apply le_antisymm svoWallSup_spec.2.1
    rw [← iSup_kappaVal_eq_coreBound hR0]
    refine Ordinal.iSup_le fun ⟨ξ, hξ⟩ => ?_
    have hξ' : ξ < smallVeblenOrdinal := by
      change ξ < A at hξ
      rwa [← hA] at hξ
    rw [svo_eq_iSup] at hξ'
    obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 hξ'
    have h1 : kappaVal rows ξ ≤ svoWall d := by
      rw [svoWall_eq d]
      exact kappaVal_mono hR0 hd.le ((svoStep_le_nativeChainIndex d).1.trans_lt (nativeChainIndex_lt_A d))
    exact h1.trans (Ordinal.le_iSup svoWall d)
  refine ⟨heq, ?_, ?_⟩
  · rw [← hA]; exact svo_lt_bigTheta_std_two_three_zero
  · rw [towerID_eq_thetaSup 1]; exact bigTheta_std_two_three_zero_lt_thetaSup

/-- Exact unconditional equivalence: `smallVeblenOrdinal < A ↔ svoWallSup < coreBound`. -/
theorem svo_lt_A_iff_svoWallSup_lt_coreBound :
    smallVeblenOrdinal < A ↔ svoWallSup < coreBound := by
  constructor
  · exact fun h => (svoWallSup_eq_kappaVal_of_svo_lt_A h).2
  · intro hlt
    rcases (smallVeblenOrdinal_le_canonicalAnswer).lt_or_eq with h | heq
    · exact h
    · exact ((svoWallSup_eq_coreBound_of_svo_eq_A heq).1 ▸ hlt).false.elim

/-- **Unconditional 3-way classification of `smallVeblenOrdinal` relative to `nativeChainIndex 1`
and `A = canonicalAnswer 2`:**
- Branch 1 (`smallVeblenOrdinal ≤ nativeChainIndex 1`): `Stops rows smallVeblenOrdinal`,
  `kappaVal rows smallVeblenOrdinal = smallVeblenOrdinal`, `svoWallSup = smallVeblenOrdinal`,
  and `∀ d, svoWall d = svoStep d`.
- Branch 2 (`nativeChainIndex 1 < smallVeblenOrdinal < A`): `chainValue 3 < smallVeblenOrdinal < A`
  and `svoWallSup = kappaVal rows smallVeblenOrdinal < coreBound`.
- Branch 3 (`smallVeblenOrdinal = A`): `svoWallSup = coreBound` and `A < bigTheta stdΩ 2 3 0 < towerID 1`. -/
theorem smallVeblenOrdinal_trichotomy :
    (smallVeblenOrdinal ≤ nativeChainIndex 1 ∧
      Stops rows smallVeblenOrdinal ∧
      kappaVal rows smallVeblenOrdinal = smallVeblenOrdinal ∧
      svoWallSup = smallVeblenOrdinal ∧
      ∀ d : ℕ, svoWall d = svoStep d) ∨
    (nativeChainIndex 1 < smallVeblenOrdinal ∧
      smallVeblenOrdinal < A ∧
      chainValue 3 < smallVeblenOrdinal ∧
      svoWallSup = kappaVal rows smallVeblenOrdinal ∧
      svoWallSup < coreBound) ∨
    (smallVeblenOrdinal = A ∧
      svoWallSup = coreBound ∧
      A < bigTheta stdΩ 2 3 0 ∧
      bigTheta stdΩ 2 3 0 < towerID 1) := by
  rcases stops_or_chainValue_three_lt_smallVeblenOrdinal hR0 with h1 | h2
  · left
    obtain ⟨hle, hltA, hkap, _, _, hst, _⟩ := h1
    have hsup : svoWallSup = smallVeblenOrdinal := by
      rw [(svoWallSup_eq_kappaVal_of_svo_lt_A hltA).1, hkap]
    have hwall : ∀ d : ℕ, svoWall d = svoStep d := by
      intro d
      rw [svoWall_eq d]
      have hd_le : svoStep d ≤ nativeChainIndex 1 :=
        ((Ordinal.le_iSup svoStep d).trans_eq svo_eq_iSup.symm).trans hle
      have hd_eps : (ω : O) ^ svoStep d = svoStep d := RnSmallVeblenOrdinal.omega0_opow_svoStep d
      exact (stops_and_walls_of_eps_le_nativeChainIndex_one hR0 hd_le hd_eps).2.2.1
    exact ⟨hle, hst, hkap, hsup, hwall⟩
  · obtain ⟨hgt, hcv⟩ := h2
    rcases (smallVeblenOrdinal_le_canonicalAnswer).lt_or_eq with hltA | heqA
    · right; left
      obtain ⟨heq, hltC⟩ := svoWallSup_eq_kappaVal_of_svo_lt_A hltA
      exact ⟨hgt, hltA, hcv, heq, hltC⟩
    · right; right
      obtain ⟨heqC, hltB, hltT⟩ := svoWallSup_eq_coreBound_of_svo_eq_A heqA
      exact ⟨heqA, heqC, hltB, hltT⟩

end SvoWallDichotomy

/-! ### Section 3: General Limit-Epsilon `κ`-Evaluation and `Stops` Transfer (`Stops`) -/

section LimitEpsilonKappa

variable {R : Rows}

/-- For any epsilon-limit ordinal `E < A` (`IsEpsLimit E`), `kappaVal R E` is completely
determined by the hard walls `lhVal β` at epsilon indices `β < E`. -/
theorem kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit (hR : presents (· ≤ 2) false R)
    {E : O} (hE : IsEpsLimit E) (hEA : E < A) :
    kappaVal R E = ⨆ β : {β : O // β < E ∧ (ω : O) ^ β = β}, lhVal β.1 := by
  haveI : Small.{0} {β : O // β < E ∧ (ω : O) ^ β = β} :=
    small_of_injective (f := fun x : {β : O // β < E ∧ (ω : O) ^ β = β} => (⟨x.1, x.2.1⟩ : Set.Iio E))
      fun _ _ h => Subtype.ext (congrArg (fun y : Set.Iio E => y.1) h)
  have hlim : IsSuccLimit E := isSuccLimit_of_eps hE.1
  rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hEA]
  apply le_antisymm
  · refine Ordinal.iSup_le fun ⟨ξ, hξ⟩ => ?_
    have hne_lt : nextEps ξ < E := hE.2 ξ hξ
    have hlt : lhVal ξ < lhVal (nextEps ξ) := lhVal_strictMono (lt_nextEps ξ) (hne_lt.trans hEA)
    exact hlt.le.trans (Ordinal.le_iSup (fun β : {β : O // β < E ∧ (ω : O) ^ β = β} => lhVal β.1)
      ⟨nextEps ξ, hne_lt, nextEps_isEps ξ⟩)
  · refine Ordinal.iSup_le fun ⟨β, hβ, _⟩ => ?_
    exact Ordinal.le_iSup (fun ξ : Set.Iio E => lhVal ξ.1) ⟨β, hβ⟩

/-- Upper bound on `kappaVal R E` for any epsilon-limit `E < A` solely from epsilon walls `< E`. -/
theorem kappaVal_le_of_eps_lhVal_le_of_isEpsLimit (hR : presents (· ≤ 2) false R)
    {E B : O} (hE : IsEpsLimit E) (hEA : E < A)
    (hB : ∀ β < E, (ω : O) ^ β = β → lhVal β ≤ B) :
    kappaVal R E ≤ B := by
  rw [kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit hR hE hEA]
  exact Ordinal.iSup_le fun ⟨β, hβ, hβe⟩ => hB β hβ hβe

/-- Power-bound form for any epsilon-limit `E < A` and any ordinal `q : O`:
if every epsilon `β < E` satisfies `lhVal β ≤ E ^ q`, then `kappaVal R E ≤ E ^ q`. -/
theorem kappaVal_le_opow_of_isEpsLimit (hR : presents (· ≤ 2) false R)
    {E q : O} (hE : IsEpsLimit E) (hEA : E < A)
    (hq : ∀ β < E, (ω : O) ^ β = β → lhVal β ≤ E ^ q) :
    kappaVal R E ≤ E ^ q :=
  kappaVal_le_of_eps_lhVal_le_of_isEpsLimit hR hE hEA hq

/-- **Uniform `Stops` transfer to any epsilon-limit `E < A` from sub-`nextEps` `μ`-bounds:**
if `IsEpsLimit E`, `E < A`, and every epsilon `β < E` satisfies `muVal R β < nextEps β`, then
`kappaVal R E = E`, `TerminalCapClosed R E`, `Min1 (R 1) E`, `OpenWall R E`, `Stops R E`,
and `E < coreBound`. -/
theorem stops_of_isEpsLimit_mu_lt_nextEps (hR : presents (· ≤ 2) false R)
    {E : O} (hE : IsEpsLimit E) (hEA : E < A)
    (hmu : ∀ β < E, (ω : O) ^ β = β → muVal R β < nextEps β) :
    kappaVal R E = E ∧
    TerminalCapClosed R E ∧
    Min1 (R 1) E ∧
    OpenWall R E ∧
    Stops R E ∧
    E < coreBound := by
  have hkap_all : ∀ β ≤ E, (ω : O) ^ β = β → kappaVal R β = β := by
    intro β
    induction β using WellFoundedLT.induction with
    | _ β ih =>
      intro hβE hβe
      rw [HeightStopsAlpha1PlusMu.kappaVal_eq_self_iff_eps_walls_lt hR (hβE.trans_lt hEA) hβe]
      intro γ hγβ hγe
      have hγE : γ < E := hγβ.trans_le hβE
      have hkapγ : kappaVal R γ = γ := ih γ hγβ hγE.le hγe
      have hwall : lhVal γ < nextEps γ :=
        wall_lt_eps_of_mu_lt_nextEps hR (hγE.trans hEA) hγe (nextEps_spec γ) (hmu γ hγE hγe)
          (nextEps_isEps γ) (hkapγ.symm ▸ lt_nextEps γ)
      exact hwall.trans_le (nextEps_le_of_lt_eps hγβ hβe)
  have hkap : kappaVal R E = E := hkap_all E le_rfl hE.1
  have htc : TerminalCapClosed R E :=
    (kappaVal_eq_self_iff_terminalCapClosed hR hEA hE.1).1 hkap
  have hmin : Min1 (R 1) E := hkap ▸ (kappaVal_spec hR hEA).1
  have how : OpenWall R E := (min1_iff_openWall hR E).1 hmin
  have hlim : IsSuccLimit E := isSuccLimit_of_eps hE.1
  have hst : Stops R E := (stops_iff_min1_of_isSuccLimit hR hlim).2 hmin
  have hltC : E < coreBound := hkap ▸ kappaVal_lt_coreBound hR hEA
  exact ⟨hkap, htc, hmin, how, hst, hltC⟩

end LimitEpsilonKappa

/-! ### Section 4: Uniform All-Level (`n : ℕ`) `HEIGHT` (`Stops` + `Rich`) Bridge -/

section UniformAllLevelBridge

variable {R : Rows}

/-- **All-level (`n : ℕ`) `muVal ≤ muBase` barrier below `towerID (n + 1)`:**
if `muVal R α ≤ muBase 1 α` on all epsilons `α < towerID (n + 1)` below `A`, then no such `α`
can satisfy `thetaSup (baseΩ α) (n + 1) 0 ≤ muVal R α`. -/
theorem no_muVal_ge_thetaSup_below_towerID_succ (n : ℕ)
    (hle : ∀ α < towerID (n + 1), α < A → (ω : O) ^ α = α → muVal R α ≤ muBase 1 α) :
    ∀ α < towerID (n + 1), α < A → (ω : O) ^ α = α →
      muVal R α < thetaSup (baseΩ α) (n + 1) 0 := by
  intro α hα hαA hαe
  exact (hle α hα hαA hαe).trans_lt (muBase_one_lt_thetaSup_of_lt_towerID_succ n hαe hα)

/-- **Uniform all-level (`n : ℕ`) `chainValue (n + 3) < towerID (n + 2)` placement:**
for every `n : ℕ`, if `nativeChainIndex (n + 1) < towerID (n + 2)` and the terminal wall
`lhVal (nativeChainIndex (n + 1))` stays below the relative `(n + 2)`-level Wilken collapse
`thetaSup (baseΩ (nativeChainIndex (n + 1))) (n + 2) 0`, then `chainValue (n + 3) < towerID (n + 2)`. -/
theorem chainValue_lt_towerID_succ_of_rel_lhVal_bound (n : ℕ)
    (hidx : nativeChainIndex (n + 1) < towerID (n + 2))
    (hlh : lhVal (nativeChainIndex (n + 1)) <
      thetaSup (baseΩ (nativeChainIndex (n + 1))) (n + 2) 0) :
    chainValue (n + 3) < towerID (n + 2) := by
  have heq : lhVal (nativeChainIndex (n + 1)) = chainValue (n + 3) :=
    lhVal_valueIndex (chainCanon (N := n + 3) (by omega))
  rw [← heq]
  have hαe : IsE1 (nativeChainIndex (n + 1)) := Or.inr (nativeChainIndex_isEps hR0 (n + 1))
  exact hlh.trans (thetaSup_baseΩ_lt_towerID_succ (m := n + 1) (k := n + 1) le_rfl hαe hidx)

/-- **Uniform all-level (`n : ℕ`) criterion for `Rich R (oneInf stdΩ)` and `coreBound ≤ oneInf stdΩ`:**
if for every `n : ℕ`, `nativeChainIndex (n + 1) < towerID (n + 2)` and
`lhVal (nativeChainIndex (n + 1)) < thetaSup (baseΩ (nativeChainIndex (n + 1))) (n + 2) 0`,
then `Rich R (oneInf stdΩ)` and `coreBound ≤ oneInf stdΩ`. -/
theorem rich_oneInf_of_uniform_rel_lhVal_bound (hR : presents (· ≤ 2) false R)
    (hidx : ∀ n : ℕ, nativeChainIndex (n + 1) < towerID (n + 2))
    (hlh : ∀ n : ℕ, lhVal (nativeChainIndex (n + 1)) <
      thetaSup (baseΩ (nativeChainIndex (n + 1))) (n + 2) 0) :
    Rich R (oneInf stdΩ) ∧ coreBound ≤ oneInf stdΩ := by
  have hrich : Rich R (oneInf stdΩ) := by
    rw [rich_oneInf_iff_forall_exists_towerID_chainValue hR]
    intro d
    cases d with
    | zero =>
      refine ⟨1, ?_⟩
      rw [towerID_eq_thetaSup 1]
      exact HeightTowerLocChains.chainValue_two_lt_thetaSup_two
    | succ n =>
      exact ⟨n + 2, chainValue_lt_towerID_succ_of_rel_lhVal_bound n (hidx n) (hlh n)⟩
  exact ⟨hrich, (rich_iff hR (oneInf stdΩ)).mp hrich⟩

end UniformAllLevelBridge

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1SanityChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.1 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.1 1 nOne.1, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.1 1 .zero, by decide⟩
private def nOmegaPowOmegaWall : NONote := ⟨.oadd nOmega.1 1 (.oadd nOne.1 1 nOne.1), by decide⟩
private def nOmegaPowOmegaPast : NONote := ⟨.oadd nOmega.1 1 (.oadd nOne.1 1 nTwo.1), by decide⟩
private def nOmegaPowOmegaPlus1 : NONote := ⟨.oadd nOmegaPlus1.1 1 .zero, by decide⟩
private def nOmegaPowOmegaPlus1Wall : NONote := ⟨.oadd nOmegaPlus1.1 1 (.oadd nOne.1 1 nTwo.1), by decide⟩
private def nOmegaPowOmegaPlus1Past : NONote := ⟨.oadd nOmegaPlus1.1 1 (.oadd nOne.1 1 nThree.1), by decide⟩

theorem r1calc_endpoint_omegaPowOmega : endpoint nOmegaPowOmega.val = nOmegaPowOmegaWall.val := by decide
theorem r1calc_interval_omegaPowOmega_wall :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaWall = true := by decide
theorem r1calc_interval_omegaPowOmega_past :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaPast = false := by decide
theorem r1calc_endpoint_omegaPowOmegaPlus1 :
    endpoint nOmegaPowOmegaPlus1.val = nOmegaPowOmegaPlus1Wall.val := by decide
theorem r1calc_interval_omegaPowOmegaPlus1_wall :
    intervalCheck nOmegaPowOmegaPlus1 nOmegaPowOmegaPlus1Wall = true := by decide
theorem r1calc_interval_omegaPowOmegaPlus1_past :
    intervalCheck nOmegaPowOmegaPlus1 nOmegaPowOmegaPlus1Past = false := by decide

end R1SanityChecks

end LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge

#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.thetaSup_mono_base0
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.thetaSup_baseΩ_eq_towerID_of_lt
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.thetaSup_baseΩ_eq_towerID_of_ge
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.thetaSup_baseΩ_lt_towerID_succ
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.thetaSup_baseΩ_lt_towerID_succ_of_le
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.isEpsLimit_thetaSup_baseΩ_succ
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.svoStep_le_nativeChainIndex
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.theta_opow_nat_le_nativeChainIndex
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.svoWall_le_nativeChainRoot
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.svoWallSup_eq_kappaVal_of_svo_lt_A
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.svoWallSup_eq_coreBound_of_svo_eq_A
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.svo_lt_A_iff_svoWallSup_lt_coreBound
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.smallVeblenOrdinal_trichotomy
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.kappaVal_le_of_eps_lhVal_le_of_isEpsLimit
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.kappaVal_le_opow_of_isEpsLimit
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.stops_of_isEpsLimit_mu_lt_nextEps
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.no_muVal_ge_thetaSup_below_towerID_succ
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.chainValue_lt_towerID_succ_of_rel_lhVal_bound
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.rich_oneInf_of_uniform_rel_lhVal_bound
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.r1calc_endpoint_omegaPowOmega
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.r1calc_interval_omegaPowOmega_past
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.r1calc_endpoint_omegaPowOmegaPlus1
#print axioms LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge.r1calc_interval_omegaPowOmegaPlus1_past

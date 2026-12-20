import LogicUnity.CrossRepo.JointPinsClosureChainPassage

/-!
# Least Moving Cluster: Reach-Top Stabilization, Strict-Below Agreement, and Marking Reduction

Extending A-R2179 (`JointPinsClosureChainPassage.moving_cluster_in_gap`) for Active #2
(`JOINTPINS`, E-side, `S_E = C_E`).

At a least moving cluster `j` (`NoMovingCluster o d j`, `AnyMotion o d j`, `ReachCofinal j j`,
`j ≤ t` under `QuietObstruction q d t δ` and `LeastObstructionBound δ`):

1. `j < t`, `¬Step j`, `QuietRoof q j`, and for `j ⋖ k`, `Reach j k`, `k ≤ t`, and `¬AnyMotion o d k`.
2. Every cofinal predecessor `p ∈ (d, j)` with `Reach p j` is non-cofinal and carries a full
   `ChainNode d u p t δ l_p` (hence `RowGuard d p t δ`).
3. **Reach-top stabilization:** `j` has a greatest reach `l` (`j < k ≤ l ≤ t`), and there exists
   a threshold `p₀ ∈ (d, j)` with `Reach p₀ j` such that *every* `p ∈ [p₀, j)` with `Reach p j`
   shares the **exact same greatest reach `l`** (`IsGreatest {z | Reach p z} l`) and carries a
   `ChainNode d u p t δ l` and `GuardTest d p k_p l`.
4. **Strict-below agreement and at-`j` jump dichotomy:** For every `e : E n x y` with `y n < δ`,
   `i < n`, `j ≤ y i ≤ t`, `Reach j (y i)`, and `Marked (Response n x y E E) (y n) d d`:
   - `Marked (Response n x y E E) (y n) p p` for every `p ∈ [d, j)` with `Reach p j`,
   - `∀ m ≤ n, x m < j → x m = y m` (unconditional strict-below agreement),
   - `j ≤ x i` (unconditional floor at `j`), and
   - for `x m = j`: either `x m = y m`, or `k < y m ∧ y m ≤ y i ∧ Reach j (y m) ∧ AnyMotion o d (y m) ∧ QuietRoof q (y m)`
     (in particular `y m ≠ k`, so `x m = y m` is forced whenever `y i ≤ k`).
5. **Exact reduction of `RowGuard d j t δ`:** `RowGuard d j t δ` is equivalent to the single
   residual condition `Marked (Response n x y E E) (y n) j j` on reached marked rows (since
   strict-below agreement is already unconditional, and marking at `j` forces `x m = j → x m = y m`
   via `marked_finite`), and implies `RootGuard o d j k l`, `GuardTest d j k l`, and
   `LandingTest d j j l`.
6. **Anatomy of unmarked response drops:** For any stabilized predecessor `p ≥ p₀` with `Reach p j`,
   a finite support `< y n` forces every `Response` either to keep `j ≤ f j` or to land `f j`
   strictly in `(p, j)` on another stabilized moving predecessor with `Reach (f j) j` and the same
   greatest reach `l` (and `f l ≤ l` whenever `l ∈ F`).
7. **Interval decomposition:** Every `v ∈ (d, j)` with `¬Reach v j` is bracketed inside a
   `ChainWindow o d u p t δ` for the least cofinal predecessor `p > v` with `Reach p j`.
8. **Gap upgrade (`stabilized_moving_cluster_in_gap`):** Upgrades `moving_cluster_in_gap` with the
   stabilized cluster data, strict-below agreement, at-`j` jump dichotomy, and `l = t ∨ l < w`
   (with `l = t → j ≤ a`).
-/

namespace LogicUnity.CrossRepo.JointPinsClosureMovingCluster

open LogicUnity.CrossRepo.JointPinsClosure
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsFiniteGapRigidity
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t r δ u v w j k l : Ω} {m n s i : ℕ} {x y z : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- Bundled hypotheses for a least moving cluster `j` inside a quiet obstruction. -/
structure MovingCluster (hreg : OmegaRegular Ω) (q d j t δ : Ω) : Prop where
  quiet : QuietObstruction q d t δ
  least : LeastObstructionBound δ
  bound : j ≤ t
  no_cluster : NoMovingCluster (botElem hreg) d j
  moves : AnyMotion (botElem hreg) d j
  cofinal : ReachCofinal j j

section Basic

variable {hreg}
variable (D : MovingCluster hreg q d j t δ)
include D

theorem MovingCluster.lt_start : d < j :=
  D.moves.choose_spec.1

theorem MovingCluster.lt_top : j < t :=
  D.bound.lt_of_ne fun h => by
    subst h
    exact D.quiet.no_top hreg D.moves.choose_spec

theorem MovingCluster.nonstep : ¬Step j := by
  rintro ⟨z', hz⟩
  obtain ⟨v', hzv, hvj, _⟩ := D.cofinal z' hz.lt
  exact hz.2 hzv hvj

theorem MovingCluster.quiet_roof : QuietRoof q j :=
  ChainActive.quiet hreg (Or.inr D.moves) D.quiet D.bound

theorem MovingCluster.succ_le_top (H : j ⋖ k) : k ≤ t :=
  le_of_not_gt (H.2 D.lt_top)

theorem MovingCluster.succ_safe (H : j ⋖ k) : ¬AnyMotion (o) d k :=
  QuietObstruction.safe_succ hreg D.quiet D.moves H (D.succ_le_top H)

theorem MovingCluster.succ_reach (H : j ⋖ k) : Reach j k :=
  (next_iff H).mpr (mover_recurrent hreg D.quiet D.moves.choose_spec D.bound D.nonstep)

theorem MovingCluster.reach_bound (R : Reach j v) : v ≤ t := by
  have V := D.quiet.limit.1.trans_le D.lt_start.le
  exact D.quiet.base.top.2 (reach_trans (Reach.lower D.quiet.base.top.1 V.le D.bound) R)

theorem MovingCluster.exists_top : ∃ l, IsGreatest {v' | Reach j v'} l ∧ j < l ∧ l ≤ t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l', R⟩ := bounded_reach_top (fun _ hv => D.reach_bound hv)
  obtain ⟨k', H⟩ := exists_covBy_of_noMaxOrder j
  exact ⟨l', R, H.lt.trans_le (R.2 (D.succ_reach H)), D.reach_bound R.1⟩

theorem MovingCluster.pred_active (g : d ≤ p) (R : Reach p j) : ChainActive (o) d p :=
  ChainActive.before hreg (Or.inr D.moves) R g

theorem MovingCluster.pred_moves (g : d < p) (R : Reach p j) : AnyMotion (o) d p :=
  (D.pred_active g.le R).resolve_left g.ne'

theorem MovingCluster.pred_node (g : d < p) (h : p < j) (R : Reach p j) :
    ∃ u l_p, d ≤ u ∧ ChainActive (o) d u ∧ ChainNode d u p t δ l_p := by
  have M := D.pred_moves g R
  have Rp : Reach d p :=
    (D.quiet.limit.reach hreg D.quiet.lt.le).2.lower g.le (h.le.trans D.bound)
  obtain ⟨u', du, A⟩ := reach_parent_of_gap hreg Rp g (D.no_cluster _ h M)
  have L : ChainActive (o) d u' := ChainActive.before hreg (Or.inr M) A.reach du
  have Np : ¬Step p := no_step_of_reach R h
  obtain ⟨l_p, Cnode⟩ := (D.no_cluster.nodes hreg D.quiet D.least D.bound) p h Np u' L A
  exact ⟨u', l_p, du, L, Cnode⟩

theorem MovingCluster.pred_row (g : d ≤ p) (h : p < j) (R : Reach p j) :
    RowGuard d p t δ := by
  rcases g.eq_or_lt with rfl | g'
  · exact RowGuard.base D.quiet
  · obtain ⟨_, _, _, _, Cnode⟩ := D.pred_node g' h R
    exact Cnode.row

end Basic

section Stabilization

variable {hreg}
variable (D : MovingCluster hreg q d j t δ)
include D

/-- Cofinal reach-top stabilization: there is a threshold `p₀ ∈ (d, j)` with `Reach p₀ j`
such that every cofinal predecessor `p ∈ [p₀, j)` with `Reach p j` shares the exact same
greatest reach `l` as `j`, and carries a `ChainNode d u p t δ l` and `GuardTest d p k_p l`. -/
theorem MovingCluster.stabilized_reach (Rl : IsGreatest {v' | Reach j v'} l) :
    ∃ p₀, d < p₀ ∧ p₀ < j ∧ Reach p₀ j ∧
      ∀ p, p₀ ≤ p → p < j → Reach p j →
        IsGreatest {v' | Reach p v'} l ∧
        (∃ u, d ≤ u ∧ ChainActive (o) d u ∧ ChainNode d u p t δ l) ∧
        (∃ k_p, p ⋖ k_p ∧ GuardTest d p k_p l) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let Lset : Set Ω := {r' | ∃ p, d < p ∧ p < j ∧ Reach p j ∧ IsGreatest {v' | Reach p v'} r'}
  have hne : Lset.Nonempty := by
    obtain ⟨p', dp, pj, Rpj⟩ := D.cofinal d D.lt_start
    obtain ⟨_, lp, _, _, Cn⟩ := D.pred_node dp pj Rpj
    exact ⟨lp, p', dp, pj, Rpj, Cn.top⟩
  obtain ⟨lstar, ⟨p₀, dp₀, p₀j, Rp₀j, Top₀⟩, hmin⟩ := (@wellFounded_lt Ω _ _).has_min Lset hne
  have h_le : l ≤ lstar := Top₀.2 (reach_trans Rp₀j Rl.1)
  have h_eq_all : ∀ p, p₀ ≤ p → p < j → Reach p j → IsGreatest {v' | Reach p v'} lstar := by
    intro p p₀p pj Rpj
    obtain ⟨_, lp, _, _, Cn⟩ := D.pred_node (dp₀.trans_le p₀p) pj Rpj
    have hlp_le : lp ≤ lstar := Top₀.2 (reach_trans (Rp₀j.lower p₀p pj.le) Cn.top.1)
    have hlstar_le : lstar ≤ lp := le_of_not_gt (hmin lp ⟨p, dp₀.trans_le p₀p, pj, Rpj, Cn.top⟩)
    exact (le_antisymm hlp_le hlstar_le) ▸ Cn.top
  have hcof_lstar : ReachCofinal j lstar := by
    intro z' hz
    obtain ⟨p', hp, pj, Rpj⟩ := D.cofinal (max z' p₀) (max_lt hz p₀j)
    have zp : z' < p' := (le_max_left z' p₀).trans_lt hp
    have p₀p : p₀ ≤ p' := (le_max_right z' p₀).trans hp.le
    exact ⟨p', zp, pj, (h_eq_all p' p₀p pj Rpj).1⟩
  have hjlstar : Reach j lstar :=
    hcof_lstar.closed hreg D.lt_start ((reach_le Rl.1).trans h_le)
  have hlstar_eq : lstar = l := le_antisymm (Rl.2 hjlstar) h_le
  refine ⟨p₀, dp₀, p₀j, Rp₀j, ?_⟩
  intro p p₀p pj Rpj
  have htop : IsGreatest {v' | Reach p v'} l := hlstar_eq ▸ h_eq_all p p₀p pj Rpj
  obtain ⟨u', lp, du, Lu, Cn⟩ := D.pred_node (dp₀.trans_le p₀p) pj Rpj
  have hlpeq : lp = l := le_antisymm (htop.2 Cn.top.1) (Cn.top.2 htop.1)
  subst hlpeq
  have M_p : AnyMotion (o) d p := D.pred_moves (dp₀.trans_le p₀p) Rpj
  exact ⟨htop, ⟨u', du, Lu, Cn⟩, Cn.guard hreg D.quiet du M_p⟩

end Stabilization

section RowAgreement

variable {hreg}
variable (D : MovingCluster hreg q d j t δ)
include D

theorem MovingCluster.pred_marked (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (dp : d ≤ p) (pj : p < j) (Rpj : Reach p j) :
    Marked (Response n x y E E) (y n) p p :=
  (D.pred_row dp pj Rpj e V s (pj.le.trans g) v (reach_trans Rpj R) M).1

theorem MovingCluster.agree_lt (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (r : m ≤ n) (h : x m < j) : x m = y m := by
  obtain ⟨p', hp, pj, Rpj⟩ := D.cofinal (max d (x m)) (max_lt D.lt_start h)
  have dp : d ≤ p' := (le_max_left d (x m)).trans hp.le
  have xmp : x m ≤ p' := (le_max_right d (x m)).trans hp.le
  exact (D.pred_row dp pj Rpj e V s (pj.le.trans g) v (reach_trans Rpj R) M).2 m r xmp

theorem MovingCluster.floor_at (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) : j ≤ x i :=
  le_of_not_gt fun h => h.not_ge (g.trans_eq (D.agree_lt e V s g v R M s.le h).symm)

/-- At-`j` jump dichotomy: if `x m = j`, then either `x m = y m`, or `y m` jumps strictly past
`j ⋖ k` to a moving quiet roof `y m ≤ y i` reached from `j`. -/
theorem MovingCluster.at_j_dichotomy (H : j ⋖ k) (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (r : m ≤ n) (h : x m = j) :
    x m = y m ∨
    (k < y m ∧ y m ≤ y i ∧ Reach j (y m) ∧ AnyMotion (o) d (y m) ∧ QuietRoof q (y m)) := by
  rcases (e.shape.le m r).eq_or_lt with heq | hlt
  · exact Or.inl heq
  · right
    have hxi : j ≤ x i := D.floor_at e V s g v R M
    have hmi : m ≤ i := le_of_not_gt fun him =>
      hxi.not_gt ((e.shape.left i m him r).trans_eq h)
    have hmn : m < n := hmi.trans_lt s
    have hymi : y m ≤ y i := hmi.eq_or_lt.elim (fun e' => (congrArg y e').le)
      (fun hlt' => (e.shape.right m i hlt' s.le).le)
    have Mjm : Motion (o) (y n) j (y m) :=
      h ▸ descend hreg e (reach_refl _) hmn (e.shape.right m n hmn le_rfl) hlt
    have Mdm : AnyMotion (o) d (y m) := moves_chain hreg D.moves ⟨_, Mjm⟩
    have hky : k ≤ y m := le_of_not_gt (H.2 (h ▸ hlt))
    have hky_lt : k < y m := hky.lt_of_ne fun heq => D.succ_safe H (heq ▸ Mdm)
    have Rjm : Reach j (y m) := R.lower (h ▸ hlt.le) hymi
    have Qym : QuietRoof q (y m) := D.quiet.quiet_at hreg Mdm.choose_spec (hymi.trans v)
    exact ⟨hky_lt, hymi, Rjm, Mdm, Qym⟩

/-- When `y i ≤ k` (for `j ⋖ k`), full agreement through `j` (`x m ≤ j → x m = y m`) holds
unconditionally. -/
theorem MovingCluster.agree_of_le_succ (H : j ⋖ k) (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (hk : y i ≤ k) (r : m ≤ n) (h : x m ≤ j) : x m = y m := by
  rcases h.eq_or_lt with heq | hlt
  · exact (D.at_j_dichotomy H e V s g v R M r heq).resolve_right fun ⟨hky, hymi, _⟩ =>
      hky.not_ge (hymi.trans hk)
  · exact D.agree_lt e V s g v R M r hlt

/-- Exact reduction: `RowGuard d j t δ` is equivalent to the single residual marking condition
`Marked (Response n x y E E) (y n) j j` on reached marked rows. -/
theorem MovingCluster.row_guard_iff_marked :
    RowGuard d j t δ ↔
      ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ → i < n →
        j ≤ y i → y i ≤ t → Reach j (y i) → Marked (Response n x y E E) (y n) d d →
          Marked (Response n x y E E) (y n) j j := by
  constructor
  · intro RG n x y i e V s g v R M
    exact (RG e V s g v R M).1
  · intro HM n x y i e V s g v R M
    have hMj : Marked (Response n x y E E) (y n) j j := HM e V s g v R M
    refine ⟨hMj, ?_⟩
    intro m r h
    rcases h.eq_or_lt with heq | hlt
    · exact marked_finite e hMj r (heq.symm ▸ FiniteLayer.base _)
    · exact D.agree_lt e V s g v R M r hlt

/-- Once `RowGuard d j t δ` (equivalently marking at `j`) holds, the successor `j ⋖ k`
immediately yields `RootGuard`, `GuardTest`, and `LandingTest` at the greatest reach `l`. -/
theorem MovingCluster.guard_of_row_guard (RG : RowGuard d j t δ)
    (Rl : IsGreatest {v' | Reach j v'} l) :
    ∃ k, j ⋖ k ∧ RootGuard (o) d j k l ∧ GuardTest d j k l ∧ LandingTest d j j l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k', H⟩ := exists_covBy_of_noMaxOrder j
  have hkl : k' ≤ l := Rl.2 (D.succ_reach H)
  have hlt : l ≤ t := D.reach_bound Rl.1
  have hRG : RootGuard (o) d j k' l :=
    RG.restrict D.lt_start.le Rl.1 (hlt.trans_lt D.quiet.base.bound) hlt (Or.inr H)
      (D.succ_safe H)
  have hGT : GuardTest d j k' l := hRG.last_test hreg D.quiet hlt hkl Rl
  have hLT : LandingTest d j j l := LandingTest.of_guard D.lt_start (reach_le Rl.1) hGT H.le
  exact ⟨k', H, hRG, hGT, hLT⟩

end RowAgreement

section DropAnatomy

variable {hreg}
variable (D : MovingCluster hreg q d j t δ)
include D

/-- Anatomy of any downward response displacement at `j`: for every stabilized predecessor
`p ∈ [p₀, j)` with `Reach p j`, a finite support `< y n` forces any `Response` either to
preserve `j ≤ f j` or to land `f j` strictly in `(p, j)` on another stabilized moving
predecessor with `Reach (f j) j` and the exact same greatest reach `l` (with `f l ≤ l`
whenever `l ∈ F`). -/
theorem MovingCluster.response_drop_stabilized (Rl : IsGreatest {v' | Reach j v'} l)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (hstab : ∀ v', p ≤ v' → v' < j → Reach v' j → IsGreatest {w' | Reach v' w'} l)
    (dp : d < p) (pj : p < j) (Rpj : Reach p j) :
    ∃ A : Finset Ω, (∀ z' ∈ A, z' < y n) ∧
      ∀ F f, Response n x y E E F f → A ⊆ F →
        j ≤ f j ∨
        (p < f j ∧ f j < j ∧ Reach (f j) j ∧ AnyMotion (o) d (f j) ∧
          IsGreatest {w' | Reach (f j) w'} l ∧ (l ∈ F → f l ≤ l)) := by
  classical
  obtain ⟨Ap, hAp, Mp⟩ := D.pred_marked e V s g v R M dp.le pj Rpj
  have hyn : y i < y n := e.shape.right i n s le_rfl
  let A : Finset Ω := {p, j, y i} ∪ Ap
  refine ⟨A, ?_, ?_⟩
  · intro z' hz
    simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl) | hz
    · exact lt_trans (lt_of_lt_of_le pj g) hyn
    · exact lt_of_le_of_lt g hyn
    · exact hyn
    · exact hAp z' hz
  · intro F f Q hAF
    rcases le_or_gt j (f j) with hge | hlt
    · exact Or.inl hge
    · right
      have hpF : p ∈ F := hAF (by simp [A])
      have hjF : j ∈ F := hAF (by simp [A])
      have hyF : y i ∈ F := hAF (by simp [A])
      have hfp : p ≤ f p := Mp F f Q (fun z' hz => hAF (by simp [A, hz]))
      have hpfj : p < f j := hfp.trans_lt (Q.mono p hpF j hjF pj)
      have hRfj : Reach (f j) (x i) := by
        have h1 : Reach (f j) (f (y i)) := Q.keep _ _ _ R (fun _ _ => ⟨hjF, hyF⟩)
        rwa [Q.pin i s.le hyF] at h1
      have hxi : j ≤ x i := D.floor_at e V s g v R M
      have hRfj_j : Reach (f j) j := hRfj.lower hlt.le hxi
      have hM : AnyMotion (o) d (f j) := D.pred_moves (dp.trans hpfj) hRfj_j
      have htop : IsGreatest {w' | Reach (f j) w'} l := hstab (f j) hpfj.le hlt hRfj_j
      refine ⟨hpfj, hlt, hRfj_j, hM, htop, ?_⟩
      intro hlF
      have hRfl : Reach (f j) (f l) := Q.keep _ _ _ Rl.1 (fun _ _ => ⟨hjF, hlF⟩)
      exact htop.2 hRfl

/-- Every `v ∈ (d, j)` that does not reach `j` is bracketed inside a `ChainWindow o d u p t δ`
for the least cofinal predecessor `p > v` with `Reach p j`, hence carries `ChainBefore d u p δ`. -/
theorem MovingCluster.nonreach_window (dv : d < v) (vj : v < j) (hnot : ¬Reach v j) :
    ∃ u p, d ≤ u ∧ u < v ∧ v < p ∧ p < j ∧ Reach p j ∧
      ChainWindow (o) d u p t δ ∧ ChainBefore d u p δ := by
  let Pset : Set Ω := {p' | v < p' ∧ p' < j ∧ Reach p' j}
  have hne : Pset.Nonempty := D.cofinal v vj
  obtain ⟨p', ⟨vp, pj, Rpj⟩, hmin⟩ := (@wellFounded_lt Ω _ _).has_min Pset hne
  have dp : d < p' := dv.trans vp
  have Mp : AnyMotion (o) d p' := D.pred_moves dp Rpj
  have Rdp : Reach d p' :=
    (D.quiet.limit.reach hreg D.quiet.lt.le).2.lower dp.le (pj.le.trans D.bound)
  obtain ⟨u', du, A⟩ := reach_parent_of_gap hreg Rdp dp (D.no_cluster p' pj Mp)
  have huv : u' ≤ v := le_of_not_gt fun hvu =>
    hmin u' ⟨hvu, A.lt.trans pj, reach_trans A.reach Rpj⟩ A.lt
  have huv_lt : u' < v := huv.lt_of_ne fun heq => hnot (heq ▸ reach_trans A.reach Rpj)
  have Lu : ChainActive (o) d u' := ChainActive.before hreg (Or.inr Mp) A.reach du
  have Np : NoMovingCluster (o) d p' := fun z' hz => D.no_cluster z' (hz.trans pj)
  have W : ChainWindow (o) d u' p' t δ := Np.window hreg D.quiet D.least (pj.le.trans D.bound) A Lu
  exact ⟨u', p', du, huv_lt, vp, pj, Rpj, W, W.before hreg D.quiet D.least⟩

end DropAnatomy

section GapUpgrade

/-- Upgrade of A-R2179 (`moving_cluster_in_gap`): a gap `S < C` yields a least moving cluster `j < w`
with its stabilized greatest reach `l`, cofinal `ChainNode` tower with uniform top `l`,
unconditional strict-below agreement, at-`j` jump dichotomy, and the dichotomy `l = t ∨ l < w`
(with `l = t → j ≤ a`). -/
theorem stabilized_moving_cluster_in_gap (gap : S < C) :
    ∃ q d a j k l p₀ w t δ,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      MovingCluster hreg q d j t δ ∧
      j ⋖ k ∧ Reach j k ∧ ¬AnyMotion (o) d k ∧
      IsGreatest {v' | Reach j v'} l ∧ k ≤ l ∧ l ≤ t ∧
      (l = t ∨ l < w) ∧ (l = t → j ≤ a) ∧
      d < p₀ ∧ p₀ < j ∧ Reach p₀ j ∧
      (∀ p, p₀ ≤ p → p < j → Reach p j →
        IsGreatest {v' | Reach p v'} l ∧
        (∃ u, d ≤ u ∧ ChainActive (o) d u ∧ ChainNode d u p t δ l) ∧
        (∃ k_p, p ⋖ k_p ∧ GuardTest d p k_p l)) ∧
      (∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ → i < n →
        j ≤ y i → y i ≤ t → Reach j (y i) → Marked (Response n x y E E) (y n) d d →
          (∀ m ≤ n, x m < j → x m = y m) ∧
          (∀ m ≤ n, x m = j →
            x m = y m ∨
            (k < y m ∧ y m ≤ y i ∧ Reach j (y m) ∧ AnyMotion (o) d (y m) ∧ QuietRoof q (y m)))) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q, d, a, j, w, t, δ, hδ, J, U, P, X, B, Aw, Rwt, jw, N, M, Cof⟩ :=
    moving_cluster_in_gap hreg gap
  have MC : MovingCluster hreg q d j t δ := ⟨U, J, jw.le.trans (reach_le Rwt), N, M, Cof⟩
  obtain ⟨k, H⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨l, Rl, _, l_le_t⟩ := MC.exists_top
  have hkl : k ≤ l := Rl.2 (MC.succ_reach H)
  have hdich : l = t ∨ l < w := by
    rcases lt_or_ge l w with hlw | hwl
    · exact Or.inr hlw
    · left
      have Rjw : Reach j w := (show Reach j l from Rl.1).lower jw.le hwl
      exact le_antisymm l_le_t (Rl.2 (reach_trans Rjw Rwt))
  have hja : l = t → j ≤ a := fun hlt => B.last.greatest j (hlt ▸ Rl.1) M
  obtain ⟨p₀, dp₀, p₀j, Rp₀j, hstab⟩ := MC.stabilized_reach Rl
  exact ⟨q, d, a, j, k, l, p₀, w, t, δ, hδ, J, U, P, X, B, Aw, Rwt, jw, MC,
    H, MC.succ_reach H, MC.succ_safe H, Rl, hkl, l_le_t, hdich, hja,
    dp₀, p₀j, Rp₀j, hstab, fun _ _ _ _ e V s g v R Md =>
      ⟨fun _ r h => MC.agree_lt e V s g v R Md r h,
       fun _ r h => MC.at_j_dichotomy H e V s g v R Md r h⟩⟩

end GapUpgrade

end LogicUnity.CrossRepo.JointPinsClosureMovingCluster

#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.MovingCluster.stabilized_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.MovingCluster.agree_lt
#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.MovingCluster.at_j_dichotomy
#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.MovingCluster.agree_of_le_succ
#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.MovingCluster.row_guard_iff_marked
#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.MovingCluster.guard_of_row_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.MovingCluster.response_drop_stabilized
#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.MovingCluster.nonreach_window
#print axioms LogicUnity.CrossRepo.JointPinsClosureMovingCluster.stabilized_moving_cluster_in_gap

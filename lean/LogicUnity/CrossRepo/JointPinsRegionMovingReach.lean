import LogicUnity.CrossRepo.JointPinsClosureRegionNet

/-!
# Self-contained moving reach intervals inside a `Region`

Inside any `Region q t S` (and in particular from `S_E < C_E` via `deep_boundary`),
every limit of good cuts (`LevelNet q d S`) is itself fixed (`FixedBetween q d S`)
and has a `PrefixLevel` at its greatest reach `reachMaxE hreg d`. Good cuts are
closed under immediate successor. Consequently, any failure of `FixedBetween q t S`
(including `S_E < C_E`) forces a least failing cut `u₀` with `q < u₀ < t₀ := reachMaxE hreg u₀ ≤ t`
such that `LevelNet q u₀ S`, `FixedBetween q u₀ S`, `PrefixLevel q t₀`, and there is
a strictly internal moving pin `u₀ < x i < y i ≤ t₀ < x n ≤ y n < S`.
-/

namespace LogicUnity.CrossRepo.JointPinsRegionMovingReach

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsClosure
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsSlideOneMarkAndMotionBridge (reachMaxE reachMaxE_isGreatest)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n i : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- A cut `a` above `q` is good below `c` when it is both a relative prefix level
    and fixes all proper pins in `(q, a]` for rows starting above `a` and ending below `c`. -/
def GoodCut (q c a : Ω) : Prop :=
  PrefixLevel q a ∧ FixedBetween q a c

/-- `q` itself is vacuously a good cut below any `c`. -/
theorem goodCut_base (q c : Ω) : GoodCut q c q :=
  ⟨PrefixLevel.base q, fun _ _ _ _ _ _ _ _ h l => (h.not_ge l).elim⟩

include hreg in
/-- Generalization of `StartReach.net_held` to any `Region q t c`:
    a proper pin equal to a `LevelNet` point `d` cannot move in any row below `c`. -/
theorem region_net_held (T : Region q t c) (N : LevelNet q d c)
    (g : q < d) (v : d ≤ t)
    (e : E n x y) (b : y n < c) (j : i < n) (h : x i = d) :
    y i = d := by
  classical
  have A := T.aligned
  have k : y i ≤ t := T.proper _ _ _ e b _ j (g.le.trans_eq h.symm) (h.le.trans v)
  have R := A.age e b j (g.trans_eq h.symm) k
  rw [h] at R
  have J := e.shape.right _ _ j le_rfl
  have V := T.net_transfer N v (J.trans b).le R
  rcases R.le.eq_or_lt with H | H
  · exact H.symm
  let F := ({q, d, y i} : Finset Ω)
  have U : q ∈ F := by simp [F]
  have X : d ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  obtain ⟨f, W, K⟩ := A _ _ _ e b i j (g.trans H) k F (by
    intro z m
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | m
    exacts [g.trans (H.trans J), H.trans J, m.trans_lt J])
  have fd := (W.pin _ j.le Y).trans h
  have M : Reach (f d) (f (y i)) := W.keep _ _ _ V (fun _ _ => ⟨X, Y⟩)
  rw [fd] at M
  exact (N.clear hreg ((K _ U le_rfl).ge.trans_lt (W.mono _ U _ X g))
    ((W.mono _ X _ Y H).trans_eq fd) M).elim

include hreg in
/-- In any `Region q t c`, a `LevelNet q d c` (`q < d ≤ t`) satisfies `FixedBetween q d c`. -/
theorem region_fixedBetween_of_levelNet (T : Region q t c) (N : LevelNet q d c)
    (g : q < d) (v : d ≤ t) :
    FixedBetween q d c := by
  intro n x y e hx hy i j gx lx
  rcases lx.eq_or_lt with rfl | hlt
  · exact (region_net_held hreg T N g v e hy j rfl).symm
  · obtain ⟨a, xa, _, ad, _, D⟩ := N _ hlt
    exact D _ _ _ e (ad.trans hx) hy _ j gx xa

/-- Inside a `Region q t S`, the greatest reach of any `d ∈ [q, t]` stays at or below `t`. -/
theorem region_reachMax_le (T : Region q t S) (g : q ≤ d) (v : d ≤ t) :
    reachMaxE hreg d ≤ t := by
  have hd : d < S := v.trans_lt T.bound
  have H := reachMaxE_isGreatest hreg hd
  have Rqd : Reach q d := Reach.lower T.top.1 g v
  exact T.top.2 (E.comp Rqd H.1)

/-- Key closure lemma: inside any `Region q t S`, the greatest reach `reachMaxE hreg d`
    of any `LevelNet q d S` (`q < d ≤ t`) is a `PrefixLevel q (reachMaxE hreg d)`. -/
theorem region_reachMax_prefixLevel (T : Region q t S) (N : LevelNet q d S)
    (g : q < d) (v : d ≤ t) :
    PrefixLevel q (reachMaxE hreg d) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hd : d < S := v.trans_lt T.bound
  have H := reachMaxE_isGreatest hreg hd
  have hle : d ≤ reachMaxE hreg d := H.1.shape.le 0 le_rfl
  have ht' : reachMaxE hreg d ≤ t := region_reachMax_le hreg T g.le v
  obtain ⟨b, w⟩ := exists_covBy_of_noMaxOrder (reachMaxE hreg d)
  have hbS : b < S := (le_of_not_gt (w.2 (ht'.trans_lt T.bound))).lt_of_ne
    (fun heq => JointPinsStageTwoTest.stageOne_not_covBy hreg (reachMaxE hreg d) (heq ▸ w))
  rw [prefix_level_iff (g.trans_le hle) w]
  intro hAge
  have hAgeD : Age q d b := E.comp (H.1.param g) hAge
  have hReachB : Reach d b := T.net_transfer N v hbS.le hAgeD
  exact w.lt.not_ge (H.2 hReachB)

/-- Corollary: no row below `S` can move a proper pin in `(q, reachMaxE hreg d]` past `reachMaxE hreg d`. -/
theorem region_reachMax_pin (T : Region q t S) (N : LevelNet q d S)
    (g : q < d) (v : d ≤ t)
    (e : E n x y) (hy : y n < S) (j : i < n)
    (gx : q < x i) (lx : x i ≤ reachMaxE hreg d) :
    y i ≤ reachMaxE hreg d :=
  T.pin (region_reachMax_prefixLevel hreg T N g v) (region_reachMax_le hreg T g.le v)
    e hy j gx lx

/-- Good cuts in a `Region q t c` are closed under immediate successor inside `[q, t]`. -/
theorem region_goodCut_succ (T : Region q t c) (w : a ⋖ b) (vb : b ≤ t)
    (H : GoodCut q c a) : GoodCut q c b := by
  have hPb : PrefixLevel q b := H.1.next w
  refine ⟨hPb, ?_⟩
  intro n x y e hx hy i j gx lx
  rcases lx.eq_or_lt with rfl | hlt
  · exact le_antisymm (e.shape.le _ j.le) (T.pin hPb vb e hy j gx le_rfl)
  · exact H.2 _ _ _ e (w.lt.trans hx) hy _ j gx (w.le_of_lt hlt)

/-- A `LevelNet` point whose reach is trivial (`reachMaxE hreg d = d`) is already a good cut. -/
theorem region_goodCut_of_reachMax_eq (T : Region q t S) (N : LevelNet q d S)
    (g : q < d) (v : d ≤ t) (heq : reachMaxE hreg d = d) :
    GoodCut q S d :=
  ⟨heq ▸ region_reachMax_prefixLevel hreg T N g v,
    region_fixedBetween_of_levelNet hreg T N g v⟩

/-- Main `Region` theorem: if `FixedBetween q t S` fails in `Region q t S`, then there is a
    least failing cut `u₀ ∈ (q, t]` such that `u₀ < t₀ := reachMaxE hreg u₀ ≤ t`,
    `LevelNet q u₀ S`, `FixedBetween q u₀ S`, `PrefixLevel q t₀`, no `GoodCut q S` in `[u₀, t]`,
    and an explicit row below `S` with a strictly internal moving pin `u₀ < x i < y i ≤ t₀ < x n`. -/
theorem region_moving_reach_of_not_fixed (T : Region q t S) (hNF : ¬ FixedBetween q t S) :
    ∃ u₀, q < u₀ ∧ u₀ < reachMaxE hreg u₀ ∧ reachMaxE hreg u₀ ≤ t ∧
      LevelNet q u₀ S ∧ FixedBetween q u₀ S ∧ PrefixLevel q (reachMaxE hreg u₀) ∧
      Reach u₀ (reachMaxE hreg u₀) ∧
      (∀ z, q < z → z < u₀ → ¬ Reach z u₀) ∧
      (∀ v, u₀ ≤ v → v ≤ t → ¬ GoodCut q S v) ∧
      ¬ FixedBetween q (reachMaxE hreg u₀) S ∧
      ∃ n x y i, E n x y ∧ reachMaxE hreg u₀ < x n ∧ y n < S ∧ i < n ∧
        u₀ < x i ∧ x i < y i ∧ y i ≤ reachMaxE hreg u₀ ∧
        Reach u₀ (x i) ∧ Reach u₀ (y i) ∧ Age q (x i) (y i) := by
  classical
  let Bad := {u : Ω | q < u ∧ u ≤ t ∧ ∀ v, u ≤ v → v ≤ t → ¬ GoodCut q S v}
  have htBad : t ∈ Bad := ⟨T.lt, le_rfl, fun v hv1 hv2 hG =>
    hNF ((le_antisymm hv1 hv2) ▸ hG.2)⟩
  obtain ⟨u₀, ⟨huq, hut, huBad⟩, hmin⟩ := (@wellFounded_lt Ω _ _).has_min Bad ⟨t, htBad⟩
  have hnotCov : ¬ (q ⋖ u₀) := fun w =>
    huBad u₀ le_rfl hut (region_goodCut_succ T w hut (goodCut_base q S))
  have hNet : LevelNet q u₀ S := by
    intro z hz
    have hx : ∃ x, z ≤ x ∧ q < x ∧ x < u₀ := by
      rcases le_or_gt z q with hzq | hqz
      · have hex : ∃ x, q < x ∧ x < u₀ := by
          by_contra! hall
          exact hnotCov ⟨huq, fun x hqx hxu => (hall x hqx).not_gt hxu⟩
        obtain ⟨x, hqx, hxu⟩ := hex
        exact ⟨x, hzq.trans hqx.le, hqx, hxu⟩
      · exact ⟨z, le_rfl, hqz, hz⟩
    obtain ⟨x, hzx, hqx, hxu⟩ := hx
    have hxNotBad : x ∉ Bad := fun hxB => hmin x hxB hxu
    have hxt : x ≤ t := hxu.le.trans hut
    have hGex : ∃ a, x ≤ a ∧ a ≤ t ∧ GoodCut q S a := by
      by_contra! hno
      exact hxNotBad ⟨hqx, hxt, hno⟩
    obtain ⟨a, hxa, hat, hGa⟩ := hGex
    have hau : a < u₀ := lt_of_not_ge fun hua => huBad a hua hat hGa
    exact ⟨a, hzx.trans hxa, hqx.trans_le hxa, hau, hGa.1, hGa.2⟩
  have hFixU : FixedBetween q u₀ S := region_fixedBetween_of_levelNet hreg T hNet huq hut
  have hMax := reachMaxE_isGreatest hreg (hut.trans_lt T.bound)
  have ht0le : reachMaxE hreg u₀ ≤ t := region_reachMax_le hreg T huq.le hut
  have hPref : PrefixLevel q (reachMaxE hreg u₀) := region_reachMax_prefixLevel hreg T hNet huq hut
  have hu0le : u₀ ≤ reachMaxE hreg u₀ := hMax.1.shape.le 0 le_rfl
  have hNotFixT0 : ¬ FixedBetween q (reachMaxE hreg u₀) S := fun hFT =>
    huBad (reachMaxE hreg u₀) hu0le ht0le ⟨hPref, hFT⟩
  have hu0lt : u₀ < reachMaxE hreg u₀ := hu0le.lt_of_ne fun heq =>
    hNotFixT0 (heq ▸ hFixU)
  have hMove : ∃ n x y i, E n x y ∧ reachMaxE hreg u₀ < x n ∧ y n < S ∧ i < n ∧
      u₀ < x i ∧ x i < y i ∧ y i ≤ reachMaxE hreg u₀ ∧
      Reach u₀ (x i) ∧ Reach u₀ (y i) ∧ Age q (x i) (y i) := by
    have hEx := hNotFixT0
    unfold FixedBetween at hEx
    push Not at hEx
    obtain ⟨n, x, y, e, hxn, hyn, i, hin, hqxi, hxit0, hne⟩ := hEx
    have hxilt : x i < y i := (e.shape.le _ hin.le).lt_of_ne hne
    have hu0xi : u₀ < x i := lt_of_not_ge fun hxiu =>
      hne (hFixU _ _ _ e (hu0lt.trans hxn) hyn _ hin hqxi hxiu)
    have hyit0 : y i ≤ reachMaxE hreg u₀ :=
      region_reachMax_pin hreg T hNet huq hut e hyn hin hqxi hxit0
    exact ⟨n, x, y, i, e, hxn, hyn, hin, hu0xi, hxilt, hyit0,
      Reach.lower hMax.1 hu0xi.le hxit0,
      Reach.lower hMax.1 (hu0xi.le.trans hxilt.le) hyit0,
      T.aligned.age e hyn hin hqxi (hyit0.trans ht0le)⟩
  exact ⟨u₀, huq, hu0lt, ht0le, hNet, hFixU, hPref, hMax.1,
    fun z hqz hzu => hNet.clear hreg hqz hzu, huBad, hNotFixT0, hMove⟩

/-- Application to `S_E < C_E`: the stage-one gap forces a quiet `Region q t S` with a
    self-contained moving reach interval `(u₀, reachMaxE hreg u₀]` above the frontier `d`,
    together with the exact dichotomy at `reachMaxE hreg d`. -/
theorem deep_boundary_moving_reach (gap : S < C) :
    ∃ q p d u₀ t a, StartReach (o) q p t ∧ LimitOfTops q ∧ Quiet q S ∧ o < q ∧
      Region q t S ∧ Frontier q d t ∧ t ⋖ a ∧ a < S ∧
      q < d ∧ d ≤ u₀ ∧ u₀ < reachMaxE hreg u₀ ∧ reachMaxE hreg u₀ ≤ t ∧
      LevelNet q u₀ S ∧ FixedBetween q u₀ S ∧ PrefixLevel q (reachMaxE hreg u₀) ∧
      Reach u₀ (reachMaxE hreg u₀) ∧
      (∀ z, q < z → z < u₀ → ¬ Reach z u₀) ∧
      (∀ v, u₀ ≤ v → v ≤ t → ¬ GoodCut q S v) ∧
      (∃ n x y i, E n x y ∧ reachMaxE hreg u₀ < x n ∧ y n < S ∧ i < n ∧
        u₀ < x i ∧ x i < y i ∧ y i ≤ reachMaxE hreg u₀ ∧
        Reach u₀ (x i) ∧ Reach u₀ (y i) ∧ Age q (x i) (y i)) ∧
      (¬ FixedBetween q (reachMaxE hreg d) S ∨
        (GoodCut q S (reachMaxE hreg d) ∧ reachMaxE hreg d < u₀)) := by
  obtain ⟨q, p, d, b, r, t, a, T, L, Q, nz, H, hqd, hdb, hbr, hrt, hta, haS, M, _, _, _, _⟩ :=
    deep_boundary hreg gap
  have hReg : Region q t S := T.region hreg L Q nz (hta.lt.trans haS)
  have hNotFixT : ¬ FixedBetween q t S := by
    intro hFT
    exact hbr.ne (hFT 2 (triple (o) b a) (triple (o) r a) M.2 hta.lt haS 1 (by decide)
      (hqd.trans hdb) (hbr.trans hrt).le)
  obtain ⟨u₀, huq, hu0lt, ht0le, hNet, hFixU, hPref, hReachU, hClear, huBad, _, hMove⟩ :=
    region_moving_reach_of_not_fixed hreg hReg hNotFixT
  have hdu0 : d ≤ u₀ := by
    by_contra! hu0d
    obtain ⟨v, huv, _, _, hAll⟩ := H.net u₀ hu0d
    have hNetD := H.level_net hreg T (T.aligned hreg L Q nz)
    obtain ⟨w, hvw, hqw, hwd, hPw, hFw⟩ := hNetD u₀ hu0d
    exact huBad w hvw (hwd.le.trans H.high) ⟨hPw, hFw⟩
  have hDich : ¬ FixedBetween q (reachMaxE hreg d) S ∨
      (GoodCut q S (reachMaxE hreg d) ∧ reachMaxE hreg d < u₀) := by
    by_cases hFd : FixedBetween q (reachMaxE hreg d) S
    · right
      have hNetD := H.level_net hreg T (T.aligned hreg L Q nz)
      have hPd : PrefixLevel q (reachMaxE hreg d) :=
        region_reachMax_prefixLevel hreg hReg hNetD H.low H.high
      have hGd : GoodCut q S (reachMaxE hreg d) := ⟨hPd, hFd⟩
      have hdt : reachMaxE hreg d ≤ t := region_reachMax_le hreg hReg H.low.le H.high
      exact ⟨hGd, lt_of_not_ge fun hud => huBad (reachMaxE hreg d) hud hdt hGd⟩
    · exact Or.inl hFd
  exact ⟨q, p, d, u₀, t, a, T, L, Q, nz, hReg, H, hta, haS,
    hqd, hdu0, hu0lt, ht0le, hNet, hFixU, hPref, hReachU, hClear, huBad, hMove, hDich⟩

/-- Contrapositive criterion for `S_E = C_E`: if no `Region q t S` contains a `LevelNet` point `u₀`
    with a strictly internal moving pin inside `(u₀, reachMaxE hreg u₀]`, then `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_of_no_region_moving_reach
    (hNo : ∀ q t, Region q t S → ∀ u₀, q < u₀ → u₀ ≤ t → LevelNet q u₀ S →
      ∀ n x y i, E n x y → reachMaxE hreg u₀ < x n → y n < S → i < n →
        u₀ < x i → y i ≤ reachMaxE hreg u₀ → x i = y i) :
    S = C := by
  by_contra hne
  have gap : S < C :=
    ((stageOne_le_coordMinBound hreg).trans (coordMinBound_le_coreLimit hreg)).lt_of_ne hne
  obtain ⟨q, _, _, u₀, t, _, _, _, _, _, hReg, _, _, _, hqd, hdu0, hu0lt, ht0le, hNet, _, _, _, _, _,
    ⟨n, x, y, i, e, hxn, hyn, hin, hu0xi, hxilt, hyit0, _, _, _⟩, _⟩ :=
    deep_boundary_moving_reach hreg gap
  exact hxilt.ne (hNo q t hReg u₀ (hqd.trans_le hdu0) (hu0lt.le.trans ht0le) hNet
    n x y i e hxn hyn hin hu0xi hyit0)

end LogicUnity.CrossRepo.JointPinsRegionMovingReach

#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.region_net_held
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.region_fixedBetween_of_levelNet
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.region_reachMax_le
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.region_reachMax_prefixLevel
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.region_reachMax_pin
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.region_goodCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.region_goodCut_of_reachMax_eq
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.region_moving_reach_of_not_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.deep_boundary_moving_reach
#print axioms LogicUnity.CrossRepo.JointPinsRegionMovingReach.stageOne_eq_coreLimit_of_no_region_moving_reach

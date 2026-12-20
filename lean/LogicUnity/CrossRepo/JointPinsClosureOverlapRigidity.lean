import LogicUnity.CrossRepo.JointPinsClosureDoubleChainGap

/-!
# Full interval rigidity of an overlapping pair, prefix-level dichotomy, and wide double passages

Continuing from `JointPinsClosureDoubleChainGap` (A-R2136) on the `E` side of `JOINTPINS`:

1. On any `Overlap` with `Reach u v`:
   - `overlap_quiet_open_interval`: for EVERY row `e : E n x y` (of ANY roof `y n`) and every
     `i < n` with `u < x i` and `y i < v`, `x i = y i`.
   - `overlap_quiet_full`: full quietness extends from `[d, w]` (`Overlap.quiet`) to the entire
     interval `[d, v]` for every row with `w < y n ≤ v`.
   - `overlap_marked_of_le`: every row with `w < y n ≤ v` and `i < n` with `u ≤ y i` marks `u`.
2. Upper reach and exact `PrefixLevel` dichotomy:
   - `overlap_reach_u_le_c`: `Reach u k → k ≤ c`.
   - `overlap_no_motion_above_v_of_reach`: `v < k → Reach u k → ¬AnyMotion o d k`.
   - `overlap_prefix_level_u_l`: `PrefixLevel u l` holds unconditionally on every `Overlap`.
   - `FiniteLayer u v` gives `PrefixLevel u v` (by induction on `FiniteLayer`).
   - `LayerEnd u v` gives `Reach u l ∧ l ≤ c ∧ ¬AnyMotion o d l ∧ ¬PrefixLevel u v ∧
     ¬PrefixLevel a v ∧ PrefixLevel u l`.
3. Longer restart thresholds at a middle start (`WideDoublePassage`, dropping `a ⋖ r` in
   `DoublePassage.middle`): `over`, `advance`, `before`, `motion_bound`, and
   `reflect_wide_double` all transfer verbatim. In `WideOverlap.reflect_wide`, reflection
   still forces `f a < A ≤ f u < f w ≤ R < y < d`, isolating the exact residual obstruction
   to `Overlap.quiet` under longer restart thresholds as the gap between `A ≤ f u < f w ≤ R`
   and `A = f u ∧ R = f w`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity

open LogicUnity.CrossRepo.JointPinsClosure
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsFiniteGapRigidity
open JointPinsClosureTopChain
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t r δ u w v l j k : Ω} {m n s i : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-! ### Helper: every finite layer gives a `PrefixLevel` -/

theorem finiteLayer_prefixLevel (F : FiniteLayer u v) : PrefixLevel u v := by
  obtain ⟨m, h⟩ := F
  induction m generalizing v with
  | zero =>
    obtain rfl := iterSucc_zero.mp h
    exact PrefixLevel.base u
  | succ m ih =>
    obtain ⟨r, hr, hrs⟩ := h
    exact (ih hr).next hrs

/-! ### Part 1: Full interval quietness, open-interval rigidity at all roofs, and marking -/

section OverlapRigidity

variable (D : Overlap hreg q d a p c t δ u w v l)
include D

theorem overlap_finite_of_between (R : Reach u v) (hu : u ≤ j) (hv : j < v) :
    FiniteLayer u j := by
  rcases D.length hreg R with F | L
  · exact F.lower hu hv.le
  · rcases hu.eq_or_lt with rfl | hu'
    · exact FiniteLayer.base u
    · exact (L.all j hv).resolve_left hu'.not_gt

/-- For ANY row `e : E n x y` (of ANY roof `y n`), no input strictly above `u` can move
    to an output strictly below `v`. -/
theorem overlap_quiet_open_interval (R : Reach u v) (e : E n x y)
    (h : i < n) (gu : u < x i) (yv : y i < v) : x i = y i := by
  have hyi_u : u < y i := gu.trans_le (e.shape.le _ h.le)
  have hxi_lt : x i < v := (e.shape.le _ h.le).trans_lt yv
  have G := row_system hreg e h D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower (D.low.1.le.trans gu.le)
      ((e.shape.le _ h.le).trans (yv.le.trans (D.before_top hreg).le)))
  have M : Marked (Response n x y E E) (y n) d d :=
    (G.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)).resolve_right
      (fun H => D.empty hreg hyi_u yv ⟨_, H.2⟩)
  exact marked_finite e (D.mark hreg R e h gu.le yv.le M) h.le
    (overlap_finite_of_between hreg D R gu.le hxi_lt)

/-- Full quietness on `[d, v]` for all rows with `w < y n ≤ v` (extending `Overlap.quiet`). -/
theorem overlap_quiet_full (R : Reach u v) (e : E n x y)
    (s : w < y n) (t' : y n ≤ v) (h : i < n) (g : d ≤ x i) : x i = y i := by
  rcases le_or_gt (x i) w with k | k
  · exact D.quiet hreg e s t' h g k
  · exact overlap_quiet_open_interval hreg D R e h (D.low.hi.trans k)
      ((e.shape.right _ _ h le_rfl).trans_le t')

/-- Every row with `w < y n ≤ v` and `u ≤ y i` (`i < n`) marks `u`. -/
theorem overlap_marked_of_le (R : Reach u v) (e : E n x y)
    (s : w < y n) (t' : y n ≤ v) (h : i < n) (g : u ≤ y i) :
    Marked (Response n x y E E) (y n) u u := by
  have hx : u ≤ x i := D.floor hreg e h g s t'
  have eq : x i = y i := overlap_quiet_full hreg D R e s t' h (D.low.1.le.trans hx)
  rcases g.eq_or_lt with rfl | hu
  · refine ⟨{y i}, ?_, ?_⟩
    · intro z mz
      rw [Finset.mem_singleton.mp mz]
      exact e.shape.right _ _ h le_rfl
    · intro F f P I
      have m : y i ∈ F := I (Finset.mem_singleton_self _)
      exact (P.pin i h.le m).trans eq |>.symm.le
  have hyi_lt : y i < v := (e.shape.right _ _ h le_rfl).trans_le t'
  have G := row_system hreg e h D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower (D.low.1.le.trans hx)
      ((e.shape.le _ h.le).trans (hyi_lt.le.trans (D.before_top hreg).le)))
  have M : Marked (Response n x y E E) (y n) d d :=
    (G.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)).resolve_right
      (fun H => D.empty hreg hu hyi_lt ⟨_, H.2⟩)
  exact D.mark hreg R e h hx hyi_lt.le M

/-! ### Part 2: Upper reach bound, no motion above `v`, and exact `PrefixLevel` dichotomy -/

theorem overlap_reach_u_le_c (Rz : Reach u k) : k ≤ c := by
  have Rau : Reach a u :=
    Reach.lower D.band.top.1 D.age.lo.le (D.lt.le.trans D.inside)
  exact D.band.top.2 (JointPinsCoreHardWalls.reach_trans Rau Rz)

theorem overlap_no_motion_above_v_of_reach (hv : v < k) (Rz : Reach u k) :
    ¬AnyMotion (o) d k := fun H =>
  D.only hreg H hv (overlap_reach_u_le_c hreg D Rz) (Rz.param D.age.lo)

/-- Unconditionally on any `Overlap`, `PrefixLevel u l` holds (`¬Age u l l'`). -/
theorem overlap_prefix_level_u_l : PrefixLevel u l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hvl : v ⋖ l := D.stuck.immediate hreg D.high
  obtain ⟨l', hll'⟩ := exists_covBy_of_noMaxOrder l
  refine (prefix_level_iff (D.lt.trans hvl.lt) hll').mpr ?_
  intro A
  let F : Finset Ω := {o, d, u, v, l}
  have O : o ∈ F := by simp [F]
  have X : d ∈ F := by simp [F]
  have U : u ∈ F := by simp [F]
  have V : v ∈ F := by simp [F]
  have L : l ∈ F := by simp [F]
  have hlow : ∀ z ∈ F, z < l' := by
    intro z mz
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at mz
    rcases mz with rfl | rfl | rfl | rfl | rfl
    exacts [D.first.lo.trans (D.high.1.trans (hvl.lt.trans hll'.lt)),
      D.high.1.trans (hvl.lt.trans hll'.lt),
      D.lt.trans (hvl.lt.trans hll'.lt),
      hvl.lt.trans hll'.lt, hll'.lt]
  obtain ⟨f, K⟩ := E.respond A F hlow
  have P : PosCopy l u F f := ⟨K.mono, K.fix, K.bound, K.keep⟩
  have fo : f (o) = o := P.fix _ O (D.first.lo.trans D.low.1)
  have fd : f d = d := P.fix _ X D.low.1
  have fu : f u = u := K.pin 0 (by decide) U
  have M := D.high.map P O X V L
  rw [fo, fd] at M
  have hfv_gt : u < f v := fu.symm.trans_lt (P.mono _ U _ V D.lt)
  have hfl_le : f l ≤ v := hvl.le_of_lt (P.bound _ L)
  have hfv_lt : f v < v := (P.mono _ V _ L hvl.lt).trans_le hfl_le
  exact D.empty hreg hfv_gt hfv_lt ⟨_, M⟩

theorem overlap_limit_reach_and_levels (R : Reach u v) (L : LayerEnd u v) :
    Reach u l ∧ l ≤ c ∧ ¬AnyMotion (o) d l ∧
      ¬PrefixLevel u v ∧ ¬PrefixLevel a v ∧ PrefixLevel u l := by
  have hvl : v ⋖ l := D.stuck.immediate hreg D.high
  have Rvl : Reach v l := (D.second_top hreg L).1
  have Rul : Reach u l := JointPinsCoreHardWalls.reach_trans R Rvl
  have hlc : l ≤ c := overlap_reach_u_le_c hreg D Rul
  have hnom : ¬AnyMotion (o) d l := overlap_no_motion_above_v_of_reach hreg D hvl.lt Rul
  have hnpu : ¬PrefixLevel u v := fun P =>
    ((prefix_level_iff D.lt hvl).mp P) (Rvl.param D.lt)
  have hnpa : ¬PrefixLevel a v := fun P =>
    ((prefix_level_iff (D.age.lo.trans D.lt) hvl).mp P) (Rvl.param (D.age.lo.trans D.lt))
  exact ⟨Rul, hlc, hnom, hnpu, hnpa, overlap_prefix_level_u_l hreg D⟩

end OverlapRigidity

theorem overlap_rigidity_in_gap (gap : S < C) :
    ∃ q d a p c t δ u w v l, δ ≤ S ∧ LeastObstructionBound δ ∧
      QuietObstruction q d t δ ∧ ¬Doubled d t δ ∧
      Overlap hreg q d a p c t δ u w v l ∧ Reach u v ∧
      PrefixLevel u l ∧
      (∀ n (x y : ℕ → Ω), E n x y → w < y n → y n ≤ v →
        ∀ i < n, d ≤ x i → x i = y i) ∧
      (∀ n (x y : ℕ → Ω), E n x y →
        ∀ i < n, u < x i → y i < v → x i = y i) ∧
      (∀ k, v < k → Reach u k → ¬AnyMotion (o) d k) ∧
      ((FiniteLayer u v ∧ IsGreatest {z | Reach v z} v ∧ PrefixLevel u v) ∨
        (LayerEnd u v ∧ IsGreatest {z | Reach v z} l ∧
          Reach u l ∧ l ≤ c ∧ ¬AnyMotion (o) d l ∧
          ¬PrefixLevel u v ∧ ¬PrefixLevel a v)) := by
  obtain ⟨q, d, a, p, c, t, δ, u, w, v, l, hg, J, _, N, D, R, FL, _, _⟩ :=
    double_chain_in_gap hreg gap
  refine ⟨q, d, a, p, c, t, δ, u, w, v, l, hg, J, D.stuck, N, D, R,
    overlap_prefix_level_u_l hreg D,
    fun _ _ _ e s t' _ h g => overlap_quiet_full hreg D R e s t' h g,
    fun _ _ _ e _ h gu yv => overlap_quiet_open_interval hreg D R e h gu yv,
    fun _ hv Rk => overlap_no_motion_above_v_of_reach hreg D hv Rk, ?_⟩
  rcases FL with ⟨F, hF⟩ | ⟨L, hL⟩
  · exact .inl ⟨F, hF, finiteLayer_prefixLevel F⟩
  · obtain ⟨Rul, hlc, hnom, hnpu, hnpa, _⟩ :=
      overlap_limit_reach_and_levels hreg D R L
    exact .inr ⟨L, hL, Rul, hlc, hnom, hnpu, hnpa⟩

/-! ### Part 3: Longer restart thresholds at a middle start (`WideDoublePassage`) -/

/-- A `DoublePassage` without the one-step restriction `a ⋖ r` in `middle`. -/
structure WideDoublePassage (d a r t δ : Ω) : Prop where
  le : d ≤ a
  restart : RestartRegion a r t δ
  middle : ∀ z, d < z → z < a → Reach z t →
    Passage z a r t δ ∧ ∀ j < a, ¬Age z j a
  quiet : ∀ n (x y : ℕ → Ω), E n x y → r < y n → y n < δ →
    ∀ i < n, d ≤ x i → x i < a → x i = y i

def WideDoubled (d t δ : Ω) : Prop := ∃ a r, WideDoublePassage d a r t δ

def PriorWideDoubles (q d t δ : Ω) : Prop :=
  ∀ z, q ≤ z → z < d → Reach z t →
    ∃ a r w, WideDoublePassage z a r t δ ∧
      RestartChild a r w t t δ ∧ Region w t δ ∧ w < d

theorem doublePassage_toWide (J : DoublePassage d a r t δ) :
    WideDoublePassage d a r t δ :=
  ⟨J.le, J.restart, fun z g h R => ⟨(J.middle z g h R).1, (J.middle z g h R).2.2⟩, J.quiet⟩

theorem wideDoubled_of_restart (T : RestartRegion d r t δ) : WideDoubled d t δ :=
  ⟨d, r, doublePassage_toWide (Passage.refl T).double⟩

theorem wideDoubled_of_double (H : Doubled d t δ) : WideDoubled d t δ :=
  let ⟨a, r, J⟩ := H; ⟨a, r, doublePassage_toWide J⟩

theorem WideDoublePassage.over (J : WideDoublePassage d a r t δ) (e : E n x y)
    (k : r < y n) (v : y n < δ) (j : i < n)
    (g : d ≤ x i) (l : x i < y i) (u : y i ≤ t) : a < x i := by
  rcases lt_trichotomy (x i) a with z | z | z
  · exact (l.ne (J.quiet _ _ _ e k v _ j g z)).elim
  · exact J.restart.over e v j (z.symm.trans_lt l) u k
  · exact z

include hreg in
theorem WideDoublePassage.advance (J : WideDoublePassage d a r t δ) (K : MinimalMixed t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : d ≤ x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ w, RestartChild a r w t t δ ∧ Region w t δ ∧ w < x i :=
  K.local_restart hreg J.restart e h v j
    (J.over e ((J.restart.upper.trans h).trans_le (e.shape.le _ le_rfl)) v j g l u) l u

include hreg in
theorem WideDoublePassage.before (J : WideDoublePassage d a r t δ)
    (N : RestartChild a r w t t δ) (R : Region w t δ) (V : Reach u t)
    (g : d < u) (H : ¬WideDoubled u t δ) : w < u := by
  have z := (le_of_not_gt fun s =>
    H ⟨_, _, doublePassage_toWide (J.middle _ g s V).1.double⟩).lt_of_ne
    fun m => H (wideDoubled_of_restart (m ▸ J.restart))
  refine (le_of_not_gt fun l =>
    N.net.clear hreg z l (V.lower l.le N.high.le)).lt_of_ne ?_
  intro m
  exact H (wideDoubled_of_restart (m ▸ R.restart))

theorem WideDoublePassage.motion_bound (V : WideDoublePassage b a r t δ)
    (M : Motion (o) u b w) (v : u < t) : u ≤ r :=
  le_of_not_gt fun g => V.le.not_gt (V.over M.2 g (v.trans V.restart.bound)
    (i := 1) (by decide) le_rfl M.1 (M.hi.trans v).le)

theorem reflect_wide_double (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorWideDoubles q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) u d r) (g : a < r) (k : r ≤ c)
    (h' : j < d) (F : Finset Ω) (L : ∀ z ∈ F, z ≤ r) :
    ∃ A R w f, WideDoublePassage (f d) A R t δ ∧ RestartChild A R w t t δ ∧
      Region w t δ ∧ w < d ∧ j < f d ∧ f d < f a ∧ f a ≤ A ∧
      Reach (f a) d ∧
      PosCopy u (o) F f ∧ f (o) = (o) ∧ f r = d ∧
      ∀ z s, Motion (o) s d z → s ≤ r → z ∈ F → s ∈ F → f s ≤ R := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p', w'⟩ := exists_covBy_of_noMaxOrder d
  have T := (U.limit.reach hreg U.lt.le).2
  have v := le_of_not_gt (B.step.2 g)
  let G := {o, d, a, p, r} ∪ F
  obtain ⟨f, H, fo, fr, l, hfd, W⟩ := motion_response_above hreg
    (U.limit.rigid hreg U.lt U.base.bound) w' (T.lower N.1.le (k.trans B.high))
    N (max_lt U.limit.1 h') G (by
      intro z m
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl | rfl | rfl) | m
      exacts [N.lo.trans (N.1.trans N.hi), N.1.trans N.hi, g.trans N.hi,
        v.trans_lt N.hi, N.hi, (L _ m).trans_lt N.hi])
  have O : o ∈ G := by simp [G]
  have D : d ∈ G := by simp [G]
  have X : a ∈ G := by simp [G]
  have Y : p ∈ G := by simp [G]
  have Z : r ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G, m]
  have bound (s) (h : s ≤ r) (m : s ∈ G) : f s ≤ d :=
    h.eq_or_lt.elim (fun b => ((congrArg f b).trans fr).le)
      (fun b => ((H.mono _ m _ Z b).trans_eq fr).le)
  obtain ⟨A, R, w, V, J, C', z⟩ :=
    K _ ((le_max_left _ _).trans l.le) hfd (JointPinsCoreHardWalls.reach_trans W T)
  have pull (x s) (B' : Motion (o) s d x) (h : s ≤ r) (m : x ∈ G) (n : s ∈ G) :
      f s ≤ R := by
    have C' := B'.map H O D m n
    rw [fo] at C'
    exact V.motion_bound hreg C' ((bound _ h n).trans_lt U.lt)
  have s := pull _ _ M v X Y
  have A' : Reach (f a) (f r) :=
    H.keep _ _ _ (Reach.lower B.top.1 g.le k) (fun _ _ => ⟨X, Z⟩)
  rw [fr] at A'
  have h := H.mono _ D _ X M.1
  have Y' := H.mono _ X _ Y M.hi
  have w' := J.past.trans z
  have bnd : f a ≤ A := le_of_not_gt fun l =>
    w'.not_ge (V.restart.start.blocks (A'.param l) (Y'.le.trans s))
  exact ⟨A, R, w, f, V, J, C', z, (le_max_right _ _).trans_lt l, h, bnd, A', H.restrict I, fo, fr,
    fun _ _ M g h l => pull _ _ M g (I h) (I l)⟩

/-- An `Overlap` configuration with `PriorWideDoubles` in place of `PriorDoubles`. -/
structure WideOverlap (q d a p c t δ u w v l : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  prior : PriorWideDoubles q d t δ
  first : Motion (o) p d a
  low : Motion (o) w d u
  high : Motion (o) l d v
  lt : u < v
  inside : v ≤ c
  age : Age a u v

theorem WideOverlap.step (D : WideOverlap hreg q d a p c t δ u w v l) : u ⋖ w :=
  D.stuck.immediate hreg D.low

theorem WideOverlap.room (D : WideOverlap hreg q d a p c t δ u w v l) : w < v := by
  refine (le_of_not_gt ((D.step hreg).2 D.lt)).lt_of_ne ?_
  intro e
  exact D.low.1.ne (D.stuck.quiet_at hreg D.high (D.inside.trans D.band.high)
    _ _ _ D.low.2 e 1 (by decide) D.stuck.limit.1.le)

theorem WideOverlap.reflect_wide (D : WideOverlap hreg q d a p c t δ u w v l)
    (h : j < d) {F : Finset Ω} (L : ∀ z ∈ F, z ≤ v) :
    ∃ A R y f, PosCopy l (o) F f ∧ f (o) = (o) ∧ f v = d ∧ j < f d ∧
      f d < f a ∧ f a < A ∧ A ≤ f u ∧ f u < f w ∧ f w ≤ R ∧ R < y ∧ y < d ∧
      Reach (f a) d ∧ WideDoublePassage (f d) A R t δ ∧
      RestartChild A R y t t δ ∧ Region y t δ ∧
      ∀ z s, Motion (o) s d z → s ≤ v → z ∈ F → s ∈ F → f s ≤ R := by
  classical
  let G := {a, u, w, v} ∪ F
  have X : a ∈ G := by simp [G]
  have Y : u ∈ G := by simp [G]
  have W : w ∈ G := by simp [G]
  have V : v ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G, m]
  have g := D.age.lo.trans D.lt
  obtain ⟨A, R, y, f, T, J, E, b, r, z, H, B, P, fo, fv, N⟩ :=
    reflect_wide_double hreg D.band D.stuck D.prior D.first D.high g D.inside h G (by
      intro z m
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl | rfl) | m
      exacts [g.le, D.lt.le, (D.room hreg).le, le_rfl, L _ m])
  have m := P.mono _ Y _ W D.low.hi
  have s := N _ _ D.low (D.room hreg).le Y W
  have A' := D.age.map P X Y V
  rw [fv] at A'
  have Z : f a < A := H.lt_of_ne (fun e => by
    rw [e] at A'
    exact (J.past.trans b).not_ge (T.restart.start.blocks A' (m.le.trans s)))
  obtain ⟨_, C'⟩ := T.middle _ z Z
    (JointPinsCoreHardWalls.reach_trans B (D.stuck.limit.reach hreg D.stuck.lt.le).2)
  have hAu : A ≤ f u := le_of_not_gt fun huA =>
    C' _ huA (age_part hreg A' le_rfl huA.le (T.restart.lower.trans_lt (J.past.trans b)).le)
  exact ⟨A, R, y, f, P.restrict I, fo, fv, r, z, Z, hAu, m, s, J.past, b, B, T, J, E,
    fun _ _ M h n o' => N _ _ M h (I n) (I o')⟩

end LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity

#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.finiteLayer_prefixLevel
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.overlap_quiet_open_interval
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.overlap_quiet_full
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.overlap_marked_of_le
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.overlap_reach_u_le_c
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.overlap_no_motion_above_v_of_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.overlap_prefix_level_u_l
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.overlap_limit_reach_and_levels
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.overlap_rigidity_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.WideDoublePassage.over
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.WideDoublePassage.advance
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.WideDoublePassage.before
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.WideDoublePassage.motion_bound
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.reflect_wide_double
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity.WideOverlap.reflect_wide

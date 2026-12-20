import LogicUnity.CrossRepo.JointPinsClosureDoubleChainGap

/-!
# Roof-above-l rigidity on `Overlap`, `LayerEnd` extensions, and `WideOverlap` existence in a gap

Continuing from `JointPinsClosureDoubleChainGap` (A-R2136) on Active #2 (`JOINTPINS`, `E` side):

1. **Roof-above-`l` rigidity and `LayerEnd` extensions on `Overlap`** (with `R : Reach u v`):
   - `overlap_quiet_half_open`: for EVERY row `e : E n x y` (of any roof `y n`) and every `i < n`
     with `u ≤ x i` and `y i < v`, `x i = y i` (upgrading `u < x i` to `u ≤ x i`).
   - `overlap_marked_above_l` and `overlap_quiet_above_l`: for EVERY row `e : E n x y` with
     `l < y n` (no `< δ` bound) and every `i < n` with `u ≤ x i` and `y i ≤ v`,
     `Marked (Response n x y E E) (y n) u u` and `x i = y i` (ruling out `y i = v` at all
     roofs strictly above `l` via `MarkerSystem.interior`).
   - In `LayerEnd u v`:
     - `overlap_mark_to_l`: extends `Overlap.mark` from `y i ≤ v` to `y i ≤ l`.
     - `overlap_quiet_to_l_limit`: for EVERY row `e : E n x y` with `l < y n` and every `i < n`
       with `u ≤ x i < v` and `y i ≤ l`, `x i = y i` (also ruling out jumps from `[u, v)` to `l`).
     - `overlap_cofinal_reach_pair_limit`: cofinally many reflected pairs `u' ⋖ w' < v' < u` with
       `Motion o w' d u'`, `Reach u' v'`, and `Age a u' v'`.

2. **Longer restart thresholds at a middle start (`WideDoublePassage` / `WideOverlap`)**:
   - `PriorWideDoubles.{cover,limit,quiet}`, `MinimalMixed.first_unwide`,
     `ProperBand.wide_overlap_of_failure`, and `wide_overlap_in_gap`: any strict gap `S < C`
     forces a `WideOverlap` with `Reach u v` at the first `¬WideDoubled d t δ`.
   - `WideOverlap.quiet_at_v`: unconditionally on every `WideOverlap` (without `a ⋖ r`), every
     row with roof `y n = v` fixes every `x i ∈ [d, w]`.
   - `WideOverlap.no_motion_at_pred_v`: unconditionally on every `WideOverlap`, if `j ⋖ v` then
     `¬AnyMotion o d j`.
   - `WideOverlap.clear_or_split`: any `Age a j u` with `j < u` forces `A ≤ f j < f u < f w ≤ R`
     under `WideOverlap.reflect_wide`, isolating `A < f u` as the sole obstruction to `clear`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureOverlapWide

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

/-! ### Part 1: Roof-above-`l` rigidity and `LayerEnd` extensions on `Overlap` -/

section OverlapAboveL

variable (D : Overlap hreg q d a p c t δ u w v l)
include D

private theorem overlap_finite_of_between (R : Reach u v) (hu : u ≤ j) (hv : j < v) :
    FiniteLayer u j := by
  rcases D.length hreg R with F | L
  · exact F.lower hu hv.le
  · rcases hu.eq_or_lt with rfl | hu'
    · exact FiniteLayer.base u
    · exact (L.all j hv).resolve_left hu'.not_gt

/-- For ANY row `e : E n x y` (of any roof `y n`) and any `i < n` with `u ≤ x i` and `y i < v`,
    `x i = y i`. -/
theorem overlap_quiet_half_open (R : Reach u v) (e : E n x y)
    (h : i < n) (gu : u ≤ x i) (yv : y i < v) : x i = y i := by
  refine (e.shape.le _ h.le).eq_or_lt.resolve_right fun hmov => ?_
  have hyi_u : u < y i := gu.trans_lt hmov
  have hxi_lt : x i < v := hmov.trans yv
  have G := row_system hreg e h D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower (D.low.1.le.trans gu)
      ((e.shape.le _ h.le).trans (yv.le.trans (D.before_top hreg).le)))
  have M : Marked (Response n x y E E) (y n) d d :=
    (G.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)).resolve_right
      (fun H => D.empty hreg hyi_u yv ⟨_, H.2⟩)
  exact hmov.ne (marked_finite e (D.mark hreg R e h gu yv.le M) h.le
    (overlap_finite_of_between hreg D R gu hxi_lt))

/-- Every row with roof `l < y n` and `i < n` with `u ≤ x i` and `y i ≤ v` marks `u`. -/
theorem overlap_marked_above_l (R : Reach u v) (e : E n x y)
    (hl : l < y n) (h : i < n) (gu : u ≤ x i) (yv : y i ≤ v) :
    Marked (Response n x y E E) (y n) u u := by
  have hvl : v < l := (D.stuck.immediate hreg D.high).lt
  have G := row_system hreg e h D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower (D.low.1.le.trans gu)
      ((e.shape.le _ h.le).trans (yv.trans (D.before_top hreg).le)))
  have M : Marked (Response n x y E E) (y n) d d :=
    G.interior hreg (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)
      (yv.trans_lt hvl) hl
  exact D.mark hreg R e h gu yv M

/-- For EVERY row `e : E n x y` with `l < y n` (no `< δ` bound) and every `i < n` with
    `u ≤ x i` and `y i ≤ v`, `x i = y i`. -/
theorem overlap_quiet_above_l (R : Reach u v) (e : E n x y)
    (hl : l < y n) (h : i < n) (gu : u ≤ x i) (yv : y i ≤ v) : x i = y i := by
  refine (e.shape.le _ h.le).eq_or_lt.resolve_right fun hmov => ?_
  exact hmov.ne (marked_finite e (overlap_marked_above_l hreg D R e hl h gu yv) h.le
    (overlap_finite_of_between hreg D R gu (hmov.trans_le yv)))

private theorem overlap_reach_u_le_c (Rz : Reach u k) : k ≤ c :=
  D.band.top.2 (JointPinsCoreHardWalls.reach_trans
    (Reach.lower D.band.top.1 D.age.lo.le (D.lt.le.trans D.inside)) Rz)

/-- In `LayerEnd u v`, `Overlap.mark` extends to `y i ≤ l`. -/
theorem overlap_mark_to_l (R : Reach u v) (L : LayerEnd u v)
    (e : E n x y) (s : i < n) (h : u ≤ x i) (k : y i ≤ l)
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) u u := by
  classical
  have Rul : Reach u l := JointPinsCoreHardWalls.reach_trans R (D.second_top hreg L).1
  have hlc : l ≤ c := overlap_reach_u_le_c hreg D Rul
  obtain ⟨A, hLA, hJA⟩ := M
  let B := {d, a, u, y i} ∪ A
  have Y := h.trans (e.shape.le _ s.le)
  have Z := Y.trans_lt (e.shape.right _ _ s le_rfl)
  refine ⟨B, ?_, ?_⟩
  · intro z m
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [D.low.1.trans Z, D.age.lo.trans Z, Z, e.shape.right _ _ s le_rfl, hLA _ m]
  intro F f P I
  have X : d ∈ F := I (by simp [B])
  have V : a ∈ F := I (by simp [B])
  have U : u ∈ F := I (by simp [B])
  have G : y i ∈ F := I (by simp [B])
  have fd := hJA _ _ P (fun _ m => I (by simp [B, m]))
  have T : Reach (f a) (f (y i)) := P.keep _ _ _ (Reach.lower D.band.top.1
    (D.age.lo.le.trans Y) (k.trans hlc)) (fun _ _ => ⟨V, G⟩)
  have H : Reach (f u) (f (y i)) := P.keep _ _ _ (Rul.lower Y k) (fun _ _ => ⟨U, G⟩)
  rw [P.pin _ s.le G] at H T
  have W := (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
  have fa : a ≤ f a := le_of_not_gt fun m =>
    W _ (fd.trans_lt (P.mono _ X _ V D.first.1)) m (T.lower m.le (D.age.lo.le.trans h))
  exact le_of_not_gt fun j =>
    D.clear hreg j ((H.lower j.le h).param (fa.trans_lt (P.mono _ V _ U D.age.lo)))

/-- In `LayerEnd u v`, for EVERY row `e : E n x y` with `l < y n` and every `i < n` with
    `u ≤ x i < v` and `y i ≤ l`, `x i = y i` (ruling out jumps from `[u, v)` to `l`). -/
theorem overlap_quiet_to_l_limit (R : Reach u v) (L : LayerEnd u v) (e : E n x y)
    (hl : l < y n) (h : i < n) (gu : u ≤ x i) (xv : x i < v) (yl : y i ≤ l) :
    x i = y i := by
  have hvl : v ⋖ l := D.stuck.immediate hreg D.high
  rcases le_or_gt (y i) v with yv | yv
  · exact overlap_quiet_above_l hreg D R e hl h gu yv
  have hy_eq : y i = l := le_antisymm yl (le_of_not_gt (hvl.2 yv))
  have hlt : l ≤ t := le_of_not_gt (hvl.2 (D.before_top hreg))
  have Rul : Reach u l := JointPinsCoreHardWalls.reach_trans R (D.second_top hreg L).1
  have hlc : l ≤ c := overlap_reach_u_le_c hreg D Rul
  have hnom : ¬AnyMotion (o) d l := fun H =>
    D.only hreg H hvl.lt hlc (Rul.param D.age.lo)
  have G := row_system hreg e h D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower (D.low.1.le.trans gu)
      ((e.shape.le _ h.le).trans (yl.trans hlt)))
  have M : Marked (Response n x y E E) (y n) d d :=
    (G.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)).resolve_right
      (fun H => hnom ⟨_, hy_eq ▸ H.2⟩)
  exact marked_finite e (overlap_mark_to_l hreg D R L e h gu yl M) h.le
    (overlap_finite_of_between hreg D R gu xv)

/-- In `LayerEnd u v`, responding to `Reach u l` yields cofinally many reflected pairs
    `u' ⋖ w' < v' < u` below `u` carrying `Motion o w' d u'`, `Reach u' v'`, and `Age a u' v'`. -/
theorem overlap_cofinal_reach_pair_limit (R : Reach u v) (L : LayerEnd u v)
    (h : j < u) {F : Finset Ω} (low : ∀ z ∈ F, z < l) :
    ∃ f, PosCopy u u F f ∧ j < f u ∧ f u < u ∧
      Motion (o) (f w) d (f u) ∧ f u ⋖ f w ∧ f w < f v ∧ f v < u ∧
      Reach (f u) (f v) ∧ ¬Step (f u) ∧ Age a (f u) (f v) := by
  classical
  have hvl : v ⋖ l := D.stuck.immediate hreg D.high
  have Rul : Reach u l := JointPinsCoreHardWalls.reach_trans R (D.second_top hreg L).1
  have g := D.room hreg
  have k := (D.step hreg).lt
  let G := insert (o) (insert d (insert a (insert u (insert w (insert v (insert j F))))))
  have O : o ∈ G := by simp [G]
  have X : d ∈ G := by simp [G]
  have Y : a ∈ G := by simp [G]
  have B : u ∈ G := by simp [G]
  have W : w ∈ G := by simp [G]
  have V : v ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G, m]
  have z := (k.trans g).trans hvl.lt
  have y := D.low.1
  obtain ⟨f, Q⟩ := E.respond Rul G (by
    intro x m
    simp only [G, Finset.mem_insert] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | m
    exacts [D.first.lo.trans (y.trans z), y.trans z, D.age.lo.trans z,
      z, g.trans hvl.lt, hvl.lt, h.trans z, low _ m])
  have P : PosCopy u u G f := ⟨Q.mono, Q.fix, Q.bound, Q.keep⟩
  have M := D.low.map P O X B W
  rw [P.fix _ O (D.first.lo.trans y), P.fix _ X y] at M
  have Ecov := D.stuck.immediate hreg M
  have Rfuv : Reach (f u) (f v) := P.keep _ _ _ R (fun _ _ => ⟨B, V⟩)
  have hfwv : f w < f v := P.mono _ W _ V g
  have hfuw : f u < f w := Ecov.lt
  have Rw : Reach (f u) (f w) := Rfuv.lower hfuw.le hfwv.le
  have hla : a < f u := (P.fix _ Y D.age.lo).symm.trans_lt (P.mono _ Y _ B D.age.lo)
  exact ⟨f, P.restrict I, (P.fix _ J h).symm.trans_lt (P.mono _ J _ B h), P.bound _ B,
    M, Ecov, hfwv, P.bound _ V, Rfuv, no_step_of_reach Rw hfuw, Rfuv.param hla⟩

end OverlapAboveL

/-! ### Part 2: Longer restart thresholds at a middle start (`WideDoublePassage` / `WideOverlap`) -/

/-- A `DoublePassage` without the one-step covering requirement `a ⋖ r` in `middle`. -/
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

include hreg in
theorem PriorWideDoubles.cover (A : PriorWideDoubles q d t δ)
    (T : Region q t δ) (k : d < t) (u : q ≤ a) (g : a < d) :
    ∃ z b r w, q ≤ z ∧ z ≤ a ∧ WideDoublePassage z b r t δ ∧
      RestartChild b r w t t δ ∧ Region w t δ ∧ a < w ∧ w < d := by
  obtain ⟨z, l, ⟨h, R⟩, J⟩ := greatest_start hreg T.top.1 u (g.trans k).le
  obtain ⟨b, r, w, V, N, W, p⟩ := A z l (h.trans_lt g) R
  refine ⟨z, b, r, w, l, h, V, N, W, lt_of_not_ge ?_, p⟩
  intro f
  exact (V.le.trans_lt N.low).not_ge
    (J (show w ∈ {y | y ≤ a ∧ Reach y t} from ⟨f, W.top.1⟩))

include hreg in
theorem PriorWideDoubles.limit (A : PriorWideDoubles q d t δ)
    (T : Region q t δ) (k : d < t) (l : q < d) : RegionLimit q d t δ := by
  refine ⟨l, ?_⟩
  intro z h
  obtain ⟨_, _, _, w, _, _, _, _, V, i, j⟩ :=
    A.cover hreg T k (le_max_left q z) (max_lt l h)
  exact ⟨w, (le_max_right _ _).trans_lt i, j, (le_max_left _ _).trans i.le, V⟩

include hreg in
theorem PriorWideDoubles.quiet (A : PriorWideDoubles q d t δ)
    (T : Region q t δ) (k : d < t) (e : E n x y) (u : d ≤ y n)
    (v : y n < δ) (j : i < n) (l : q ≤ x i) (m : x i < d) : x i = y i := by
  obtain ⟨z, b, r, w, _, s, J, N, _, f, p⟩ := A.cover hreg T k l m
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro H
  have W := T.proper _ _ _ e v _ j l (m.trans k).le
  have G := J.over e (N.past.trans (p.trans_le u)) v j s H W
  obtain ⟨b', g, _, r', _, V⟩ := N.net _ f
  have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) H
  exact H.ne (V _ _ _ M.2 (r'.trans (p.trans_le u)) v 1 (by decide) G g)

include hreg in
theorem first_unwide (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, QuietObstruction q d t δ ∧ d < x i ∧
      PriorWideDoubles q d t δ ∧ ¬WideDoubled d t δ := by
  classical
  let B := {d | d = x i ∨ q < d ∧ d < x i ∧ Reach d t ∧ ¬WideDoubled d t δ}
  have top : x i ∈ B := Or.inl rfl
  obtain ⟨d, D, M⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨_, top⟩
  have f := le_of_not_gt (M _ top)
  have k := f.trans_lt (l.trans_le u)
  have G : q < d := D.elim (fun w => g.trans_eq w.symm) And.left
  have A : PriorWideDoubles q d t δ := by
    intro z s p R
    have J := p.trans_le f
    have H : WideDoubled z t δ := by
      rcases s.eq_or_lt with rfl | s
      · exact wideDoubled_of_restart T.restart
      exact Classical.byContradiction fun N => M _ (Or.inr ⟨s, J, R, N⟩) p
    obtain ⟨a, r, H⟩ := H
    obtain ⟨w, N, V, m⟩ := H.advance hreg K e h v j J.le l u
    refine ⟨a, r, w, H, N, V, ?_⟩
    rcases D with b | ⟨_, _, L, X⟩
    · exact m.trans_eq b.symm
    exact H.before hreg N V L p X
  have L := A.limit hreg T k G
  obtain ⟨s, _⟩ := K.local_lower hreg T e h v j g l u
  have Z := L.no_finite hreg k T.bound e j f l s (h.trans_le (e.shape.le _ le_rfl))
  have b := f.lt_of_ne (fun r => Z (NearLayer.of_le r.ge))
  have V := (D.resolve_left b.ne).2.2.2
  refine ⟨d, ⟨⟨T, L, k, ?_⟩, K, fun J => l.ne (J _ _ _ e h v i j b (l.le.trans u)),
    fun _ W => V (wideDoubled_of_restart W), fun H => Z (H.down (l.le.trans u))⟩, b, A, V⟩
  exact fun _ _ _ e l v _ j g z => A.quiet hreg T k e l v j g z

/-- An `Overlap` configuration at a `PriorWideDoubles` limit. -/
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

theorem wide_overlap_of_failure (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorWideDoubles q d t δ)
    (N : ¬WideDoubled d t δ) :
    ∃ u w v l, WideOverlap hreg q d a p c t δ u w v l ∧ Reach u v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Z : ¬SeparatedInputs hreg d a c := by
    intro H
    obtain ⟨_, _, _, _, _, D⟩ :=
      B.separated_top hreg U M J H (fun E => N (wideDoubled_of_double (.of_passable E)))
    exact N (wideDoubled_of_double (D.doubled hreg))
  unfold SeparatedInputs at Z
  push Not at Z
  obtain ⟨u, v, ⟨l, Y⟩, k, g, h, R, _⟩ := Z
  obtain ⟨w, S'⟩ := exists_covBy_of_noMaxOrder u
  exact ⟨_, _, _, _, ⟨B, U, K, M, pull_reach hreg Y R (M.1.trans g) S', Y, h, k, R.param g⟩, R⟩

theorem WideOverlap.step (D : WideOverlap hreg q d a p c t δ u w v l) : u ⋖ w :=
  D.stuck.immediate hreg D.low

theorem WideOverlap.room (D : WideOverlap hreg q d a p c t δ u w v l) : w < v := by
  refine (le_of_not_gt ((D.step hreg).2 D.lt)).lt_of_ne ?_
  intro e
  exact D.low.1.ne (D.stuck.quiet_at hreg D.high (D.inside.trans D.band.high)
    _ _ _ D.low.2 e 1 (by decide) D.stuck.limit.1.le)

theorem WideOverlap.before_top (D : WideOverlap hreg q d a p c t δ u w v l) : v < t :=
  (D.inside.trans D.band.high).lt_of_ne fun e => D.stuck.no_top hreg (e ▸ D.high)

/-- Any strict stage-one gap `S < C` forces a `WideOverlap` with `Reach u v` at the first
    `¬WideDoubled d t δ`. -/
theorem wide_overlap_in_gap (gap : S < C) :
    ∃ q d a p c t δ u w v l, δ ≤ S ∧ LeastObstructionBound δ ∧
      QuietObstruction q d t δ ∧ ¬WideDoubled d t δ ∧
      WideOverlap hreg q d a p c t δ u w v l ∧ Reach u v ∧ v < t := by
  obtain ⟨q, d₀, t, _, δ, _, _, h, J, _, V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base, fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_, _, _, _, e, s, v, j, g, l, u⟩ := X.witness
  obtain ⟨d, U, _, K, N⟩ := first_unwide hreg V.minimal V.base e s v j g l u
  obtain ⟨a, p, c, B, M⟩ := U.proper_band hreg
  obtain ⟨_, _, _, _, D, R⟩ := wide_overlap_of_failure hreg B U M J K N
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, h, J, U, N, D, R, D.before_top hreg⟩

private theorem reflect_wide_double (B : ProperBand (o) d a p c t δ)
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

/-- Unconditionally on every `WideOverlap` (without `a ⋖ r`), every row with roof `y n = v`
    fixes every input `x i ∈ [d, w]`. -/
theorem WideOverlap.quiet_at_v (D : WideOverlap hreg q d a p c t δ u w v l)
    (e : E n x y) (hv : y n = v) (h : i < n) (g : d ≤ x i) (k : x i ≤ w) :
    x i = y i := by
  classical
  let F := insert d (insert u (insert w (insert v (rowSupport n x y))))
  have hV : v ∈ F := by simp [F]
  have hX : d ∈ F := by simp [F]
  have hW : w ∈ F := by simp [F]
  have hR : On F n x y := fun _ j =>
    ⟨by simp [F, mem_rowSupport_left j], by simp [F, mem_rowSupport_right j]⟩
  obtain ⟨A, R, y', f, P, _, fv, _, _, _, _, _, hfwR, hRy, hyd, _, T, _, _, _⟩ :=
    D.reflect_wide hreg D.stuck.limit.1 (F := F) (by
      intro z m
      simp only [F, Finset.mem_insert] at m
      rcases m with rfl | rfl | rfl | rfl | m
      exacts [D.high.1.le, D.lt.le, (D.room hreg).le, le_rfl,
        le_of_not_gt fun h' =>
          lt_irrefl z (rowSupport_lt_of_roof_lt e (hv.le.trans_lt h') _ m)])
  have hL := P.keep _ _ _ e hR
  have hfyn : f (y n) = d := (congrArg f hv).trans fv
  have hU : R < f (y n) := (hRy.trans hyd).trans_eq hfyn.symm
  have hY : f (y n) < δ := hfyn.le.trans_lt (D.stuck.lt.trans D.stuck.base.bound)
  have hB := (hR _ h.le).1
  have hH : f d ≤ f (x i) := g.eq_or_lt.elim (fun E => (congrArg f E).le)
    fun t' => (P.mono _ hX _ hB t').le
  have hK : f (x i) ≤ R := (k.eq_or_lt.elim (fun E => (congrArg f E).le)
    fun t' => (P.mono _ hB _ hW t').le).trans hfwR
  refine (e.shape.le _ h.le).eq_or_lt.resolve_right fun hmov => ?_
  have hM := P.mono _ hB _ (hR _ h.le).2 hmov
  rcases lt_or_ge (f (x i)) A with hm | hm
  · exact hM.ne (T.quiet _ _ _ hL hU hY _ h hH hm)
  rcases hm.eq_or_lt with hz | hz
  · exact (T.restart.over hL hY h (hz.trans_lt hM)
      ((hL.shape.right _ _ h le_rfl).trans_le (hfyn.le.trans D.stuck.lt.le)).le hU).ne hz
  exact hM.ne (T.restart.quiet _ _ _ (descend hreg hL (JointPinsCoreHardWalls.reach_refl _)
    h (hL.shape.right _ _ h le_rfl) hM).2 hU hY 1 (by decide) hz hK)

/-- Unconditionally on every `WideOverlap`, no immediate predecessor `j ⋖ v` admits
    `AnyMotion o d j`. -/
theorem WideOverlap.no_motion_at_pred_v (D : WideOverlap hreg q d a p c t δ u w v l)
    (hjv : j ⋖ v) : ¬AnyMotion (o) d j := by
  rintro ⟨_, M⟩
  exact M.1.ne (D.quiet_at_v hreg (M.trim hjv).2 rfl (i := 1) (by decide)
    le_rfl (D.low.1.trans D.low.hi).le)

/-- Under `WideOverlap`, any `Age a j u` with `j < u` forces `A ≤ f j < f u < f w ≤ R`
    in every `reflect_wide` reflection above `k < d`, isolating `A < f u` as the sole
    obstruction to `WideOverlap.clear`. -/
theorem WideOverlap.clear_or_split (D : WideOverlap hreg q d a p c t δ u w v l)
    (hj : j < u) (Eage : Age a j u) (hk : k < d) :
    ∃ (A R y : Ω) (f : Ω → Ω), WideDoublePassage (f d) A R t δ ∧
      k < f d ∧ f d < f a ∧ f a < A ∧ A ≤ f j ∧ f j < f u ∧ f u < f w ∧ f w ≤ R ∧
      R < y ∧ y < d := by
  classical
  let F : Finset Ω := {a, j, u, w, v}
  have hX : a ∈ F := by simp [F]
  have hJ : j ∈ F := by simp [F]
  have hU : u ∈ F := by simp [F]
  obtain ⟨A, R, y, f, P, _, _, hkd, hda, haA, hAu, huw, hwR, hRy, hyd, hRa, T, _, _, _⟩ :=
    D.reflect_wide hreg hk (F := F) (by
      intro z m
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with rfl | rfl | rfl | rfl | rfl
      exacts [(D.age.lo.trans D.lt).le, (hj.trans D.lt).le, D.lt.le,
        (D.room hreg).le, le_rfl])
  have hA' := Eage.map P hX hJ hU
  have hfjfu : f j < f u := P.mono _ hJ _ hU hj
  have hW := JointPinsCoreHardWalls.reach_trans hRa (D.stuck.limit.reach hreg D.stuck.lt.le).2
  have hAfj : A ≤ f j := le_of_not_gt fun hlt =>
    (T.middle _ hda haA hW).2 _ hlt (age_part hreg hA' le_rfl hlt.le hAu)
  exact ⟨A, R, y, f, T, hkd, hda, haA, hAfj, hfjfu, huw, hwR, hRy, hyd⟩

end LogicUnity.CrossRepo.JointPinsClosureOverlapWide

#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.overlap_quiet_half_open
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.overlap_marked_above_l
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.overlap_quiet_above_l
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.overlap_mark_to_l
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.overlap_quiet_to_l_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.overlap_cofinal_reach_pair_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.PriorWideDoubles.cover
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.PriorWideDoubles.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.PriorWideDoubles.quiet
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.first_unwide
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.wide_overlap_of_failure
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.wide_overlap_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.WideOverlap.reflect_wide
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.WideOverlap.quiet_at_v
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.WideOverlap.no_motion_at_pred_v
#print axioms LogicUnity.CrossRepo.JointPinsClosureOverlapWide.WideOverlap.clear_or_split

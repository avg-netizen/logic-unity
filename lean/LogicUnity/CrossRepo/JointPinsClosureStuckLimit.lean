import LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart

/-!
# Stuck `RegionLimit` obstruction at the least obstruction bound

Following `JointPinsClosureStrictDropRestart.unconditional_same_max_tower_in_gap`,
any stage-one gap `S < C` yields a least obstruction bound `δ₀ ≤ S` and a stuck
`RegionLimit q₀ M t₀ δ₀` trapping all earlier `RestartObstruction`s below `M`.

In this module we:
1. Introduce `QuietBoundary` and `QuietObstruction`, weakening `TowerBoundary`
   by replacing the `next` field with `quiet` (no `U.next` or `U.separate` needed).
2. Lift the entire `ProperCut` / `ProperEnd` / `ProperBand` existence chain
   (through `ProperEnd.band` and `ProperEnd.motion`) to `QuietObstruction`.
3. Pass to the least stuck limit `M* ≤ M` at `δ₀`, establish the exact dichotomy
   for every `z ∈ [q₀, M*)` with `Reach z t₀` (either `RestartRegion z` or a
   `c = t₀` `RestartObstruction` + `ProperBand` block strictly below `M*`), prove
   that obstructions are cofinal in `M*`, and deduce `QuietObstruction q₀ M* t₀ δ₀`
   and `ProperBand (o) M* a p c t₀ δ₀` unconditionally from `S < C`.
4. Prove the exact separation theorem at `M*`: any response `f` to a motion
   `N : Motion (o) u M* r` (`r ≤ t₀`) with an earlier `AnyMotion (o) M* b` and
   `Age M* b r` must send `M*` to a Case-2 obstruction `d' = f M*` and pin
   `f b = a'` and `f s = p'`. This yields **two-point separation** at `M*` and
   three sharp constraints on any hypothetical counterexample `N : Motion (o) u M* r`
   (`a < r ≤ c`) to `ProperBand.no_move` at `M*`:
   - `p < r`,
   - no intermediate incoming reach `Reach z r` for `a < z < r`, and
   - no row with roof in `(p, r]` can move any `x i ≤ a` above `a`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureStuckLimit

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsClosure JointPinsClosureStrictDropRestart
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsFiniteGapRigidity
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t δ δ₀ : Ω} {m n s i : ℕ} {x y z : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-! ## Section 1: `QuietBoundary` and `QuietObstruction` -/

structure QuietBoundary (q d t c : Ω) : Prop where
  base : Region q t c
  limit : RegionLimit q d t c
  lt : d < t
  quiet : ∀ n (x y : ℕ → Ω), E n x y → d ≤ y n → y n < c →
    ∀ i < n, q ≤ x i → x i < d → x i = y i

structure QuietObstruction (q d t c : Ω) : Prop extends QuietBoundary q d t c where
  minimal : MinimalMixed t c
  moving : ¬FixedBetween d t c
  stuck : ∀ b, ¬RestartRegion d b t c
  far : ¬NearLayer d t

theorem QuietBoundary.at_start (U : QuietBoundary q d t δ) : QuietRoof q d := by
  intro n x y e Y i j g
  exact U.quiet _ _ _ e Y.ge (Y.trans_lt (U.lt.trans U.base.bound)) i j g
    (((e.shape.le _ j.le).trans_lt (e.shape.right _ _ j le_rfl)).trans_eq Y)

theorem QuietBoundary.at_motion_before (U : QuietBoundary q d t δ)
    (room : ∀ p, r ⋖ p → p < δ)
    (M : Motion (o) a d r) (k : r ≤ t) : QuietRoof q r := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, w⟩ := exists_covBy_of_noMaxOrder r
  have s := room _ w
  intro n x y e Y i j g
  let F := insert q (rowSupport n x y)
  have Q : q ∈ F := Finset.mem_insert_self _ _
  have B : On F n x y := fun _ h =>
    ⟨Finset.mem_insert_of_mem (mem_rowSupport_left h),
      Finset.mem_insert_of_mem (mem_rowSupport_right h)⟩
  have L := U.limit.1.trans M.1
  obtain ⟨f, H, V⟩ := U.base.fixed _ _ _ (M.trim w).2 s 1 (by decide) L.le k F (by
    intro a m
    change a < p
    rcases Finset.mem_insert.mp m with rfl | m
    exacts [L.trans w.lt, rowSupport_lt_of_roof_lt e (Y.trans_lt w.lt) _ m])
  have R : r ∈ F := Y ▸ (B _ le_rfl).2
  have fr : f r = d := H.pin 1 (by decide) R
  have P := H.keep _ _ _ e B
  have A := (congrArg f Y).trans fr
  have W : q ≤ f (x i) := by
    have h := V _ Q le_rfl
    rcases g.eq_or_lt with l | l
    exacts [h.ge.trans_eq (congrArg f l), h.ge.trans (H.mono _ Q _ (B _ j.le).1 l).le]
  have G := U.at_start _ _ _ P A i j W
  exact (e.shape.le _ j.le).eq_or_lt.resolve_right fun l =>
    (H.mono _ (B _ j.le).1 _ (B _ j.le).2 l).ne G

theorem QuietObstruction.room (U : QuietObstruction q d t δ)
    (l : a ≤ t) (w : a ⋖ b) : b < δ :=
  room_of_move U.moving l w

theorem QuietObstruction.quiet_at (U : QuietObstruction q d t δ)
    (M : Motion (o) a d r) (k : r ≤ t) : QuietRoof q r :=
  U.at_motion_before hreg (fun _ w => U.room k w) M k

theorem QuietBoundary.immediate (U : QuietBoundary q d t δ)
    (N : Motion (o) a d b) : b ⋖ a := by
  have W := row_system hreg N.2 (i := 1) (by decide) N.lo
    (JointPinsCoreHardWalls.reach_refl d)
  refine ((W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_left ?_).1
  intro M
  exact N.1.ne (marked_finite N.2 M (i := 1) (by decide) (FiniteLayer.base _))

theorem QuietBoundary.universal (U : QuietBoundary q d t δ)
    (sh : Shape n x y) (N : Motion (o) (y n) d (y i)) (v : y n ≤ t)
    (j : i < n) (g : d ≤ x i) (k : x 0 ≤ d)
    (prior : ∀ s < n, s ≠ i → x s = y s ∧ y s < d) :
    E n x y := by
  classical
  have w := U.immediate hreg N
  have u := N.hi.le.trans v
  have J := (U.limit.reach hreg U.lt.le).2.lower g ((sh.le _ j.le).trans u)
  refine unfold_E.mpr ⟨sh, ?_⟩
  intro F low
  let B := insert q (F.filter (· < d))
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have h : B.max' m < d := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun r => r.trans_lt U.limit.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨r, t', l, _, T⟩ := U.limit.2 _ h
  let G := insert (y i) F
  have Y : y i ∈ G := Finset.mem_insert_self _ _
  have Z : F ⊆ G := Finset.subset_insert _ _
  obtain ⟨f, H, A⟩ := T.fixed _ _ _ N.2 (v.trans_lt U.base.bound)
    1 (by decide) (l.trans N.1).le u G (by
      intro z p
      change z < y n
      rcases Finset.mem_insert.mp p with rfl | p
      exacts [N.hi, low _ p])
  have R : PosCopy (y n) (o) G f := ⟨H.mono, H.fix, H.bound, H.keep⟩
  have E' := R.restrict Z
  have P := show f (y i) = d from H.pin 1 (by decide) Y
  have K (z) (m : z ∈ F) (e : z < d) : Function.update f (y i) (x i) z = z :=
    (Function.update_of_ne (e.trans N.1).ne _ _).trans
      (A _ (Z m) ((B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m, e⟩))).trans t'.le))
  have L (z) (m : z ∈ F) := w.le_of_lt (low _ m)
  have O : OrderOn F f := E'.mono
  refine ⟨Function.update f (y i) (x i), O.top L (P.le.trans g), fun _ m v => K _ m (v.trans_le k), ?_, ?_, ?_⟩
  · intro s h z
    have h' := h.lt_of_ne fun r => (low _ z).ne (congrArg y r)
    by_cases p : s = i
    · subst s
      exact Function.update_self ..
    obtain ⟨a, b⟩ := prior _ h' p
    exact (K _ z b).trans a.symm
  · intro z m
    rcases (L _ m).eq_or_lt with e | e
    · rw [e, Function.update_self]
      exact sh.left _ _ j le_rfl
    rw [Function.update_of_ne e.ne]
    exact ((H.mono _ (Z m) _ Y e).trans_eq P).trans_le
      (g.trans (sh.left _ _ j le_rfl).le)
  intro m a b e s
  exact (top_iff O L s (show Reach (f (y i)) (x i) from P.symm ▸ J)).mpr
    (E'.keep _ _ _ e s)

theorem QuietBoundary.local_respond (U : QuietBoundary q d t δ)
    (e : E n x y) (v : y n < δ)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ d ≤ f d := by
  classical
  obtain ⟨A, L, N⟩ := M
  let V := insert q (F.filter (· < d))
  have m : V.Nonempty := Finset.insert_nonempty _ _
  have l : V.max' m < d := (Finset.mem_insert.mp (V.max'_mem m)).elim
    (fun e => e.trans_lt U.limit.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨r, w, z, _, T⟩ := U.limit.2 _ l
  let G := F ∪ A
  have Z : F ⊆ G := Finset.subset_union_left
  obtain ⟨f, H, I⟩ := T.fixed _ _ _ e v _ j (z.le.trans g) h G (by
    intro x s
    exact (Finset.mem_union.mp s).elim (low _) (L _))
  have H' : PosCopy (x n) (x 0) G f := ⟨H.mono, H.fix, H.bound, H.keep⟩
  have Q := H'.restrict Z
  refine ⟨f, ⟨Q.mono, Q.fix, fun _ m h => H.pin _ m (Z h), Q.bound, Q.keep⟩,
    ⟨Q.mono, ?_, Q.bound, Q.keep⟩, N _ _ H Finset.subset_union_right⟩
  intro v i a
  exact I _ (Z i) ((V.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i, a⟩))).trans w.le)

include hreg in
theorem QuietBoundary.fix_mark (U : QuietBoundary q d t δ)
    (e : E n x y) (v : y n < δ)
    (j : i < n) (g : d ≤ x i) (h : x i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (clear : ∀ z, d < z → z < x i → ¬Reach z (x i)) :
    FixThrough d n x y := by
  classical
  intro F low
  have b := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans g) h
  have R := (U.limit.reach hreg U.lt.le).2.lower (g.trans (e.shape.le _ j.le)) b
  obtain ⟨A, L, N⟩ := M
  let V := insert q (F.filter (· < d))
  have m : V.Nonempty := Finset.insert_nonempty _ _
  have l : V.max' m < d := (Finset.mem_insert.mp (V.max'_mem m)).elim
    (fun e => e.trans_lt U.limit.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨r, w, z, _, T⟩ := U.limit.2 _ l
  let G := insert d (insert (y i) (F ∪ A))
  have D : d ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G, j]
  have u := e.shape.right _ _ j le_rfl
  obtain ⟨f, H, I⟩ := T.fixed _ _ _ e v _ j (z.le.trans (g.trans (e.shape.le _ j.le))) b G (by
    intro x s
    simp only [G, Finset.mem_insert, Finset.mem_union] at s
    rcases s with rfl | rfl | s | s
    exacts [(g.trans (e.shape.le _ j.le)).trans_lt u, u, low _ s, L _ s])
  have H' : PosCopy (x n) (x 0) G f := ⟨H.mono, H.fix, H.bound, H.keep⟩
  have fd := N _ _ H (fun _ j => by simp [G, j])
  have X := H.pin _ j.le Y
  have W : Reach (f d) (f (y i)) := H.keep _ _ _ R (fun _ _ => ⟨D, Y⟩)
  rw [X] at W
  have s : f d = d := by
    rcases (g.trans (e.shape.le _ j.le)).eq_or_lt with t | t
    · exact ((congrArg f t).trans X).trans (le_antisymm
        ((e.shape.le _ j.le).trans_eq t.symm) g)
    exact (fd.eq_or_lt.resolve_right fun p =>
      clear _ p ((H.mono _ D _ Y t).trans_eq X) W).symm
  have Q := H'.restrict Z
  refine ⟨f, ⟨Q.mono, Q.fix, fun _ m h => H.pin _ m (Z h), Q.bound, Q.keep⟩, ?_⟩
  intro v i a
  rcases a.eq_or_lt with rfl | a
  · exact s
  exact I _ (Z i) ((V.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i, a⟩))).trans w.le)

/-! ## Section 2: `ProperCut`, `ProperEnd`, and `ProperBand` for `QuietObstruction` -/

theorem QuietObstruction.first_cut (U : QuietObstruction q d t δ) :
    ∃ b, ProperCut (o) d b t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, w⟩ := exists_covBy_of_noMaxOrder d
  obtain ⟨b, s⟩ := exists_covBy_of_noMaxOrder p
  have L := ((FiniteLayer.base d).next w).next s
  have k := NearLayer.apart (.inr L) U.far
  have M := U.limit.first_move hreg (s.le.trans k.le) U.base.bound w s
  refine ⟨_, w.lt.trans s.lt, k.le, L.level, ?_, ?_⟩
  · rintro ⟨a, H⟩
    exact M.1.ne (U.quiet_at hreg H k.le _ _ _ M.2 rfl 1 (by decide) U.limit.1.le)
  intro n x y e _ v i j g l N
  exact ⟨marked_finite e N j.le (L.lower g l), U.fix_mark hreg e v j g (l.trans k.le) N
    (fun _ h u => (L.lower h.le (u.le.trans l)).no_reach h u)⟩

theorem QuietObstruction.no_top (U : QuietObstruction q d t δ)
    (N : Motion (o) a d t) : False := by
  have D := U.moving
  unfold FixedBetween at D
  push Not at D
  obtain ⟨n, x, y, e, l, v, i, j, g, z, k⟩ := D
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  have m := (e.shape.le _ j.le).lt_of_ne k
  obtain ⟨_, M⟩ := U.minimal.local_lower hreg U.base e l v j (U.limit.1.trans g) m u
  exact M.1.ne (U.quiet_at hreg N le_rfl _ _ _ M.2 rfl 1
    (by decide) (U.limit.1.trans g).le)

theorem WideCopy.bounded_quiet (P : WideCopy (o) q d b t δ a F f)
    (U : QuietBoundary q d t δ) (m : r ∈ F) (k : r ≤ t) : f r ≤ t := by
  rcases lt_or_ge r q with h | h
  · exact (P.copy.fix _ m (h.trans U.limit.1)).le.trans k
  exact U.base.top.2 (U.base.restart.map_reach P.copy P.old
    (P.copy.fix _ P.old U.limit.1) m h k)

theorem WideCopy.last_quiet (P : WideCopy (o) q d b t δ a F f)
    (U : QuietBoundary q d t δ) (l : d ≤ b) (u : b ≤ t) (L : PrefixLevel d b)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (low : ∀ i < n, y i < d) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have W := P.copy.keep _ _ _ e m
  have J (z) (p : z ∈ F) (h : z < d) : f z = restoreThrough b f z :=
    (P.copy.fix _ p h).trans (show restoreThrough b f z = z from if_pos (h.le.trans l)).symm
  have V (z) (h : b < z) : f z = restoreThrough b f z :=
    (show restoreThrough b f z = f z from if_neg h.not_ge).symm
  have G (t : f (x n) = restoreThrough b f (x n)) :
      E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
    refine W.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl | j
    exacts [t, J _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (low _ j)), V _ k,
      J _ (m _ j.le).2 (low _ j)]
  rcases lt_or_ge (x n) d with r | r
  · exact G (J _ (m _ le_rfl).1 r)
  rcases lt_or_ge b (x n) with x' | x'
  · exact G (V _ x')
  have H := P.raised.trans_lt (P.copy.mono _ P.cut _ (m _ le_rfl).2 k)
  have A : At n x y (x n) (f (y n)) := by
    rcases le_or_gt (y n) t with y' | y'
    · have R := (U.limit.reach hreg U.lt.le).2.lower
        (l.trans H.le) (WideCopy.bounded_quiet hreg P U (m _ le_rfl).2 y')
      rcases Nat.eq_zero_or_pos n with rfl | p
      · have A : Reach (x 0) (y 0) :=
          e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
        have t := r.eq_or_lt.resolve_right fun l => k.not_ge (L.blocks (A.param l) x')
        refine E.congr R ?_ ?_ <;> intro i j <;> interval_cases i <;> simp [t]
      have D := (U.limit.reach hreg U.lt.le).2.lower (l.trans k.le) y'
      have J' := carried e D p r low (f := restoreThrough b f)
        (r.trans_eq (show restoreThrough b f (x n) = x n from if_pos x').symm)
        ((image_shape e.shape (restore_order P.copy.mono P.cut P.raised) m).le _ le_rfl)
        (show Reach d (restoreThrough b f (y n)) from by rw [← V _ k]; exact R)
      refine J'.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl | j
      · simp [resetAt, restoreThrough, x', r.not_gt]
      · simp [resetAt, j.ne, (e.shape.le _ j.le).trans_lt (low _ j)]
      · simp [resetAt, restoreThrough, k.not_ge, (l.trans k.le).not_gt]
      simp [resetAt, j.ne, low _ j]
    obtain ⟨A, J', Z⟩ := P.out
    have T := J'.2 _ _ _ e (P.src _ (m _ le_rfl).2) (U.limit.1.trans_le r) (x'.trans u) y'
    have Q : PosCopy a q F f := ⟨P.copy.mono,
      fun _ i h => P.copy.fix _ i (h.trans U.limit.1), P.copy.bound, P.copy.keep⟩
    exact T.2.2 _ _ _ Z m Q P.old (P.copy.fix _ P.old U.limit.1) (x'.trans H.le)
  refine E.congr A ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl | j
  · simp [restoreThrough, x']
  · simp [restoreThrough, j.ne, ((e.shape.le _ j.le).trans (low _ j).le).trans l]
  · simp [restoreThrough, k.not_ge]
  simp [restoreThrough, j.ne, (low _ j).le.trans l]

theorem WideCopy.exceptional_quiet (P : WideCopy (o) q d b t δ a F f)
    (fixed : f d = d)
    (U : QuietObstruction q d t δ) (low' : d < b) (still : ¬AnyMotion (o) d b)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (j : i < n) (g : d ≤ y i) (u : y i ≤ t)
    (N : ¬Marked (Response n x y E E) (y n) d d) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have v := P.src _ (m _ le_rfl).2
  have R := (U.limit.reach hreg U.lt.le).2
  have nz := (botElem_le hreg _).trans_lt U.limit.1
  have I := U.limit.rigid hreg U.lt U.base.bound
  have Z (s) (l : s < n) (g : d ≤ y s) (z : y s ≤ t) :=
    row_system hreg e l nz (R.lower (U.limit.floor e v l g z) ((e.shape.le _ l.le).trans z))
  obtain ⟨w, A⟩ := ((Z _ j g u).dichotomy hreg I).resolve_left N
  have b' : b < y i := (w.le_of_lt k).lt_of_ne fun h => still ⟨_, h.symm ▸ A⟩
  have Y := le_of_not_gt (w.2 (u.lt_of_ne fun p => U.no_top hreg (p ▸ A)))
  have low : x 0 ≤ d := by
    by_contra! h
    exact N ⟨{d}, by simpa using low'.trans k, fun _ _ G H =>
      (G.fix _ (H (Finset.mem_singleton_self _)) h).ge⟩
  have M := A.map P.copy P.base P.start (m _ j.le).2 (m _ le_rfl).2
  rw [P.copy.fix _ P.base nz, fixed] at M
  have O := restore_order P.copy.mono P.cut P.raised
  have s := image_shape e.shape O m
  have W (r) (h : b < r) : restoreThrough b f r = f r := if_neg h.not_ge
  have V : Motion (o) ((restoreThrough b f ∘ y) n) d ((restoreThrough b f ∘ y) i) := by
    simpa only [Function.comp_apply, W _ k, W _ b'] using M
  have D : d ≤ restoreThrough b f (x i) := by
    rcases le_or_gt (x i) b with z | z
    · exact (U.limit.floor e v j g u).trans_eq
        (show restoreThrough b f (x i) = x i from if_pos z).symm
    rw [W _ z]
    exact low'.le.trans (P.raised.trans (P.copy.mono _ P.cut _ (m _ j.le).1 z).le)
  refine U.universal hreg s V
    ((W _ k).le.trans (WideCopy.bounded_quiet hreg P U.toQuietBoundary (m _ le_rfl).2 Y)) j D
    ((show restoreThrough b f (x 0) = x 0 from if_pos (low.trans low'.le)).le.trans low) ?_
  intro r l v'
  have p := lt_of_not_ge fun t => w.2 (e.shape.right _ _ (t.lt_of_ne v'.symm) l.le)
    (e.shape.right _ _ l le_rfl)
  have h : y r < d := lt_of_not_ge fun h =>
    N ((Z _ l h ((e.shape.right _ _ l le_rfl).le.trans Y)).interior hreg I
      (e.shape.right _ _ p j.le) (e.shape.right _ _ j le_rfl))
  have J' := U.limit.prior e v j g u p h
  exact ⟨congrArg _ J', (show restoreThrough b f (y r) = y r from if_pos
    (h.le.trans low'.le)).trans_lt h⟩

theorem WideCopy.untouched_quiet (P : WideCopy (o) q d b t δ a F f)
    (U : QuietBoundary q d t δ) (l : d ≤ b) (u : b ≤ t) (L : PrefixLevel d b)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (N : ∀ i < n, d ≤ x i → b < x i) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have v := P.src _ (m _ le_rfl).2
  by_cases C' : d ≤ x n ∧ x n ≤ b
  · refine WideCopy.last_quiet hreg P U l u L e m k ?_
    rcases le_or_gt (y n) t with Y | Y
    · intro i j
      exact lt_of_not_ge fun g => (N _ j (U.limit.floor e v j g
        ((e.shape.right _ _ j le_rfl).le.trans Y))).not_ge
        ((e.shape.left _ _ j le_rfl).le.trans C'.2)
    obtain ⟨A, J, _⟩ := P.out
    have O := J.2 _ _ _ e v (U.limit.1.trans_le C'.1) (C'.2.trans u) Y
    exact fun _ j => (O.2.1 _ j).trans U.limit.1
  have J (z) (p : z ∈ F) (h : z ≤ b → z < d) : f z = restoreThrough b f z := by
    by_cases g : z ≤ b
    · exact (P.copy.fix _ p (h g)).trans (show restoreThrough b f z = z from if_pos g).symm
    exact (show restoreThrough b f z = f z from if_neg g).symm
  refine (P.copy.keep _ _ _ e m).congr ?_ ?_
  · intro i j
    refine J _ (m _ j).1 ?_
    intro h
    rcases j.eq_or_lt with rfl | j
    exacts [lt_of_not_ge fun t => C' ⟨t, h⟩, lt_of_not_ge fun t => h.not_gt (N _ j t)]
  intro i j
  refine J _ (m _ j).2 ?_
  intro h
  have j' := j.lt_of_ne fun r => k.not_ge (r ▸ h)
  exact lt_of_not_ge fun t =>
    ((e.shape.le _ j).trans h).not_gt (N _ j' (U.limit.floor e v j' t (h.trans u)))

theorem WideCopy.marked_quiet (P : WideCopy (o) q d b t δ a F f)
    (U : QuietBoundary q d t δ) (B : ProperCut (o) d b t δ)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (j : i < n) (g : d ≤ x i) (h : x i ≤ b)
    (M : Marked (Response n x y E E) (y n) d d)
    (I : ∀ m X Y, E m X Y → X 0 = f d → Y 0 = f d →
      b < X m → X m < a → Y m < a → FixThrough b m X Y) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  have v := P.src _ (m _ le_rfl).2
  have Y := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans g) (h.trans B.high)
  have T := (B.hold _ _ _ e k v _ j g h M).2
  have X := g.trans_lt (e.shape.left _ _ j le_rfl)
  have A : b < x n := lt_of_not_ge fun l => k.not_ge (B.level.blocks (T.age e X) l)
  have D (s) (l : s < n) (k' : x s ≤ b) : x s = y s := by
    rcases lt_or_ge (x s) d with p | p
    · have r : s < i := by
        by_contra! r
        rcases r.eq_or_lt with rfl | r
        exacts [p.not_ge g, p.not_ge (g.trans (e.shape.left _ _ r l.le).le)]
      have z := (e.shape.right _ _ r j.le).le.trans Y
      exact U.limit.prior e v j (g.trans (e.shape.le _ j.le)) Y r
        (lt_of_not_ge fun m => p.not_ge (U.limit.floor e v l m z))
    exact (B.hold _ _ _ e k v _ l p k' M).1
  have L0 : x 0 ≤ b := (Nat.zero_le i).eq_or_lt.elim
    (fun t => (congrArg x t).le.trans h)
    (fun t => (e.shape.left _ _ t j.le).le.trans h)
  refine mapped_suffix hreg P.copy e m T P.start P.cut B.low.le P.raised A L0 D ?_
  intro r X Y W x' y' X' Y'
  exact I _ _ _ W x' y' ((P.raised.trans_lt
    (P.copy.mono _ P.cut _ (m _ le_rfl).1 A)).trans_eq X'.symm)
    (X'.trans_lt (P.copy.bound _ (m _ le_rfl).1))
    (Y'.trans_lt (P.copy.bound _ (m _ le_rfl).2))

theorem WideCopy.keep_quiet (P : WideCopy (o) q d b t δ a F f)
    (U : QuietObstruction q d t δ) (B : ProperCut (o) d b t δ)
    (I : ∀ m X Y, E m X Y → X 0 = f d → Y 0 = f d →
      b < X m → X m < a → Y m < a → FixThrough b m X Y)
    (N : f d = d ∨ ∀ r, b < r → r ≤ t → ¬AnyMotion (o) d r) :
    PosCopy a b F (restoreThrough b f) := by
  have h := P.raised.trans_lt (P.copy.bound _ P.cut)
  refine ⟨restore_order P.copy.mono P.cut P.raised, fun _ _ l => if_pos l.le, ?_, ?_⟩
  · intro z m
    rcases le_or_gt z b with l | l
    · exact (show restoreThrough b f z = z from if_pos l).trans_lt (l.trans_lt h)
    exact (show restoreThrough b f z = f z from if_neg l.not_ge).trans_lt
      (P.copy.bound _ m)
  intro n x y e m
  rcases le_or_gt (y n) b with l | l
  · have Y (i) (j : i ≤ n) : y i ≤ b := j.eq_or_lt.elim
      (fun k => (congrArg y k).le.trans l) (fun k => (e.shape.right _ _ k le_rfl).le.trans l)
    exact e.congr (fun _ j => (show restoreThrough b f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough b f _ = _ from if_pos (Y _ j)).symm)
  by_cases J : ∃ i < n, d ≤ x i ∧ x i ≤ b
  · obtain ⟨i, j, g, z⟩ := J
    by_cases M : Marked (Response n x y E E) (y n) d d
    · exact WideCopy.marked_quiet hreg P U.toQuietBoundary B e m l j g z M I
    have Y := U.base.proper _ _ _ e (P.src _ (m _ le_rfl).2) _ j (U.limit.1.le.trans g)
      (z.trans B.high)
    rcases N with r | r
    · exact WideCopy.exceptional_quiet hreg P r U B.low B.still e m l j (g.trans (e.shape.le _ j.le)) Y M
    have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower g (z.trans B.high))
    obtain ⟨w, V⟩ := (W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_left M
    have b' := (w.le_of_lt l).lt_of_ne fun h => B.still ⟨_, h.symm ▸ V⟩
    exact (r _ b' Y ⟨_, V⟩).elim
  push Not at J
  exact WideCopy.untouched_quiet hreg P U.toQuietBoundary B.low.le B.high B.level e m l J

theorem ProperCut.strict_quiet (B : ProperCut (o) d b t δ) (U : QuietObstruction q d t δ) :
    b < t := by
  have D := U.moving
  unfold FixedBetween at D
  push Not at D
  obtain ⟨n, x, y, e, l, v, i, j, g, z, k⟩ := D
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  have m := (e.shape.le _ j.le).lt_of_ne k
  obtain ⟨s, _⟩ := U.minimal.local_lower hreg U.base e l v j (U.limit.1.trans g) m u
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower g.le z)
  have w := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s
    (l.trans_le (e.shape.le _ le_rfl))
  exact (lt_of_not_ge fun r => k (B.hold _ _ _ e (B.high.trans_lt
    (l.trans_le (e.shape.le _ le_rfl))) v _ j g.le r w).1).trans (m.trans s)

theorem ProperCut.extend_quiet (B : ProperCut (o) d b t δ) (U : QuietBoundary q d t δ)
    (h : b < r) (k : r ≤ t) (N : ¬AnyMotion (o) d r)
    (L : ∀ z, b ≤ z → z ≤ r → PrefixLevel d z) :
    ProperCut (o) d r t δ := by
  refine ⟨B.low.trans h, k, L _ h.le le_rfl, N, ?_⟩
  intro n x y e p v i j g z M
  rcases le_or_gt (x i) b with l | l
  · exact B.hold _ _ _ e (h.trans p) v _ j g l M
  have T := U.fix_mark hreg e v j g (z.trans k) M (by
    intro a d' a' R
    have W := L _ (le_max_left b a) (max_le h.le (a'.le.trans z))
    exact (max_lt l a').not_ge (W.blocks (R.param d') (le_max_right _ _)))
  have A := T.proper_age e j (B.low.trans l)
  exact ⟨le_antisymm (e.shape.le _ j.le) ((L _ l.le z).blocks A le_rfl), T⟩

theorem ProperCut.next_quiet (B : ProperCut (o) d b t δ) (U : QuietObstruction q d t δ) :
    ∃ r, b < r ∧ ProperCut (o) d r t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, w⟩ := exists_covBy_of_noMaxOrder b
  have h := le_of_not_gt (w.2 (ProperCut.strict_quiet hreg B U))
  have L := B.level.next w
  have Z (z) (l : b ≤ z) (k : z ≤ p) : PrefixLevel d z := by
    rcases l.eq_or_lt with rfl | l
    exacts [B.level, le_antisymm k (le_of_not_gt (w.2 l)) ▸ L]
  by_cases M : AnyMotion (o) d p
  · obtain ⟨a, V⟩ := M
    obtain ⟨r, s⟩ := exists_covBy_of_noMaxOrder p
    have p' : p < t := by
      have D := U.moving
      unfold FixedBetween at D
      push Not at D
      obtain ⟨n, x, y, e, l, v, i, j, g, z, k⟩ := D
      have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
      have m := (e.shape.le _ j.le).lt_of_ne k
      obtain ⟨s', _⟩ := U.minimal.local_lower hreg U.base e l v j (U.limit.1.trans g) m u
      have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
        ((U.limit.reach hreg U.lt.le).2.lower g.le z)
      have f := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s'
        (l.trans_le (e.shape.le _ le_rfl))
      exact (le_of_not_gt (w.2 (lt_of_not_ge fun r => k (B.hold _ _ _ e (B.high.trans_lt
        (l.trans_le (e.shape.le _ le_rfl))) v _ j g.le r f).1))).trans_lt (m.trans s')
    have r' := le_of_not_gt (s.2 p')
    have N : ¬AnyMotion (o) d r := by
      rintro ⟨a, H⟩
      exact V.1.ne (U.quiet_at hreg H r' _ _ _ (V.trim s).2 rfl 1
        (by decide) U.limit.1.le)
    refine ⟨_, w.lt.trans s.lt, ProperCut.extend_quiet hreg B U.toQuietBoundary
      (w.lt.trans s.lt) r' N ?_⟩
    intro z l k
    rcases k.eq_or_lt with rfl | k
    exacts [L.next s, Z _ l (s.le_of_lt k)]
  exact ⟨_, w.lt, ProperCut.extend_quiet hreg B U.toQuietBoundary w.lt h M Z⟩

theorem ProperCut.promote_quiet (B : ProperCut (o) d b t δ) (U : QuietBoundary q d t δ)
    (I : WideRestore (o) q d b t δ (x n))
    (e : E n x y) (v : y n < δ) (k : b < x n)
    (T : FixThrough d n x y) : FixThrough b n x y := by
  classical
  intro F low
  obtain ⟨A, J⟩ := U.base.out
  obtain ⟨W, L, M⟩ := B.level
  let G := insert (o) (insert q (insert d (insert b (A ∪ (W ∪ F)))))
  have D : d ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G, j]
  have l := k.trans_le (e.shape.le _ le_rfl)
  have h := B.low.trans l
  have g := U.limit.1.trans h
  have Y : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G, Finset.mem_insert, Finset.mem_union] at m
    rcases m with rfl | rfl | rfl | rfl | m | m | m
    exacts [(botElem_le hreg _).trans_lt g, g, h, l, (J.1 _ m).trans_lt g,
      (L _ m).trans_lt l, low _ m]
  obtain ⟨f, H, K⟩ := T G Y
  have Q : PosCopy (x n) d G f :=
    ⟨H.mono, fun _ j u => K _ j u.le, H.bound, H.keep⟩
  have fd := K _ D le_rfl
  have fb := M _ (fun _ i => by simp [G, i]) _ _ _ Q K
  have P : WideCopy (o) q d b t δ (x n) G f :=
    ⟨Q, D, by simp [G], by simp [G], by simp [G], fb, fun _ j => (Y _ j).trans v,
      A, J, fun _ i => by simp [G, i]⟩
  have R := (I _ _ P fd).restrict Z
  refine ⟨restoreThrough b f, ⟨R.mono, ?_, ?_, R.bound, R.keep⟩, fun _ _ h => if_pos h⟩
  · intro z j u
    by_cases h : z ≤ b
    · exact if_pos h
    exact (show restoreThrough b f z = f z from if_neg h).trans (H.fix _ (Z j) u)
  intro i j m
  rcases le_or_gt (y i) b with z | z
  · rw [show restoreThrough b f (y i) = y i from if_pos z]
    have p := H.pin _ j (Z m)
    rcases le_or_gt (y i) d with r | r
    · exact (K _ (Z m) r).symm.trans p
    have j' := j.lt_of_ne fun p => l.not_ge (p ▸ z)
    have X := U.limit.floor e v j' r.le (z.trans B.high)
    have R' := row_system hreg e j' ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower X ((e.shape.le _ j).trans (z.trans B.high)))
    have N := (R'.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right (by
      rintro ⟨w, W⟩
      exact B.still ⟨_, (z.eq_or_lt.resolve_right fun p => w.2 p l) ▸ W⟩)
    exact (B.hold _ _ _ e l v _ j' X ((e.shape.le _ j).trans z) N).1.symm
  exact (show restoreThrough b f (y i) = f (y i) from if_neg z.not_ge).trans (H.pin _ j (Z m))

theorem ProperCut.restore_quiet (B : ProperCut (o) d b t δ) (U : QuietObstruction q d t δ)
    (h : a ≤ δ) : WideRestore (o) q d b t δ a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro F f P fd
    refine WideCopy.keep_quiet hreg P U B ?_ (.inl fd)
    intro n x y e X Y k u v
    rw [fd] at X Y
    have A := through_head e (X.trans Y.symm) X.ge
    exact ProperCut.promote_quiet hreg B U.toQuietBoundary (ih _ u (u.le.trans h)) e (v.trans_le h) k A

theorem ProperCut.mark_cap_quiet (B : ProperCut (o) d b t δ) (U : QuietObstruction q d t δ)
    (cap : ∀ r, b < r → r ≤ t → ¬AnyMotion (o) d r)
    (e : E n x y) (v : y n < δ) (k : b < y n)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ t) :
    Marked (Response n x y E E) (y n) d d := by
  have X := U.limit.floor e v j g h
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower X ((e.shape.le _ j.le).trans h))
  refine (W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right ?_
  rintro ⟨w, N⟩
  exact cap _ ((w.le_of_lt k).lt_of_ne fun h => B.still ⟨_, h.symm ▸ N⟩) h ⟨_, N⟩

theorem ProperCut.fixed_cap_quiet (B : ProperCut (o) d b t δ) (U : QuietObstruction q d t δ)
    (cap : ∀ r, b < r → r ≤ t → ¬AnyMotion (o) d r)
    (e : E n x y) (v : y n < δ) (k : b < y n)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ t) :
    FixThrough d n x y := by
  classical
  have X := U.limit.floor e v j g h
  have M := ProperCut.mark_cap_quiet hreg B U cap e v k j g h
  rcases le_or_gt (x i) b with z | z
  · exact (B.hold _ _ _ e k v _ j X z M).2
  intro F low
  obtain ⟨A, J⟩ := U.base.out
  let G := insert (o) (insert q (insert d (insert b (insert (y i) (A ∪ F)))))
  have D : d ∈ G := by simp [G]
  have H : b ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G, j]
  have o' := U.limit.1.trans (B.low.trans k)
  have W : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G, Finset.mem_insert, Finset.mem_union] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | m | m
    exacts [(botElem_le hreg _).trans_lt o', o', B.low.trans k, k, e.shape.right _ _ j le_rfl,
      (J.1 _ m).trans_lt o', low _ m]
  obtain ⟨f, V, Q, fd⟩ := U.local_respond e v j g h M G W
  rcases fd.eq_or_lt with l | l
  · have I := Q.restrict Z
    refine ⟨f, ⟨I.mono, fun _ i => V.fix _ (Z i), fun _ j h => V.pin _ j (Z h), I.bound, I.keep⟩, ?_⟩
    intro z i u
    rcases u.eq_or_lt with rfl | u
    exacts [l.symm, I.fix _ i u]
  have R : Reach (f d) (f (y i)) := Q.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower g h) (fun _ _ => ⟨D, Y⟩)
  rw [V.pin _ j.le Y] at R
  have g' : b < f d := lt_of_not_ge fun u => z.not_ge (B.level.blocks (R.param l) u)
  have P : WideCopy (o) q d b t δ (x n) G f :=
    ⟨Q, D, by simp [G], by simp [G], H, (g'.trans (Q.mono _ D _ H B.low)).le,
      fun _ j => (W _ j).trans v, A, J, fun _ i => by simp [G, i]⟩
  have I := (WideCopy.keep_quiet hreg P U B
    (fun _ _ _ e X Y _ _ _ => through_head e (X.trans Y.symm) (g'.le.trans_eq X.symm))
    (.inr cap)).restrict Z
  refine ⟨_, ⟨I.mono, ?_, ?_, I.bound, I.keep⟩, fun _ _ u => if_pos (u.trans B.low.le)⟩
  · intro r i u
    by_cases h : r ≤ b
    · exact if_pos h
    exact (show restoreThrough b f r = f r from if_neg h).trans (V.fix _ (Z i) u)
  intro r i m
  by_cases l : y r ≤ b
  · have y' : y r < d := lt_of_not_ge fun t =>
      l.not_gt (g'.trans_le ((t.eq_or_lt.elim (fun g => (congrArg f g).le)
        (fun g => (Q.mono _ D _ (Z m) g).le)).trans_eq (V.pin _ i (Z m)) |>.trans
          (e.shape.le _ i)))
    exact (show restoreThrough b f (y r) = y r from if_pos l).trans
      ((Q.fix _ (Z m) y').symm.trans (V.pin _ i (Z m)))
  exact (show restoreThrough b f (y r) = f (y r) from if_neg l).trans (V.pin _ i (Z m))

theorem ProperCut.later_quiet (B : ProperCut (o) d b t δ) (U : QuietObstruction q d t δ) :
    ∃ r, b < r ∧ r ≤ t ∧ AnyMotion (o) d r := by
  classical
  by_contra! N
  have g := U.limit.1
  obtain ⟨A, J⟩ := U.base.out
  refine U.stuck b ⟨U.lt, B.low.le, ProperCut.strict_quiet hreg B U, B.level, ?_,
    U.base.bound, ⟨(U.limit.reach hreg U.lt.le).2, ?_⟩, ?_, ?_, insert q A, ?_, ?_⟩
  · intro n x y e u v i j a l
    have k := u.trans_le (e.shape.le _ le_rfl)
    have R := U.base.proper _ _ _ e v _ j (g.trans a).le (l.trans B.high)
    have M := ProperCut.mark_cap_quiet hreg B U N e v k j (a.le.trans (e.shape.le _ j.le)) R
    exact (B.hold _ _ _ e k v _ j a.le l M).1
  · intro z r
    exact U.base.top.2 (JointPinsCoreHardWalls.reach_trans
      (Reach.lower U.base.top.1 g.le U.lt.le) r)
  · intro n x y e v i j l
    exact U.base.proper _ _ _ e v _ j (g.le.trans l)
  · intro n x y e v i j l u z
    exact ProperCut.fixed_cap_quiet hreg B U N e v z j l u
  · intro z m
    exact (Finset.mem_insert.mp m).elim (fun u => u.le.trans g.le) (fun v => (J.1 _ v).trans g.le)
  intro n x y e v h z s
  obtain ⟨n', l, V⟩ := J.2 _ _ _ e v (g.trans h) z s
  refine ⟨n', fun _ m => (l _ m).trans g, ?_⟩
  intro F a f Z m K _ _ j
  have Q := Z (Finset.mem_insert_self _ _)
  exact V _ _ _ (fun _ z => Z (Finset.mem_insert_of_mem z)) m
    ⟨K.mono, fun _ m h => K.fix _ m (h.trans g), K.bound, K.keep⟩ Q (K.fix _ Q g) j

theorem QuietObstruction.proper_end (U : QuietObstruction q d t δ) :
    ∃ a, ProperEnd (o) d a t δ := by
  let B := {z | ∀ b, ProperCut (o) d b t δ → b ≤ z}
  obtain ⟨a, G, M⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨t, fun _ h => h.high⟩
  have strict (b) (A : ProperCut (o) d b t δ) : b < a := by
    obtain ⟨p, w, K⟩ := ProperCut.next_quiet hreg A U
    exact w.trans_le (G p K)
  obtain ⟨b, J⟩ := U.first_cut hreg
  refine ⟨a, J.low.trans (strict _ J), ?_, ?_, strict⟩
  · have D := U.moving
    unfold FixedBetween at D
    push Not at D
    obtain ⟨n, x, y, e, l, v, i, j, g, z, k⟩ := D
    have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
    have m := (e.shape.le _ j.le).lt_of_ne k
    obtain ⟨s, _⟩ := U.minimal.local_lower hreg U.base e l v j (U.limit.1.trans g) m u
    have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower g.le z)
    have w := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s
      (l.trans_le (e.shape.le _ le_rfl))
    have A : x i ∈ B := fun b H =>
      (lt_of_not_ge fun r => k (H.hold _ _ _ e (H.high.trans_lt
        (l.trans_le (e.shape.le _ le_rfl))) v _ j g.le r w).1).le
    exact (le_of_not_gt (M _ A)).trans_lt (m.trans s)
  intro z k
  have N : ¬∀ b, ProperCut (o) d b t δ → b ≤ z := fun u => M _ u k
  push Not at N
  obtain ⟨b, A, u⟩ := N
  exact ⟨_, u, strict b A, A⟩

theorem ProperEnd.liftable_quiet (L : ProperEnd (o) d a t δ)
    (U : QuietObstruction q d t δ) : LiftableRoof d a := by
  refine ⟨L.lt, ?_, ?_⟩
  · intro n x y e Y i j g
    have l (s) (w : s < n) := (e.shape.right _ _ w le_rfl).trans_eq Y
    have k := Y.trans_lt (L.bound.trans U.base.bound)
    have V (s) (w : s < n) (h : d ≤ y s) :=
      U.limit.floor e k w h ((l _ w).trans L.bound).le
    have G := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower (V _ j g)
        ((e.shape.le _ j.le).trans ((l _ j).trans L.bound).le))
    obtain ⟨b, f, h, _⟩ := L.below _ (l _ j)
    have M := G.interior hreg (U.limit.rigid hreg U.lt U.base.bound) f
      (h.trans_eq Y.symm)
    intro s m
    rcases m.eq_or_lt with rfl | m
    · rcases (e.shape.le _ le_rfl).eq_or_lt with e' | e'
      · exact e'
      have X := V _ j g
      have T := (L.hold hreg e Y.ge k j X ((e.shape.le _ j.le).trans_lt (l _ j)) M).2
      obtain ⟨r, u, z, A⟩ := L.below _ (e'.trans_eq Y)
      exact ((z.trans_eq Y.symm).not_ge (A.level.blocks
        (T.age e (X.trans_lt (e.shape.left _ _ j le_rfl))) u.le)).elim
    rcases lt_or_ge (y s) d with z | z
    · have s' : s < i := by
        by_contra! v
        rcases v.eq_or_lt with rfl | v
        exacts [z.not_ge g, z.not_ge (g.trans (e.shape.right _ _ v m.le).le)]
      exact U.limit.prior e k j g ((l _ j).trans L.bound).le s' z
    exact (L.hold hreg e Y.ge k m (V _ m z) ((e.shape.le _ m.le).trans_lt (l _ m)) M).1
  intro z g v R
  obtain ⟨b, k, m, A⟩ := L.below _ v
  exact m.not_ge (A.level.blocks (R.param g) k.le)

theorem LiftableRoof.motion_quiet (L : LiftableRoof d a)
    (U : QuietObstruction q d t δ) (v : a ≤ t) (w : a ⋖ p)
    (later : ∀ z < a, ∃ r, z < r ∧ r ≤ t ∧ AnyMotion (o) d r) :
    Motion (o) p d a := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have g := (botElem_le hreg _).trans_lt U.limit.1
  refine ⟨L.lt, unfold_E.mpr ⟨trip_shape g L.lt.le w.lt, ?_⟩⟩
  intro F low
  have l (z) (m : z ∈ F) := w.le_of_lt (low _ m)
  let B := insert d (F.filter (· < a))
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have k : B.max' m < a := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun e => e.trans_lt L.lt) (fun h => (Finset.mem_filter.mp h).2)
  have D : d ∈ B := Finset.mem_insert_self _ _
  have K (z) (s : z ∈ F) (g : z < a) : z ∈ B :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨s, g⟩)
  obtain ⟨r, h, z, c, N⟩ := later _ k
  obtain ⟨u, s⟩ := exists_covBy_of_noMaxOrder r
  have u' := U.room z s
  let C' := insert q (B.filter (· < d))
  have n : C'.Nonempty := Finset.insert_nonempty _ _
  have o' : C'.max' n < d := (Finset.mem_insert.mp (C'.max'_mem n)).elim
    (fun e => e.trans_lt U.limit.1) (fun h => (Finset.mem_filter.mp h).2)
  obtain ⟨b, z', j, _, T⟩ := U.limit.2 _ o'
  let G := insert r B
  have R : r ∈ G := Finset.mem_insert_self _ _
  have M : B ⊆ G := Finset.subset_insert _ _
  obtain ⟨f, H, V⟩ := T.fixed _ _ _ (N.trim s).2 u' 1 (by decide) (j.trans N.1).le z G (by
    intro a m'
    change a < u
    rcases Finset.mem_insert.mp m' with rfl | m'
    exacts [s.lt, ((B.le_max' _ m').trans_lt h).trans s.lt])
  have fr : f r = d := H.pin 1 (by decide) R
  have T' : Reach (f d) (f r) := H.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower N.1.le z) (fun _ _ => ⟨M D, R⟩)
  rw [fr] at T'
  let P := Function.update f a d
  have A : P a = d := Function.update_self ..
  have E' (z) (j : z ∈ B) : P z = f z :=
    Function.update_of_ne ((B.le_max' _ j).trans_lt k).ne _ _
  have Y (z) (j : z ∈ B) : P z < d := (E' _ j).trans_lt
    ((H.mono _ (M j) _ R ((B.le_max' _ j).trans_lt h)).trans_eq fr)
  have J (z) (j : z ∈ B) (k : z < d) : P z = z :=
    (E' _ j).trans (V _ (M j) ((C'.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨j, k⟩))).trans z'.le))
  let W := insert a B
  have sub : F ⊆ W := by
    intro z m'
    rcases (l _ m').eq_or_lt with rfl | u
    exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (K _ m' u)]
  have Q (z) (j : z ∈ W) : z = a ∨ z ∈ B := Finset.mem_insert.mp j
  have O : OrderOn W P := by
    intro z m' r k' zR
    have H' : z < a := zR.trans_le ((Q _ k').elim Eq.le
      (fun v => ((B.le_max' _ v).trans_lt k).le))
    have Z := (Q _ m').resolve_left H'.ne
    rcases Q _ k' with rfl | p
    · exact (Y _ Z).trans_eq A.symm
    rw [E' _ Z, E' _ p]
    exact H.mono _ (M Z) _ (M p) zR
  refine ⟨P, fun _ m _ n => O _ (sub m) _ (sub n),
    fun z _ h => (no_bottom hreg z h).elim, ?_, ?_, ?_⟩
  · intro i j u
    interval_cases i
    exacts [J _ (K _ u (g.trans L.lt)) g, A, (lt_irrefl p (low _ u)).elim]
  · intro z m
    change P z < p
    exact ((Q _ (sub m)).elim (fun h => ((congrArg P h).trans A).le)
      (fun j => (Y _ j).le)).trans_lt (L.lt.trans w.lt)
  intro n x y e m'
  rcases (l _ (m' _ le_rfl).2).eq_or_lt with z | z
  · refine L.keep hreg U.limit v e
      (fun _ j => ⟨sub (m' _ j).1, sub (m' _ j).2⟩) O ?_
      (Finset.mem_insert_of_mem D) A (by rw [E' _ D]; exact T') z
    intro z m h
    exact J _ ((Q _ m).resolve_left (h.trans L.lt).ne) h
  have B' : On B n x y := by
    intro i j
    have V : y i < a := j.eq_or_lt.elim (fun h => (congrArg y h).trans_lt z)
      (fun h => (e.shape.right _ _ h le_rfl).trans z)
    exact ⟨K _ (m' _ j).1 ((e.shape.le _ j).trans_lt V), K _ (m' _ j).2 V⟩
  exact (H.keep _ _ _ e (fun _ j => ⟨M (B' _ j).1, M (B' _ j).2⟩)).congr
    (fun _ j => (E' _ (B' _ j).1).symm) (fun _ j => (E' _ (B' _ j).2).symm)

theorem ProperEnd.motion_quiet (L : ProperEnd (o) d a t δ) (U : QuietObstruction q d t δ)
    (w : a ⋖ p) : Motion (o) p d a := by
  refine LiftableRoof.motion_quiet hreg (ProperEnd.liftable_quiet hreg L U) U L.bound.le w ?_
  intro z k
  obtain ⟨b, g, _, A⟩ := L.below _ k
  obtain ⟨r, j, l, M⟩ := ProperCut.later_quiet hreg A U
  exact ⟨_, g.trans j, l, M⟩

theorem ProperEnd.recurrent_quiet (L : ProperEnd (o) d a t δ) (U : QuietObstruction q d t δ) :
    Recurrent a := by
  classical
  intro F low
  let B := insert d F
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have K : B.max' m < a := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun e => e.trans_lt L.lt) (low _)
  obtain ⟨b, g, k, _⟩ := L.below _ K
  have D := (B.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  refine ⟨b, k, fun _ r => (B.le_max' _ (Finset.mem_insert_of_mem r)).trans_lt g, ?_⟩
  rintro n x y ⟨e, X, Y, _, i, j, u⟩
  have R := (U.limit.reach hreg U.lt.le).2.lower L.lt.le L.bound.le
  have G (s) (r : s < n) : y s < d :=
    lt_of_not_ge fun l => u.ne ((ProperEnd.liftable_quiet hreg L U).proper _ _ _ e Y _ r l _ j.le)
  exact shorten_terminal e (Nat.zero_lt_of_lt j) (Y.symm ▸ R)
    (L.lt.le.trans_eq X.symm) G D.le le_rfl (k.le.trans_eq Y.symm)

theorem ProperEnd.transfer_quiet (L : ProperEnd (o) d a t δ)
    (U : QuietObstruction q d t δ) (R : Age d a c) (v : c < δ) : Reach a c := by
  classical
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => R.le⟩, ?_⟩
  intro F low
  let G := insert d (F.filter (· < a))
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have k : G.max' m < a := (Finset.mem_insert.mp (G.max'_mem m)).elim
    (fun e => e.trans_lt L.lt) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b, g, l, B⟩ := L.below _ k
  have T := through_head (e := R) (b := d) rfl le_rfl
  obtain ⟨f, H, Z⟩ := ProperCut.promote_quiet hreg B U.toQuietBoundary
    (ProperCut.restore_quiet hreg B U (R.le.trans v.le)) R v l T F low
  refine ⟨f, H.mono, ?_, ?_, H.bound, H.keep⟩
  · intro z m h
    exact Z _ m ((G.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m, h⟩))).trans g.le)
  intro i j z
  exact (lt_irrefl c (low _ z)).elim

theorem ProperEnd.band_quiet (L : ProperEnd (o) d a t δ) (U : QuietObstruction q d t δ) :
    ∃ p c, ProperBand (o) d a p c t δ ∧ Motion (o) p d a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, w⟩ := exists_covBy_of_noMaxOrder a
  have R := (next_iff w).mpr (ProperEnd.recurrent_quiet hreg L U)
  have A := Reach.lower U.base.top.1 (U.limit.1.trans L.lt).le L.bound.le
  obtain ⟨c, H⟩ := (JointPinsCoreHardWalls.not_core_iff_exists_lh a).mp
    (fun Z => U.base.bound.not_ge (U.base.top.2 (JointPinsCoreHardWalls.reach_trans A
      (Z _ (L.bound.trans U.base.bound)))))
  have g := H.2 R
  have K : c ≤ t := U.base.top.2 (JointPinsCoreHardWalls.reach_trans A H.1)
  refine ⟨p, c, ⟨L, w, g, K, H, ?_⟩, ProperEnd.motion_quiet hreg L U w⟩
  obtain ⟨z, v⟩ := exists_covBy_of_noMaxOrder c
  have h := U.room K v
  refine (prefix_level_iff ((L.lt.trans w.lt).trans_le g) v).mpr ?_
  intro A'
  exact v.lt.not_ge (H.2 (ProperEnd.transfer_quiet hreg L U (E.comp (H.1.param L.lt) A') h))

theorem QuietObstruction.proper_band (U : QuietObstruction q d t δ) :
    ∃ a p c, ProperBand (o) d a p c t δ ∧ Motion (o) p d a := by
  obtain ⟨a, L⟩ := U.proper_end hreg
  obtain ⟨p, c, B, M⟩ := ProperEnd.band_quiet hreg L U
  exact ⟨a, p, c, B, M⟩

/-! ## Section 3: Least stuck limit `M*` and exact below-`M*` dichotomy -/

/-- A stuck limit at the least obstruction bound `δ₀`: a `RegionLimit` `M` that cannot
restart and traps every earlier `RestartObstruction` strictly below `M`. -/
structure StuckLimit (q₀ M t₀ δ₀ : Ω) : Prop where
  limit : RegionLimit q₀ M t₀ δ₀
  stuck : ∀ r, ¬RestartRegion M r t₀ δ₀
  trap : ∀ b d', q₀ ≤ b → b < M → RestartObstruction b d' t₀ δ₀ → d' < M

/-- The exact dichotomy for a point `z ∈ [q₀, M*)` with `Reach z t₀`: either `z` restarts
within `[q₀, M*)`, or `z` is a `RestartObstruction` whose entire `c = t₀` `ProperBand` +
`RestartRegion` + `RestartChild` block fits strictly below `M*`. -/
def BelowStuckLimitDichotomy (q₀ M t₀ δ₀ : Ω) : Prop :=
  ∀ z, q₀ ≤ z → z < M → Reach z t₀ →
    (∃ r w, RestartRegion z r t₀ δ₀ ∧ r < w ∧ w < M ∧ LevelNet z w δ₀ ∧ Region w t₀ δ₀) ∨
    (∃ b a p w, q₀ ≤ b ∧ b < z ∧ RestartObstruction b z t₀ δ₀ ∧
      ProperBand (o) z a p t₀ t₀ δ₀ ∧ RestartRegion a p t₀ δ₀ ∧
      RestartChild a p w t₀ t₀ δ₀ ∧ Region w t₀ δ₀ ∧ w < M)

/-- Helper: given a `Region b t₀ δ₀` with `q₀ ≤ b < M` and a `z` with `b ≤ z < M`,
`Reach z t₀`, and no `Region b' t₀ δ₀` in `(b, z)`, if `z` cannot restart then
`z` is the `RestartObstruction` of `b` with its full `c = t₀` block below `M`. -/
private theorem stuck_step_from_region {q₀ M t₀ δ₀ : Ω}
    (minδ : ∀ δ < δ₀, ∀ q d t, ¬RestartObstruction q d t δ)
    (K : MinimalMixed t₀ δ₀)
    (e : E n x y) (h : t₀ < x n) (v : y n < δ₀) (j : i < n)
    (l : x i < y i) (u : y i ≤ t₀)
    (SM : StuckLimit q₀ M t₀ δ₀) (M_lt : M < x i)
    {b z : Ω} (qb : q₀ ≤ b) (Rb : Region b t₀ δ₀)
    (bz : b ≤ z) (zM : z < M) (Rz : Reach z t₀)
    (noReg : ∀ b', b < b' → b' < z → ¬Region b' t₀ δ₀)
    (z_stuck : ∀ r, ¬RestartRegion z r t₀ δ₀) :
    ∃ a p w, b < z ∧ RestartObstruction b z t₀ δ₀ ∧
      ProperBand (o) z a p t₀ t₀ δ₀ ∧ RestartRegion a p t₀ δ₀ ∧
      RestartChild a p w t₀ t₀ δ₀ ∧ Region w t₀ δ₀ ∧ w < M := by
  have b_lt : b < x i := (bz.trans_lt zM).trans M_lt
  obtain ⟨d', U', d'_lt⟩ := K.obstruction hreg Rb e h v j b_lt l u
  obtain ⟨a, p, w, _, B, R, N, Rw, _, _, d'a, pb, _, _⟩ :=
    least_obstruction_bound_advance_witness hreg minδ U' e h v j d'_lt l u
  have d'M : d' < M := SM.trap b d' qb (bz.trans_lt zM) U'
  have M_reach : Reach M t₀ := (SM.limit.reach hreg (M_lt.trans (l.trans_le u)).le).2
  have aM : a < M := by
    by_contra! Ma
    rcases Ma.eq_or_lt with rfl | Ma
    · exact SM.stuck p R
    obtain ⟨b', Mb', b'a, C'⟩ := B.first.below _ Ma
    exact b'a.not_ge (C'.level.blocks ((M_reach.lower Ma.le B.first.bound.le).param d'M) Mb'.le)
  have wM : w < M := by
    by_contra! Mw
    rcases Mw.eq_or_lt with rfl | Mw
    · exact SM.stuck _ Rw.restart
    exact N.net.clear hreg aM Mw (M_reach.lower Mw.le N.high.le)
  have zd' : z = d' := by
    rcases lt_trichotomy z d' with hlt | heq | hgt
    · obtain ⟨r, _, Rz', _, _, _, _⟩ := U'.next z bz hlt Rz
      exact (z_stuck r Rz').elim
    · exact heq
    · rcases lt_trichotomy z a with za | rfl | az
      · obtain ⟨b', zb', b'a, C'⟩ := B.first.below _ za
        exact (b'a.not_ge (C'.level.blocks ((Rz.lower za.le B.first.bound.le).param hgt) zb'.le)).elim
      · exact (z_stuck p R).elim
      · rcases lt_trichotomy z w with zw | rfl | wz
        · exact (N.net.clear hreg az zw (Rz.lower zw.le N.high.le)).elim
        · exact (z_stuck _ Rw.restart).elim
        · exact (noReg w (U'.limit.1.trans (d'a.trans (B.step.lt.trans pb))) wz Rw).elim
  subst zd'
  exact ⟨a, p, w, U'.limit.1, U', B, R, N, Rw, wM⟩

/-- Passing from any `StuckLimit q₀ M t₀ δ₀` to the **least** `M* ≤ M` with
`StuckLimit q₀ M* t₀ δ₀` yields the exact dichotomy on `[q₀, M*)`. -/
theorem least_stuck_limit_dichotomy {q₀ M t₀ δ₀ : Ω}
    (minδ : ∀ δ < δ₀, ∀ q d t, ¬RestartObstruction q d t δ)
    (K : MinimalMixed t₀ δ₀) (T₀ : Region q₀ t₀ δ₀)
    (e : E n x y) (h : t₀ < x n) (v : y n < δ₀) (j : i < n)
    (l : x i < y i) (u : y i ≤ t₀)
    (SM : StuckLimit q₀ M t₀ δ₀) (M_lt : M < x i) :
    ∃ M', M' ≤ M ∧ StuckLimit q₀ M' t₀ δ₀ ∧
      BelowStuckLimitDichotomy hreg q₀ M' t₀ δ₀ := by
  classical
  let S_set : Set Ω := {m | StuckLimit q₀ m t₀ δ₀}
  obtain ⟨M', SM', hmin⟩ := (@wellFounded_lt Ω _ _).has_min S_set ⟨M, SM⟩
  have M'_le : M' ≤ M := le_of_not_gt (hmin M SM)
  have M'_lt : M' < x i := M'_le.trans_lt M_lt
  have M'_reach : Reach M' t₀ := (SM'.limit.reach hreg (M'_lt.trans (l.trans_le u)).le).2
  refine ⟨M', M'_le, SM', ?_⟩
  intro z qz zM' Rz
  by_cases hR : ∃ r, RestartRegion z r t₀ δ₀
  · obtain ⟨r, Rz'⟩ := hR
    obtain ⟨w, N, Rw, _⟩ := K.local_restart hreg Rz' e h v j (zM'.trans M'_lt) l u
    have wM' : w < M' := by
      by_contra! Mw
      rcases Mw.eq_or_lt with rfl | Mw
      · exact SM'.stuck _ Rw.restart
      exact N.net.clear hreg zM' Mw (M'_reach.lower Mw.le N.high.le)
    exact Or.inl ⟨r, w, Rz', N.past, wM', N.net, Rw⟩
  · push Not at hR
    have qz_lt : q₀ < z := qz.lt_of_ne (fun eq => hR _ (eq ▸ T₀.restart))
    let U_set : Set Ω := {s | ∀ b, q₀ ≤ b → b < z → Region b t₀ δ₀ → b ≤ s}
    obtain ⟨s, hs, hsmin⟩ := (@wellFounded_lt Ω _ _).has_min U_set ⟨z, fun _ _ bz _ => bz.le⟩
    have sz : s ≤ z := le_of_not_gt (hsmin z (fun _ _ bz _ => bz.le))
    have q0_le_s : q₀ ≤ s := hs q₀ le_rfl qz_lt T₀
    by_cases hsR : Region s t₀ δ₀
    · have noReg : ∀ b', s < b' → b' < z → ¬Region b' t₀ δ₀ :=
        fun b' sb' b'z Rb' => sb'.not_ge (hs b' (q0_le_s.trans sb'.le) b'z Rb')
      obtain ⟨a, p, w, sz', U', B, R, N, Rw, wM'⟩ :=
        stuck_step_from_region hreg minδ K e h v j l u SM' M'_lt q0_le_s hsR sz zM' Rz noReg hR
      exact Or.inr ⟨s, a, p, w, q0_le_s, sz', U', B, R, N, Rw, wM'⟩
    · have qs_lt : q₀ < s := q0_le_s.lt_of_ne (fun eq => hsR (eq ▸ T₀))
      have Ls : RegionLimit q₀ s t₀ δ₀ := by
        refine ⟨qs_lt, ?_⟩
        intro b' b's
        have hnot : ¬ ∀ b, q₀ ≤ b → b < z → Region b t₀ δ₀ → b ≤ b' := fun H => hsmin b' H b's
        push Not at hnot
        obtain ⟨b, qb, bz, Rb, b'b⟩ := hnot
        exact ⟨b, b'b, (hs b qb bz Rb).lt_of_ne (fun eq => hsR (eq ▸ Rb)), qb, Rb⟩
      have sM' : s < M' := sz.trans_lt zM'
      have s_not_stuckLimit : ¬StuckLimit q₀ s t₀ δ₀ := fun H => hmin s H sM'
      have s_reach : Reach s t₀ := (Ls.reach hreg ((sM'.trans M'_lt).trans (l.trans_le u)).le).2
      by_cases hsRest : ∃ r, RestartRegion s r t₀ δ₀
      · obtain ⟨r, Rs⟩ := hsRest
        obtain ⟨w, N, Rw, _⟩ := K.local_restart hreg Rs e h v j (sM'.trans M'_lt) l u
        rcases sz.eq_or_lt with rfl | sz_lt
        · exact (hR r Rs).elim
        · rcases lt_trichotomy z w with zw | rfl | wz
          · exact (N.net.clear hreg sz_lt zw (Rz.lower zw.le N.high.le)).elim
          · exact (hR _ Rw.restart).elim
          · exact (N.low.not_ge (hs w (q0_le_s.trans N.low.le) wz Rw)).elim
      · push Not at hsRest
        have hfail : ¬ ∀ b d', q₀ ≤ b → b < s → RestartObstruction b d' t₀ δ₀ → d' < s :=
          fun H => s_not_stuckLimit ⟨Ls, hsRest, H⟩
        push Not at hfail
        obtain ⟨b, d', qb, bs, U', sd'⟩ := hfail
        have d'_le_s : d' ≤ s := by
          by_contra! sd'_lt
          obtain ⟨r, _, Rs, _, _, _, _⟩ := U'.next s bs.le sd'_lt s_reach
          exact hsRest r Rs
        have d'_eq_s : d' = s := le_antisymm d'_le_s sd'
        subst d'_eq_s
        obtain ⟨a, p, w, _, B, R, N, Rw, _, _, sa, pw, _, _⟩ :=
          least_obstruction_bound_advance_witness hreg minδ U' e h v j (sM'.trans M'_lt) l u
        have aM' : a < M' := by
          by_contra! Ma
          rcases Ma.eq_or_lt with rfl | Ma
          · exact SM'.stuck p R
          obtain ⟨b', Mb', b'a, C'⟩ := B.first.below _ Ma
          exact b'a.not_ge (C'.level.blocks ((M'_reach.lower Ma.le B.first.bound.le).param sM') Mb'.le)
        have wM' : w < M' := by
          by_contra! Mw
          rcases Mw.eq_or_lt with rfl | Mw
          · exact SM'.stuck _ Rw.restart
          exact N.net.clear hreg aM' Mw (M'_reach.lower Mw.le N.high.le)
        rcases sz.eq_or_lt with rfl | sz_lt
        · exact Or.inr ⟨b, a, p, w, qb, bs, U', B, R, N, Rw, wM'⟩
        · rcases lt_trichotomy z a with za | rfl | az
          · obtain ⟨b', zb', b'a, C'⟩ := B.first.below _ za
            exact (b'a.not_ge (C'.level.blocks ((Rz.lower za.le B.first.bound.le).param sz_lt) zb'.le)).elim
          · exact (hR p R).elim
          · rcases lt_trichotomy z w with zw | rfl | wz
            · exact (N.net.clear hreg az zw (Rz.lower zw.le N.high.le)).elim
            · exact (hR _ Rw.restart).elim
            · exact ((sa.trans (B.step.lt.trans pw)).not_ge (hs w (q0_le_s.trans (sa.trans (B.step.lt.trans pw)).le) wz Rw)).elim

/-- Obstructions are cofinal below any `StuckLimit` satisfying `BelowStuckLimitDichotomy`. -/
theorem stuck_limit_obstructions_cofinal {q₀ M t₀ δ₀ : Ω}
    (K : MinimalMixed t₀ δ₀)
    (e : E n x y) (h : t₀ < x n) (v : y n < δ₀) (j : i < n)
    (l : x i < y i) (u : y i ≤ t₀)
    (SM : StuckLimit q₀ M t₀ δ₀) (M_lt : M < x i)
    (dich : BelowStuckLimitDichotomy hreg q₀ M t₀ δ₀)
    (z : Ω) (zM : z < M) :
    ∃ b d', q₀ ≤ b ∧ z < d' ∧ d' < M ∧ RestartObstruction b d' t₀ δ₀ := by
  classical
  have z' : max q₀ z < M := max_lt SM.limit.1 zM
  obtain ⟨b, zb, bM, qb, Rb⟩ := SM.limit.2 (max q₀ z) z'
  by_contra! noObs
  have L_bM : RegionLimit b M t₀ δ₀ := by
    refine ⟨bM, ?_⟩
    intro c cM
    obtain ⟨w, cw, wM, _, Rw⟩ := SM.limit.2 (max b c) (max_lt bM cM)
    exact ⟨w, (le_max_right b c).trans_lt cw, wM, (le_max_left b c).trans cw.le, Rw⟩
  have M_lt_t : M < t₀ := M_lt.trans (l.trans_le u)
  have TB : TowerBoundary b M t₀ δ₀ := by
    refine ⟨Rb, L_bM, M_lt_t, ?_⟩
    intro w bw wM Rw
    rcases dich w (qb.trans bw) wM Rw with ⟨r, w', Rw', rw', w'M, net, Rw''⟩ | ⟨b', _, _, _, qb', _, U', _, _, _, _, _⟩
    · exact ⟨r, w', Rw', rw', w'M.le, net, Rw''⟩
    · exact (noObs b' w qb' ((le_max_right q₀ z).trans_lt (zb.trans_le bw)) wM U').elim
  have moving : ¬FixedBetween M t₀ δ₀ := fun D =>
    l.ne (D _ _ _ e h v i j M_lt (l.le.trans u))
  obtain ⟨s, _⟩ := K.local_lower hreg Rb e h v j (bM.trans M_lt) l u
  have Z := L_bM.no_finite hreg M_lt_t Rb.bound e j M_lt.le l s
    (h.trans_le (e.shape.le _ le_rfl))
  have U_bM : RestartObstruction b M t₀ δ₀ :=
    ⟨TB, K, moving, SM.stuck, fun H => Z (H.down (l.le.trans u))⟩
  exact (SM.trap b M qb bM U_bM).ne rfl

/-- Any `StuckLimit` satisfying `BelowStuckLimitDichotomy` is a `QuietObstruction`. -/
theorem stuck_limit_quietObstruction {q₀ M t₀ δ₀ : Ω}
    (K : MinimalMixed t₀ δ₀) (T₀ : Region q₀ t₀ δ₀)
    (e : E n x y) (h : t₀ < x n) (v : y n < δ₀) (j : i < n)
    (g : q₀ < x i) (l : x i < y i) (u : y i ≤ t₀)
    (SM : StuckLimit q₀ M t₀ δ₀) (M_lt : M < x i)
    (dich : BelowStuckLimitDichotomy hreg q₀ M t₀ δ₀) :
    QuietObstruction q₀ M t₀ δ₀ := by
  have M_lt_t : M < t₀ := M_lt.trans (l.trans_le u)
  have quiet : ∀ n (x y : ℕ → Ω), E n x y → M ≤ y n → y n < δ₀ →
      ∀ i < n, q₀ ≤ x i → x i < M → x i = y i := by
    intro n' x' y' e' hM hv i' ji' qx xM
    refine (e'.shape.le _ ji'.le).eq_or_lt.resolve_right ?_
    intro xlt
    obtain ⟨z, qz, ⟨zx, Rz⟩, zmax⟩ := greatest_start hreg T₀.top.1 qx (xM.trans M_lt_t).le
    have zM : z < M := zx.trans_lt xM
    rcases dich z qz zM Rz with ⟨r, w, Rz', rw, wM, net, Rw⟩ | ⟨b, a, p, w, _, _, U', B', R', N', _, wM⟩
    · have xw : x' i' < w := lt_of_not_ge fun wx =>
        (Rz'.lower.trans_lt rw).not_ge (zmax (show w ∈ {u | u ≤ x' i' ∧ Reach u t₀} from ⟨wx, Rw.top.1⟩))
      rcases zx.eq_or_lt with rfl | zx_lt
      · have yi_le : y' i' ≤ t₀ := Rz'.proper _ _ _ e' hv _ ji' le_rfl (zM.trans M_lt_t).le
        exact (lt_irrefl _ (Rz'.over e' hv ji' xlt yi_le (rw.trans (wM.trans_le hM)))).elim
      · obtain ⟨b', xlb', _, wb', _, D⟩ := net _ xw
        have M_row := descend hreg e' (JointPinsCoreHardWalls.reach_refl _) ji'
          (e'.shape.right _ _ ji' le_rfl) xlt
        exact M_row.1.ne (D _ _ _ M_row.2 (wb'.trans_le (wM.le.trans hM)) hv 1 (by decide) zx_lt xlb')
    · have xa : x' i' < a := lt_of_not_ge fun ax =>
        B'.first.lt.not_ge (zmax (show a ∈ {u | u ≤ x' i' ∧ Reach u t₀} from ⟨ax, R'.top.1⟩))
      have yi_le : y' i' ≤ t₀ := T₀.proper _ _ _ e' hv _ ji' qx (xM.trans M_lt_t).le
      have p_lt_yn : p < y' n' := N'.past.trans (wM.trans_le hM)
      have mk := B'.mark hreg U' e' p_lt_yn hv ji' (zx.trans xlt.le) yi_le
      exact xlt.ne (B'.first.hold hreg e' (B'.step.lt.trans p_lt_yn).le hv ji' zx xa mk).1
  have moving : ¬FixedBetween M t₀ δ₀ := fun D =>
    l.ne (D _ _ _ e h v i j M_lt (l.le.trans u))
  obtain ⟨s, _⟩ := K.local_lower hreg T₀ e h v j g l u
  have Z := SM.limit.no_finite hreg M_lt_t T₀.bound e j M_lt.le l s
    (h.trans_le (e.shape.le _ le_rfl))
  exact ⟨⟨T₀, SM.limit, M_lt_t, quiet⟩, K, moving, SM.stuck, fun H => Z (H.down (l.le.trans u))⟩

/-- Unconditional `QuietObstruction` + `ProperBand` at the least stuck limit `M*` from `S < C`. -/
theorem stuck_limit_properBand_in_gap (gap : S < C) :
    ∃ δ₀ q₀ t₀ M' a p c,
      δ₀ ≤ S ∧
      (∀ δ < δ₀, ∀ q d t, ¬RestartObstruction q d t δ) ∧
      StuckLimit q₀ M' t₀ δ₀ ∧
      BelowStuckLimitDichotomy hreg q₀ M' t₀ δ₀ ∧
      QuietObstruction q₀ M' t₀ δ₀ ∧
      ProperBand (o) M' a p c t₀ δ₀ ∧
      Motion (o) p M' a := by
  obtain ⟨δ₀, q₀, t₀, M, n, x, y, i, hδ₀, minδ, K, T₀, e, h, v, j, g, l, u,
    L, M_lt, M_stuck, trap, _⟩ := unconditional_same_max_tower_in_gap hreg gap
  have SM : StuckLimit q₀ M t₀ δ₀ := ⟨L, M_stuck, fun b d' _ bM U' => trap b d' bM U'⟩
  obtain ⟨M', M'_le, SM', dich⟩ :=
    least_stuck_limit_dichotomy hreg minδ K T₀ e h v j l u SM M_lt
  have Q : QuietObstruction q₀ M' t₀ δ₀ :=
    stuck_limit_quietObstruction hreg K T₀ e h v j g l u SM' (M'_le.trans_lt M_lt) dich
  obtain ⟨a, p, c, B, mot⟩ := Q.proper_band hreg
  exact ⟨δ₀, q₀, t₀, M', a, p, c, hδ₀, minδ, SM', dich, Q, B, mot⟩

/-! ## Section 4: Exact separation, two-point exclusion, and residual motion constraints at `M*` -/

/-- At a `QuietObstruction` satisfying `BelowStuckLimitDichotomy`, any response `f`
(with `PosCopy` on `F ⊇ {o, d, b, s, r}`, `f o = o`, `f r = d`, `q < f d < d`,
`Reach (f d) d`) to an earlier motion `Motion (o) s d b` (`b ⋖ s ≤ r`) and `Age d b r`
forces `f d` into the Case-2 obstruction branch with `f b = a'` and `f s = p'`. -/
theorem stuck_limit_pin_response {q d t δ r b s a : Ω}
    (U : QuietObstruction q d t δ)
    (dich : BelowStuckLimitDichotomy hreg q d t δ)
    {F : Finset Ω} {f : Ω → Ω}
    (H : PosCopy a (o) F f) (fo : f (o) = (o)) (fr : f r = d)
    (O : (o) ∈ F) (D : d ∈ F) (B_mem : b ∈ F) (T_mem : s ∈ F) (Y : r ∈ F)
    (g : q < f d) (j : f d < d) (W : Reach (f d) d)
    (P : Motion (o) s d b) (l : b < r) (z : s ≤ r) (A : Age d b r) :
    ∃ b₀ a' p' w, q ≤ b₀ ∧ b₀ < f d ∧ RestartObstruction b₀ (f d) t δ ∧
      ProperBand (o) (f d) a' p' t t δ ∧ RestartRegion a' p' t δ ∧
      RestartChild a' p' w t t δ ∧ Region w t δ ∧ w < d ∧
      f b = a' ∧ f s = p' := by
  have R := (U.limit.reach hreg U.lt.le).2
  have Z := A.map H D B_mem Y
  rw [fr] at Z
  have V := P.map H O D B_mem T_mem
  rw [fo] at V
  have v' : f b < d := (H.mono _ B_mem _ Y l).trans_eq fr
  have s' : f s ≤ d := z.eq_or_lt.elim (fun m => ((congrArg f m).trans fr).le)
    (fun m => ((H.mono _ T_mem _ Y m).trans_eq fr).le)
  rcases dich (f d) g.le j (JointPinsCoreHardWalls.reach_trans W R) with
    ⟨c', u', J, cu, ud, _, _⟩ | ⟨b₀, a', p', w, qb₀, b₀fd, U', B', R', N', Rw, wd⟩
  · have h' : f b < c' := lt_of_not_ge fun h =>
      lt_irrefl _ (J.over V.2 (s'.trans_lt (U.lt.trans U.base.bound)) (i := 1)
        (by decide) V.1 (v'.trans U.lt).le (h.trans_lt V.hi))
    exact ((cu.trans ud).not_ge (J.start.blocks Z h'.le)).elim
  · have fb_le : f b ≤ a' := le_of_not_gt fun hgt =>
      B'.no_move hreg U' hgt (v'.trans U.lt).le ⟨f s, V⟩
    have fb_ge : a' ≤ f b := le_of_not_gt fun hlt => by
      obtain ⟨b', fbb', b'a', C'⟩ := B'.first.below _ hlt
      have b'd : b' < d := b'a'.trans (B'.step.lt.trans (N'.past.trans wd))
      exact b'd.not_ge (C'.level.blocks Z fbb'.le)
    have fb_eq : f b = a' := le_antisymm fb_le fb_ge
    have cov_fs : a' ⋖ f s := fb_eq ▸ U'.immediate hreg V
    have fs_eq : f s = p' := by
      rcases lt_trichotomy (f s) p' with hlt | heq | hgt
      · exact (B'.step.2 cov_fs.lt hlt).elim
      · exact heq
      · exact (cov_fs.2 B'.step.lt hgt).elim
    exact ⟨b₀, a', p', w, qb₀, b₀fd, U', B', R', N', Rw, wd, fb_eq, fs_eq⟩

/-- **Two-point separation at `M*`**: for any motion `N : Motion (o) u d r` (`r ≤ t`),
there cannot exist two distinct earlier points `b₁ < b₂ < r` both having `AnyMotion (o) d b_i`
and `Age d b_i r`. -/
theorem stuck_limit_two_point_separation {q d t δ u r b₁ b₂ : Ω}
    (U : QuietObstruction q d t δ)
    (dich : BelowStuckLimitDichotomy hreg q d t δ)
    (N : Motion (o) u d r) (k : r ≤ t)
    (M₁ : AnyMotion (o) d b₁) (M₂ : AnyMotion (o) d b₂)
    (h12 : b₁ < b₂) (l₂ : b₂ < r)
    (A₁ : Age d b₁ r) (A₂ : Age d b₂ r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, w⟩ := exists_covBy_of_noMaxOrder d
  obtain ⟨s₁, hs₁⟩ := exists_covBy_of_noMaxOrder b₁
  obtain ⟨s₂, hs₂⟩ := exists_covBy_of_noMaxOrder b₂
  obtain ⟨_, M₁'⟩ := M₁
  obtain ⟨_, M₂'⟩ := M₂
  have P₁ := M₁'.trim hs₁
  have P₂ := M₂'.trim hs₂
  have l₁ : b₁ < r := h12.trans l₂
  have z₁ : s₁ ≤ r := le_of_not_gt (hs₁.2 l₁)
  have z₂ : s₂ ≤ r := le_of_not_gt (hs₂.2 l₂)
  have R := (U.limit.reach hreg U.lt.le).2
  let F : Finset Ω := {o, d, b₁, s₁, b₂, s₂, r}
  obtain ⟨f, H, fo, fr, g, j, W⟩ := motion_response_above hreg
    (U.limit.rigid hreg U.lt U.base.bound) w (R.lower N.1.le k) N U.limit.1 F (by
      intro x m
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [N.lo.trans (N.1.trans N.hi), N.1.trans N.hi, l₁.trans N.hi,
        z₁.trans_lt N.hi, l₂.trans N.hi, z₂.trans_lt N.hi, N.hi])
  obtain ⟨_, a₁, _, _, _, _, _, B₁, _, _, _, _, fb₁, _⟩ :=
    stuck_limit_pin_response hreg U dich H fo fr
      (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
      g j W P₁ l₁ z₁ A₁
  obtain ⟨_, a₂, _, _, _, _, _, B₂, _, _, _, _, fb₂, _⟩ :=
    stuck_limit_pin_response hreg U dich H fo fr
      (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
      g j W P₂ l₂ z₂ A₂
  have a_eq : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · obtain ⟨b', a₁b', b'a₂, C'⟩ := B₂.first.below _ hlt
      exact (B₁.first.upper _ C').not_ge a₁b'.le |>.elim
    · exact heq
    · obtain ⟨b', a₂b', b'a₁, C'⟩ := B₁.first.below _ hgt
      exact (B₂.first.upper _ C').not_ge a₂b'.le |>.elim
  have hlt_f : f b₁ < f b₂ := H.mono _ (by simp [F]) _ (by simp [F]) h12
  exact hlt_f.ne (fb₁.trans (a_eq.trans fb₂.symm))

/-- **Three sharp constraints on any residual counterexample to `ProperBand.no_move` at `M*`**:
for `B : ProperBand (o) d a p c t δ` with `mot : Motion (o) p d a` at a `QuietObstruction`
satisfying `BelowStuckLimitDichotomy`, any hypothetical `N : Motion (o) u d r` with
`a < r ≤ c` must satisfy:
1. `p < r`,
2. no intermediate incoming reach `Reach z r` for `a < z < r`, and
3. no row `e : E n x y` with `p < y n ≤ r` can move any `x i ≤ a` above `a`. -/
theorem stuck_limit_band_motion_constraints {q d a p c t δ u r : Ω}
    (U : QuietObstruction q d t δ)
    (dich : BelowStuckLimitDichotomy hreg q d t δ)
    (B : ProperBand (o) d a p c t δ) (mot : Motion (o) p d a)
    (N : Motion (o) u d r) (ar : a < r) (rc : r ≤ c) :
    p < r ∧
    (∀ z, a < z → z < r → ¬Reach z r) ∧
    (∀ n (x y : ℕ → Ω), E n x y → p < y n → y n ≤ r → ∀ i < n, x i ≤ a → y i ≤ a) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rt : r ≤ t := rc.trans B.high
  have p_le_r : p ≤ r := le_of_not_gt (B.step.2 ar)
  have pr : p < r := p_le_r.lt_of_ne fun eq => by
    subst eq
    have Q := U.quiet_at hreg N rt
    exact mot.1.ne (Q _ _ _ mot.2 rfl 1 (by decide) U.limit.1.le)
  have no_mid : ∀ z, a < z → z < r → ¬Reach z r := by
    intro z az zr Rzr
    obtain ⟨w, hw⟩ := exists_covBy_of_noMaxOrder z
    have dz : d < z := B.first.lt.trans az
    exact stuck_limit_two_point_separation hreg U dich N rt
      ⟨p, mot⟩ ⟨w, pull_reach hreg N Rzr dz hw⟩ az zr
      ((Reach.lower B.top.1 ar.le rc).param B.first.lt) (Rzr.param dz)
  have no_cross : ∀ n (x y : ℕ → Ω), E n x y → p < y n → y n ≤ r →
      ∀ i < n, x i ≤ a → y i ≤ a := by
    intro n' x' y' e' pyn ynr i' ji' xia
    by_contra! ayi
    obtain ⟨p₀, w₀⟩ := exists_covBy_of_noMaxOrder d
    have R := (U.limit.reach hreg U.lt.le).2
    let F : Finset Ω := insert (o) (insert d (insert a (insert p (insert r (rowSupport n' x' y')))))
    have O : (o) ∈ F := by simp [F]
    have D : d ∈ F := by simp [F]
    have A_mem : a ∈ F := by simp [F]
    have P_mem : p ∈ F := by simp [F]
    have Y_mem : r ∈ F := by simp [F]
    have onF : On F n' x' y' := fun k hk =>
      ⟨by simp [F, mem_rowSupport_left hk], by simp [F, mem_rowSupport_right hk]⟩
    obtain ⟨f, H, fo, fr, g, j, W⟩ := motion_response_above hreg
      (U.limit.rigid hreg U.lt U.base.bound) w₀ (R.lower N.1.le rt) N U.limit.1 F (by
        intro z m
        simp only [F, Finset.mem_insert] at m
        rcases m with rfl | rfl | rfl | rfl | rfl | m
        exacts [N.lo.trans (N.1.trans N.hi), N.1.trans N.hi, ar.trans N.hi,
          pr.trans N.hi, N.hi, rowSupport_lt_of_roof_lt e' (ynr.trans_lt N.hi) z m])
    obtain ⟨_, a', p', _, _, _, _, _, R', _, _, _, fa, fp⟩ :=
      stuck_limit_pin_response hreg U dich H fo fr O D A_mem P_mem Y_mem
        g j W mot ar pr.le ((Reach.lower B.top.1 ar.le rc).param B.first.lt)
    have e'' := H.keep _ _ _ e' onF
    have fyn_le_d : f (y' n') ≤ d := ynr.eq_or_lt.elim
      (fun eq => ((congrArg f eq).trans fr).le)
      (fun lt' => ((H.mono _ (onF _ le_rfl).2 _ Y_mem lt').trans_eq fr).le)
    have fyn_lt_δ : f (y' n') < δ := fyn_le_d.trans_lt (U.lt.trans U.base.bound)
    have fp_lt_fyn : p' < f (y' n') := fp ▸ H.mono _ P_mem _ (onF _ le_rfl).2 pyn
    have fa_lt_fyi : a' < f (y' i') := fa ▸ H.mono _ A_mem _ (onF _ ji'.le).2 ayi
    have fyi_le_t : f (y' i') ≤ t :=
      ((H.mono _ (onF _ ji'.le).2 _ (onF _ le_rfl).2 (e'.shape.right _ _ ji' le_rfl)).le.trans
        fyn_le_d).trans U.lt.le
    have fxi_le_a' : f (x' i') ≤ a' := xia.eq_or_lt.elim
      (fun eq => ((congrArg f eq).trans fa).le)
      (fun lt' => ((H.mono _ (onF _ ji'.le).1 _ A_mem lt').trans_eq fa).le)
    exact fxi_le_a'.not_gt (R'.over e'' fyn_lt_δ ji' fa_lt_fyi fyi_le_t fp_lt_fyn)
  exact ⟨pr, no_mid, no_cross⟩

end LogicUnity.CrossRepo.JointPinsClosureStuckLimit

#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.QuietObstruction.proper_end
#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.QuietObstruction.proper_band
#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.least_stuck_limit_dichotomy
#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.stuck_limit_obstructions_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.stuck_limit_quietObstruction
#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.stuck_limit_properBand_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.stuck_limit_pin_response
#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.stuck_limit_two_point_separation
#print axioms LogicUnity.CrossRepo.JointPinsClosureStuckLimit.stuck_limit_band_motion_constraints

import LogicUnity.CrossRepo.JointPinsClosureRegionNet

/-!
# Nested Sub-Region Theorem and Stabilized Infinite Moving-Region Tower

Inside any `Region q t S`, every `LevelNet q u₀ S` with `q < u₀ < t₀ := reachMaxE hreg u₀ ≤ t`
induces a full nested **`Region u₀ t₀ S`** (in ZFC, `OmegaRegular Ω` only):
1. `region_reachMax_prefixLevel` gives `PrefixLevel q t₀`, hence `proper` on `[u₀, t₀]`.
2. Single-point restoration at `u₀` proves `AlignAbove u₀ u₀ t₀ S` and hence `FixThrough u₀`
   on `[u₀, t₀]` (`region_subregion_fixed`).
3. `Region.cross` lifts `Exterior q t S A₀` to `Exterior u₀ t₀ S (insert q A₀)`.

Consequently, any `Region q t S` with `¬ FixedBetween q t S` (and in particular `S_E < C_E`
via `deep_boundary`) yields an infinite strictly increasing sequence `u : ℕ → Ω` of nested
moving sub-regions `Region (u k) (t k) S` with `t k = reachMaxE hreg (u k)` weakly decreasing.
By well-foundedness of `Ω`, the top stabilizes at a single `t* ≤ t`, giving an infinite
strictly increasing chain `u₀ < u₁ < u₂ < ...` all sharing `reachMaxE hreg (u k) = t*` and
`Region (u k) t* S`, whose least upper bound `u_ω` satisfies `u_ω < t*` strictly while
`FixedBetween (u 0) z S` holds for every `z < u_ω` (so any moving pin in `(u 0, t*]` for a
row with `u_ω < x n, y n < S` must satisfy `u_ω ≤ x i < y i ≤ t*`).
-/

namespace LogicUnity.CrossRepo.JointPinsRegionSubregionTower

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsClosure
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsSlideOneMarkAndMotionBridge (reachMaxE reachMaxE_isGreatest)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t u₀ : Ω} {m n i : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- A cut `a` above `q` is good below `c` when it is both a relative prefix level
    and fixes all proper pins in `(q, a]` for rows starting above `a` and ending below `c`. -/
def GoodCut (q c a : Ω) : Prop :=
  PrefixLevel q a ∧ FixedBetween q a c

theorem goodCut_base (q c : Ω) : GoodCut q c q :=
  ⟨PrefixLevel.base q, fun _ _ _ _ _ _ _ _ h l => (h.not_ge l).elim⟩

/-- Adding fixed parameters strictly below `u` to a `Reach u b` yields an `E m` row. -/
theorem reach_with_params {u₀ b : Ω} {m : ℕ} {x : ℕ → Ω} (R : Reach u₀ b)
    (hm : ∀ j k, j < k → k ≤ m → x j < x k)
    (hx : x m = u₀) :
    E m x (fun j => if j < m then x j else b) := by
  have hub : u₀ ≤ b := R.shape.le 0 le_rfl
  refine unfold_E.mpr ⟨⟨hm, ?_, ?_⟩, ?_⟩
  · intro j k jk km
    rw [if_pos (jk.trans_le km)]
    rcases km.eq_or_lt with rfl | km'
    · rw [if_neg (lt_irrefl _)]
      exact (hm j _ jk le_rfl).trans_le (hx.le.trans hub)
    · rw [if_pos km']
      exact hm j k jk km'.le
  · intro j jm
    rcases jm.eq_or_lt with rfl | jm'
    · simp [hx, hub]
    · simp [jm']
  · intro F low
    have hlow : ∀ r ∈ F, r < b := by
      intro r hr
      have := low r hr
      simpa using this
    obtain ⟨h, H⟩ := R.respond F hlow
    refine ⟨h, H.mono, ?_, ?_, ?_, H.keep⟩
    · intro r hr hrx0
      have hru : r < u₀ := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact hx ▸ hrx0
        · exact hrx0.trans ((hm 0 m hpos le_rfl).trans_eq hx)
      exact H.fix r hr hru
    · intro j jm hjF
      rcases jm.eq_or_lt with rfl | jm'
      · exfalso
        have hlt := low _ hjF
        simp at hlt
      · simp only [jm', ↓reduceIte] at hjF ⊢
        exact H.fix _ hjF ((hm j m jm' le_rfl).trans_eq hx)
    · intro r hr
      rw [hx]
      exact H.bound r hr

include hreg in
/-- In any `Region q t c`, a proper pin equal to a `LevelNet` point `d` cannot move below `c`. -/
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

/-- Conversely, a proper target equal to a `LevelNet` point `d` forces its source to equal `d`. -/
theorem region_net_target_held (T : Region q t c) (N : LevelNet q d c)
    (g : q < d) (v : d ≤ t)
    (e : E n x y) (b : y n < c) (j : i < n) (h : y i = d) :
    x i = d := by
  have hle : x i ≤ d := h ▸ e.shape.le _ j.le
  rcases hle.eq_or_lt with heq | hlt
  · exact heq
  · exfalso
    have hqxi : q < x i := T.over e b j (h.symm ▸ g) (h.le.trans v)
    obtain ⟨a, hxa, _, had, hPa, _⟩ := N _ hlt
    have hyia : y i ≤ a := T.pin hPa (had.le.trans v) e b j hqxi hxa
    exact had.not_ge (h ▸ hyia)

include hreg in
theorem region_fixedBetween_of_levelNet (T : Region q t c) (N : LevelNet q d c)
    (g : q < d) (v : d ≤ t) :
    FixedBetween q d c := by
  intro n x y e hx hy i j gx lx
  rcases lx.eq_or_lt with rfl | hlt
  · exact (region_net_held hreg T N g v e hy j rfl).symm
  · obtain ⟨a, xa, _, ad, _, D⟩ := N _ hlt
    exact D _ _ _ e (ad.trans hx) hy _ j gx xa

theorem region_reachMax_le (T : Region q t S) (g : q ≤ d) (v : d ≤ t) :
    reachMaxE hreg d ≤ t := by
  have hd : d < S := v.trans_lt T.bound
  have H := reachMaxE_isGreatest hreg hd
  have Rqd : Reach q d := Reach.lower T.top.1 g v
  exact T.top.2 (E.comp Rqd H.1)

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

theorem region_goodCut_succ (T : Region q t c) (w : a ⋖ b) (vb : b ≤ t)
    (H : GoodCut q c a) : GoodCut q c b := by
  have hPb : PrefixLevel q b := H.1.next w
  refine ⟨hPb, ?_⟩
  intro n x y e hx hy i j gx lx
  rcases lx.eq_or_lt with rfl | hlt
  · exact le_antisymm (e.shape.le _ j.le) (T.pin hPb vb e hy j gx le_rfl)
  · exact H.2 _ _ _ e (w.lt.trans hx) hy _ j gx (w.le_of_lt hlt)

/-- Core single-point restoration: in `Region q t S`, for any `LevelNet q u₀ S` with
    `q < u₀ < t₀ := reachMaxE hreg u₀ ≤ t`, we have `AlignAbove u₀ u₀ t₀ S`. -/
theorem region_subregion_align_above (T : Region q t S) (N : LevelNet q u₀ S)
    (huq : q < u₀) (hut : u₀ ≤ t) (hu0lt : u₀ < reachMaxE hreg u₀) :
    AlignAbove u₀ u₀ (reachMaxE hreg u₀) S := by
  classical
  set t₀ := reachMaxE hreg u₀
  have hMax := reachMaxE_isGreatest hreg (hut.trans_lt T.bound)
  have ht0le : t₀ ≤ t := region_reachMax_le hreg T huq.le hut
  have hFixU : FixedBetween q u₀ S := region_fixedBetween_of_levelNet hreg T N huq hut
  suffices main : ∀ d ≤ S, AlignAbove u₀ u₀ t₀ d from main S le_rfl
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro hdS n x y e hxn hyn i hin hu0yi hyit0 F low
    have hynS : y n < S := hyn.trans_le hdS
    have hxn_lt_yn : x n < y n ∨ x n = y n := (e.shape.le _ le_rfl).lt_or_eq
    have hu0xi : u₀ < x i := by
      rcases lt_or_ge u₀ (x i) with hlt | hle
      · exact hlt
      · exfalso
        have hqxi : q < x i := T.over e hynS hin (huq.trans hu0yi) (hyit0.trans ht0le)
        exact hu0yi.not_ge ((hFixU _ _ _ e hxn hynS _ hin hqxi hle).symm.trans_le hle)
    -- Pick a GoodCut `a` in `(q, u₀)` above all elements of `F` below `u₀`.
    let F₀ : Finset Ω := insert q (F.filter (· < u₀))
    have hF₀ne : F₀.Nonempty := Finset.insert_nonempty _ _
    have hm₀ : F₀.max' hF₀ne < u₀ := (Finset.mem_insert.mp (F₀.max'_mem hF₀ne)).elim
      (fun h => h ▸ huq) (fun h => (Finset.mem_filter.mp h).2)
    obtain ⟨a, hma, hqa, hau0, hPa, hFa⟩ := N _ hm₀
    have hat : a ≤ t := hau0.le.trans hut
    have hAlignA : AlignAbove q a t S := T.align_above hPa hqa hat hFa
    let B : Finset Ω := insert a (insert u₀ (insert (y i) F))
    have hFB : F ⊆ B := fun z hz => by simp [B, hz]
    have haB : a ∈ B := by simp [B]
    have hu0B : u₀ ∈ B := by simp [B]
    have hyiB : y i ∈ B := by simp [B]
    have hBlow : ∀ z ∈ B, z < y n := by
      intro z hz
      simp only [B, Finset.mem_insert] at hz
      have hyiyn : y i < y n := e.shape.right _ _ hin le_rfl
      rcases hz with rfl | rfl | rfl | hz
      · exact hau0.trans (hu0yi.trans hyiyn)
      · exact hu0yi.trans hyiyn
      · exact hyiyn
      · exact low z hz
    obtain ⟨f, H, R⟩ := hAlignA n x y e (hau0.trans hxn) hynS i hin (huq.trans hu0yi)
      (hyit0.trans ht0le) B hBlow
    have hfa : f a = a := R a haB le_rfl
    have hf_lt_u0 : ∀ z ∈ F, z < u₀ → f z = z := by
      intro z hz hzu
      have hza : z ≤ a := (F₀.le_max' z (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hz, hzu⟩))).trans hma
      exact R z (hFB hz) hza
    -- Prove `u₀ ≤ f u₀` and `f u₀ < t₀`.
    have hReachUyi : Reach u₀ (y i) := Reach.lower hMax.1 hu0yi.le hyit0
    have hReachFuXi : Reach (f u₀) (x i) := by
      have hK := H.keep 0 (fun _ => u₀) (fun _ => y i) hReachUyi (fun _ _ => ⟨hu0B, hyiB⟩)
      have hpin : f (y i) = x i := H.pin i hin.le hyiB
      exact hK.congr (fun _ _ => rfl) (fun _ _ => hpin)
    have hqfu0 : q < f u₀ := hqa.trans (hfa ▸ H.mono _ haB _ hu0B hau0)
    have hu0lefu0 : u₀ ≤ f u₀ := by
      by_contra! hlt
      exact N.clear hreg hqfu0 hlt (Reach.lower hReachFuXi hlt.le hu0xi.le)
    have hfu0ltt0 : f u₀ < t₀ := by
      have h1 : f u₀ < f (y i) := H.mono _ hu0B _ hyiB hu0yi
      rw [H.pin i hin.le hyiB] at h1
      exact h1.trans_le ((e.shape.le _ hin.le).trans hyit0)
    -- If `f u₀ = u₀`, `f` already fixes all `z ∈ F` with `z ≤ u₀`.
    rcases hu0lefu0.eq_or_lt with hfu0eq | hu0ltfu0
    · refine ⟨f, ⟨fun _ h1 _ h2 => H.mono _ (hFB h1) _ (hFB h2),
        fun z hz hzx => H.fix z (hFB hz) hzx,
        fun s hs hys => H.pin s hs (hFB hys),
        fun z hz => H.bound z (hFB hz),
        fun m x' y' e' hm => H.keep m x' y' e' (fun j hj => ⟨hFB (hm j hj).1, hFB (hm j hj).2⟩)⟩, ?_⟩
      intro z hz hzu
      rcases hzu.eq_or_lt with rfl | hlt
      · exact hfu0eq.symm
      · exact hf_lt_u0 z hz hlt
    -- Otherwise `u₀ < f u₀ < t₀`; use single-point restoration `g := restoreThrough u₀ f`.
    let g := restoreThrough u₀ f
    have hg_eq_of_ne : ∀ z ∈ F, z ≠ u₀ → g z = f z := by
      intro z hz hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (show g z = z from if_pos hlt.le).trans (hf_lt_u0 z hz hlt).symm
      · exact if_neg hgt.not_ge
    have hOrderB : OrderOn B g := restore_order H.mono hu0B hu0ltfu0.le
    refine ⟨g, ⟨fun _ h1 _ h2 => hOrderB _ (hFB h1) _ (hFB h2), ?_, ?_, ?_, ?_⟩,
      fun z _ hzu => if_pos hzu⟩
    · -- fix
      intro z hz hzx0
      by_cases hzu : z ≤ u₀
      · exact if_pos hzu
      · exact (show g z = f z from if_neg hzu).trans (H.fix z (hFB hz) hzx0)
    · -- pin
      intro s hs hysF
      by_cases hysu : y s ≤ u₀
      · have hs' : s < n := hs.lt_of_ne fun heq =>
          (hxn.trans_le (e.shape.le _ le_rfl)).not_ge (heq ▸ hysu)
        rcases hysu.eq_or_lt with heq | hlt
        · have hxs : x s = u₀ := region_net_target_held T N huq hut e hynS hs' heq
          exact (show g (y s) = y s from if_pos hysu).trans (heq.trans hxs.symm)
        · have hfx : f (y s) = y s := hf_lt_u0 (y s) hysF hlt
          have hpin := H.pin s hs (hFB hysF)
          exact (show g (y s) = y s from if_pos hysu).trans (hfx.symm.trans hpin)
      · exact (show g (y s) = f (y s) from if_neg hysu).trans (H.pin s hs (hFB hysF))
    · -- bound
      intro z hz
      by_cases hzu : z ≤ u₀
      · exact (show g z = z from if_pos hzu).trans_lt (hzu.trans_lt hxn)
      · exact (show g z = f z from if_neg hzu).trans_lt (H.bound z (hFB hz))
    · -- keep
      intro m x' y' e' hmF
      have hmB : On B m x' y' := fun j hj => ⟨hFB (hmF j hj).1, hFB (hmF j hj).2⟩
      have hym_lt_yn : y' m < y n := low (y' m) (hmF m le_rfl).2
      have hymS : y' m < S := hym_lt_yn.trans hynS
      -- Case A: `y' m ≤ u₀`
      rcases le_or_gt (y' m) u₀ with hymu | hu0ym
      · exact e'.congr
          (fun j hj => (show g (x' j) = x' j from
            if_pos ((e'.shape.le j hj).trans (by
              rcases hj.eq_or_lt with rfl | hj'
              · exact hymu
              · exact (e'.shape.right j m hj' le_rfl).le.trans hymu))).symm)
          (fun j hj => (show g (y' j) = y' j from
            if_pos (by
              rcases hj.eq_or_lt with rfl | hj'
              · exact hymu
              · exact (e'.shape.right j m hj' le_rfl).le.trans hymu)).symm)
      -- Case B: `u₀ < x' m`
      rcases lt_or_ge u₀ (x' m) with hu0xm | hxm_le_u0
      · have W := H.keep m x' y' e' hmB
        by_cases hHit : ∃ j < m, x' j = u₀ ∨ y' j = u₀
        · obtain ⟨j₀, hj₀, hHitj⟩ := hHit
          have hxjyj : x' j₀ = u₀ ∧ y' j₀ = u₀ := by
            rcases hHitj with hx0 | hy0
            · exact ⟨hx0, region_net_held hreg T N huq hut e' hymS hj₀ hx0⟩
            · exact ⟨region_net_target_held T N huq hut e' hymS hj₀ hy0, hy0⟩
          have hxn_lt_d : x n < d := (e.shape.le _ le_rfl).trans_lt hyn
          have hIH : AlignAbove u₀ u₀ t₀ (x n) :=
            ih (x n) hxn_lt_d ((e.shape.le _ le_rfl).trans hyn.le |>.trans hdS)
          have hfxm : u₀ < f (x' m) := hu0ltfu0.trans (H.mono _ hu0B _ (hmB m le_rfl).1 hu0xm)
          have hfym : f (y' m) < x n := H.bound _ (hmB m le_rfl).2
          have hfyj₀ : u₀ < f (y' j₀) := hxjyj.2 ▸ hu0ltfu0
          have hfyj₀_le : f (y' j₀) ≤ t₀ := (hxjyj.2 ▸ hfu0ltt0).le
          refine unfold_E.mpr ⟨image_shape e'.shape (fun _ h1 _ h2 => hOrderB _ (hFB h1) _ (hFB h2)) hmF, ?_⟩
          intro G Glow
          have hgym : g (y' m) = f (y' m) := if_neg hu0ym.not_ge
          rw [Function.comp_apply, hgym] at Glow
          obtain ⟨h, Hh, Kh⟩ := hIH m (f ∘ x') (f ∘ y') W hfxm hfym j₀ hj₀ hfyj₀ hfyj₀_le G Glow
          refine ⟨h, Hh.mono, ?_, ?_, ?_, Hh.keep⟩
          · intro z hz hzgx0
            change z < g (x' 0) at hzgx0
            by_cases hx0u : x' 0 = u₀
            · rw [hx0u, show g u₀ = u₀ from if_pos le_rfl] at hzgx0
              exact Kh z hz hzgx0.le
            · rw [hg_eq_of_ne (x' 0) (hmF 0 (Nat.zero_le m)).1 hx0u] at hzgx0
              exact Hh.fix z hz hzgx0
          · intro s hs hgsG
            change g (y' s) ∈ G at hgsG
            change h (g (y' s)) = g (x' s)
            by_cases hysu : y' s = u₀
            · have hs' : s < m := hs.lt_of_ne fun heq => hu0ym.ne' (heq ▸ hysu)
              have hxsu : x' s = u₀ := region_net_target_held T N huq hut e' hymS hs' hysu
              rw [hysu, show g u₀ = u₀ from if_pos le_rfl] at hgsG ⊢
              rw [hxsu, show g u₀ = u₀ from if_pos le_rfl]
              exact Kh u₀ hgsG le_rfl
            · have hxsu : x' s ≠ u₀ := by
                intro heq
                rcases hs.eq_or_lt with rfl | hs'
                · exact hu0xm.ne' heq
                · exact hysu (region_net_held hreg T N huq hut e' hymS hs' heq)
              rw [hg_eq_of_ne (y' s) (hmF s hs).2 hysu] at hgsG ⊢
              rw [hg_eq_of_ne (x' s) (hmF s hs).1 hxsu]
              exact Hh.pin s hs hgsG
          · intro z hz
            change h z < g (x' m)
            rw [show g (x' m) = f (x' m) from if_neg hu0xm.not_ge]
            exact Hh.bound z hz
        · push Not at hHit
          refine W.congr ?_ ?_
          · intro j hj
            have hne : x' j ≠ u₀ := by
              rcases hj.eq_or_lt with rfl | hj'
              · exact hu0xm.ne'
              · exact (hHit j hj').1
            exact (hg_eq_of_ne (x' j) (hmF j hj).1 hne).symm
          · intro j hj
            have hne : y' j ≠ u₀ := by
              rcases hj.eq_or_lt with rfl | hj'
              · exact hu0ym.ne'
              · exact (hHit j hj').2
            exact (hg_eq_of_ne (y' j) (hmF j hj).2 hne).symm
      -- Cases C & D: `x' m ≤ u₀ < y' m`
      have hyj_ne_u0 : ∀ j ≤ m, y' j ≠ u₀ := by
        intro j hj heq
        rcases hj.eq_or_lt with rfl | hj'
        · exact hu0ym.ne' heq
        · have hxju : x' j < u₀ := (e'.shape.left j m hj' le_rfl).trans_le hxm_le_u0
          have hqxj : q < x' j := T.over e' hymS hj' (heq.symm ▸ huq) (heq.le.trans hut)
          obtain ⟨a', hxa', _, ha'u, hPa', _⟩ := N _ hxju
          have hyja' : y' j ≤ a' := T.pin hPa' (ha'u.le.trans hut) e' hymS hj' hqxj hxa'
          exact ha'u.not_ge (heq ▸ hyja')
      rcases hxm_le_u0.lt_or_eq with hxm_lt_u0 | hxm_eq_u0
      · -- Case C: `x' m < u₀ < y' m`, so `g = f` on every `x' j` and `y' j`!
        have W := H.keep m x' y' e' hmB
        refine W.congr ?_ ?_
        · intro j hj
          have hne : x' j ≠ u₀ := by
            rcases hj.eq_or_lt with rfl | hj'
            · exact hxm_lt_u0.ne
            · exact ((e'.shape.left j m hj' le_rfl).trans hxm_lt_u0).ne
          exact (hg_eq_of_ne (x' j) (hmF j hj).1 hne).symm
        · intro j hj
          exact (hg_eq_of_ne (y' j) (hmF j hj).2 (hyj_ne_u0 j hj)).symm
      · -- Case D: `x' m = u₀ < y' m`, compose `reach_with_params` with `H.keep e'`!
        have W := H.keep m x' y' e' hmB
        have hReachUfu0 : Reach u₀ (f u₀) := Reach.lower hMax.1 hu0ltfu0.le hfu0ltt0.le
        have hLeft : E m x' (fun j => if j < m then x' j else f u₀) :=
          reach_with_params hReachUfu0 e'.shape.left hxm_eq_u0
        have W' : E m (fun j => if j < m then x' j else f u₀) (f ∘ y') := by
          refine W.congr ?_ (fun _ _ => rfl)
          intro j hj
          rcases hj.eq_or_lt with rfl | hj'
          · simp [hxm_eq_u0]
          · simp only [hj', ↓reduceIte, Function.comp_apply]
            exact hf_lt_u0 (x' j) (hmF j hj).1 ((e'.shape.left j m hj' le_rfl).trans_eq hxm_eq_u0)
        have hComp : E m x' (f ∘ y') := E.comp hLeft W'
        refine hComp.congr ?_ ?_
        · intro j hj
          have hxju : x' j ≤ u₀ := by
            rcases hj.eq_or_lt with rfl | hj'
            · exact hxm_eq_u0.le
            · exact (e'.shape.left j m hj' le_rfl).le.trans hxm_eq_u0.le
          exact (show g (x' j) = x' j from if_pos hxju).symm
        · intro j hj
          exact (hg_eq_of_ne (y' j) (hmF j hj).2 (hyj_ne_u0 j hj)).symm

/-- **Nested Sub-Region Theorem:** In any `Region q t S`, every `LevelNet q u₀ S` with
    `q < u₀ < reachMaxE hreg u₀ ≤ t` induces a full nested `Region u₀ (reachMaxE hreg u₀) S`. -/
theorem region_subregion (T : Region q t S) (N : LevelNet q u₀ S)
    (huq : q < u₀) (hut : u₀ ≤ t) (hu0lt : u₀ < reachMaxE hreg u₀) :
    Region u₀ (reachMaxE hreg u₀) S := by
  classical
  set t₀ := reachMaxE hreg u₀
  have hMax := reachMaxE_isGreatest hreg (hut.trans_lt T.bound)
  have ht0le : t₀ ≤ t := region_reachMax_le hreg T huq.le hut
  have hPref : PrefixLevel q t₀ := region_reachMax_prefixLevel hreg T N huq hut
  have hAlign : AlignAbove u₀ u₀ t₀ S := region_subregion_align_above hreg T N huq hut hu0lt
  refine ⟨hu0lt, ht0le.trans_lt T.bound, hMax, ?_, ?_, ?_⟩
  · -- proper
    intro n x y e hy i hin huxi hxit0
    exact T.pin hPref ht0le e hy hin (huq.trans_le huxi) hxit0
  · -- fixed
    intro n x y e hy i hin huyi hyit0
    rcases huyi.eq_or_lt with hyieq | hu0yi
    · -- `y i = u₀`: `x i = u₀ < x n`, and `T.align_above` + `H.pin` fixes all `z ≤ u₀`.
      have hxieq : x i = u₀ := region_net_target_held T N huq hut e hy hin hyieq.symm
      have hxn : u₀ < x n := hxieq ▸ e.shape.left i n hin le_rfl
      intro F low
      let F₀ : Finset Ω := insert q (F.filter (· < u₀))
      have hF₀ne : F₀.Nonempty := Finset.insert_nonempty _ _
      have hm₀ : F₀.max' hF₀ne < u₀ := (Finset.mem_insert.mp (F₀.max'_mem hF₀ne)).elim
        (fun h => h ▸ huq) (fun h => (Finset.mem_filter.mp h).2)
      obtain ⟨a, hma, hqa, hau0, hPa, hFa⟩ := N _ hm₀
      have hAlignA := T.align_above hPa hqa (hau0.le.trans hut) hFa
      let B : Finset Ω := insert u₀ F
      have hFB : F ⊆ B := Finset.subset_insert _ _
      have hu0B : u₀ ∈ B := Finset.mem_insert_self _ _
      have hBlow : ∀ z ∈ B, z < y n := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hyieq.trans_lt (e.shape.right i n hin le_rfl)
        · exact low z hz
      obtain ⟨f, H, R⟩ := hAlignA n x y e (hau0.trans hxn) hy i hin (huq.trans_eq hyieq)
        (hyit0.trans ht0le) B hBlow
      refine ⟨f, ⟨fun _ h1 _ h2 => H.mono _ (hFB h1) _ (hFB h2),
        fun z hz hzx => H.fix z (hFB hz) hzx,
        fun s hs hys => H.pin s hs (hFB hys),
        fun z hz => H.bound z (hFB hz),
        fun m x' y' e' hm => H.keep m x' y' e' (fun j hj => ⟨hFB (hm j hj).1, hFB (hm j hj).2⟩)⟩, ?_⟩
      intro z hz hzu
      rcases hzu.eq_or_lt with rfl | hlt
      · have hpin := H.pin i hin.le (hyieq ▸ hu0B)
        rw [← hyieq, hxieq] at hpin
        exact hpin
      · have hza : z ≤ a := (F₀.le_max' z (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hz, hlt⟩))).trans hma
        exact R z (hFB hz) hza
    · -- `u₀ < y i ≤ t₀`: `u₀ < x i < x n`, apply `hAlign`.
      have hu0xi : u₀ < x i := by
        rcases lt_or_ge u₀ (x i) with hlt | hle
        · exact hlt
        · exfalso
          have hqxi : q < x i := T.over e hy hin (huq.trans hu0yi) (hyit0.trans ht0le)
          rcases hle.eq_or_lt with heq | hlt
          · exact hu0yi.ne' (region_net_held hreg T N huq hut e hy hin heq)
          · obtain ⟨a, hxa, _, hau, hPa, _⟩ := N _ hlt
            exact (hau.trans hu0yi).not_ge (T.pin hPa (hau.le.trans hut) e hy hin hqxi hxa)
      exact hAlign n x y e (hu0xi.trans (e.shape.left i n hin le_rfl)) hy i hin hu0yi hyit0
  · -- out : ∃ A, Exterior u₀ t₀ S A
    obtain ⟨A₀, E₀⟩ := T.out
    refine ⟨insert q A₀, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact huq.le
      · exact (E₀.1 z hz).trans huq.le
    · intro n x y e hy huxn hxnt0 ht0yn
      have hOut := T.cross E₀ hPref ht0le e hy (huq.trans huxn) hxnt0 ht0yn
      refine ⟨hOut.1, fun j hj => (hOut.2.1 j hj).trans huq, ?_⟩
      intro F u f hAF hm H hu0F hfu0 hbound
      have hA₀F : A₀ ⊆ F := fun z hz => hAF (Finset.mem_insert_of_mem hz)
      have hqF : q ∈ F := hAF (Finset.mem_insert_self _ _)
      have hfq : f q = q := H.fix q hqF huq
      have Hq : PosCopy u q F f := ⟨H.mono, fun z hz hzq => H.fix z hz (hzq.trans huq), H.bound, H.keep⟩
      exact hOut.2.2 F u f hA₀F hm Hq hqF hfq hbound

/-- One step of the moving sub-region descent: from `Region q t S` and `¬ FixedBetween q t S`,
    obtain `u₀` with `q < u₀ < t₀ := reachMaxE hreg u₀ ≤ t`, `LevelNet q u₀ S`,
    `FixedBetween q u₀ S`, **`Region u₀ t₀ S`**, and **`¬ FixedBetween u₀ t₀ S`**. -/
theorem region_next_moving_subregion (T : Region q t S) (hNF : ¬ FixedBetween q t S) :
    ∃ u₀, q < u₀ ∧ u₀ < reachMaxE hreg u₀ ∧ reachMaxE hreg u₀ ≤ t ∧
      LevelNet q u₀ S ∧ FixedBetween q u₀ S ∧ PrefixLevel q (reachMaxE hreg u₀) ∧
      Region u₀ (reachMaxE hreg u₀) S ∧ ¬ FixedBetween u₀ (reachMaxE hreg u₀) S := by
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
  have hSub : Region u₀ (reachMaxE hreg u₀) S :=
    region_subregion hreg T hNet huq hut hu0lt
  have hNotFixSub : ¬ FixedBetween u₀ (reachMaxE hreg u₀) S := by
    intro hFSub
    apply hNotFixT0
    intro n x y e hxn hyn i hin hqxi hxit0
    rcases le_or_gt (x i) u₀ with hxiu | hu0xi
    · exact hFixU n x y e (hu0lt.trans hxn) hyn i hin hqxi hxiu
    · exact hFSub n x y e hxn hyn i hin hu0xi hxit0
  exact ⟨u₀, huq, hu0lt, ht0le, hNet, hFixU, hPref, hSub, hNotFixSub⟩

/-- **Stabilized Infinite Moving-Region Tower:** Any `Region q t S` with `¬ FixedBetween q t S`
    contains a single stabilized top `t* ≤ t`, an infinite strictly increasing sequence
    `u : ℕ → Ω` above `q`, and its least upper bound `u_ω < t*` such that for every `k : ℕ`:
    - `u k < u (k + 1) < u_ω < t*`,
    - `reachMaxE hreg (u k) = t*` and `Region (u k) t* S`,
    - `LevelNet (u k) (u (k + 1)) S` and `FixedBetween (u 0) (u k) S`, while `¬ FixedBetween (u 0) t* S`. -/
theorem region_stabilized_tower (T : Region q t S) (hNF : ¬ FixedBetween q t S) :
    ∃ (tstar uω : Ω) (u : ℕ → Ω),
      q < u 0 ∧ tstar ≤ t ∧ uω < tstar ∧
      (∀ k, u k < u (k + 1)) ∧
      (∀ k, u k < uω) ∧
      (∀ z < uω, ∃ k, z < u k) ∧
      (∀ k, reachMaxE hreg (u k) = tstar) ∧
      (∀ k, Region (u k) tstar S) ∧
      (∀ k, LevelNet (u k) (u (k + 1)) S) ∧
      (∀ k, FixedBetween (u 0) (u k) S) ∧
      ¬ FixedBetween (u 0) tstar S ∧
      (∀ k, Reach (u k) tstar ∧ Reach (u k) uω) := by
  classical
  -- Build the infinite nested sequence `(v k, r k)` of moving regions by recursion on `ℕ`.
  let Step := {p : Ω × Ω // Region p.1 p.2 S ∧ ¬ FixedBetween p.1 p.2 S}
  have nextStep : ∀ s : Step, {s' : Step // s.1.1 < s'.1.1 ∧ s'.1.2 = reachMaxE hreg s'.1.1 ∧
      s'.1.2 ≤ s.1.2 ∧ LevelNet s.1.1 s'.1.1 S ∧ FixedBetween s.1.1 s'.1.1 S} := by
    intro s
    have hEx := region_next_moving_subregion hreg s.2.1 s.2.2
    let u' := Classical.choose hEx
    have hSpec := Classical.choose_spec hEx
    exact ⟨⟨(u', reachMaxE hreg u'), hSpec.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2⟩,
      hSpec.1, rfl, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.1⟩
  let seq : ℕ → Step := Nat.rec ⟨(q, t), T, hNF⟩ (fun _ s => (nextStep s).1)
  have hStep : ∀ k, (seq k).1.1 < (seq (k + 1)).1.1 ∧
      (seq (k + 1)).1.2 = reachMaxE hreg (seq (k + 1)).1.1 ∧
      (seq (k + 1)).1.2 ≤ (seq k).1.2 ∧
      LevelNet (seq k).1.1 (seq (k + 1)).1.1 S ∧
      FixedBetween (seq k).1.1 (seq (k + 1)).1.1 S :=
    fun k => (nextStep (seq k)).2
  have htop_antitone : ∀ k m, k ≤ m → (seq m).1.2 ≤ (seq k).1.2 := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | step _ ih => exact (hStep _).2.2.1.trans ih
  have hbot_lt : ∀ k m, k < m → (seq k).1.1 < (seq m).1.1 := by
    intro k m hkm
    induction hkm with
    | refl => exact (hStep k).1
    | step _ ih => exact ih.trans (hStep _).1
  -- The weakly decreasing sequence of tops `(seq (k + 1)).1.2` attains its minimum at some `k₀`.
  let Tops := {r : Ω | ∃ k, r = (seq (k + 1)).1.2}
  obtain ⟨tstar, ⟨k₀, htstar⟩, hminTop⟩ := (@wellFounded_lt Ω _ _).has_min Tops ⟨_, 0, rfl⟩
  have hstab : ∀ k, (seq (k₀ + 1 + k)).1.2 = tstar := by
    intro k
    have hle : (seq (k₀ + 1 + k)).1.2 ≤ tstar := by
      rw [htstar]
      exact htop_antitone (k₀ + 1) (k₀ + 1 + k) (Nat.le_add_right _ _)
    have hge : tstar ≤ (seq (k₀ + 1 + k)).1.2 :=
      le_of_not_gt fun hlt => hminTop _ ⟨k₀ + k, by rw [Nat.add_right_comm]⟩ hlt
    exact le_antisymm hle hge
  let u : ℕ → Ω := fun k => (seq (k₀ + 1 + k)).1.1
  have hu_strict : ∀ k, u k < u (k + 1) := fun k => by
    change (seq (k₀ + 1 + k)).1.1 < (seq (k₀ + 1 + k + 1)).1.1
    exact (hStep _).1
  have hu_reach : ∀ k, reachMaxE hreg (u k) = tstar := fun k => by
    have h1 : (seq (k₀ + 1 + k)).1.2 = reachMaxE hreg (u k) := by
      have hidx : k₀ + 1 + k = (k₀ + k) + 1 := by omega
      change (seq (k₀ + 1 + k)).1.2 = reachMaxE hreg (seq (k₀ + 1 + k)).1.1
      rw [hidx]
      exact (hStep (k₀ + k)).2.1
    exact h1.symm.trans (hstab k)
  have hu_reg : ∀ k, Region (u k) tstar S := fun k => by
    have h := (seq (k₀ + 1 + k)).2.1
    rw [hstab k] at h
    exact h
  have hu_net : ∀ k, LevelNet (u k) (u (k + 1)) S := fun k => (hStep (k₀ + 1 + k)).2.2.2.1
  have hu_fix_step : ∀ k, FixedBetween (u k) (u (k + 1)) S := fun k => (hStep (k₀ + 1 + k)).2.2.2.2
  have hu_fix : ∀ k, FixedBetween (u 0) (u k) S := by
    intro k
    induction k with
    | zero => exact fun _ _ _ _ _ _ _ _ h l => (h.not_ge l).elim
    | succ k ih =>
      intro n x y e hxn hyn i hin h0xi hxik
      rcases le_or_gt (x i) (u k) with hle | hgt
      · exact ih n x y e ((hu_strict k).trans hxn) hyn i hin h0xi hle
      · exact hu_fix_step k n x y e hxn hyn i hin hgt hxik
  have hu_lt_tstar : ∀ k, u k < tstar := fun k => (hu_reg k).lt
  -- Take `uω` to be the least upper bound of `{u k | k : ℕ}`.
  let UBs := {x : Ω | ∀ k, u k ≤ x}
  obtain ⟨uω, huω_ub, huω_min⟩ := (@wellFounded_lt Ω _ _).has_min UBs ⟨tstar, fun k => (hu_lt_tstar k).le⟩
  have hu_lt_uω : ∀ k, u k < uω := fun k => (hu_strict k).trans_le (huω_ub (k + 1))
  have huω_cofinal : ∀ z < uω, ∃ k, z < u k := by
    intro z hzu
    by_contra! hall
    exact huω_min z hall hzu
  have huω_le_tstar : uω ≤ tstar := le_of_not_gt fun hlt => huω_min tstar (fun k => (hu_lt_tstar k).le) hlt
  have hNotFix0 : ¬ FixedBetween (u 0) tstar S := by
    have h := (seq (k₀ + 1 + 0)).2.2
    rw [hstab 0] at h
    exact h
  have huω_lt_tstar : uω < tstar := by
    refine huω_le_tstar.lt_of_ne ?_
    intro heq
    apply hNotFix0
    intro n x y e hxn hyn i hin h0xi hxit
    rcases hxit.eq_or_lt with rfl | hlt
    · exact le_antisymm (e.shape.le i hin.le) ((hu_reg 0).proper n x y e hyn i hin h0xi.le le_rfl)
    · obtain ⟨k, hxk⟩ := huω_cofinal (x i) (heq ▸ hlt)
      exact hu_fix k n x y e ((hu_lt_tstar k).trans hxn) hyn i hin h0xi hxk.le
  refine ⟨tstar, uω, u, hbot_lt 0 (k₀ + 1) (Nat.succ_pos k₀),
    htstar ▸ htop_antitone 0 (k₀ + 1) (Nat.zero_le _),
    huω_lt_tstar, hu_strict, hu_lt_uω, huω_cofinal, hu_reach, hu_reg, hu_net, hu_fix,
    hNotFix0, ?_⟩
  intro k
  have hR : Reach (u k) tstar := (hu_reg k).top.1
  exact ⟨hR, Reach.lower hR (hu_lt_uω k).le huω_lt_tstar.le⟩

/-- **Application to `S_E < C_E`:** A stage-one gap forces a quiet `Region q t S` containing
    a stabilized infinite moving-region tower `u₀ < u₁ < ... < u_ω < t* ≤ t`. -/
theorem deep_boundary_stabilized_tower (gap : S < C) :
    ∃ (q t tstar uω : Ω) (u : ℕ → Ω),
      Region q t S ∧ q < u 0 ∧ tstar ≤ t ∧ uω < tstar ∧
      (∀ k, u k < u (k + 1)) ∧
      (∀ k, u k < uω) ∧
      (∀ z < uω, ∃ k, z < u k) ∧
      (∀ k, reachMaxE hreg (u k) = tstar) ∧
      (∀ k, Region (u k) tstar S) ∧
      (∀ k, LevelNet (u k) (u (k + 1)) S) ∧
      (∀ k, FixedBetween (u 0) (u k) S) ∧
      ¬ FixedBetween (u 0) tstar S ∧
      (∀ k, Reach (u k) tstar ∧ Reach (u k) uω) := by
  obtain ⟨q, p, d, b, r, t, a, T, L, Q, nz, _, hqd, hdb, hbr, hrt, hta, haS, M, _, _, _, _⟩ :=
    deep_boundary hreg gap
  have hReg : Region q t S := T.region hreg L Q nz (hta.lt.trans haS)
  have hNotFixT : ¬ FixedBetween q t S := by
    intro hFT
    exact hbr.ne (hFT 2 (triple (o) b a) (triple (o) r a) M.2 hta.lt haS 1 (by decide)
      (hqd.trans hdb) (hbr.trans hrt).le)
  obtain ⟨tstar, uω, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    region_stabilized_tower hreg hReg hNotFixT
  exact ⟨q, t, tstar, uω, u, hReg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Contrapositive criterion for `S_E = C_E`: if no stabilized infinite tower of nested
    `Region (u k) t* S` with common greatest reach `t*` and `¬ FixedBetween (u 0) t* S` exists,
    then `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_of_no_stabilized_tower
    (hNo : ∀ (tstar : Ω) (u : ℕ → Ω),
      (∀ k, u k < u (k + 1)) →
      (∀ k, reachMaxE hreg (u k) = tstar) →
      (∀ k, Region (u k) tstar S) →
      (∀ k, LevelNet (u k) (u (k + 1)) S) →
      FixedBetween (u 0) tstar S) :
    S = C := by
  by_contra hne
  have gap : S < C :=
    ((stageOne_le_coordMinBound hreg).trans (coordMinBound_le_coreLimit hreg)).lt_of_ne hne
  obtain ⟨_, _, tstar, _, u, _, _, _, _, hstrict, _, _, hreach, hregk, hnetk, _, hNF, _⟩ :=
    deep_boundary_stabilized_tower hreg gap
  exact hNF (hNo tstar u hstrict hreach hregk hnetk)

end LogicUnity.CrossRepo.JointPinsRegionSubregionTower

#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.reach_with_params
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.region_net_held
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.region_net_target_held
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.region_reachMax_prefixLevel
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.region_subregion_align_above
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.region_subregion
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.region_next_moving_subregion
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.region_stabilized_tower
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.deep_boundary_stabilized_tower
#print axioms LogicUnity.CrossRepo.JointPinsRegionSubregionTower.stageOne_eq_coreLimit_of_no_stabilized_tower

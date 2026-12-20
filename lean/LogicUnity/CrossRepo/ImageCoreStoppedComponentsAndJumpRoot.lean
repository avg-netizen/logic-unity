import LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut
import R1Calculator.Correctness

/-!
# `Reach`-minimal component partition (`reachRoot`), `Stopped` splicing & `StoppedRoom → S = C`, single-component escape localization below `jumpThreshold`, and `HighLoss` singleton collapse

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side) directly
after `ImageCoreJumpThresholdAndReachCut`.

All results are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **`Reach`-minimal component partition of `Iio D` and `Stopped` closure:**
   - `reachRoot reg x` is the least `r` with `Reach r x`.
   - `Stopped a ↔ reachRoot reg a = a`, `Stopped (reachRoot reg x)`, and `reachRoot` is idempotent.
   - The half-open intervals `[r, reachBound reg r)` for `Stopped r`, `r < D`, partition `Iio D`:
     every `x < D` lies in `[reachRoot reg x, reachBound reg (reachRoot reg x))`, every `y` in
     `[r, reachBound reg r)` has `reachRoot reg y = r`, and `r₁ < r₂` with `Stopped r₂` forces
     `reachBound reg r₁ ≤ r₂`.
   - `Stopped` is closed under limits (`stopped_of_limit_stopped`) and under `r ↦ reachBound reg r`
     (`stopped_reachBound_of_stopped`), which is the exact least `Stopped` point strictly above `r`
     (`reachBound_isLeast_stopped_gt`), making `Stopped` cofinal in `Iio D` (`exists_stopped_between`).

2. **Upgrading `Blocks` splicing, non-escape, and `HighLoss` compression to `Stopped`:**
   - `Stopped.safe`, `Stopped.below`, `Stopped.tops`, `Stopped.mixed`, `Stopped.splice`.
   - `StoppedRoom d` (strictly weaker than `Room d`) yields `Stopped.restart` and
     `collapse_of_stoppedRoom : StoppedRoom S → S = C`.
   - `closedHead_of_stopped_posNext_lt` and `not_escapeAt_of_stopped_posNext_lt`.
   - `highLoss_compress_of_stopped` and `highLoss_compress_to_singleton_of_stopped` at every
     `Stopped a < jumpThreshold reg`.

3. **Unconditional single-component escape localization and `HighLoss` singleton collapse below `jumpThreshold`:**
   - `escapeAt_lt_jumpThreshold_single_component`: unconditionally in ZFC (no `Stopped J` or limit
     assumption), all escaping heads strictly below `jumpThreshold reg` belong to **at most one
     `Reach`-component** (`reachRoot reg p₁ = reachRoot reg p₂`).
   - `not_stopped_jumpThreshold_anatomy`: when `¬ Stopped J`, `r₀ := reachRoot reg J < J < reachBound reg r₀ ≤ posNext r₀ < D`,
     `posNext (posNext r₀) = D`, `reachBound reg J ≤ reachBound reg r₀`, no `p < r₀` escapes,
     every `HighLoss D F G` compresses its `< r₀` part into `posNext r₀`, and any `HighLoss D F G`
     with `F ⊆ Iio r₀` collapses to singleton `HighLoss D {posNext r₀} G` (refuting `CofinalSignedCopy reg D`).
   - `highLoss_singleton_of_lt_limit_stopped_jumpThreshold` & `highLoss_below_jumpThreshold_pred_singleton`:
     exact singleton `HighLoss` collapse below a limit `Stopped J` (and below `reachRoot reg q`
     when `q ⋖ J` with `Stopped J`).

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`):**
   - `r1calc_stopped_component_disjointness`: concrete pure-`R₁` verification of disjoint
     components and hard-wall boundaries via `endpoint` and `intervalCheck`.
-/

namespace LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreSignedRestart
open ImageCoreEscapeBandAndSignedLimit ImageCoreHighLossCompression
open ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t x y z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg

/-! ### 1. `Reach`-minimal component partition (`reachRoot`) and `Stopped` closure -/

section ReachComponents

theorem reach_refl (a : Ω) : Reach a a :=
  ⟨le_rfl, Local.of_le le_rfl⟩

/-- The `Reach`-root of `x`: the least `r` such that `Reach r x`. -/
noncomputable def reachRoot (_reg : Reg Ω) (x : Ω) : Ω :=
  WellFounded.min wellFounded_lt {r : Ω | Reach r x} ⟨x, reach_refl x⟩

theorem reach_reachRoot (x : Ω) : Reach (reachRoot reg x) x :=
  WellFounded.min_mem wellFounded_lt {r : Ω | Reach r x} ⟨x, reach_refl x⟩

theorem reachRoot_le (x : Ω) : reachRoot reg x ≤ x :=
  (reach_reachRoot reg x).1

theorem reachRoot_le_of_reach (h : Reach r x) : reachRoot reg x ≤ r :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt {r : Ω | Reach r x} h)

/-- Every `reachRoot reg x` is `Stopped` (`Reach`-minimal). -/
theorem stopped_reachRoot (x : Ω) : Stopped (reachRoot reg x) := by
  intro p hp hr
  exact hp.not_ge (reachRoot_le_of_reach reg (hr.trans (reach_reachRoot reg x)))

/-- `Stopped a` is equivalent to being its own `Reach`-root (`reachRoot reg a = a`). -/
theorem stopped_iff_reachRoot_eq : Stopped a ↔ reachRoot reg a = a := by
  constructor
  · intro hs
    exact (reachRoot_le reg a).eq_or_lt.resolve_right
      (fun hlt => hs (reachRoot reg a) hlt (reach_reachRoot reg a))
  · intro heq
    exact heq ▸ stopped_reachRoot reg a

theorem reachRoot_idempotent (x : Ω) : reachRoot reg (reachRoot reg x) = reachRoot reg x :=
  (stopped_iff_reachRoot_eq reg).mp (stopped_reachRoot reg x)

/-- Every point reached from a `Stopped` point `r` has `r` as its exact `reachRoot`. -/
theorem reachRoot_eq_of_stopped_reach (hs : Stopped r) (hr : Reach r y) :
    reachRoot reg y = r := by
  refine le_antisymm (reachRoot_le_of_reach reg hr) ?_
  by_contra hlt
  have hlt' : reachRoot reg y < r := not_le.mp hlt
  exact hs (reachRoot reg y) hlt' ((reach_reachRoot reg y).trim hlt'.le hr.1)

include reg

theorem reachRoot_lt_D (hx : x < D) : reachRoot reg x < D :=
  (reachRoot_le reg x).trans_lt hx

/-- Every point `y` in the half-open component `[r, reachBound reg r)` of a `Stopped` point `r < D`
has `reachRoot reg y = r`. -/
theorem reachRoot_eq_of_mem_component (hs : Stopped r) (hrD : r < D)
    (hry : r ≤ y) (hy : y < reachBound reg r) : reachRoot reg y = r :=
  reachRoot_eq_of_stopped_reach reg hs (reach_of_lt_reachBound reg hrD hry hy)

/-- Every `x < D` lies strictly below `reachBound reg (reachRoot reg x)`. -/
theorem lt_reachBound_reachRoot (hx : x < D) : x < reachBound reg (reachRoot reg x) := by
  by_contra hge
  exact not_reach_of_reachBound_le reg (reachRoot_lt_D reg hx) (not_lt.mp hge)
    (reach_reachRoot reg x)

/-- Disjointness of `Stopped` components: if `r < a` with `r < D` and `Stopped a`, then
`reachBound reg r ≤ a`. -/
theorem reachBound_le_of_stopped_lt (hrD : r < D) (hs : Stopped a) (hra : r < a) :
    reachBound reg r ≤ a :=
  reachBound_le_of_not_reach reg hrD hra.le (hs r hra)

/-- Laminar upper bound on `reachBound` along `Reach`: if `Reach p q` with `p, q < D`, then
`reachBound reg q ≤ reachBound reg p`. -/
theorem reachBound_le_reachBound_of_reach (hpD : p < D) (hqD : q < D) (hr : Reach p q) :
    reachBound reg q ≤ reachBound reg p := by
  have hq_lt : q < reachBound reg p := by
    by_contra hge
    exact not_reach_of_reachBound_le reg hpD (not_lt.mp hge) hr
  by_contra hlt
  have hlt' : reachBound reg p < reachBound reg q := not_le.mp hlt
  have hr2 : Reach q (reachBound reg p) := reach_of_lt_reachBound reg hqD hq_lt.le hlt'
  exact (reachBound_mem reg hpD).2 (hr.trans hr2)

theorem reachBound_le_reachBound_reachRoot (hpD : p < D) :
    reachBound reg p ≤ reachBound reg (reachRoot reg p) :=
  reachBound_le_reachBound_of_reach reg (reachRoot_lt_D reg hpD) hpD (reach_reachRoot reg p)

theorem stopped_botI : Stopped (botI reg) :=
  fun p hp => ((botI_le reg p).not_gt hp).elim

/-- **Successor closure of `Stopped`:** for every `Stopped` point `r < D`, `reachBound reg r`
is again `Stopped`. -/
theorem stopped_reachBound_of_stopped (hrD : r < D) (hs : Stopped r) :
    Stopped (reachBound reg r) := by
  intro q hq hreach
  rcases le_or_gt r q with hrq | hqr
  · exact (reachBound_mem reg hrD).2
      ((reach_of_lt_reachBound reg hrD hrq hq).trans hreach)
  · exact hs q hqr (hreach.trim hqr.le (reachBound_mem reg hrD).1)

/-- For every `Stopped` point `r < D`, `reachBound reg r` is the exact least `Stopped` point
strictly above `r`. -/
theorem reachBound_isLeast_stopped_gt (hrD : r < D) (hs : Stopped r) :
    IsLeast {a : Ω | r < a ∧ Stopped a} (reachBound reg r) :=
  ⟨⟨lt_reachBound reg hrD, stopped_reachBound_of_stopped reg hrD hs⟩,
    fun _ ⟨hra, hsa⟩ => reachBound_le_of_stopped_lt reg hrD hsa hra⟩

omit reg in
/-- **Limit closure of `Stopped`:** any point that is a limit of `Stopped` points is `Stopped`. -/
theorem stopped_of_limit_stopped (hlim : ∀ x < a, ∃ r, x < r ∧ r < a ∧ Stopped r) :
    Stopped a := by
  intro p hp hreach
  obtain ⟨r, hpr, hra, hsr⟩ := hlim p hp
  exact hsr p hpr (hreach.trim hpr.le hra.le)

/-- `Stopped` points are cofinal in `Iio D`: every `p < D` has a `Stopped` point `a` with
`p < a < D`. -/
theorem exists_stopped_between (hp : p < D) : ∃ a < D, p < a ∧ Stopped a :=
  ⟨reachBound reg (reachRoot reg p),
    reachBound_lt_D reg (reachRoot_lt_D reg hp),
    lt_reachBound_reachRoot reg hp,
    stopped_reachBound_of_stopped reg (reachRoot_lt_D reg hp) (stopped_reachRoot reg p)⟩

/-- Strict reachBound bound at a limit `Stopped` point: if `Stopped a` and `a` is a limit ordinal,
then every `p < a` with `p < D` satisfies `reachBound reg p < a`. -/
theorem reachBound_lt_of_stopped_limit (hpD : p < D) (hs : Stopped a)
    (hlim : ∀ r < a, ∃ y, r < y ∧ y < a) (hpa : p < a) :
    reachBound reg p < a := by
  obtain ⟨r, hra, hpr, hstop⟩ := stop_bound hpa (hs p hpa)
  obtain ⟨y, hry, hya⟩ := hlim r hra
  exact (reachBound_le_of_not_reach reg hpD (hpr.trans hry.le) (hstop y hry)).trans_lt hya

end ReachComponents

/-! ### 2. Upgrading `Blocks` splicing, non-escape, and `HighLoss` compression to `Stopped` -/

section StoppedMachinery

theorem Stopped.safe (hs : Stopped a) (hp : p < a) : Safe p a :=
  safe_of_stop hp.le (hs p hp)

theorem Stopped.below (hs : Stopped a) (hf : Fact zs l)
    (hlen : l + 2 ≤ zs.length) (hex : ∃ x ∈ zs, x < a) :
    ∀ x ∈ zs.dropLast, x < a := by
  obtain ⟨x, hx, hxa⟩ := hex
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have h0a : zs[0]'(by omega) < a :=
    (low_of_at (fact_shape hf).1 hi (Nat.zero_le _) le_rfl).trans_lt hxa
  intro y hy
  have hreach : Reach (zs[0]'(by omega)) y := reach_member hf (by omega) hy
  by_contra hge
  exact hs _ h0a (hreach.trim h0a.le (not_lt.mp hge))

theorem Stopped.tops (hs : Stopped a) (hxs : ∀ x ∈ xs, x < a)
    (hc : PosCovers a c) (hd : PosCovers a d) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [d]) l := by
  cases xs with
  | nil =>
    have hn (z : Ω) : ¬ Fact ([] ++ [z]) l := by
      intro hf
      have hs' := (fact_shape hf).2
      simp at hs'
      omega
    exact iff_of_false (hn _) (hn _)
  | cons p w => exact constant hd hc (Stopped.safe hs (hxs p List.mem_cons_self)) rfl hxs

theorem Stopped.mixed (hs : Stopped a) (k : PosCovers a b) (bd : b ≤ d)
    (low : ∀ x ∈ F, x < a) (high : ∀ y ∈ G, d ≤ y) (up : ∀ y ∈ G, b ≤ g y) :
    MixedFactPreserved d g F G := by
  classical
  have ab := le_of_posCovers k
  have ad := ab.trans bd
  let φ (x) := if x < d then x else g x
  have left {x} (s : x < a) : φ x = x := if_pos (s.trans_le ad)
  have left' {x} (s : x ∈ F ∪ G) (v : x < d) : x < a :=
    (Finset.mem_union.mp s).elim (low x) fun r => ((high _ r).not_gt v).elim
  have right {x} (s : x ∈ F ∪ G) (v : a ≤ x) : d ≤ x ∧ b ≤ φ x := by
    have r := (Finset.mem_union.mp s).resolve_left (fun j => v.not_gt (low _ j))
    exact ⟨high _ r, (up _ r).trans_eq (if_neg (high _ r).not_gt).symm⟩
  intro zs l v _ e u z
  change Fact zs l ↔ Fact (zs.map φ) l
  obtain ⟨x, s, t⟩ := u
  have w := left' (v _ s) t
  have u' : ∃ y ∈ zs.map φ, y < a :=
    ⟨_, List.mem_map_of_mem s, by rw [left w]; exact w⟩
  by_cases all : ∀ x ∈ zs.dropLast, x < a
  · have ne : zs ≠ [] := by intro q; simp [q] at e
    obtain ⟨y, j, r⟩ := z
    have d' : d ≤ zs.getLast ne := by
      rw [← List.dropLast_append_getLast ne] at j
      rcases List.mem_append.mp j with l' | l'
      · exact (r.not_gt ((all _ l').trans_le ad)).elim
      · exact r.trans_eq (List.mem_singleton.mp l')
    have c := (right (v _ (List.getLast_mem ne)) (ad.trans d')).2
    have eq : zs.dropLast.map φ = zs.dropLast :=
      (List.map_congr_left (g := id) (fun _ s => left (all _ s))).trans (List.map_id _)
    have p := Stopped.tops hs (l := l) all (posCovers_mono_right (bd.trans d') k)
      (posCovers_mono_right c k)
    rw [List.dropLast_append_getLast ne] at p
    refine p.trans ?_
    conv_rhs => rw [← List.dropLast_append_getLast ne, List.map_append, eq, List.map_singleton]
  push Not at all
  obtain ⟨y, j, r⟩ := all
  have q := (right (v _ (List.mem_of_mem_dropLast j)) r).2
  exact iff_of_false (fun t => r.not_gt (Stopped.below hs t e ⟨_, s, w⟩ _ j))
    (fun t => (ab.trans q).not_gt (Stopped.below hs t (by simpa using e) u' _
      (by rw [← List.map_dropLast]; exact List.mem_map_of_mem j)))

theorem Stopped.splice (hs : Stopped a) (k : PosCovers a b) (bd : b ≤ d)
    (low : ∀ x ∈ F, x < a) (high : ∀ y ∈ G, d ≤ y)
    (copy : Copy r G g) (up : ∀ y ∈ G, b ≤ g y) :
    Copy d (F ∪ G) (fun x => if x < d then x else g x) :=
  copy_splice_of_mixedFactPreserved
    (fun _ j => (low _ j).trans_le ((le_of_posCovers k).trans bd)) high copy
    (fun _ i _ j => (low _ i).trans_le ((le_of_posCovers k).trans (up _ j)))
    (Stopped.mixed hs k bd low high up)

/-- Strictly weaker `Stopped` version of `ImageCoreBlocks.Room`. -/
def StoppedRoom (d : Ω) : Prop :=
  ∀ p < d, ∃ a b, p < a ∧ Stopped a ∧ PosCovers a b ∧ b < d

include reg

theorem stoppedRoom_of_room (h : Room d) : StoppedRoom d := by
  intro p hp
  obtain ⟨a, b, hpa, hbl, hcov, hbd⟩ := h p hp
  exact ⟨a, b, hpa, hbl.stopped reg, hcov, hbd⟩

theorem Stopped.restart (h : StoppedRoom d) (v : botI reg < d) :
    SignedRelCutAtNext r t d := by
  classical
  intro L low
  let M := insert (botI reg) L
  have e : M.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have l : M.max' e < d :=
    (Finset.mem_insert.mp (M.max'_mem e)).elim (fun g => g.trans_lt v) (low _)
  obtain ⟨a, b, u, hs, q, c⟩ := h _ l
  have j (x) (s : x ∈ L) := (Finset.le_max' M x (Finset.mem_insert_of_mem s)).trans_lt u
  refine ⟨b, c, fun _ i => (j _ i).le.trans (le_of_posCovers q), ?_⟩
  intro w R g _ wd high m t' _
  exact Stopped.mixed hs q c.le j high fun x z =>
    (t'.trans (m.1 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem z)
      (wd.trans_le (high _ z)))).le

/-- **Strictly weakened stage-1 collapse criterion:** `StoppedRoom S` suffices for `S = C`
(generalizing `collapse_of_room` from `Blocks` to `Stopped`). -/
theorem collapse_of_stoppedRoom (h : StoppedRoom S) : S = C :=
  stageOneI_eq_leastCoreI_of_signedRelCutAt reg (Stopped.restart reg h (botI_lt_stageOneI reg))

/-- One-step `Stopped` closure: if `Stopped a`, `(Set.Iio a).Countable`, and `posNext a < D`,
then every `p < a` satisfies `ClosedHead D p`. -/
theorem closedHead_of_stopped_posNext_lt (hs : Stopped a) (ca : (Set.Iio a).Countable)
    (hnext : posNext a < D) (hp : p < a) : ClosedHead D p := by
  intro xs l hhead hr
  by_cases hsuit : Suitable (xs ++ [D]) l
  · have hsafe : Safe p a := Stopped.safe hs hp
    obtain ⟨y, _, hny, hfact⟩ := hr.above hnext
    have hsy : Suitable (xs ++ [y]) l := ⟨by simpa using hsuit.1, hsuit.2⟩
    have hxs_lt : ∀ x ∈ xs, x < a := hsafe hhead hfact hsy
    have hcov : PosCovers a (posNext a) := (posNext_spec reg ca).2.1
    exact (Stopped.tops hs hxs_lt (posCovers_mono_right hnext.le hcov)
      (posCovers_mono_right hny.le hcov)).mpr hfact
  · exact hr.nonsuitable hsuit

theorem not_escapeAt_of_stopped_posNext_lt (hs : Stopped a) (ca : (Set.Iio a).Countable)
    (hnext : posNext a < D) (hp : p < a) : ¬ EscapeAt D p := by
  have haD : a < D := (posNext_spec reg ca).1.trans_lt hnext
  have hpD : p < D := hp.trans haD
  rw [escape_iff (leastPosCoreI_posCoreI reg) hpD]
  exact not_not.mpr (closedHead_of_stopped_posNext_lt reg hs ca hnext hp)

/-- **`Stopped` low-parameter compression for `HighLoss`:** at ANY `Stopped a < jumpThreshold reg`,
every `HighLoss D F G` compresses all parameters strictly below `a` into `posNext a`. -/
theorem highLoss_compress_of_stopped (hs : Stopped a) (haJ : a < J)
    (hloss : HighLoss D F G) :
    HighLoss D (insert (posNext a) (F.filter (a ≤ ·))) G := by
  classical
  have haD : a < D := haJ.trans_le (jumpThreshold_le_D reg)
  have ca : (Set.Iio a).Countable :=
    (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans haD)
  have hnext : posNext a < D := posNext_lt_D_of_lt_jumpThreshold reg haJ
  have hab : a ≤ posNext a := (posNext_spec reg ca).1
  have hcov : PosCovers a (posNext a) := (posNext_spec reg ca).2.1
  let b := posNext a
  let F' := insert b (F.filter (a ≤ ·))
  have hF'_lt : ∀ x ∈ F', x < D := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hnext
    · exact hloss.1 x (Finset.mem_filter.mp hx').1
  refine ⟨hF'_lt, hloss.2.1, fun g hpc hglt => ?_⟩
  by_contra hnotAdds
  let φ : Ω → Ω := fun x => if x < a then x else g x
  have hφ_lo : ∀ x ∈ F.filter (· < a), φ x = x := fun x hx =>
    if_pos (Finset.mem_filter.mp hx).2
  have hφ_hi : ∀ x ∈ F.filter (a ≤ ·), φ x = x := by
    intro x hx
    have hax : a ≤ x := (Finset.mem_filter.mp hx).2
    have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
    have hxF' : x ∈ F' := Finset.mem_insert_of_mem hx
    change (if x < a then x else g x) = x
    rw [if_neg hax.not_gt]
    exact hpc.2.1 x (Finset.mem_union_left _ hxF') (hloss.1 x hxF)
  have hφ_G : ∀ y ∈ G, φ y = g y := fun y hy => if_neg (haD.le.trans (hloss.2.1 y hy)).not_gt
  have hgb : g b = b :=
    hpc.2.1 b (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hnext
  have hb_lt_gG : ∀ y ∈ G, b < g y := fun y hy =>
    hgb ▸ hpc.1 b (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      y (Finset.mem_union_right _ hy) (hnext.trans_le (hloss.2.1 y hy))
  have hmono : ∀ x ∈ F ∪ G, ∀ y ∈ F ∪ G, x < y → φ x < φ y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxF | hxG <;>
      rcases Finset.mem_union.mp hy with hyF | hyG
    · have hfx : φ x = x :=
        (lt_or_ge x a).elim (fun h => hφ_lo x (Finset.mem_filter.mpr ⟨hxF, h⟩))
          (fun h => hφ_hi x (Finset.mem_filter.mpr ⟨hxF, h⟩))
      have hfy : φ y = y :=
        (lt_or_ge y a).elim (fun h => hφ_lo y (Finset.mem_filter.mpr ⟨hyF, h⟩))
          (fun h => hφ_hi y (Finset.mem_filter.mpr ⟨hyF, h⟩))
      rw [hfx, hfy]; exact hxy
    · rcases lt_or_ge x a with hxa | hax
      · rw [hφ_lo x (Finset.mem_filter.mpr ⟨hxF, hxa⟩), hφ_G y hyG]
        exact hxa.trans_le (hab.trans (hb_lt_gG y hyG).le)
      · rw [show φ x = g x from if_neg hax.not_gt, hφ_G y hyG]
        exact hpc.1 x (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxF, hax⟩)))
          y (Finset.mem_union_right _ hyG) hxy
    · exact ((hloss.1 y hyF).trans_le (hloss.2.1 x hxG)).not_gt hxy |>.elim
    · rw [hφ_G x hxG, hφ_G y hyG]
      exact hpc.1 x (Finset.mem_union_right _ hxG) y (Finset.mem_union_right _ hyG) hxy
  have hfix : ∀ x ∈ F ∪ G, x < D → φ x = x := by
    intro x hx hxD
    have hxF : x ∈ F :=
      (Finset.mem_union.mp hx).resolve_right (fun hxG => (hloss.2.1 x hxG).not_gt hxD)
    exact (lt_or_ge x a).elim (fun h => hφ_lo x (Finset.mem_filter.mpr ⟨hxF, h⟩))
      (fun h => hφ_hi x (Finset.mem_filter.mpr ⟨hxF, h⟩))
  have hpos : ∀ zs l, (∀ z ∈ zs, z ∈ F ∪ G) → Fact zs l → Fact (zs.map φ) l := by
    intro zs l hmem hf
    by_cases hno_lo : ∀ z ∈ zs, a ≤ z
    · have hmem' : ∀ z ∈ zs, z ∈ F' ∪ G := by
        intro z hz
        rcases Finset.mem_union.mp (hmem z hz) with hzF | hzG
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzF, hno_lo z hz⟩))
        · exact Finset.mem_union_right _ hzG
      have hmap : zs.map φ = zs.map g :=
        List.map_congr_left (fun z hz => if_neg (hno_lo z hz).not_gt)
      rw [hmap]
      exact hpc.2.2 zs l hmem' hf
    · push Not at hno_lo
      obtain ⟨x0, hx0_zs, hx0_lt⟩ := hno_lo
      by_cases hall_F : ∀ z ∈ zs, z < D
      · have hmap : zs.map φ = zs :=
          (List.map_congr_left (g := id) (fun z hz => hfix z (hmem z hz) (hall_F z hz))).trans
            (List.map_id _)
        rw [hmap]; exact hf
      · push Not at hall_F
        obtain ⟨y0, hy0_zs, hy0_ge⟩ := hall_F
        rcases lt_or_ge zs.length (l + 2) with hlt | hge
        · have hsh : ShapedFacts.Shape (zs.map φ) l :=
            (shape_map_iff_of_strictMonoOn hmono hmem).mp (fact_shape hf)
          exact (fact_iff_shape_of_len_lt (by simpa using hlt)).mpr hsh
        · have hdl_lt : ∀ z ∈ zs.dropLast, z < a := Stopped.below hs hf hge ⟨x0, hx0_zs, hx0_lt⟩
          have hne : zs ≠ [] := by intro heq; simp [heq] at hge
          have hlast_ge : D ≤ zs.getLast hne := by
            rw [← List.dropLast_append_getLast hne] at hy0_zs
            rcases List.mem_append.mp hy0_zs with hdl | hgl
            · exact (hy0_ge.not_gt ((hdl_lt y0 hdl).trans haD)).elim
            · exact (List.mem_singleton.mp hgl) ▸ hy0_ge
          have hlast_G : zs.getLast hne ∈ G :=
            (Finset.mem_union.mp (hmem _ (List.getLast_mem hne))).resolve_left
              (fun hF => hlast_ge.not_gt (hloss.1 _ hF))
          have hdl_map : zs.dropLast.map φ = zs.dropLast :=
            (List.map_congr_left (g := id) (fun z hz => if_pos (hdl_lt z hz))).trans (List.map_id _)
          have htops := Stopped.tops hs (l := l) hdl_lt
            (posCovers_mono_right (hnext.le.trans hlast_ge) hcov)
            (posCovers_mono_right (hb_lt_gG _ hlast_G).le hcov)
          rw [List.dropLast_append_getLast hne] at htops
          have hf' := htops.mp hf
          rw [← List.dropLast_append_getLast hne, List.map_append, hdl_map, List.map_singleton,
            hφ_G _ hlast_G]
          exact hf'
  have hpc_φ : PosCopy D (F ∪ G) φ := ⟨hmono, hfix, hpos⟩
  have hflt_φ : ∀ x ∈ F ∪ G, φ x < D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxF | hxG
    · rw [hfix x hx (hloss.1 x hxF)]; exact hloss.1 x hxF
    · rw [hφ_G x hxG]; exact hglt x (Finset.mem_union_right _ hxG)
  obtain ⟨xs, l, hxsG, hlen, hsh, hnf, hf⟩ := hloss.2.2 φ hpc_φ hflt_φ
  have hmap : xs.map φ = xs.map g := List.map_congr_left (fun x hx => hφ_G x (hxsG x hx))
  rw [hmap] at hf
  exact hnotAdds ⟨xs, l, hxsG, hlen, hsh, hnf, hf⟩

/-- Singleton collapse of `HighLoss` below any `Stopped a < jumpThreshold reg`. -/
theorem highLoss_compress_to_singleton_of_stopped (hs : Stopped a) (haJ : a < J)
    (hFa : ∀ x ∈ F, x < a) (hloss : HighLoss D F G) :
    HighLoss D {posNext a} G ∧ NoSignedCopyIn reg (posNext a) D G := by
  have hfilt : F.filter (a ≤ ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun x hx => (hFa x hx).not_ge)
  have hcomp := highLoss_compress_of_stopped reg hs haJ hloss
  rw [hfilt] at hcomp
  change HighLoss D {posNext a} G at hcomp
  exact ⟨hcomp,
    (highLoss_singleton_iff_noSignedCopyIn reg (posNext_lt_D_of_lt_jumpThreshold reg haJ)
      hloss.2.1).mp hcomp⟩

end StoppedMachinery

/-! ### 3. Single-component escape localization and `HighLoss` singleton collapse below `jumpThreshold` -/

section JumpRootBarriers

include reg

/-- **Unconditional single-component localization of escaping heads below `jumpThreshold reg`:**
with NO `Stopped J` or limit assumption, any two escaping heads `p₁, p₂ < jumpThreshold reg`
must lie in the exact same `Reach`-component (`reachRoot reg p₁ = reachRoot reg p₂`). -/
theorem escapeAt_lt_jumpThreshold_single_component {p₁ p₂ : Ω}
    (hp₁J : p₁ < J) (hp₂J : p₂ < J)
    (hesc₁ : EscapeAt D p₁) (hesc₂ : EscapeAt D p₂) :
    reachRoot reg p₁ = reachRoot reg p₂ := by
  have hp₁D : p₁ < D := hp₁J.trans_le (jumpThreshold_le_D reg)
  have hp₂D : p₂ < D := hp₂J.trans_le (jumpThreshold_le_D reg)
  rcases lt_trichotomy (reachRoot reg p₁) (reachRoot reg p₂) with hlt | heq | hgt
  · have hrb : reachBound reg p₁ ≤ reachRoot reg p₂ :=
      (reachBound_le_reachBound_reachRoot reg hp₁D).trans
        (reachBound_le_of_stopped_lt reg (reachRoot_lt_D reg hp₁D) (stopped_reachRoot reg p₂) hlt)
    have hltJ : reachBound reg p₁ < J := hrb.trans_lt ((reachRoot_le reg p₂).trans_lt hp₂J)
    exact (hltJ.not_ge (escapeAt_reachBound_ge_jumpThreshold reg hp₁D hesc₁).1).elim
  · exact heq
  · have hrb : reachBound reg p₂ ≤ reachRoot reg p₁ :=
      (reachBound_le_reachBound_reachRoot reg hp₂D).trans
        (reachBound_le_of_stopped_lt reg (reachRoot_lt_D reg hp₂D) (stopped_reachRoot reg p₁) hgt)
    have hltJ : reachBound reg p₂ < J := hrb.trans_lt ((reachRoot_le reg p₁).trans_lt hp₁J)
    exact (hltJ.not_ge (escapeAt_reachBound_ge_jumpThreshold reg hp₂D hesc₂).1).elim

/-- If `¬ Stopped J`, then `r₀ := reachRoot reg J` is strictly below `J`, and EVERY `p < r₀`
satisfies `ClosedHead D p` and `¬ EscapeAt D p`. -/
theorem not_escapeAt_of_lt_reachRoot_jumpThreshold_of_not_stopped
    (hns : ¬ Stopped J) (hp : p < reachRoot reg J) :
    ClosedHead D p ∧ ¬ EscapeAt D p := by
  have hr₀_lt_J : reachRoot reg J < J :=
    (reachRoot_le reg J).lt_of_ne (fun h => hns ((stopped_iff_reachRoot_eq reg).mpr h))
  have hpJ : p < J := hp.trans hr₀_lt_J
  have hpD : p < D := hpJ.trans_le (jumpThreshold_le_D reg)
  have hrb_lt_J : reachBound reg p < J :=
    (reachBound_le_of_stopped_lt reg hpD (stopped_reachRoot reg J) hp).trans_lt hr₀_lt_J
  have hnext : posNext (reachBound reg p) < D :=
    posNext_lt_D_of_lt_jumpThreshold reg hrb_lt_J
  exact ⟨closedHead_of_posNext_reachBound_lt reg hpD hnext,
    not_escapeAt_of_posNext_reachBound_lt reg hpD hnext⟩

/-- In the successor case `q ⋖ J`, every `p < reachRoot reg q` satisfies `ClosedHead D p` and
`¬ EscapeAt D p` (and any escaping head `< J` must have `reachRoot reg p = reachRoot reg q`). -/
theorem not_escapeAt_of_lt_reachRoot_pred_jumpThreshold
    (hcov : q ⋖ J) (hp : p < reachRoot reg q) :
    ClosedHead D p ∧ ¬ EscapeAt D p := by
  have hqJ : q < J := hcov.lt
  have hpJ : p < J := (hp.trans_le (reachRoot_le reg q)).trans hqJ
  have hpD : p < D := hpJ.trans_le (jumpThreshold_le_D reg)
  have hrb_lt_J : reachBound reg p < J :=
    (reachBound_le_of_stopped_lt reg hpD (stopped_reachRoot reg q) hp).trans_lt
      ((reachRoot_le reg q).trans_lt hqJ)
  have hnext : posNext (reachBound reg p) < D :=
    posNext_lt_D_of_lt_jumpThreshold reg hrb_lt_J
  exact ⟨closedHead_of_posNext_reachBound_lt reg hpD hnext,
    not_escapeAt_of_posNext_reachBound_lt reg hpD hnext⟩

/-- **Complete anatomy of the `¬ Stopped J` branch:**
if `¬ Stopped (jumpThreshold reg)`, then `J < D`, `r₀ := reachRoot reg J < J < reachBound reg r₀ ≤ posNext r₀ < D`,
`posNext (posNext r₀) = D`, `reachBound reg J ≤ reachBound reg r₀`, no `p < r₀` escapes,
every `HighLoss D F G` compresses its `< r₀` part into `posNext r₀`, and every `HighLoss D F G`
with `F ⊆ Iio r₀` collapses to singleton `HighLoss D {posNext r₀} G` (refuting `CofinalSignedCopy reg D`). -/
theorem not_stopped_jumpThreshold_anatomy (hns : ¬ Stopped J) :
    let r₀ := reachRoot reg J
    J < D ∧ r₀ < J ∧ J < reachBound reg r₀ ∧ reachBound reg r₀ ≤ posNext r₀ ∧
      posNext r₀ < D ∧ posNext (posNext r₀) = D ∧ reachBound reg J ≤ reachBound reg r₀ ∧
      (∀ p < r₀, ClosedHead D p ∧ ¬ EscapeAt D p) ∧
      (∀ F G, HighLoss D F G → HighLoss D (insert (posNext r₀) (F.filter (r₀ ≤ ·))) G) ∧
      (∀ F G, (∀ x ∈ F, x < r₀) → HighLoss D F G →
        HighLoss D {posNext r₀} G ∧ NoSignedCopyIn reg (posNext r₀) D G ∧ ¬ CofinalSignedCopy reg D) := by
  intro r₀
  have hJD : J < D :=
    (jumpThreshold_le_D reg).lt_of_ne (fun heq => hns (heq ▸ (least_blocks reg).stopped reg))
  have hr₀J : r₀ < J :=
    (reachRoot_le reg J).lt_of_ne (fun heq => hns ((stopped_iff_reachRoot_eq reg).mpr heq))
  have hr₀D : r₀ < D := hr₀J.trans hJD
  have hJ_lt_rb : J < reachBound reg r₀ := lt_reachBound_reachRoot reg hJD
  have hrb_le_next : reachBound reg r₀ ≤ posNext r₀ := reachBound_le_posNext reg hr₀D
  have hnext_lt_D : posNext r₀ < D := posNext_lt_D_of_lt_jumpThreshold reg hr₀J
  have hnext2 : posNext (posNext r₀) = D :=
    posNext_eq_D_of_jumpThreshold_le reg (hJ_lt_rb.le.trans hrb_le_next) hnext_lt_D.le
  have hrbJ : reachBound reg J ≤ reachBound reg r₀ :=
    reachBound_le_reachBound_reachRoot reg hJD
  refine ⟨hJD, hr₀J, hJ_lt_rb, hrb_le_next, hnext_lt_D, hnext2, hrbJ,
    fun p hp => not_escapeAt_of_lt_reachRoot_jumpThreshold_of_not_stopped reg hns hp,
    fun F G hloss => highLoss_compress_of_stopped reg (stopped_reachRoot reg J) hr₀J hloss,
    fun F G hF hloss => ?_⟩
  obtain ⟨hsing, hno⟩ :=
    highLoss_compress_to_singleton_of_stopped reg (stopped_reachRoot reg J) hr₀J hF hloss
  refine ⟨hsing, hno, fun hcof => ?_⟩
  obtain ⟨g, hcopy, hg⟩ := hcof G hloss.2.1 (posNext r₀) hnext_lt_D
  exact hno g hcopy hg

/-- **Singleton `HighLoss` collapse below a limit `Stopped J`:**
if `Stopped J` and `J` is a limit ordinal, then EVERY `HighLoss D F G` with `F ⊆ Iio J`
collapses to a singleton `HighLoss D {b} G` (`b < D`), yielding `NoSignedCopyIn reg b D G`
and `¬ CofinalSignedCopy reg D`. -/
theorem highLoss_singleton_of_lt_limit_stopped_jumpThreshold
    (hsJ : Stopped J) (hlimJ : ∀ r < J, ∃ y, r < y ∧ y < J)
    (hFJ : ∀ x ∈ F, x < J) (hloss : HighLoss D F G) :
    ∃ b < D, HighLoss D {b} G ∧ NoSignedCopyIn reg b D G ∧ ¬ CofinalSignedCopy reg D := by
  by_cases hFne : F.Nonempty
  · let m := F.max' hFne
    have hmJ : m < J := hFJ m (F.max'_mem hFne)
    have hmD : m < D := hmJ.trans_le (jumpThreshold_le_D reg)
    let r := reachRoot reg m
    have hrJ : r < J := (reachRoot_le reg m).trans_lt hmJ
    have hrD : r < D := reachRoot_lt_D reg hmD
    let a := reachBound reg r
    have hsa : Stopped a := stopped_reachBound_of_stopped reg hrD (stopped_reachRoot reg m)
    have haJ : a < J := reachBound_lt_of_stopped_limit reg hrD hsJ hlimJ hrJ
    have hFa : ∀ x ∈ F, x < a := fun x hx =>
      (Finset.le_max' F x hx).trans_lt (lt_reachBound_reachRoot reg hmD)
    obtain ⟨hsing, hno⟩ := highLoss_compress_to_singleton_of_stopped reg hsa haJ hFa hloss
    have hbD : posNext a < D := posNext_lt_D_of_lt_jumpThreshold reg haJ
    refine ⟨posNext a, hbD, hsing, hno, fun hcof => ?_⟩
    obtain ⟨g, hcopy, hg⟩ := hcof G hloss.2.1 (posNext a) hbD
    exact hno g hcopy hg
  · rw [Finset.not_nonempty_iff_eq_empty] at hFne
    subst hFne
    have hbotD : botI reg < D :=
      (botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)
    have hsing : HighLoss D {botI reg} G :=
      highLoss_mono hloss (Finset.empty_subset _)
        (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hbotD)
        Finset.Subset.rfl hloss.2.1
    have hno : NoSignedCopyIn reg (botI reg) D G :=
      (highLoss_singleton_iff_noSignedCopyIn reg hbotD hloss.2.1).mp hsing
    refine ⟨botI reg, hbotD, hsing, hno, fun hcof => ?_⟩
    obtain ⟨g, hcopy, hg⟩ := hcof G hloss.2.1 (botI reg) hbotD
    exact hno g hcopy hg

/-- **Singleton `HighLoss` collapse below `reachRoot reg q` in the successor case `q ⋖ J`:**
if `q ⋖ J`, then every `HighLoss D F G` with `F ⊆ Iio (reachRoot reg q)` collapses to
singleton `HighLoss D {posNext (reachRoot reg q)} G` (refuting `CofinalSignedCopy reg D`). -/
theorem highLoss_below_jumpThreshold_pred_singleton
    (hcov : q ⋖ J) (hF : ∀ x ∈ F, x < reachRoot reg q) (hloss : HighLoss D F G) :
    let r := reachRoot reg q
    posNext r < D ∧ HighLoss D {posNext r} G ∧
      NoSignedCopyIn reg (posNext r) D G ∧ ¬ CofinalSignedCopy reg D := by
  intro r
  have hrJ : r < J := (reachRoot_le reg q).trans_lt hcov.lt
  have hnext : posNext r < D := posNext_lt_D_of_lt_jumpThreshold reg hrJ
  obtain ⟨hsing, hno⟩ :=
    highLoss_compress_to_singleton_of_stopped reg (stopped_reachRoot reg q) hrJ hF hloss
  refine ⟨hnext, hsing, hno, fun hcof => ?_⟩
  obtain ⟨g, hcopy, hg⟩ := hcof G hloss.2.1 (posNext r) hnext
  exact hno g hcopy hg

end JumpRootBarriers

/-! ### 4. `R1Calculator` `< ε₀` kernel verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oThree : ONote := ONote.oadd oZero 3 oZero
private def oOmega : ONote := ONote.oadd oOne 1 oZero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqPlusThree : ONote := ONote.oadd oTwo 1 oThree

/-- Concrete pure-`R₁` `< ε₀` checks via `R1Calculator` (`by decide`):
disjoint components `[r, endpoint r]` and next-component boundaries (`endpoint r + 1`) at
`0`, `ω` (`endpoint ω = ω + 1`, boundary `ω + 2`), and `ω²` (`endpoint ω² = ω² + 2`,
boundary `ω² + 3`), verifying `intervalCheck` is `true` inside each component and `false`
across the component boundary. -/
theorem r1calc_stopped_component_disjointness :
    endpoint oZero = oZero ∧
    endpoint oOne = oOne ∧
    endpoint oOmega = oOmegaPlusOne ∧
    endpoint oOmegaPlusTwo = oOmegaPlusTwo ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    endpoint oOmegaSqPlusThree = oOmegaSqPlusThree ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusThree, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot

#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reach_refl
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reach_reachRoot
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachRoot_le
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachRoot_le_of_reach
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.stopped_reachRoot
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.stopped_iff_reachRoot_eq
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachRoot_idempotent
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachRoot_eq_of_stopped_reach
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachRoot_lt_D
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachRoot_eq_of_mem_component
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.lt_reachBound_reachRoot
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachBound_le_of_stopped_lt
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachBound_le_reachBound_of_reach
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachBound_le_reachBound_reachRoot
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.stopped_botI
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.stopped_reachBound_of_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachBound_isLeast_stopped_gt
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.stopped_of_limit_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.exists_stopped_between
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.reachBound_lt_of_stopped_limit
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.Stopped.safe
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.Stopped.below
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.Stopped.tops
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.Stopped.mixed
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.Stopped.splice
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.stoppedRoom_of_room
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.Stopped.restart
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.collapse_of_stoppedRoom
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.closedHead_of_stopped_posNext_lt
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.not_escapeAt_of_stopped_posNext_lt
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.highLoss_compress_of_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.highLoss_compress_to_singleton_of_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.escapeAt_lt_jumpThreshold_single_component
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.not_escapeAt_of_lt_reachRoot_jumpThreshold_of_not_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.not_escapeAt_of_lt_reachRoot_pred_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.not_stopped_jumpThreshold_anatomy
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.highLoss_singleton_of_lt_limit_stopped_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.highLoss_below_jumpThreshold_pred_singleton
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot.r1calc_stopped_component_disjointness

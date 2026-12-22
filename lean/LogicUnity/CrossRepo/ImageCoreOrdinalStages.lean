import LogicUnity.CrossRepo.ImageCoreOrdinalCascade
import LogicUnity.CrossRepo.ImageCoreCrossingSpan

/-!
# Genuine realizations below ζ₀, stage lower bounds for D/S/K, and ζ₀ upgrades of A-R2325

Combines `ImageCoreOrdinalCascade` with `ImageCoreCofinalLiftOmega` (`wide_pair`),
`ImageCoreCrossingEarly`, and `ImageCoreCrossingSpan`:

1. **Genuine realizations in the moving Image system:**
   - Above any point with countably many predecessors, `wide_pair` realizes `Depth reg zetaZero`
     at a `CoreI` point, and every `γ < zetaZero` is forced by a finite support of `≤ n + 4`
     points (`exists_forces_below_zetaZero`).
   - Below any `PosCoreI c` with countably many predecessors (in particular `D = posStageOneI =
     leastPosCoreI` and `K = leastCoreI`), and below `S = stageOneI` via signed serial
     reflection, every `γ < zetaZero` is cofinally realized by a finite support strictly below
     the stage (`posCoreI_realizes_below_zetaZero`, `stageOneI_realizes_below_zetaZero`).

2. **Lower bounds on the positive and signed stages (`D ≤ S ≤ K`):**
   - `∀ p < D, position p + zetaZero ≤ position D` (and likewise for `S` and `K`).
   - `zetaZero ≤ position D ≤ position S ≤ position K`.

3. **Upgrades of `A-R2325` (`ImageCoreCrossingEarly`) and `A-R2316` (`ImageCoreCrossingSpan`)
   from `ω ^ ω` to `ζ₀ = φ(2, 0)`:**
   - `limit_roof_height_zetaZero`: any triple ending at a limit costs at least `ζ₀` in every
     final interval below its head.
   - `Cut.early_empty_zetaZero`, `Cut.early_limit_pin_zetaZero`, `Cut.early_zetaZero`: on the
     entire reached interval through `a + ζ₀`, there are no internal triples ending at a limit,
     every limit is active and pinned by `a`, and `Pin x z ↔ Reach x z` for all `a ≤ x < z`.
   - `LastCut.large_motion_zetaZero`: failure of `Covers (stepUp reg a) S` at the last strict
     cut `a < S` forces every bounded copy of a fixed diagram in `[a, S)` either to stretch a
     pinned successor pair or to jump strictly past `a + ζ₀`.
   - `escape_height_zetaZero`: every escaping head `a < D` (`EscapeAt D a`) satisfies
     `position p + zetaZero ≤ position a` for all `p < a`.
-/

namespace LogicUnity.CrossRepo.ImageCoreOrdinal

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open Ordinal
open scoped Ordinal

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t w x y : Ω} {l n m : ℕ}
variable {A F G K L R H : Finset Ω} {f g h : Ω → Ω}
variable {α β γ θ δ η : Ordinal.{u}}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "S" => stageOneI reg
local notation "K₀" => leastCoreI reg
local notation "O" => botI reg

/-! ## Part 1: Genuine realizations and stage lower bounds (`D`, `S`, `K`) -/

/-- Above any point with countably many predecessors, there is a `CoreI` point of depth `ζ₀`,
and every `γ < ζ₀` is forced by a finite support strictly above `a`. -/
theorem exists_core_depth_zetaZero (ca : (Set.Iio a).Countable) :
    ∃ x y, a < x ∧ CoreI x ∧ CoreI y ∧ Wide reg x y ∧ Depth reg zetaZero.{u} x := by
  obtain ⟨x, y, ax, cx, cy, wxy⟩ := wide_pair reg ca
  exact ⟨x, y, ax, cx, cy, wxy, Wide.depth_zetaZero reg wxy⟩

theorem exists_forces_below_zetaZero [DecidableEq Ω] (ca : (Set.Iio a).Countable)
    (hγ : γ < zetaZero.{u}) :
    ∃ x H, a < x ∧ (∀ u ∈ H, a < u) ∧ Forces reg γ x H := by
  obtain ⟨n, hn⟩ := lt_zetaZero_iff.mp hγ
  obtain ⟨x, y, ax, _, _, wxy⟩ := wide_pair reg ca
  have hrow : Fact [x, y, run reg y (n + 2)] 1 := (wxy (n + 1)).row
  have hrtz : run reg y (n + 1) < run reg y (n + 2) := (run_cov reg y (n + 1)).1
  have hF := (Width.forces_iter_eps reg hrow hrtz).mono reg hn.le
  refine ⟨x, _, ax, ?_, hF⟩
  intro u hu
  simp only [Finset.mem_insert] at hu
  rcases hu with rfl | rfl | hu
  · exact ax
  · exact ax.trans (wxy.pin.lt.trans_le (run_ge reg y (n + 2)))
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact ax.trans (wxy.pin.lt.trans_le (run_ge reg y i))

/-- Every `PosCoreI c` with countably many predecessors cofinally realizes every `γ < ζ₀`
via a finite support strictly below `c`. -/
theorem posCoreI_realizes_below_zetaZero [DecidableEq Ω] (hc : PosCoreI c)
    (cc : (Set.Iio c).Countable) (hγ : γ < zetaZero.{u}) (pc : p < c) :
    ∃ r H, p < r ∧ r < c ∧ (∀ u ∈ H, u < c) ∧ Forces reg γ r H := by
  obtain ⟨x, H, cx, gtH, hF⟩ := exists_forces_below_zetaZero reg cc hγ
  obtain ⟨f, kf, hf⟩ := hc (insert p H)
  have subH : H ⊆ insert p H := Finset.subset_insert p H
  have hpI : p ∈ insert p H := Finset.mem_insert_self p H
  have hxI : x ∈ insert p H := subH hF.1
  have pr : p < f x :=
    (kf.2.1 p hpI pc).symm.trans_lt (kf.1 p hpI x hxI (pc.trans cx))
  have rc : f x < c := hf x hxI
  have kfH : PosCopy O H f := posCopy_bot reg (posCopy_mono_subset kf subH)
  refine ⟨f x, H.image f, pr, rc, ?_, hF.image reg kfH⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  exact hf v (subH hv)

include reg in
/-- Every `PosCoreI c` with countably many predecessors has `position p + ζ₀ ≤ position c`
for every `p < c`. -/
theorem posCoreI_height_zetaZero (hc : PosCoreI c) (cc : (Set.Iio c).Countable) (pc : p < c) :
    position p + zetaZero.{u} ≤ position c := by
  classical
  have hN : Order.IsNormal (fun ξ : Ordinal.{u} => position p + ξ) :=
    Ordinal.isNormal_add_right (position p)
  apply (hN.le_iff_forall_le isSuccLimit_zetaZero).mpr
  intro γ hγ
  obtain ⟨r, _, pr, rc, _, hF⟩ := posCoreI_realizes_below_zetaZero reg hc cc hγ pc
  have hpow : γ ≤ (ω : Ordinal.{u}) ^ γ :=
    (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)).strictMono.id_le γ
  exact (hN.monotone hpow).trans
    (((hF.here reg).height reg pr).trans (position_strict rc).le)

/-- `stageOneI reg` (`S`) cofinally realizes every `γ < ζ₀` via signed serial reflection. -/
theorem stageOneI_realizes_below_zetaZero [DecidableEq Ω] (hγ : γ < zetaZero.{u}) (pS : p < S) :
    ∃ r H, p < r ∧ r < S ∧ (∀ u ∈ H, u < S) ∧ Forces reg γ r H := by
  have hS_cnt : (Set.Iio S).Countable :=
    (leastCoreI_spec reg).2.2.2.1.mono fun _ hy => hy.trans_le (stageOneI_le_leastCoreI reg)
  obtain ⟨x, H, Sx, gtH, hF⟩ := exists_forces_below_zetaZero reg hS_cnt hγ
  obtain ⟨f, kf, hbd⟩ := signed_serial_reflection_stageOneI reg pS H (fun u hu => (gtH u hu).le)
  have kfH : PosCopy O H f := posCopy_bot reg (posCopy_of_copy kf)
  refine ⟨f x, H.image f, (hbd x hF.1).1, (hbd x hF.1).2, ?_, hF.image reg kfH⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  exact (hbd v hv).2

theorem stageOneI_height_zetaZero (pS : p < S) :
    position p + zetaZero.{u} ≤ position S := by
  classical
  have hN : Order.IsNormal (fun ξ : Ordinal.{u} => position p + ξ) :=
    Ordinal.isNormal_add_right (position p)
  apply (hN.le_iff_forall_le isSuccLimit_zetaZero).mpr
  intro γ hγ
  obtain ⟨r, _, pr, rS, _, hF⟩ := stageOneI_realizes_below_zetaZero reg hγ pS
  have hpow : γ ≤ (ω : Ordinal.{u}) ^ γ :=
    (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)).strictMono.id_le γ
  exact (hN.monotone hpow).trans
    (((hF.here reg).height reg pr).trans (position_strict rS).le)

theorem leastPosCoreI_countable : (Set.Iio D).Countable :=
  (leastCoreI_spec reg).2.2.2.1.mono fun _ hy => hy.trans_le (leastPosCoreI_le_leastCoreI reg)

theorem leastPosCoreI_height_zetaZero (pD : p < D) :
    position p + zetaZero.{u} ≤ position D :=
  posCoreI_height_zetaZero reg (leastPosCoreI_posCoreI reg) (leastPosCoreI_countable reg) pD

theorem leastCoreI_height_zetaZero (pK : p < K₀) :
    position p + zetaZero.{u} ≤ position K₀ :=
  posCoreI_height_zetaZero reg (posCoreI_of_coreI (leastCoreI_spec reg).2.2.1)
    (leastCoreI_spec reg).2.2.2.1 pK

theorem position_botI : position O = 0 := by
  apply le_antisymm _ _root_.zero_le
  rw [← not_lt]
  intro hpos
  have h1 : (0 : Ordinal.{u}) < Ordinal.type ((· < ·) : Ω → Ω → Prop) :=
    hpos.trans (Ordinal.typein_lt_type _ O)
  have h2 : position (Ordinal.enum ((· < ·) : Ω → Ω → Prop) ⟨0, h1⟩) = 0 :=
    Ordinal.typein_enum _ _
  exact (position_strict.lt_iff_lt.mp (h2.symm ▸ hpos)).not_ge (botI_le reg _)

/-- **Stage lower bounds:** `ζ₀ ≤ position (posStageOneI) = position D ≤ position S ≤ position K`,
and every final interval below `D`, `S`, or `K` has length at least `ζ₀`. -/
theorem stage_heights_zetaZero :
    (∀ p < D, position p + zetaZero.{u} ≤ position D) ∧
    (∀ p < S, position p + zetaZero.{u} ≤ position S) ∧
    (∀ p < K₀, position p + zetaZero.{u} ≤ position K₀) ∧
    zetaZero.{u} ≤ position (posStageOneI reg) ∧
    position (posStageOneI reg) ≤ position S ∧
    position S ≤ position K₀ := by
  have hOD : O < D := by
    have hne : O ≠ D := fun e =>
      not_coreI_botI reg (by
        -- Wait: botI is not PosCoreI either!
        exact absurd (e ▸ leastPosCoreI_posCoreI reg) (fun hpos => by
          obtain ⟨f, _, hf⟩ := hpos {O}
          exact (hf O (Finset.mem_singleton_self O)).not_ge (botI_le reg _)))
    exact (botI_le reg D).lt_of_ne hne
  have hD : zetaZero.{u} ≤ position D := by
    have h := leastPosCoreI_height_zetaZero reg hOD
    rwa [position_botI, zero_add] at h
  refine ⟨fun _ hp => leastPosCoreI_height_zetaZero reg hp,
    fun _ hp => stageOneI_height_zetaZero reg hp,
    fun _ hp => leastCoreI_height_zetaZero reg hp,
    ?_, ?_, position_strict.monotone (stageOneI_le_leastCoreI reg)⟩
  · rwa [positive_stage_eq_core reg]
  · rw [positive_stage_eq_core reg]
    exact position_strict.monotone (positive_le_signed reg)

/-! ## Part 2: Upgrading `A-R2325` (`ImageCoreCrossingEarly`) and `escape_height` to `ζ₀` -/

include reg in
/-- Any triple ending at a limit costs at least `ζ₀` in every final interval below its head. -/
theorem limit_roof_height_zetaZero (h : Fact [a, b, z] 1) (k : ∀ y, ¬ y ⋖ z) (pa : p < a) :
    position p + zetaZero.{u} ≤ position a :=
  Wide.height_zetaZero reg (Wide.some reg h (crest_le (run_below reg (triple_shape h).2 k))) pa

include reg in
theorem Cut.late_missing_zetaZero (c : Cut a) (r : Reach a z) (az : a < z)
    (k : ∀ y, ¬ y ⋖ z) (u : ¬ Pin a z) :
    ∃ b t, a < b ∧ Fact [b, t, z] 1 ∧ position a + zetaZero.{u} ≤ position b := by
  have h : ∃ b t, a ≤ b ∧ Fact [b, t, z] 1 := by
    by_contra! s
    exact u (c.pin_of_empty_top reg az r s)
  obtain ⟨b, t, v, g⟩ := h
  have l := v.lt_of_ne fun e => k _ (c.first.sparse.triple_covBy (e.symm ▸ g))
  exact ⟨b, t, l, g, limit_roof_height_zetaZero reg g k l⟩

include reg in
theorem Cut.early_limit_pin_zetaZero (c : Cut a) (r : Reach a z) (az : a < z)
    (k : ∀ y, ¬ y ⋖ z) (u : position z ≤ position a + zetaZero.{u}) : Pin a z := by
  by_contra m
  obtain ⟨_, _, _, g, j⟩ := Cut.late_missing_zetaZero reg c r az k m
  obtain ⟨t, y⟩ := triple_shape g
  exact (position_strict (t.trans y)).not_ge (u.trans j)

include reg in
theorem Cut.early_empty_zetaZero (c : Cut a) (k : ∀ y, ¬ y ⋖ z)
    (u : position z ≤ position a + zetaZero.{u}) : ¬ InternalTerminal a z := by
  rintro ⟨x, y, l, h⟩
  have ax := l.lt_of_ne fun e => k _ (c.first.sparse.triple_covBy (e.symm ▸ h))
  obtain ⟨xy, yz⟩ := triple_shape h
  exact (position_strict (xy.trans yz)).not_ge (u.trans (limit_roof_height_zetaZero reg h k ax))

include reg in
/-- **Upgraded `A-R2325` initial interval:** throughout the entire reached interval through
`a + ζ₀`, every limit `z` is active, pinned by `a`, and satisfies `Pin x z ↔ Reach x z`
for all `a ≤ x < z`. -/
theorem Cut.early_zetaZero (c : Cut a) (r : Reach a z) (az : a < z)
    (k : ∀ y, ¬ y ⋖ z) (u : position z ≤ position a + zetaZero.{u}) :
    Active z ∧ Pin a z ∧ ∀ x, a ≤ x → x < z → (Pin x z ↔ Reach x z) := by
  have w := Cut.early_empty_zetaZero reg c k u
  exact ⟨c.active_limit reg w r az k, Cut.early_limit_pin_zetaZero reg c r az k u,
    fun _ i j => c.pin_inside reg w r i j⟩

theorem barrier_bound_zetaZero (c : Cut a) (_ab : a < b) (r : Reach a b)
    (v : StepBarrier reg a b H) (j : y ∈ H) (e : z ∈ H) (m : Pin a y) (t : y ⋖ z)
    (k : Copy O H f) (w : ∀ x ∈ H, a ≤ f x ∧ f x < b) :
    (position a + zetaZero.{u} < position (f a) ∧ ¬ Pin a (f a)) ∨
    (position a + ω ^ (2 : Ordinal.{u}) ≤ position (f a) ∧ Pin a (f a) ∧ Stretched a H f) := by
  obtain ⟨l, s⟩ := v.obstacle f k w
  by_cases h : Pin a (f a)
  · have u := s.resolve_left (fun n => n h)
    exact .inr ⟨u.height reg l, h, u⟩
  have p : Pin (f a) (f y) := ⟨f z,
    (k.2.2 [a, y, z] 1 (by simp [v.start, j, e])).mp (m.at_succ t)⟩
  have q := r.trim l.le (w _ v.start).2.le
  exact .inl ⟨lt_of_not_ge fun u => h (Cut.early_limit_pin_zetaZero reg c q l p.no_prev u), h⟩

/-- **Upgraded `A-R2325` failed-restoration barrier:** if `Covers (stepUp reg a) S` fails at
the last strict cut `a < S`, every copy in `[a, S)` of one fixed finite diagram either
stretches a pinned successor pair or jumps strictly past `a + ζ₀`. -/
theorem LastCut.large_motion_zetaZero (v : LastCut a S) (no : ¬ Covers (stepUp reg a) S) :
    ∃ H, StepBarrier reg a S H ∧
      (∀ f, Copy O H f → (∀ y ∈ H, a ≤ f y ∧ f y < S) →
        position a + ω ^ (2 : Ordinal.{u}) ≤ position (f a) ∧
        (Stretched a H f ∨ position a + zetaZero.{u} < position (f a))) ∧
      ∃ f, Copy O H f ∧ ∀ y ∈ H, a ≤ f y ∧ f y < S := by
  obtain ⟨H, h⟩ := (no_step_iff reg v.cut (v.positive reg) v.lt).mp no
  have p := Cut.first_pin reg v.cut (show Active a from ⟨_, v.lt, v.reach reg⟩)
  let y := stepUp reg a
  let z := stepUp reg y
  let G := insert y (insert z H)
  have sub : H ⊆ G := fun _ i => by simp [G, i]
  have e : y ⋖ z := cov_step reg _
  have high : ∀ x ∈ G, a ≤ x := by
    intro x i
    simp only [G, Finset.mem_insert] at i
    rcases i with rfl | rfl | i
    exacts [p.lt.le, p.lt.le.trans e.1.le, h.high _ i]
  have b : StepBarrier reg a S G := by
    refine ⟨sub h.start, high, fun f k m => ?_⟩
    obtain ⟨l, w⟩ := h.obstacle f (copy_mono_subset k sub) (fun _ j => m _ (sub j))
    refine ⟨l, w.imp_right ?_⟩
    rintro ⟨x, i, u, j, t⟩
    exact ⟨x, sub i, u, sub j, t⟩
  refine ⟨G, b, ?_, (v.guard reg).upper reg high⟩
  intro f k m
  obtain u | u := barrier_bound_zetaZero reg v.cut v.lt (v.reach reg) b (y := y) (z := z)
    (by simp [G]) (by simp [G]) p e k m
  · have h2 : (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) ≤ zetaZero.{u} := by
      have h2lt : (2 : Ordinal.{u}) < zetaZero.{u} := by
        have h1 : (1 : Ordinal.{u}) < epsZero.{u} := one_lt_epsZero
        have h2e : (2 : Ordinal.{u}) < epsZero.{u} := by
          have : (2 : Ordinal.{u}) < ω := by simpa using Ordinal.natCast_lt_omega0 (2 : ℕ)
          have hω : (ω : Ordinal.{u}) ≤ epsZero.{u} := by
            rw [← Ordinal.opow_one ω, ← opow_epsZero]
            exact (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)).monotone
              one_lt_epsZero.le
          exact this.trans_le hω
        exact h2e.trans epsZero_lt_zetaZero
      rw [← opow_zetaZero]
      exact (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)).monotone h2lt.le
    exact ⟨((Ordinal.isNormal_add_right (position a)).monotone h2).trans u.1.le, .inr u.1⟩
  exact ⟨u.1, .inl u.2.2⟩

/-- Every escaping head `a < D` (`EscapeAt D a`) has at least `ζ₀` in every final interval below it. -/
theorem escape_height_zetaZero (e : EscapeAt D a) :
    O < a ∧ a < D ∧ ∀ p < a, position p + zetaZero.{u} ≤ position a := by
  classical
  obtain ⟨_, b, h⟩ := escape_terminal reg e
  have hDlim : ∀ y, ¬ y ⋖ D := by
    intro y hy
    obtain ⟨f, kf, hf⟩ := leastPosCoreI_posCoreI reg ({y, D} : Finset Ω)
    have hyM : y ∈ ({y, D} : Finset Ω) := Finset.mem_insert_self _ _
    have hDM : D ∈ ({y, D} : Finset Ω) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hyfD : y < f D := (kf.2.1 y hyM hy.1).symm.trans_lt (kf.1 y hyM D hDM hy.1)
    exact hy.2 hyfD (hf D hDM)
  exact ⟨triple_above_bot reg h, (triple_shape h).1.trans (triple_shape h).2,
    fun p pa => limit_roof_height_zetaZero reg h hDlim pa⟩

#print axioms exists_core_depth_zetaZero
#print axioms exists_forces_below_zetaZero
#print axioms posCoreI_realizes_below_zetaZero
#print axioms posCoreI_height_zetaZero
#print axioms stageOneI_realizes_below_zetaZero
#print axioms stage_heights_zetaZero
#print axioms limit_roof_height_zetaZero
#print axioms Cut.early_zetaZero
#print axioms LastCut.large_motion_zetaZero
#print axioms escape_height_zetaZero

end LogicUnity.CrossRepo.ImageCoreOrdinal

import LogicUnity.CrossRepo.RoadRecoverApply
import LogicUnity.CrossRepo.GeminiRecoverMultiPoints

/-!
# RECOVER: Universal Multi-Point Left-Application Prefix Cancellation,
# General `Coinc` Cancellation, and Iterated Right-Application `Fin 2` Invariance

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with **general, stage-independent (`∀ n`) laws** requiring no
`Leveled`, no `PairSep`, and no stage bound:

1. **Universal Multi-Point Left-Application Prefix Cancellation** (all finite `ι`,
   all finite `W : Set Code`, all `u : Code`, all prefix lists `l : List Code`):
   - `observes_image_app_iff`:
     `Observes Cmp z (Code.app u '' W) P ↔ Observes Cmp z W (pullAppPattern u P)`.
   - `observes_image_appPrefixList_iff`:
     `Observes Cmp z (appPrefixList l '' W) P ↔ Observes Cmp z W (pullAppListPattern l P)`.
   - `recover_image_app_iff` & `recover_image_appPrefixList_iff`: full multi-point
     `RECOVER` invariance on `appPrefixList l '' W` holds **if and only if** it holds
     on `W` (for every finite `ι` and every finite `W`).
2. **Universal Coincidence Cancellation Laws** (for arbitrary strong movers
   `a, b, b₁, b₂ : Self ho`, all `l : List (Self ho)`, and all `r : ℕ`):
   - `coinc_app_left_iff`: `Coinc (a · b₁) (a · b₂) ↔ Coinc b₁ b₂`.
   - `coinc_appList_left_iff`: `Coinc (l.foldr app b₁) (l.foldr app b₂) ↔ Coinc b₁ b₂`.
   - `coinc_self_app_iff` & `coinc_self_rightApp_iff`:
     `Coinc a (rightAppMover a b r) ↔ Coinc a b`.
3. **Unconditional All-`(r, n)` `Fin 2` Invariance for Iterated Right-Application Pairs**:
   - `two_invariant_pair_rightApp_iff_coinc`: for all `r ≥ 1`, `Fin 2` invariance on
     `{w₁, rightAppCode w₁ w₂ r}` holds iff `z` and `z'` agree on `Coinc (eval w₁) (eval w₂)`.
   - Unconditional all-`(r, n)` `Fin 2` invariance (all `r ≥ 1`, zero critical bounds) for
     `{w₁, rightAppCode w₁ (compPowCode w₁ k) r}`,
     `{w₁, rightAppCode w₁ (.comp w₁ u) r}`, and
     `{w₁, rightAppCode w₁ (.comp u w₁) r}`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverUnrelatedMovers
open scoped Classical

universe u v

/-! ## Section 1. Universal Multi-Point Left-Application Prefix Cancellation -/

section MultiPointPrefixCancel

/-- Pull a pattern back along left application `w ↦ .app u w`. -/
def pullAppPattern {ι : Type} (u : Code) (P : Pattern ι) : Pattern ι where
  lt := P.lt
  move w i k := P.move (.app u w) i k

/-- Push a pattern forward along left application `w ↦ .app u w` (vanishing off the image). -/
noncomputable def pushAppPattern {ι : Type} (u : Code) (P : Pattern ι) : Pattern ι where
  lt := P.lt
  move c i k :=
    match c with
    | .app u' w => if u' = u then P.move w i k else False
    | _ => False

theorem pullAppPattern_pushAppPattern {ι : Type} (u : Code) (P : Pattern ι) :
    pullAppPattern u (pushAppPattern u P) = P := by
  cases P
  simp [pullAppPattern, pushAppPattern]

/-- Iterated left-application prefix `u₁ · (u₂ · (… · w))`. -/
def appPrefixList (l : List Code) (w : Code) : Code :=
  l.foldr Code.app w

/-- Pull a pattern back along an iterated left-application prefix list `l`. -/
def pullAppListPattern {ι : Type} (l : List Code) (P : Pattern ι) : Pattern ι where
  lt := P.lt
  move w i k := P.move (appPrefixList l w) i k

/-- Push a pattern forward along an iterated left-application prefix list `l`. -/
noncomputable def pushAppListPattern {ι : Type} (l : List Code) (P : Pattern ι) : Pattern ι :=
  l.foldr pushAppPattern P

theorem pullAppListPattern_cons {ι : Type} (u : Code) (l : List Code) (P : Pattern ι) :
    pullAppListPattern (u :: l) P = pullAppListPattern l (pullAppPattern u P) := rfl

theorem pullAppListPattern_pushAppListPattern {ι : Type} (l : List Code) (P : Pattern ι) :
    pullAppListPattern l (pushAppListPattern l P) = P := by
  induction l generalizing P with
  | nil => cases P; rfl
  | cons u l ih =>
    rw [pullAppListPattern_cons, pushAppListPattern, List.foldr_cons,
      pullAppPattern_pushAppPattern]
    exact ih P

/-- Left-applying a fixed code `u` to every code in `W` is identical at the point level
to shifting the generator `z` to `(eval z u) · z` and pulling the pattern back along `u`. -/
theorem shows_image_app_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ι : Type} (z : Self ho) (u : Code) (W : Set Code) (P : Pattern ι)
    (x : ι → Set.Iio o) :
    Shows (universeComp ho) z (Code.app u '' W) P x ↔
      Shows (universeComp ho) ((universeAlgebra ho).app (RealizeQiSource.eval (universeComp ho) z u) z)
        W (pullAppPattern u P) x := by
  constructor
  · intro ⟨hlt, hmv⟩
    refine ⟨hlt, fun w hw i k => ?_⟩
    have h := hmv (.app u w) ⟨w, hw, rfl⟩ i k
    have hev : RealizeQiSource.eval (universeComp ho)
        ((universeAlgebra ho).app (RealizeQiSource.eval (universeComp ho) z u) z) w =
        RealizeQiSource.eval (universeComp ho) z (.app u w) := by
      rw [eval_app (universeComp ho) (universeLaws ho)]
      rfl
    rw [hev]
    exact h
  · intro ⟨hlt, hmv⟩
    refine ⟨hlt, fun w' hw' i k => ?_⟩
    rcases hw' with ⟨w, hw, rfl⟩
    have h := hmv w hw i k
    have hev : RealizeQiSource.eval (universeComp ho)
        ((universeAlgebra ho).app (RealizeQiSource.eval (universeComp ho) z u) z) w =
        RealizeQiSource.eval (universeComp ho) z (.app u w) := by
      rw [eval_app (universeComp ho) (universeLaws ho)]
      rfl
    rw [hev] at h
    exact h

/-- **Universal Single-Prefix Observation Equivalence**:
for any finite index type `ι`, any finite `W : Set Code`, any `u : Code`, and any
`P : Pattern ι`, `z` observes `P` on `Code.app u '' W` iff `z` observes
`pullAppPattern u P` on `W`. -/
theorem observes_image_app_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ι : Type} [Finite ι] (z : Self ho) (u : Code) {W : Set Code} (hW : W.Finite)
    (P : Pattern ι) :
    Observes (universeComp ho) z (Code.app u '' W) P ↔
      Observes (universeComp ho) z W (pullAppPattern u P) := by
  calc
    Observes (universeComp ho) z (Code.app u '' W) P
        ↔ Observes (universeComp ho)
            ((universeAlgebra ho).app (RealizeQiSource.eval (universeComp ho) z u) z)
            W (pullAppPattern u P) :=
          exists_congr (shows_image_app_iff z u W P)
    _ ↔ Observes (universeComp ho) z W (pullAppPattern u P) :=
          RoadRecover.app_observes_iff (RealizeQiSource.eval (universeComp ho) z u) z hW
            (pullAppPattern u P)

/-- **Universal Iterated-Prefix Observation Equivalence**:
for any list of prefixes `l : List Code`, finite `ι`, finite `W : Set Code`, and `P : Pattern ι`,
`z` observes `P` on `appPrefixList l '' W` iff `z` observes `pullAppListPattern l P` on `W`. -/
theorem observes_image_appPrefixList_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ι : Type} [Finite ι] (z : Self ho) (l : List Code) {W : Set Code} (hW : W.Finite)
    (P : Pattern ι) :
    Observes (universeComp ho) z (appPrefixList l '' W) P ↔
      Observes (universeComp ho) z W (pullAppListPattern l P) := by
  induction l generalizing P with
  | nil =>
    have himg : appPrefixList [] '' W = W := by simp [appPrefixList]
    have hpat : pullAppListPattern [] P = P := by cases P; rfl
    rw [himg, hpat]
  | cons u l ih =>
    have himg : appPrefixList (u :: l) '' W = Code.app u '' (appPrefixList l '' W) := by
      ext c
      simp [appPrefixList]
    have hfin : (appPrefixList l '' W).Finite := hW.image (appPrefixList l)
    rw [himg, observes_image_app_iff z u hfin P, pullAppListPattern_cons]
    exact ih (pullAppPattern u P)

/-- **Universal Multi-Point Left-Application Cancellation for `RECOVER`**:
for any limit ordinals `o, o'`, strong movers `z, z'`, finite index type `ι`, finite `W`,
and prefix code `u`, full `ι`-point invariance on `Code.app u '' W` holds iff it holds on `W`. -/
theorem recover_image_app_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {ι : Type} [Finite ι] (z : Self ho) (z' : Self ho') (u : Code)
    {W : Set Code} (hW : W.Finite) :
    (∀ P : Pattern ι,
      Observes (universeComp ho) z (Code.app u '' W) P ↔
      Observes (universeComp ho') z' (Code.app u '' W) P) ↔
    (∀ P : Pattern ι,
      Observes (universeComp ho) z W P ↔
      Observes (universeComp ho') z' W P) := by
  constructor
  · intro h P
    have h1 := h (pushAppPattern u P)
    rw [observes_image_app_iff z u hW, observes_image_app_iff z' u hW,
      pullAppPattern_pushAppPattern] at h1
    exact h1
  · intro h P
    rw [observes_image_app_iff z u hW, observes_image_app_iff z' u hW]
    exact h (pullAppPattern u P)

/-- **Universal Multi-Point Iterated Left-Application Cancellation for `RECOVER`**:
for any list of prefixes `l : List Code`, finite `ι`, and finite `W`, full `ι`-point
invariance on `appPrefixList l '' W` holds iff it holds on `W`. -/
theorem recover_image_appPrefixList_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {ι : Type} [Finite ι] (z : Self ho) (z' : Self ho') (l : List Code)
    {W : Set Code} (hW : W.Finite) :
    (∀ P : Pattern ι,
      Observes (universeComp ho) z (appPrefixList l '' W) P ↔
      Observes (universeComp ho') z' (appPrefixList l '' W) P) ↔
    (∀ P : Pattern ι,
      Observes (universeComp ho) z W P ↔
      Observes (universeComp ho') z' W P) := by
  constructor
  · intro h P
    have h1 := h (pushAppListPattern l P)
    rw [observes_image_appPrefixList_iff z l hW, observes_image_appPrefixList_iff z' l hW,
      pullAppListPattern_pushAppListPattern] at h1
    exact h1
  · intro h P
    rw [observes_image_appPrefixList_iff z l hW, observes_image_appPrefixList_iff z' l hW]
    exact h (pullAppListPattern l P)

/-- Concrete pair specialization: for any prefix list `l` and any two codes `w₁, w₂`,
full `ι`-point invariance on `{appPrefixList l w₁, appPrefixList l w₂}` holds iff it holds
on `{w₁, w₂}` (all finite `ι`, zero `PairSep`, zero stage bounds). -/
theorem recover_appPrefixList_pair_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {ι : Type} [Finite ι] (z : Self ho) (z' : Self ho')
    (l : List Code) (w₁ w₂ : Code) :
    (∀ P : Pattern ι,
      Observes (universeComp ho) z ({appPrefixList l w₁, appPrefixList l w₂} : Set Code) P ↔
      Observes (universeComp ho') z' ({appPrefixList l w₁, appPrefixList l w₂} : Set Code) P) ↔
    (∀ P : Pattern ι,
      Observes (universeComp ho) z ({w₁, w₂} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, w₂} : Set Code) P) := by
  have himg : appPrefixList l '' ({w₁, w₂} : Set Code) =
      ({appPrefixList l w₁, appPrefixList l w₂} : Set Code) := by
    ext c
    simp [eq_comm]
  rw [← himg]
  exact recover_image_appPrefixList_iff z z' l (Set.toFinite ({w₁, w₂} : Set Code))

end MultiPointPrefixCancel

/-! ## Section 2. Universal Coincidence Cancellation Laws -/

section CoincidenceCancellation

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- Two strong movers coincide on a mutually moved ordinal. -/
def Coinc (a b : Self ho) : Prop :=
  ∃ x : Set.Iio o, max ((Alg).crit a) ((Alg).crit b) ≤ x ∧ (Alg).act a x = (Alg).act b x

/-- Iterated left application of `a` to `b`: `rightAppMover a b r = a · (a · … · b)`. -/
noncomputable def rightAppMover (a b : Self ho) : ℕ → Self ho
  | 0 => b
  | r + 1 => (Alg).app a (rightAppMover a b r)

/-- Iterated composition powers of a mover: `compPowMover a k = a ∘ … ∘ a` (`k + 1` copies). -/
noncomputable def compPowMover (a : Self ho) : ℕ → Self ho
  | 0 => a
  | k + 1 => (Cmp).comp a (compPowMover a k)

private theorem self_le_act (a : Self ho) (x : Set.Iio o) : x ≤ (Alg).act a x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra hlt
    have hlt' : (Alg).act a x < x := lt_of_not_ge hlt
    have hle := ih ((Alg).act a x) hlt'
    exact (not_le_of_gt ((Alg).act_strictMono a hlt')) hle

theorem crit_le_iff_lt_act (a : Self ho) (x : Set.Iio o) :
    (Alg).crit a ≤ x ↔ x < (Alg).act a x := by
  constructor
  · intro hle
    exact lt_of_le_of_ne (self_le_act a x) (fun heq =>
      (not_lt.mpr hle) ((RoadRecover.fixed_iff a x).mp heq.symm))
  · intro hlt
    by_contra hlt'
    exact hlt.ne ((RoadRecover.fixed_iff a x).mpr (lt_of_not_ge hlt')).symm

/-- `Coinc b₁ b₂` is equivalent to the pure 2-point graph pattern
`∃ x < y, b₁(x) = y ∧ b₂(x) = y`. -/
theorem coinc_iff_exists_lt_eq (b₁ b₂ : Self ho) :
    Coinc b₁ b₂ ↔ ∃ x y : Set.Iio o, x < y ∧ (Alg).act b₁ x = y ∧ (Alg).act b₂ x = y := by
  constructor
  · rintro ⟨x, hge, heq⟩
    have hlt : x < (Alg).act b₁ x :=
      (crit_le_iff_lt_act b₁ x).mp ((le_max_left _ _).trans hge)
    exact ⟨x, (Alg).act b₁ x, hlt, rfl, heq.symm⟩
  · rintro ⟨x, y, hlt, h1, h2⟩
    refine ⟨x, max_le ?_ ?_, h1.trans h2.symm⟩
    · exact (crit_le_iff_lt_act b₁ x).mpr (h1.symm ▸ hlt)
    · exact (crit_le_iff_lt_act b₂ x).mpr (h2.symm ▸ hlt)

theorem crit_app_ne_self (a b : Self ho) :
    (Alg).crit ((Alg).app a b) ≠ (Alg).crit a := by
  rw [(Alg).crit_app a b]
  rcases lt_or_ge ((Alg).crit b) ((Alg).crit a) with hlt | hge
  · rw [(Alg).crit_fix a ((Alg).crit b) hlt]
    exact hlt.ne
  · exact ((Alg).crit_lt a |>.trans_le ((Alg).act_strictMono a |>.monotone hge)).ne'

/-- **Exact Left-Application Cancellation for `Coinc`**:
for any strong movers `a, b₁, b₂ : Self ho`, `Coinc (a · b₁) (a · b₂) ↔ Coinc b₁ b₂`. -/
theorem coinc_app_left_iff (a b₁ b₂ : Self ho) :
    Coinc ((Alg).app a b₁) ((Alg).app a b₂) ↔ Coinc b₁ b₂ := by
  constructor
  · intro hcoinc
    rw [coinc_iff_exists_lt_eq] at hcoinc ⊢
    obtain ⟨x₀, x₁, hlt, h1, h2⟩ := hcoinc
    let H := horizon ho
    let b : Bool → (horizon ho).Arrow := fun q => if q then b₁.val else b₂.val
    let y : Fin 2 → Set.Iio o := ![x₀, x₁]
    haveI : Nonempty (Set.Iio o) := ⟨firstMove a.val⟩
    choose m t using fun i : Fin 2 => Horizon.covers a.val (H.point (y i))
    obtain ⟨j, up⟩ := (Set.finite_range m).bddAbove
    have below (i : Fin 2) : H.inside (H.point (y i)) (H.point (Horizon.index a.val j)) :=
      H.increasing ((Horizon.index_strict a.val).monotone (up (Set.mem_range_self i))) (t i)
    choose c hc using fun q : Bool => Horizon.code (b q) j
    let p : Option Bool → Space o := fun q => q.elim (H.point j) c
    let ltR : Fin 2 → Fin 2 → Prop := fun i k => i < k
    let mvR : Bool → Fin 2 → Fin 2 → Prop := fun _ i k => i = 0 ∧ k = 1
    have form := RoadRecover.form_some (o := o) (ι := Fin 2) (K := Bool) ltR mvR
    have prog (q : Bool) : (Alg).act (if q then (Alg).app a b₁ else (Alg).app a b₂) =
        Horizon.index (Horizon.dot a.val (b q)) := by
      cases q <;> rfl
    have hgt1 (q : Bool) : x₁ < (Alg).act (if q then (Alg).app a b₁ else (Alg).app a b₂) x₁ := by
      have hx₀ : (Alg).crit (if q then (Alg).app a b₁ else (Alg).app a b₂) ≤ x₀ := by
        cases q
        · exact (crit_le_iff_lt_act _ x₀).mpr (h2.symm ▸ hlt)
        · exact (crit_le_iff_lt_act _ x₀).mpr (h1.symm ▸ hlt)
      exact (crit_le_iff_lt_act _ x₁).mp (hx₀.trans hlt.le)
    have top : ∃ x : Fin 2 → Space o,
        RoadRecover.Realizes ltR mvR (hierarchy o) (a.val.val ∘ p) x := by
      refine ⟨fun i => H.point (y i), fun i => in_hierarchy.mpr ⟨y i, rfl⟩, fun i => ?_,
        fun i k => ?_, fun q i k => ?_⟩
      · change H.inside (H.point (y i)) (a.val.val (H.point j))
        rw [← Horizon.point_index]
        exact below i
      · change H.inside (H.point (y i)) (H.point (y k)) ↔ ltR i k
        rw [H.ordinal]
        fin_cases i <;> fin_cases k <;> simp [y, ltR, hlt, not_lt_of_gt hlt]
      · have e : Hierarchy.read (a.val.val (c q)) (H.point (y i)) =
            (Horizon.dot a.val (b q)).val (H.point (y i)) :=
          Horizon.represented a.val (b q) j (c q) (hc q) _ (below i)
        change Hierarchy.read (a.val.val (c q)) (H.point (y i)) = H.point (y k) ↔ _
        rw [e, ← Horizon.point_index, H.point.injective.eq_iff, ← prog q]
        fin_cases i <;> fin_cases k
        · cases q <;> simp [y, mvR, h1, h2, hlt.ne']
        · cases q <;> simp [y, mvR, h1, h2]
        · have hne : (Alg).act (if q then (Alg).app a b₁ else (Alg).app a b₂) x₁ ≠ x₀ :=
            (hlt.trans (hgt1 q)).ne'
          simp [y, mvR, hne]
        · have hne : (Alg).act (if q then (Alg).app a b₁ else (Alg).app a b₂) x₁ ≠ x₁ :=
            (hgt1 q).ne'
          simp [y, mvR, hne]
    obtain ⟨x, lev, ins, ord, val⟩ := (Strong.form a.prop form p).mpr top
    choose n hn using fun i : Fin 2 => in_hierarchy.mp (lev i)
    have xin (i : Fin 2) : H.inside (H.point (n i)) (H.point j) := by
      change objMem (levels o (n i)) (p none)
      rw [hn i]
      exact ins i
    refine ⟨n 0, n 1, ?_, ?_, ?_⟩
    · have hord := ord 0 1
      rw [← hn 0, ← hn 1] at hord
      exact (H.ordinal (n 0) (n 1)).mp (hord.mpr (by decide))
    · have e : Hierarchy.read (c true) (H.point (n 0)) = (b true).val (H.point (n 0)) :=
        hc true _ (xin 0)
      have r := val true 0 1
      rw [← hn 0, ← hn 1] at r
      change Hierarchy.read (c true) (H.point (n 0)) = H.point (n 1) ↔ _ at r
      rw [e, ← Horizon.point_index, H.point.injective.eq_iff] at r
      exact r.mpr ⟨rfl, rfl⟩
    · have e : Hierarchy.read (c false) (H.point (n 0)) = (b false).val (H.point (n 0)) :=
        hc false _ (xin 0)
      have r := val false 0 1
      rw [← hn 0, ← hn 1] at r
      change Hierarchy.read (c false) (H.point (n 0)) = H.point (n 1) ↔ _ at r
      rw [e, ← Horizon.point_index, H.point.injective.eq_iff] at r
      exact r.mpr ⟨rfl, rfl⟩
  · rintro ⟨x, hge, heq⟩
    refine ⟨(Alg).act a x, max_le ?_ ?_, ?_⟩
    · rw [(Alg).crit_app]
      exact ((Alg).act_strictMono a).monotone ((le_max_left _ _).trans hge)
    · rw [(Alg).crit_app]
      exact ((Alg).act_strictMono a).monotone ((le_max_right _ _).trans hge)
    · rw [(Alg).act_app, (Alg).act_app, heq]

/-- Iterated left-application cancellation for `Coinc` along any list `l : List (Self ho)`. -/
theorem coinc_appList_left_iff (l : List (Self ho)) (b₁ b₂ : Self ho) :
    Coinc (l.foldr (Alg).app b₁) (l.foldr (Alg).app b₂) ↔ Coinc b₁ b₂ := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (coinc_app_left_iff a _ _).trans ih

/-- **Exact Self-Application Coincidence Cancellation**:
for any strong movers `a, b : Self ho`, `Coinc a (a · b) ↔ Coinc a b`. -/
theorem coinc_self_app_iff (a b : Self ho) :
    Coinc a ((Alg).app a b) ↔ Coinc a b := by
  constructor
  · rintro ⟨x, hge, heq⟩
    have hpair := (GeminiRecoverUnrelatedMovers.act_app_eq_self_iff a b x).mp heq.symm
    have hge_b : (Alg).crit b ≤ adj b x := by
      have hcrit : (Alg).act a ((Alg).crit b) ≤ (Alg).act a (adj b x) := by
        rw [hpair.1, ← (Alg).crit_app a b]
        exact (le_max_right _ _).trans hge
      exact ((Alg).act_strictMono a).le_iff_le.mp hcrit
    have hlt_b : adj b x < (Alg).act b (adj b x) := (crit_le_iff_lt_act b _).mp hge_b
    have hge_a : (Alg).crit a ≤ adj b x :=
      (crit_le_iff_lt_act a (adj b x)).mpr
        (calc adj b x < (Alg).act b (adj b x) := hlt_b
          _ = x := hpair.2
          _ = (Alg).act a (adj b x) := hpair.1.symm)
    exact ⟨adj b x, max_le hge_a hge_b, hpair.1.trans hpair.2.symm⟩
  · rintro ⟨u, hge, heq⟩
    let x : Set.Iio o := (Alg).act a u
    have hge_a : (Alg).crit a ≤ x :=
      ((le_max_left _ _).trans hge).trans (self_le_act a u)
    have hge_ab : (Alg).crit ((Alg).app a b) ≤ x := by
      rw [(Alg).crit_app]
      exact ((Alg).act_strictMono a).monotone ((le_max_right _ _).trans hge)
    have hadj : adj b x = u := by
      change adj b ((Alg).act a u) = u
      rw [heq]
      exact GeminiRecoverUnrelatedMovers.adj_act b u
    have hact_eq : (Alg).act ((Alg).app a b) x = (Alg).act a x :=
      (GeminiRecoverUnrelatedMovers.act_app_eq_self_iff a b x).mpr
        ⟨by rw [hadj], by rw [hadj, ← heq]⟩
    exact ⟨x, max_le hge_a hge_ab, hact_eq.symm⟩

/-- **Exact Iterated Right-Application Coincidence Cancellation**:
for all strong movers `a, b : Self ho` and all `r : ℕ`,
`Coinc a (rightAppMover a b r) ↔ Coinc a b`. -/
theorem coinc_self_rightApp_iff (a b : Self ho) (r : ℕ) :
    Coinc a (rightAppMover a b r) ↔ Coinc a b := by
  induction r with
  | zero => rfl
  | succ r ih => exact (coinc_self_app_iff a (rightAppMover a b r)).trans ih

theorem crit_comp_eq_min (a b : Self ho) :
    (Alg).crit ((Cmp).comp a b) = min ((Alg).crit a) ((Alg).crit b) := by
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · by_contra hlt
      have h1 : (Alg).crit a < (Alg).crit ((Cmp).comp a b) := lt_of_not_ge hlt
      have hfix := (RoadRecover.fixed_iff ((Cmp).comp a b) ((Alg).crit a)).mpr h1
      rw [(Cmp).act_comp] at hfix
      have hlt' : (Alg).crit a < (Alg).act a ((Alg).act b ((Alg).crit a)) :=
        ((Alg).crit_lt a).trans_le (((Alg).act_strictMono a).monotone (self_le_act b _))
      exact hlt'.ne' hfix
    · by_contra hlt
      have h1 : (Alg).crit b < (Alg).crit ((Cmp).comp a b) := lt_of_not_ge hlt
      have hfix := (RoadRecover.fixed_iff ((Cmp).comp a b) ((Alg).crit b)).mpr h1
      rw [(Cmp).act_comp] at hfix
      have hlt' : (Alg).crit b < (Alg).act a ((Alg).act b ((Alg).crit b)) :=
        ((Alg).crit_lt b).trans_le (self_le_act a _)
      exact hlt'.ne' hfix
  · by_contra hlt
    have h1 : (Alg).crit ((Cmp).comp a b) < min ((Alg).crit a) ((Alg).crit b) := lt_of_not_ge hlt
    have hlt_a : (Alg).crit ((Cmp).comp a b) < (Alg).crit a := lt_of_lt_of_le h1 (min_le_left _ _)
    have hlt_b : (Alg).crit ((Cmp).comp a b) < (Alg).crit b := lt_of_lt_of_le h1 (min_le_right _ _)
    have hfix : (Alg).act ((Cmp).comp a b) ((Alg).crit ((Cmp).comp a b)) =
        (Alg).crit ((Cmp).comp a b) := by
      rw [(Cmp).act_comp, (Alg).crit_fix b _ hlt_b, (Alg).crit_fix a _ hlt_a]
    exact ((Alg).crit_lt ((Cmp).comp a b)).ne' hfix

theorem coinc_comp_right_iff (a u : Self ho) :
    Coinc a ((Cmp).comp a u) ↔ (Alg).crit a < (Alg).crit u := by
  constructor
  · rintro ⟨x, hge, heq⟩
    rw [(Cmp).act_comp] at heq
    have hxu : (Alg).act u x = x := (((Alg).act_strictMono a).injective heq).symm
    exact ((le_max_left _ _).trans hge).trans_lt ((RoadRecover.fixed_iff u x).mp hxu)
  · intro hlt
    refine ⟨(Alg).crit a, max_le le_rfl ?_, ?_⟩
    · rw [crit_comp_eq_min]; exact min_le_left _ _
    · rw [(Cmp).act_comp, (Alg).crit_fix u _ hlt]

theorem coinc_comp_left_iff (a u : Self ho) :
    Coinc a ((Cmp).comp u a) ↔ (Alg).act a ((Alg).crit a) < (Alg).crit u := by
  constructor
  · rintro ⟨x, hge, heq⟩
    rw [(Cmp).act_comp] at heq
    have hlt_u : (Alg).act a x < (Alg).crit u := (RoadRecover.fixed_iff u _).mp heq.symm
    exact (((Alg).act_strictMono a).monotone ((le_max_left _ _).trans hge)).trans_lt hlt_u
  · intro hlt
    refine ⟨(Alg).crit a, max_le le_rfl ?_, ?_⟩
    · rw [crit_comp_eq_min]; exact min_le_right _ _
    · rw [(Cmp).act_comp, (Alg).crit_fix u _ hlt]

theorem lt_act_compPowMover (a : Self ho) (k : ℕ) {x : Set.Iio o} (hx : (Alg).crit a ≤ x) :
    x < (Alg).act (compPowMover a k) x := by
  induction k with
  | zero => exact (crit_le_iff_lt_act a x).mp hx
  | succ k ih =>
    change x < (Alg).act ((Cmp).comp a (compPowMover a k)) x
    rw [(Cmp).act_comp]
    exact ih.trans_le (self_le_act a _)

theorem coinc_compPowMover_iff (a : Self ho) (k : ℕ) :
    Coinc a (compPowMover a k) ↔ k = 0 := by
  cases k with
  | zero =>
    simp only [iff_true]
    exact ⟨(Alg).crit a, max_le le_rfl le_rfl, rfl⟩
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
    rintro ⟨x, hge, heq⟩
    change (Alg).act a x = (Alg).act ((Cmp).comp a (compPowMover a k)) x at heq
    rw [(Cmp).act_comp] at heq
    have hx : (Alg).crit a ≤ x := (le_max_left _ _).trans hge
    have hlt := lt_act_compPowMover a k hx
    exact (((Alg).act_strictMono a) hlt).ne heq

end CoincidenceCancellation

/-! ## Section 3. Exact All-`(r, n)` `Fin 2` Classification and Unconditional Families -/

section IteratedRightAppFin2

/-- Iterated left-application code `w₁ · (w₁ · … · w₂)`. -/
def rightAppCode (w₁ w₂ : Code) : ℕ → Code
  | 0 => w₂
  | r + 1 => .app w₁ (rightAppCode w₁ w₂ r)

/-- Iterated composition-power code `w ∘ (w ∘ … ∘ w)` (`k + 1` copies). -/
def compPowCode (w : Code) : ℕ → Code
  | 0 => w
  | k + 1 => .comp w (compPowCode w k)

theorem eval_rightAppCode {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (w₁ w₂ : Code) (r : ℕ) :
    RealizeQiSource.eval (universeComp ho) z (rightAppCode w₁ w₂ r) =
      rightAppMover (RealizeQiSource.eval (universeComp ho) z w₁)
        (RealizeQiSource.eval (universeComp ho) z w₂) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [rightAppCode, rightAppMover, RealizeQiSource.eval, ih]

theorem eval_compPowCode {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (w : Code) (k : ℕ) :
    RealizeQiSource.eval (universeComp ho) z (compPowCode w k) =
      compPowMover (RealizeQiSource.eval (universeComp ho) z w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [compPowCode, compPowMover, RealizeQiSource.eval, ih]

private theorem kappa_strictMono {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (g : Self ho) : StrictMono (kappa (universeAlgebra ho) g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact (universeAlgebra ho).crit_lt g
  | succ k ih => exact (universeAlgebra ho).act_strictMono g ih

private theorem kappa_ge_crit {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (g : Self ho) (r : ℕ) : (universeAlgebra ho).crit g ≤ kappa (universeAlgebra ho) g r :=
  (kappa_strictMono g).monotone (Nat.zero_le r)

private theorem exists_kappa_lt_crit_le_act {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (g h : Self ho) (hgh : (universeAlgebra ho).crit g < (universeAlgebra ho).crit h) :
    ∃ r : ℕ, (universeAlgebra ho).crit g ≤ kappa (universeAlgebra ho) g r ∧
      kappa (universeAlgebra ho) g r < (universeAlgebra ho).crit h ∧
      (universeAlgebra ho).crit h ≤ (universeAlgebra ho).act g (kappa (universeAlgebra ho) g r) := by
  have hex : ∃ k : ℕ, (universeAlgebra ho).crit h < kappa (universeAlgebra ho) g k :=
    orbit_cofinal g ((universeAlgebra ho).crit h)
  let k := Nat.find hex
  have hk_spec : (universeAlgebra ho).crit h < kappa (universeAlgebra ho) g k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk_spec
    exact hgh.asymm hk_spec
  let m := k - 1
  have hm_succ : m + 1 = k := by omega
  have hm_le : kappa (universeAlgebra ho) g m ≤ (universeAlgebra ho).crit h :=
    not_lt.mp (Nat.find_min hex (show m < k by omega))
  rcases hm_le.eq_or_lt with hmeq | hmlt
  · have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hmeq
      exact hgh.ne hmeq
    let r := m - 1
    have hr_succ : r + 1 = m := by omega
    refine ⟨r, kappa_ge_crit g r, ?_, ?_⟩
    · rw [← hmeq, ← hr_succ]
      exact kappa_strictMono g (Nat.lt_succ_self r)
    · change (universeAlgebra ho).crit h ≤ kappa (universeAlgebra ho) g (r + 1)
      rw [hr_succ, hmeq]
  · refine ⟨m, kappa_ge_crit g m, hmlt, ?_⟩
    change (universeAlgebra ho).crit h ≤ kappa (universeAlgebra ho) g (m + 1)
    rw [hm_succ]
    exact hk_spec.le

private theorem exists_ge_max_crit_act_ne {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (g h : Self ho) (hne : (universeAlgebra ho).crit g ≠ (universeAlgebra ho).crit h) :
    ∃ x : Set.Iio o, max ((universeAlgebra ho).crit g) ((universeAlgebra ho).crit h) ≤ x ∧
      (universeAlgebra ho).act g x ≠ (universeAlgebra ho).act h x := by
  have aux : ∀ a b : Self ho, (universeAlgebra ho).crit a < (universeAlgebra ho).crit b →
      ∃ x : Set.Iio o, (universeAlgebra ho).crit b ≤ x ∧
        (universeAlgebra ho).act a x ≠ (universeAlgebra ho).act b x := by
    intro a b hab
    by_cases h0 : (universeAlgebra ho).act a ((universeAlgebra ho).crit b) ≠
        (universeAlgebra ho).act b ((universeAlgebra ho).crit b)
    · exact ⟨(universeAlgebra ho).crit b, le_rfl, h0⟩
    · push Not at h0
      have hsum_lt_b1 : ((universeAlgebra ho).crit b).val + ((universeAlgebra ho).crit a).val <
          ((universeAlgebra ho).crit ((universeAlgebra ho).app b b)).val := by
        apply GeminiRecoverUnrelatedMovers2.add_lt_crit ((universeAlgebra ho).app b b)
        · rw [(universeAlgebra ho).crit_app]; exact (universeAlgebra ho).crit_lt b
        · rw [(universeAlgebra ho).crit_app]; exact hab.trans ((universeAlgebra ho).crit_lt b)
      have hsum_lt_o : ((universeAlgebra ho).crit b).val + ((universeAlgebra ho).crit a).val < o :=
        hsum_lt_b1.trans ((universeAlgebra ho).crit ((universeAlgebra ho).app b b)).prop
      let x : Set.Iio o := ⟨((universeAlgebra ho).crit b).val + ((universeAlgebra ho).crit a).val, hsum_lt_o⟩
      refine ⟨x, Subtype.coe_le_coe.mp le_self_add, ?_⟩
      intro heq
      have hval := congrArg Subtype.val heq
      rw [GeminiRecoverUnrelatedMovers2.act_add a ((universeAlgebra ho).crit b) ((universeAlgebra ho).crit a) hsum_lt_o,
          GeminiRecoverUnrelatedMovers2.act_add b ((universeAlgebra ho).crit b) ((universeAlgebra ho).crit a) hsum_lt_o,
          h0, (universeAlgebra ho).crit_fix b ((universeAlgebra ho).crit a) hab] at hval
      have hca : ((universeAlgebra ho).act a ((universeAlgebra ho).crit a)).val =
          ((universeAlgebra ho).crit a).val :=
        add_left_cancel hval
      exact ((universeAlgebra ho).crit_lt a).ne' (Subtype.ext hca)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hge, hne'⟩ := aux g h hlt
    exact ⟨x, max_le (hlt.le.trans hge) hge, hne'⟩
  · obtain ⟨x, hge, hne'⟩ := aux h g hgt
    exact ⟨x, max_le hge (hgt.le.trans hge), hne'.symm⟩

private theorem crit_lt_iff_observes {o₀ : Ordinal.{u}} {ho₀ : IsSuccPrelimit o₀}
    (z₀ : Self ho₀) {a b : Code} (hab : a ≠ b) :
    Observes (universeComp ho₀) z₀ ({a, b} : Set Code)
        ({ lt := fun _ _ => False, move := fun w _ _ => w = b } : Pattern Unit) ↔
      (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ a) <
        (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ b) := by
  constructor
  · rintro ⟨x, _, hmv⟩
    have ha : (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ a) (x ()) ≠ x () := by
      intro heq
      have hba : a = b := (hmv a (by simp) () ()).mp heq
      exact hab hba
    have hb : (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ b) (x ()) = x () :=
      (hmv b (by simp) () ()).mpr rfl
    have hge_a : (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ a) ≤ x () :=
      not_lt.mp fun hlt => ha ((RoadRecover.fixed_iff _ _).mpr hlt)
    have hlt_b : x () < (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ b) :=
      (RoadRecover.fixed_iff _ _).mp hb
    exact hge_a.trans_lt hlt_b
  · intro hlt
    refine ⟨fun _ => (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ a),
      fun _ _ => by simp, fun w hw _ _ => ?_⟩
    rcases hw with rfl | rfl
    · simp [hab, ((universeAlgebra ho₀).crit_lt _).ne']
    · simp [(RoadRecover.fixed_iff _ _).mpr hlt]

private theorem crit_lt_iff_movers {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (a b : Code) :
    (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z b) ↔
    (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' b) := by
  by_cases hab : a = b
  · subst hab; simp
  · let P : Pattern Unit := { lt := fun _ _ => False, move := fun w _ _ => w = b }
    have hinv := RoadRecover.one_invariant (z := z) (z' := z') (W := {a, b}) (P := P)
    exact (crit_lt_iff_observes z hab).symm.trans (hinv.trans (crit_lt_iff_observes z' hab))

private theorem act_crit_lt_iff_movers {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (a b : Code) :
    (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
        ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a)) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z b) ↔
    (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
        ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a)) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' b) := by
  have h1 : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.app a a)) =
      (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
        ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a)) :=
    (universeAlgebra ho).crit_app _ _
  have h2 : (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' (.app a a)) =
      (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
        ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a)) :=
    (universeAlgebra ho').crit_app _ _
  rw [← h1, ← h2]
  exact crit_lt_iff_movers z z' (.app a a) b

private theorem two_codes_single_edge_iff_ordered {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (w₁ w₂ : Code)
    (hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₁) ≠
           (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₂))
    (P : Pattern (Fin 2))
    (hlt01 : P.lt 0 1) (hnlt10 : ¬ P.lt 1 0) (hnlt00 : ¬ P.lt 0 0) (hnlt11 : ¬ P.lt 1 1)
    (hmv1 : P.move w₁ 0 1) (hnmv2 : ¬ P.move w₂ 0 1) :
    Observes (universeComp ho) z ({w₁, w₂} : Set Code) P ↔
      (¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 0 ∧ ¬ P.move w₁ 1 1 ∧ ¬ P.move w₂ 1 0 ∧
        ((P.move w₂ 0 0 ∧ P.move w₂ 1 1 ∧
            (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z w₁)
              ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₁)) <
            (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₂)) ∨
         (P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧
            (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₁) <
            (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₂)) ∨
         (¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1))) := by
  let g := RealizeQiSource.eval (universeComp ho) z w₁
  let h := RealizeQiSource.eval (universeComp ho) z w₂
  have hne_w : w₁ ≠ w₂ := by
    intro heq; subst heq; exact hne rfl
  constructor
  · rintro ⟨x, hlt, hmv⟩
    have hxlt : x 0 < x 1 := (hlt 0 1).mpr hlt01
    have hg01 : (universeAlgebra ho).act g (x 0) = x 1 := (hmv w₁ (by simp) 0 1).mpr hmv1
    have hge_g : (universeAlgebra ho).crit g ≤ x 0 :=
      (crit_le_iff_lt_act g (x 0)).mpr (hg01.symm ▸ hxlt)
    have hg1 : x 1 < (universeAlgebra ho).act g (x 1) :=
      (crit_le_iff_lt_act g (x 1)).mp (hge_g.trans hxlt.le)
    have h100 : ¬ P.move w₁ 0 0 := fun hp => hxlt.ne' (hg01.symm.trans ((hmv w₁ (by simp) 0 0).mpr hp))
    have h110 : ¬ P.move w₁ 1 0 := fun hp => (hxlt.trans hg1).ne' ((hmv w₁ (by simp) 1 0).mpr hp)
    have h111 : ¬ P.move w₁ 1 1 := fun hp => hg1.ne' ((hmv w₁ (by simp) 1 1).mpr hp)
    have h210 : ¬ P.move w₂ 1 0 := fun hp =>
      (hxlt.trans_le (self_le_act h (x 1))).ne' ((hmv w₂ (by simp) 1 0).mpr hp)
    refine ⟨h100, h110, h111, h210, ?_⟩
    by_cases hp00 : P.move w₂ 0 0
    · by_cases hp11 : P.move w₂ 1 1
      · left
        have hh1 : (universeAlgebra ho).act h (x 1) = x 1 := (hmv w₂ (by simp) 1 1).mpr hp11
        have hlt_h : x 1 < (universeAlgebra ho).crit h := (RoadRecover.fixed_iff h (x 1)).mp hh1
        have hle_g1 : (universeAlgebra ho).act g ((universeAlgebra ho).crit g) ≤ x 1 := by
          rw [← hg01]
          exact ((universeAlgebra ho).act_strictMono g).monotone hge_g
        exact ⟨hp00, hp11, hle_g1.trans_lt hlt_h⟩
      · right; left
        have hh0 : (universeAlgebra ho).act h (x 0) = x 0 := (hmv w₂ (by simp) 0 0).mpr hp00
        have hlt_h : x 0 < (universeAlgebra ho).crit h := (RoadRecover.fixed_iff h (x 0)).mp hh0
        exact ⟨hp00, hp11, hge_g.trans_lt hlt_h⟩
    · by_cases hp11 : P.move w₂ 1 1
      · exfalso
        have hh1 : (universeAlgebra ho).act h (x 1) = x 1 := (hmv w₂ (by simp) 1 1).mpr hp11
        have hlt_h : x 1 < (universeAlgebra ho).crit h := (RoadRecover.fixed_iff h (x 1)).mp hh1
        have hh0 : (universeAlgebra ho).act h (x 0) = x 0 :=
          (RoadRecover.fixed_iff h (x 0)).mpr (hxlt.trans hlt_h)
        exact hp00 ((hmv w₂ (by simp) 0 0).mp hh0)
      · right; right; exact ⟨hp00, hp11⟩
  · rintro ⟨h100, h110, h111, h210, hcases⟩
    have mkWitness : ∀ x₀ : Set.Iio o,
        (universeAlgebra ho).crit g ≤ x₀ →
        ((universeAlgebra ho).act h x₀ = x₀ ↔ P.move w₂ 0 0) →
        ((universeAlgebra ho).act h ((universeAlgebra ho).act g x₀) =
          (universeAlgebra ho).act g x₀ ↔ P.move w₂ 1 1) →
        (universeAlgebra ho).act h x₀ ≠ (universeAlgebra ho).act g x₀ →
        Observes (universeComp ho) z ({w₁, w₂} : Set Code) P := by
      intro x₀ hge_g hh0 hh1 hne_act
      let x : Fin 2 → Set.Iio o := ![x₀, (universeAlgebra ho).act g x₀]
      have hxlt : x₀ < (universeAlgebra ho).act g x₀ := (crit_le_iff_lt_act g x₀).mp hge_g
      have hg1 : (universeAlgebra ho).act g x₀ < (universeAlgebra ho).act g ((universeAlgebra ho).act g x₀) :=
        (crit_le_iff_lt_act g _).mp (hge_g.trans hxlt.le)
      refine ⟨x, fun i k => ?_, fun w hw i k => ?_⟩
      · fin_cases i <;> fin_cases k
        · simp [x, hnlt00]
        · simp [x, hxlt, hlt01]
        · simp [x, not_lt_of_gt hxlt, hnlt10]
        · simp [x, hnlt11]
      · rcases hw with rfl | rfl
        · fin_cases i <;> fin_cases k
          · simp [x, h100, hxlt.ne', g]
          · simp [x, hmv1, g]
          · simp [x, h110, (hxlt.trans hg1).ne', g]
          · simp [x, h111, hg1.ne', g]
        · fin_cases i <;> fin_cases k
          · simpa [x] using hh0
          · simp [x, hnmv2, hne_act, h]
          · have h210' : (universeAlgebra ho).act h ((universeAlgebra ho).act g x₀) ≠ x₀ :=
              (hxlt.trans_le (self_le_act h _)).ne'
            simp [x, h210, h210', h]
          · simpa [x] using hh1
    rcases hcases with ⟨hp00, hp11, hlt⟩ | ⟨hp00, hnp11, hlt⟩ | ⟨hnp00, hnp11⟩
    · have hlt0 : (universeAlgebra ho).crit g < (universeAlgebra ho).crit h :=
        ((universeAlgebra ho).crit_lt g).trans hlt
      apply mkWitness ((universeAlgebra ho).crit g) le_rfl
      · simp [hp00, (RoadRecover.fixed_iff h _).mpr hlt0]
      · simp only [hp11, iff_true]; exact (RoadRecover.fixed_iff h _).mpr hlt
      · rw [(RoadRecover.fixed_iff h _).mpr hlt0]
        exact ((universeAlgebra ho).crit_lt g).ne
    · obtain ⟨r, hge_g, hlt_h, hle_act⟩ := exists_kappa_lt_crit_le_act g h hlt
      apply mkWitness (kappa (universeAlgebra ho) g r) hge_g
      · simp [hp00, (RoadRecover.fixed_iff h _).mpr hlt_h]
      · simp [hnp11, (RoadRecover.fixed_iff h _), not_lt.mpr hle_act]
      · rw [(RoadRecover.fixed_iff h _).mpr hlt_h]
        exact ((crit_le_iff_lt_act g _).mp hge_g).ne
    · obtain ⟨x₀, hge, hne_act⟩ := exists_ge_max_crit_act_ne g h hne
      have hge_g : (universeAlgebra ho).crit g ≤ x₀ := (le_max_left _ _).trans hge
      have hge_h : (universeAlgebra ho).crit h ≤ x₀ := (le_max_right _ _).trans hge
      have hge_h1 : (universeAlgebra ho).crit h ≤ (universeAlgebra ho).act g x₀ :=
        hge_h.trans (self_le_act g x₀)
      apply mkWitness x₀ hge_g
      · simp [hnp00, (RoadRecover.fixed_iff h _), not_lt.mpr hge_h]
      · simp [hnp11, (RoadRecover.fixed_iff h _), not_lt.mpr hge_h1]
      · exact hne_act.symm

private theorem two_codes_coinc_iff_ordered {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (w₁ w₂ : Code) (P : Pattern (Fin 2))
    (hlt01 : P.lt 0 1) (hnlt10 : ¬ P.lt 1 0) (hnlt00 : ¬ P.lt 0 0) (hnlt11 : ¬ P.lt 1 1)
    (hmv1 : P.move w₁ 0 1) (hmv2 : P.move w₂ 0 1) :
    Observes (universeComp ho) z ({w₁, w₂} : Set Code) P ↔
      (¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 0 ∧ ¬ P.move w₁ 1 1 ∧
       ¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 0 ∧ ¬ P.move w₂ 1 1 ∧
       Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
             (RealizeQiSource.eval (universeComp ho) z w₂)) := by
  let g := RealizeQiSource.eval (universeComp ho) z w₁
  let h := RealizeQiSource.eval (universeComp ho) z w₂
  constructor
  · rintro ⟨x, hlt, hmv⟩
    have hxlt : x 0 < x 1 := (hlt 0 1).mpr hlt01
    have hg01 : (universeAlgebra ho).act g (x 0) = x 1 := (hmv w₁ (by simp) 0 1).mpr hmv1
    have hh01 : (universeAlgebra ho).act h (x 0) = x 1 := (hmv w₂ (by simp) 0 1).mpr hmv2
    have hge_g : (universeAlgebra ho).crit g ≤ x 0 :=
      (crit_le_iff_lt_act g (x 0)).mpr (hg01.symm ▸ hxlt)
    have hge_h : (universeAlgebra ho).crit h ≤ x 0 :=
      (crit_le_iff_lt_act h (x 0)).mpr (hh01.symm ▸ hxlt)
    have hg1 : x 1 < (universeAlgebra ho).act g (x 1) :=
      (crit_le_iff_lt_act g (x 1)).mp (hge_g.trans hxlt.le)
    have hh1 : x 1 < (universeAlgebra ho).act h (x 1) :=
      (crit_le_iff_lt_act h (x 1)).mp (hge_h.trans hxlt.le)
    refine ⟨
      fun hp => hxlt.ne' (hg01.symm.trans ((hmv w₁ (by simp) 0 0).mpr hp)),
      fun hp => (hxlt.trans hg1).ne' ((hmv w₁ (by simp) 1 0).mpr hp),
      fun hp => hg1.ne' ((hmv w₁ (by simp) 1 1).mpr hp),
      fun hp => hxlt.ne' (hh01.symm.trans ((hmv w₂ (by simp) 0 0).mpr hp)),
      fun hp => (hxlt.trans hh1).ne' ((hmv w₂ (by simp) 1 0).mpr hp),
      fun hp => hh1.ne' ((hmv w₂ (by simp) 1 1).mpr hp),
      ⟨x 0, max_le hge_g hge_h, hg01.trans hh01.symm⟩⟩
  · rintro ⟨h100, h110, h111, h200, h210, h211, x₀, hge, heq⟩
    let x : Fin 2 → Set.Iio o := ![x₀, (universeAlgebra ho).act g x₀]
    have hge_g : (universeAlgebra ho).crit g ≤ x₀ := (le_max_left _ _).trans hge
    have hge_h : (universeAlgebra ho).crit h ≤ x₀ := (le_max_right _ _).trans hge
    have hxlt : x₀ < (universeAlgebra ho).act g x₀ := (crit_le_iff_lt_act g x₀).mp hge_g
    have hg1 : (universeAlgebra ho).act g x₀ < (universeAlgebra ho).act g ((universeAlgebra ho).act g x₀) :=
      (crit_le_iff_lt_act g _).mp (hge_g.trans hxlt.le)
    have hh1 : (universeAlgebra ho).act g x₀ < (universeAlgebra ho).act h ((universeAlgebra ho).act g x₀) :=
      (crit_le_iff_lt_act h _).mp (hge_h.trans hxlt.le)
    refine ⟨x, fun i k => ?_, fun w hw i k => ?_⟩
    · fin_cases i <;> fin_cases k
      · simp [x, hnlt00]
      · simp [x, hxlt, hlt01]
      · simp [x, not_lt_of_gt hxlt, hnlt10]
      · simp [x, hnlt11]
    · rcases hw with rfl | rfl
      · fin_cases i <;> fin_cases k
        · simp [x, h100, hxlt.ne', g]
        · simp [x, hmv1, g]
        · simp [x, h110, (hxlt.trans hg1).ne', g]
        · simp [x, h111, hg1.ne', g]
      · fin_cases i <;> fin_cases k
        · simp [x, h200, heq.symm, hxlt.ne', g]
        · simp [x, hmv2, heq.symm, g]
        · simp [x, h210, (hxlt.trans hh1).ne', h]
        · simp [x, h211, hh1.ne', h]

/-- **Exact `Fin 2` Classification for Any Critically-Separated Pair `{w₁, w₂}`**:
whenever `crit (eval z w₁) ≠ crit (eval z w₂)`, full `Fin 2` invariance on `{w₁, w₂}`
holds iff `z` and `z'` agree on `Coinc (eval w₁) (eval w₂)` (no `Leveled`, no stage bound). -/
theorem two_invariant_pair_of_crit_ne_iff_coinc
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₁) ≠
           (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₂)) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z ({w₁, w₂} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, w₂} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z w₂) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' w₂)) := by
  have hne' : (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' w₁) ≠
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' w₂) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((crit_lt_iff_movers z z' w₁ w₂).mp hlt).ne
    · exact ((crit_lt_iff_movers z z' w₂ w₁).mp hgt).ne'
  constructor
  · intro hall
    let Pcoinc : Pattern (Fin 2) := {
      lt := fun i k => i < k
      move := fun _ i k => i = 0 ∧ k = 1
    }
    have h1 := hall Pcoinc
    have hL := two_codes_coinc_iff_ordered z w₁ w₂ Pcoinc (by decide) (by decide)
      (by decide) (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    have hR := two_codes_coinc_iff_ordered z' w₁ w₂ Pcoinc (by decide) (by decide)
      (by decide) (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp only [Pcoinc, Fin.isValue, zero_ne_one, and_false, not_false_eq_true, one_ne_zero,
      false_and, true_and] at hL hR
    exact hL.symm.trans (h1.trans hR)
  · intro hcoinc P
    have ordered : ∀ Q : Pattern (Fin 2), Q.lt 0 1 → ¬ Q.lt 1 0 →
        (Observes (universeComp ho) z ({w₁, w₂} : Set Code) Q ↔
         Observes (universeComp ho') z' ({w₁, w₂} : Set Code) Q) := by
      intro Q hlt01 hnlt10
      by_cases h00 : Q.lt 0 0
      · constructor <;> (rintro ⟨x, hlt, _⟩; exact False.elim (lt_irrefl _ ((hlt 0 0).mpr h00)))
      by_cases h11 : Q.lt 1 1
      · constructor <;> (rintro ⟨x, hlt, _⟩; exact False.elim (lt_irrefl _ ((hlt 1 1).mpr h11)))
      by_cases hm1 : Q.move w₁ 0 1
      · by_cases hm2 : Q.move w₂ 0 1
        · rw [two_codes_coinc_iff_ordered z w₁ w₂ Q hlt01 hnlt10 h00 h11 hm1 hm2,
              two_codes_coinc_iff_ordered z' w₁ w₂ Q hlt01 hnlt10 h00 h11 hm1 hm2,
              hcoinc]
        · rw [two_codes_single_edge_iff_ordered z w₁ w₂ hne Q hlt01 hnlt10 h00 h11 hm1 hm2,
              two_codes_single_edge_iff_ordered z' w₁ w₂ hne' Q hlt01 hnlt10 h00 h11 hm1 hm2,
              act_crit_lt_iff_movers z z' w₁ w₂, crit_lt_iff_movers z z' w₁ w₂]
      · by_cases hm2 : Q.move w₂ 0 1
        · have hswapSet : ({w₁, w₂} : Set Code) = ({w₂, w₁} : Set Code) := Set.pair_comm w₁ w₂
          rw [hswapSet,
              two_codes_single_edge_iff_ordered z w₂ w₁ hne.symm Q hlt01 hnlt10 h00 h11 hm2 hm1,
              two_codes_single_edge_iff_ordered z' w₂ w₁ hne'.symm Q hlt01 hnlt10 h00 h11 hm2 hm1,
              act_crit_lt_iff_movers z z' w₂ w₁, crit_lt_iff_movers z z' w₂ w₁]
        · by_cases hb1 : Q.move w₁ 1 0
          · constructor <;>
            · rintro ⟨x, hlt, hmv⟩
              have hxlt : x 0 < x 1 := (hlt 0 1).mpr hlt01
              have h10 := (hmv w₁ (by simp) 1 0).mpr hb1
              exact False.elim ((hxlt.trans_le (self_le_act _ (x 1))).ne' h10)
          · by_cases hb2 : Q.move w₂ 1 0
            · constructor <;>
              · rintro ⟨x, hlt, hmv⟩
                have hxlt : x 0 < x 1 := (hlt 0 1).mpr hlt01
                have h10 := (hmv w₂ (by simp) 1 0).mpr hb2
                exact False.elim ((hxlt.trans_le (self_le_act _ (x 1))).ne' h10)
            · exact GeminiRecoverTwoPoints.two_invariant_of_no_edge z z'
                (Set.toFinite ({w₁, w₂} : Set Code)) Q
                (fun w hw => by rcases hw with rfl | rfl <;> assumption)
                (fun w hw => by rcases hw with rfl | rfl <;> assumption)
    by_cases h01 : P.lt 0 1
    · by_cases h10 : P.lt 1 0
      · constructor <;>
        · rintro ⟨x, hlt, _⟩
          exact False.elim (lt_asymm ((hlt 0 1).mpr h01) ((hlt 1 0).mpr h10))
      · exact ordered P h01 h10
    · by_cases h10 : P.lt 1 0
      · rw [← GeminiRecoverTwoPoints.observes_swap (z := z),
            ← GeminiRecoverTwoPoints.observes_swap (z := z')]
        exact ordered (GeminiRecoverTwoPoints.swapPattern P) h10 h01
      · exact GeminiRecoverTwoPoints.two_invariant_of_eq z z' ({w₁, w₂} : Set Code) P h01 h10

/-- **Exact All-`(r, n)` `Fin 2` Reduction for Iterated Right-Application Pairs**:
for any `r ≥ 1` and any codes `w₁, w₂ : Code`, full `Fin 2` invariance on
`{w₁, rightAppCode w₁ w₂ r}` holds iff `z` and `z'` agree on `Coinc (eval w₁) (eval w₂)`. -/
theorem two_invariant_pair_rightApp_iff_coinc
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) {r : ℕ} (hr : 1 ≤ r) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z ({w₁, rightAppCode w₁ w₂ r} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, rightAppCode w₁ w₂ r} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z w₂) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' w₂)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₁) ≠
      (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z (rightAppCode w₁ w₂ (r' + 1))) := by
    rw [eval_rightAppCode]
    exact (crit_app_ne_self _ _).symm
  rw [two_invariant_pair_of_crit_ne_iff_coinc z z' w₁ (rightAppCode w₁ w₂ (r' + 1)) hne,
      eval_rightAppCode, eval_rightAppCode,
      coinc_self_rightApp_iff, coinc_self_rightApp_iff]

/-- **Unconditional All-`(r, k, n)` `Fin 2` Invariance for `{w, rightApp w (compPow w k) r}`**. -/
theorem two_invariant_pair_rightApp_compPow
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (k : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({w, rightAppCode w (compPowCode w k) r} : Set Code) P ↔
      Observes (universeComp ho') z' ({w, rightAppCode w (compPowCode w k) r} : Set Code) P := by
  refine (two_invariant_pair_rightApp_iff_coinc z z' w (compPowCode w k) hr).mpr ?_ P
  rw [eval_compPowCode, eval_compPowCode, coinc_compPowMover_iff, coinc_compPowMover_iff]

/-- **Unconditional All-`(r, n)` `Fin 2` Invariance for `{w₁, rightApp w₁ (.comp w₁ u) r}`**
(zero critical-point hypotheses, zero stage bounds). -/
theorem two_invariant_pair_rightApp_comp_right
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ u : Code) {r : ℕ} (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({w₁, rightAppCode w₁ (.comp w₁ u) r} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, rightAppCode w₁ (.comp w₁ u) r} : Set Code) P := by
  refine (two_invariant_pair_rightApp_iff_coinc z z' w₁ (.comp w₁ u) hr).mpr ?_ P
  change Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
      ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z w₁)
        (RealizeQiSource.eval (universeComp ho) z u)) ↔
    Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
      ((universeComp ho').comp (RealizeQiSource.eval (universeComp ho') z' w₁)
        (RealizeQiSource.eval (universeComp ho') z' u))
  rw [coinc_comp_right_iff, coinc_comp_right_iff]
  exact crit_lt_iff_movers z z' w₁ u

/-- **Unconditional All-`(r, n)` `Fin 2` Invariance for `{w₁, rightApp w₁ (.comp u w₁) r}`**
(zero critical-point hypotheses, zero stage bounds). -/
theorem two_invariant_pair_rightApp_comp_left
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ u : Code) {r : ℕ} (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({w₁, rightAppCode w₁ (.comp u w₁) r} : Set Code) P ↔
      Observes (universeComp ho') z' ({w₁, rightAppCode w₁ (.comp u w₁) r} : Set Code) P := by
  refine (two_invariant_pair_rightApp_iff_coinc z z' w₁ (.comp u w₁) hr).mpr ?_ P
  change Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
      ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z u)
        (RealizeQiSource.eval (universeComp ho) z w₁)) ↔
    Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
      ((universeComp ho').comp (RealizeQiSource.eval (universeComp ho') z' u)
        (RealizeQiSource.eval (universeComp ho') z' w₁))
  rw [coinc_comp_left_iff, coinc_comp_left_iff]
  exact act_crit_lt_iff_movers z z' w₁ u

end IteratedRightAppFin2

end LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.observes_image_app_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.observes_image_appPrefixList_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.recover_image_app_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.recover_image_appPrefixList_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.recover_appPrefixList_pair_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.coinc_app_left_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.coinc_appList_left_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.coinc_self_app_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.coinc_self_rightApp_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_of_crit_ne_iff_coinc
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_rightApp_iff_coinc
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_rightApp_compPow
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_rightApp_comp_right
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel.two_invariant_pair_rightApp_comp_left

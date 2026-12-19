import LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Exact `< ε₀` Floor-Invariance of `STestAt r₀`,
# Unconditional Floor-`0` `< ε₀`-Stabilizing `.ask 0` Iteration (`StabAskEps0`),
# and Sharp `IncStage 0` / `threshA0` Boundaries

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStart`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerEps0Descent`:

- **Section 1 (Exact `< ε₀` Floor-Invariance of the `STestAt r₀` Tower):**
  Using `ConeDownSTowerAskObstructions.strAt_eq_sVal_of_lt_eps0`, proves for every `r₀ < eps0`:
  1. `sValAt_eq_sVal_of_lt_eps0`: `sValAt r₀ v = sVal v` and `sCofAt_iff_sCof_of_lt_eps0`: `SCofAt r₀ G a ↔ SCof G a`.
  2. `sGroundAt_R_iff_of_incStage`: for every globally strict operator family `G` (`∀ g, G g → IncStage 0 g`),
     `(sGroundAt r₀).R p t G ↔ sGround.R p t G`.
  3. `gBodiesAt_R_iff_of_gExt`: for every globally extensive body family `K` (`∀ c, K c → GExt c`),
     `(gBodiesAt r₀).R p t K ↔ gBodies.R p t K`.
  4. `stTAt_R_iff_of_lt_eps0`: for **every** stage `m : ℕ` and **every** `P : Fam (Tree (sig 2))`
     (with no side condition on `P`), `(stTAt r₀ m).R p t P ↔ (stT m).R p t P`.
  5. `sMultiAt_iff_of_lt_eps0` and `sStartAt_iff_of_lt_eps0`: `SMultiAt r₀ α T ↔ SMulti α T`
     and `SStartAt r₀ ↔ SStart`.
- **Section 2 (Unconditional Floor-`0` `< ε₀`-Stabilizing `.ask 0` Transfer):**
  For any branch family `f` that stabilizes to `T₀` from `q₀ < eps0` onward
  (`∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀`), proves
  unconditionally at floor `0`:
  - `sVal_ask_stab_eq_of_lt_eps0`: `sVal (.ask (newSlot (sig 0)) f) = sVal T₀`.
  - `gBodies_ask_stab_iff_of_lt_eps0`: exact `iff` transfer of `gBodies.R p t` on `pair (algsK 1).b K (one ·)`
    for any `GExt` family `K`.
  - `stT_ask_stab_iff_of_lt_eps0`: exact `iff` transfer of `(stT m).R p t` on
    `pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one ·)` for every stage `m` and any `P`.
  - Immediate floor-`0` `threshStepTree` corollaries (`gBodies_threshStep_of_lt_eps0`,
    `stT_threshStep_of_lt_eps0`, `multiStrongK_threshStep_orbit_of_lt_eps0`) without any
    `STestAskJoinEps0` hypothesis.
- **Section 3 (Inductive Class `StabAskEps0` — Arbitrarily Nested `.s`, `.lim`, and `< ε₀`-Stabilizing `.ask 0`):**
  Defines `StabAskEps0 r y` closing `.z`, `.s`, `.lim` (including limits whose thresholds are cofinal
  in `ε₀`, where no single `q₀ < ε₀` dominates the limit), and `< ε₀`-stabilizing `.ask (newSlot (sig 0))`.
  Proves unconditionally at floor `0`:
  - `stabAskEps0_of_askFree1`: every `AskFree1 y` satisfies `StabAskEps0 (evalM 1 y) y`.
  - `gBodies_of_stabAskEps0`: `gBodies.R p (t + ω ^ r) (pair (algsK 1).b K (one y))`.
  - `stT_of_stabAskEps0`: `(stT m).R p (t + ω ^ r) (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one y))`.
  - `multiStrongK_of_stabAskEps0_orbit`:
    `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ (ω ^ r))) (nodeF ((algsK 1).b (muK 1) y (pendingK 1 0)) .z .z)`.
  - Explicit cofinal-in-`ε₀` limit witness (`eps0CofinalLim`) showing the class strictly exceeds
    single-threshold `< ε₀` trees while attaining full floor-`0` strength.
- **Section 4 (Sharp Boundaries: Necessity of `IncStage 0` at `r₀ = 1 < ε₀` and `threshA0` Separation):**
  - `sGroundAt_one_not_sGround_without_incStage`: constructs `g₁ x := threshStepTree 1 (pendingK 1 0 x)`
    with `1 < eps0`, `(sGroundAt 1).R 0 0 (one g₁)`, and `¬ sGround.R 0 0 (one g₁)`, proving
    the `IncStage 0` hypothesis in `sGroundAt_R_iff_of_incStage` is strictly necessary.
  - `eps0_vs_threshA0_contrast`: juxtaposes exact floor-`0` invariance `sVal (threshStepTree q₀ T₀) = sVal T₀`
    and floor-`0` `MultiStrongK` orbit reflection for all `q₀ < eps0` against the `threshA0` ceiling
    `psiN 2 0 (sVal (threshStepTree threshA0 T₀)) ≤ threshA0 < psiN 2 0 (capN 2)`.
- **Section 5 (`R1Calculator` `< ε₀` Verification & `#print axioms`).**

Honest scope: this module does NOT prove `SStart`, `TopBridge 2 2`, `L 2 < H 5`, or `O ≤ Bheight`.
Every `StabAskEps0` tree has rank `r < ΩN 1` (since `AskFree1` and countable `.lim` stay countable),
so climbing past `ΩN 1` into `SStart` still requires `.ask 0` trees with thresholds above `ε₀`
(where `sValAt r₀` separates from `sVal`).
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerEps0Descent

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownStrMTest
open LogicUnity.CrossRepo.ConeDownLaneSTower
open LogicUnity.CrossRepo.ConeDownSTowerNodes
open LogicUnity.CrossRepo.ConeDownSTowerAskObstructions
open LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse
open LogicUnity.CrossRepo.ConeDownSTowerBandElimination
open LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownFamilyUnionJoin
open LogicUnity.CrossRepo.ConeDownTransfer2

private abbrev O := Ordinal.{0}

/-! ### Section 1: Exact `< ε₀` Floor-Invariance of the `STestAt r₀` Tower -/

section Eps0FloorInvariance

theorem sValAt_eq_sVal_of_lt_eps0 {r₀ : O} (hr₀ : r₀ < eps0) (v : Tree (sig 1)) :
    sValAt r₀ v = sVal v :=
  strAt_eq_sVal_of_lt_eps0 hr₀ v

theorem sCofAt_iff_sCof_of_lt_eps0 {r₀ : O} (hr₀ : r₀ < eps0) (G : Fam (U (sig 1))) (a : O) :
    SCofAt r₀ G a ↔ SCof G a := by
  simp only [SCofAt, SCof, sValAt_eq_sVal_of_lt_eps0 hr₀]

theorem incStageAtR_of_incStageAt_of_lt_eps0 {r₀ p : O} (hr₀ : r₀ < eps0) {g : U (sig 1)}
    (hg : IncStageAt p g) : IncStageAtR r₀ p g := by
  intro v hv ds c r x _ hx hc u hu
  rw [sValAt_eq_sVal_of_lt_eps0 hr₀] at hv
  exact hg hv ds c r x hx hc u hu

/-- Forward `< ε₀` transfer on `sGround`: holds for ALL families `G`. -/
theorem sGroundAt_R_of_sGround_of_lt_eps0 {r₀ p t : O} (hr₀ : r₀ < eps0) {G : Fam (U (sig 1))}
    (h : sGround.R p t G) : (sGroundAt r₀).R p t G := by
  refine ⟨fun g hg => incStageAtR_of_incStageAt_of_lt_eps0 hr₀ (h.1 hg), ?_, ?_⟩
  · intro g hg x hx hx_lt
    simp only [sValAt_eq_sVal_of_lt_eps0 hr₀] at hx hx_lt ⊢
    exact h.2.1 hg hx hx_lt
  · intro a pa ha_lt hcof
    exact h.2.2 pa ha_lt ((sCofAt_iff_sCof_of_lt_eps0 hr₀ G a).mp hcof)

/-- Backward `< ε₀` transfer on `sGround`: holds for every globally strict family `G`. -/
theorem sGround_R_of_sGroundAt_of_incStage {r₀ p t : O} (hr₀ : r₀ < eps0) {G : Fam (U (sig 1))}
    (hG : ∀ g, G g → IncStage 0 g) (h : (sGroundAt r₀).R p t G) : sGround.R p t G := by
  refine ⟨fun g hg => incStageAt_of_incStage (hG g hg), ?_, ?_⟩
  · intro g hg x hx hx_lt
    simp only [← sValAt_eq_sVal_of_lt_eps0 hr₀] at hx hx_lt ⊢
    exact h.2.1 hg hx hx_lt
  · intro a pa ha_lt hcof
    exact h.2.2 pa ha_lt ((sCofAt_iff_sCof_of_lt_eps0 hr₀ G a).mpr hcof)

/-- **Exact `< ε₀` floor-invariance of `sGroundAt r₀` on globally strict operator families.** -/
theorem sGroundAt_R_iff_of_incStage {r₀ p t : O} (hr₀ : r₀ < eps0) {G : Fam (U (sig 1))}
    (hG : ∀ g, G g → IncStage 0 g) :
    (sGroundAt r₀).R p t G ↔ sGround.R p t G :=
  ⟨sGround_R_of_sGroundAt_of_incStage hr₀ hG, sGroundAt_R_of_sGround_of_lt_eps0 hr₀⟩

/-- **Exact `< ε₀` floor-invariance of `gBodiesAt r₀` on globally extensive body families.** -/
theorem gBodiesAt_R_iff_of_gExt {r₀ p t : O} (hr₀ : r₀ < eps0) {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) :
    (gBodiesAt r₀).R p t K ↔ gBodies.R p t K := by
  have hpair_inc : ∀ {G : Fam (U (sig 1))}, (∀ g, G g → IncStage 0 g) →
      ∀ g', pair (fun g b => b g) G K g' → IncStage 0 g' := by
    rintro G hG _ ⟨g, hg, c, hc, rfl⟩
    exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hK c hc) (hG g hg)
  constructor
  · intro h q v G pq hG d
    exact (sGroundAt_R_iff_of_incStage hr₀ (hpair_inc hG)).mp
      (h pq hG ((sGroundAt_R_iff_of_incStage hr₀ hG).mpr d))
  · intro h q v G pq hG d
    exact (sGroundAt_R_iff_of_incStage hr₀ (hpair_inc hG)).mpr
      (h pq hG ((sGroundAt_R_iff_of_incStage hr₀ hG).mp d))

/-- **Exact `< ε₀` floor-invariance of `stTAt r₀ m` on ALL level-2 tree families `P` (zero side conditions).** -/
theorem stTAt_R_iff_of_lt_eps0 {r₀ : O} (hr₀ : r₀ < eps0) :
    ∀ (m : ℕ) (p t : O) (P : Fam (Tree (sig 2))),
      (stTAt r₀ m).R p t P ↔ (stT m).R p t P
  | 0, p, t, P => by
    have hpair_ext : ∀ {K : Fam (C (sig 1))}, (∀ c, K c → GExt c) →
        ∀ c', pair (readScoped (zeroK 1)) K P c' → GExt c' := by
      rintro K hK _ ⟨c, hc, T, _, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T
    constructor
    · intro h q v K pq hK d
      exact (gBodiesAt_R_iff_of_gExt hr₀ (hpair_ext hK)).mp
        (h pq hK ((gBodiesAt_R_iff_of_gExt hr₀ hK).mpr d))
    · intro h q v K pq hK d
      exact (gBodiesAt_R_iff_of_gExt hr₀ (hpair_ext hK)).mpr
        (h pq hK ((gBodiesAt_R_iff_of_gExt hr₀ hK).mp d))
  | m + 1, p, t, P => by
    constructor
    · intro h q v G pq d
      exact (stTAt_R_iff_of_lt_eps0 hr₀ m q (bill v t) _).mp
        (h pq ((stTAt_R_iff_of_lt_eps0 hr₀ m q v G).mpr d))
    · intro h q v G pq d
      exact (stTAt_R_iff_of_lt_eps0 hr₀ m q (bill v t) _).mpr
        (h pq ((stTAt_R_iff_of_lt_eps0 hr₀ m q v G).mp d))

/-- **Exact `< ε₀` floor-invariance of `SMultiAt r₀`.** -/
theorem sMultiAt_iff_of_lt_eps0 {r₀ : O} (hr₀ : r₀ < eps0) (α : O) (T : Tree (sig 2)) :
    SMultiAt r₀ α T ↔ SMulti α T :=
  forall_congr' fun m => stTAt_R_iff_of_lt_eps0 hr₀ m 0 α (one T)

/-- **Exact `< ε₀` floor-invariance of `SStartAt r₀`.** -/
theorem sStartAt_iff_of_lt_eps0 {r₀ : O} (hr₀ : r₀ < eps0) :
    SStartAt r₀ ↔ SStart :=
  sMultiAt_iff_of_lt_eps0 hr₀ (ΩN 2) .z

end Eps0FloorInvariance


/-! ### Section 2: Unconditional Floor-`0` `< ε₀`-Stabilizing `.ask (newSlot (sig 0))` Transfer -/

section Floor0AskStab

private theorem algsK_one_eq_local :
    algsK 1 = reqAlgs ⟨0, by simp [sig, extend]⟩
      ((canonEnv 1).R.liftReply ⟨0, by simp [sig, extend]⟩) (nodeAlgs (sig 1)) := by
  have halg : algsK 1 = (canonEnv 1).R.alg ⟨0, by simp [sig, extend]⟩ := rfl
  rw [halg, Ready.alg]
  have hform : (canonEnv 1).G.form ⟨0, by simp [sig, extend]⟩ = none := rfl
  split
  · rfl
  · rename_i j hj
    rw [hform] at hj
    exact absurd hj (by simp)

private theorem algsK_one_b_suc_local (c : C (sig 1)) (y : Tree (sig 1)) :
    (algsK 1).b c (.s y) = fun g x => .lim fun n => dy (fun e => (algsK 1).b e y) c n g x := by
  rw [algsK_one_eq_local]; rfl

private theorem algsK_one_b_lim_local (c : C (sig 1)) (f : ℕ → Tree (sig 1)) :
    (algsK 1).b c (.lim f) = fun g x => .lim fun n => (algsK 1).b c (f n) g x := by
  rw [algsK_one_eq_local]; rfl

private theorem algsK_one_b_ask_local (c : C (sig 1)) (i : Fin (sig 1).length)
    (f : (sig 1).get i → Tree (sig 1)) :
    (algsK 1).b c (.ask i f) = fun g x => .ask i (fun w => (algsK 1).b c (f w) g x) := by
  rw [algsK_one_eq_local]; rfl

private theorem innerAlgK_one_i_suc_local (d t : Tree (sig 2)) :
    (innerAlgK 1).i d (.s t) = .lim (dy (fun u => (innerAlgK 1).i u t) d) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_lim_local (d : Tree (sig 2)) (f : ℕ → Tree (sig 2)) :
    (innerAlgK 1).i d (.lim f) = .lim fun n => (innerAlgK 1).i d (f n) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_ask_local (d : Tree (sig 2)) (i : Fin (sig 2).length)
    (f : (sig 2).get i → Tree (sig 2)) :
    (innerAlgK 1).i d (.ask i f) = .ask i (fun w => (innerAlgK 1).i d (f w)) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

/-- `1 < ε₀`. -/
theorem one_lt_eps0 : (1 : O) < eps0 :=
  big eps0_E

/-- Zero is strictly below `ε₀`. -/
theorem zero_lt_eps0 : (0 : O) < eps0 :=
  zero_lt_one.trans one_lt_eps0

/-- Exact stage-0 equality for any level-1 `.ask (newSlot (sig 0))` tree that stabilizes to `T₀`
from `q₀` onward. -/
theorem evalStage_ask_stab_eq {q₀ : O}
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
    (ds : List (Tree (sig 1))) (c : C (sig 0)) (u : U (sig 0)) {w : Tree (sig 0)} (hw : q₀ ≤ evalM 0 w) :
    evalStage 0 ds c u (.ask (newSlot (sig 0)) f) w = evalStage 0 ds c u T₀ w := by
  rw [evalStage_ask_new, hstab w hw]

/-- Exact floor-`q₀` `sValAt` invariance for any `q₀`-stabilizing `.ask (newSlot (sig 0))` tree. -/
theorem sValAt_ask_stab_eq {q₀ : O}
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀) :
    sValAt q₀ (.ask (newSlot (sig 0)) f) = sValAt q₀ T₀ := by
  apply le_antisymm
  · apply sValAt_mono_stageRelAt
    intro w hw ds c r _ _ u _
    rw [evalStage_ask_stab_eq hstab ds c u hw]
  · apply sValAt_mono_stageRelAt
    intro w hw ds c r _ _ u _
    rw [evalStage_ask_stab_eq hstab ds c u hw]

/-- **Unconditional floor-`0` `sVal` invariance for `< ε₀`-stabilizing `.ask (newSlot (sig 0))`:**
for any `q₀ < eps0`, if `f` agrees with `T₀` on all level-0 inputs of rank `≥ q₀`, then
`sVal (.ask (newSlot (sig 0)) f) = sVal T₀`. -/
theorem sVal_ask_stab_eq_of_lt_eps0 {q₀ : O} (hq₀ : q₀ < eps0)
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀) :
    sVal (.ask (newSlot (sig 0)) f) = sVal T₀ := by
  rw [← sValAt_eq_sVal_of_lt_eps0 hq₀, ← sValAt_eq_sVal_of_lt_eps0 hq₀]
  exact sValAt_ask_stab_eq hstab

/-- Exact floor-`q₀` `gBodiesRelAt` equivalence (both directions) for `q₀`-stabilizing `.ask 0`. -/
theorem gBodiesRelAt_ask_stab_both {q₀ : O}
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
    (c : C (sig 1)) (x : Tree (sig 1)) :
    gBodiesRelAt q₀ x ((algsK 1).b c T₀) ((algsK 1).b c (.ask (newSlot (sig 0)) f)) ∧
    gBodiesRelAt q₀ x ((algsK 1).b c (.ask (newSlot (sig 0)) f)) ((algsK 1).b c T₀) := by
  constructor <;>
  · intro g _ _ w hw ds c₀ r _ _ u₀ _
    rw [algsK_one_b_ask_local]
    dsimp only
    rw [evalStage_ask_new, hstab w hw]

/-- Exact floor-`q₀` `sStageRelAt` equivalence (both directions) for `q₀`-stabilizing `.ask 0`. -/
theorem sStageRelAt_ask_stab_both {q₀ : O}
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
    (a : Tree (sig 2)) (x : Tree (sig 1)) :
    sStageRelAt q₀ x ((innerAlgK 1).i a (weaken T₀))
      ((innerAlgK 1).i a (weaken (.ask (newSlot (sig 0)) f))) ∧
    sStageRelAt q₀ x ((innerAlgK 1).i a (weaken (.ask (newSlot (sig 0)) f)))
      ((innerAlgK 1).i a (weaken T₀)) := by
  have heq : ∀ (ds : List (Tree (sig 2))) (c : C (sig 1)) (g : U (sig 1))
      (w : Tree (sig 0)), q₀ ≤ evalM 0 w →
      ∀ (ds₀ : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)),
      evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (.ask (newSlot (sig 0)) f))) x) w =
      evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken T₀)) x) w := by
    intro ds c g w hw ds₀ c₀ u₀
    have h1 : (innerAlgK 1).i a (weaken (.ask (newSlot (sig 0)) f)) =
        .ask (oldSlot (newSlot (sig 0))) fun u =>
          (innerAlgK 1).i a (weaken (f (cast (oldSlot_get (newSlot (sig 0))) u))) :=
      innerAlgK_one_i_ask_local a (oldSlot (newSlot (sig 0))) _
    rw [h1, evalStage_ask_old, evalStage_ask_new]
    dsimp only
    exact congrArg
      (fun t => evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((innerAlgK 1).i a (weaken t)) x) w)
      (by convert hstab w hw using 2; simp; exact cast_cast _ _ _)
  constructor
  · intro ds c _ g _ _ w hw ds₀ c₀ r _ _ u₀ _
    exact (congrArg (evalM 0) (heq ds c g w hw ds₀ c₀ u₀)).ge
  · intro ds c _ g _ _ w hw ds₀ c₀ r _ _ u₀ _
    exact (congrArg (evalM 0) (heq ds c g w hw ds₀ c₀ u₀)).le

/-- **Unconditional floor-`0` `gBodies` transfer for `< ε₀`-stabilizing `.ask (newSlot (sig 0))`:**
for any `q₀ < eps0`, `GExt` body family `K`, and `q₀`-stabilizing `f`, `gBodies.R p t` transfers
identically between `T₀` and `.ask (newSlot (sig 0)) f`. -/
theorem gBodies_ask_stab_iff_of_lt_eps0 {q₀ p t : O} (hq₀ : q₀ < eps0)
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
    {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c) :
    gBodies.R p t (pair (algsK 1).b K (one (.ask (newSlot (sig 0)) f))) ↔
    gBodies.R p t (pair (algsK 1).b K (one T₀)) := by
  have hK_ask : ∀ c, pair (algsK 1).b K (one (.ask (newSlot (sig 0)) f)) c → GExt c := by
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact extStage0_algsK_b_one (hK c hc) _
  have hK_T0 : ∀ c, pair (algsK 1).b K (one T₀) c → GExt c := by
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact extStage0_algsK_b_one (hK c hc) _
  rw [← gBodiesAt_R_iff_of_gExt hq₀ hK_ask, ← gBodiesAt_R_iff_of_gExt hq₀ hK_T0]
  constructor
  · intro h
    apply (gBodiesAt q₀).project h
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨(algsK 1).b c (.ask (newSlot (sig 0)) f), ⟨c, hc, _, rfl, rfl⟩,
      (gBodiesRelAt_ask_stab_both hstab c x).2⟩
  · intro h
    apply (gBodiesAt q₀).project h
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨(algsK 1).b c T₀, ⟨c, hc, _, rfl, rfl⟩,
      (gBodiesRelAt_ask_stab_both hstab c x).1⟩

/-- **Unconditional floor-`0` `stT m` transfer for `< ε₀`-stabilizing `.ask (newSlot (sig 0))`:**
for every stage `m : ℕ`, any `q₀ < eps0`, any level-2 family `P`, and any `q₀`-stabilizing `f`. -/
theorem stT_ask_stab_iff_of_lt_eps0 (m : ℕ) {q₀ p t : O} (hq₀ : q₀ < eps0)
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
    (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
    (P : Fam (Tree (sig 2))) :
    (stT m).R p t (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one (.ask (newSlot (sig 0)) f))) ↔
    (stT m).R p t (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one T₀)) := by
  rw [← stTAt_R_iff_of_lt_eps0 hq₀, ← stTAt_R_iff_of_lt_eps0 hq₀]
  constructor
  · intro h
    apply (stTAt q₀ m).project h
    rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
    exact ⟨(innerAlgK 1).i a (weaken (.ask (newSlot (sig 0)) f)), ⟨a, ha, _, rfl, rfl⟩, by
      rw [stTAt_r]; exact (sStageRelAt_ask_stab_both hstab a x).2⟩
  · intro h
    apply (stTAt q₀ m).project h
    rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
    exact ⟨(innerAlgK 1).i a (weaken T₀), ⟨a, ha, _, rfl, rfl⟩, by
      rw [stTAt_r]; exact (sStageRelAt_ask_stab_both hstab a x).1⟩

/-- `threshStepTree q₀ T₀` is a `q₀`-stabilizing `.ask (newSlot (sig 0))` tree. -/
theorem threshStepTree_stab (q₀ : O) (T₀ : Tree (sig 1)) :
    ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w →
      (@ite _ (evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) < q₀)
        (Classical.dec _) .z T₀) = T₀ := by
  intro w hw
  have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w) = w :=
    cast_cast _ _ w
  rw [if_neg (by rw [hcast]; exact not_lt.mpr hw)]

/-- **Floor-`0` `gBodies` iteration on `threshStepTree q₀ T₀` for every `q₀ < eps0`**
and every ask-free `T₀` (unconditional, no `STestAskJoinEps0` needed). -/
theorem gBodies_threshStep_of_lt_eps0 {q₀ p t : O} (hq₀ : q₀ < eps0)
    {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c) (d : gBodies.R p t K)
    {T₀ : Tree (sig 1)} (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    gBodies.R p (t + ω ^ evalM 1 T₀) (pair (algsK 1).b K (one (threshStepTree q₀ T₀))) := by
  have hK' : ∀ c, pair (algsK 1).b K (one (threshStepTree q₀ T₀)) c → GExt c := by
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact extStage0_algsK_b_one (hK c hc) _
  exact (gBodiesAt_R_iff_of_gExt hq₀ hK').mp
    (gBodiesAt_threshStep_of_askFree hK ((gBodiesAt_R_iff_of_gExt hq₀ hK).mpr d) haf)

/-- **Floor-`0` `stT m` iteration on `threshStepTree q₀ T₀` for every `q₀ < eps0`**
and every ask-free `T₀`. -/
theorem stT_threshStep_of_lt_eps0 (m : ℕ) {q₀ p t : O} (hq₀ : q₀ < eps0)
    {P : Fam (Tree (sig 2))} (d : (stT m).R p t P)
    {T₀ : Tree (sig 1)} (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    (stT m).R p (t + ω ^ evalM 1 T₀)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one (threshStepTree q₀ T₀))) :=
  (stTAt_R_iff_of_lt_eps0 hq₀ m p (t + ω ^ evalM 1 T₀) _).mp
    (stTAt_threshStep_of_askFree m ((stTAt_R_iff_of_lt_eps0 hq₀ m p t P).mpr d) haf)

/-- **Floor-`0` `MultiStrongK` orbit reflection for `threshStepTree q₀ T₀` at every `q₀ < eps0`**
and every ask-free `T₀`. -/
theorem multiStrongK_threshStep_orbit_of_lt_eps0 {q₀ : O} (hq₀ : q₀ < eps0)
    {T₀ : Tree (sig 1)} (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    MultiStrongK 2 0 (by omega)
      (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))
      (nodeF ((algsK 1).b (muK 1) (threshStepTree q₀ T₀) (pendingK 1 0)) .z .z) := by
  have h := multiStrongKAt_threshStep_orbit (q₀ := q₀) haf
  have hpsi_lt : psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)) < ΩN 2 := (psiN_spec 2 1 _).2.1
  rw [multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hpsi_lt] at h
  rw [strAt_eq_sVal_of_lt_eps0 hq₀] at h
  have h0 : MultiStrongKAt 2 0 (by omega) 0 (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))
      (nodeF ((algsK 1).b (muK 1) (threshStepTree q₀ T₀) (pendingK 1 0)) .z .z) := by
    rw [multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hpsi_lt,
      strAt_eq_sVal_of_lt_eps0 zero_lt_eps0]
    exact h
  exact (multiStrongKAt_zero_iff (N := 2) (k := 0) (by omega) _ _).mp h0

end Floor0AskStab


/-! ### Section 3: Inductive Class `StabAskEps0` — Arbitrarily Nested `.s`, `.lim`, and `< ε₀`-Stabilizing `.ask 0` -/

section StabAskEps0Class

/-- Inductive class of level-1 trees built from `.z`, `.s`, countable `.lim` (including limits
whose thresholds are cofinal in `ε₀`), and `< ε₀`-stabilizing `.ask (newSlot (sig 0))` nodes,
tagged with a guaranteed iteration rank `r : O`. -/
inductive StabAskEps0 : O → Tree (sig 1) → Prop
  | z : StabAskEps0 0 .z
  | s {r : O} {y : Tree (sig 1)} : StabAskEps0 r y → StabAskEps0 (r + 1) (.s y)
  | lim {r : O} {rs : ℕ → O} {f : ℕ → Tree (sig 1)}
      (hmem : ∀ n, StabAskEps0 (rs n) (f n))
      (hle : r ≤ ⨆ n : ℕ, rs (n + 1)) :
      StabAskEps0 r (.lim f)
  | ask_stab {r q₀ : O} (hq₀ : q₀ < eps0)
      {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)} {T₀ : Tree (sig 1)}
      (hstab : ∀ w : Tree (sig 0), q₀ ≤ evalM 0 w → f (cast (newSlot_get (sig 0)).symm w) = T₀)
      (hT₀ : StabAskEps0 r T₀) :
      StabAskEps0 r (.ask (newSlot (sig 0)) f)

/-- Every ask-free level-1 tree belongs to `StabAskEps0` at its full rank `evalM 1 y`. -/
theorem stabAskEps0_of_askFree1 {y : Tree (sig 1)} (haf : ConeDownSTowerNodes.AskFree1 y) :
    StabAskEps0 (evalM 1 y) y := by
  induction haf with
  | z =>
    rw [evalM_zero_tree]
    exact .z
  | s _ ih =>
    rw [evalM_succ_tree]
    exact .s ih
  | lim _ ih =>
    rw [evalM_lim_tree]
    exact .lim ih le_rfl

/-- `threshStepTree q₀ T₀` preserves `StabAskEps0 r` for every `q₀ < eps0`. -/
theorem stabAskEps0_threshStep {q₀ r : O} (hq₀ : q₀ < eps0) {T₀ : Tree (sig 1)}
    (hT₀ : StabAskEps0 r T₀) :
    StabAskEps0 r (threshStepTree q₀ T₀) :=
  .ask_stab hq₀ (threshStepTree_stab q₀ T₀) hT₀

/-- **Unconditional floor-`0` `gBodies` iteration on the entire inductive class `StabAskEps0`:**
for every `StabAskEps0 r y`, every `GExt` body family `K`, and every `gBodies.R p t K`,
`pair (algsK 1).b K (one y)` attains full floor-`0` strength `t + ω ^ r`. -/
theorem gBodies_of_stabAskEps0 {r : O} {y : Tree (sig 1)} (hy : StabAskEps0 r y) :
    ∀ {p t : O} {K : Fam (C (sig 1))}, (∀ c, K c → GExt c) → gBodies.R p t K →
      gBodies.R p (t + ω ^ r) (pair (algsK 1).b K (one y)) := by
  induction hy with
  | z =>
    intro p t K hK d
    rw [opow_zero]
    have hK' : ∀ c, pair (algsK 1).b K (one .z) c → GExt c := by
      rintro _ ⟨c, hc, _, rfl, rfl⟩
      exact extStage0_algsK_b_one (hK c hc) .z
    refine (gBodiesAt_R_iff_of_gExt zero_lt_eps0 hK').mp ?_
    refine sTestAt_mono_fam (gBodiesAt 0) ?_
      (gBodiesAt_nodes_zero 0 hK ((gBodiesAt_R_iff_of_gExt zero_lt_eps0 hK).mpr d))
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨c, hc, .z, trivial, rfl⟩
  | @s r y _ ih =>
    intro p t K hK d
    rw [opow_add_one]
    have hK_s : ∀ c, pair (algsK 1).b K (one (.s y)) c → GExt c := by
      rintro _ ⟨c, hc, _, rfl, rfl⟩
      exact extStage0_algsK_b_one (hK c hc) (.s y)
    refine (gBodiesAt_R_iff_of_gExt zero_lt_eps0 hK_s).mp ?_
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
        (gBodiesAt 0).R p (t + ω ^ r * (j : O)) H ∧
        ∀ c, K c → H ((fun e => (algsK 1).b e y)^[j] c) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, (gBodiesAt_R_iff_of_gExt zero_lt_eps0 hK).mpr d, fun _ hc => hc⟩
      | succ j ihj =>
        obtain ⟨H, hH_ext, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        have hH' : ∀ c, pair (algsK 1).b H (one y) c → GExt c := by
          rintro _ ⟨c', hc', w', _, rfl⟩
          exact extStage0_algsK_b_one (hH_ext c' hc') w'
        refine ⟨pair (algsK 1).b H (one y), hH',
          (gBodiesAt_R_iff_of_gExt zero_lt_eps0 hH').mpr
            (ih hH_ext ((gBodiesAt_R_iff_of_gExt zero_lt_eps0 hH_ext).mp rH)),
          fun c hc => ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨_, hH c hc, y, rfl, rfl⟩
    have sub (n : ℕ) : SPartAt 0 (gBodiesAt 0).r (gBodiesAt 0).R
        (pair (algsK 1).b K (one (.s y)))
        p (t + ω ^ r * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
      refine ⟨_, hH c hc, ?_⟩
      intro g _ _ w _ ds c₀ r₀ _ _ u₀ _
      rw [algsK_one_b_suc_local, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds c₀ u₀
          (dy (fun e => (algsK 1).b e y) c (j + 1) g x) w)) n
    refine (gBodiesAt 0).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos r omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < t + ω ^ r * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨p, pa, _, hj', sub j⟩
  | @lim r rs f _ hle ih =>
    intro p t K hK d
    have hK_lim : ∀ c, pair (algsK 1).b K (one (.lim f)) c → GExt c := by
      rintro _ ⟨c, hc, _, rfl, rfl⟩
      exact extStage0_algsK_b_one (hK c hc) (.lim f)
    refine (gBodiesAt_R_iff_of_gExt zero_lt_eps0 hK_lim).mp ?_
    have sub (n : ℕ) : SPartAt 0 (gBodiesAt 0).r (gBodiesAt 0).R
        (pair (algsK 1).b K (one (.lim f))) p (t + ω ^ rs (n + 1)) := by
      have hKn : ∀ c, pair (algsK 1).b K (one (f (n + 1))) c → GExt c := by
        rintro _ ⟨c, hc, _, rfl, rfl⟩
        exact extStage0_algsK_b_one (hK c hc) (f (n + 1))
      refine ⟨_, (gBodiesAt_R_iff_of_gExt zero_lt_eps0 hKn).mpr (ih (n + 1) hK d), ?_⟩
      rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
      refine ⟨(algsK 1).b c (f (n + 1)), ⟨c, hc, f (n + 1), rfl, rfl⟩, ?_⟩
      intro g _ _ w _ ds c₀ r₀ _ _ u₀ _
      rw [algsK_one_b_lim_local, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c (f (j + 1)) g x) w)) n
    refine (gBodiesAt 0).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    by_cases hex : ∃ n : ℕ, r ≤ rs (n + 1)
    · obtain ⟨n, hn⟩ := hex
      have hle' : t + ω ^ r ≤ t + ω ^ rs (n + 1) :=
        add_le_add le_rfl (opow_le_opow_right omega0_pos hn)
      exact ⟨p, pa, _, hz.trans_le hle', sub n⟩
    · push Not at hex
      have hr_pos : 0 < r := (zero_le (a := rs 1)).trans_lt (hex 0)
      obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hr_pos hz
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hy.trans_le hle)
      exact ⟨p, pa, _, b (rs (n + 1)) hn, sub n⟩
  | @ask_stab r q₀ hq₀ f T₀ hstab _ ih =>
    intro p t K hK d
    exact (gBodies_ask_stab_iff_of_lt_eps0 hq₀ hstab hK).mpr (ih hK d)

/-- **Unconditional floor-`0` `stT m` iteration on the entire inductive class `StabAskEps0`:**
for every `StabAskEps0 r y`, every stage `m : ℕ`, and every `(stT m).R p t P`. -/
theorem stT_of_stabAskEps0 {r : O} {y : Tree (sig 1)} (hy : StabAskEps0 r y) :
    ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))}, (stT m).R p t P →
      (stT m).R p (t + ω ^ r)
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one y)) := by
  induction hy with
  | z =>
    intro m p t P d
    rw [opow_zero]
    refine (stTAt_R_iff_of_lt_eps0 zero_lt_eps0 m p (t + 1) _).mp ?_
    refine sTestAt_mono_fam (stTAt 0 m) ?_
      (stTAt_nodes_zero 0 m ((stTAt_R_iff_of_lt_eps0 zero_lt_eps0 m p t P).mpr d))
    rintro _ ⟨a, ha, _, rfl, rfl⟩
    exact ⟨a, ha, .z, trivial, rfl⟩
  | @s r y _ ih =>
    intro m p t P d
    rw [opow_add_one]
    refine (stTAt_R_iff_of_lt_eps0 zero_lt_eps0 m p (t + ω ^ r * ω) _).mp ?_
    refine sRollAt (stTAt 0 m) (fun a u => (innerAlgK 1).i a (weaken u))
      ((stTAt_R_iff_of_lt_eps0 zero_lt_eps0 m p t P).mpr d)
      (opow_pos r omega0_pos)
      (fun h => (stTAt_R_iff_of_lt_eps0 zero_lt_eps0 m _ _ _).mpr
        (ih m ((stTAt_R_iff_of_lt_eps0 zero_lt_eps0 m _ _ _).mp h))) ?_
    rintro x _ _ ⟨a, ha, _, rfl, rfl⟩ n
    refine ⟨a, ha, y, rfl, ?_⟩
    rw [stTAt_r]
    intro ds c _ g _ _ w _ ds₀ c₀ r₀ _ _ u₀ _
    change evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken y)) a (n + 1)) x) w) ≤
      evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (.s (weaken y))) x) w)
    rw [innerAlgK_one_i_suc_local, evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken y)) a (j + 1)) x) w)) n
  | @lim r rs f _ hle ih =>
    intro m p t P d
    refine (stTAt_R_iff_of_lt_eps0 zero_lt_eps0 m p (t + ω ^ r) _).mp ?_
    have sub (n : ℕ) : SPartAt 0 (stTAt 0 m).r (stTAt 0 m).R
        (pair (fun a u => (innerAlgK 1).i a (weaken u)) P (one (.lim f)))
        p (t + ω ^ rs (n + 1)) := by
      refine ⟨_, (stTAt_R_iff_of_lt_eps0 zero_lt_eps0 m p (t + ω ^ rs (n + 1)) _).mpr
        (ih (n + 1) m d), ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨(innerAlgK 1).i a (weaken (f (n + 1))), ⟨a, ha, f (n + 1), rfl, rfl⟩, ?_⟩
      rw [stTAt_r]
      intro ds c _ g _ _ w _ ds₀ c₀ r₀ _ _ u₀ _
      change evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (n + 1)))) x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g ((innerAlgK 1).i a (.lim fun j => weaken (f j))) x) w)
      rw [innerAlgK_one_i_lim_local, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (j + 1)))) x) w)) n
    refine (stTAt 0 m).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    by_cases hex : ∃ n : ℕ, r ≤ rs (n + 1)
    · obtain ⟨n, hn⟩ := hex
      have hle' : t + ω ^ r ≤ t + ω ^ rs (n + 1) :=
        add_le_add le_rfl (opow_le_opow_right omega0_pos hn)
      exact ⟨p, pa, _, hz.trans_le hle', sub n⟩
    · push Not at hex
      have hr_pos : 0 < r := (zero_le (a := rs 1)).trans_lt (hex 0)
      obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hr_pos hz
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hy.trans_le hle)
      exact ⟨p, pa, _, b (rs (n + 1)) hn, sub n⟩
  | @ask_stab r q₀ hq₀ f T₀ hstab _ ih =>
    intro m p t P d
    exact (stT_ask_stab_iff_of_lt_eps0 m hq₀ hstab P).mpr (ih m d)

/-- **Unconditional floor-`0` orbit reflection for every `StabAskEps0 r y`:**
the level-1 orbit `nodeF ((algsK 1).b (muK 1) y (pendingK 1 0)) .z .z` attains
`MultiStrongK 2 0 _ (psiN 2 1 (ω ^ (ω ^ r)))`. -/
theorem multiStrongK_of_stabAskEps0_orbit {r : O} {y : Tree (sig 1)} (hy : StabAskEps0 r y) :
    MultiStrongK 2 0 (by omega)
      (psiN 2 1 (ω ^ (ω ^ r)))
      (nodeF ((algsK 1).b (muK 1) y (pendingK 1 0)) .z .z) := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hmu : gBodies.R 0 0 (one (muK 1)) :=
    (gBodiesAt_R_iff_of_gExt zero_lt_eps0 hK).mp (gBodiesAt_muK_one 0)
  have hb := gBodies_of_stabAskEps0 hy hK hmu
  rw [zero_add] at hb
  have hK' : ∀ c, pair (algsK 1).b (one (muK 1)) (one y) c → GExt c := by
    rintro _ ⟨c, hc, w', _, rfl⟩
    exact extStage0_algsK_b_one (hK c hc) w'
  have hb0 := (gBodiesAt_R_iff_of_gExt zero_lt_eps0 hK').mpr hb
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg : (sGroundAt 0).R 0 (bill 0 (ω ^ r))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (algsK 1).b (one (muK 1)) (one y))) :=
    hb0 le_rfl hG (sBaseAt_pendingK_zero 0)
  have hbill : bill 0 (ω ^ r) = ω ^ (ω ^ r) := by simp [bill]
  rw [hbill] at hg
  have hg1 : (sGroundAt 0).R 0 (ω ^ (ω ^ r))
      (one ((algsK 1).b (muK 1) y (pendingK 1 0))) := by
    apply (sGroundAt 0).project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) y,
      ⟨muK 1, rfl, y, rfl, rfl⟩, rfl⟩, (sGroundAt 0).refl x _⟩
  exact (multiStrongKAt_zero_iff (N := 2) (k := 0) (by omega) _ _).mp (sOrbit_reflectAt hg1)

/-! #### Explicit Cofinal-in-`ε₀` Limit Witness -/

/-- The `n`-th tower step `ω ↑↑ n` below `ε₀`. -/
noncomputable def eps0TowerStep (n : ℕ) : O := (fun x : O => ω ^ x)^[n] 0

theorem eps0TowerStep_lt_eps0 (n : ℕ) : eps0TowerStep n < eps0 := by
  induction n with
  | zero => exact zero_lt_eps0
  | succ k ih =>
    rw [eps0TowerStep, Function.iterate_succ_apply']
    exact pow eps0_E ih

theorem iSup_eps0TowerStep_eq_eps0 : (⨆ n : ℕ, eps0TowerStep n) = eps0 := by
  apply le_antisymm
  · exact ciSup_le fun n => (eps0TowerStep_lt_eps0 n).le
  · apply Ordinal.nfp_le
    intro n
    exact Ordinal.le_iSup eps0TowerStep n

/-- Explicit `.lim` tree whose `n`-th branch is `threshStepTree (ω ↑↑ n) (T n)`, so its
level-0 thresholds are cofinal in `ε₀` (no single `q₀ < ε₀` dominates all branches),
yet it belongs to `StabAskEps0` and attains full floor-`0` strength. -/
noncomputable def eps0CofinalLim (T : ℕ → Tree (sig 1)) : Tree (sig 1) :=
  .lim fun n => threshStepTree (eps0TowerStep n) (T n)

theorem stabAskEps0_eps0CofinalLim {rs : ℕ → O} {T : ℕ → Tree (sig 1)}
    (hT : ∀ n, StabAskEps0 (rs n) (T n)) :
    StabAskEps0 (⨆ n : ℕ, rs (n + 1)) (eps0CofinalLim T) :=
  .lim (fun n => stabAskEps0_threshStep (eps0TowerStep_lt_eps0 n) (hT n)) le_rfl

theorem multiStrongK_eps0CofinalLim_orbit {rs : ℕ → O} {T : ℕ → Tree (sig 1)}
    (hT : ∀ n, StabAskEps0 (rs n) (T n)) :
    MultiStrongK 2 0 (by omega)
      (psiN 2 1 (ω ^ (ω ^ (⨆ n : ℕ, rs (n + 1)))))
      (nodeF ((algsK 1).b (muK 1) (eps0CofinalLim T) (pendingK 1 0)) .z .z) :=
  multiStrongK_of_stabAskEps0_orbit (stabAskEps0_eps0CofinalLim hT)

end StabAskEps0Class


/-! ### Section 4: Sharp Boundaries — Necessity of `IncStage 0` at `r₀ = 1 < ε₀` and `threshA0` Contrast -/

section SharpBoundaries

/-- Level-1 operator that collapses to `.z` at level-0 inputs `< 1` and agrees with
`pendingK 1 0` at all level-0 inputs `≥ 1`. -/
noncomputable def collapsedPending1 : U (sig 1) :=
  fun x => threshStepTree 1 (pendingK 1 0 x)

/-- **Sharp necessity of `IncStage 0` in `sGroundAt_R_iff_of_incStage`:**
even at floor `r₀ = 1 < ε₀`, `collapsedPending1` satisfies `(sGroundAt 1).R 0 0 (one collapsedPending1)`
while failing `sGround.R 0 0 (one collapsedPending1)` because it collapses to `.z` at `w = .z`. -/
theorem sGroundAt_one_not_sGround_without_incStage :
    (1 : O) < eps0 ∧
    (sGroundAt 1).R 0 0 (one collapsedPending1) ∧
    ¬ sGround.R 0 0 (one collapsedPending1) := by
  refine ⟨one_lt_eps0, ?_, ?_⟩
  · have hbase := sBaseAt_pendingK_zero 1
    have hEqAt1 : ∀ (x : Tree (sig 1)) (ds : List (Tree (sig 1))) (c : C (sig 0)) (u : U (sig 0))
        (w : Tree (sig 0)), (1 : O) ≤ evalM 0 w →
        evalStage 0 ds c u (collapsedPending1 x) w = evalStage 0 ds c u (pendingK 1 0 x) w := by
      intro x ds c u w hw
      exact evalStage_ask_stab_eq (threshStepTree_stab 1 (pendingK 1 0 x)) ds c u hw
    have hsValEq : ∀ x : Tree (sig 1), sValAt 1 (collapsedPending1 x) = sValAt 1 (pendingK 1 0 x) :=
      fun x => sValAt_ask_stab_eq (threshStepTree_stab 1 (pendingK 1 0 x))
    refine ⟨?_, ?_, ?_⟩
    · rintro _ rfl v hv ds c r x hx1 hx hc u hu
      rw [hEqAt1 v ds c u x hx1]
      exact hbase.1 rfl hv ds c r x hx1 hx hc u hu
    · rintro _ rfl x hx hx_lt
      rw [hsValEq x]
      exact hbase.2.1 rfl hx hx_lt
    · intro a pa ha_lt hcof
      have hcof' : SCofAt 1 (one (pendingK 1 0)) a := by
        intro y hy
        obtain ⟨_, rfl, x, hx, hlt⟩ := hcof y hy
        rw [hsValEq x] at hlt
        exact ⟨pendingK 1 0, rfl, x, hx, hlt⟩
      exact hbase.2.2 pa ha_lt hcof'
  · intro h
    have hinc : IncStageAt 0 collapsedPending1 := h.1 rfl
    let c₀ : C (sig 0) := fun u x => Tree.s (u x)
    have hExt : ExtC 0 0 c₀ := fun _ _ u _ x _ => by
      rw [evalM_succ_tree]
      exact lt_add_one _
    have hInc : IncK 0 0 Tree.s := fun x _ => by
      rw [evalM_succ_tree]
      exact lt_add_one _
    have hlt := hinc (v := Tree.z) (zero_le (a := _))
      (ds := []) (c := c₀) (r := 0) (x := Tree.z)
      (zero_le (a := _)) hExt (u := Tree.s) hInc
    have hzero : evalStage 0 [] c₀ Tree.s (collapsedPending1 Tree.z) Tree.z =
        evalStage 0 [] c₀ Tree.s Tree.z Tree.z := by
      rw [collapsedPending1, threshStepTree, evalStage_ask_new]
      have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm (Tree.z : Tree (sig 0))) = Tree.z :=
        cast_cast _ _ Tree.z
      have hlt01 : evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm (Tree.z : Tree (sig 0)))) < (1 : O) := by
        rw [hcast, evalM_zero_tree]
        exact zero_lt_one
      exact congrArg (fun t => evalStage 0 [] c₀ Tree.s t Tree.z) (if_pos hlt01)
    rw [hzero] at hlt
    exact lt_irrefl _ hlt

/-- **Sharp `q₀ < ε₀` vs `q₀ = threshA0` phase transition at floor `0`:**
for any ask-free `T₀ : Tree (sig 1)` and any `q₀ < eps0`:
1. at `q₀ < eps0`, `sVal (threshStepTree q₀ T₀) = sVal T₀` and the floor-`0` orbit attains
   `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))`, whereas
2. at `threshA0`, `psiN 2 0 (sVal (threshStepTree threshA0 T₀)) ≤ threshA0 < psiN 2 0 (capN 2)`. -/
theorem eps0_vs_threshA0_contrast {q₀ : O} (hq₀ : q₀ < eps0)
    {T₀ : Tree (sig 1)} (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    sVal (threshStepTree q₀ T₀) = sVal T₀ ∧
    MultiStrongK 2 0 (by omega)
      (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))
      (nodeF ((algsK 1).b (muK 1) (threshStepTree q₀ T₀) (pendingK 1 0)) .z .z) ∧
    psiN 2 0 (sVal (threshStepTree threshA0 T₀)) ≤ threshA0 ∧
    threshA0 < psiN 2 0 (capN 2) := by
  have hsep := threshA0_floor_separation haf
  refine ⟨sVal_ask_stab_eq_of_lt_eps0 hq₀ (threshStepTree_stab q₀ T₀),
    multiStrongK_threshStep_orbit_of_lt_eps0 hq₀ haf, ?_, hsep.2.2.2⟩
  simpa [sValAt_zero_eq_sVal] using hsep.2.2.1

end SharpBoundaries


/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks & Axiom Audit -/

section R1Checks

theorem r1_cone_down_stower_eps0_descent_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.endpoint (ONote.add ONote.omega ONote.omega) =
      ONote.add (ONote.add ONote.omega ONote.omega) (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end R1Checks

#print axioms sValAt_eq_sVal_of_lt_eps0
#print axioms sGroundAt_R_iff_of_incStage
#print axioms gBodiesAt_R_iff_of_gExt
#print axioms stTAt_R_iff_of_lt_eps0
#print axioms sMultiAt_iff_of_lt_eps0
#print axioms sStartAt_iff_of_lt_eps0
#print axioms sVal_ask_stab_eq_of_lt_eps0
#print axioms gBodies_ask_stab_iff_of_lt_eps0
#print axioms stT_ask_stab_iff_of_lt_eps0
#print axioms gBodies_threshStep_of_lt_eps0
#print axioms stT_threshStep_of_lt_eps0
#print axioms multiStrongK_threshStep_orbit_of_lt_eps0
#print axioms stabAskEps0_of_askFree1
#print axioms gBodies_of_stabAskEps0
#print axioms stT_of_stabAskEps0
#print axioms multiStrongK_of_stabAskEps0_orbit
#print axioms multiStrongK_eps0CofinalLim_orbit
#print axioms sGroundAt_one_not_sGround_without_incStage
#print axioms eps0_vs_threshA0_contrast
#print axioms r1_cone_down_stower_eps0_descent_check

end LogicUnity.CrossRepo.ConeDownSTowerEps0Descent

import LogicUnity.CrossRepo.ConeDownLaneSTower
import LogicUnity.CrossRepo.ConeDownSTowerNodes
import LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse
import LogicUnity.CrossRepo.ConeDownSTowerBandElimination
import LogicUnity.CrossRepo.ConeDownFamilyUnionJoin
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Level-0 Floor-Indexed `STestAt r₀` Tower,
# `sOrbit_reflectAt`, Union Closure, and Floor-Preserving `.ask 0` Iteration

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStart`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed`:

- **Section 1 (`sValAt r₀` and `STestAt r₀`):**
  Generalizes `sVal` and `STest` to an arbitrary level-0 floor `r₀ : Ordinal.{0}` via
  `sValAt r₀ v := strAt 2 0 (by omega) r₀ v`, proving exact `r₀ = 0` identity, `stageRelAt 0 r₀`
  monotonicity, `seedK 1` self-billing, exact invariance `sValAt q₀ (threshStepTree q₀ T₀) = sValAt q₀ T₀`,
  and the full `STestAt r₀` combinators (`project`, `weaken`, `sPromoteAt`, `sRollAt`, `sRiseAt`).
- **Section 2 (Grounded Tower `sGroundAt r₀`, `gBodiesAt r₀`, `stTAt r₀ m`, `≤ Ω₁` Collapse, and `r₀ = 0` Agreement):**
  Builds the complete level-0 floor-indexed tower `sGroundAt r₀`, `gBodiesAt r₀`, `stageSAt r₀ m` /
  `stTAt r₀ m`, `SMultiAt r₀`, and `SStartAt r₀`; proves exact `≤ Ω₁` level-1 floor-collapse at
  every `r₀` and exact `iff` agreement with `ConeDownLaneSTower` at `r₀ = 0` (`SStartAt 0 ↔ SStart`).
- **Section 3 (Binary & Finite Union Closure at Every `r₀`):**
  Proves `sCofAt_union_iff` by pigeonhole and lifts empty, binary, and `Finset` union closure
  through `sGroundAt r₀`, `gBodiesAt r₀`, and `stTAt r₀ m` for every `r₀` and `m`.
- **Section 4 (Base Rankings, `sOrbit_reflectAt r₀`, and `SStartAt r₀` Bridge):**
  Proves `sBaseAt_seedK_one`, `sBaseAt_pendingK_zero`, `sBaseAt_nodeF_zero`, `gBodiesAt_muK_one`,
  `sOrbit_reflectAt r₀`, `sMultiAt_boost`, `sMultiAt_tower`, `sLiftGAt_pendingK_of_nodeF`,
  `multiStrongKAt_pendingK_of_sStartAt`, and `level_two_of_sStartAt_zero`.
- **Section 5 (Floor-Preserving `.ask 0` Dominance & Unconditional `threshStepTree` Iteration):**
  Proves unconditional ask-free iteration for `gBodiesAt r₀` and `stTAt r₀ m` at every `r₀`,
  exact floor-preserving `.ask (newSlot (sig 0))` transfer for `gBodiesRelAt q₀` and `sStageRelAt q₀`,
  and unconditional ZFC iteration on `threshStepTree q₀ T₀` at floor `r₀ = q₀` (yielding
  `MultiStrongKAt 2 0 _ q₀ (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))` on its `nodeF` orbit, paired at
  `q₀ = threshA0` with the floor-`0` cap `psiN 2 0 (sValAt 0 ...) ≤ threshA0`), showing that the
  `STestAskJoin'` leak of `ConeDownSTowerBandElimination` comes solely from dropping the level-0 floor.
- **Section 6 (`R1Calculator` `< ε₀` Verification & `#print axioms`).**

Honest scope: this module does NOT prove `SStart`, `SStartAt 0`, `TopBridge 2 2`, `L 2 < H 5`, or
`O ≤ Bheight`. Also `sGroundAt r₀` is not naively monotone in `r₀` (because `SCofAt r₀` uses
`sValAt r₀`, which increases with `r₀`), so bridging from `r₀ > 0` down to `r₀ = 0` remains open.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed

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
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownFamilyUnionJoin
open LogicUnity.CrossRepo.ConeDownTransfer2

private abbrev O := Ordinal.{0}
private abbrev AF1 := ConeDownSTowerAskObstructions.AskFree1

/-! ### Section 1: `sValAt r₀` and Floor-Indexed `STestAt r₀` Architecture -/

section SValAtAndSTestAt

/-- Level-0 floor-indexed supremum strength on `Tree (sig 1)` at `N = 2`. -/
noncomputable abbrev sValAt (r₀ : O) (v : Tree (sig 1)) : O :=
  strAt 2 0 (by omega) r₀ v

theorem sValAt_zero_eq_sVal (v : Tree (sig 1)) : sValAt 0 v = sVal v := rfl

theorem sValAt_le_omegaN (r₀ : O) (v : Tree (sig 1)) : sValAt r₀ v ≤ ΩN 2 :=
  strAt_le_omegaN (N := 2) (k := 0) (by omega) r₀ v

theorem omegaN_one_le_sValAt (r₀ : O) (v : Tree (sig 1)) : ΩN 1 ≤ sValAt r₀ v :=
  omegaN_succ_le_strAt (N := 2) (k := 0) (by omega) r₀ v

theorem sValAt_mono_r {r₀ r₁ : O} (hr : r₀ ≤ r₁) (v : Tree (sig 1)) :
    sValAt r₀ v ≤ sValAt r₁ v :=
  strAt_mono_q (N := 2) (k := 0) (by omega) hr v

/-- Floor-indexed `stageRelAt 0 r₀` monotonicity of `sValAt r₀`. -/
theorem sValAt_mono_stageRelAt {r₀ : O} {v₁ v₂ : Tree (sig 1)}
    (h : stageRelAt 0 r₀ v₁ v₂) : sValAt r₀ v₁ ≤ sValAt r₀ v₂ := by
  refine csSup_le' fun γ ⟨hγ, h1⟩ => ?_
  refine le_csSup ⟨ΩN 2, fun _ h' => h'.1.le⟩ ⟨hγ, ?_⟩
  refine multiStrongKF_project h1 ?_
  rintro x hx _ rfl
  exact ⟨v₁, rfl, h x hx⟩

/-- Self-billing lower bound for `seedK 1` at any level-0 floor `r₀`. -/
theorem sValAt_seedK_ge {r₀ : O} {x : Tree (sig 1)} (hx : sValAt r₀ x < ΩN 2) :
    bill (sValAt r₀ x) (sValAt r₀ x) ≤ sValAt r₀ (seedK 1 x) := by
  have hb : bill (sValAt r₀ x) (sValAt r₀ x) < ΩN 2 :=
    plus (omegaN_succ_E 1) hx (pow (omegaN_succ_E 1) hx)
  have h1 := strAtF_algsK_i_ge (N := 2) (k := 0) (by omega) (p := r₀) (P := one x) (Q := one x) hb
  refine h1.trans (strAtF_antitone (N := 2) (k := 0) (by omega) r₀ ?_)
  rintro _ rfl
  exact ⟨x, rfl, x, rfl, rfl⟩

/-- Exact `sValAt q₀` invariance of `threshStepTree q₀ T₀` at its own floor `q₀`. -/
theorem stageRelAt_threshStep_iff (q₀ : O) (T₀ : Tree (sig 1)) :
    stageRelAt 0 q₀ T₀ (threshStepTree q₀ T₀) ∧ stageRelAt 0 q₀ (threshStepTree q₀ T₀) T₀ := by
  have heq : ∀ x : Tree (sig 0), q₀ ≤ evalM 0 x →
      ∀ (ds : List (Tree (sig 1))) (c : C (sig 0)) (u : U (sig 0)),
        evalStage 0 ds c u (threshStepTree q₀ T₀) x = evalStage 0 ds c u T₀ x := by
    intro x hx ds c u
    dsimp only [threshStepTree]
    rw [evalStage_ask_new]
    have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x) = x :=
      cast_cast _ _ x
    have hnot : ¬ evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x)) < q₀ := by
      rw [hcast]; exact not_lt.mpr hx
    change evalStage 0 ds c u (@ite _ (evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x)) < q₀)
      (Classical.dec _) .z T₀) x = evalStage 0 ds c u T₀ x
    rw [if_neg hnot]
  exact ⟨fun x hx ds c _ _ _ u _ => (congrArg (evalM 0) (heq x hx ds c u)).ge,
         fun x hx ds c _ _ _ u _ => (congrArg (evalM 0) (heq x hx ds c u)).le⟩

theorem sValAt_threshStep_eq (q₀ : O) (T₀ : Tree (sig 1)) :
    sValAt q₀ (threshStepTree q₀ T₀) = sValAt q₀ T₀ :=
  le_antisymm
    (sValAt_mono_stageRelAt (stageRelAt_threshStep_iff q₀ T₀).2)
    (sValAt_mono_stageRelAt (stageRelAt_threshStep_iff q₀ T₀).1)

def SDropAt (r₀ : O) {α : Type} (r : SRel α) (p : O) (P L : Fam α) : Prop :=
  ∀ ⦃x : Tree (sig 1)⦄, p ≤ sValAt r₀ x → ∀ ⦃v⦄, P v → ∃ u, L u ∧ r x u v

def SPartAt (r₀ : O) {α : Type} (r : SRel α) (R : Check α) (P : Fam α) (q w : O) : Prop :=
  ∃ L, R q w L ∧ SDropAt r₀ r q P L

/-- Level-1 test structure indexed by level-0 floor `r₀ : O`, using `sValAt r₀` in place of `sVal`. -/
structure STestAt (r₀ : O) (α : Type) where
  r : SRel α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, SPartAt r₀ r R P b w) →
    (∀ a, E a → p < a → a < ΩN 2 → ∀ z < t, GenHull [baseN 2] (fsN 2 1) a z →
      ∃ q < a, ∃ w, z < w ∧ SPartAt r₀ r R P q w) → R p t P

theorem STestAt.project {r₀ : O} {α : Type} (A : STestAt r₀ α) {p t : O} {P Q : Fam α}
    (d : A.R p t P) (l : SDropAt r₀ A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem STestAt.weaken {r₀ : O} {α : Type} (A : STestAt r₀ α) {p q t w : O} {P : Fam α}
    (d : A.R p t P) (h : p ≤ q) (hw : w ≤ t) : A.R q w P := by
  have u : SPartAt r₀ A.r A.R P p t := ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ _ z _ => ⟨p, h.trans_lt l, t, z.trans_le hw, u⟩

def SLiftAt {r₀ : O} {α β : Type} (A : STestAt r₀ α) (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def sPromoteAt {r₀ : O} {α β : Type} (A : STestAt r₀ α) (op : α → β → α)
    (r : SRel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : STestAt r₀ β where
  r := r
  refl := re
  R := SLiftAt A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : SPartAt r₀ r (SLiftAt A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPartAt r₀ A.r A.R (pair op G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (A.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine A.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c ht v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Rolling iteration (`2^(n+1)` steps) for any `STestAt r₀`. -/
theorem sRollAt {r₀ : O} {α β : Type} (A : STestAt r₀ α) (op : α → β → α)
    {p t w : O} {P Q : Fam α} {L : Fam β}
    (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L))
    (sel : ∀ ⦃x : Tree (sig 1)⦄, p ≤ sValAt r₀ x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g (n + 1)) v) : A.R p (t + w * ω) Q := by
  have aux (j : ℕ) : ∃ H, A.R p (t + w * (j : O)) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨P, d, fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H, r, h⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, step r, fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨_, h g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : SPartAt r₀ A.r A.R Q p (t + w * ((2 ^ (n + 1) : ℕ) : O)) := by
    obtain ⟨H, r, h⟩ := aux (2 ^ (n + 1))
    refine ⟨H, r, fun x hx v hv => ?_⟩
    obtain ⟨g, hg, b, hb, l⟩ := sel hx hv n
    exact ⟨_, h g hg b hb, l⟩
  refine A.join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  have hnorm := (isNormal_add_right t).comp (isNormal_mul_right u)
  obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
  have hj' : z < t + w * ((2 ^ (j + 1) : ℕ) : O) :=
    hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
  exact ⟨p, pa, _, hj', sub j⟩

/-- Successor lift rule (`t ↦ t + 1`) for `SLiftAt`. -/
theorem sRiseAt {r₀ : O} {α β : Type} (A : STestAt r₀ α) (op : α → β → α) (s : β → β)
    {p t : O} {L : Fam β}
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g (n + 1)) (op g (s b)))
    (d : SLiftAt A op p t L) : SLiftAt A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [bill, opow_add_one]
  refine sRollAt A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

end SValAtAndSTestAt


/-! ### Section 2: Floor-Indexed `STestAt` Tower (`sGroundAt`, `gBodiesAt`, `stTAt m`, `SStartAt`),
`≤ Ω₁` Floor-Collapse, and Exact `r₀ = 0` Agreement -/

section FloorIndexedTower

/-- Level-0 floor-indexed ground comparison of level-1 operators at `x`: compares outputs
under `stageRelAt 0 r₀`, i.e., for all level-0 inputs `w` with `r₀ ≤ evalM 0 w`. -/
def sGroundRelAt (r₀ : O) (x : Tree (sig 1)) (g f : U (sig 1)) : Prop :=
  stageRelAt 0 r₀ (g x) (f x)

theorem sGroundRelAt_refl (r₀ : O) (x : Tree (sig 1)) (g : U (sig 1)) :
    sGroundRelAt r₀ x g g :=
  fun _ _ _ _ _ _ _ _ _ => le_rfl

theorem sGroundRelAt_trans {r₀ : O} {x : Tree (sig 1)} {g₁ g₂ g₃ : U (sig 1)}
    (h₁ : sGroundRelAt r₀ x g₁ g₂) (h₂ : sGroundRelAt r₀ x g₂ g₃) :
    sGroundRelAt r₀ x g₁ g₃ :=
  fun w hw ds c r hr hc u hu => (h₁ w hw ds c r hr hc u hu).trans (h₂ w hw ds c r hr hc u hu)

theorem sGroundRelAt_zero_iff (x : Tree (sig 1)) (g f : U (sig 1)) :
    sGroundRelAt 0 x g f ↔ sGroundRel x g f :=
  ⟨fun h w => h w (zero_le (a := _)), fun h w _ => h w⟩

/-- Floor-indexed `evalStage 0`-strictness on `U (sig 1)` above level-0 floor `r₀`:
`g` strictly advances `evalStage 0` at every input `v : Tree (sig 1)` with `p ≤ sValAt r₀ v`
and every level-0 input `x : Tree (sig 0)` with `r₀ ≤ evalM 0 x`. -/
def IncStageAtR (r₀ p : O) (g : U (sig 1)) : Prop :=
  ∀ ⦃v : Tree (sig 1)⦄, p ≤ sValAt r₀ v →
  ∀ (ds : List (Tree (sig 1))) (c : C (sig 0)) (r : O) (x : Tree (sig 0)),
    r₀ ≤ evalM 0 x → r ≤ evalM 0 x → ExtC 0 r c → ∀ (u : U (sig 0)), IncK 0 r u →
    evalM 0 (evalStage 0 ds c u v x) < evalM 0 (evalStage 0 ds c u (g v) x)

theorem incStageAtR_of_incStage {r₀ p : O} {g : U (sig 1)} (hg : IncStage 0 g) :
    IncStageAtR r₀ p g :=
  fun v _ ds c r x _ hx hc u hu => hg ds c r x hx hc u hu v

theorem incStageAtR_mono {r₀ p q : O} (hpq : p ≤ q) {g : U (sig 1)}
    (hg : IncStageAtR r₀ p g) : IncStageAtR r₀ q g :=
  fun _ hv => hg (hpq.trans hv)

theorem sValAt_le_of_incStageAtR {r₀ p : O} {g : U (sig 1)} (hg : IncStageAtR r₀ p g)
    {v : Tree (sig 1)} (hv : p ≤ sValAt r₀ v) : sValAt r₀ v ≤ sValAt r₀ (g v) :=
  sValAt_mono_stageRelAt fun x hx0 ds c r hx hc u hu => (hg hv ds c r x hx0 hx hc u hu).le

theorem incStageAtR_zero_iff (p : O) (g : U (sig 1)) :
    IncStageAtR 0 p g ↔ IncStageAt p g := by
  constructor
  · intro h v hv ds c r x hx hc u hu
    exact h (by rwa [sValAt_zero_eq_sVal]) ds c r x (zero_le (a := _)) hx hc u hu
  · intro h v hv ds c r x _ hx hc u hu
    exact h (by rwa [← sValAt_zero_eq_sVal]) ds c r x hx hc u hu

/-- Cofinality of an operator family `G` below `a` under the level-0 floor `r₀`. -/
def SCofAt (r₀ : O) (G : Fam (U (sig 1))) (a : O) : Prop :=
  ∀ y < a, ∃ g, G g ∧ ∃ x : Tree (sig 1), y ≤ sValAt r₀ x ∧ sValAt r₀ (g x) < a

theorem sCofAt_zero_iff (G : Fam (U (sig 1))) (a : O) :
    SCofAt 0 G a ↔ SCof G a := by
  simp only [SCofAt, SCof, sValAt_zero_eq_sVal]

/-- Base test `SBaseAt r₀ p t G` on `U (sig 1)` measured by `sValAt r₀`. -/
def SBaseAt (r₀ : O) : Check (U (sig 1)) := fun p t G =>
  (∀ ⦃g⦄, G g → IncStageAtR r₀ p g) ∧
  (∀ ⦃g⦄, G g → ∀ ⦃x : Tree (sig 1)⦄, p ≤ sValAt r₀ x → sValAt r₀ x < ΩN 2 →
    sValAt r₀ x < sValAt r₀ (g x)) ∧
  ∀ ⦃a⦄, p < a → a < ΩN 2 → SCofAt r₀ G a → GenReflect [baseN 2] (fsN 2 1) a t

theorem sBaseAt_zero_iff (p t : O) (G : Fam (U (sig 1))) :
    SBaseAt 0 p t G ↔ SBase p t G := by
  simp only [SBaseAt, SBase, incStageAtR_zero_iff, sCofAt_zero_iff, sValAt_zero_eq_sVal]

/-- Ground `STestAt r₀` on `U (sig 1)` measured by `sValAt r₀`. -/
def sGroundAt (r₀ : O) : STestAt r₀ (U (sig 1)) where
  r := sGroundRelAt r₀
  refl := sGroundRelAt_refl r₀
  R := SBaseAt r₀
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    refine ⟨?_, ?_, ?_⟩
    · intro g hg v hv ds c r x hx0 hx hc u₀ hu₀
      obtain ⟨w, hw, hle⟩ := s (bp.trans hv) hg
      exact (d.1 hw (bp.trans hv) ds c r x hx0 hx hc u₀ hu₀).trans_le
        (hle x hx0 ds c r hx hc u₀ hu₀)
    · intro g hg x hx hx_lt
      obtain ⟨w, hw, hle⟩ := s (bp.trans hx) hg
      exact (d.2.1 hw (bp.trans hx) hx_lt).trans_le (sValAt_mono_stageRelAt hle)
    · intro a pa ha_lt c
      have close {q w} (qa : q < a)
          (v : SPartAt r₀ (sGroundRelAt r₀) (SBaseAt r₀) G q w) :
          GenReflect [baseN 2] (fsN 2 1) a w := by
        obtain ⟨J, j, s'⟩ := v
        apply j.2.2 qa ha_lt
        intro y ya
        obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
        obtain ⟨w', hw', m⟩ := s' ((le_max_left ..).trans hx) hg
        exact ⟨_, hw', _, (le_max_right ..).trans hx, (sValAt_mono_stageRelAt m).trans_lt l⟩
      have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
      rw [GenReflect]
      refine ⟨e, ?_⟩
      intro z hz f y l
      obtain ⟨q, qa, w, j, v⟩ := co a e pa ha_lt z hz f
      obtain ⟨b', h', k', r'⟩ := (close qa v).sub j f l
      exact ⟨b', h', k', r'⟩

/-- Comparison of bodies at `x` under level-0 floor `r₀`, on globally strict operators
above the floor `sValAt r₀ x`. -/
def gBodiesRelAt (r₀ : O) (x : Tree (sig 1)) (b c : C (sig 1)) : Prop :=
  ∀ g : U (sig 1), IncStage 0 g → IncStageAtR r₀ (sValAt r₀ x) g →
    sGroundRelAt r₀ x (b g) (c g)

theorem gBodiesRelAt_zero_iff (x : Tree (sig 1)) (b c : C (sig 1)) :
    gBodiesRelAt 0 x b c ↔ gBodiesRel x b c := by
  simp only [gBodiesRelAt, gBodiesRel, sValAt_zero_eq_sVal, incStageAtR_zero_iff, sGroundRelAt_zero_iff]

/-- Lifting rule of a body family at level-0 floor `r₀`, tested on globally strict operators. -/
def GLiftAt (r₀ : O) (p t : O) (P : Fam (C (sig 1))) : Prop :=
  ∀ ⦃q v : O⦄ ⦃G : Fam (U (sig 1))⦄, p ≤ q → (∀ g, G g → IncStage 0 g) →
    (sGroundAt r₀).R q v G → (sGroundAt r₀).R q (bill v t) (pair (fun g b => b g) G P)

/-- Body test on `C (sig 1)` measured by `sValAt r₀`, restricted to globally strict operators. -/
def gBodiesAt (r₀ : O) : STestAt r₀ (C (sig 1)) where
  r := gBodiesRelAt r₀
  refl := fun x b g _ _ => sGroundRelAt_refl r₀ x (b g)
  R := GLiftAt r₀
  join := by
    rintro p t P ⟨b₀, hb₀, u₀, L₀, d₀, s₀⟩ co
    intro q v G pq hG d
    have sub {b w} (h : SPartAt r₀ (gBodiesRelAt r₀) (GLiftAt r₀) P b w)
        {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPartAt r₀ (sGroundAt r₀).r (sGroundAt r₀).R (pair (fun g b => b g) G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' : (sGroundAt r₀).R c v G := (sGroundAt r₀).weaken d qc le_rfl
      refine ⟨_, l bc hG d', ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, hle g (hG g hg) (incStageAtR_mono hx (d'.1 hg))⟩
    have h₀ : SPartAt r₀ (gBodiesRelAt r₀) (GLiftAt r₀) P b₀ u₀ := ⟨L₀, d₀, s₀⟩
    refine (sGroundAt r₀).join ⟨q, le_rfl, _, sub h₀ (hb₀.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u₀)))), sub h₀ (hb₀.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c ht v hz
    obtain ⟨b', ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Stage comparison of level-two trees at `x` under level-0 floor `r₀`. -/
def sStageRelAt (r₀ : O) (x : Tree (sig 1)) (T₁ T₂ : Tree (sig 2)) : Prop :=
  ∀ (ds : List (Tree (sig 2))) (c : C (sig 1)), GExt c →
    ∀ g : U (sig 1), IncStage 0 g → IncStageAtR r₀ (sValAt r₀ x) g →
      sGroundRelAt r₀ x (readScoped (zeroK 1) c (evalFold 1 ds T₁) g)
        (readScoped (zeroK 1) c (evalFold 1 ds T₂) g)

theorem sStageRelAt_refl (r₀ : O) (x : Tree (sig 1)) (T : Tree (sig 2)) :
    sStageRelAt r₀ x T T :=
  fun _ c _ g _ _ => sGroundRelAt_refl r₀ x (readScoped (zeroK 1) c _ g)

theorem sStageRelAt_zero_iff (x : Tree (sig 1)) (T₁ T₂ : Tree (sig 2)) :
    sStageRelAt 0 x T₁ T₂ ↔ sStageRel x T₁ T₂ := by
  simp only [sStageRelAt, sStageRel, sValAt_zero_eq_sVal, incStageAtR_zero_iff, sGroundRelAt_zero_iff]

/-- Stage-0 lifting rule along `readScoped (zeroK 1)` at level-0 floor `r₀`. -/
def SLiftGAt (r₀ : O) : Check (Tree (sig 2)) := fun p t L =>
  ∀ ⦃q v : O⦄ ⦃K : Fam (C (sig 1))⦄, p ≤ q → (∀ c, K c → GExt c) →
    (gBodiesAt r₀).R q v K → (gBodiesAt r₀).R q (bill v t) (pair (readScoped (zeroK 1)) K L)

/-- Stage 0 of the floor-indexed tower. -/
def stage0SAt (r₀ : O) : STestAt r₀ (Tree (sig 2)) where
  r := sStageRelAt r₀
  refl := sStageRelAt_refl r₀
  R := SLiftGAt r₀
  join := by
    intro p t P first co q v K pq hK d
    have sub {b w} (h : SPartAt r₀ (sStageRelAt r₀) (SLiftGAt r₀) P b w)
        {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R (pair (readScoped (zeroK 1)) K P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' := (gBodiesAt r₀).weaken d qc le_rfl
      refine ⟨_, l bc hK d', ?_⟩
      rintro x hx _ ⟨c', hc', y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨c', hc', u, hu, rfl⟩, fun g hg hg' => hle [] c' (hK c' hc') g hg hg'⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine (gBodiesAt r₀).join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt w hw c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hw.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u)))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c ht v hw
    obtain ⟨b, ba, w', j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w',
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- The floor-indexed tower: stage `m + 1` promotes stage `m` along `(algsK 2).i`. -/
def stageSAt (r₀ : O) : ℕ → {A : STestAt r₀ (Tree (sig 2)) // A.r = sStageRelAt r₀}
  | 0 => ⟨stage0SAt r₀, rfl⟩
  | m + 1 => ⟨sPromoteAt (stageSAt r₀ m).1 (algsK 2).i (sStageRelAt r₀) (sStageRelAt_refl r₀)
      (fun {x v w} h d => by
        rw [(stageSAt r₀ m).2]
        intro ds c hc g hg hg'
        exact h (d :: ds) c hc g hg hg'), rfl⟩

abbrev stTAt (r₀ : O) (m : ℕ) : STestAt r₀ (Tree (sig 2)) := (stageSAt r₀ m).1

theorem stTAt_r (r₀ : O) (m : ℕ) : (stTAt r₀ m).r = sStageRelAt r₀ := (stageSAt r₀ m).2

/-- Floor-indexed multi-stage level-one strength. -/
def SMultiAt (r₀ α : O) (T : Tree (sig 2)) : Prop :=
  ∀ m : ℕ, (stTAt r₀ m).R 0 α (one T)

/-- Floor-indexed `SStartAt r₀`: the empty level-two tree reaches `Ω₂` at level-0 floor `r₀`. -/
def SStartAt (r₀ : O) : Prop := SMultiAt r₀ (ΩN 2) .z

/-! #### Exact `r₀ = 0` agreement with `ConeDownLaneSTower` -/

theorem sGroundAt_zero_R_iff (p t : O) (G : Fam (U (sig 1))) :
    (sGroundAt 0).R p t G ↔ sGround.R p t G :=
  sBaseAt_zero_iff p t G

theorem gBodiesAt_zero_R_iff (p t : O) (K : Fam (C (sig 1))) :
    (gBodiesAt 0).R p t K ↔ gBodies.R p t K := by
  constructor
  · intro h q v G pq hG d
    exact (sGroundAt_zero_R_iff q (bill v t) _).mp
      (h pq hG ((sGroundAt_zero_R_iff q v G).mpr d))
  · intro h q v G pq hG d
    exact (sGroundAt_zero_R_iff q (bill v t) _).mpr
      (h pq hG ((sGroundAt_zero_R_iff q v G).mp d))

theorem stTAt_zero_R_iff : ∀ (m : ℕ) (p t : O) (P : Fam (Tree (sig 2))),
    (stTAt 0 m).R p t P ↔ (stT m).R p t P
  | 0, p, t, P => by
    constructor
    · intro h q v K pq hK d
      exact (gBodiesAt_zero_R_iff q (bill v t) _).mp
        (h pq hK ((gBodiesAt_zero_R_iff q v K).mpr d))
    · intro h q v K pq hK d
      exact (gBodiesAt_zero_R_iff q (bill v t) _).mpr
        (h pq hK ((gBodiesAt_zero_R_iff q v K).mp d))
  | m + 1, p, t, P => by
    constructor
    · intro h q v G pq d
      exact (stTAt_zero_R_iff m q (bill v t) _).mp
        (h pq ((stTAt_zero_R_iff m q v G).mpr d))
    · intro h q v G pq d
      exact (stTAt_zero_R_iff m q (bill v t) _).mpr
        (h pq ((stTAt_zero_R_iff m q v G).mp d))

theorem sMultiAt_zero_iff (α : O) (T : Tree (sig 2)) :
    SMultiAt 0 α T ↔ SMulti α T :=
  forall_congr' fun m => stTAt_zero_R_iff m 0 α (one T)

theorem sStartAt_zero_iff_sStart : SStartAt 0 ↔ SStart :=
  sMultiAt_zero_iff (ΩN 2) .z

/-! #### Exact `≤ Ω₁` level-1 floor-collapse at every level-0 floor `r₀` -/

theorem not_sCofAt_of_le_omegaN_one {r₀ : O} {G : Fam (U (sig 1))} {a : O}
    (ha_pos : 0 < a) (ha_le : a ≤ ΩN 1) : ¬ SCofAt r₀ G a := by
  intro hcof
  obtain ⟨g, _, x, _, hlt⟩ := hcof 0 ha_pos
  exact (omegaN_one_le_sValAt r₀ (g x)).not_gt (hlt.trans_le ha_le)

theorem incStageAtR_iff_omegaN_one {r₀ p : O} (hp : p ≤ ΩN 1) {g : U (sig 1)} :
    IncStageAtR r₀ p g ↔ IncStageAtR r₀ (ΩN 1) g :=
  ⟨incStageAtR_mono hp, fun hg v _ => hg (omegaN_one_le_sValAt r₀ v)⟩

theorem sGroundAt_R_iff_omegaN_one {r₀ p t : O} (hp : p ≤ ΩN 1) {G : Fam (U (sig 1))} :
    (sGroundAt r₀).R p t G ↔ (sGroundAt r₀).R (ΩN 1) t G := by
  constructor
  · intro h; exact (sGroundAt r₀).weaken h hp le_rfl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro g hg; exact (incStageAtR_iff_omegaN_one hp).mpr (h.1 hg)
    · intro g hg x _ hx_lt; exact h.2.1 hg (omegaN_one_le_sValAt r₀ x) hx_lt
    · intro a pa ha_lt hcof
      rcases le_or_gt a (ΩN 1) with ha1 | ha1
      · exact False.elim (not_sCofAt_of_le_omegaN_one ((zero_le (a := p)).trans_lt pa) ha1 hcof)
      · exact h.2.2 ha1 ha_lt hcof

theorem sGroundAt_R_iff_zero_of_le_omegaN_one {r₀ p t : O} (hp : p ≤ ΩN 1) {G : Fam (U (sig 1))} :
    (sGroundAt r₀).R p t G ↔ (sGroundAt r₀).R 0 t G :=
  (sGroundAt_R_iff_omegaN_one hp).trans (sGroundAt_R_iff_omegaN_one (zero_le (a := ΩN 1))).symm

theorem gBodiesAt_R_iff_omegaN_one {r₀ p t : O} (hp : p ≤ ΩN 1) {K : Fam (C (sig 1))} :
    (gBodiesAt r₀).R p t K ↔ (gBodiesAt r₀).R (ΩN 1) t K := by
  constructor
  · intro h; exact (gBodiesAt r₀).weaken h hp le_rfl
  · intro h q v G pq hG d
    rcases le_or_gt q (ΩN 1) with hq | hq
    · have d1 : (sGroundAt r₀).R (ΩN 1) v G := (sGroundAt_R_iff_omegaN_one hq).mp d
      exact (sGroundAt_R_iff_omegaN_one hq).mpr (h le_rfl hG d1)
    · exact h hq.le hG d

theorem gBodiesAt_R_iff_zero_of_le_omegaN_one {r₀ p t : O} (hp : p ≤ ΩN 1) {K : Fam (C (sig 1))} :
    (gBodiesAt r₀).R p t K ↔ (gBodiesAt r₀).R 0 t K :=
  (gBodiesAt_R_iff_omegaN_one hp).trans (gBodiesAt_R_iff_omegaN_one (zero_le (a := ΩN 1))).symm

theorem stTAt_R_iff_omegaN_one (r₀ : O) : ∀ (m : ℕ) {p t : O}, p ≤ ΩN 1 →
    ∀ {P : Fam (Tree (sig 2))}, (stTAt r₀ m).R p t P ↔ (stTAt r₀ m).R (ΩN 1) t P
  | 0, p, t, hp, P => by
    constructor
    · intro h; exact (stTAt r₀ 0).weaken h hp le_rfl
    · intro h q v K pq hK d
      rcases le_or_gt q (ΩN 1) with hq | hq
      · have d1 : (gBodiesAt r₀).R (ΩN 1) v K := (gBodiesAt_R_iff_omegaN_one hq).mp d
        exact (gBodiesAt_R_iff_omegaN_one hq).mpr (h le_rfl hK d1)
      · exact h hq.le hK d
  | m + 1, p, t, hp, P => by
    constructor
    · intro h; exact (stTAt r₀ (m + 1)).weaken h hp le_rfl
    · intro h q v G pq d
      rcases le_or_gt q (ΩN 1) with hq | hq
      · have d1 : (stTAt r₀ m).R (ΩN 1) v G := (stTAt_R_iff_omegaN_one r₀ m hq).mp d
        exact (stTAt_R_iff_omegaN_one r₀ m hq).mpr (h le_rfl d1)
      · exact h hq.le d

theorem stTAt_R_iff_zero_of_le_omegaN_one (r₀ : O) (m : ℕ) {p t : O} (hp : p ≤ ΩN 1)
    {P : Fam (Tree (sig 2))} : (stTAt r₀ m).R p t P ↔ (stTAt r₀ m).R 0 t P :=
  (stTAt_R_iff_omegaN_one r₀ m hp).trans (stTAt_R_iff_omegaN_one r₀ m (zero_le (a := ΩN 1))).symm

end FloorIndexedTower


/-! ### Section 3: Empty, Subset, Binary & Finite Union Closure for `sGroundAt`, `gBodiesAt`, `stTAt m` -/

section UnionClosureAt

theorem sTestAt_mono_fam {r₀ : O} {α : Type} (A : STestAt r₀ α) {p t : O} {P Q : Fam α}
    (hsub : ∀ x, Q x → P x) (h : A.R p t P) : A.R p t Q :=
  A.project h (fun x _ v hv => ⟨v, hsub v hv, A.refl x v⟩)

theorem sCofAt_union_iff {r₀ : O} {G₁ G₂ : Fam (U (sig 1))} {a : O} :
    SCofAt r₀ (famUnion G₁ G₂) a ↔ SCofAt r₀ G₁ a ∨ SCofAt r₀ G₂ a := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h₁, h₂⟩
    unfold SCofAt at h₁ h₂
    push Not at h₁ h₂
    obtain ⟨y₁, hy₁, h₁⟩ := h₁
    obtain ⟨y₂, hy₂, h₂⟩ := h₂
    obtain ⟨g, hg, x, hx, hlt⟩ := h (max y₁ y₂) (max_lt hy₁ hy₂)
    rcases hg with hg₁ | hg₂
    · exact (h₁ g hg₁ x ((le_max_left y₁ y₂).trans hx)).not_gt hlt
    · exact (h₂ g hg₂ x ((le_max_right y₁ y₂).trans hx)).not_gt hlt
  · rintro (h₁ | h₂) y hy
    · obtain ⟨g, hg, x, hx, hlt⟩ := h₁ y hy
      exact ⟨g, Or.inl hg, x, hx, hlt⟩
    · obtain ⟨g, hg, x, hx, hlt⟩ := h₂ y hy
      exact ⟨g, Or.inr hg, x, hx, hlt⟩

theorem sGroundAt_empty (r₀ p t : O) : (sGroundAt r₀).R p t famEmpty :=
  ⟨fun _ h => False.elim h,
   fun _ h => False.elim h,
   fun a pa _ hc => by
     obtain ⟨_, hg, _⟩ := hc p pa
     exact False.elim hg⟩

theorem sGroundAt_union {r₀ p t : O} {G₁ G₂ : Fam (U (sig 1))}
    (h₁ : (sGroundAt r₀).R p t G₁) (h₂ : (sGroundAt r₀).R p t G₂) :
    (sGroundAt r₀).R p t (famUnion G₁ G₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro g (hg | hg)
    · exact h₁.1 hg
    · exact h₂.1 hg
  · rintro g (hg | hg) x hx hx_lt
    · exact h₁.2.1 hg hx hx_lt
    · exact h₂.2.1 hg hx hx_lt
  · intro a pa ha hc
    rcases sCofAt_union_iff.mp hc with hc₁ | hc₂
    · exact h₁.2.2 pa ha hc₁
    · exact h₂.2.2 pa ha hc₂

theorem sGroundAt_biUnion_finset {r₀ : O} {ι : Type} [DecidableEq ι] (s : Finset ι) {p t : O}
    {F : ι → Fam (U (sig 1))} (h : ∀ i ∈ s, (sGroundAt r₀).R p t (F i)) :
    (sGroundAt r₀).R p t (famBiUnion s F) := by
  induction s using Finset.induction_on with
  | empty =>
    exact sTestAt_mono_fam (sGroundAt r₀) (fun _ ⟨_, hi, _⟩ => by simp at hi) (sGroundAt_empty r₀ p t)
  | insert a s _ ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine sTestAt_mono_fam (sGroundAt r₀) ?_ (sGroundAt_union h1 h2)
    rintro x ⟨i, hi, hix⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hix
    · exact Or.inr ⟨i, his, hix⟩

theorem gBodiesAt_empty (r₀ p t : O) : (gBodiesAt r₀).R p t famEmpty := by
  intro q v G _ _ _
  refine sTestAt_mono_fam (sGroundAt r₀) ?_ (sGroundAt_empty r₀ q (bill v t))
  rintro _ ⟨_, _, _, hc, _⟩
  exact False.elim hc

theorem gBodiesAt_union {r₀ p t : O} {K₁ K₂ : Fam (C (sig 1))}
    (h₁ : (gBodiesAt r₀).R p t K₁) (h₂ : (gBodiesAt r₀).R p t K₂) :
    (gBodiesAt r₀).R p t (famUnion K₁ K₂) := by
  intro q v G pq hG dG
  refine sTestAt_mono_fam (sGroundAt r₀) ?_ (sGroundAt_union (h₁ pq hG dG) (h₂ pq hG dG))
  rintro _ ⟨g, hg, c, hc₁ | hc₂, rfl⟩
  · exact Or.inl ⟨g, hg, c, hc₁, rfl⟩
  · exact Or.inr ⟨g, hg, c, hc₂, rfl⟩

theorem gBodiesAt_biUnion_finset {r₀ : O} {ι : Type} [DecidableEq ι] (s : Finset ι) {p t : O}
    {F : ι → Fam (C (sig 1))} (h : ∀ i ∈ s, (gBodiesAt r₀).R p t (F i)) :
    (gBodiesAt r₀).R p t (famBiUnion s F) := by
  induction s using Finset.induction_on with
  | empty =>
    exact sTestAt_mono_fam (gBodiesAt r₀) (fun _ ⟨_, hi, _⟩ => by simp at hi) (gBodiesAt_empty r₀ p t)
  | insert a s _ ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine sTestAt_mono_fam (gBodiesAt r₀) ?_ (gBodiesAt_union h1 h2)
    rintro x ⟨i, hi, hix⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hix
    · exact Or.inr ⟨i, his, hix⟩

theorem stTAt_empty (r₀ : O) : ∀ (m : ℕ) (p t : O), (stTAt r₀ m).R p t famEmpty
  | 0, p, t => by
    intro q v K _ _ _
    refine sTestAt_mono_fam (gBodiesAt r₀) ?_ (gBodiesAt_empty r₀ q (bill v t))
    rintro _ ⟨_, _, _, hT, _⟩
    exact False.elim hT
  | m + 1, p, t => by
    intro q v G _ _
    refine sTestAt_mono_fam (stTAt r₀ m) ?_ (stTAt_empty r₀ m q (bill v t))
    rintro _ ⟨_, _, _, hT, _⟩
    exact False.elim hT

theorem stTAt_union (r₀ : O) : ∀ (m : ℕ) {p t : O} {P₁ P₂ : Fam (Tree (sig 2))},
    (stTAt r₀ m).R p t P₁ → (stTAt r₀ m).R p t P₂ → (stTAt r₀ m).R p t (famUnion P₁ P₂)
  | 0, _, _, _, _, h₁, h₂ => by
    intro q v K pq hK dK
    refine sTestAt_mono_fam (gBodiesAt r₀) ?_ (gBodiesAt_union (h₁ pq hK dK) (h₂ pq hK dK))
    rintro _ ⟨c, hc, T, hT₁ | hT₂, rfl⟩
    · exact Or.inl ⟨c, hc, T, hT₁, rfl⟩
    · exact Or.inr ⟨c, hc, T, hT₂, rfl⟩
  | m + 1, _, _, _, _, h₁, h₂ => by
    intro q v G pq dG
    refine sTestAt_mono_fam (stTAt r₀ m) ?_ (stTAt_union r₀ m (h₁ pq dG) (h₂ pq dG))
    rintro _ ⟨a, ha, T, hT₁ | hT₂, rfl⟩
    · exact Or.inl ⟨a, ha, T, hT₁, rfl⟩
    · exact Or.inr ⟨a, ha, T, hT₂, rfl⟩

theorem stTAt_biUnion_finset (r₀ : O) (m : ℕ) {ι : Type} [DecidableEq ι] (s : Finset ι) {p t : O}
    {F : ι → Fam (Tree (sig 2))} (h : ∀ i ∈ s, (stTAt r₀ m).R p t (F i)) :
    (stTAt r₀ m).R p t (famBiUnion s F) := by
  induction s using Finset.induction_on with
  | empty =>
    exact sTestAt_mono_fam (stTAt r₀ m) (fun _ ⟨_, hi, _⟩ => by simp at hi) (stTAt_empty r₀ m p t)
  | insert a s _ ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine sTestAt_mono_fam (stTAt r₀ m) ?_ (stTAt_union r₀ m h1 h2)
    rintro x ⟨i, hi, hix⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hix
    · exact Or.inr ⟨i, his, hix⟩

end UnionClosureAt

/-! ### Section 4: Base Operators, Orbit Reflection, Boost/Tower, and Floor-Indexed `SStartAt` Bridge -/

section BaseAndBridgeAt

/-- Pointwise `evalStage 0` strict dominance of `nodeF g .z v` over `g v` at level-0 floor `r₀`. -/
private theorem evalM_evalStage_lt_nodeF_zero_atR {r₀ p : O} {g : U (sig 1)}
    (hg : IncStageAtR r₀ p g) {v : Tree (sig 1)} (hv : p ≤ sValAt r₀ v)
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) {r : O} {x : Tree (sig 0)}
    (hx0 : r₀ ≤ evalM 0 x) (hx : r ≤ evalM 0 x) (hc₀ : ExtC 0 r c₀) {u₀ : U (sig 0)}
    (hu₀ : IncK 0 r u₀) :
    evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) := by
  have hgv : p ≤ sValAt r₀ (g v) := hv.trans (sValAt_le_of_incStageAtR hg hv)
  have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) <
      evalM 0 (evalStage 0 ds c₀ u₀ (g (g v)) x) :=
    hg hgv ds c₀ r x hx0 hx hc₀ u₀ hu₀
  have hdy : dy g v 1 = g (g v) := rfl
  rw [nodeF, evalStage_lim, evalM_lim_tree]
  exact hstep.trans_le
    (hdy ▸ Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g v (j + 1)) x)) 0)

/-- `seedK 1` satisfies `(sGroundAt r₀).R 0 0 (one (seedK 1))` unconditionally at every `r₀`. -/
theorem sBaseAt_seedK_one (r₀ : O) : (sGroundAt r₀).R 0 0 (one (seedK 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ rfl
    exact incStageAtR_of_incStage (incStage_seedK 0)
  · rintro _ rfl x _ hx_lt
    exact (lt_add_of_pos_right (sValAt r₀ x) (opow_pos (sValAt r₀ x) omega0_pos)).trans_le
      (sValAt_seedK_ge hx_lt)
  · intro a pa ha_lt hcof
    rw [GenReflect]
    refine ⟨?_, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
    have hlog : Ordinal.log ω a < a :=
      (Ordinal.lt_opow_iff_log_lt one_lt_omega0 pa.ne').mp h
    obtain ⟨_, rfl, x, hx, hlt⟩ := hcof (Ordinal.log ω a) hlog
    have hx_lt : sValAt r₀ x < ΩN 2 := by
      by_contra! hge
      have hge' : sValAt r₀ x = ΩN 2 := le_antisymm (sValAt_le_omegaN r₀ x) hge
      have htop : ΩN 2 ≤ sValAt r₀ (seedK 1 x) :=
        hge' ▸ sValAt_le_of_incStageAtR (incStageAtR_of_incStage (incStage_seedK 0)) (zero_le (a := _))
      exact (hlt.trans ha_lt).not_ge htop
    have hlog1 : Ordinal.log ω a + 1 < a := by
      have hgt : sValAt r₀ x < sValAt r₀ (seedK 1 x) :=
        (lt_add_of_pos_right (sValAt r₀ x) (opow_pos (sValAt r₀ x) omega0_pos)).trans_le
          (sValAt_seedK_ge hx_lt)
      exact (Order.add_one_le_of_lt (hx.trans_lt hgt)).trans_lt hlt
    obtain ⟨_, rfl, x', hx', hlt'⟩ := hcof (Ordinal.log ω a + 1) hlog1
    have hx'_lt : sValAt r₀ x' < ΩN 2 := by
      by_contra! hge
      have hge' : sValAt r₀ x' = ΩN 2 := le_antisymm (sValAt_le_omegaN r₀ x') hge
      have htop : ΩN 2 ≤ sValAt r₀ (seedK 1 x') :=
        hge' ▸ sValAt_le_of_incStageAtR (incStageAtR_of_incStage (incStage_seedK 0)) (zero_le (a := _))
      exact (hlt'.trans ha_lt).not_ge htop
    have hpow : ω ^ (Ordinal.log ω a + 1) < a :=
      ((opow_le_opow_right omega0_pos hx').trans
        (le_add_self.trans (sValAt_seedK_ge hx'_lt))).trans_lt hlt'
    exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 a).not_gt hpow

/-- `pendingK 1 0` satisfies `(sGroundAt r₀).R 0 0 (one (pendingK 1 0))` at every `r₀`. -/
theorem sBaseAt_pendingK_zero (r₀ : O) : (sGroundAt r₀).R 0 0 (one (pendingK 1 0)) := by
  apply (sGroundAt r₀).project (sBaseAt_seedK_one r₀)
  rintro v _ _ rfl
  refine ⟨seedK 1, rfl, fun x hx0 ds c₀ r hx hc₀ u₀ hu₀ => ?_⟩
  have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (seedK 1 v) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeF (seedK 1) .z v) x) :=
    (evalM_evalStage_lt_nodeF_zero_atR (incStageAtR_of_incStage (incStage_seedK 0))
      (zero_le (a := _)) ds c₀ hx0 hx hc₀ hu₀).le
  have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (nodeF (seedK 1) .z v) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (muK 1 (seedK 1) v) x) :=
    sGroundRel_nodeF_zero_le_muK_one (incStageAt_of_incStage (incStage_seedK 0))
      (zero_le (a := _)) x ds c₀ r hx hc₀ u₀ hu₀
  have hmu : ∀ g, (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g w) x)) →
      ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (muK 1 g w) x) := by
    intro g hg w
    have hdy : dy g w 1 = g (g w) := rfl
    have hlt : evalM 0 (evalStage 0 ds c₀ u₀ (g w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z w) x) := by
      rw [nodeF, evalStage_lim, evalM_lim_tree]
      exact (hg (g w)).trans_le
        (hdy ▸ Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g w (j + 1)) x)) 0)
    exact hlt.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c₀ u₀ x hg w w)
  have h3 : evalM 0 (evalStage 0 ds c₀ u₀ (muK 1 (seedK 1) v) x) + 1 ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (pendingK 1 0 v) x) :=
    evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x
      (singleHead (canonEnv 1).R (canonEnv 1).o (canonEnv 1).h v) hmu
      (incStage_seedK 0 ds c₀ r x hx hc₀ u₀ hu₀) v
  exact (h1.trans h2).trans ((lt_add_one _).le.trans h3)

/-- `nodeF · .z` advances `(sGroundAt r₀).R p t P` by `+ 1` unconditionally at every `r₀`. -/
theorem sBaseAt_nodeF_zero {r₀ p t : O} {P : Fam (U (sig 1))} (d : (sGroundAt r₀).R p t P) :
    (sGroundAt r₀).R p (t + 1) (pair nodeF P (one .z)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ v hv ds c₀ r x hx0 hx hc₀ u₀ hu₀
    exact (d.1 hg hv ds c₀ r x hx0 hx hc₀ u₀ hu₀).trans
      (evalM_evalStage_lt_nodeF_zero_atR (d.1 hg) hv ds c₀ hx0 hx hc₀ hu₀)
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ v hv hv_lt
    have h1 : sValAt r₀ v < sValAt r₀ (g v) := d.2.1 hg hv hv_lt
    have h2 : sValAt r₀ (g v) ≤ sValAt r₀ (nodeF g .z v) :=
      sValAt_mono_stageRelAt fun x hx0 ds c₀ r hx hc₀ u₀ hu₀ =>
        (evalM_evalStage_lt_nodeF_zero_atR (d.1 hg) hv ds c₀ hx0 hx hc₀ hu₀).le
    exact h1.trans_le h2
  · intro a pa ha_lt hcof
    have horb : ∀ ⦃g⦄, P g → ∀ ⦃v : Tree (sig 1)⦄, p ≤ sValAt r₀ v → sValAt r₀ (nodeF g .z v) < a →
        sValAt r₀ v < ⨆ n : ℕ, sValAt r₀ (dy g v n) ∧
        (⨆ n : ℕ, sValAt r₀ (dy g v n)) < a ∧
        GenReflect [baseN 2] (fsN 2 1) (⨆ n : ℕ, sValAt r₀ (dy g v n)) t := by
      intro g hg v hv hlt_a
      have hdy_le_nodeF : ∀ n : ℕ, sValAt r₀ (dy g v n) ≤ sValAt r₀ (nodeF g .z v) := by
        intro n
        apply sValAt_mono_stageRelAt
        intro x hx0 ds c₀ r hx hc₀ u₀ hu₀
        rw [nodeF, evalStage_lim, evalM_lim_tree]
        rcases n with _ | n
        · have hdy0 : dy g v 0 = g v := rfl
          rw [hdy0]
          have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) <
              evalM 0 (evalStage 0 ds c₀ u₀ (g (g v)) x) :=
            d.1 hg (hv.trans (sValAt_le_of_incStageAtR (d.1 hg) hv)) ds c₀ r x hx0 hx hc₀ u₀ hu₀
          have hdy1 : dy g v 1 = g (g v) := rfl
          exact hstep.le.trans (hdy1 ▸ Ordinal.le_iSup
            (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g v (j + 1)) x)) 0)
        · exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g v (j + 1)) x)) n
      have hiter_ge_p : ∀ k : ℕ, p ≤ sValAt r₀ (g^[k] v) := by
        intro k
        induction k with
        | zero => simpa using hv
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (sValAt_le_of_incStageAtR (d.1 hg) ih)
      have hiter_lt_om2 : ∀ k : ℕ, sValAt r₀ (g^[k] v) < ΩN 2 := by
        intro k
        have hle_dy : sValAt r₀ (g^[k] v) ≤ sValAt r₀ (dy g v k) := by
          have hk : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
          have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → sValAt r₀ (g^[m₁] v) ≤ sValAt r₀ (g^[m₂] v) := by
            intro m₁ m₂ hm
            induction hm with
            | refl => exact le_rfl
            | @step m _ ih =>
              rw [Function.iterate_succ_apply']
              exact ih.trans (sValAt_le_of_incStageAtR (d.1 hg) (hiter_ge_p m))
          simpa [O10Gain2.dy] using hmono k (2 ^ k) hk
        exact (hle_dy.trans (hdy_le_nodeF k)).trans_lt (hlt_a.trans ha_lt)
      have hiter_strict : StrictMono (fun k : ℕ => sValAt r₀ (g^[k] v)) := by
        apply strictMono_nat_of_lt_succ
        intro k
        rw [Function.iterate_succ_apply']
        exact d.2.1 hg (hiter_ge_p k) (hiter_lt_om2 k)
      let c := ⨆ n : ℕ, sValAt r₀ (dy g v n)
      have hvc : sValAt r₀ v < c := by
        have h0 : sValAt r₀ v < sValAt r₀ (g v) := d.2.1 hg hv (hiter_lt_om2 0)
        have hdy0 : dy g v 0 = g v := rfl
        exact h0.trans_le (hdy0 ▸ Ordinal.le_iSup (fun n => sValAt r₀ (dy g v n)) 0)
      have hca : c < a := (ciSup_le hdy_le_nodeF).trans_lt hlt_a
      have hcof_c : SCofAt r₀ P c := by
        intro y hy
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
        refine ⟨g, hg, dy g v n, hn.le, ?_⟩
        have hstep1 : sValAt r₀ (g (dy g v n)) < sValAt r₀ (dy g v (n + 2)) := by
          have h2 : 2 ^ n + 1 < 2 ^ (n + 2) := by
            have : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
            have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
            omega
          simpa [O10Gain2.dy, ← Function.iterate_succ_apply'] using hiter_strict h2
        exact hstep1.trans_le (Ordinal.le_iSup (fun j => sValAt r₀ (dy g v j)) (n + 2))
      exact ⟨hvc, hca, d.2.2 (hv.trans_lt hvc) (hca.trans ha_lt) hcof_c⟩
    have hE_a : E a := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
      have hlog : Ordinal.log ω a < a :=
        (Ordinal.lt_opow_iff_log_lt one_lt_omega0 ((zero_le (a := p)).trans_lt pa).ne').mp h
      obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, v, hv, hlt⟩ := hcof (max p (Ordinal.log ω a + 1))
        (max_lt pa (by
          obtain ⟨_, ⟨g₀, hg₀, _, rfl, rfl⟩, v₀, hv₀, hlt₀⟩ := hcof (max p (Ordinal.log ω a)) (max_lt pa hlog)
          have h1 := horb hg₀ ((le_max_left ..).trans hv₀) hlt₀
          exact (Order.add_one_le_of_lt ((le_max_right ..).trans hv₀ |>.trans_lt h1.1)).trans_lt h1.2.1))
      have h1 := horb hg ((le_max_left ..).trans hv) hlt
      have hpow : ω ^ (Ordinal.log ω a + 1) < a := by
        have hle : Ordinal.log ω a + 1 < ⨆ n : ℕ, sValAt r₀ (dy g v n) :=
          ((le_max_right ..).trans hv).trans_lt h1.1
        exact (pow h1.2.2.e hle).trans h1.2.1
      exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 a).not_gt hpow
    rw [GenReflect]
    refine ⟨hE_a, ?_⟩
    intro u hu _ x hx
    obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, v, hv, hlt⟩ := hcof (max p x) (max_lt pa hx)
    have h1 := horb hg ((le_max_left ..).trans hv) hlt
    exact ⟨_, ((le_max_right ..).trans hv).trans_lt h1.1, h1.2.1,
      h1.2.2.down (Order.le_of_lt_add_one hu)⟩

/-- `muK 1` satisfies `(gBodiesAt r₀).R 0 0 (one (muK 1))` unconditionally at every `r₀`. -/
theorem gBodiesAt_muK_one (r₀ : O) : (gBodiesAt r₀).R 0 0 (one (muK 1)) := by
  intro q v G _ hG d
  rw [bill, opow_zero]
  apply (sGroundAt r₀).project (sBaseAt_nodeF_zero d)
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
  refine ⟨nodeF g .z, ⟨g, hg, .z, rfl, rfl⟩, fun w _ ds c₀ r hw hc₀ u₀ hu₀ => ?_⟩
  exact sGroundRel_nodeF_zero_le_muK_one (incStageAt_of_incStage (hG g hg)) (zero_le (a := _))
    w ds c₀ r hw hc₀ u₀ hu₀

/-- **Floor-Indexed Orbit Reflection in `sGroundAt r₀`:**
Any `u : U (sig 1)` satisfying `(sGroundAt r₀).R 0 t (one u)` forces
`MultiStrongKAt 2 0 _ r₀ (psiN 2 1 t) (nodeF u .z .z)`. -/
theorem sOrbit_reflectAt {r₀ : O} {u : U (sig 1)} {t : O} (hu : (sGroundAt r₀).R 0 t (one u)) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 t) (nodeF u .z .z) := by
  have hpsi_lt : psiN 2 1 t < ΩN 2 := (psiN_spec 2 1 t).2.1
  rw [multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hpsi_lt]
  have hdy_le_nodeF : ∀ n : ℕ, sValAt r₀ (dy u .z n) ≤ sValAt r₀ (nodeF u .z .z) := by
    intro n
    apply sValAt_mono_stageRelAt
    intro x hx0 ds c₀ r hx hc₀ u₀ hu₀
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    rcases n with _ | n
    · have hdy0 : dy u .z 0 = u .z := rfl
      rw [hdy0]
      have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (u .z) x) <
          evalM 0 (evalStage 0 ds c₀ u₀ (u (u .z)) x) :=
        hu.1 rfl (zero_le (a := _)) ds c₀ r x hx0 hx hc₀ u₀ hu₀
      have hdy1 : dy u .z 1 = u (u .z) := rfl
      exact hstep.le.trans (hdy1 ▸ Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy u .z (j + 1)) x)) 0)
    · exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy u .z (j + 1)) x)) n
  rcases eq_or_lt_of_le (sValAt_le_omegaN r₀ (nodeF u .z .z)) with htop | hlt_om2
  · exact hpsi_lt.le.trans_eq htop.symm
  · have hiter_lt : ∀ k : ℕ, sValAt r₀ (u^[k] .z) < ΩN 2 := by
      intro k
      have hk : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
      have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → sValAt r₀ (u^[m₁] .z) ≤ sValAt r₀ (u^[m₂] .z) := by
        intro m₁ m₂ hm
        induction hm with
        | refl => exact le_rfl
        | @step m _ ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (sValAt_le_of_incStageAtR (hu.1 rfl) (zero_le (a := _)))
      exact ((show sValAt r₀ (u^[k] .z) ≤ sValAt r₀ (dy u .z k) from
        by simpa [O10Gain2.dy] using hmono k (2 ^ k) hk).trans (hdy_le_nodeF k)).trans_lt hlt_om2
    have hiter_strict : StrictMono (fun k : ℕ => sValAt r₀ (u^[k] .z)) := by
      apply strictMono_nat_of_lt_succ
      intro k
      rw [Function.iterate_succ_apply']
      exact hu.2.1 rfl (zero_le (a := _)) (hiter_lt k)
    let c := ⨆ n : ℕ, sValAt r₀ (dy u .z n)
    have hbase_lt : ΩN 1 < c := by
      have h0 : ΩN 1 ≤ sValAt r₀ .z := omegaN_one_le_sValAt r₀ .z
      have h1 : sValAt r₀ .z < sValAt r₀ (u .z) := hu.2.1 rfl (zero_le (a := _)) (hiter_lt 0)
      have hdy0 : dy u .z 0 = u .z := rfl
      exact (h0.trans_lt h1).trans_le (hdy0 ▸ Ordinal.le_iSup (fun n => sValAt r₀ (dy u .z n)) 0)
    have hc_pos : 0 < c := (omegaN_pos 1).trans hbase_lt
    have hc_le : c ≤ sValAt r₀ (nodeF u .z .z) := ciSup_le hdy_le_nodeF
    have hc_lt : c < ΩN 2 := hc_le.trans_lt hlt_om2
    have hcof : SCofAt r₀ (one u) c := by
      intro y hy
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
      refine ⟨u, rfl, dy u .z n, hn.le, ?_⟩
      have hstep1 : sValAt r₀ (u (dy u .z n)) < sValAt r₀ (dy u .z (n + 2)) := by
        have h2 : 2 ^ n + 1 < 2 ^ (n + 2) := by
          have : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
          omega
        simpa [O10Gain2.dy, ← Function.iterate_succ_apply'] using hiter_strict h2
      exact hstep1.trans_le (Ordinal.le_iSup (fun j => sValAt r₀ (dy u .z j)) (n + 2))
    have hrefl : GenReflect [baseN 2] (fsN 2 1) c t := hu.2.2 hc_pos hc_lt hcof
    have hpsi_le : psiN 2 1 t ≤ c := genPsi_le hbase_lt hrefl
    exact hpsi_le.trans hc_le

/-- `.lim f` dominates each branch `f (n + 1)` in `sStageRelAt r₀`. -/
theorem sStageRelAt_lim (r₀ : O) (x : Tree (sig 1)) (f : ℕ → Tree (sig 2)) (n : ℕ) :
    sStageRelAt r₀ x (f (n + 1)) (.lim f) := by
  intro ds c _ g _ _ w _ ds₀ c₀ r _ _ u₀ _
  rw [evalFold_lim]
  change evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c (evalFold 1 ds (f (n + 1))) g x) w) ≤
    evalM 0 (evalStage 0 ds₀ c₀ u₀ (.lim fun j => readScoped (zeroK 1) c (evalFold 1 ds (f j)) g x) w)
  rw [evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup
    (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c (evalFold 1 ds (f (j + 1))) g x) w)) n

/-- Self-application `seedK 2` boosts `SMultiAt r₀ t u` to `SMultiAt r₀ (bill t t) (seedK 2 u)`. -/
theorem sMultiAt_boost {r₀ t : O} {u : Tree (sig 2)} (d : SMultiAt r₀ t u) :
    SMultiAt r₀ (bill t t) (seedK 2 u) := by
  intro m
  apply (stTAt r₀ m).project (d (m + 1) le_rfl (d m))
  rintro x _ _ rfl
  exact ⟨_, ⟨u, rfl, u, rfl, rfl⟩, (stTAt r₀ m).refl x _⟩

/-- Iterating `seedK 2` along `nodeF (seedK 2) .z` raises `SMultiAt r₀ t u` to
`nfp (ω ^ ·) (t + 1)`. -/
theorem sMultiAt_tower {r₀ t : O} {u : Tree (sig 2)} (d : SMultiAt r₀ t u) :
    SMultiAt r₀ (Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) (nodeF (seedK 2) .z u) := by
  let f : O → O := fun s => bill s s
  have hiter : ∀ j : ℕ, SMultiAt r₀ (f^[j] t) ((seedK 2)^[j] u) := by
    intro j
    induction j with
    | zero => exact d
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact sMultiAt_boost ih
  intro m
  have sub (n : ℕ) : SPartAt r₀ (stTAt r₀ m).r (stTAt r₀ m).R
      (one (nodeF (seedK 2) .z u)) 0 (f^[2 ^ (n + 1)] t) := by
    refine ⟨_, hiter (2 ^ (n + 1)) m, ?_⟩
    rintro x _ _ rfl
    refine ⟨dy (seedK 2) u (n + 1), rfl, ?_⟩
    rw [stTAt_r]
    have hn : nodeF (seedK 2) .z u = .lim (dy (seedK 2) u) := by rw [nodeF]
    rw [hn]
    exact sStageRelAt_lim r₀ x (dy (seedK 2) u) n
  refine (stTAt r₀ m).join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨n, hn⟩ := dyadic_bill_cofinal t hz
  exact ⟨0, pa, _, hn, sub n⟩

/-- Stage-0 strength at floor `r₀` passes from `nodeF (seedK 2) .z .z` to `pendingK 2 0 .z`. -/
theorem sLiftGAt_pendingK_of_nodeF {r₀ α : O}
    (h : SLiftGAt r₀ 0 α (one (nodeF (seedK 2) .z .z))) :
    SLiftGAt r₀ 0 α (one (pendingK 2 0 .z)) := by
  intro q v K pq hK d
  apply (gBodiesAt r₀).project (h pq hK d)
  rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
  refine ⟨_, ⟨c, hc, _, rfl, rfl⟩, fun g hg _ w _ ds₀ c₀ r hr hc₀ u₀ hu₀ => ?_⟩
  exact gBodiesRel_nodeF_seedK_le_pendingK x (hK c hc) g hg
    (incStageAt_of_incStage hg) w ds₀ c₀ r hr hc₀ u₀ hu₀

/-- Floor-indexed bridge: `SLiftGAt r₀ 0 (capN 2) (one (pendingK 2 0 .z))` yields
`MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (capN 2)) (pendingK 1 2 .z)`. -/
theorem multiStrongKAt_pendingK_of_sLiftGAt {r₀ : O}
    (h : SLiftGAt r₀ 0 (capN 2) (one (pendingK 2 0 .z))) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (capN 2)) (pendingK 1 2 .z) := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hbody : (gBodiesAt r₀).R 0 (bill 0 (capN 2))
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z))) :=
    h le_rfl hK (gBodiesAt_muK_one r₀)
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg : (sGroundAt r₀).R 0 (bill 0 (bill 0 (capN 2)))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z)))) :=
    hbody le_rfl hG (sBaseAt_pendingK_zero r₀)
  have hcap : bill 0 (capN 2) = capN 2 := by simp [bill, capN_E 2]
  rw [hcap, hcap] at hg
  have hg1 : (sGroundAt r₀).R 0 (capN 2) (one (pendingK 1 1)) := by
    apply (sGroundAt r₀).project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z),
      ⟨muK 1, rfl, pendingK 2 0 .z, rfl, rfl⟩, rfl⟩, (sGroundAt r₀).refl x _⟩
  have hnode : MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (capN 2)) (nodeF (pendingK 1 1) .z .z) :=
    sOrbit_reflectAt hg1
  have hpsi_lt : psiN 2 1 (capN 2) < ΩN 2 := (psiN_spec 2 1 (capN 2)).2.1
  rw [multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hpsi_lt] at hnode ⊢
  have hle : sValAt r₀ (nodeF (pendingK 1 1) .z .z) ≤ sValAt r₀ (pendingK 1 2 .z) :=
    sValAt_mono_stageRelAt fun x _ =>
      stageRel_nodeF_pendingK_le_succ 0 1 x .z
  exact hnode.trans hle

/-- **Floor-indexed `SStartAt` bridge:** for every level-0 floor `r₀ : O`,
`SStartAt r₀` yields `MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (capN 2)) (pendingK 1 2 .z)`. -/
theorem multiStrongKAt_pendingK_of_sStartAt {r₀ : O} (h : SStartAt r₀) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (capN 2)) (pendingK 1 2 .z) := by
  have ht : SMultiAt r₀ (capN 2) (nodeF (seedK 2) .z .z) := by
    rw [capN_two_eq_nfp]
    exact sMultiAt_tower h
  exact multiStrongKAt_pendingK_of_sLiftGAt (sLiftGAt_pendingK_of_nodeF (ht 0))

/-- At `r₀ = 0`, `SStartAt 0` recovers `TopBridge 2 2 le_rfl ∧ L 2 < H 5`. -/
theorem level_two_of_sStartAt_zero (h : SStartAt 0) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 :=
  level_two_of_sStart (sStartAt_zero_iff_sStart.mp h)

end BaseAndBridgeAt


/-! ### Section 5: Ask-Free Iteration at Every `r₀`, Floor-Preserving `.ask 0` Transfer,
and Unconditional `threshStepTree` Iteration -/

section FloorPreservingAsk0

private theorem algsK_one_eq'' :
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

private theorem algsK_one_b_suc' (c : C (sig 1)) (y : Tree (sig 1)) :
    (algsK 1).b c (.s y) = fun g x => .lim fun n => dy (fun e => (algsK 1).b e y) c n g x := by
  rw [algsK_one_eq'']; rfl

private theorem algsK_one_b_lim' (c : C (sig 1)) (f : ℕ → Tree (sig 1)) :
    (algsK 1).b c (.lim f) = fun g x => .lim fun n => (algsK 1).b c (f n) g x := by
  rw [algsK_one_eq'']; rfl

private theorem algsK_one_b_ask' (c : C (sig 1)) (i : Fin (sig 1).length)
    (f : (sig 1).get i → Tree (sig 1)) :
    (algsK 1).b c (.ask i f) = fun g x => .ask i (fun w => (algsK 1).b c (f w) g x) := by
  rw [algsK_one_eq'']; rfl

private theorem innerAlgK_one_i_suc' (d t : Tree (sig 2)) :
    (innerAlgK 1).i d (.s t) = .lim (dy (fun u => (innerAlgK 1).i u t) d) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_lim' (d : Tree (sig 2)) (f : ℕ → Tree (sig 2)) :
    (innerAlgK 1).i d (.lim f) = .lim fun n => (innerAlgK 1).i d (f n) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_ask' (d : Tree (sig 2)) (i : Fin (sig 2).length)
    (f : (sig 2).get i → Tree (sig 2)) :
    (innerAlgK 1).i d (.ask i f) = .ask i (fun w => (innerAlgK 1).i d (f w)) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_two_i_suc' (a b : Tree (sig 2)) :
    (algsK 2).i a (.s b) = .lim (dy (fun e => (algsK 2).i e b) a) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

/-- Successor rise rule (`t ↦ t + 1`) for `gBodiesAt r₀` on globally extensive body families. -/
theorem gBodiesAt_rise {r₀ p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c)
    (s : C (sig 1) → C (sig 1))
    (sel : ∀ x g c n, IncStage 0 g → IncStageAtR r₀ (sValAt r₀ x) g →
      sGroundRelAt r₀ x (dy c g (n + 1)) (s c g))
    (d : (gBodiesAt r₀).R p t K) :
    (gBodiesAt r₀).R p (t + 1) (fun v => ∃ c, K c ∧ v = s c) := by
  intro q v G pq hG r
  rw [bill, opow_add_one]
  have aux (j : ℕ) : ∃ H, (∀ g, H g → IncStage 0 g) ∧
      (sGroundAt r₀).R q (v + ω ^ t * (j : O)) H ∧
      ∀ g, G g → ∀ c, K c → H (c^[j] g) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact ⟨G, hG, r, fun _ hg _ _ => hg⟩
    | succ j ih =>
      obtain ⟨H, hH_inc, rH, hH⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨pair (fun g b => b g) H K, ?_, ?_, fun g hg c hc => ?_⟩
      · rintro _ ⟨g', hg', c', hc', rfl⟩
        exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hK c' hc') (hH_inc g' hg')
      · simpa [bill] using d pq hH_inc rH
      · rw [Function.iterate_succ_apply']
        exact ⟨_, hH g hg c hc, c, hc, rfl⟩
  have sub (n : ℕ) : SPartAt r₀ (sGroundAt r₀).r (sGroundAt r₀).R
      (pair (fun g b => b g) G (fun v => ∃ c, K c ∧ v = s c))
      q (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
    obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
    refine ⟨H, rH, ?_⟩
    rintro x hx _ ⟨g, hg, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, hH g hg c hc, sel x g c n (hG g hg) (incStageAtR_mono hx (r.1 hg))⟩
  refine (sGroundAt r₀).join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa _ z hz _
  have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
  obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
  have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
    hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
  exact ⟨q, qa, _, hj', sub j⟩

/-- Unconditional `i = 0` iteration for `gBodiesAt r₀` at every level-0 floor `r₀`. -/
theorem gBodiesAt_nodes_zero (r₀ : O) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (d : (gBodiesAt r₀).R p t K) :
    (gBodiesAt r₀).R p (t + 1) (pair (algsK 1).b K (fun _ => True)) := by
  have hr := gBodiesAt_rise hK (fun c => nodeB c .z)
    (fun x g c n _ _ w _ ds c₀ r hx hc₀ u₀ hu₀ => by
      change evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (n + 1) x) w) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun j => dy c g j x) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (j + 1) x) w)) n)
    d
  apply (gBodiesAt r₀).project hr
  rintro x _ _ ⟨c, hc, y, _, rfl⟩
  refine ⟨nodeB c .z, ⟨c, hc, rfl⟩, fun g hg _ w _ ds c₀ r hx hc₀ u₀ hu₀ => ?_⟩
  exact gBodiesRel_nodeB_zero_le_algsK_b (hK c hc) x y g hg (incStageAt_of_incStage hg)
    w ds c₀ r hx hc₀ u₀ hu₀

/-- Successor rise rule (`t ↦ t + 1`) at every stage `m` of `stTAt r₀`. -/
theorem stTAt_rise (r₀ : O) : ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))},
    (stTAt r₀ m).R p t P → (stTAt r₀ m).R p (t + 1) (fun v => ∃ a, P a ∧ v = .s a)
  | 0, p, t, P, d => by
    intro q v K pq hK r
    rw [bill, opow_add_one]
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
        (gBodiesAt r₀).R q (v + ω ^ t * (j : O)) H ∧
        ∀ c, K c → ∀ a, P a → H ((fun e => readScoped (zeroK 1) e a)^[j] c) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, r, fun _ hc _ _ => hc⟩
      | succ j ih =>
        obtain ⟨H, hH_ext, rH, hH⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (readScoped (zeroK 1)) H P, ?_, d pq hH_ext rH, fun c hc a ha => ?_⟩
        · rintro _ ⟨c', hc', a', _, rfl⟩
          exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hH_ext c' hc') a'
        · rw [Function.iterate_succ_apply']
          exact ⟨_, hH c hc a ha, a, ha, rfl⟩
    have sub (n : ℕ) : SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
        (pair (readScoped (zeroK 1)) K (fun v => ∃ a, P a ∧ v = .s a))
        q (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, _, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨_, hH c hc a ha, fun g _ _ w _ ds c₀ r' hx hc₀ u₀ hu₀ => ?_⟩
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds c₀ u₀
          (dy (fun e => readScoped (zeroK 1) e a) c (j + 1) g x) w)) n
    refine (gBodiesAt r₀).join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa _ z hz _
    have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨q, qa, _, hj', sub j⟩
  | m + 1, p, t, P, d =>
    sRiseAt (stTAt r₀ m) (algsK 2).i Tree.s
      (fun x a b n => by
        rw [stTAt_r]
        intro ds c _ g _ _ w _ ds₀ c₀ r' _ _ u₀ _
        change evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => (algsK 2).i e b) a (n + 1)) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g ((algsK 2).i a (.s b)) x) w)
        rw [algsK_two_i_suc', evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => (algsK 2).i e b) a (j + 1)) x) w)) n)
      d

/-- Unconditional `i = 0` iteration for `stTAt r₀ m` at every `r₀` and `m`. -/
theorem stTAt_nodes_zero (r₀ : O) (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))}
    (d : (stTAt r₀ m).R p t P) :
    (stTAt r₀ m).R p (t + 1)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (fun _ => True)) := by
  apply (stTAt r₀ m).project (stTAt_rise r₀ m d)
  rintro x _ _ ⟨a, ha, y, _, rfl⟩
  refine ⟨.s a, ⟨a, ha, rfl⟩, ?_⟩
  rw [stTAt_r]
  intro ds c hc g hg _ w _ ds₀ c₀ r' hx hc₀ u₀ hu₀
  exact ConeDownSTowerNodes.sStageRel_succ_le_innerAlgK_i x a (weaken y) ds c hc g hg
    (incStageAt_of_incStage hg) w ds₀ c₀ r' hx hc₀ u₀ hu₀

private theorem gBodiesRelAt_dy_algsK_b_le_of_askFree1 (r₀ : O) {i : O} {y : Tree (sig 1)}
    (haf : ConeDownSTowerNodes.AskFree1 y) (hy : i < evalM 1 y) (c : C (sig 1)) (x : Tree (sig 1)) (n : ℕ) :
    ∃ w, aboveAskFree1 i w ∧
      gBodiesRelAt r₀ x (dy (fun e => (algsK 1).b e w) c (n + 1)) ((algsK 1).b c y) := by
  induction haf with
  | z =>
    rw [evalM_zero_tree] at hy
    exact False.elim ((not_lt_of_ge (zero_le (a := i))) hy)
  | s haf' _ =>
    rw [evalM_succ_tree] at hy
    refine ⟨_, ⟨haf', Order.lt_add_one_iff.mp hy⟩, ?_⟩
    intro g _ _ w _ ds c₀ r _ _ u₀ _
    rw [algsK_one_b_suc', evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds c₀ u₀
        (dy (fun e => (algsK 1).b e _) c (j + 1) g x) w)) n
  | @lim f _ ih =>
    rw [evalM_lim_tree] at hy
    obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hy
    obtain ⟨w, hw, hle⟩ := ih (b + 1) hb
    refine ⟨w, hw, ?_⟩
    intro g hg hg' w₀ hw₀ ds c₀ r hx hc₀ u₀ hu₀
    refine (hle g hg hg' w₀ hw₀ ds c₀ r hx hc₀ u₀ hu₀).trans ?_
    rw [algsK_one_b_lim', evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c (f (j + 1)) g x) w₀)) b

/-- **Unconditional transfinite `nodesK` for `gBodiesAt r₀` on ask-free level-1 trees**,
for every level-0 floor `r₀ : O` and every ordinal `i : O`. -/
theorem gBodiesAt_nodes_askFree1 (r₀ i : O) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (d : (gBodiesAt r₀).R p t K) :
    (gBodiesAt r₀).R p (t + ω ^ i) (pair (algsK 1).b K (aboveAskFree1 i)) := by
  induction i using Ordinal.limitRecOn generalizing K t with
  | zero =>
    rw [opow_zero]
    refine sTestAt_mono_fam (gBodiesAt r₀) ?_ (gBodiesAt_nodes_zero r₀ hK d)
    rintro _ ⟨c, hc, y, _, rfl⟩
    exact ⟨c, hc, y, trivial, rfl⟩
  | add_one i ih =>
    rw [opow_add_one]
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
        (gBodiesAt r₀).R p (t + ω ^ i * (j : O)) H ∧
        ∀ c, K c → ∀ y, aboveAskFree1 i y → H ((fun e => (algsK 1).b e y)^[j] c) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, d, fun _ hc _ _ => hc⟩
      | succ j ihj =>
        obtain ⟨H, hH_ext, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (algsK 1).b H (aboveAskFree1 i), ?_, ih hH_ext rH, fun c hc y hy => ?_⟩
        · rintro _ ⟨c', hc', y', _, rfl⟩
          exact extStage0_algsK_b_one (hH_ext c' hc') y'
        · rw [Function.iterate_succ_apply']
          exact ⟨_, hH c hc y hy, y, hy, rfl⟩
    have sub (n : ℕ) : SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
        (pair (algsK 1).b K (aboveAskFree1 (i + 1)))
        p (t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, y, ⟨haf, hy⟩, rfl⟩
      have hlt : i < evalM 1 y := lt_of_lt_of_le (lt_add_one i) hy
      obtain ⟨w, hw, hle⟩ := gBodiesRelAt_dy_algsK_b_le_of_askFree1 r₀ haf hlt c x n
      exact ⟨_, hH c hc w hw, hle⟩
    refine (gBodiesAt r₀).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < t + ω ^ i * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨p, pa, _, hj', sub j⟩
  | limit i hi ih =>
    have sub (j : O) (hj : j < i) : SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
        (pair (algsK 1).b K (aboveAskFree1 i)) p (t + ω ^ j) := by
      refine ⟨_, ih j hj hK d, ?_⟩
      rintro x _ _ ⟨c, hc, y, ⟨haf, hy⟩, rfl⟩
      exact ⟨(algsK 1).b c y, ⟨c, hc, y, ⟨haf, hj.le.trans hy⟩, rfl⟩, (gBodiesAt r₀).refl x _⟩
    refine (gBodiesAt r₀).join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

private theorem sStageRelAt_dy_innerAlgK_i_le_of_askFree1 (r₀ : O) {i : O} {y : Tree (sig 1)}
    (haf : ConeDownSTowerNodes.AskFree1 y) (hy : i < evalM 1 y) (a : Tree (sig 2)) (x : Tree (sig 1)) (n : ℕ) :
    ∃ w, aboveAskFree1 i w ∧
      sStageRelAt r₀ x (dy (fun e => (innerAlgK 1).i e (weaken w)) a (n + 1))
        ((innerAlgK 1).i a (weaken y)) := by
  induction haf with
  | z =>
    rw [evalM_zero_tree] at hy
    exact False.elim ((not_lt_of_ge (zero_le (a := i))) hy)
  | s haf' _ =>
    rw [evalM_succ_tree] at hy
    refine ⟨_, ⟨haf', Order.lt_add_one_iff.mp hy⟩, ?_⟩
    intro ds c _ g _ _ w _ ds₀ c₀ r _ _ u₀ _
    change evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken _)) a (n + 1)) x) w) ≤
      evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (.s (weaken _))) x) w)
    rw [innerAlgK_one_i_suc', evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken _)) a (j + 1)) x) w)) n
  | @lim f _ ih =>
    rw [evalM_lim_tree] at hy
    obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hy
    obtain ⟨w, hw, hle⟩ := ih (b + 1) hb
    refine ⟨w, hw, ?_⟩
    intro ds c hc g hg hg' w₀ hw₀ ds₀ c₀ r hx hc₀ u₀ hu₀
    refine (hle ds c hc g hg hg' w₀ hw₀ ds₀ c₀ r hx hc₀ u₀ hu₀).trans ?_
    change evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (b + 1)))) x) w₀) ≤
      evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (.lim fun j => weaken (f j))) x) w₀)
    rw [innerAlgK_one_i_lim', evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (j + 1)))) x) w₀)) b

/-- **Unconditional transfinite `nodesK` for `stTAt r₀ m` on ask-free level-1 trees**,
for every `r₀ : O`, stage `m : ℕ`, and ordinal `i : O`. -/
theorem stTAt_nodes_askFree1 (r₀ : O) (m : ℕ) (i : O) {p t : O} {P : Fam (Tree (sig 2))}
    (d : (stTAt r₀ m).R p t P) :
    (stTAt r₀ m).R p (t + ω ^ i)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (aboveAskFree1 i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]
    refine sTestAt_mono_fam (stTAt r₀ m) ?_ (stTAt_nodes_zero r₀ m d)
    rintro _ ⟨a, ha, y, _, rfl⟩
    exact ⟨a, ha, y, trivial, rfl⟩
  | add_one i ih =>
    rw [opow_add_one]
    refine sRollAt (stTAt r₀ m) (fun a y => (innerAlgK 1).i a (weaken y)) d
      (opow_pos i omega0_pos) (fun h => ih h) ?_
    rintro x _ _ ⟨a, ha, y, ⟨haf, hy⟩, rfl⟩ n
    have hlt : i < evalM 1 y := lt_of_lt_of_le (lt_add_one i) hy
    obtain ⟨w, hw, hle⟩ := sStageRelAt_dy_innerAlgK_i_le_of_askFree1 r₀ haf hlt a x n
    exact ⟨a, ha, w, hw, by rw [stTAt_r]; exact hle⟩
  | limit i hi ih =>
    have sub (j : O) (hj : j < i) : SPartAt r₀ (stTAt r₀ m).r (stTAt r₀ m).R
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (aboveAskFree1 i)) p (t + ω ^ j) := by
      refine ⟨_, ih j hj d, ?_⟩
      rintro x _ _ ⟨a, ha, y, ⟨haf, hy⟩, rfl⟩
      exact ⟨(innerAlgK 1).i a (weaken y), ⟨a, ha, y, ⟨haf, hj.le.trans hy⟩, rfl⟩,
        (stTAt r₀ m).refl x _⟩
    refine (stTAt r₀ m).join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

/-! #### Exact Floor-Preserving `.ask (newSlot (sig 0))` Transfer on `threshStepTree` -/

/-- Exact level-0 floor equivalence of `(algsK 1).b c (threshStepTree q₀ T₀)` and
`(algsK 1).b c T₀` at every level-0 input `w` with `q₀ ≤ evalM 0 w`. -/
theorem gBodiesRelAt_threshStep (q₀ : O) (T₀ : Tree (sig 1)) (c : C (sig 1)) (x : Tree (sig 1)) :
    gBodiesRelAt q₀ x ((algsK 1).b c T₀) ((algsK 1).b c (threshStepTree q₀ T₀)) := by
  intro g _ _ w hw ds c₀ r _ _ u₀ _
  have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w) = w :=
    cast_cast _ _ w
  have hnot : ¬ evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) < q₀ := by
    rw [hcast]; exact not_lt.mpr hw
  rw [threshStepTree, algsK_one_b_ask']
  dsimp only
  rw [evalStage_ask_new]
  change evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c T₀ g x) w) ≤
    evalM 0 (evalStage 0 ds c₀ u₀
      ((algsK 1).b c (@ite _ (evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm w)) < q₀)
        (Classical.dec _) .z T₀) g x) w)
  rw [if_neg hnot]

/-- Exact level-0 floor equivalence of `(innerAlgK 1).i a (weaken (threshStepTree q₀ T₀))` and
`(innerAlgK 1).i a (weaken T₀)` at every level-0 input `w` with `q₀ ≤ evalM 0 w`. -/
theorem sStageRelAt_threshStep (q₀ : O) (T₀ : Tree (sig 1)) (a : Tree (sig 2)) (x : Tree (sig 1)) :
    sStageRelAt q₀ x ((innerAlgK 1).i a (weaken T₀))
      ((innerAlgK 1).i a (weaken (threshStepTree q₀ T₀))) := by
  intro ds c _ g _ _ w hw ds₀ c₀ r _ _ u₀ _
  have heq : evalStage 0 ds₀ c₀ u₀
      (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (threshStepTree q₀ T₀))) x) w =
      evalStage 0 ds₀ c₀ u₀
      (evalStage 1 ds c g ((innerAlgK 1).i a (weaken T₀)) x) w := by
    have h1 : (innerAlgK 1).i a (weaken (threshStepTree q₀ T₀)) =
        .ask (oldSlot (newSlot (sig 0))) fun u =>
          (innerAlgK 1).i a (weaken (@ite _ (evalM 0 (cast (newSlot_get (sig 0)) (cast (oldSlot_get (newSlot (sig 0))) u)) < q₀)
            (Classical.dec _) .z T₀)) := by
      rw [threshStepTree]
      exact innerAlgK_one_i_ask' a (oldSlot (newSlot (sig 0))) _
    rw [h1, evalStage_ask_old, evalStage_ask_new]
    have hcast : cast (newSlot_get (sig 0))
        (cast (oldSlot_get (newSlot (sig 0)))
          (cast (oldSlot_get (newSlot (sig 0))).symm (cast (newSlot_get (sig 0)).symm w))) = w := by
      simp
    have hnot : ¬ evalM 0 (cast (newSlot_get (sig 0))
        (cast (oldSlot_get (newSlot (sig 0)))
          (cast (oldSlot_get (newSlot (sig 0))).symm (cast (newSlot_get (sig 0)).symm w)))) < q₀ := by
      rw [hcast]; exact not_lt.mpr hw
    dsimp only
    exact congrArg
      (fun t => evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((innerAlgK 1).i a (weaken t)) x) w)
      (if_neg hnot)
  exact (congrArg (evalM 0) heq).ge

/-- **Unconditional floor-preserving `gBodiesAt q₀` iteration on `threshStepTree q₀ T₀`:**
for any level-0 threshold `q₀` and any ask-free `T₀ : Tree (sig 1)`, `threshStepTree q₀ T₀`
attains the full `ω ^ evalM 1 T₀` iteration strength in `gBodiesAt q₀` (no `STestAskJoin'` needed). -/
theorem gBodiesAt_threshStep_of_askFree {q₀ p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (d : (gBodiesAt q₀).R p t K)
    {T₀ : Tree (sig 1)} (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    (gBodiesAt q₀).R p (t + ω ^ evalM 1 T₀)
      (pair (algsK 1).b K (one (threshStepTree q₀ T₀))) := by
  apply (gBodiesAt q₀).project (gBodiesAt_nodes_askFree1 q₀ (evalM 1 T₀) hK d)
  rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
  exact ⟨(algsK 1).b c T₀, ⟨c, hc, T₀, ⟨haf, le_rfl⟩, rfl⟩,
    gBodiesRelAt_threshStep q₀ T₀ c x⟩

/-- **Unconditional floor-preserving `stTAt q₀ m` iteration on `threshStepTree q₀ T₀`:**
for every stage `m`, threshold `q₀`, and ask-free `T₀ : Tree (sig 1)`. -/
theorem stTAt_threshStep_of_askFree (m : ℕ) {q₀ p t : O} {P : Fam (Tree (sig 2))}
    (d : (stTAt q₀ m).R p t P)
    {T₀ : Tree (sig 1)} (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    (stTAt q₀ m).R p (t + ω ^ evalM 1 T₀)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one (threshStepTree q₀ T₀))) := by
  apply (stTAt q₀ m).project (stTAt_nodes_askFree1 q₀ m (evalM 1 T₀) d)
  rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
  exact ⟨(innerAlgK 1).i a (weaken T₀), ⟨a, ha, T₀, ⟨haf, le_rfl⟩, rfl⟩, by
    rw [stTAt_r]; exact sStageRelAt_threshStep q₀ T₀ a x⟩

/-- **Unconditional floor-indexed orbit reflection for `threshStepTree q₀ T₀`:**
for every threshold `q₀` and every ask-free `T₀ : Tree (sig 1)`, the level-1 orbit
`nodeF ((algsK 1).b (muK 1) (threshStepTree q₀ T₀) (pendingK 1 0)) .z .z` achieves
`MultiStrongKAt 2 0 _ q₀ (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))` at level-0 floor `q₀`. -/
theorem multiStrongKAt_threshStep_orbit {q₀ : O} {T₀ : Tree (sig 1)}
    (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    MultiStrongKAt 2 0 (by omega) q₀
      (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))
      (nodeF ((algsK 1).b (muK 1) (threshStepTree q₀ T₀) (pendingK 1 0)) .z .z) := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hb : (gBodiesAt q₀).R 0 (0 + ω ^ evalM 1 T₀)
      (pair (algsK 1).b (one (muK 1)) (one (threshStepTree q₀ T₀))) :=
    gBodiesAt_threshStep_of_askFree hK (gBodiesAt_muK_one q₀) haf
  rw [zero_add] at hb
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg : (sGroundAt q₀).R 0 (bill 0 (ω ^ evalM 1 T₀))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (algsK 1).b (one (muK 1)) (one (threshStepTree q₀ T₀)))) :=
    hb le_rfl hG (sBaseAt_pendingK_zero q₀)
  have hbill : bill 0 (ω ^ evalM 1 T₀) = ω ^ (ω ^ evalM 1 T₀) := by simp [bill]
  rw [hbill] at hg
  have hg1 : (sGroundAt q₀).R 0 (ω ^ (ω ^ evalM 1 T₀))
      (one ((algsK 1).b (muK 1) (threshStepTree q₀ T₀) (pendingK 1 0))) := by
    apply (sGroundAt q₀).project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) (threshStepTree q₀ T₀),
      ⟨muK 1, rfl, threshStepTree q₀ T₀, rfl, rfl⟩, rfl⟩, (sGroundAt q₀).refl x _⟩
  exact sOrbit_reflectAt hg1

/-- **Sharp floor-0 vs floor-`threshA0` separation on `threshStepTree threshA0 T₀`:**
for any ask-free `T₀ : Tree (sig 1)`,
1. at floor `r₀ = threshA0`, `sValAt threshA0 (threshStepTree threshA0 T₀) = sValAt threshA0 T₀`
   and the `threshStepTree` orbit unconditionally attains
   `MultiStrongKAt 2 0 _ threshA0 (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))`, while
2. at floor `r₀ = 0`, `psiN 2 0 (sValAt 0 (threshStepTree threshA0 T₀)) ≤ threshA0 < psiN 2 0 (capN 2)`.
This confirms that the `STestAskJoin'` leak of `ConeDownSTowerBandElimination` arises solely from
discarding the level-0 threshold floor `q₀`. -/
theorem threshA0_floor_separation {T₀ : Tree (sig 1)} (haf : ConeDownSTowerNodes.AskFree1 T₀) :
    sValAt threshA0 (threshStepTree threshA0 T₀) = sValAt threshA0 T₀ ∧
    MultiStrongKAt 2 0 (by omega) threshA0
      (psiN 2 1 (ω ^ (ω ^ evalM 1 T₀)))
      (nodeF ((algsK 1).b (muK 1) (threshStepTree threshA0 T₀) (pendingK 1 0)) .z .z) ∧
    psiN 2 0 (sValAt 0 (threshStepTree threshA0 T₀)) ≤ threshA0 ∧
    threshA0 < psiN 2 0 (capN 2) := by
  have hcap := ConeDownTransfer2.strM_mono_threshold_bound T₀
  refine ⟨sValAt_threshStep_eq threshA0 T₀, multiStrongKAt_threshStep_orbit haf, ?_, hcap.2.2.2⟩
  rw [sValAt_zero_eq_sVal, threshStepTree_threshA0_eq]
  exact hcap.2.2.1

end FloorPreservingAsk0

/-! ### Section 6: `R1Calculator` `< ε₀` Kernel Checks & Axiom Audit -/

section R1Checks

theorem r1_cone_down_stower_floor_indexed_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end R1Checks

#print axioms sValAt_zero_eq_sVal
#print axioms sValAt_threshStep_eq
#print axioms sStartAt_zero_iff_sStart
#print axioms stTAt_R_iff_omegaN_one
#print axioms stTAt_biUnion_finset
#print axioms sOrbit_reflectAt
#print axioms multiStrongKAt_pendingK_of_sStartAt
#print axioms level_two_of_sStartAt_zero
#print axioms gBodiesAt_nodes_askFree1
#print axioms stTAt_nodes_askFree1
#print axioms gBodiesAt_threshStep_of_askFree
#print axioms stTAt_threshStep_of_askFree
#print axioms multiStrongKAt_threshStep_orbit
#print axioms threshA0_floor_separation
#print axioms r1_cone_down_stower_floor_indexed_check

end LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed

import LogicUnity.CrossRepo.ConeDownOpusObstruction
import LogicUnity.CrossRepo.ConeDownStrMVeblen
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Level-1 `strM`-Indexed Test Architecture (`STest` / `sGround` / `sExtBodies`),
# Ask-Free `readScoped (zeroK 1)` Lift, and Exact `TopBridge 2 2` (`L 2 < H 5`) Reduction

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2) under the fresh module
`LogicUnity.CrossRepo.ConeDownStrMTest`:

- **Section 1 (`STest`, `SPart`, `SLift`, `sPromote`, `sRoll`, `sRise`):**
  Constructs the level-1 `TestK`-analog `STest` on `Tree (sig 1)` where the tree height `evalM 1`
  is replaced by the supremum strength functional `sVal v := strM 2 0 _ v`, proving `project`,
  `weaken`, `sPromote`, `sRoll`, and `sRise`.
- **Section 2 (`IncStageAt`, `ExtStageAt`, `SCof`, `SBase`, `sGround`, `sExtBodies`):**
  Packages floor-indexed `evalStage 0`-strictness (`IncStageAt p`, `ExtStageAt p`) together with
  `strM`-cofinality (`SCof`) and level-1 reflection (`GenReflect [baseN 2] (fsN 2 1)`) into the
  grounded tests `sGround : STest (U (sig 1))` and `sExtBodies : STest (C (sig 1))`, proving their
  `join` laws unconditionally in ZFC.
- **Section 3 (Unconditional Base/Body Rankings & Ask-Free `SLiftRead`):**
  Proves `sBase_seedK_one`, `sBase_pendingK_zero`, `sBase_nodeF_zero`, `sExtBodies_muK_one`,
  `sExtBodies_zeroK_one`, and the `readScoped (zeroK 1)` lift `SLiftRead` across `.z`, `.s`, and
  `.lim`, yielding `sLiftRead_askFree : AskFree T → SLiftRead 0 (evalM 2 T) (one T)`.
- **Section 4 (Orbit Reflection & Exact `TopBridge 2 2` / `L 2 < H 5` Reduction):**
  Proves `sOrbit_reflect`: any `u` with `sGround.R 0 t (one u)` and `t ≤ capN 2` yields
  `MultiStrongK 2 0 _ (psiN 2 1 t) (nodeF u .z .z)`. Specializing to `pendingK 1 1` and
  `stageRel_nodeF_pendingK_le_succ 0 1` yields the exact reductions
  `topBridge_two_two_of_sExtBodies` and `topBridge_two_two_of_sLiftRead` to `TopBridge 2 2 le_rfl`
  and `L 2 < H 5`, plus the unconditional ask-free corollary `multiStrongK_askFree_readScoped`.
- **Section 5 (`R1Calculator` `< ε₀` Sanity Checks & Axiom Audit).**
-/

namespace LogicUnity.CrossRepo.ConeDownStrMTest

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

/-! ### Section 1: Level-1 `strM`-Indexed Test Architecture (`STest`, `sPromote`, `sRoll`, `sRise`) -/

section StrMTestArch

/-- The level-0 supremum strength functional on `Tree (sig 1)` at `N = 2`. -/
noncomputable abbrev sVal (v : Tree (sig 1)) : O :=
  strM 2 0 (by omega) v

theorem sVal_le_omegaN (v : Tree (sig 1)) : sVal v ≤ ΩN 2 :=
  strM_le_omegaN (N := 2) (k := 0) (by omega) v

theorem omegaN_one_le_sVal (v : Tree (sig 1)) : ΩN 1 ≤ sVal v :=
  (multiStrongK_iff_le_strM (N := 2) (k := 0) (by omega)
    (omegaN_strictMono (by omega : 1 < 2)) v).mp
    (multiStrongK_omegaN_all (N := 2) (k := 0) (by omega) v)

theorem sVal_mono_stageRel {v₁ v₂ : Tree (sig 1)}
    (h : ∀ x : Tree (sig 0), stageRel 0 x v₁ v₂) : sVal v₁ ≤ sVal v₂ :=
  strM_mono_stageRel (N := 2) (k := 0) (by omega) h

abbrev SRel (α : Type) := Tree (sig 1) → α → α → Prop

def SDrop {α : Type} (r : SRel α) (p : O) (P L : Fam α) : Prop :=
  ∀ ⦃x : Tree (sig 1)⦄, p ≤ sVal x → ∀ ⦃v⦄, P v → ∃ u, L u ∧ r x u v

def SPart {α : Type} (r : SRel α) (R : Check α) (P : Fam α) (q w : O) : Prop :=
  ∃ L, R q w L ∧ SDrop r q P L

/-- Level-1 test structure on `Tree (sig 1)` using `sVal = strM 2 0` in place of `evalM 1`
and `GenHull [baseN 2] (fsN 2 1)`. -/
structure STest (α : Type) where
  r : SRel α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, SPart r R P b w) →
    (∀ a, E a → p < a → a < ΩN 2 → ∀ z < t, GenHull [baseN 2] (fsN 2 1) a z →
      ∃ q < a, ∃ w, z < w ∧ SPart r R P q w) → R p t P

theorem STest.project {α : Type} (A : STest α) {p t : O} {P Q : Fam α}
    (d : A.R p t P) (l : SDrop A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem STest.weaken {α : Type} (A : STest α) {p q t w : O} {P : Fam α}
    (d : A.R p t P) (h : p ≤ q) (hw : w ≤ t) : A.R q w P := by
  have u : SPart A.r A.R P p t := ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ _ z _ => ⟨p, h.trans_lt l, t, z.trans_le hw, u⟩

def SLift {α β : Type} (A : STest α) (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def sPromote {α β : Type} (A : STest α) (op : α → β → α)
    (r : SRel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : STest β where
  r := r
  refl := re
  R := SLift A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : SPart r (SLift A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPart A.r A.R (pair op G P) c (bill v w) := by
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

/-- Rolling iteration (`2^(n+1)` steps) for any `STest`. -/
theorem sRoll {α β : Type} (A : STest α) (op : α → β → α)
    {p t w : O} {P Q : Fam α} {L : Fam β}
    (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L))
    (sel : ∀ ⦃x : Tree (sig 1)⦄, p ≤ sVal x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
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
  have sub (n : ℕ) : SPart A.r A.R Q p (t + w * ((2 ^ (n + 1) : ℕ) : O)) := by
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

/-- Successor lift rule (`t ↦ t + 1`) for `SLift`. -/
theorem sRise {α β : Type} (A : STest α) (op : α → β → α) (s : β → β)
    {p t : O} {L : Fam β}
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g (n + 1)) (op g (s b)))
    (d : SLift A op p t L) : SLift A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [bill, opow_add_one]
  refine sRoll A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

end StrMTestArch

/-! ### Section 2: `IncStageAt`, `ExtStageAt`, `SCof`, `SBase`, `sGround`, and `sExtBodies` -/

section GroundAndBodies

/-- Floor-indexed `evalStage 0`-strictness on `U (sig 1)`: `g` strictly advances `evalStage 0`
at every input `v : Tree (sig 1)` with `p ≤ sVal v`. -/
def IncStageAt (p : O) (g : U (sig 1)) : Prop :=
  ∀ ⦃v : Tree (sig 1)⦄, p ≤ sVal v →
  ∀ (ds : List (Tree (sig 1))) (c : C (sig 0)) (r : O) (x : Tree (sig 0)),
    r ≤ evalM 0 x → ExtC 0 r c → ∀ (u : U (sig 0)), IncK 0 r u →
    evalM 0 (evalStage 0 ds c u v x) < evalM 0 (evalStage 0 ds c u (g v) x)

theorem incStageAt_of_incStage {p : O} {g : U (sig 1)} (hg : IncStage 0 g) : IncStageAt p g :=
  fun v _ ds c r x hx hc u hu => hg ds c r x hx hc u hu v

theorem incStageAt_mono {p q : O} {g : U (sig 1)} (hpq : p ≤ q) (hg : IncStageAt p g) :
    IncStageAt q g :=
  fun _ hv => hg (hpq.trans hv)

theorem sVal_le_of_incStageAt {p : O} {g : U (sig 1)} (hg : IncStageAt p g)
    {v : Tree (sig 1)} (hv : p ≤ sVal v) : sVal v ≤ sVal (g v) :=
  sVal_mono_stageRel fun x ds c r hx hc u hu => (hg hv ds c r x hx hc u hu).le

/-- Pointwise `stageRel 0` ordering on `U (sig 1)` at a given input `x : Tree (sig 1)`. -/
def sGroundRel (x : Tree (sig 1)) (g f : U (sig 1)) : Prop :=
  ∀ w : Tree (sig 0), stageRel 0 w (g x) (f x)

theorem sGroundRel_refl (x : Tree (sig 1)) (g : U (sig 1)) : sGroundRel x g g :=
  fun _ _ _ _ _ _ _ _ => le_rfl

theorem sGroundRel_trans {x : Tree (sig 1)} {g₁ g₂ g₃ : U (sig 1)}
    (h₁ : sGroundRel x g₁ g₂) (h₂ : sGroundRel x g₂ g₃) : sGroundRel x g₁ g₃ :=
  fun w ds c r hx hc u hu => (h₁ w ds c r hx hc u hu).trans (h₂ w ds c r hx hc u hu)

theorem sVal_le_of_sGroundRel {x : Tree (sig 1)} {g f : U (sig 1)}
    (h : sGroundRel x g f) : sVal (g x) ≤ sVal (f x) :=
  sVal_mono_stageRel h

/-- Cofinality of a family `G : Fam (U (sig 1))` below `a` under `sVal = strM 2 0`. -/
def SCof (G : Fam (U (sig 1))) (a : O) : Prop :=
  ∀ y < a, ∃ g, G g ∧ ∃ x : Tree (sig 1), y ≤ sVal x ∧ sVal (g x) < a

/-- Base lower test on `U (sig 1)` using `sVal = strM 2 0` and `GenReflect [baseN 2] (fsN 2 1)`. -/
def SBase : Check (U (sig 1)) := fun p t G =>
  (∀ ⦃g⦄, G g → IncStageAt p g) ∧
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ sVal x → sVal x < ΩN 2 → sVal x < sVal (g x)) ∧
  ∀ ⦃a⦄, p < a → a < ΩN 2 → SCof G a → GenReflect [baseN 2] (fsN 2 1) a t

/-- Grounded `STest` on `U (sig 1)`. -/
def sGround : STest (U (sig 1)) where
  r := sGroundRel
  refl := sGroundRel_refl
  R := SBase
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    refine ⟨?_, ?_, ?_⟩
    · intro g hg v hv ds c r x hx hc u₀ hu₀
      obtain ⟨w, hw, hle⟩ := s (bp.trans hv) hg
      exact (d.1 hw (bp.trans hv) ds c r x hx hc u₀ hu₀).trans_le (hle x ds c r hx hc u₀ hu₀)
    · intro g hg x hx hx_lt
      obtain ⟨w, hw, hle⟩ := s (bp.trans hx) hg
      exact (d.2.1 hw (bp.trans hx) hx_lt).trans_le (sVal_le_of_sGroundRel hle)
    · intro a pa ha_lt c
      have close {q w} (qa : q < a)
          (v : SPart sGroundRel SBase G q w) :
          GenReflect [baseN 2] (fsN 2 1) a w := by
        obtain ⟨J, j, s'⟩ := v
        apply j.2.2 qa ha_lt
        intro y ya
        obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
        obtain ⟨w', hw', m⟩ := s' ((le_max_left ..).trans hx) hg
        exact ⟨_, hw', _, (le_max_right ..).trans hx, (sVal_le_of_sGroundRel m).trans_lt l⟩
      have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
      rw [GenReflect]
      refine ⟨e, ?_⟩
      intro z hz f y l
      obtain ⟨q, qa, w, j, v⟩ := co a e pa ha_lt z hz f
      obtain ⟨b', h', k', r'⟩ := (close qa v).sub j f l
      exact ⟨b', h', k', r'⟩

/-- Floor-indexed `evalStage 0`-extensivity on `C (sig 1)`: `c` strictly advances `g v`
whenever `p ≤ q`, `IncStageAt q g`, and `q ≤ sVal v`. -/
def ExtStageAt (p : O) (c : C (sig 1)) : Prop :=
  ∀ ⦃q : O⦄, p ≤ q → ∀ ⦃g : U (sig 1)⦄, IncStageAt q g →
  ∀ ⦃v : Tree (sig 1)⦄, q ≤ sVal v →
  ∀ (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O) (x : Tree (sig 0)),
    r ≤ evalM 0 x → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
    evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x)

theorem extStageAt_mono {p q : O} {c : C (sig 1)} (hpq : p ≤ q) (hc : ExtStageAt p c) :
    ExtStageAt q c :=
  fun _ hqr => hc (hpq.trans hqr)

theorem incStageAt_of_extStageAt {p q : O} {c : C (sig 1)} (hc : ExtStageAt p c) (hpq : p ≤ q)
    {g : U (sig 1)} (hg : IncStageAt q g) : IncStageAt q (c g) :=
  fun _ hv ds c₀ r x hx hc₀ u₀ hu₀ =>
    (hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans (hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀)

/-- Relation for `sExtBodies`: `sGroundRel` domination on all `IncStageAt (sVal x)` arguments `g`. -/
def sExtBodiesRel (x : Tree (sig 1)) (b c : C (sig 1)) : Prop :=
  ∀ (g : U (sig 1)), IncStageAt (sVal x) g → sGroundRel x (b g) (c g)

/-- Extensive body test on `C (sig 1)` under `sGround`. -/
def sExtBodies : STest (C (sig 1)) where
  r := sExtBodiesRel
  refl := fun x b g _ => sGroundRel_refl x (b g)
  R := fun p t P => (∀ ⦃c⦄, P c → ExtStageAt p c) ∧ SLift sGround (fun g b => b g) p t P
  join := by
    rintro p t P ⟨b₀, hb₀, u₀, L₀, d₀, s₀⟩ co
    constructor
    · intro c hc q hpq g hg v hv ds c₀ r x hx hc₀ u₁ hu₁
      obtain ⟨b₁, hb₁, hle⟩ := s₀ (hb₀.trans (hpq.trans hv)) hc
      exact (d₀.1 hb₁ (hb₀.trans hpq) hg hv ds c₀ r x hx hc₀ u₁ hu₁).trans_le
        (hle g (incStageAt_mono hv hg) x ds c₀ r hx hc₀ u₁ hu₁)
    · intro q v G pq d
      have sub {b w} (h : SPart sExtBodiesRel
            (fun p' t' P' => (∀ ⦃c⦄, P' c → ExtStageAt p' c) ∧ SLift sGround (fun g b => b g) p' t' P')
            P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
          SPart sGround.r sGround.R (pair (fun g b => b g) G P) c (bill v w) := by
        obtain ⟨L, l, s⟩ := h
        have d' : sGround.R c v G := sGround.weaken d qc le_rfl
        refine ⟨_, l.2 bc d', ?_⟩
        rintro x hx _ ⟨g, hg, y, hy, rfl⟩
        obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
        exact ⟨_, ⟨g, hg, u, hu, rfl⟩, hle g (incStageAt_mono hx (d'.1 hg))⟩
      have h₀ : SPart sExtBodiesRel
            (fun p' t' P' => (∀ ⦃c⦄, P' c → ExtStageAt p' c) ∧ SLift sGround (fun g b => b g) p' t' P')
            P b₀ u₀ := ⟨L₀, d₀, s₀⟩
      refine sGround.join ⟨q, le_rfl, _, sub h₀ (hb₀.trans pq) le_rfl⟩ ?_
      intro a e qa ha_lt z hz c
      rcases eq_zero_or_pos t with rfl | ht
      · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u₀)))),
          sub h₀ (hb₀.trans pq) le_rfl⟩
      obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c ht v hz
      obtain ⟨b', ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
      exact ⟨_, max_lt ba qa, bill v w,
        m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
        sub s (le_max_left ..) (le_max_right ..)⟩

end GroundAndBodies

/-! ### Section 3: Unconditional Base/Body Rankings & Ask-Free `readScoped (zeroK 1)` Lift -/

section RankingsAndAskFreeLift

private theorem evalM_evalStage_lt_nodeF_zero_at {q : O} {g : U (sig 1)} (hg : IncStageAt q g)
    {v : Tree (sig 1)} (hv : q ≤ sVal v)
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) {r : O} {x : Tree (sig 0)}
    (hx : r ≤ evalM 0 x) (hc₀ : ExtC 0 r c₀) {u₀ : U (sig 0)} (hu₀ : IncK 0 r u₀) :
    evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) := by
  have hgv : q ≤ sVal (g v) := hv.trans (sVal_le_of_incStageAt hg hv)
  have hdy : dy g v 1 = g (g v) := rfl
  rw [nodeF, evalStage_lim, evalM_lim_tree]
  exact (hg hgv ds c₀ r x hx hc₀ u₀ hu₀).trans_le
    (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy g v (n + 1)) x)) 0)

private theorem evalM_evalStage_nodeF_zero_le_nodeF_at {q : O} (t₀ : Tree (sig 1)) :
    ∀ {g : U (sig 1)}, IncStageAt q g →
    ∀ {v : Tree (sig 1)}, q ≤ sVal v →
    ∀ (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O) (x : Tree (sig 0)),
      r ≤ evalM 0 x → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g t₀ v) x) := by
  induction t₀ with
  | z => intro _ _ _ _ _ _ _ _ _ _ _ _; exact le_rfl
  | s t₀ ih =>
    intro g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hinc1 : IncStageAt q (nodeF g t₀) := fun w hw ds' c' r' x' hx' hc' u' hu' =>
      (hg hw ds' c' r' x' hx' hc' u' hu').trans
        ((evalM_evalStage_lt_nodeF_zero_at hg hw ds' c' hx' hc' hu').trans_le
          (ih hg hw ds' c' r' x' hx' hc' u' hu'))
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeF (nodeF g t₀) t₀ v) x) :=
      (ih hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
        ((evalM_evalStage_lt_nodeF_zero_at hinc1 hv ds c₀ hx hc₀ hu₀).le.trans
          (ih hinc1 hv ds c₀ r x hx hc₀ u₀ hu₀))
    have hdy : dy (fun e => nodeF e t₀) g 1 = nodeF (nodeF g t₀) t₀ := rfl
    conv_rhs => rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeF e t₀) g (n + 1) v) x)) 0)
  | lim f ih =>
    intro g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    conv_rhs => rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g (f (n + 1)) v) x)) 0)
  | ask i f ih =>
    intro g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hi : ¬ i.val < (sig 0).length := by simp [sig]
    have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i hi
    subst heq
    conv_rhs => rw [nodeF, evalStage_ask_new]
    exact ih _ hg hv ds c₀ r x hx hc₀ u₀ hu₀

private theorem evalM_evalStage_nodeF_zero_le_foldReqF_at {q : O}
    (i : Fin (sig 1).length) (H : (sig 1).get i → U (sig 1) → U (sig 1))
    (hH : ∀ z g, IncStageAt q g → ∀ {v}, q ≤ sVal v →
      ∀ ds c₀ r x, r ≤ evalM 0 x → ExtC 0 r c₀ → ∀ u₀, IncK 0 r u₀ →
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (H z g v) x))
    (t₀ : Tree (sig 1)) :
    ∀ {g : U (sig 1)}, IncStageAt q g →
    ∀ {v : Tree (sig 1)}, q ≤ sVal v →
    ∀ (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O) (x : Tree (sig 0)),
      r ≤ evalM 0 x → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (foldReqF i H g t₀ v) x) := by
  induction t₀ with
  | z =>
    intro g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hi : ¬ i.val < (sig 0).length := by simp [sig]
    have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i hi
    subst heq
    rw [foldReqF, evalStage_ask_new]
    exact hH _ g hg hv ds c₀ r x hx hc₀ u₀ hu₀
  | s t₀ ih =>
    intro g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hinc1 : IncStageAt q (foldReqF i H g t₀) := fun w hw ds' c' r' x' hx' hc' u' hu' =>
      (hg hw ds' c' r' x' hx' hc' u' hu').trans
        ((evalM_evalStage_lt_nodeF_zero_at hg hw ds' c' hx' hc' hu').trans_le
          (ih hg hw ds' c' r' x' hx' hc' u' hu'))
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (foldReqF i H (foldReqF i H g t₀) t₀ v) x) :=
      (ih hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
        ((evalM_evalStage_lt_nodeF_zero_at hinc1 hv ds c₀ hx hc₀ hu₀).le.trans
          (ih hinc1 hv ds c₀ r x hx hc₀ u₀ hu₀))
    have hdy : dy (fun e => foldReqF i H e t₀) g 1 = foldReqF i H (foldReqF i H g t₀) t₀ := rfl
    conv_rhs => rw [foldReqF, evalStage_lim, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqF i H e t₀) g (n + 1) v) x)) 0)
  | lim f ih =>
    intro g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    conv_rhs => rw [foldReqF, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqF i H g (f (n + 1)) v) x)) 0)
  | ask j f ih =>
    intro g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hj : ¬ j.val < (sig 0).length := by simp [sig]
    have heq : j = newSlot (sig 0) := eq_newSlot_of_not_old j hj
    subst heq
    conv_rhs => rw [foldReqF, evalStage_ask_new]
    exact ih _ hg hv ds c₀ r x hx hc₀ u₀ hu₀

private theorem algsK_one_eq :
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

theorem sGroundRel_nodeF_zero_le_muK_one {q : O} {g : U (sig 1)} (hg : IncStageAt q g)
    {v : Tree (sig 1)} (hv : q ≤ sVal v) :
    sGroundRel v (nodeF g .z) (muK 1 g) := by
  intro x ds c₀ r hx hc₀ u₀ hu₀
  change evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) ≤
    evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).f g v v) x)
  rw [algsK_one_eq]
  dsimp only [reqAlgs, nodeAlgs]
  exact evalM_evalStage_nodeF_zero_le_foldReqF_at ⟨0, by simp [sig, extend]⟩ _
    (fun _ _ hg' {_} hv' ds' c' r' x' hx' hc' u' hu' =>
      evalM_evalStage_nodeF_zero_le_nodeF_at _ hg' hv' ds' c' r' x' hx' hc' u' hu')
    v hg hv ds c₀ r x hx hc₀ u₀ hu₀

theorem extStageAt_muK_one : ExtStageAt 0 (muK 1) := by
  intro q _ g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
  exact (evalM_evalStage_lt_nodeF_zero_at hg hv ds c₀ hx hc₀ hu₀).trans_le
    (sGroundRel_nodeF_zero_le_muK_one hg hv x ds c₀ r hx hc₀ u₀ hu₀)

private theorem evalM_evalStage_lt_nodeB_zero_at {p q : O} {c : C (sig 1)} (hc : ExtStageAt p c)
    (hpq : p ≤ q) {g : U (sig 1)} (hg : IncStageAt q g) {v : Tree (sig 1)} (hv : q ≤ sVal v)
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) {r : O} {x : Tree (sig 0)}
    (hx : r ≤ evalM 0 x) (hc₀ : ExtC 0 r c₀) {u₀ : U (sig 0)} (hu₀ : IncK 0 r u₀) :
    evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) := by
  have hcg : IncStageAt q (c g) := incStageAt_of_extStageAt hc hpq hg
  have hdy : dy c g 1 = c (c g) := rfl
  rw [nodeB, evalStage_lim, evalM_lim_tree]
  exact (hc hpq hcg hv ds c₀ r x hx hc₀ u₀ hu₀).trans_le
    (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (n + 1) v) x)) 0)

private theorem evalM_evalStage_nodeB_zero_le_nodeB_at {p : O} (t₀ : Tree (sig 1)) :
    ∀ {c : C (sig 1)}, ExtStageAt p c →
    ∀ {q : O}, p ≤ q → ∀ {g : U (sig 1)}, IncStageAt q g →
    ∀ {v : Tree (sig 1)}, q ≤ sVal v →
    ∀ (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O) (x : Tree (sig 0)),
      r ≤ evalM 0 x → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c t₀ g v) x) := by
  induction t₀ with
  | z => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact le_rfl
  | s t₀ ih =>
    intro c hc q hpq g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hext1 : ExtStageAt p (nodeB c t₀) := fun q' hpq' g' hg' w hw ds' c' r' x' hx' hc' u' hu' =>
      (hc hpq' hg' hw ds' c' r' x' hx' hc' u' hu').trans
        ((evalM_evalStage_lt_nodeB_zero_at hc hpq' hg' hw ds' c' hx' hc' hu').trans_le
          (ih hc hpq' hg' hw ds' c' r' x' hx' hc' u' hu'))
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c t₀) t₀ g v) x) :=
      (ih hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
        ((evalM_evalStage_lt_nodeB_zero_at hext1 hpq hg hv ds c₀ hx hc₀ hu₀).le.trans
          (ih hext1 hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀))
    have hdy : dy (fun e => nodeB e t₀) c 1 = nodeB (nodeB c t₀) t₀ := rfl
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e t₀) c (n + 1) g v) x)) 0)
  | lim f ih =>
    intro c hc q hpq g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (f (n + 1)) g v) x)) 0)
  | ask i f ih =>
    intro c hc q hpq g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hi : ¬ i.val < (sig 0).length := by simp [sig]
    have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i hi
    subst heq
    conv_rhs => rw [nodeB, evalStage_ask_new]
    exact ih _ hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀

private theorem evalM_evalStage_nodeB_zero_le_foldReqB_at {p : O}
    (i : Fin (sig 1).length) (H : (sig 1).get i → C (sig 1) → C (sig 1))
    (hH : ∀ z c, ExtStageAt p c → ∀ {q}, p ≤ q → ∀ {g}, IncStageAt q g →
      ∀ {v}, q ≤ sVal v →
      ∀ ds c₀ r x, r ≤ evalM 0 x → ExtC 0 r c₀ → ∀ u₀, IncK 0 r u₀ →
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (H z c g v) x))
    (t₀ : Tree (sig 1)) :
    ∀ {c : C (sig 1)}, ExtStageAt p c →
    ∀ {q : O}, p ≤ q → ∀ {g : U (sig 1)}, IncStageAt q g →
    ∀ {v : Tree (sig 1)}, q ≤ sVal v →
    ∀ (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O) (x : Tree (sig 0)),
      r ≤ evalM 0 x → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB i H c t₀ g v) x) := by
  induction t₀ with
  | z =>
    intro c hc q hpq g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hi : ¬ i.val < (sig 0).length := by simp [sig]
    have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i hi
    subst heq
    rw [foldReqB, evalStage_ask_new]
    exact hH _ c hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀
  | s t₀ ih =>
    intro c hc q hpq g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hext1 : ExtStageAt p (foldReqB i H c t₀) := fun q' hpq' g' hg' w hw ds' c' r' x' hx' hc' u' hu' =>
      (hc hpq' hg' hw ds' c' r' x' hx' hc' u' hu').trans
        ((evalM_evalStage_lt_nodeB_zero_at hc hpq' hg' hw ds' c' hx' hc' hu').trans_le
          (ih hc hpq' hg' hw ds' c' r' x' hx' hc' u' hu'))
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB i H (foldReqB i H c t₀) t₀ g v) x) :=
      (ih hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
        ((evalM_evalStage_lt_nodeB_zero_at hext1 hpq hg hv ds c₀ hx hc₀ hu₀).le.trans
          (ih hext1 hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀))
    have hdy : dy (fun e => foldReqB i H e t₀) c 1 = foldReqB i H (foldReqB i H c t₀) t₀ := rfl
    conv_rhs => rw [foldReqB, evalStage_lim, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqB i H e t₀) c (n + 1) g v) x)) 0)
  | lim f ih =>
    intro c hc q hpq g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    conv_rhs => rw [foldReqB, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB i H c (f (n + 1)) g v) x)) 0)
  | ask j f ih =>
    intro c hc q hpq g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
    have hj : ¬ j.val < (sig 0).length := by simp [sig]
    have heq : j = newSlot (sig 0) := eq_newSlot_of_not_old j hj
    subst heq
    conv_rhs => rw [foldReqB, evalStage_ask_new]
    exact ih _ hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀

theorem sExtBodiesRel_nodeB_zero_le_zeroK_one {p : O} {c : C (sig 1)} (hc : ExtStageAt p c)
    {v : Tree (sig 1)} (hv : p ≤ sVal v) :
    sExtBodiesRel v (nodeB c .z) (zeroK 1 c) := by
  intro g hg x ds c₀ r hx hc₀ u₀ hu₀
  change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
    evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c v g v) x)
  rw [algsK_one_eq]
  dsimp only [reqAlgs, nodeAlgs]
  exact evalM_evalStage_nodeB_zero_le_foldReqB_at ⟨0, by simp [sig, extend]⟩ _
    (fun _ _ hc' {_} hpq' {_} hg' {_} hv' ds' c₀' r' x' hx' hc₀' u₀' hu₀' =>
      evalM_evalStage_nodeB_zero_le_nodeB_at _ hc' hpq' hg' hv' ds' c₀' r' x' hx' hc₀' u₀' hu₀')
    v hc hv hg le_rfl ds c₀ r x hx hc₀ u₀ hu₀

theorem extStageAt_zeroK_one {p : O} {c : C (sig 1)} (hc : ExtStageAt p c) :
    ExtStageAt p (zeroK 1 c) := by
  intro q hpq g hg v hv ds c₀ r x hx hc₀ u₀ hu₀
  exact (hc hpq hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
    ((evalM_evalStage_lt_nodeB_zero_at hc hpq hg hv ds c₀ hx hc₀ hu₀).trans_le
      (sExtBodiesRel_nodeB_zero_le_zeroK_one hc (hpq.trans hv) g (incStageAt_mono hv hg)
        x ds c₀ r hx hc₀ u₀ hu₀))

/-- `seedK 1` satisfies `sGround.R 0 0 (one (seedK 1))` unconditionally. -/
theorem sBase_seedK_one : sGround.R 0 0 (one (seedK 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ rfl
    exact incStageAt_of_incStage (incStage_seedK 0)
  · rintro _ rfl x _ hx_lt
    exact (lt_add_of_pos_right (sVal x) (opow_pos (sVal x) omega0_pos)).trans_le
      (strM_seedK_ge (N := 2) (k := 0) (by omega) hx_lt)
  · intro a pa ha_lt hcof
    rw [GenReflect]
    refine ⟨?_, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
    have hlog : Ordinal.log ω a < a :=
      (Ordinal.lt_opow_iff_log_lt one_lt_omega0 pa.ne').mp h
    obtain ⟨_, rfl, x, hx, hlt⟩ := hcof (Ordinal.log ω a) hlog
    have hx_lt : sVal x < ΩN 2 := by
      by_contra! hge
      have hge' : sVal x = ΩN 2 := le_antisymm (sVal_le_omegaN x) hge
      have htop : ΩN 2 ≤ sVal (seedK 1 x) :=
        hge' ▸ sVal_le_of_incStageAt (incStageAt_of_incStage (incStage_seedK 0)) (zero_le (a := _))
      exact (hlt.trans ha_lt).not_ge htop
    have hlog1 : Ordinal.log ω a + 1 < a := by
      have hgt : sVal x < sVal (seedK 1 x) :=
        (lt_add_of_pos_right (sVal x) (opow_pos (sVal x) omega0_pos)).trans_le
          (strM_seedK_ge (N := 2) (k := 0) (by omega) hx_lt)
      exact (Order.add_one_le_of_lt (hx.trans_lt hgt)).trans_lt hlt
    obtain ⟨_, rfl, x', hx', hlt'⟩ := hcof (Ordinal.log ω a + 1) hlog1
    have hx'_lt : sVal x' < ΩN 2 := by
      by_contra! hge
      have hge' : sVal x' = ΩN 2 := le_antisymm (sVal_le_omegaN x') hge
      have htop : ΩN 2 ≤ sVal (seedK 1 x') :=
        hge' ▸ sVal_le_of_incStageAt (incStageAt_of_incStage (incStage_seedK 0)) (zero_le (a := _))
      exact (hlt'.trans ha_lt).not_ge htop
    have hpow : ω ^ (Ordinal.log ω a + 1) < a :=
      ((opow_le_opow_right omega0_pos hx').trans
        (le_add_self.trans (strM_seedK_ge (N := 2) (k := 0) (by omega) hx'_lt))).trans_lt hlt'
    exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 a).not_gt hpow

/-- `pendingK 1 0` satisfies `sGround.R 0 0 (one (pendingK 1 0))` unconditionally. -/
theorem sBase_pendingK_zero : sGround.R 0 0 (one (pendingK 1 0)) := by
  apply sGround.project sBase_seedK_one
  rintro v _ _ rfl
  refine ⟨seedK 1, rfl, fun x ds c₀ r hx hc₀ u₀ hu₀ => ?_⟩
  have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (seedK 1 v) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeF (seedK 1) .z v) x) :=
    (evalM_evalStage_lt_nodeF_zero_at (incStageAt_of_incStage (incStage_seedK 0))
      (zero_le (a := _)) ds c₀ hx hc₀ hu₀).le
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

/-- `nodeF · .z` advances `sGround.R p t P` by `+ 1` unconditionally. -/
theorem sBase_nodeF_zero {p t : O} {P : Fam (U (sig 1))} (d : sGround.R p t P) :
    sGround.R p (t + 1) (pair nodeF P (one .z)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ v hv ds c₀ r x hx hc₀ u₀ hu₀
    exact (d.1 hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
      (evalM_evalStage_lt_nodeF_zero_at (d.1 hg) hv ds c₀ hx hc₀ hu₀)
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ v hv hv_lt
    have h1 : sVal v < sVal (g v) := d.2.1 hg hv hv_lt
    have h2 : sVal (g v) ≤ sVal (nodeF g .z v) :=
      sVal_mono_stageRel fun x ds c₀ r hx hc₀ u₀ hu₀ =>
        (evalM_evalStage_lt_nodeF_zero_at (d.1 hg) hv ds c₀ hx hc₀ hu₀).le
    exact h1.trans_le h2
  · intro a pa ha_lt hcof
    have horb : ∀ ⦃g⦄, P g → ∀ ⦃v : Tree (sig 1)⦄, p ≤ sVal v → sVal (nodeF g .z v) < a →
        sVal v < ⨆ n : ℕ, sVal (dy g v n) ∧
        (⨆ n : ℕ, sVal (dy g v n)) < a ∧
        GenReflect [baseN 2] (fsN 2 1) (⨆ n : ℕ, sVal (dy g v n)) t := by
      intro g hg v hv hlt_a
      have hdy_le_nodeF : ∀ n : ℕ, sVal (dy g v n) ≤ sVal (nodeF g .z v) := by
        intro n
        apply sVal_mono_stageRel
        intro x ds c₀ r hx hc₀ u₀ hu₀
        rw [nodeF, evalStage_lim, evalM_lim_tree]
        rcases n with _ | n
        · have hdy0 : dy g v 0 = g v := rfl
          rw [hdy0]
          have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) <
              evalM 0 (evalStage 0 ds c₀ u₀ (g (g v)) x) :=
            d.1 hg (hv.trans (sVal_le_of_incStageAt (d.1 hg) hv)) ds c₀ r x hx hc₀ u₀ hu₀
          have hdy1 : dy g v 1 = g (g v) := rfl
          exact hstep.le.trans (hdy1 ▸ Ordinal.le_iSup
            (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g v (j + 1)) x)) 0)
        · exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g v (j + 1)) x)) n
      have hiter_ge_p : ∀ k : ℕ, p ≤ sVal (g^[k] v) := by
        intro k
        induction k with
        | zero => simpa using hv
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (sVal_le_of_incStageAt (d.1 hg) ih)
      have hiter_lt_om2 : ∀ k : ℕ, sVal (g^[k] v) < ΩN 2 := by
        intro k
        have hle_dy : sVal (g^[k] v) ≤ sVal (dy g v k) := by
          have hk : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
          have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → sVal (g^[m₁] v) ≤ sVal (g^[m₂] v) := by
            intro m₁ m₂ hm
            induction hm with
            | refl => exact le_rfl
            | @step m _ ih =>
              rw [Function.iterate_succ_apply']
              exact ih.trans (sVal_le_of_incStageAt (d.1 hg) (hiter_ge_p m))
          simpa [O10Gain2.dy] using hmono k (2 ^ k) hk
        exact (hle_dy.trans (hdy_le_nodeF k)).trans_lt (hlt_a.trans ha_lt)
      have hiter_strict : StrictMono (fun k : ℕ => sVal (g^[k] v)) := by
        apply strictMono_nat_of_lt_succ
        intro k
        rw [Function.iterate_succ_apply']
        exact d.2.1 hg (hiter_ge_p k) (hiter_lt_om2 k)
      let c := ⨆ n : ℕ, sVal (dy g v n)
      have hvc : sVal v < c := by
        have h0 : sVal v < sVal (g v) := d.2.1 hg hv (hiter_lt_om2 0)
        have hdy0 : dy g v 0 = g v := rfl
        exact h0.trans_le (hdy0 ▸ Ordinal.le_iSup (fun n => sVal (dy g v n)) 0)
      have hca : c < a := (ciSup_le hdy_le_nodeF).trans_lt hlt_a
      have hcof_c : SCof P c := by
        intro y hy
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
        refine ⟨g, hg, dy g v n, hn.le, ?_⟩
        have hstep1 : sVal (g (dy g v n)) < sVal (dy g v (n + 2)) := by
          have h2 : 2 ^ n + 1 < 2 ^ (n + 2) := by
            have : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
            have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
            omega
          simpa [O10Gain2.dy, ← Function.iterate_succ_apply'] using hiter_strict h2
        exact hstep1.trans_le (Ordinal.le_iSup (fun j => sVal (dy g v j)) (n + 2))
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
        have hle : Ordinal.log ω a + 1 < ⨆ n : ℕ, sVal (dy g v n) :=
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

/-- `muK 1` satisfies `sExtBodies.R 0 0 (one (muK 1))` unconditionally. -/
theorem sExtBodies_muK_one : sExtBodies.R 0 0 (one (muK 1)) := by
  refine ⟨by rintro _ rfl; exact extStageAt_muK_one, ?_⟩
  intro q v G _ d
  rw [bill, opow_zero]
  apply sGround.project (sBase_nodeF_zero d)
  rintro x hx _ ⟨g, hg, _, rfl, rfl⟩
  exact ⟨nodeF g .z, ⟨g, hg, .z, rfl, rfl⟩, sGroundRel_nodeF_zero_le_muK_one (d.1 hg) hx⟩

/-- `zeroK 1` advances `sExtBodies.R p t P` to `sExtBodies.R p (t + 1)` unconditionally. -/
theorem sExtBodies_zeroK_one {p t : O} {P : Fam (C (sig 1))} (d : sExtBodies.R p t P) :
    sExtBodies.R p (t + 1) (fun c' => ∃ c, P c ∧ c' = zeroK 1 c) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact extStageAt_zeroK_one (d.1 hc)
  · intro q v G pq dg
    rw [bill, opow_add_one]
    refine sRoll sGround (fun g b => b g) (L := P) dg (opow_pos _ omega0_pos)
      (fun h => by simpa only [bill] using d.2 pq h) ?_
    rintro x hx _ ⟨g, hg, _, ⟨c, hc, rfl⟩, rfl⟩ n
    refine ⟨g, hg, c, hc, ?_⟩
    have h1 : sGroundRel x (dy c g (n + 1)) (nodeB c .z g) := by
      intro w ds c₀ r hw hc₀ u₀ hu₀
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (j + 1) x) w)) n
    have h2 : sGroundRel x (nodeB c .z g) (zeroK 1 c g) :=
      sExtBodiesRel_nodeB_zero_le_zeroK_one (d.1 hc) (pq.trans hx) g (incStageAt_mono hx (dg.1 hg))
    exact sGroundRel_trans h1 h2

/-- `SLift` of `sExtBodies` along `readScoped (zeroK 1)` on `Tree (sig 2)`. -/
def SLiftRead : Check (Tree (sig 2)) :=
  SLift sExtBodies (readScoped (zeroK 1))

theorem sLiftRead_z : SLiftRead 0 0 (one .z) := by
  intro q v K _ d
  rw [bill, opow_zero]
  apply sExtBodies.project (sExtBodies_zeroK_one d)
  rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
  exact ⟨zeroK 1 c, ⟨c, hc, rfl⟩, sExtBodies.refl x _⟩

theorem sLiftRead_s {p α : O} {L : Fam (Tree (sig 2))} (d : SLiftRead p α L) :
    SLiftRead p (α + 1) (fun w => ∃ t, L t ∧ w = .s t) := by
  refine sRise sExtBodies (readScoped (zeroK 1)) Tree.s ?_ d
  intro x c t n g _ w ds c₀ r hw hc₀ u₀ hu₀
  change evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun d => readScoped (zeroK 1) d t) c (n + 1) g x) w) ≤
    evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun j => dy (fun d => readScoped (zeroK 1) d t) c j g x) w)
  rw [evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup
    (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun d => readScoped (zeroK 1) d t) c (j + 1) g x) w)) n

theorem sLiftRead_lim {p : O} {f : ℕ → O} {T : ℕ → Tree (sig 2)}
    (h : ∀ n : ℕ, SLiftRead p (f n) (one (T n))) :
    SLiftRead p (⨆ n : ℕ, f (n + 1)) (one (.lim T)) := by
  intro q v K pq d
  have hsub (n : ℕ) : SPart sExtBodies.r sExtBodies.R
      (pair (readScoped (zeroK 1)) K (one (.lim T))) q (bill v (f (n + 1))) := by
    refine ⟨_, h (n + 1) pq d, ?_⟩
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    refine ⟨readScoped (zeroK 1) c (T (n + 1)), ⟨c, hc, T (n + 1), rfl, rfl⟩, ?_⟩
    intro g _ w ds c₀ r hw hc₀ u₀ hu₀
    change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (T (n + 1)) g x) w) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun j => readScoped (zeroK 1) c (T j) g x) w)
    rw [evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (T (j + 1)) g x) w)) n
  refine sExtBodies.join ⟨q, le_rfl, _, hsub 0⟩ ?_
  intro a ea qa _ z hz hc
  rcases eq_zero_or_pos (⨆ n : ℕ, f (n + 1)) with heq | hpos
  · rw [heq] at hz
    exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := _)))),
      hsub 0⟩
  obtain ⟨y, hy, _, hm⟩ := interpolate_gen (N := 2) (k := 1) (by omega) ea hc hpos v hz
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
  exact ⟨q, qa, bill v (f (n + 1)),
    hm.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hn))),
    hsub n⟩

/-- Ask-free trees in `Tree (sig 2)`. -/
inductive AskFree : Tree (sig 2) → Prop
  | z : AskFree .z
  | s {t : Tree (sig 2)} : AskFree t → AskFree (.s t)
  | lim {f : ℕ → Tree (sig 2)} : (∀ n, AskFree (f n)) → AskFree (.lim f)

/-- Every ask-free `T : Tree (sig 2)` achieves `SLiftRead 0 (evalM 2 T) (one T)` unconditionally. -/
theorem sLiftRead_askFree {T : Tree (sig 2)} (h : AskFree T) :
    SLiftRead 0 (evalM 2 T) (one T) := by
  induction h with
  | z =>
    rw [evalM_zero_tree]
    exact sLiftRead_z
  | @s t _ ih =>
    rw [evalM_succ_tree]
    intro q v K pq d
    apply sExtBodies.project (sLiftRead_s ih pq d)
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨readScoped (zeroK 1) c (.s t), ⟨c, hc, .s t, ⟨t, rfl, rfl⟩, rfl⟩, sExtBodies.refl x _⟩
  | @lim f _ ih =>
    rw [evalM_lim_tree]
    exact sLiftRead_lim (f := fun n => evalM 2 (f n)) ih

end RankingsAndAskFreeLift

/-! ### Section 4: Orbit Reflection & Exact `TopBridge 2 2` (`L 2 < H 5`) Reduction -/

section OrbitAndBridge

/-- **Orbit Reflection in `sGround`:**
Any `u : U (sig 1)` satisfying `sGround.R 0 t (one u)` forces
`MultiStrongK 2 0 _ (psiN 2 1 t) (nodeF u .z .z)`. -/
theorem sOrbit_reflect {u : U (sig 1)} {t : O} (hu : sGround.R 0 t (one u)) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 t) (nodeF u .z .z) := by
  have hpsi_lt : psiN 2 1 t < ΩN 2 := (psiN_spec 2 1 t).2.1
  rw [multiStrongK_iff_le_strM (N := 2) (k := 0) (by omega) hpsi_lt]
  have hdy_le_nodeF : ∀ n : ℕ, sVal (dy u .z n) ≤ sVal (nodeF u .z .z) := by
    intro n
    apply sVal_mono_stageRel
    intro x ds c₀ r hx hc₀ u₀ hu₀
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    rcases n with _ | n
    · have hdy0 : dy u .z 0 = u .z := rfl
      rw [hdy0]
      have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (u .z) x) <
          evalM 0 (evalStage 0 ds c₀ u₀ (u (u .z)) x) :=
        hu.1 rfl (zero_le (a := _)) ds c₀ r x hx hc₀ u₀ hu₀
      have hdy1 : dy u .z 1 = u (u .z) := rfl
      exact hstep.le.trans (hdy1 ▸ Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy u .z (j + 1)) x)) 0)
    · exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy u .z (j + 1)) x)) n
  rcases eq_or_lt_of_le (sVal_le_omegaN (nodeF u .z .z)) with htop | hlt_om2
  · exact hpsi_lt.le.trans_eq htop.symm
  · have hiter_lt : ∀ k : ℕ, sVal (u^[k] .z) < ΩN 2 := by
      intro k
      have hk : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
      have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → sVal (u^[m₁] .z) ≤ sVal (u^[m₂] .z) := by
        intro m₁ m₂ hm
        induction hm with
        | refl => exact le_rfl
        | @step m _ ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (sVal_le_of_incStageAt (hu.1 rfl) (zero_le (a := _)))
      have hle_dy : sVal (u^[k] .z) ≤ sVal (dy u .z k) := by
        simpa [O10Gain2.dy] using hmono k (2 ^ k) hk
      exact (hle_dy.trans (hdy_le_nodeF k)).trans_lt hlt_om2
    have hiter_strict : StrictMono (fun k : ℕ => sVal (u^[k] .z)) := by
      apply strictMono_nat_of_lt_succ
      intro k
      rw [Function.iterate_succ_apply']
      exact hu.2.1 rfl (zero_le (a := _)) (hiter_lt k)
    let a := ⨆ n : ℕ, sVal (dy u .z n)
    have ha_le : a ≤ sVal (nodeF u .z .z) := ciSup_le hdy_le_nodeF
    have ha_lt : a < ΩN 2 := ha_le.trans_lt hlt_om2
    have hbase_lt : baseN 1 < a := by
      have h0 : baseN 1 ≤ sVal .z := by simpa [baseN] using omegaN_one_le_sVal .z
      have h1 : sVal .z < sVal (u .z) := hu.2.1 rfl (zero_le (a := _)) (hiter_lt 0)
      have hdy0 : dy u .z 0 = u .z := rfl
      exact (h0.trans_lt h1).trans_le (hdy0 ▸ Ordinal.le_iSup (fun n => sVal (dy u .z n)) 0)
    have ha_pos : (0 : O) < a := (omegaN_pos 1).trans hbase_lt
    have hcof : SCof (one u) a := by
      intro y hy
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
      refine ⟨u, rfl, dy u .z n, hn.le, ?_⟩
      have hpow : 2 ^ n + 1 < 2 ^ (n + 2) := by
        have h1 : 1 < 2 ^ n ∨ n = 0 := by
          rcases n with _ | n
          · exact Or.inr rfl
          · exact Or.inl (by
              have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n)
              omega)
        rcases h1 with hgt | rfl
        · have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
          have h3 : 2 ^ (n + 1) < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self (n + 1))
          omega
        · norm_num
      have hstep : sVal (u (dy u .z n)) < sVal (dy u .z (n + 2)) := by
        simpa [O10Gain2.dy, ← Function.iterate_succ_apply'] using hiter_strict hpow
      exact hstep.trans_le (Ordinal.le_iSup (fun j => sVal (dy u .z j)) (n + 2))
    have href : GenReflect [baseN 2] (fsN 2 1) a t := hu.2.2 ha_pos ha_lt hcof
    have hpsi_le_a : psiN 2 1 t ≤ a := genPsi_le hbase_lt href
    exact hpsi_le_a.trans ha_le

/-- Any `sExtBodies` ranking of `readScoped (zeroK 1) (muK 1) T` at level `t`
yields `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ t))` on `nodeF (readScoped (zeroK 1) (muK 1) T (pendingK 1 0)) .z .z`. -/
theorem multiStrongK_of_sExtBodies_readScoped {T : Tree (sig 2)} {t : O}
    (h : sExtBodies.R 0 t (one (readScoped (zeroK 1) (muK 1) T))) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ω ^ t))
      (nodeF (readScoped (zeroK 1) (muK 1) T (pendingK 1 0)) .z .z) := by
  have hg : sGround.R 0 (bill 0 t)
      (pair (fun g b => b g) (one (pendingK 1 0)) (one (readScoped (zeroK 1) (muK 1) T))) :=
    h.2 le_rfl sBase_pendingK_zero
  have hg1 : sGround.R 0 (ω ^ t) (one (readScoped (zeroK 1) (muK 1) T (pendingK 1 0))) := by
    have hbill : bill 0 t = ω ^ t := by simp [bill]
    rw [hbill] at hg
    apply sGround.project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, readScoped (zeroK 1) (muK 1) T, rfl, rfl⟩, sGround.refl x _⟩
  exact sOrbit_reflect hg1

/-- **Unconditional Ask-Free Collapse Lower Bound:**
For every ask-free `T : Tree (sig 2)`, `nodeF (readScoped (zeroK 1) (muK 1) T (pendingK 1 0)) .z .z`
achieves `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ (ω ^ evalM 2 T)))`. -/
theorem multiStrongK_askFree_readScoped {T : Tree (sig 2)} (hT : AskFree T) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ω ^ (ω ^ evalM 2 T)))
      (nodeF (readScoped (zeroK 1) (muK 1) T (pendingK 1 0)) .z .z) := by
  have hbody : sExtBodies.R 0 (bill 0 (evalM 2 T))
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one T)) :=
    sLiftRead_askFree hT le_rfl sExtBodies_muK_one
  have hbody1 : sExtBodies.R 0 (ω ^ evalM 2 T) (one (readScoped (zeroK 1) (muK 1) T)) := by
    have hbill : bill 0 (evalM 2 T) = ω ^ evalM 2 T := by simp [bill]
    rw [hbill] at hbody
    apply sExtBodies.project hbody
    rintro x _ _ rfl
    exact ⟨_, ⟨muK 1, rfl, T, rfl, rfl⟩, sExtBodies.refl x _⟩
  exact multiStrongK_of_sExtBodies_readScoped hbody1

/-- **Exact `TopBridge 2 2` / `L 2 < H 5` Reduction from `sExtBodies`:**
Ranking `readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z)` at `capN 2` in `sExtBodies`
implies `TopBridge 2 2 le_rfl` and hence `L 2 < H 5`. -/
theorem topBridge_two_two_of_sExtBodies
    (h : sExtBodies.R 0 (capN 2) (one (readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z)))) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 := by
  have hnode : MultiStrongK 2 0 (by omega) (psiN 2 1 (capN 2))
      (nodeF (pendingK 1 1) .z .z) := by
    have h1 := multiStrongK_of_sExtBodies_readScoped h
    rw [capN_E 2] at h1
    simpa only [pendingK_succ] using h1
  have htop : TopBridge 2 2 le_rfl := by
    rw [topBridge_two_iff_strM]
    have hle1 : psiN 2 1 (capN 2) ≤ strM 2 0 (by omega) (nodeF (pendingK 1 1) .z .z) :=
      (multiStrongK_iff_le_strM (N := 2) (k := 0) (by omega) (psiN_spec 2 1 (capN 2)).2.1 _).mp hnode
    have hle2 : strM 2 0 (by omega) (nodeF (pendingK 1 1) .z .z) ≤
        strM 2 0 (by omega) (pendingK 1 2 .z) :=
      strM_mono_stageRel (N := 2) (k := 0) (by omega) fun x =>
        stageRel_nodeF_pendingK_le_succ 0 1 x .z
    exact hle1.trans hle2
  exact ⟨htop, topBridge_level le_rfl htop⟩

/-- **Exact `TopBridge 2 2` / `L 2 < H 5` Reduction from `SLiftRead`:**
Lifting `pendingK 2 0 .z` to `capN 2` in `SLiftRead` implies `TopBridge 2 2 le_rfl` and `L 2 < H 5`. -/
theorem topBridge_two_two_of_sLiftRead
    (h : SLiftRead 0 (capN 2) (one (pendingK 2 0 .z))) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 := by
  have hbody : sExtBodies.R 0 (bill 0 (capN 2))
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z))) :=
    h le_rfl sExtBodies_muK_one
  have hbody1 : sExtBodies.R 0 (capN 2) (one (readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z))) := by
    have hbill : bill 0 (capN 2) = capN 2 := by simp [bill, capN_E 2]
    rw [hbill] at hbody
    apply sExtBodies.project hbody
    rintro x _ _ rfl
    exact ⟨_, ⟨muK 1, rfl, pendingK 2 0 .z, rfl, rfl⟩, sExtBodies.refl x _⟩
  exact topBridge_two_two_of_sExtBodies hbody1

end OrbitAndBridge

/-! ### Section 5: `R1Calculator` `< ε₀` Sanity Checks & Axiom Audit -/

section SanityAndAxioms

theorem r1_cone_down_strm_test_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end SanityAndAxioms

#print axioms sGround
#print axioms sExtBodies
#print axioms sBase_seedK_one
#print axioms sBase_pendingK_zero
#print axioms sBase_nodeF_zero
#print axioms sExtBodies_muK_one
#print axioms sExtBodies_zeroK_one
#print axioms sLiftRead_askFree
#print axioms sOrbit_reflect
#print axioms multiStrongK_askFree_readScoped
#print axioms topBridge_two_two_of_sExtBodies
#print axioms topBridge_two_two_of_sLiftRead
#print axioms r1_cone_down_strm_test_check

end LogicUnity.CrossRepo.ConeDownStrMTest


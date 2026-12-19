import LogicUnity.CrossRepo.ConeDownSTowerFloorBypass
import LogicUnity.CrossRepo.ConeDownFamilyUnionJoin
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Family-Measured `FTestAt r₀` Tower,
# Unconditional `sGroundAt` / `L 2 < H 5` Bridge, `floorJoin` Cofinality Transfer,
# and Floor-0 Non-Stabilizing `.ask (newSlot (sig 0))` Ranking to `ω ^ ε₀` on `captureNewest`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStart`)
under the fresh module `LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk`:

- **Section 1 (`νF`, `imageG`, `fGroundAt r₀`, `fBodiesAt r₀`, `ftTAt r₀ m`, `≤ Ω₁` Collapse,
  and Binary/Finite Union Closure):**
  Implements Steps 2–5 of the `e0c361e` hand-off by replacing pointwise `sValAt r₀` in `SCofAt r₀`
  and `SBaseAt r₀` with the family-strength functional `nuF r₀ X := strAtF 2 0 _ r₀ X` applied to
  operator-family images `imageG G X`, while reusing the exact `STestAt r₀` / `SDropAt r₀`
  combinators (since `p ≤ nuF r₀ X` implies `p ≤ sValAt r₀ x` for every `x ∈ X`). Builds
  `fGroundAt r₀`, `fBodiesAt r₀`, `stageFAt r₀ m` / `ftTAt r₀ m`, `FMultiAt r₀`, `FStartAt r₀`,
  and proves `≤ Ω₁` level-1 floor-collapse and empty/binary/`Finset` union closure at every `r₀`.
- **Section 2 (Unconditional Bridge to `sGroundAt r₀`, Base Rankings, `FStartAt r₀ → L 2 < H 5`,
  and `[1, B]` Band Elimination):**
  Proves `fGroundAt_to_sGroundAt` (specializing `X := one x` using antitonicity of `strAtF`),
  `fBaseAt_seedK_one`, `fBaseAt_pendingK_zero`, `fBaseAt_nodeF_zero` (via the iterated family
  orbit `W_k = { g^[k] x | g ∈ G, x ∈ X }` where `W_{k+1} ⊆ imageG G W_k`), `fBodiesAt_muK_one`,
  `fOrbit_reflectAt`, `fMultiAt_boost`, `fMultiAt_tower`, `multiStrongKAt_pendingK_of_fStartAt`,
  `level_two_of_fStartAt` (for every `r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z)`), and
  `fStartAt_of_nodes_above_lt_psiN_zero` (eliminating `[1, B]` for any `B < psiN 2 1 0`).
- **Section 3 (Unconditional Ask-Free Iteration at Every Floor `r₀`):**
  Proves `fBodiesAt_rise`, `fBodiesAt_nodes_zero`, `fBodiesAt_nodes_askFree1`,
  `ftTAt_rise`, `ftTAt_nodes_zero`, and `ftTAt_nodes_askFree1` for every `r₀`, `m`, and `i`.
- **Section 4 (Exact `floorJoin` Cofinality Transfer & Unconditional Floor-0 `.ask (newSlot (sig 0))`
  Ranking to `ω ^ ε₀` on `captureNewest`):**
  Proves `fCofAt_branchFam_of_askFam_lt_nextEps` for every `r₀` and `r₀ ≤ q' < nfp (ω ^ ·) (r₀ + 1)`,
  exact `< ε₀` floor-invariance of `nuF`, unconditional floor-0 `.ask (newSlot (sig 0))` transfer
  `fBodiesAt_zero_askFam_of_lt_eps0` and `ftTAt_zero_askFam_of_lt_eps0`, and the first
  unconditional floor-0 non-stabilizing `.ask (newSlot (sig 0))` rankings in the `S`/`F`-tower:
  `fBodiesAt_zero_captureNewest_eps0`, `ftTAt_zero_captureNewest_eps0`, and
  `multiStrongK_captureNewest_orbit_eps0` (`MultiStrongKAt 2 0 _ 0 (psiN 2 1 (ω ^ (ω ^ eps0)))`).
- **Section 5 (`R1Calculator` `< ε₀` Verification & `#print axioms`).**

Honest scope: this module does NOT prove `FStartAt r₀`, `SStartAt r₀`, `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. At floor `r₀ = 0`, the `floorJoin` cofinality transfer reaches `ω ^ ε₀` (not
`ω ^ Ω₁`) because `nfp (ω ^ ·) (0 + 1) = ε₀` and `nuF q'` agrees with `nuF 0` only for `q' < ε₀`.
-/

namespace LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk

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
open LogicUnity.CrossRepo.ConeDownSTowerFloorBypass
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownFamilyUnionJoin

private abbrev O := Ordinal.{0}

/-! ### Section 1: `nuF`, `imageG`, `fGroundAt r₀`, `fBodiesAt r₀`, `ftTAt r₀ m`,
`≤ Ω₁` Floor-Collapse, and Binary/Finite Union Closure -/

section FamilyMeasuredTower

/-- Level-0 floor-indexed family strength functional `νF r₀ X := strAtF 2 0 _ r₀ X`. -/
noncomputable abbrev nuF (r₀ : O) (X : Fam (Tree (sig 1))) : O :=
  strAtF 2 0 (by omega) r₀ X

/-- Image of a family `X : Fam (Tree (sig 1))` under an operator family `G : Fam (U (sig 1))`. -/
def imageG (G : Fam (U (sig 1))) (X : Fam (Tree (sig 1))) : Fam (Tree (sig 1)) :=
  fun v => ∃ g, G g ∧ ∃ x, X x ∧ v = g x

theorem nuF_one_eq_sValAt (r₀ : O) (x : Tree (sig 1)) :
    nuF r₀ (one x) = sValAt r₀ x := rfl

theorem nuF_le_omegaN (r₀ : O) (X : Fam (Tree (sig 1))) :
    nuF r₀ X ≤ ΩN 2 :=
  strAtF_le_omegaN (N := 2) (k := 0) (by omega) r₀ X

theorem omegaN_one_le_nuF (r₀ : O) (X : Fam (Tree (sig 1))) :
    ΩN 1 ≤ nuF r₀ X :=
  (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) (omegaN_strictMono (by omega : 1 < 2)) X).mp
    (multiStrongKF_omegaN_all (N := 2) (k := 0) (by omega) r₀ X)

theorem nuF_mono_r {r₀ r₁ : O} (hr : r₀ ≤ r₁) (X : Fam (Tree (sig 1))) :
    nuF r₀ X ≤ nuF r₁ X :=
  strAtF_mono_q (N := 2) (k := 0) (by omega) hr X

theorem nuF_antitone (r₀ : O) {P Q : Fam (Tree (sig 1))} (hsub : ∀ u, Q u → P u) :
    nuF r₀ P ≤ nuF r₀ Q :=
  strAtF_antitone (N := 2) (k := 0) (by omega) r₀ hsub

theorem nuF_le_sValAt_of_mem {r₀ : O} {X : Fam (Tree (sig 1))} {x : Tree (sig 1)} (hx : X x) :
    nuF r₀ X ≤ sValAt r₀ x :=
  nuF_antitone r₀ fun _ hu => hu ▸ hx

/-- Family-level `stageRelAt 0 r₀` dominance transfers through `nuF r₀`. -/
theorem nuF_le_of_dom {r₀ : O} {P Q : Fam (Tree (sig 1))}
    (hdom : ∀ v, Q v → ∃ u, P u ∧ stageRelAt 0 r₀ u v) :
    nuF r₀ P ≤ nuF r₀ Q := by
  refine csSup_le' fun γ ⟨hγ, hP⟩ => ?_
  refine le_csSup ⟨ΩN 2, fun _ h => h.1.le⟩ ⟨hγ, ?_⟩
  refine multiStrongKF_project hP fun x hx v hv => ?_
  obtain ⟨u, hu, hrel⟩ := hdom v hv
  exact ⟨u, hu, hrel x hx⟩

/-- `SDropAt r₀ (sGroundRelAt r₀) q G J` immediately orders `nuF r₀ (imageG J X) ≤ nuF r₀ (imageG G X)`
for any family `X` with `q ≤ nuF r₀ X` (since `q ≤ nuF r₀ X ≤ sValAt r₀ x` for every `x ∈ X`). -/
theorem nuF_imageG_le_of_sDropAt {r₀ q : O} {G J : Fam (U (sig 1))}
    (s : SDropAt r₀ (sGroundRelAt r₀) q G J) {X : Fam (Tree (sig 1))} (hX : q ≤ nuF r₀ X) :
    nuF r₀ (imageG J X) ≤ nuF r₀ (imageG G X) := by
  refine nuF_le_of_dom ?_
  rintro _ ⟨g, hg, x, hx, rfl⟩
  obtain ⟨w, hw, hrel⟩ := s (hX.trans (nuF_le_sValAt_of_mem hx)) hg
  exact ⟨w x, ⟨w, hw, x, hx, rfl⟩, hrel⟩

/-- If every `g ∈ G` is `IncStageAtR r₀ p`, then `nuF r₀ X ≤ nuF r₀ (imageG G X)` whenever
`p ≤ nuF r₀ X`. -/
theorem nuF_le_imageG_of_incStageAtR {r₀ p : O} {G : Fam (U (sig 1))}
    (hG : ∀ ⦃g⦄, G g → IncStageAtR r₀ p g) {X : Fam (Tree (sig 1))} (hX : p ≤ nuF r₀ X) :
    nuF r₀ X ≤ nuF r₀ (imageG G X) := by
  refine nuF_le_of_dom ?_
  rintro _ ⟨g, hg, x, hx, rfl⟩
  refine ⟨x, hx, fun w hw ds c r hr hc u hu => ?_⟩
  exact (hG hg (hX.trans (nuF_le_sValAt_of_mem hx)) ds c r w hw hr hc u hu).le

/-- Self-billing lower bound for `seedK 1` on arbitrary families `X` at every floor `r₀`. -/
theorem nuF_imageG_seedK_ge {r₀ : O} {X : Fam (Tree (sig 1))} (hX : nuF r₀ X < ΩN 2) :
    bill (nuF r₀ X) (nuF r₀ X) ≤ nuF r₀ (imageG (one (seedK 1)) X) := by
  have hb : bill (nuF r₀ X) (nuF r₀ X) < ΩN 2 :=
    plus (omegaN_succ_E 1) hX (pow (omegaN_succ_E 1) hX)
  have h1 := strAtF_algsK_i_ge (N := 2) (k := 0) (by omega) (p := r₀) (P := X) (Q := X) hb
  refine h1.trans (nuF_antitone r₀ ?_)
  rintro _ ⟨_, rfl, x, hx, rfl⟩
  exact ⟨x, hx, x, hx, rfl⟩

/-- Family-measured cofinality below `a` at level-0 floor `r₀`. -/
def FCofAt (r₀ : O) (G : Fam (U (sig 1))) (a : O) : Prop :=
  ∀ y < a, ∃ X : Fam (Tree (sig 1)), y ≤ nuF r₀ X ∧ nuF r₀ (imageG G X) < a

/-- Family-measured base test `FBaseAt r₀ p t G` on `U (sig 1)`. -/
def FBaseAt (r₀ : O) : Check (U (sig 1)) := fun p t G =>
  (∀ ⦃g⦄, G g → IncStageAtR r₀ p g) ∧
  (∀ ⦃X : Fam (Tree (sig 1))⦄, p ≤ nuF r₀ X → nuF r₀ X < ΩN 2 →
    nuF r₀ X < nuF r₀ (imageG G X)) ∧
  ∀ ⦃a⦄, p < a → a < ΩN 2 → FCofAt r₀ G a → GenReflect [baseN 2] (fsN 2 1) a t

/-- Ground family-measured `STestAt r₀` on `U (sig 1)`. -/
def fGroundAt (r₀ : O) : STestAt r₀ (U (sig 1)) where
  r := sGroundRelAt r₀
  refl := sGroundRelAt_refl r₀
  R := FBaseAt r₀
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    refine ⟨?_, ?_, ?_⟩
    · intro g hg v hv ds c r x hx0 hx hc u₀ hu₀
      obtain ⟨w, hw, hle⟩ := s (bp.trans hv) hg
      exact (d.1 hw (bp.trans hv) ds c r x hx0 hx hc u₀ hu₀).trans_le
        (hle x hx0 ds c r hx hc u₀ hu₀)
    · intro X hX hX_lt
      exact (d.2.1 (bp.trans hX) hX_lt).trans_le (nuF_imageG_le_of_sDropAt s (bp.trans hX))
    · intro a pa ha_lt c
      have close {q w} (qa : q < a)
          (v : SPartAt r₀ (sGroundRelAt r₀) (FBaseAt r₀) G q w) :
          GenReflect [baseN 2] (fsN 2 1) a w := by
        obtain ⟨J, j, s'⟩ := v
        apply j.2.2 qa ha_lt
        intro y ya
        obtain ⟨X, hX, l⟩ := c _ (max_lt qa ya)
        exact ⟨X, (le_max_right ..).trans hX,
          (nuF_imageG_le_of_sDropAt s' ((le_max_left ..).trans hX)).trans_lt l⟩
      have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
      rw [GenReflect]
      refine ⟨e, ?_⟩
      intro z hz f y l
      obtain ⟨q, qa, w, j, v⟩ := co a e pa ha_lt z hz f
      obtain ⟨b', h', k', r'⟩ := (close qa v).sub j f l
      exact ⟨b', h', k', r'⟩

/-- Lifting rule of a body family in `fGroundAt r₀`, tested on globally strict operators. -/
def FLiftAt (r₀ : O) (p t : O) (P : Fam (C (sig 1))) : Prop :=
  ∀ ⦃q v : O⦄ ⦃G : Fam (U (sig 1))⦄, p ≤ q → (∀ g, G g → IncStage 0 g) →
    (fGroundAt r₀).R q v G → (fGroundAt r₀).R q (bill v t) (pair (fun g b => b g) G P)

/-- Family-measured body test `fBodiesAt r₀` on `C (sig 1)`. -/
def fBodiesAt (r₀ : O) : STestAt r₀ (C (sig 1)) where
  r := gBodiesRelAt r₀
  refl := fun x b g _ _ => sGroundRelAt_refl r₀ x (b g)
  R := FLiftAt r₀
  join := by
    rintro p t P ⟨b₀, hb₀, u₀, L₀, d₀, s₀⟩ co
    intro q v G pq hG d
    have sub {b w} (h : SPartAt r₀ (gBodiesRelAt r₀) (FLiftAt r₀) P b w)
        {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPartAt r₀ (fGroundAt r₀).r (fGroundAt r₀).R (pair (fun g b => b g) G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' : (fGroundAt r₀).R c v G := (fGroundAt r₀).weaken d qc le_rfl
      refine ⟨_, l bc hG d', ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, hle g (hG g hg) (incStageAtR_mono hx (d'.1 hg))⟩
    have h₀ : SPartAt r₀ (gBodiesRelAt r₀) (FLiftAt r₀) P b₀ u₀ := ⟨L₀, d₀, s₀⟩
    refine (fGroundAt r₀).join ⟨q, le_rfl, _, sub h₀ (hb₀.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u₀)))), sub h₀ (hb₀.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c ht v hz
    obtain ⟨b', ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Stage-0 lifting rule along `readScoped (zeroK 1)` in `fBodiesAt r₀`. -/
def FLiftGAt (r₀ : O) : Check (Tree (sig 2)) := fun p t L =>
  ∀ ⦃q v : O⦄ ⦃K : Fam (C (sig 1))⦄, p ≤ q → (∀ c, K c → GExt c) →
    (fBodiesAt r₀).R q v K → (fBodiesAt r₀).R q (bill v t) (pair (readScoped (zeroK 1)) K L)

/-- Stage 0 of the family-measured tower. -/
def stage0FAt (r₀ : O) : STestAt r₀ (Tree (sig 2)) where
  r := sStageRelAt r₀
  refl := sStageRelAt_refl r₀
  R := FLiftGAt r₀
  join := by
    intro p t P first co q v K pq hK d
    have sub {b w} (h : SPartAt r₀ (sStageRelAt r₀) (FLiftGAt r₀) P b w)
        {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R (pair (readScoped (zeroK 1)) K P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' := (fBodiesAt r₀).weaken d qc le_rfl
      refine ⟨_, l bc hK d', ?_⟩
      rintro x hx _ ⟨c', hc', y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨c', hc', u, hu, rfl⟩, fun g hg hg' => hle [] c' (hK c' hc') g hg hg'⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine (fBodiesAt r₀).join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt w hw c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hw.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u)))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c ht v hw
    obtain ⟨b, ba, w', j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w',
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Full family-measured tower: stage `m + 1` promotes stage `m` along `(algsK 2).i`. -/
def stageFAt (r₀ : O) : ℕ → {A : STestAt r₀ (Tree (sig 2)) // A.r = sStageRelAt r₀}
  | 0 => ⟨stage0FAt r₀, rfl⟩
  | m + 1 => ⟨sPromoteAt (stageFAt r₀ m).1 (algsK 2).i (sStageRelAt r₀) (sStageRelAt_refl r₀)
      (fun {x v w} h d => by
        rw [(stageFAt r₀ m).2]
        intro ds c hc g hg hg'
        exact h (d :: ds) c hc g hg hg'), rfl⟩

abbrev ftTAt (r₀ : O) (m : ℕ) : STestAt r₀ (Tree (sig 2)) := (stageFAt r₀ m).1

theorem ftTAt_r (r₀ : O) (m : ℕ) : (ftTAt r₀ m).r = sStageRelAt r₀ := (stageFAt r₀ m).2

/-- Multi-stage level-one strength in the family-measured tower. -/
def FMultiAt (r₀ α : O) (T : Tree (sig 2)) : Prop :=
  ∀ m : ℕ, (ftTAt r₀ m).R 0 α (one T)

/-- Family-measured start target `FStartAt r₀`. -/
def FStartAt (r₀ : O) : Prop := FMultiAt r₀ (ΩN 2) .z

/-! #### Exact `≤ Ω₁` level-1 floor-collapse at every `r₀` -/

theorem not_fCofAt_of_le_omegaN_one {r₀ : O} {G : Fam (U (sig 1))} {a : O}
    (ha_pos : 0 < a) (ha_le : a ≤ ΩN 1) : ¬ FCofAt r₀ G a := by
  intro hcof
  obtain ⟨X, _, hlt⟩ := hcof 0 ha_pos
  exact (omegaN_one_le_nuF r₀ (imageG G X)).not_gt (hlt.trans_le ha_le)

theorem fGroundAt_R_iff_omegaN_one {r₀ p t : O} (hp : p ≤ ΩN 1) {G : Fam (U (sig 1))} :
    (fGroundAt r₀).R p t G ↔ (fGroundAt r₀).R (ΩN 1) t G := by
  constructor
  · intro h; exact (fGroundAt r₀).weaken h hp le_rfl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro g hg; exact (incStageAtR_iff_omegaN_one hp).mpr (h.1 hg)
    · intro X _ hX_lt; exact h.2.1 (omegaN_one_le_nuF r₀ X) hX_lt
    · intro a pa ha_lt hcof
      rcases le_or_gt a (ΩN 1) with ha1 | ha1
      · exact False.elim (not_fCofAt_of_le_omegaN_one ((zero_le (a := p)).trans_lt pa) ha1 hcof)
      · exact h.2.2 ha1 ha_lt hcof

theorem fGroundAt_R_iff_zero_of_le_omegaN_one {r₀ p t : O} (hp : p ≤ ΩN 1) {G : Fam (U (sig 1))} :
    (fGroundAt r₀).R p t G ↔ (fGroundAt r₀).R 0 t G :=
  (fGroundAt_R_iff_omegaN_one hp).trans (fGroundAt_R_iff_omegaN_one (zero_le (a := ΩN 1))).symm

theorem fBodiesAt_R_iff_omegaN_one {r₀ p t : O} (hp : p ≤ ΩN 1) {K : Fam (C (sig 1))} :
    (fBodiesAt r₀).R p t K ↔ (fBodiesAt r₀).R (ΩN 1) t K := by
  constructor
  · intro h; exact (fBodiesAt r₀).weaken h hp le_rfl
  · intro h q v G pq hG d
    rcases le_or_gt q (ΩN 1) with hq | hq
    · have d1 : (fGroundAt r₀).R (ΩN 1) v G := (fGroundAt_R_iff_omegaN_one hq).mp d
      exact (fGroundAt_R_iff_omegaN_one hq).mpr (h le_rfl hG d1)
    · exact h hq.le hG d

theorem ftTAt_R_iff_omegaN_one (r₀ : O) : ∀ (m : ℕ) {p t : O}, p ≤ ΩN 1 →
    ∀ {P : Fam (Tree (sig 2))}, (ftTAt r₀ m).R p t P ↔ (ftTAt r₀ m).R (ΩN 1) t P
  | 0, p, t, hp, P => by
    constructor
    · intro h; exact (ftTAt r₀ 0).weaken h hp le_rfl
    · intro h q v K pq hK d
      rcases le_or_gt q (ΩN 1) with hq | hq
      · have d1 : (fBodiesAt r₀).R (ΩN 1) v K := (fBodiesAt_R_iff_omegaN_one hq).mp d
        exact (fBodiesAt_R_iff_omegaN_one hq).mpr (h le_rfl hK d1)
      · exact h hq.le hK d
  | m + 1, p, t, hp, P => by
    constructor
    · intro h; exact (ftTAt r₀ (m + 1)).weaken h hp le_rfl
    · intro h q v G pq d
      rcases le_or_gt q (ΩN 1) with hq | hq
      · have d1 : (ftTAt r₀ m).R (ΩN 1) v G := (ftTAt_R_iff_omegaN_one r₀ m hq).mp d
        exact (ftTAt_R_iff_omegaN_one r₀ m hq).mpr (h le_rfl d1)
      · exact h hq.le d

/-! #### Empty, Binary & Finite Union Closure for `fGroundAt`, `fBodiesAt`, `ftTAt m` -/

theorem imageG_union_eq (G₁ G₂ : Fam (U (sig 1))) (X : Fam (Tree (sig 1))) :
    imageG (famUnion G₁ G₂) X = ConeDownFamilyUnionJoin.unionFam (imageG G₁ X) (imageG G₂ X) := by
  funext v
  apply propext
  constructor
  · rintro ⟨g, hg₁ | hg₂, x, hx, rfl⟩
    · exact Or.inl ⟨g, hg₁, x, hx, rfl⟩
    · exact Or.inr ⟨g, hg₂, x, hx, rfl⟩
  · rintro (⟨g, hg, x, hx, rfl⟩ | ⟨g, hg, x, hx, rfl⟩)
    · exact ⟨g, Or.inl hg, x, hx, rfl⟩
    · exact ⟨g, Or.inr hg, x, hx, rfl⟩

theorem nuF_union_eq_min (r₀ : O) (P₁ P₂ : Fam (Tree (sig 1))) :
    nuF r₀ (ConeDownFamilyUnionJoin.unionFam P₁ P₂) = min (nuF r₀ P₁) (nuF r₀ P₂) :=
  strAtF_union_eq_min (N := 2) (k := 0) (by omega) r₀ P₁ P₂

theorem nuF_empty_eq (r₀ : O) : nuF r₀ emptyFam = ΩN 2 :=
  strAtF_empty_eq (N := 2) (k := 0) (by omega) r₀

theorem fCofAt_union_iff {r₀ : O} {G₁ G₂ : Fam (U (sig 1))} {a : O} :
    FCofAt r₀ (famUnion G₁ G₂) a ↔ FCofAt r₀ G₁ a ∨ FCofAt r₀ G₂ a := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h₁, h₂⟩
    unfold FCofAt at h₁ h₂
    push Not at h₁ h₂
    obtain ⟨y₁, hy₁, h₁⟩ := h₁
    obtain ⟨y₂, hy₂, h₂⟩ := h₂
    obtain ⟨X, hX, hlt⟩ := h (max y₁ y₂) (max_lt hy₁ hy₂)
    rw [imageG_union_eq, nuF_union_eq_min] at hlt
    rcases min_lt_iff.mp hlt with hlt₁ | hlt₂
    · exact (h₁ X ((le_max_left y₁ y₂).trans hX)).not_gt hlt₁
    · exact (h₂ X ((le_max_right y₁ y₂).trans hX)).not_gt hlt₂
  · rintro (h₁ | h₂) y hy
    · obtain ⟨X, hX, hlt⟩ := h₁ y hy
      refine ⟨X, hX, ?_⟩
      rw [imageG_union_eq, nuF_union_eq_min]
      exact (min_le_left _ _).trans_lt hlt
    · obtain ⟨X, hX, hlt⟩ := h₂ y hy
      refine ⟨X, hX, ?_⟩
      rw [imageG_union_eq, nuF_union_eq_min]
      exact (min_le_right _ _).trans_lt hlt

theorem fGroundAt_empty (r₀ p t : O) : (fGroundAt r₀).R p t famEmpty := by
  refine ⟨fun _ h => False.elim h, ?_, ?_⟩
  · intro X _ hX_lt
    have hempty : imageG famEmpty X = emptyFam := by
      funext v; exact propext ⟨fun ⟨_, hg, _⟩ => False.elim hg, False.elim⟩
    rw [hempty, nuF_empty_eq]
    exact hX_lt
  · intro a pa ha_lt hcof
    obtain ⟨X, _, hlt⟩ := hcof p pa
    have hempty : imageG famEmpty X = emptyFam := by
      funext v; exact propext ⟨fun ⟨_, hg, _⟩ => False.elim hg, False.elim⟩
    rw [hempty, nuF_empty_eq] at hlt
    exact False.elim (ha_lt.not_gt hlt)

theorem fGroundAt_union {r₀ p t : O} {G₁ G₂ : Fam (U (sig 1))}
    (h₁ : (fGroundAt r₀).R p t G₁) (h₂ : (fGroundAt r₀).R p t G₂) :
    (fGroundAt r₀).R p t (famUnion G₁ G₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro g (hg | hg)
    · exact h₁.1 hg
    · exact h₂.1 hg
  · intro X hX hX_lt
    rw [imageG_union_eq, nuF_union_eq_min]
    exact lt_min (h₁.2.1 hX hX_lt) (h₂.2.1 hX hX_lt)
  · intro a pa ha hc
    rcases fCofAt_union_iff.mp hc with hc₁ | hc₂
    · exact h₁.2.2 pa ha hc₁
    · exact h₂.2.2 pa ha hc₂

theorem fBodiesAt_empty (r₀ p t : O) : (fBodiesAt r₀).R p t famEmpty := by
  intro q v G _ _ _
  refine sTestAt_mono_fam (fGroundAt r₀) ?_ (fGroundAt_empty r₀ q (bill v t))
  rintro _ ⟨_, _, _, hc, _⟩
  exact False.elim hc

theorem fBodiesAt_union {r₀ p t : O} {K₁ K₂ : Fam (C (sig 1))}
    (h₁ : (fBodiesAt r₀).R p t K₁) (h₂ : (fBodiesAt r₀).R p t K₂) :
    (fBodiesAt r₀).R p t (famUnion K₁ K₂) := by
  intro q v G pq hG dG
  refine sTestAt_mono_fam (fGroundAt r₀) ?_ (fGroundAt_union (h₁ pq hG dG) (h₂ pq hG dG))
  rintro _ ⟨g, hg, c, hc₁ | hc₂, rfl⟩
  · exact Or.inl ⟨g, hg, c, hc₁, rfl⟩
  · exact Or.inr ⟨g, hg, c, hc₂, rfl⟩

theorem ftTAt_empty (r₀ : O) : ∀ (m : ℕ) (p t : O), (ftTAt r₀ m).R p t famEmpty
  | 0, p, t => by
    intro q v K _ _ _
    refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_empty r₀ q (bill v t))
    rintro _ ⟨_, _, _, hT, _⟩
    exact False.elim hT
  | m + 1, p, t => by
    intro q v G _ _
    refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_empty r₀ m q (bill v t))
    rintro _ ⟨_, _, _, hT, _⟩
    exact False.elim hT

theorem ftTAt_union (r₀ : O) : ∀ (m : ℕ) {p t : O} {P₁ P₂ : Fam (Tree (sig 2))},
    (ftTAt r₀ m).R p t P₁ → (ftTAt r₀ m).R p t P₂ → (ftTAt r₀ m).R p t (famUnion P₁ P₂)
  | 0, _, _, _, _, h₁, h₂ => by
    intro q v K pq hK dK
    refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_union (h₁ pq hK dK) (h₂ pq hK dK))
    rintro _ ⟨c, hc, T, hT₁ | hT₂, rfl⟩
    · exact Or.inl ⟨c, hc, T, hT₁, rfl⟩
    · exact Or.inr ⟨c, hc, T, hT₂, rfl⟩
  | m + 1, _, _, _, _, h₁, h₂ => by
    intro q v G pq dG
    refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_union r₀ m (h₁ pq dG) (h₂ pq dG))
    rintro _ ⟨a, ha, T, hT₁ | hT₂, rfl⟩
    · exact Or.inl ⟨a, ha, T, hT₁, rfl⟩
    · exact Or.inr ⟨a, ha, T, hT₂, rfl⟩

end FamilyMeasuredTower


/-! ### Section 2: Unconditional Bridge to `sGroundAt r₀`, Base Rankings, `FStartAt r₀ → L 2 < H 5`,
and `[1, B]` Band Elimination -/

section BridgeAndBaseAt

/-- Pointwise cofinality implies family-measured cofinality via singleton families `one x`
and antitonicity of `strAtF`. -/
theorem sCofAt_to_fCofAt {r₀ : O} {G : Fam (U (sig 1))} {a : O}
    (hc : SCofAt r₀ G a) : FCofAt r₀ G a := by
  intro y hy
  obtain ⟨g, hg, x, hx, hlt⟩ := hc y hy
  refine ⟨one x, hx, ?_⟩
  have hle : nuF r₀ (imageG G (one x)) ≤ sValAt r₀ (g x) :=
    nuF_antitone r₀ fun _ hu => hu ▸ ⟨g, hg, x, rfl, rfl⟩
  exact hle.trans_lt hlt

/-- **Unconditional Bridge `fGroundAt r₀ → sGroundAt r₀`:**
Every family-measured ground ranking immediately yields the corresponding pointwise `sGroundAt r₀`
ranking (at every level-0 floor `r₀`, level-1 floor `p`, ordinal `t`, and operator family `G`). -/
theorem fGroundAt_to_sGroundAt {r₀ p t : O} {G : Fam (U (sig 1))}
    (h : (fGroundAt r₀).R p t G) : (sGroundAt r₀).R p t G := by
  refine ⟨h.1, ?_, ?_⟩
  · intro g hg x hx hx_lt
    have h1 : sValAt r₀ x < nuF r₀ (imageG G (one x)) := h.2.1 hx hx_lt
    have h2 : nuF r₀ (imageG G (one x)) ≤ sValAt r₀ (g x) :=
      nuF_antitone r₀ fun _ hu => hu ▸ ⟨g, hg, x, rfl, rfl⟩
    exact h1.trans_le h2
  · intro a pa ha_lt hcof
    exact h.2.2 pa ha_lt (sCofAt_to_fCofAt hcof)

/-- `seedK 1` satisfies `(fGroundAt r₀).R 0 0 (one (seedK 1))` unconditionally at every `r₀`. -/
theorem fBaseAt_seedK_one (r₀ : O) : (fGroundAt r₀).R 0 0 (one (seedK 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ rfl
    exact incStageAtR_of_incStage (incStage_seedK 0)
  · intro X _ hX_lt
    exact (lt_add_of_pos_right (nuF r₀ X) (opow_pos (nuF r₀ X) omega0_pos)).trans_le
      (nuF_imageG_seedK_ge hX_lt)
  · intro a pa ha_lt hcof
    have hmono_seed : ∀ X : Fam (Tree (sig 1)), nuF r₀ X ≤ nuF r₀ (imageG (one (seedK 1)) X) :=
      fun X => nuF_le_imageG_of_incStageAtR
        (by rintro _ rfl; exact incStageAtR_of_incStage (incStage_seedK 0)) (zero_le (a := _))
    rw [GenReflect]
    refine ⟨?_, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
    have hlog : Ordinal.log ω a < a :=
      (Ordinal.lt_opow_iff_log_lt one_lt_omega0 pa.ne').mp h
    obtain ⟨X, hX, hlt⟩ := hcof (Ordinal.log ω a) hlog
    have hX_lt : nuF r₀ X < ΩN 2 := (hmono_seed X).trans_lt (hlt.trans ha_lt)
    have hlog1 : Ordinal.log ω a + 1 < a := by
      have hgt : nuF r₀ X < nuF r₀ (imageG (one (seedK 1)) X) :=
        (lt_add_of_pos_right (nuF r₀ X) (opow_pos (nuF r₀ X) omega0_pos)).trans_le
          (nuF_imageG_seedK_ge hX_lt)
      exact (Order.add_one_le_of_lt (hX.trans_lt hgt)).trans_lt hlt
    obtain ⟨X', hX', hlt'⟩ := hcof (Ordinal.log ω a + 1) hlog1
    have hX'_lt : nuF r₀ X' < ΩN 2 := (hmono_seed X').trans_lt (hlt'.trans ha_lt)
    have hpow : ω ^ (Ordinal.log ω a + 1) < a :=
      ((opow_le_opow_right omega0_pos hX').trans
        (le_add_self.trans (nuF_imageG_seedK_ge hX'_lt))).trans_lt hlt'
    exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 a).not_gt hpow

/-- `pendingK 1 0` satisfies `(fGroundAt r₀).R 0 0 (one (pendingK 1 0))` at every `r₀`. -/
theorem fBaseAt_pendingK_zero (r₀ : O) : (fGroundAt r₀).R 0 0 (one (pendingK 1 0)) := by
  apply (fGroundAt r₀).project (fBaseAt_seedK_one r₀)
  rintro v _ _ rfl
  refine ⟨seedK 1, rfl, fun x hx0 ds c₀ r hx hc₀ u₀ hu₀ => ?_⟩
  have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (seedK 1 v) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeF (seedK 1) .z v) x) := by
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (seedK 1 v) x) <
        evalM 0 (evalStage 0 ds c₀ u₀ (seedK 1 (seedK 1 v)) x) :=
      incStage_seedK 0 ds c₀ r x hx hc₀ u₀ hu₀ (seedK 1 v)
    have hdy : dy (seedK 1) v 1 = seedK 1 (seedK 1 v) := rfl
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact hstep.le.trans
      (hdy ▸ Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy (seedK 1) v (j + 1)) x)) 0)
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

private theorem evalM_evalStage_lt_nodeF_zero_f {r₀ p : O} {g : U (sig 1)}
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

/-- Iterated operator-family orbit `W_k`: `W_0 = X`, and for `k ≥ 1`,
`W_k = { g^[k] x | g ∈ P, x ∈ X }`. Crucial antitonicity property: `W_{k+1} ⊆ imageG P W_k`. -/
private def iterFam (P : Fam (U (sig 1))) (X : Fam (Tree (sig 1))) : ℕ → Fam (Tree (sig 1))
  | 0 => X
  | k + 1 => fun v => ∃ g, P g ∧ ∃ x, X x ∧ v = g^[k + 1] x

private theorem iterFam_succ_subset_imageG (P : Fam (U (sig 1))) (X : Fam (Tree (sig 1))) (k : ℕ) :
    ∀ u, iterFam P X (k + 1) u → imageG P (iterFam P X k) u := by
  cases k with
  | zero =>
    rintro _ ⟨g, hg, x, hx, rfl⟩
    exact ⟨g, hg, x, hx, rfl⟩
  | succ k =>
    rintro _ ⟨g, hg, x, hx, rfl⟩
    rw [Function.iterate_succ_apply']
    exact ⟨g, hg, g^[k + 1] x, ⟨g, hg, x, hx, rfl⟩, rfl⟩

/-- `nodeF · .z` advances `(fGroundAt r₀).R p t P` by `+ 1` unconditionally at every `r₀`
and for EVERY operator family `P` (via the iterated family orbit `iterFam P X k`). -/
theorem fBaseAt_nodeF_zero {r₀ p t : O} {P : Fam (U (sig 1))} (d : (fGroundAt r₀).R p t P) :
    (fGroundAt r₀).R p (t + 1) (pair nodeF P (one .z)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ v hv ds c₀ r x hx0 hx hc₀ u₀ hu₀
    exact (d.1 hg hv ds c₀ r x hx0 hx hc₀ u₀ hu₀).trans
      (evalM_evalStage_lt_nodeF_zero_f (d.1 hg) hv ds c₀ hx0 hx hc₀ hu₀)
  · intro X hX hX_lt
    have h1 : nuF r₀ X < nuF r₀ (imageG P X) := d.2.1 hX hX_lt
    have h2 : nuF r₀ (imageG P X) ≤ nuF r₀ (imageG (pair nodeF P (one .z)) X) := by
      refine nuF_le_of_dom ?_
      rintro _ ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, rfl⟩
      refine ⟨g x, ⟨g, hg, x, hx, rfl⟩, fun w hw ds c₀ r hr hc₀ u₀ hu₀ => ?_⟩
      exact (evalM_evalStage_lt_nodeF_zero_f (d.1 hg) (hX.trans (nuF_le_sValAt_of_mem hx))
        ds c₀ hw hr hc₀ hu₀).le
    exact h1.trans_le h2
  · intro a pa ha_lt hcof
    have horb : ∀ ⦃X : Fam (Tree (sig 1))⦄, p ≤ nuF r₀ X →
        nuF r₀ (imageG (pair nodeF P (one .z)) X) < a →
        nuF r₀ X < ⨆ k : ℕ, nuF r₀ (iterFam P X k) ∧
        (⨆ k : ℕ, nuF r₀ (iterFam P X k)) < a ∧
        GenReflect [baseN 2] (fsN 2 1) (⨆ k : ℕ, nuF r₀ (iterFam P X k)) t := by
      intro X hX hlt_a
      have hP_nonempty : ∃ g, P g := by
        by_contra! hnot
        have hempty : imageG (pair nodeF P (one .z)) X = emptyFam := by
          funext v
          exact propext ⟨fun ⟨_, ⟨g, hg, _⟩, _⟩ => hnot g hg, False.elim⟩
        rw [hempty, nuF_empty_eq] at hlt_a
        exact ha_lt.not_gt hlt_a
      have hiter_le_nodeF : ∀ k : ℕ, nuF r₀ (iterFam P X k) ≤ nuF r₀ (imageG (pair nodeF P (one .z)) X) := by
        intro k
        cases k with
        | zero =>
          obtain ⟨g₀, hg₀⟩ := hP_nonempty
          refine nuF_le_of_dom ?_
          rintro _ ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, rfl⟩
          refine ⟨x, hx, fun w hw ds c₀ r hr hc₀ u₀ hu₀ => ?_⟩
          have hv : p ≤ sValAt r₀ x := hX.trans (nuF_le_sValAt_of_mem hx)
          exact ((d.1 hg hv ds c₀ r w hw hr hc₀ u₀ hu₀).trans
            (evalM_evalStage_lt_nodeF_zero_f (d.1 hg) hv ds c₀ hw hr hc₀ hu₀)).le
        | succ k =>
          refine nuF_le_of_dom ?_
          rintro _ ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, rfl⟩
          refine ⟨g^[k + 1] x, ⟨g, hg, x, hx, rfl⟩, fun w hw ds c₀ r hr hc₀ u₀ hu₀ => ?_⟩
          have hv : p ≤ sValAt r₀ x := hX.trans (nuF_le_sValAt_of_mem hx)
          have hiter_ge : ∀ m : ℕ, p ≤ sValAt r₀ (g^[m] x) := by
            intro m
            induction m with
            | zero => simpa using hv
            | succ m ihm =>
              rw [Function.iterate_succ_apply']
              exact ihm.trans (sValAt_le_of_incStageAtR (d.1 hg) ihm)
          have hmono_iter : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
              evalM 0 (evalStage 0 ds c₀ u₀ (g^[m₁] x) w) ≤
              evalM 0 (evalStage 0 ds c₀ u₀ (g^[m₂] x) w) := by
            intro m₁ m₂ hm
            induction hm with
            | refl => exact le_rfl
            | @step m _ ih =>
              rw [Function.iterate_succ_apply']
              exact ih.trans (d.1 hg (hiter_ge m) ds c₀ r w hw hr hc₀ u₀ hu₀).le
          have hk_le : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt (Nat.lt_two_pow_self (n := k + 1))
          have hle_dy : evalM 0 (evalStage 0 ds c₀ u₀ (g^[k + 1] x) w) ≤
              evalM 0 (evalStage 0 ds c₀ u₀ (dy g x (k + 1)) w) :=
            hmono_iter (k + 1) (2 ^ (k + 1)) hk_le
          rw [nodeF, evalStage_lim, evalM_lim_tree]
          exact hle_dy.trans
            (Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g x (j + 1)) w)) k)
      have hiter_lt_om2 : ∀ k : ℕ, nuF r₀ (iterFam P X k) < ΩN 2 :=
        fun k => (hiter_le_nodeF k).trans_lt (hlt_a.trans ha_lt)
      have hiter_ge_p : ∀ k : ℕ, p ≤ nuF r₀ (iterFam P X k) := by
        intro k
        induction k with
        | zero => exact hX
        | succ k ih =>
          have hstep : nuF r₀ (iterFam P X k) < nuF r₀ (imageG P (iterFam P X k)) :=
            d.2.1 ih (hiter_lt_om2 k)
          have hanti : nuF r₀ (imageG P (iterFam P X k)) ≤ nuF r₀ (iterFam P X (k + 1)) :=
            nuF_antitone r₀ (iterFam_succ_subset_imageG P X k)
          exact ih.trans (hstep.le.trans hanti)
      have hiter_strict : StrictMono (fun k : ℕ => nuF r₀ (iterFam P X k)) := by
        apply strictMono_nat_of_lt_succ
        intro k
        exact (d.2.1 (hiter_ge_p k) (hiter_lt_om2 k)).trans_le
          (nuF_antitone r₀ (iterFam_succ_subset_imageG P X k))
      let c := ⨆ k : ℕ, nuF r₀ (iterFam P X k)
      have hXc : nuF r₀ X < c :=
        (hiter_strict (Nat.zero_lt_one)).trans_le
          (Ordinal.le_iSup (fun k => nuF r₀ (iterFam P X k)) 1)
      have hca : c < a := (ciSup_le hiter_le_nodeF).trans_lt hlt_a
      have hcof_c : FCofAt r₀ P c := by
        intro y hy
        obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hy
        refine ⟨iterFam P X k, hk.le, ?_⟩
        calc nuF r₀ (imageG P (iterFam P X k))
            ≤ nuF r₀ (iterFam P X (k + 1)) := nuF_antitone r₀ (iterFam_succ_subset_imageG P X k)
          _ < nuF r₀ (iterFam P X (k + 2)) := hiter_strict (Nat.lt_succ_self (k + 1))
          _ ≤ c := Ordinal.le_iSup (fun j => nuF r₀ (iterFam P X j)) (k + 2)
      exact ⟨hXc, hca, d.2.2 (hX.trans_lt hXc) (hca.trans ha_lt) hcof_c⟩
    have hE_a : E a := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
      have hlog : Ordinal.log ω a < a :=
        (Ordinal.lt_opow_iff_log_lt one_lt_omega0 ((zero_le (a := p)).trans_lt pa).ne').mp h
      obtain ⟨X, hX, hlt⟩ := hcof (max p (Ordinal.log ω a + 1))
        (max_lt pa (by
          obtain ⟨X₀, hX₀, hlt₀⟩ := hcof (max p (Ordinal.log ω a)) (max_lt pa hlog)
          have h1 := horb ((le_max_left ..).trans hX₀) hlt₀
          exact (Order.add_one_le_of_lt ((le_max_right ..).trans hX₀ |>.trans_lt h1.1)).trans_lt h1.2.1))
      have h1 := horb ((le_max_left ..).trans hX) hlt
      have hpow : ω ^ (Ordinal.log ω a + 1) < a := by
        have hle : Ordinal.log ω a + 1 < ⨆ k : ℕ, nuF r₀ (iterFam P X k) :=
          ((le_max_right ..).trans hX).trans_lt h1.1
        exact (pow h1.2.2.e hle).trans h1.2.1
      exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 a).not_gt hpow
    rw [GenReflect]
    refine ⟨hE_a, ?_⟩
    intro u hu _ x hx
    obtain ⟨X, hX, hlt⟩ := hcof (max p x) (max_lt pa hx)
    have h1 := horb ((le_max_left ..).trans hX) hlt
    exact ⟨_, ((le_max_right ..).trans hX).trans_lt h1.1, h1.2.1,
      h1.2.2.down (Order.le_of_lt_add_one hu)⟩

/-- `muK 1` satisfies `(fBodiesAt r₀).R 0 0 (one (muK 1))` unconditionally at every `r₀`. -/
theorem fBodiesAt_muK_one (r₀ : O) : (fBodiesAt r₀).R 0 0 (one (muK 1)) := by
  intro q v G _ hG d
  rw [bill, opow_zero]
  apply (fGroundAt r₀).project (fBaseAt_nodeF_zero d)
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
  refine ⟨nodeF g .z, ⟨g, hg, .z, rfl, rfl⟩, fun w _ ds c₀ r hw hc₀ u₀ hu₀ => ?_⟩
  exact sGroundRel_nodeF_zero_le_muK_one (incStageAt_of_incStage (hG g hg)) (zero_le (a := _))
    w ds c₀ r hw hc₀ u₀ hu₀

/-- Floor-indexed orbit reflection in `fGroundAt r₀` (immediate via `fGroundAt_to_sGroundAt`). -/
theorem fOrbit_reflectAt {r₀ : O} {u : U (sig 1)} {t : O} (hu : (fGroundAt r₀).R 0 t (one u)) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 t) (nodeF u .z .z) :=
  sOrbit_reflectAt (fGroundAt_to_sGroundAt hu)

/-- Self-application `seedK 2` boosts `FMultiAt r₀ t u` to `FMultiAt r₀ (bill t t) (seedK 2 u)`. -/
theorem fMultiAt_boost {r₀ t : O} {u : Tree (sig 2)} (d : FMultiAt r₀ t u) :
    FMultiAt r₀ (bill t t) (seedK 2 u) := by
  intro m
  apply (ftTAt r₀ m).project (d (m + 1) le_rfl (d m))
  rintro x _ _ rfl
  exact ⟨_, ⟨u, rfl, u, rfl, rfl⟩, (ftTAt r₀ m).refl x _⟩

/-- Iterating `seedK 2` along `nodeF (seedK 2) .z` raises `FMultiAt r₀ t u` to
`nfp (ω ^ ·) (t + 1)`. -/
theorem fMultiAt_tower {r₀ t : O} {u : Tree (sig 2)} (d : FMultiAt r₀ t u) :
    FMultiAt r₀ (Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) (nodeF (seedK 2) .z u) := by
  let f : O → O := fun s => bill s s
  have hiter : ∀ j : ℕ, FMultiAt r₀ (f^[j] t) ((seedK 2)^[j] u) := by
    intro j
    induction j with
    | zero => exact d
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact fMultiAt_boost ih
  intro m
  have sub (n : ℕ) : SPartAt r₀ (ftTAt r₀ m).r (ftTAt r₀ m).R
      (one (nodeF (seedK 2) .z u)) 0 (f^[2 ^ (n + 1)] t) := by
    refine ⟨_, hiter (2 ^ (n + 1)) m, ?_⟩
    rintro x _ _ rfl
    refine ⟨dy (seedK 2) u (n + 1), rfl, ?_⟩
    rw [ftTAt_r]
    have hn : nodeF (seedK 2) .z u = .lim (dy (seedK 2) u) := by rw [nodeF]
    rw [hn]
    exact sStageRelAt_lim r₀ x (dy (seedK 2) u) n
  refine (ftTAt r₀ m).join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨n, hn⟩ := dyadic_bill_cofinal t hz
  exact ⟨0, pa, _, hn, sub n⟩

/-- Stage-0 strength at floor `r₀` passes from `nodeF (seedK 2) .z .z` to `pendingK 2 0 .z`. -/
theorem fLiftGAt_pendingK_of_nodeF {r₀ α : O}
    (h : FLiftGAt r₀ 0 α (one (nodeF (seedK 2) .z .z))) :
    FLiftGAt r₀ 0 α (one (pendingK 2 0 .z)) := by
  intro q v K pq hK d
  apply (fBodiesAt r₀).project (h pq hK d)
  rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
  refine ⟨_, ⟨c, hc, _, rfl, rfl⟩, fun g hg _ w _ ds₀ c₀ r hr hc₀ u₀ hu₀ => ?_⟩
  exact gBodiesRel_nodeF_seedK_le_pendingK x (hK c hc) g hg
    (incStageAt_of_incStage hg) w ds₀ c₀ r hr hc₀ u₀ hu₀

/-- Floor-indexed `FStartAt r₀` bridge: `FStartAt r₀` yields
`MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (capN 2)) (pendingK 1 2 .z)`. -/
theorem multiStrongKAt_pendingK_of_fStartAt {r₀ : O} (h : FStartAt r₀) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (capN 2)) (pendingK 1 2 .z) := by
  have ht : FMultiAt r₀ (capN 2) (nodeF (seedK 2) .z .z) := by
    rw [capN_two_eq_nfp]
    exact fMultiAt_tower h
  have hpend := fLiftGAt_pendingK_of_nodeF (ht 0)
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hbody : (fBodiesAt r₀).R 0 (bill 0 (capN 2))
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z))) :=
    hpend le_rfl hK (fBodiesAt_muK_one r₀)
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg : (fGroundAt r₀).R 0 (bill 0 (bill 0 (capN 2)))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z)))) :=
    hbody le_rfl hG (fBaseAt_pendingK_zero r₀)
  have hcap : bill 0 (capN 2) = capN 2 := by simp [bill, capN_E 2]
  rw [hcap, hcap] at hg
  have hg1 : (fGroundAt r₀).R 0 (capN 2) (one (pendingK 1 1)) := by
    apply (fGroundAt r₀).project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z),
      ⟨muK 1, rfl, pendingK 2 0 .z, rfl, rfl⟩, rfl⟩, (fGroundAt r₀).refl x _⟩
  have hnode : MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (capN 2)) (nodeF (pendingK 1 1) .z .z) :=
    fOrbit_reflectAt hg1
  have hpsi_lt : psiN 2 1 (capN 2) < ΩN 2 := (psiN_spec 2 1 (capN 2)).2.1
  rw [multiStrongKAt_iff_le_strAt (N := 2) (k := 0) (by omega) hpsi_lt] at hnode ⊢
  have hle : sValAt r₀ (nodeF (pendingK 1 1) .z .z) ≤ sValAt r₀ (pendingK 1 2 .z) :=
    sValAt_mono_stageRelAt fun x _ => stageRel_nodeF_pendingK_le_succ 0 1 x .z
  exact hnode.trans hle

/-- **Direct Level-2 Bypass Theorem for `FStartAt r₀`:**
For ANY level-0 floor `r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z)` (including `0`, `eps0`,
`threshA0`, `psiN 1 0 (capN 1)`, and `L 1`), `FStartAt r₀` directly yields `L 2 < H 5`. -/
theorem level_two_of_fStartAt {r₀ : O}
    (hr : r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z))
    (h : FStartAt r₀) : L 2 < H 5 :=
  (stepBAt_levelN_of_top_psiN_bridge (N := 2) (n := 2) le_rfl hr
    (multiStrongKAt_pendingK_of_fStartAt h)).2

end BridgeAndBaseAt


/-! ### Section 3: Unconditional Ask-Free Iteration at Every Floor `r₀` in `fBodiesAt` and `ftTAt` -/

section AskFreeIterationF

private theorem algsK_one_eq_f :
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

private theorem algsK_one_b_suc_f (c : C (sig 1)) (y : Tree (sig 1)) :
    (algsK 1).b c (.s y) = fun g x => .lim fun n => dy (fun e => (algsK 1).b e y) c n g x := by
  rw [algsK_one_eq_f]; rfl

private theorem algsK_one_b_lim_f (c : C (sig 1)) (f : ℕ → Tree (sig 1)) :
    (algsK 1).b c (.lim f) = fun g x => .lim fun n => (algsK 1).b c (f n) g x := by
  rw [algsK_one_eq_f]; rfl

private theorem algsK_one_b_ask_f (c : C (sig 1)) (i : Fin (sig 1).length)
    (f : (sig 1).get i → Tree (sig 1)) :
    (algsK 1).b c (.ask i f) = fun g x => .ask i (fun w => (algsK 1).b c (f w) g x) := by
  rw [algsK_one_eq_f]; rfl

private theorem innerAlgK_one_i_suc_f (d t : Tree (sig 2)) :
    (innerAlgK 1).i d (.s t) = .lim (dy (fun u => (innerAlgK 1).i u t) d) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_lim_f (d : Tree (sig 2)) (f : ℕ → Tree (sig 2)) :
    (innerAlgK 1).i d (.lim f) = .lim fun n => (innerAlgK 1).i d (f n) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_ask_f (d : Tree (sig 2)) (i : Fin (sig 2).length)
    (f : (sig 2).get i → Tree (sig 2)) :
    (innerAlgK 1).i d (.ask i f) = .ask i (fun w => (innerAlgK 1).i d (f w)) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_two_i_suc_f (a b : Tree (sig 2)) :
    (algsK 2).i a (.s b) = .lim (dy (fun e => (algsK 2).i e b) a) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_two_i_ask_f (a : Tree (sig 2)) (i : Fin (sig 2).length)
    (f : (sig 2).get i → Tree (sig 2)) :
    (algsK 2).i a (.ask i f) = .ask i (fun w => (algsK 2).i a (f w)) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

/-- Successor rise rule (`t ↦ t + 1`) for `fBodiesAt r₀` on globally extensive body families. -/
theorem fBodiesAt_rise {r₀ p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c)
    (s : C (sig 1) → C (sig 1))
    (sel : ∀ x g c n, IncStage 0 g → IncStageAtR r₀ (sValAt r₀ x) g →
      sGroundRelAt r₀ x (dy c g (n + 1)) (s c g))
    (d : (fBodiesAt r₀).R p t K) :
    (fBodiesAt r₀).R p (t + 1) (fun v => ∃ c, K c ∧ v = s c) := by
  intro q v G pq hG r
  rw [bill, opow_add_one]
  have aux (j : ℕ) : ∃ H, (∀ g, H g → IncStage 0 g) ∧
      (fGroundAt r₀).R q (v + ω ^ t * (j : O)) H ∧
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
  have sub (n : ℕ) : SPartAt r₀ (fGroundAt r₀).r (fGroundAt r₀).R
      (pair (fun g b => b g) G (fun v => ∃ c, K c ∧ v = s c))
      q (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
    obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
    refine ⟨H, rH, ?_⟩
    rintro x hx _ ⟨g, hg, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, hH g hg c hc, sel x g c n (hG g hg) (incStageAtR_mono hx (r.1 hg))⟩
  refine (fGroundAt r₀).join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa _ z hz _
  have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
  obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
  have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
    hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
  exact ⟨q, qa, _, hj', sub j⟩

/-- Unconditional `i = 0` iteration for `fBodiesAt r₀` at every level-0 floor `r₀`. -/
theorem fBodiesAt_nodes_zero (r₀ : O) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (d : (fBodiesAt r₀).R p t K) :
    (fBodiesAt r₀).R p (t + 1) (pair (algsK 1).b K (fun _ => True)) := by
  have hr := fBodiesAt_rise hK (fun c => nodeB c .z)
    (fun x g c n _ _ w _ ds c₀ r hx hc₀ u₀ hu₀ => by
      change evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (n + 1) x) w) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun j => dy c g j x) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (j + 1) x) w)) n)
    d
  apply (fBodiesAt r₀).project hr
  rintro x _ _ ⟨c, hc, y, _, rfl⟩
  refine ⟨nodeB c .z, ⟨c, hc, rfl⟩, fun g hg _ w _ ds c₀ r hx hc₀ u₀ hu₀ => ?_⟩
  exact gBodiesRel_nodeB_zero_le_algsK_b (hK c hc) x y g hg (incStageAt_of_incStage hg)
    w ds c₀ r hx hc₀ u₀ hu₀

/-- Successor rise rule (`t ↦ t + 1`) at every stage `m` of `ftTAt r₀`. -/
theorem ftTAt_rise (r₀ : O) : ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))},
    (ftTAt r₀ m).R p t P → (ftTAt r₀ m).R p (t + 1) (fun v => ∃ a, P a ∧ v = .s a)
  | 0, p, t, P, d => by
    intro q v K pq hK r
    rw [bill, opow_add_one]
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
        (fBodiesAt r₀).R q (v + ω ^ t * (j : O)) H ∧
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
    have sub (n : ℕ) : SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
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
    refine (fBodiesAt r₀).join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa _ z hz _
    have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨q, qa, _, hj', sub j⟩
  | m + 1, p, t, P, d =>
    sRiseAt (ftTAt r₀ m) (algsK 2).i Tree.s
      (fun x a b n => by
        rw [ftTAt_r]
        intro ds c _ g _ _ w _ ds₀ c₀ r' _ _ u₀ _
        change evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => (algsK 2).i e b) a (n + 1)) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g ((algsK 2).i a (.s b)) x) w)
        rw [algsK_two_i_suc_f, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => (algsK 2).i e b) a (j + 1)) x) w)) n)
      d

/-- Unconditional `i = 0` iteration for `ftTAt r₀ m` at every `r₀` and `m`. -/
theorem ftTAt_nodes_zero (r₀ : O) (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))}
    (d : (ftTAt r₀ m).R p t P) :
    (ftTAt r₀ m).R p (t + 1)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (fun _ => True)) := by
  apply (ftTAt r₀ m).project (ftTAt_rise r₀ m d)
  rintro x _ _ ⟨a, ha, y, _, rfl⟩
  refine ⟨.s a, ⟨a, ha, rfl⟩, ?_⟩
  rw [ftTAt_r]
  intro ds c hc g hg _ w _ ds₀ c₀ r' hx hc₀ u₀ hu₀
  exact ConeDownSTowerNodes.sStageRel_succ_le_innerAlgK_i x a (weaken y) ds c hc g hg
    (incStageAt_of_incStage hg) w ds₀ c₀ r' hx hc₀ u₀ hu₀

private theorem gBodiesRelAt_dy_algsK_b_le_of_askFree1_f (r₀ : O) {i : O} {y : Tree (sig 1)}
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
    rw [algsK_one_b_suc_f, evalStage_lim, evalM_lim_tree]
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
    rw [algsK_one_b_lim_f, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c (f (j + 1)) g x) w₀)) b

/-- **Unconditional transfinite `nodesK` for `fBodiesAt r₀` on ask-free level-1 trees**,
at every level-0 floor `r₀ : O` and every ordinal `i : O`. -/
theorem fBodiesAt_nodes_askFree1 (r₀ i : O) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (d : (fBodiesAt r₀).R p t K) :
    (fBodiesAt r₀).R p (t + ω ^ i) (pair (algsK 1).b K (aboveAskFree1 i)) := by
  induction i using Ordinal.limitRecOn generalizing K t with
  | zero =>
    rw [opow_zero]
    refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_nodes_zero r₀ hK d)
    rintro _ ⟨c, hc, y, _, rfl⟩
    exact ⟨c, hc, y, trivial, rfl⟩
  | add_one i ih =>
    rw [opow_add_one]
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
        (fBodiesAt r₀).R p (t + ω ^ i * (j : O)) H ∧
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
    have sub (n : ℕ) : SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
        (pair (algsK 1).b K (aboveAskFree1 (i + 1)))
        p (t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, y, ⟨haf, hy⟩, rfl⟩
      have hlt : i < evalM 1 y := lt_of_lt_of_le (lt_add_one i) hy
      obtain ⟨w, hw, hle⟩ := gBodiesRelAt_dy_algsK_b_le_of_askFree1_f r₀ haf hlt c x n
      exact ⟨_, hH c hc w hw, hle⟩
    refine (fBodiesAt r₀).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < t + ω ^ i * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨p, pa, _, hj', sub j⟩
  | limit i hi ih =>
    have sub (j : O) (hj : j < i) : SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
        (pair (algsK 1).b K (aboveAskFree1 i)) p (t + ω ^ j) := by
      refine ⟨_, ih j hj hK d, ?_⟩
      rintro x _ _ ⟨c, hc, y, ⟨haf, hy⟩, rfl⟩
      exact ⟨(algsK 1).b c y, ⟨c, hc, y, ⟨haf, hj.le.trans hy⟩, rfl⟩, (fBodiesAt r₀).refl x _⟩
    refine (fBodiesAt r₀).join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

private theorem sStageRelAt_dy_innerAlgK_i_le_of_askFree1_f (r₀ : O) {i : O} {y : Tree (sig 1)}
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
    rw [innerAlgK_one_i_suc_f, evalStage_lim, evalStage_lim, evalM_lim_tree]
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
    rw [innerAlgK_one_i_lim_f, evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (j + 1)))) x) w₀)) b

/-- **Unconditional transfinite `nodesK` for `ftTAt r₀ m` on ask-free level-1 trees**,
at every `r₀ : O`, stage `m : ℕ`, and ordinal `i : O`. -/
theorem ftTAt_nodes_askFree1 (r₀ : O) (m : ℕ) (i : O) {p t : O} {P : Fam (Tree (sig 2))}
    (d : (ftTAt r₀ m).R p t P) :
    (ftTAt r₀ m).R p (t + ω ^ i)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (aboveAskFree1 i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]
    refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_nodes_zero r₀ m d)
    rintro _ ⟨a, ha, y, _, rfl⟩
    exact ⟨a, ha, y, trivial, rfl⟩
  | add_one i ih =>
    rw [opow_add_one]
    refine sRollAt (ftTAt r₀ m) (fun a y => (innerAlgK 1).i a (weaken y)) d
      (opow_pos i omega0_pos) (fun h => ih h) ?_
    rintro x _ _ ⟨a, ha, y, ⟨haf, hy⟩, rfl⟩ n
    have hlt : i < evalM 1 y := lt_of_lt_of_le (lt_add_one i) hy
    obtain ⟨w, hw, hle⟩ := sStageRelAt_dy_innerAlgK_i_le_of_askFree1_f r₀ haf hlt a x n
    exact ⟨a, ha, w, hw, by rw [ftTAt_r]; exact hle⟩
  | limit i hi ih =>
    have sub (j : O) (hj : j < i) : SPartAt r₀ (ftTAt r₀ m).r (ftTAt r₀ m).R
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (aboveAskFree1 i)) p (t + ω ^ j) := by
      refine ⟨_, ih j hj d, ?_⟩
      rintro x _ _ ⟨a, ha, y, ⟨haf, hy⟩, rfl⟩
      exact ⟨(innerAlgK 1).i a (weaken y), ⟨a, ha, y, ⟨haf, hj.le.trans hy⟩, rfl⟩,
        (ftTAt r₀ m).refl x _⟩
    refine (ftTAt r₀ m).join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

end AskFreeIterationF


/-! ### Section 4: Exact `floorJoin` Cofinality Transfer, `< ε₀` Floor-Invariance,
and Unconditional Floor-0 Non-Stabilizing `.ask (newSlot (sig 0))` Ranking to `ω ^ ε₀` -/

section FloorJoinTransferAndCaptureNewest

/-- Every epsilon number `a' > r₀` dominates `nfp (ω ^ ·) (r₀ + 1)`. -/
theorem nfp_opow_succ_le_of_E_gt {r₀ a' : O} (ea' : E a') (hr : r₀ < a') :
    Ordinal.nfp (fun x : O => ω ^ x) (r₀ + 1) ≤ a' := by
  apply Ordinal.nfp_le
  intro n
  have hlt : (fun x : O => ω ^ x)^[n] (r₀ + 1) < a' := by
    induction n with
    | zero => exact plus ea' hr (big ea')
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact pow ea' ihk
  exact hlt.le

/-- `nfp (ω ^ ·) 1 = eps0`. -/
theorem nfp_opow_one_eq_eps0 : Ordinal.nfp (fun x : O => ω ^ x) 1 = eps0 := by
  rw [eps0]
  apply le_antisymm
  · apply Ordinal.nfp_le
    intro n
    have heq : (fun x : O => ω ^ x)^[n] 1 = (fun x : O => ω ^ x)^[n + 1] 0 := by
      rw [Function.iterate_succ_apply, opow_zero]
    rw [heq]
    exact Ordinal.nfp_le_iff.mp le_rfl (n + 1)
  · apply Ordinal.nfp_le
    intro n
    cases n with
    | zero => exact zero_le (a := _)
    | succ k =>
      have heq : (fun x : O => ω ^ x)^[k + 1] 0 = (fun x : O => ω ^ x)^[k] 1 := by
        rw [Function.iterate_succ_apply, opow_zero]
      rw [heq]
      exact Ordinal.nfp_le_iff.mp le_rfl k

/-- Exact `< ε₀` floor-invariance of `nuF` on ALL families `X : Fam (Tree (sig 1))`. -/
theorem nuF_eq_zero_of_lt_eps0 {q' : O} (hq' : q' < eps0) (X : Fam (Tree (sig 1))) :
    nuF q' X = nuF 0 X := by
  unfold nuF strAtF
  congr 1
  ext γ
  exact and_congr_right fun _ => multiStrongKF_iff_zero_of_lt_eps0 hq'

/-- `f p ≤ floorJoin N k p f` unconditionally whenever `f p ≤ ΩN (k + 2)`. -/
theorem le_floorJoin_self_of_le {N k : ℕ} {p : O} {f : O → O} (hfp : f p ≤ ΩN (k + 2)) :
    f p ≤ floorJoin N k p f := by
  rcases eq_or_lt_of_le hfp with heq | hlt
  · rw [heq]
    by_contra hlt'
    push Not at hlt'
    have h1 : floorJoin N k p f + 1 < ΩN (k + 2) :=
      plus (omegaN_succ_E (k + 1)) hlt' (big (omegaN_succ_E (k + 1)))
    have hle : floorJoin N k p f + 1 ≤ floorJoin N k p f :=
      le_floorJoin ⟨h1, fun _ _ pa _ z hz _ => ⟨p, pa, hz.trans (h1.trans_eq heq.symm)⟩⟩
    exact (lt_add_one (floorJoin N k p f)).not_ge hle
  · exact self_le_floorJoin hlt

/-- Structural `.ask (newSlot (sig 0))` decomposition of an operator family `G_ask` into its
floor-indexed branch families `G_br q₀`. -/
def IsAsk0OpFam (G_ask : Fam (U (sig 1))) (G_br : O → Fam (U (sig 1))) : Prop :=
  ∀ X : Fam (Tree (sig 1)),
    ∃ H : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)),
      (∀ v, imageG G_ask X v → ConeDownFamilyUnionJoin.askFam H v) ∧
      (∀ q₀ v, ConeDownFamilyUnionJoin.branchFam H q₀ v → imageG (G_br q₀) X v)

/-- `floorJoin` lower bound for any `IsAsk0OpFam` pair at arbitrary floor `r₀`. -/
theorem floorJoin_le_nuF_of_isAsk0OpFam {r₀ : O} {G_ask : Fam (U (sig 1))}
    {G_br : O → Fam (U (sig 1))} (hask : IsAsk0OpFam G_ask G_br) (X : Fam (Tree (sig 1))) :
    floorJoin 2 0 r₀ (fun q₀ => nuF q₀ (imageG (G_br q₀) X)) ≤ nuF r₀ (imageG G_ask X) := by
  obtain ⟨H, h1, h2⟩ := hask X
  calc floorJoin 2 0 r₀ (fun q₀ => nuF q₀ (imageG (G_br q₀) X))
      ≤ floorJoin 2 0 r₀ (fun q₀ => nuF q₀ (ConeDownFamilyUnionJoin.branchFam H q₀)) :=
        floorJoin_mono_f fun q₀ _ => nuF_antitone q₀ (h2 q₀)
    _ ≤ nuF r₀ (ConeDownFamilyUnionJoin.askFam H) :=
        floorJoin_le_strAtF_askFam (N := 2) (k := 0) (by omega) r₀ H
    _ ≤ nuF r₀ (imageG G_ask X) := nuF_antitone r₀ h1

/-- **Exact `floorJoin` Cofinality Transfer below the Next Epsilon Number:**
For ANY level-0 floor `r₀`, ANY `a < ΩN 2`, ANY `IsAsk0OpFam G_ask G_br`, and ANY
`q'` with `r₀ ≤ q' < nfp (ω ^ ·) (r₀ + 1)`, `FCofAt r₀ G_ask a` implies `FCofAt q' (G_br q') a`. -/
theorem fCofAt_of_isAsk0OpFam_lt_nextEps {r₀ q' a : O}
    (ha_lt : a < ΩN 2) (hrq : r₀ ≤ q') (hq' : q' < Ordinal.nfp (fun x : O => ω ^ x) (r₀ + 1))
    {G_ask : Fam (U (sig 1))} {G_br : O → Fam (U (sig 1))}
    (hask : IsAsk0OpFam G_ask G_br) (hcof : FCofAt r₀ G_ask a) :
    FCofAt q' (G_br q') a := by
  intro y hy
  obtain ⟨X, hX, hlt⟩ := hcof y hy
  have hfj_lt : floorJoin 2 0 r₀ (fun q₀ => nuF q₀ (imageG (G_br q₀) X)) < a :=
    (floorJoin_le_nuF_of_isAsk0OpFam hask X).trans_lt hlt
  have hnot_pred : ¬ ConeDownFamilyUnionJoin.FloorJoinPred 2 0 r₀
      (fun q₀ => nuF q₀ (imageG (G_br q₀) X)) a := by
    intro hp
    exact hfj_lt.not_ge (le_floorJoin hp)
  unfold ConeDownFamilyUnionJoin.FloorJoinPred at hnot_pred
  push Not at hnot_pred
  obtain ⟨a', ea', hr_a', _, z, hza, _, hz_ge⟩ := hnot_pred ha_lt
  have hq'_lt_a' : q' < a' := hq'.trans_le (nfp_opow_succ_le_of_E_gt ea' hr_a')
  have hbr_le : nuF q' (imageG (G_br q') X) ≤ z := hz_ge q' hq'_lt_a'
  exact ⟨X, hX.trans (nuF_mono_r hrq X), hbr_le.trans_lt hza⟩

/-- **Unconditional Floor-0 Ground `.ask (newSlot (sig 0))` Transfer:**
For any `IsAsk0OpFam G_ask G_br` whose members are `IncStageAtR 0 p`, if `G_br 0` is ranked at
floor `0` (for some `t₀`) and `G_br q'` is ranked at `(p, t')` for some `q' < eps0`, then
`G_ask` is ranked at `(p, t')` in `fGroundAt 0`. -/
theorem fGroundAt_zero_of_isAsk0OpFam {p t₀ t' q' : O} (hq' : q' < eps0)
    {G_ask : Fam (U (sig 1))} {G_br : O → Fam (U (sig 1))}
    (hask : IsAsk0OpFam G_ask G_br)
    (hinc : ∀ ⦃g⦄, G_ask g → IncStageAtR 0 p g)
    (h0 : (fGroundAt 0).R p t₀ (G_br 0))
    (hq : (fGroundAt 0).R p t' (G_br q')) :
    (fGroundAt 0).R p t' G_ask := by
  refine ⟨hinc, ?_, ?_⟩
  · intro X hX hX_lt
    have h1 : nuF 0 X < nuF 0 (imageG (G_br 0) X) := h0.2.1 hX hX_lt
    have h2 : nuF 0 (imageG (G_br 0) X) ≤
        floorJoin 2 0 0 (fun q₀ => nuF q₀ (imageG (G_br q₀) X)) :=
      le_floorJoin_self_of_le (nuF_le_omegaN 0 _)
    have h3 : floorJoin 2 0 0 (fun q₀ => nuF q₀ (imageG (G_br q₀) X)) ≤
        nuF 0 (imageG G_ask X) :=
      floorJoin_le_nuF_of_isAsk0OpFam hask X
    exact h1.trans_le (h2.trans h3)
  · intro a pa ha_lt hcof
    have hq'_nfp : q' < Ordinal.nfp (fun x : O => ω ^ x) (0 + 1) := by
      simpa [zero_add, nfp_opow_one_eq_eps0] using hq'
    have hcof_q' : FCofAt q' (G_br q') a :=
      fCofAt_of_isAsk0OpFam_lt_nextEps ha_lt (zero_le (a := q')) hq'_nfp hask hcof
    have hcof_0 : FCofAt 0 (G_br q') a := by
      intro y hy
      obtain ⟨X, hX, hlt⟩ := hcof_q' y hy
      rw [nuF_eq_zero_of_lt_eps0 hq'] at hX hlt
      exact ⟨X, hX, hlt⟩
    exact hq.2.2 pa ha_lt hcof_0

/-- `pair (fun g b => b g) G (pair (algsK 1).b K (askFam F))` is an `IsAsk0OpFam` with branch
families `pair (fun g b => b g) G (pair (algsK 1).b K (branchFam F q₀))`. -/
theorem isAsk0OpFam_algsK_b (G : Fam (U (sig 1))) (K : Fam (C (sig 1)))
    (F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1))) :
    IsAsk0OpFam
      (pair (fun g b => b g) G (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)))
      (fun q₀ => pair (fun g b => b g) G (pair (algsK 1).b K (ConeDownFamilyUnionJoin.branchFam F q₀))) := by
  intro X
  refine ⟨fun φ => ∃ g, G g ∧ ∃ c, K c ∧ ∃ f, F f ∧ ∃ x, X x ∧
      φ = fun w => (algsK 1).b c (f w) g x, ?_, ?_⟩
  · rintro _ ⟨_, ⟨g, hg, _, ⟨c, hc, _, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, x, hx, rfl⟩
    refine ⟨fun w => (algsK 1).b c (f w) g x, ⟨g, hg, c, hc, f, hf, x, hx, rfl⟩, ?_⟩
    rw [algsK_one_b_ask_f]
  · rintro q₀ _ ⟨_, ⟨g, hg, c, hc, f, hf, x, hx, rfl⟩, x₀, hx₀, rfl⟩
    exact ⟨(algsK 1).b c (f (cast (newSlot_get (sig 0)).symm x₀)) g,
      ⟨g, hg, (algsK 1).b c (f (cast (newSlot_get (sig 0)).symm x₀)),
        ⟨c, hc, f (cast (newSlot_get (sig 0)).symm x₀), ⟨f, hf, x₀, hx₀, rfl⟩, rfl⟩, rfl⟩,
      x, hx, rfl⟩

/-- **Unconditional Floor-0 `fBodiesAt 0` `.ask (newSlot (sig 0))` Transfer to `ω ^ ε₀`:**
If `K` is a `GExt` body family and every `q' < eps0` satisfies
`(fBodiesAt 0).R p (t + ω ^ q') (pair (algsK 1).b K (branchFam F q'))`,
then `(fBodiesAt 0).R p (t + ω ^ eps0) (pair (algsK 1).b K (askFam F))`. -/
theorem fBodiesAt_zero_askFam_of_lt_eps0 {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c)
    {F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1))}
    (hbr : ∀ q' < eps0, (fBodiesAt 0).R p (t + ω ^ q')
      (pair (algsK 1).b K (ConeDownFamilyUnionJoin.branchFam F q'))) :
    (fBodiesAt 0).R p (t + ω ^ eps0)
      (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)) := by
  have hstep : ∀ q' < eps0, (fBodiesAt 0).R p (t + ω ^ q')
      (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)) := by
    intro q' hq' q v G pq hG dG
    have h0_pos : (0 : O) < eps0 := zero_lt_one.trans (big eps0_E)
    refine fGroundAt_zero_of_isAsk0OpFam hq' (isAsk0OpFam_algsK_b G K F) ?_
      (hbr 0 h0_pos pq hG dG) (hbr q' hq' pq hG dG)
    rintro _ ⟨g, hg, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
    exact incStageAtR_of_incStage
      (ConeDownUnrestrictedPsi2.incStage_of_extStage0 (extStage0_algsK_b_one (hK c hc) y) (hG g hg))
  have sub (q' : O) (hq' : q' < eps0) : SPartAt 0 (fBodiesAt 0).r (fBodiesAt 0).R
      (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)) p (t + ω ^ q') :=
    ⟨_, hstep q' hq', fun x _ v hv => ⟨v, hv, (fBodiesAt 0).refl x v⟩⟩
  have heps_pos : (0 : O) < eps0 := zero_lt_one.trans (big eps0_E)
  refine (fBodiesAt 0).join ⟨p, le_rfl, _, sub 0 heps_pos⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) heps_pos hz
  exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (plus eps0_E hy (big eps0_E))⟩

/-! #### Stage-`m` (`ftTAt 0 m`) `.ask (newSlot (sig 0))` Transfer to `ω ^ ε₀` -/

/-- Structural `.ask (newSlot (sig 0))` decomposition of a level-2 tree family `Q_ask` into
floor-indexed branch families `Q_br q₀` after arbitrary `evalStage 1` contexts. -/
def IsAsk0TreeFam (Q_ask : Fam (Tree (sig 2))) (Q_br : O → Fam (Tree (sig 2))) : Prop :=
  ∀ (ds : List (Tree (sig 2))) (c : C (sig 1)) (g : U (sig 1)) (x : Tree (sig 1)) (T : Tree (sig 2)),
    Q_ask T →
    ∃ φ : (sig 1).get (newSlot (sig 0)) → Tree (sig 1),
      evalStage 1 ds c g T x = .ask (newSlot (sig 0)) φ ∧
      ∀ (x₀ : Tree (sig 0)) (q₀ : O), q₀ ≤ evalM 0 x₀ →
        ∃ T', Q_br q₀ T' ∧ evalStage 1 ds c g T' x = φ (cast (newSlot_get (sig 0)).symm x₀)

private theorem isAsk0TreeFam_pair_algsK_two {G Q_ask : Fam (Tree (sig 2))}
    {Q_br : O → Fam (Tree (sig 2))} (h : IsAsk0TreeFam Q_ask Q_br) :
    IsAsk0TreeFam (pair (algsK 2).i G Q_ask) (fun q₀ => pair (algsK 2).i G (Q_br q₀)) := by
  rintro ds c g x _ ⟨d, hd, T, hT, rfl⟩
  obtain ⟨φ, hφ, hbr⟩ := h (d :: ds) c g x T hT
  refine ⟨φ, hφ, fun x₀ q₀ hx₀ => ?_⟩
  obtain ⟨T', hT', heq⟩ := hbr x₀ q₀ hx₀
  exact ⟨(algsK 2).i d T', ⟨d, hd, T', hT', rfl⟩, heq⟩

private theorem isAsk0OpFam_of_isAsk0TreeFam (G : Fam (U (sig 1))) (K : Fam (C (sig 1)))
    {Q_ask : Fam (Tree (sig 2))} {Q_br : O → Fam (Tree (sig 2))}
    (h : IsAsk0TreeFam Q_ask Q_br) :
    IsAsk0OpFam
      (pair (fun g b => b g) G (pair (readScoped (zeroK 1)) K Q_ask))
      (fun q₀ => pair (fun g b => b g) G (pair (readScoped (zeroK 1)) K (Q_br q₀))) := by
  intro X
  refine ⟨fun φ => ∃ g, G g ∧ ∃ c, K c ∧ ∃ x, X x ∧ ∃ T, Q_ask T ∧
      readScoped (zeroK 1) c T g x = .ask (newSlot (sig 0)) φ ∧
      ∀ (x₀ : Tree (sig 0)) (q₀ : O), q₀ ≤ evalM 0 x₀ →
        ∃ T', Q_br q₀ T' ∧ readScoped (zeroK 1) c T' g x = φ (cast (newSlot_get (sig 0)).symm x₀),
    ?_, ?_⟩
  · rintro _ ⟨_, ⟨g, hg, _, ⟨c, hc, T, hT, rfl⟩, rfl⟩, x, hx, rfl⟩
    obtain ⟨φ, hφ, hbr⟩ := h [] c g x T hT
    exact ⟨φ, ⟨g, hg, c, hc, x, hx, T, hT, hφ, hbr⟩, hφ⟩
  · rintro q₀ _ ⟨φ, ⟨g, hg, c, hc, x, hx, _, _, _, hbr⟩, x₀, hx₀, rfl⟩
    obtain ⟨T', hT', heq⟩ := hbr x₀ q₀ hx₀
    exact ⟨readScoped (zeroK 1) c T' g,
      ⟨g, hg, readScoped (zeroK 1) c T', ⟨c, hc, T', hT', rfl⟩, rfl⟩,
      x, hx, heq.symm⟩

/-- Pointwise floor-0 transfer for any `IsAsk0TreeFam` at any stage `m : ℕ` and `q' < eps0`. -/
theorem ftTAt_zero_of_isAsk0TreeFam :
    ∀ (m : ℕ) {p t₀ t' q' : O}, q' < eps0 →
      ∀ {Q_ask : Fam (Tree (sig 2))} {Q_br : O → Fam (Tree (sig 2))},
        IsAsk0TreeFam Q_ask Q_br →
        (ftTAt 0 m).R p t₀ (Q_br 0) →
        (ftTAt 0 m).R p t' (Q_br q') →
        (ftTAt 0 m).R p t' Q_ask
  | 0, p, t₀, t', q', hq', Q_ask, Q_br, hask, h0, hq => by
    intro q₁ v₁ K pq₁ hK dK q₂ v₂ G q₁q₂ hG dG
    refine fGroundAt_zero_of_isAsk0OpFam hq' (isAsk0OpFam_of_isAsk0TreeFam G K hask) ?_
      (h0 pq₁ hK dK q₁q₂ hG dG) (hq pq₁ hK dK q₁q₂ hG dG)
    rintro _ ⟨g, hg, _, ⟨c, hc, T, _, rfl⟩, rfl⟩
    exact incStageAtR_of_incStage
      (ConeDownUnrestrictedPsi2.incStage_of_extStage0
        (ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T) (hG g hg))
  | m + 1, p, t₀, t', q', hq', Q_ask, Q_br, hask, h0, hq => by
    intro q₁ v₁ G pq₁ dG
    exact ftTAt_zero_of_isAsk0TreeFam m hq' (isAsk0TreeFam_pair_algsK_two hask)
      (h0 pq₁ dG) (hq pq₁ dG)

private theorem evalFold_ask_one (ds : List (Tree (sig 2))) (i : Fin (sig 2).length)
    (f : (sig 2).get i → Tree (sig 2)) :
    evalFold 1 ds (.ask i f) = .ask i (fun w => evalFold 1 ds (f w)) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [evalFold]
    rw [algsK_two_i_ask_f, ih]

private theorem evalStage_one_ask_oldSlot (ds : List (Tree (sig 2))) (c : C (sig 1)) (g : U (sig 1))
    (f : (sig 2).get (oldSlot (newSlot (sig 0))) → Tree (sig 2)) (x : Tree (sig 1)) :
    evalStage 1 ds c g (.ask (oldSlot (newSlot (sig 0))) f) x =
      .ask (newSlot (sig 0)) (fun w => evalStage 1 ds c g (f (cast (oldSlot_get (newSlot (sig 0))).symm w)) x) := by
  unfold evalStage
  rw [evalFold_ask_one]
  rw [DotConeOwnerComposition.readScoped.eq_def]
  simp only [ownerEnv_oldSlot]
  rfl

private theorem weaken_ask_sig0 (f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :
    weaken (.ask (newSlot (sig 0)) f) =
      .ask (oldSlot (newSlot (sig 0)))
        (fun w => weaken (f (cast (oldSlot_get (newSlot (sig 0))) w))) := rfl

private theorem isAsk0TreeFam_innerAlgK_weaken (P : Fam (Tree (sig 2)))
    (F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1))) :
    IsAsk0TreeFam
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.askFam F))
      (fun q₀ => pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.branchFam F q₀)) := by
  rintro ds c g x _ ⟨a, ha, _, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨fun w => evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f w))) x, ?_, ?_⟩
  · change evalStage 1 ds c g
        ((innerAlgK 1).i a (.ask (oldSlot (newSlot (sig 0)))
          (fun w => weaken (f (cast (oldSlot_get (newSlot (sig 0))) w))))) x =
      .ask (newSlot (sig 0)) fun w => evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f w))) x
    rw [innerAlgK_one_i_ask_f, evalStage_one_ask_oldSlot]
    exact congrArg (Tree.ask (newSlot (sig 0))) (funext fun w =>
      congrArg (fun t₀ => evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f t₀))) x) (cast_cast _ _ w))
  · intro x₀ q₀ hx₀
    exact ⟨(innerAlgK 1).i a (weaken (f (cast (newSlot_get (sig 0)).symm x₀))),
      ⟨a, ha, f (cast (newSlot_get (sig 0)).symm x₀), ⟨f, hf, x₀, hx₀, rfl⟩, rfl⟩, rfl⟩

/-- **Unconditional Floor-0 `ftTAt 0 m` `.ask (newSlot (sig 0))` Transfer to `ω ^ ε₀`:**
For every stage `m : ℕ`, if every `q' < eps0` satisfies
`(ftTAt 0 m).R p (t + ω ^ q') (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (branchFam F q'))`,
then `(ftTAt 0 m).R p (t + ω ^ eps0) (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (askFam F))`. -/
theorem ftTAt_zero_askFam_of_lt_eps0 (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))}
    {F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1))}
    (hbr : ∀ q' < eps0, (ftTAt 0 m).R p (t + ω ^ q')
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.branchFam F q'))) :
    (ftTAt 0 m).R p (t + ω ^ eps0)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.askFam F)) := by
  have h0_pos : (0 : O) < eps0 := zero_lt_one.trans (big eps0_E)
  have hstep : ∀ q' < eps0, (ftTAt 0 m).R p (t + ω ^ q')
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.askFam F)) :=
    fun q' hq' => ftTAt_zero_of_isAsk0TreeFam m hq' (isAsk0TreeFam_innerAlgK_weaken P F)
      (hbr 0 h0_pos) (hbr q' hq')
  have sub (q' : O) (hq' : q' < eps0) : SPartAt 0 (ftTAt 0 m).r (ftTAt 0 m).R
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.askFam F))
      p (t + ω ^ q') :=
    ⟨_, hstep q' hq', fun x _ v hv => ⟨v, hv, (ftTAt 0 m).refl x v⟩⟩
  refine (ftTAt 0 m).join ⟨p, le_rfl, _, sub 0 h0_pos⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) h0_pos hz
  exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (plus eps0_E hy (big eps0_E))⟩

/-! #### Concrete Non-Stabilizing `.ask (newSlot (sig 0))` Theorem: `captureNewest` to `ω ^ ε₀` -/

/-- Every level-0 tree `x : Tree (sig 0)` weakens to an ask-free level-1 tree. -/
theorem askFree1_weaken_sig0 (x : Tree (sig 0)) :
    ConeDownSTowerNodes.AskFree1 (weaken x) := by
  induction x with
  | z => exact ConeDownSTowerNodes.AskFree1.z
  | s _ ih => exact ConeDownSTowerNodes.AskFree1.s ih
  | lim _ ih => exact ConeDownSTowerNodes.AskFree1.lim ih
  | ask i _ => exact Fin.elim0 i

/-- Weakening a level-0 tree preserves its `evalM` ordinal exactly. -/
theorem evalM_one_weaken_sig0 (x : Tree (sig 0)) :
    evalM 1 (weaken x) = evalM 0 x := by
  induction x with
  | z =>
    change evalM 1 .z = evalM 0 .z
    rw [evalM_zero_tree, evalM_zero_tree]
  | s _ ih =>
    change evalM 1 (.s (weaken _)) = evalM 0 (.s _)
    rw [evalM_succ_tree, evalM_succ_tree, ih]
  | lim f ih =>
    change evalM 1 (.lim fun n => weaken (f n)) = evalM 0 (.lim f)
    rw [evalM_lim_tree, evalM_lim_tree]
    congr 1
    funext n
    exact ih (n + 1)
  | ask i _ => exact Fin.elim0 i

/-- **First Unconditional Floor-0 Non-Stabilizing `.ask (newSlot (sig 0))` Body Ranking:**
For EVERY `p, t : O` and every `GExt` body family `K` with `(fBodiesAt 0).R p t K`,
`(fBodiesAt 0).R p (t + ω ^ eps0) (pair (algsK 1).b K (one (@captureNewest (sig 0))))`. -/
theorem fBodiesAt_zero_captureNewest_eps0 {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (d : (fBodiesAt 0).R p t K) :
    (fBodiesAt 0).R p (t + ω ^ eps0) (pair (algsK 1).b K (one (@captureNewest (sig 0)))) := by
  let F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
    one (fun x => weaken (cast (newSlot_get (sig 0)) x))
  have hbr : ∀ q' < eps0, (fBodiesAt 0).R p (t + ω ^ q')
      (pair (algsK 1).b K (ConeDownFamilyUnionJoin.branchFam F q')) := by
    intro q' _
    refine sTestAt_mono_fam (fBodiesAt 0) ?_ (fBodiesAt_nodes_askFree1 0 q' hK d)
    rintro _ ⟨c, hc, _, ⟨_, rfl, x₀, hx₀, rfl⟩, rfl⟩
    have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x₀) = x₀ :=
      cast_cast _ _ x₀
    exact ⟨c, hc, weaken x₀, ⟨askFree1_weaken_sig0 x₀, by rwa [evalM_one_weaken_sig0]⟩,
      congrArg (fun t₀ => (algsK 1).b c (weaken t₀)) hcast.symm⟩
  refine sTestAt_mono_fam (fBodiesAt 0) ?_ (fBodiesAt_zero_askFam_of_lt_eps0 hK hbr)
  rintro _ ⟨c, hc, _, rfl, rfl⟩
  exact ⟨c, hc, @captureNewest (sig 0), ⟨_, rfl, rfl⟩, rfl⟩

/-- **First Unconditional Floor-0 Non-Stabilizing `.ask (newSlot (sig 0))` Stage-`m` Ranking:**
For EVERY stage `m : ℕ`, `p, t : O`, and `(ftTAt 0 m).R p t P`,
`(ftTAt 0 m).R p (t + ω ^ eps0) (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one (@captureNewest (sig 0))))`. -/
theorem ftTAt_zero_captureNewest_eps0 (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))}
    (d : (ftTAt 0 m).R p t P) :
    (ftTAt 0 m).R p (t + ω ^ eps0)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one (@captureNewest (sig 0)))) := by
  let F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
    one (fun x => weaken (cast (newSlot_get (sig 0)) x))
  have hbr : ∀ q' < eps0, (ftTAt 0 m).R p (t + ω ^ q')
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.branchFam F q')) := by
    intro q' _
    refine sTestAt_mono_fam (ftTAt 0 m) ?_ (ftTAt_nodes_askFree1 0 m q' d)
    rintro _ ⟨a, ha, _, ⟨_, rfl, x₀, hx₀, rfl⟩, rfl⟩
    have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x₀) = x₀ :=
      cast_cast _ _ x₀
    exact ⟨a, ha, weaken x₀, ⟨askFree1_weaken_sig0 x₀, by rwa [evalM_one_weaken_sig0]⟩,
      congrArg (fun t₀ => (innerAlgK 1).i a (weaken (weaken t₀))) hcast.symm⟩
  refine sTestAt_mono_fam (ftTAt 0 m) ?_ (ftTAt_zero_askFam_of_lt_eps0 m hbr)
  rintro _ ⟨a, ha, _, rfl, rfl⟩
  exact ⟨a, ha, @captureNewest (sig 0), ⟨_, rfl, rfl⟩, rfl⟩

/-- **Concrete Floor-0 `MultiStrongK` Orbit Corollary for `captureNewest`:**
Unconditionally at floor `0`, the `nodeF` orbit of `(algsK 1).b (muK 1) captureNewest (pendingK 1 0)`
reaches `MultiStrongKAt 2 0 _ 0 (psiN 2 1 (ω ^ (ω ^ eps0)))`. -/
theorem multiStrongK_captureNewest_orbit_eps0 :
    MultiStrongKAt 2 0 (by omega) 0 (psiN 2 1 (ω ^ (ω ^ eps0)))
      (nodeF ((algsK 1).b (muK 1) (@captureNewest (sig 0)) (pendingK 1 0)) .z .z) := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hbody : (fBodiesAt 0).R 0 (0 + ω ^ eps0)
      (pair (algsK 1).b (one (muK 1)) (one (@captureNewest (sig 0)))) :=
    fBodiesAt_zero_captureNewest_eps0 hK (fBodiesAt_muK_one 0)
  rw [zero_add] at hbody
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg : (fGroundAt 0).R 0 (bill 0 (ω ^ eps0))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (algsK 1).b (one (muK 1)) (one (@captureNewest (sig 0))))) :=
    hbody le_rfl hG (fBaseAt_pendingK_zero 0)
  have hbill : bill 0 (ω ^ eps0) = ω ^ (ω ^ eps0) := by simp [bill]
  rw [hbill] at hg
  have hg1 : (fGroundAt 0).R 0 (ω ^ (ω ^ eps0))
      (one ((algsK 1).b (muK 1) (@captureNewest (sig 0)) (pendingK 1 0))) := by
    apply (fGroundAt 0).project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) (@captureNewest (sig 0)),
      ⟨muK 1, rfl, @captureNewest (sig 0), rfl, rfl⟩, rfl⟩, (fGroundAt 0).refl x _⟩
  exact fOrbit_reflectAt hg1

end FloorJoinTransferAndCaptureNewest


/-! ### Section 5: `R1Calculator` `< ε₀` Verification & `#print axioms` -/

section R1CalculatorChecks

theorem r1_cone_down_ftower_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.endpoint (ONote.add ONote.omega ONote.omega) =
      ONote.add (ONote.add ONote.omega ONote.omega) (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk

#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fGroundAt_to_sGroundAt
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fBaseAt_seedK_one
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fBaseAt_pendingK_zero
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fBaseAt_nodeF_zero
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fBodiesAt_muK_one
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fOrbit_reflectAt
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.multiStrongKAt_pendingK_of_fStartAt
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.level_two_of_fStartAt
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fBodiesAt_nodes_askFree1
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.ftTAt_nodes_askFree1
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fCofAt_of_isAsk0OpFam_lt_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fBodiesAt_zero_askFam_of_lt_eps0
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.ftTAt_zero_askFam_of_lt_eps0
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.fBodiesAt_zero_captureNewest_eps0
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.ftTAt_zero_captureNewest_eps0
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.multiStrongK_captureNewest_orbit_eps0
#print axioms LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk.r1_cone_down_ftower_check

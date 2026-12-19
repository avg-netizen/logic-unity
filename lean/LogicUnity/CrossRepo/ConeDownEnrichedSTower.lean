import LogicUnity.CrossRepo.ConeDownEnrichedHull
import R1Calculator

/-!
# CONE (Down Direction, All Levels `N ≥ 2`, `k + 1 < N`) — Enriched `STower` Architecture,
# All-Level `sOrbitD_reflect`, General-`k` `pendingK` Domination, Band Elimination Below
# `psiD N (k + 1) 0`, and Full `Down` (`O ≤ Bheight`) Reduction via `STransferD`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction: `O ≤ Bheight`, `N ≥ 3` enriched-hull
track) under the fresh module `LogicUnity.CrossRepo.ConeDownEnrichedSTower`:

- **Section 1 (All-Level Enriched `STestD N k` Architecture for `N ≥ 2`, `k + 1 < N`):**
  Generalizes `ConeDownStrMTest`'s level-1 `STest` architecture from `(N = 2, k = 0)` to arbitrary
  `N ≥ 2` and every `k` with `k + 1 < N`, measuring `Tree (sig (k + 1))` by the enriched supremum
  strength functional `sValD N k _ v := strMD N k _ v` inside `GenHull (constD N) (fsD N (k + 1))`.
  Proves `strMD_seedK_ge`, `STestD.project`, `STestD.weaken`, `sPromoteD`, `sRollD`, and `sRiseD`.
- **Section 2 (All-Level `sGroundD`, `GExtK k`, `gBodiesD`, and `sOrbitD_reflect`):**
  Constructs `sGroundD N k hk : STestD N k hk (U (sig (k + 1)))` and
  `gBodiesD N k hk : STestD N k hk (C (sig (k + 1)))`, proves unconditional rankings
  `sBaseD_seedK`, `sBaseD_pendingK`, `sBaseD_nodeF_zero`, `gBodiesD_muK`, and the all-level orbit
  reflection theorem `sOrbitD_reflect`:
  `(sGroundD N k hk).R 0 t (one u) → MultiStrongD N k _ (psiD N (k + 1) t) (nodeF u .z .z)`.
- **Section 3 (All-Level Multi-Stage Enriched Tower `stageSD`, `SMultiD`, `SStartD`, General-`k`
  `pendingK` Domination, and Collapse Bridges):**
  Constructs `stageSD N k hk m`, `SMultiD`, and `SStartD N k hk := SMultiD N k hk (ΩN (k + 2)) .z`,
  proves `sMultiD_boost`, `sMultiD_tower`, and generalizes `pendingK (k + 2) n .z` domination of
  `dy (seedK (k + 2)) .z (j + 1)` under `readScoped (zeroK (k + 1)) c₁` to ALL `k, n : ℕ` (including
  old-slot `.ask` branches when `k ≥ 1`). Proves:
  1. `multiStrongD_of_sLiftGD`: for every `N ≥ 2`, `k + 1 < N`, `n : ℕ`, `γ : O`,
     `SLiftGD N k hk 0 γ (one (pendingK (k + 2) n .z)) → MultiStrongD N k _ (psiD N (k + 1) γ) (pendingK (k + 1) (n + 2) .z)`.
  2. `top_step_of_sStartD`: for every `N ≥ 2`, `SStartD N (N - 2)` closes the top enriched collapse
     step `N - 1 → N - 2` at full `capN N * (N + 1)` strength:
     `MultiStrongD N (N - 2) _ (psiD N (N - 1) (capN N * (N + 1))) (pendingK (N - 1) 3 .z)`.
  3. `level_two_of_sStartD`: `SStartD 2 0 _ → TopBridgeD 2 3 _ ∧ L 2 < H 5`.
- **Section 4 (All-Level `SStartD` Reduction to `SNodesBD` / `SNodesTD`, Band Elimination Below
  `psiD N (k + 1) 0`, and Full `Down` Reduction via `STransferD`):**
  Proves floor collapse on `[0, ΩN (k + 1)]`, unconditional `i = 0` iteration laws
  `gBodiesD_nodes_zero` and `stTD_nodes_zero`, full `[1, B]` band elimination below ANY
  `B < psiD N (k + 1) 0` for every `(N, k)`, and reduces full `Down` (`O ≤ Bheight`) and
  `HasRankRaw bo O` to uniform `STransferD N k hk`.
- **Section 5 (`R1Calculator` `< ε₀` Verification & `#print axioms`).**

Honest scope: this module does NOT prove `SStartD N k hk`, `STransferD N k hk`, `L N < H (2 * N + 1)`,
or `O ≤ Bheight`. Its contribution is lifting the entire `STower` + band-elimination + orbit-reflection
engine from `N = 2, k = 0` to all `N ≥ 2` and `k + 1 < N` inside the enriched hull of
`ConeDownEnrichedHull`.
-/

namespace LogicUnity.CrossRepo.ConeDownEnrichedSTower

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.TrackA.Raw (HasRankRaw)
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownUniformLower
open LogicUnity.CrossRepo.ConeDownEnrichedHull

private abbrev O := Ordinal.{0}

/-! ### Section 1: All-Level Enriched `STestD N k` Architecture (`N ≥ 2`, `k + 1 < N`) -/

section EnrichedSTestArch

/-- Level-`k` enriched supremum strength functional on `Tree (sig (k + 1))`. -/
noncomputable abbrev sValD (N k : ℕ) (hkN : k < N) (v : Tree (sig (k + 1))) : O :=
  strMD N k hkN v

theorem sValD_le_omegaN {N k : ℕ} (hkN : k < N) (v : Tree (sig (k + 1))) :
    sValD N k hkN v ≤ ΩN (k + 2) :=
  strMD_le_omegaN hkN v

theorem omegaN_succ_le_sValD {N k : ℕ} (hkN : k < N) (v : Tree (sig (k + 1))) :
    ΩN (k + 1) ≤ sValD N k hkN v :=
  omegaN_succ_le_strMD hkN v

theorem sValD_mono_stageRel {N k : ℕ} (hkN : k < N) {v₁ v₂ : Tree (sig (k + 1))}
    (h : ∀ x : Tree (sig k), stageRel k x v₁ v₂) :
    sValD N k hkN v₁ ≤ sValD N k hkN v₂ :=
  strMD_mono_stageRel hkN h

/-- Self-application `seedK (k + 1)` boosts `strMD` from `s` to `bill s s` whenever `s < ΩN (k + 2)`. -/
theorem strMD_seedK_ge {N k : ℕ} (hkN : k < N) {T : Tree (sig (k + 1))}
    (hT : strMD N k hkN T < ΩN (k + 2)) :
    bill (strMD N k hkN T) (strMD N k hkN T) ≤ strMD N k hkN (seedK (k + 1) T) := by
  have hlt : bill (strMD N k hkN T) (strMD N k hkN T) < ΩN (k + 2) :=
    plus (omegaN_succ_E (k + 1)) hT (pow (omegaN_succ_E (k + 1)) hT)
  exact (multiStrongD_iff_le_strMD hkN hlt (seedK (k + 1) T)).mp
    (boostD (multiStrongD_strMD hkN T))

abbrev SRelD (k : ℕ) (α : Type) := Tree (sig (k + 1)) → α → α → Prop

def SDropD {N k : ℕ} (hkN : k < N) {α : Type} (r : SRelD k α) (p : O) (P L : Fam α) : Prop :=
  ∀ ⦃x : Tree (sig (k + 1))⦄, p ≤ sValD N k hkN x → ∀ ⦃v⦄, P v → ∃ u, L u ∧ r x u v

def SPartD {N k : ℕ} (hkN : k < N) {α : Type} (r : SRelD k α) (R : Check α)
    (P : Fam α) (q w : O) : Prop :=
  ∃ L, R q w L ∧ SDropD hkN r q P L

/-- All-level enriched test structure on `Tree (sig (k + 1))` using `sValD N k _ = strMD N k _`
and `GenHull (constD N) (fsD N (k + 1))` for any `k + 1 < N`. -/
structure STestD (N k : ℕ) (hk : k + 1 < N) (α : Type) where
  r : SRelD k α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, SPartD (N := N) (k := k) (by omega) r R P b w) →
    (∀ a, E a → p < a → a < ΩN (k + 2) → ∀ z < t, GenHull (constD N) (fsD N (k + 1)) a z →
      ∃ q < a, ∃ w, z < w ∧ SPartD (N := N) (k := k) (by omega) r R P q w) → R p t P

theorem STestD.project {N k : ℕ} {hk : k + 1 < N} {α : Type} (A : STestD N k hk α)
    {p t : O} {P Q : Fam α}
    (d : A.R p t P) (l : SDropD (N := N) (k := k) (by omega) A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem STestD.weaken {N k : ℕ} {hk : k + 1 < N} {α : Type} (A : STestD N k hk α)
    {p q t w : O} {P : Fam α}
    (d : A.R p t P) (h : p ≤ q) (hw : w ≤ t) : A.R q w P := by
  have u : SPartD (N := N) (k := k) (by omega) A.r A.R P p t :=
    ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ _ z _ => ⟨p, h.trans_lt l, t, z.trans_le hw, u⟩

def SLiftD {N k : ℕ} {hk : k + 1 < N} {α β : Type} (A : STestD N k hk α)
    (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def sPromoteD {N k : ℕ} {hk : k + 1 < N} {α β : Type} (A : STestD N k hk α)
    (op : α → β → α) (r : SRelD k β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : STestD N k hk β where
  r := r
  refl := re
  R := SLiftD A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : SPartD (N := N) (k := k) (by omega) r (SLiftD A op) P b w)
        {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPartD (N := N) (k := k) (by omega) A.r A.R (pair op G P) c (bill v w) := by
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
    obtain ⟨y, hy, fy, m⟩ := interpolate_genD hk e c ht v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Rolling iteration (`2^(n+1)` steps) for any `STestD N k hk`. -/
theorem sRollD {N k : ℕ} {hk : k + 1 < N} {α β : Type} (A : STestD N k hk α) (op : α → β → α)
    {p t w : O} {P Q : Fam α} {L : Fam β}
    (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L))
    (sel : ∀ ⦃x : Tree (sig (k + 1))⦄, p ≤ sValD N k (by omega) x → ∀ ⦃v⦄, Q v → ∀ n : ℕ,
      ∃ g, P g ∧ ∃ b, L b ∧ A.r x (dy (fun a => op a b) g (n + 1)) v) :
    A.R p (t + w * ω) Q := by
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
  have sub (n : ℕ) : SPartD (N := N) (k := k) (by omega) A.r A.R Q p
      (t + w * ((2 ^ (n + 1) : ℕ) : O)) := by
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

/-- Successor lift rule (`t ↦ t + 1`) for `SLiftD`. -/
theorem sRiseD {N k : ℕ} {hk : k + 1 < N} {α β : Type} (A : STestD N k hk α)
    (op : α → β → α) (s : β → β) {p t : O} {L : Fam β}
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g (n + 1)) (op g (s b)))
    (d : SLiftD A op p t L) : SLiftD A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [bill, opow_add_one]
  refine sRollD A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

end EnrichedSTestArch

/-! ### Section 2: All-Level `sGroundD`, `GExtK k`, `gBodiesD`, and `sOrbitD_reflect` -/

section GroundBodiesAndOrbit

/-- Floor-indexed `evalStage k`-strictness on `U (sig (k + 1))`: `g` strictly advances
`evalStage k` at every input `v : Tree (sig (k + 1))` with `p ≤ sValD N k _ v`. -/
def IncStageAtD (N k : ℕ) (hkN : k < N) (p : O) (g : U (sig (k + 1))) : Prop :=
  ∀ ⦃v : Tree (sig (k + 1))⦄, p ≤ sValD N k hkN v →
  ∀ (ds : List (Tree (sig (k + 1)))) (c : C (sig k)) (r : O) (x : Tree (sig k)),
    r ≤ evalM k x → ExtC k r c → ∀ (u : U (sig k)), IncK k r u →
    evalM k (evalStage k ds c u v x) < evalM k (evalStage k ds c u (g v) x)

theorem incStageAtD_of_incStage {N k : ℕ} {hkN : k < N} {p : O} {g : U (sig (k + 1))}
    (hg : IncStage k g) : IncStageAtD N k hkN p g :=
  fun v _ ds c r x hx hc u hu => hg ds c r x hx hc u hu v

theorem incStageAtD_mono {N k : ℕ} {hkN : k < N} {p q : O} {g : U (sig (k + 1))}
    (hpq : p ≤ q) (hg : IncStageAtD N k hkN p g) : IncStageAtD N k hkN q g :=
  fun _ hv => hg (hpq.trans hv)

theorem sValD_le_of_incStageAtD {N k : ℕ} {hkN : k < N} {p : O} {g : U (sig (k + 1))}
    (hg : IncStageAtD N k hkN p g) {v : Tree (sig (k + 1))} (hv : p ≤ sValD N k hkN v) :
    sValD N k hkN v ≤ sValD N k hkN (g v) :=
  sValD_mono_stageRel hkN fun x ds c r hx hc u hu => (hg hv ds c r x hx hc u hu).le

/-- Pointwise `stageRel k` ordering on `U (sig (k + 1))` at a given input `x : Tree (sig (k + 1))`. -/
def sGroundRelD (k : ℕ) (x : Tree (sig (k + 1))) (g f : U (sig (k + 1))) : Prop :=
  ∀ w : Tree (sig k), stageRel k w (g x) (f x)

theorem sGroundRelD_refl (k : ℕ) (x : Tree (sig (k + 1))) (g : U (sig (k + 1))) :
    sGroundRelD k x g g :=
  fun _ _ _ _ _ _ _ _ => le_rfl

theorem sValD_le_of_sGroundRelD {N k : ℕ} (hkN : k < N) {x : Tree (sig (k + 1))}
    {g f : U (sig (k + 1))} (h : sGroundRelD k x g f) :
    sValD N k hkN (g x) ≤ sValD N k hkN (f x) :=
  sValD_mono_stageRel hkN h

/-- Cofinality of a family `G : Fam (U (sig (k + 1)))` below `a` under `sValD N k`. -/
def SCofD (N k : ℕ) (hkN : k < N) (G : Fam (U (sig (k + 1)))) (a : O) : Prop :=
  ∀ y < a, ∃ g, G g ∧ ∃ x : Tree (sig (k + 1)), y ≤ sValD N k hkN x ∧ sValD N k hkN (g x) < a

/-- Enriched base lower test on `U (sig (k + 1))` using `sValD N k` and
`GenReflect (constD N) (fsD N (k + 1))`. -/
def SBaseD (N k : ℕ) (hk : k + 1 < N) : Check (U (sig (k + 1))) := fun p t G =>
  (∀ ⦃g⦄, G g → IncStageAtD N k (by omega) p g) ∧
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ sValD N k (by omega) x → sValD N k (by omega) x < ΩN (k + 2) →
    sValD N k (by omega) x < sValD N k (by omega) (g x)) ∧
  ∀ ⦃a⦄, p < a → a < ΩN (k + 2) → SCofD N k (by omega) G a →
    GenReflect (constD N) (fsD N (k + 1)) a t

/-- Grounded enriched `STestD` on `U (sig (k + 1))`. -/
def sGroundD (N k : ℕ) (hk : k + 1 < N) : STestD N k hk (U (sig (k + 1))) where
  r := sGroundRelD k
  refl := sGroundRelD_refl k
  R := SBaseD N k hk
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    refine ⟨?_, ?_, ?_⟩
    · intro g hg v hv ds c r x hx hc u₀ hu₀
      obtain ⟨w, hw, hle⟩ := s (bp.trans hv) hg
      exact (d.1 hw (bp.trans hv) ds c r x hx hc u₀ hu₀).trans_le (hle x ds c r hx hc u₀ hu₀)
    · intro g hg x hx hx_lt
      obtain ⟨w, hw, hle⟩ := s (bp.trans hx) hg
      exact (d.2.1 hw (bp.trans hx) hx_lt).trans_le (sValD_le_of_sGroundRelD (by omega) hle)
    · intro a pa ha_lt c
      have close {q w} (qa : q < a)
          (v : SPartD (N := N) (k := k) (by omega) (sGroundRelD k) (SBaseD N k hk) G q w) :
          GenReflect (constD N) (fsD N (k + 1)) a w := by
        obtain ⟨J, j, s'⟩ := v
        apply j.2.2 qa ha_lt
        intro y ya
        obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
        obtain ⟨w', hw', m⟩ := s' ((le_max_left ..).trans hx) hg
        exact ⟨_, hw', _, (le_max_right ..).trans hx,
          (sValD_le_of_sGroundRelD (by omega) m).trans_lt l⟩
      have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
      rw [GenReflect]
      refine ⟨e, ?_⟩
      intro z hz f y l
      obtain ⟨q, qa, w, j, v⟩ := co a e pa ha_lt z hz f
      obtain ⟨b', h', k', r'⟩ := (close qa v).sub j f l
      exact ⟨b', h', k', r'⟩

theorem evalM_evalStage_lt_nodeF_zero_atD {N k : ℕ} {hkN : k < N} {p : O} {g : U (sig (k + 1))}
    (hg : IncStageAtD N k hkN p g) {v : Tree (sig (k + 1))} (hv : p ≤ sValD N k hkN v)
    (ds : List (Tree (sig (k + 1)))) (c₀ : C (sig k)) {r : O} {x : Tree (sig k)}
    (hx : r ≤ evalM k x) (hc₀ : ExtC k r c₀) {u₀ : U (sig k)} (hu₀ : IncK k r u₀) :
    evalM k (evalStage k ds c₀ u₀ (g v) x) <
      evalM k (evalStage k ds c₀ u₀ (nodeF g .z v) x) := by
  have hgv : p ≤ sValD N k hkN (g v) := hv.trans (sValD_le_of_incStageAtD hg hv)
  have hstep : evalM k (evalStage k ds c₀ u₀ (g v) x) <
      evalM k (evalStage k ds c₀ u₀ (g (g v)) x) :=
    hg hgv ds c₀ r x hx hc₀ u₀ hu₀
  have hdy : dy g v 1 = g (g v) := rfl
  rw [nodeF, evalStage_lim, evalM_lim_tree]
  exact hstep.trans_le
    (hdy ▸ Ordinal.le_iSup (fun j => evalM k (evalStage k ds c₀ u₀ (dy g v (j + 1)) x)) 0)

/-- `seedK (k + 1)` satisfies `(sGroundD N k hk).R 0 0 (one (seedK (k + 1)))` unconditionally. -/
theorem sBaseD_seedK {N k : ℕ} (hk : k + 1 < N) :
    (sGroundD N k hk).R 0 0 (one (seedK (k + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ rfl
    exact incStageAtD_of_incStage (incStage_seedK k)
  · rintro _ rfl x _ hx_lt
    exact (lt_add_of_pos_right (sValD N k (by omega) x)
      (opow_pos (sValD N k (by omega) x) omega0_pos)).trans_le
      (strMD_seedK_ge (by omega) hx_lt)
  · intro a pa ha_lt hcof
    rw [GenReflect]
    refine ⟨?_, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
    have hlog : Ordinal.log ω a < a :=
      (Ordinal.lt_opow_iff_log_lt one_lt_omega0 pa.ne').mp h
    obtain ⟨_, rfl, x, hx, hlt⟩ := hcof (Ordinal.log ω a) hlog
    have hx_lt : sValD N k (by omega) x < ΩN (k + 2) := by
      by_contra! hge
      have hge' : sValD N k (by omega) x = ΩN (k + 2) :=
        le_antisymm (sValD_le_omegaN (by omega) x) hge
      have htop : ΩN (k + 2) ≤ sValD N k (by omega) (seedK (k + 1) x) :=
        hge' ▸ sValD_le_of_incStageAtD (incStageAtD_of_incStage (incStage_seedK k)) (zero_le (a := _))
      exact (hlt.trans ha_lt).not_ge htop
    have hlog1 : Ordinal.log ω a + 1 < a := by
      have hgt : sValD N k (by omega) x < sValD N k (by omega) (seedK (k + 1) x) :=
        (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_le (strMD_seedK_ge (by omega) hx_lt)
      exact (Order.add_one_le_of_lt (hx.trans_lt hgt)).trans_lt hlt
    obtain ⟨_, rfl, x', hx', hlt'⟩ := hcof (Ordinal.log ω a + 1) hlog1
    have hx'_lt : sValD N k (by omega) x' < ΩN (k + 2) := by
      by_contra! hge
      have hge' : sValD N k (by omega) x' = ΩN (k + 2) :=
        le_antisymm (sValD_le_omegaN (by omega) x') hge
      have htop : ΩN (k + 2) ≤ sValD N k (by omega) (seedK (k + 1) x') :=
        hge' ▸ sValD_le_of_incStageAtD (incStageAtD_of_incStage (incStage_seedK k)) (zero_le (a := _))
      exact (hlt'.trans ha_lt).not_ge htop
    have hpow : ω ^ (Ordinal.log ω a + 1) < a :=
      ((opow_le_opow_right omega0_pos hx').trans
        (le_add_self.trans (strMD_seedK_ge (by omega) hx'_lt))).trans_lt hlt'
    exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 a).not_gt hpow

/-- `pendingK (k + 1) n` satisfies `(sGroundD N k hk).R 0 0 (one (pendingK (k + 1) n))`
unconditionally for every `N ≥ 2`, `k + 1 < N`, and `n : ℕ`. -/
theorem sBaseD_pendingK {N k : ℕ} (hk : k + 1 < N) (n : ℕ) :
    (sGroundD N k hk).R 0 0 (one (pendingK (k + 1) n)) := by
  apply (sGroundD N k hk).project (sBaseD_seedK hk)
  rintro v _ _ rfl
  refine ⟨seedK (k + 1), rfl, fun x ds c₀ r hx hc₀ u₀ hu₀ => ?_⟩
  have h1 : evalM k (evalStage k ds c₀ u₀ (seedK (k + 1) v) x) ≤
      evalM k (evalStage k ds c₀ u₀ (nodeF (seedK (k + 1)) .z v) x) :=
    (evalM_evalStage_lt_nodeF_zero_atD (N := N) (hkN := by omega)
      (incStageAtD_of_incStage (incStage_seedK k)) (zero_le (a := _)) ds c₀ hx hc₀ hu₀).le
  exact h1.trans (stageRel_nodeF_seedK_le_pendingK k n x v ds c₀ r hx hc₀ u₀ hu₀)

/-- `nodeF · .z` advances `(sGroundD N k hk).R p t P` by `+ 1` unconditionally. -/
theorem sBaseD_nodeF_zero {N k : ℕ} {hk : k + 1 < N} {p t : O} {P : Fam (U (sig (k + 1)))}
    (d : (sGroundD N k hk).R p t P) :
    (sGroundD N k hk).R p (t + 1) (pair nodeF P (one .z)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ v hv ds c₀ r x hx hc₀ u₀ hu₀
    exact (d.1 hg hv ds c₀ r x hx hc₀ u₀ hu₀).trans
      (evalM_evalStage_lt_nodeF_zero_atD (d.1 hg) hv ds c₀ hx hc₀ hu₀)
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ v hv hv_lt
    have h1 : sValD N k (by omega) v < sValD N k (by omega) (g v) := d.2.1 hg hv hv_lt
    have h2 : sValD N k (by omega) (g v) ≤ sValD N k (by omega) (nodeF g .z v) :=
      sValD_mono_stageRel (by omega) fun x ds c₀ r hx hc₀ u₀ hu₀ =>
        (evalM_evalStage_lt_nodeF_zero_atD (d.1 hg) hv ds c₀ hx hc₀ hu₀).le
    exact h1.trans_le h2
  · intro a pa ha_lt hcof
    have horb : ∀ ⦃g⦄, P g → ∀ ⦃v : Tree (sig (k + 1))⦄, p ≤ sValD N k (by omega) v →
        sValD N k (by omega) (nodeF g .z v) < a →
        sValD N k (by omega) v < ⨆ n : ℕ, sValD N k (by omega) (dy g v n) ∧
        (⨆ n : ℕ, sValD N k (by omega) (dy g v n)) < a ∧
        GenReflect (constD N) (fsD N (k + 1)) (⨆ n : ℕ, sValD N k (by omega) (dy g v n)) t := by
      intro g hg v hv hlt_a
      have hdy_le_nodeF : ∀ n : ℕ, sValD N k (by omega) (dy g v n) ≤
          sValD N k (by omega) (nodeF g .z v) := by
        intro n
        apply sValD_mono_stageRel (by omega)
        intro x ds c₀ r hx hc₀ u₀ hu₀
        rw [nodeF, evalStage_lim, evalM_lim_tree]
        rcases n with _ | n
        · have hdy0 : dy g v 0 = g v := rfl
          rw [hdy0]
          have hstep : evalM k (evalStage k ds c₀ u₀ (g v) x) <
              evalM k (evalStage k ds c₀ u₀ (g (g v)) x) :=
            d.1 hg (hv.trans (sValD_le_of_incStageAtD (d.1 hg) hv)) ds c₀ r x hx hc₀ u₀ hu₀
          have hdy1 : dy g v 1 = g (g v) := rfl
          exact hstep.le.trans (hdy1 ▸ Ordinal.le_iSup
            (fun j => evalM k (evalStage k ds c₀ u₀ (dy g v (j + 1)) x)) 0)
        · exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c₀ u₀ (dy g v (j + 1)) x)) n
      have hiter_ge_p : ∀ j : ℕ, p ≤ sValD N k (by omega) (g^[j] v) := by
        intro j
        induction j with
        | zero => simpa using hv
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (sValD_le_of_incStageAtD (d.1 hg) ih)
      have hiter_lt_om : ∀ j : ℕ, sValD N k (by omega) (g^[j] v) < ΩN (k + 2) := by
        intro j
        have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
            sValD N k (by omega) (g^[m₁] v) ≤ sValD N k (by omega) (g^[m₂] v) := by
          intro m₁ m₂ hm
          induction hm with
          | refl => exact le_rfl
          | @step m _ ih =>
            rw [Function.iterate_succ_apply']
            exact ih.trans (sValD_le_of_incStageAtD (d.1 hg) (hiter_ge_p m))
        have hle_dy : sValD N k (by omega) (g^[j] v) ≤ sValD N k (by omega) (dy g v j) := by
          simpa [O10Gain2.dy] using hmono j (2 ^ j) (Nat.le_of_lt (Nat.lt_two_pow_self (n := j)))
        exact ((hle_dy.trans (hdy_le_nodeF j)).trans_lt hlt_a).trans ha_lt
      have hiter_strict : StrictMono (fun j : ℕ => sValD N k (by omega) (g^[j] v)) := by
        apply strictMono_nat_of_lt_succ
        intro j
        rw [Function.iterate_succ_apply']
        exact d.2.1 hg (hiter_ge_p j) (hiter_lt_om j)
      let b := ⨆ n : ℕ, sValD N k (by omega) (dy g v n)
      have hb_le : b ≤ sValD N k (by omega) (nodeF g .z v) := ciSup_le hdy_le_nodeF
      have hb_lt_a : b < a := hb_le.trans_lt hlt_a
      have hv_lt_b : sValD N k (by omega) v < b := by
        have h1 : sValD N k (by omega) v < sValD N k (by omega) (g v) :=
          d.2.1 hg hv (hiter_lt_om 0)
        have hdy0 : dy g v 0 = g v := rfl
        exact h1.trans_le (hdy0 ▸ Ordinal.le_iSup (fun n => sValD N k (by omega) (dy g v n)) 0)
      have hcof_b : SCofD N k (by omega) P b := by
        intro y hy
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
        refine ⟨g, hg, dy g v n, hn.le, ?_⟩
        have hpow : 2 ^ n + 1 < 2 ^ (n + 2) := by
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
          omega
        have hstep : sValD N k (by omega) (g (dy g v n)) < sValD N k (by omega) (dy g v (n + 2)) := by
          simpa [O10Gain2.dy, ← Function.iterate_succ_apply'] using hiter_strict hpow
        exact hstep.trans_le (Ordinal.le_iSup (fun j => sValD N k (by omega) (dy g v j)) (n + 2))
      exact ⟨hv_lt_b, hb_lt_a, d.2.2 (hv.trans_lt hv_lt_b) (hb_lt_a.trans ha_lt) hcof_b⟩
    have haE : E a := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
      have hlog : Ordinal.log ω a < a :=
        (Ordinal.lt_opow_iff_log_lt one_lt_omega0 ((zero_le (a := p)).trans_lt pa).ne').mp h
      obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, v, hv, hlt⟩ := hcof (max p (Ordinal.log ω a)) (max_lt pa hlog)
      obtain ⟨hv_lt_b, hb_lt_a, href_b⟩ := horb hg (le_max_left .. |>.trans hv) hlt
      have hpow : ω ^ (Ordinal.log ω a + 1) < a := by
        have h1 : Ordinal.log ω a < ⨆ n : ℕ, sValD N k (by omega) (dy g v n) :=
          ((le_max_right ..).trans hv).trans_lt hv_lt_b
        have h2 : Ordinal.log ω a + 1 < ⨆ n : ℕ, sValD N k (by omega) (dy g v n) :=
          plus href_b.e h1 (big href_b.e)
        exact (pow href_b.e h2).trans hb_lt_a
      exact (Ordinal.lt_opow_succ_log_self one_lt_omega0 a).not_gt hpow
    rw [GenReflect]
    refine ⟨haE, fun u hu _ y hy => ?_⟩
    obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, v, hv, hlt⟩ := hcof (max p y) (max_lt pa hy)
    obtain ⟨hv_lt_b, hb_lt_a, href_b⟩ := horb hg ((le_max_left ..).trans hv) hlt
    exact ⟨_, ((le_max_right ..).trans hv).trans_lt hv_lt_b, hb_lt_a,
      href_b.down (Order.le_of_lt_add_one hu)⟩

/-- **All-Level Orbit Reflection in `sGroundD`:**
For EVERY `N ≥ 2` and `k + 1 < N`, any `u : U (sig (k + 1))` with `(sGroundD N k hk).R 0 t (one u)`
forces `MultiStrongD N k _ (psiD N (k + 1) t) (nodeF u .z .z)`. -/
theorem sOrbitD_reflect {N k : ℕ} {hk : k + 1 < N} {u : U (sig (k + 1))} {t : O}
    (hu : (sGroundD N k hk).R 0 t (one u)) :
    MultiStrongD N k (by omega) (psiD N (k + 1) t) (nodeF u .z .z) := by
  have hpsi_lt : psiD N (k + 1) t < ΩN (k + 2) := (psiD_spec N (k + 1) t).2.1
  rw [multiStrongD_iff_le_strMD (N := N) (k := k) (by omega) hpsi_lt]
  have hdy_le_nodeF : ∀ n : ℕ, sValD N k (by omega) (dy u .z n) ≤
      sValD N k (by omega) (nodeF u .z .z) := by
    intro n
    apply sValD_mono_stageRel (by omega)
    intro x ds c₀ r hx hc₀ u₀ hu₀
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    rcases n with _ | n
    · have hdy0 : dy u .z 0 = u .z := rfl
      rw [hdy0]
      have hstep : evalM k (evalStage k ds c₀ u₀ (u .z) x) <
          evalM k (evalStage k ds c₀ u₀ (u (u .z)) x) :=
        hu.1 rfl (zero_le (a := _)) ds c₀ r x hx hc₀ u₀ hu₀
      have hdy1 : dy u .z 1 = u (u .z) := rfl
      exact hstep.le.trans (hdy1 ▸ Ordinal.le_iSup
        (fun j => evalM k (evalStage k ds c₀ u₀ (dy u .z (j + 1)) x)) 0)
    · exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c₀ u₀ (dy u .z (j + 1)) x)) n
  rcases eq_or_lt_of_le (sValD_le_omegaN (N := N) (k := k) (by omega) (nodeF u .z .z)) with htop | hlt_om
  · exact hpsi_lt.le.trans_eq htop.symm
  · have hiter_lt : ∀ j : ℕ, sValD N k (by omega) (u^[j] .z) < ΩN (k + 2) := by
      intro j
      have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
          sValD N k (by omega) (u^[m₁] .z) ≤ sValD N k (by omega) (u^[m₂] .z) := by
        intro m₁ m₂ hm
        induction hm with
        | refl => exact le_rfl
        | @step m _ ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (sValD_le_of_incStageAtD (hu.1 rfl) (zero_le (a := _)))
      have hle_dy : sValD N k (by omega) (u^[j] .z) ≤ sValD N k (by omega) (dy u .z j) := by
        simpa [O10Gain2.dy] using hmono j (2 ^ j) (Nat.le_of_lt (Nat.lt_two_pow_self (n := j)))
      exact (hle_dy.trans (hdy_le_nodeF j)).trans_lt hlt_om
    have hiter_strict : StrictMono (fun j : ℕ => sValD N k (by omega) (u^[j] .z)) := by
      apply strictMono_nat_of_lt_succ
      intro j
      rw [Function.iterate_succ_apply']
      exact hu.2.1 rfl (zero_le (a := _)) (hiter_lt j)
    let a := ⨆ n : ℕ, sValD N k (by omega) (dy u .z n)
    have ha_le : a ≤ sValD N k (by omega) (nodeF u .z .z) := ciSup_le hdy_le_nodeF
    have ha_lt : a < ΩN (k + 2) := ha_le.trans_lt hlt_om
    have hbase_lt : baseN (k + 1) < a := by
      have h0 : baseN (k + 1) ≤ sValD N k (by omega) .z := by
        simpa [baseN] using omegaN_succ_le_sValD (N := N) (k := k) (by omega) .z
      have h1 : sValD N k (by omega) .z < sValD N k (by omega) (u .z) :=
        hu.2.1 rfl (zero_le (a := _)) (hiter_lt 0)
      have hdy0 : dy u .z 0 = u .z := rfl
      exact (h0.trans_lt h1).trans_le (hdy0 ▸ Ordinal.le_iSup (fun n => sValD N k (by omega) (dy u .z n)) 0)
    have ha_pos : (0 : O) < a := (omegaN_pos (k + 1)).trans hbase_lt
    have hcof : SCofD N k (by omega) (one u) a := by
      intro y hy
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
      refine ⟨u, rfl, dy u .z n, hn.le, ?_⟩
      have hpow : 2 ^ n + 1 < 2 ^ (n + 2) := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
        omega
      have hstep : sValD N k (by omega) (u (dy u .z n)) < sValD N k (by omega) (dy u .z (n + 2)) := by
        simpa [O10Gain2.dy, ← Function.iterate_succ_apply'] using hiter_strict hpow
      exact hstep.trans_le (Ordinal.le_iSup (fun j => sValD N k (by omega) (dy u .z j)) (n + 2))
    have href : GenReflect (constD N) (fsD N (k + 1)) a t := hu.2.2 ha_pos ha_lt hcof
    have hpsi_le_a : psiD N (k + 1) t ≤ a := genPsi_le hbase_lt href
    exact hpsi_le_a.trans ha_le

/-- Globally extensive level-`(k + 1)` body (`ExtStage0` generalized to arbitrary `k : ℕ`). -/
def GExtK (k : ℕ) (c : C (sig (k + 1))) : Prop :=
  ∀ (ds : List (Tree (sig (k + 1)))) (c₀ : C (sig k)) (q : O) (x : Tree (sig k)),
    q ≤ evalM k x → ExtC k q c₀ → ∀ (u₀ : U (sig k)), IncK k q u₀ →
      ∀ (g : U (sig (k + 1))),
        (∀ v, evalM k (evalStage k ds c₀ u₀ v x) < evalM k (evalStage k ds c₀ u₀ (g v) x)) →
        ∀ v, evalM k (evalStage k ds c₀ u₀ (g v) x) < evalM k (evalStage k ds c₀ u₀ (c g v) x)

theorem incStage_of_gExtK {k : ℕ} {c : C (sig (k + 1))} (hc : GExtK k c)
    {g : U (sig (k + 1))} (hg : IncStage k g) : IncStage k (c g) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ v
  exact (hg ds c₀ q x hx hc₀ u₀ hu₀ v).trans
    (hc ds c₀ q x hx hc₀ u₀ hu₀ g (hg ds c₀ q x hx hc₀ u₀ hu₀) v)

theorem gExtK_muK (k : ℕ) : GExtK k (muK (k + 1)) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ g hg v
  have h1 : evalM k (evalStage k ds c₀ u₀ (g v) x) <
      evalM k (evalStage k ds c₀ u₀ (nodeF g .z v) x) := by
    have hdy : dy g v 1 = g (g v) := rfl
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact (hg (g v)).trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM k (evalStage k ds c₀ u₀ (dy g v (n + 1)) x)) 0)
  exact h1.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c₀ u₀ x hg v v)

theorem gExtK_readScoped {k : ℕ} {c : C (sig (k + 1))} (hc : GExtK k c) (T : Tree (sig (k + 2))) :
    GExtK k (readScoped (zeroK (k + 1)) c T) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ g hg v
  have h1 := hc ds c₀ q x hx hc₀ u₀ hu₀
  exact (h1 g hg v).trans
    ((lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x T h1 hg v))

theorem gExtK_zeroK {k : ℕ} {c : C (sig (k + 1))} (hc : GExtK k c) :
    GExtK k (zeroK (k + 1) c) :=
  gExtK_readScoped hc .z

/-- Comparison of level-`(k + 1)` bodies at `x`, on globally strict operators above `sValD x`. -/
def gBodiesRelD (N k : ℕ) (hkN : k < N) (x : Tree (sig (k + 1))) (b c : C (sig (k + 1))) : Prop :=
  ∀ g : U (sig (k + 1)), IncStage k g → IncStageAtD N k hkN (sValD N k hkN x) g →
    sGroundRelD k x (b g) (c g)

/-- Lifting rule of a level-`(k + 1)` body family, tested on globally strict operator families. -/
def GLiftD (N k : ℕ) (hk : k + 1 < N) (p t : O) (P : Fam (C (sig (k + 1)))) : Prop :=
  ∀ ⦃q v : O⦄ ⦃G : Fam (U (sig (k + 1)))⦄, p ≤ q → (∀ g, G g → IncStage k g) →
    (sGroundD N k hk).R q v G → (sGroundD N k hk).R q (bill v t) (pair (fun g b => b g) G P)

/-- Enriched body test on `C (sig (k + 1))` measured by `sValD N k`. -/
def gBodiesD (N k : ℕ) (hk : k + 1 < N) : STestD N k hk (C (sig (k + 1))) where
  r := gBodiesRelD N k (by omega)
  refl := fun x b g _ _ => sGroundRelD_refl k x (b g)
  R := GLiftD N k hk
  join := by
    rintro p t P ⟨b₀, hb₀, u₀, L₀, d₀, s₀⟩ co
    intro q v G pq hG d
    have sub {b w} (h : SPartD (N := N) (k := k) (by omega)
        (gBodiesRelD N k (by omega)) (GLiftD N k hk) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPartD (N := N) (k := k) (by omega) (sGroundD N k hk).r (sGroundD N k hk).R
          (pair (fun g b => b g) G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' := (sGroundD N k hk).weaken d qc le_rfl
      refine ⟨_, l bc hG d', ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, hle g (hG g hg) (incStageAtD_mono hx (d'.1 hg))⟩
    have h₀ : SPartD (N := N) (k := k) (by omega) (gBodiesRelD N k (by omega))
        (GLiftD N k hk) P b₀ u₀ := ⟨L₀, d₀, s₀⟩
    refine (sGroundD N k hk).join ⟨q, le_rfl, _, sub h₀ (hb₀.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u₀)))), sub h₀ (hb₀.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_genD hk e c ht v hz
    obtain ⟨b', ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- `muK (k + 1)` is a `gBodiesD` body at `0 0` unconditionally for all `N ≥ 2`, `k + 1 < N`. -/
theorem gBodiesD_muK {N k : ℕ} (hk : k + 1 < N) :
    (gBodiesD N k hk).R 0 0 (one (muK (k + 1))) := by
  intro q v G _ hG d
  rw [bill, opow_zero]
  apply (sGroundD N k hk).project (sBaseD_nodeF_zero d)
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
  exact ⟨nodeF g .z, ⟨g, hg, .z, rfl, rfl⟩, fun w => stageRel_nodeF_zero_le_muK (hG g hg) w x⟩

end GroundBodiesAndOrbit

/-! ### Section 3: All-Level Multi-Stage Enriched Tower `stageSD`, `SMultiD`, `SStartD`,
General-`k` `pendingK` Domination, and Collapse Bridges -/

section EnrichedSTowerAndBridge

/-- Stage comparison of level-`(k + 2)` trees at `x : Tree (sig (k + 1))`. -/
def sStageRelD (N k : ℕ) (hkN : k < N) (x : Tree (sig (k + 1)))
    (T₁ T₂ : Tree (sig (k + 2))) : Prop :=
  ∀ (ds : List (Tree (sig (k + 2)))) (c : C (sig (k + 1))), GExtK k c →
    ∀ g : U (sig (k + 1)), IncStage k g → IncStageAtD N k hkN (sValD N k hkN x) g →
      sGroundRelD k x (readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds T₁) g)
        (readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds T₂) g)

theorem sStageRelD_refl {N k : ℕ} (hkN : k < N) (x : Tree (sig (k + 1))) (T : Tree (sig (k + 2))) :
    sStageRelD N k hkN x T T :=
  fun _ c _ g _ _ => sGroundRelD_refl k x (readScoped (zeroK (k + 1)) c _ g)

/-- Stage-0 enriched lifting rule along `readScoped (zeroK (k + 1))`. -/
def SLiftGD (N k : ℕ) (hk : k + 1 < N) : Check (Tree (sig (k + 2))) := fun p t L =>
  ∀ ⦃q v : O⦄ ⦃K : Fam (C (sig (k + 1)))⦄, p ≤ q → (∀ c, K c → GExtK k c) →
    (gBodiesD N k hk).R q v K →
    (gBodiesD N k hk).R q (bill v t) (pair (readScoped (zeroK (k + 1))) K L)

/-- Stage 0 of the enriched `STower`. -/
def stage0SD (N k : ℕ) (hk : k + 1 < N) : STestD N k hk (Tree (sig (k + 2))) where
  r := sStageRelD N k (by omega)
  refl := sStageRelD_refl (by omega)
  R := SLiftGD N k hk
  join := by
    intro p t P first co q v K pq hK d
    have sub {b w} (h : SPartD (N := N) (k := k) (by omega)
        (sStageRelD N k (by omega)) (SLiftGD N k hk) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPartD (N := N) (k := k) (by omega) (gBodiesD N k hk).r (gBodiesD N k hk).R
          (pair (readScoped (zeroK (k + 1))) K P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' := (gBodiesD N k hk).weaken d qc le_rfl
      refine ⟨_, l bc hK d', ?_⟩
      rintro x hx _ ⟨c', hc', y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨c', hc', u, hu, rfl⟩, fun g hg hg' => hle [] c' (hK c' hc') g hg hg'⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine (gBodiesD N k hk).join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt w hw c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hw.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u)))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_genD hk e c ht v hw
    obtain ⟨b, ba, w', j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w',
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- All-level enriched `STower`: stage `m + 1` promotes stage `m` along `(algsK (k + 2)).i`. -/
def stageSD (N k : ℕ) (hk : k + 1 < N) :
    ℕ → {A : STestD N k hk (Tree (sig (k + 2))) // A.r = sStageRelD N k (by omega)}
  | 0 => ⟨stage0SD N k hk, rfl⟩
  | m + 1 => ⟨sPromoteD (stageSD N k hk m).1 (algsK (k + 2)).i
      (sStageRelD N k (by omega)) (sStageRelD_refl (by omega))
      (fun {x v w} h d => by
        rw [(stageSD N k hk m).2]
        intro ds c hc g hg hg'
        exact h (d :: ds) c hc g hg hg'), rfl⟩

abbrev stTD (N k : ℕ) (hk : k + 1 < N) (m : ℕ) : STestD N k hk (Tree (sig (k + 2))) :=
  (stageSD N k hk m).1

theorem stTD_r {N k : ℕ} (hk : k + 1 < N) (m : ℕ) :
    (stTD N k hk m).r = sStageRelD N k (by omega) :=
  (stageSD N k hk m).2

/-- Multi-stage enriched strength on `Tree (sig (k + 2))` measured by `sValD N k`. -/
def SMultiD (N k : ℕ) (hk : k + 1 < N) (α : O) (T : Tree (sig (k + 2))) : Prop :=
  ∀ m : ℕ, (stTD N k hk m).R 0 α (one T)

/-- All-level enriched `SStartD`: the empty level-`(k + 2)` tree has measured strength `ΩN (k + 2)`. -/
def SStartD (N k : ℕ) (hk : k + 1 < N) : Prop :=
  SMultiD N k hk (ΩN (k + 2)) .z

theorem sLiftGD_of_sMultiD {N k : ℕ} {hk : k + 1 < N} {α : O} {T : Tree (sig (k + 2))}
    (h : SMultiD N k hk α T) : SLiftGD N k hk 0 α (one T) := h 0

theorem sStageRelD_lim {N k : ℕ} (hkN : k < N) (x : Tree (sig (k + 1)))
    (f : ℕ → Tree (sig (k + 2))) (n : ℕ) :
    sStageRelD N k hkN x (f (n + 1)) (.lim f) := by
  intro ds c _ g _ _ w ds₀ c₀ r _ _ u₀ _
  rw [evalFold_lim]
  change evalM k (evalStage k ds₀ c₀ u₀
      (readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds (f (n + 1))) g x) w) ≤
    evalM k (evalStage k ds₀ c₀ u₀
      (.lim fun j => readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds (f j)) g x) w)
  rw [evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup
    (fun j => evalM k (evalStage k ds₀ c₀ u₀
      (readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds (f (j + 1))) g x) w)) n

/-- Enriched `sMultiD_boost`: `seedK (k + 2)` boosts measured strength `t` to `bill t t`. -/
theorem sMultiD_boost {N k : ℕ} {hk : k + 1 < N} {t : O} {u : Tree (sig (k + 2))}
    (d : SMultiD N k hk t u) : SMultiD N k hk (bill t t) (seedK (k + 2) u) := by
  intro m
  apply (stTD N k hk m).project (d (m + 1) le_rfl (d m))
  rintro x _ _ rfl
  exact ⟨_, ⟨u, rfl, u, rfl, rfl⟩, (stTD N k hk m).refl x _⟩

private theorem dyadic_bill_cofinal_d (t : O) {z : O}
    (hz : z < Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) :
    ∃ n : ℕ, z < (fun s => bill s s)^[2 ^ (n + 1)] t := by
  let f : O → O := fun s => bill s s
  have hinc : StrictMono (fun n : ℕ => f^[n] t) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  by_contra! hb
  apply hz.not_ge
  apply Ordinal.nfp_le
  intro n
  have hm : (fun x : O => ω ^ x)^[n] (t + 1) ≤ f^[n + 1] t := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, f, bill]
      exact add_le_add le_rfl (by simpa using Order.add_one_le_of_lt (opow_pos t omega0_pos))
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
      exact (opow_le_opow_right omega0_pos ih).trans le_add_self
  have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  exact hm.trans ((hinc.monotone hlt.le).trans (hb n))

/-- Enriched `sMultiD_tower`: `nodeF (seedK (k + 2)) .z` raises measured strength `t` to
`nfp (ω ^ ·) (t + 1)`. -/
theorem sMultiD_tower {N k : ℕ} {hk : k + 1 < N} {t : O} {u : Tree (sig (k + 2))}
    (d : SMultiD N k hk t u) :
    SMultiD N k hk (Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) (nodeF (seedK (k + 2)) .z u) := by
  let f : O → O := fun s => bill s s
  have hiter : ∀ j : ℕ, SMultiD N k hk (f^[j] t) ((seedK (k + 2))^[j] u) := by
    intro j
    induction j with
    | zero => exact d
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact sMultiD_boost ih
  intro m
  have sub (n : ℕ) : SPartD (N := N) (k := k) (by omega)
      (stTD N k hk m).r (stTD N k hk m).R (one (nodeF (seedK (k + 2)) .z u)) 0
      (f^[2 ^ (n + 1)] t) := by
    refine ⟨_, hiter (2 ^ (n + 1)) m, ?_⟩
    rintro x _ _ rfl
    refine ⟨dy (seedK (k + 2)) u (n + 1), rfl, ?_⟩
    rw [stTD_r]
    have hn : nodeF (seedK (k + 2)) .z u = .lim (dy (seedK (k + 2)) u) := by rw [nodeF]
    rw [hn]
    exact sStageRelD_lim (by omega) x (dy (seedK (k + 2)) u) n
  refine (stTD N k hk m).join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨n, hn⟩ := dyadic_bill_cofinal_d t hz
  exact ⟨0, pa, _, hn, sub n⟩

/-- **General-`k` `readScoped` Domination of `nodeF (seedK (k + 2)) .z` by `pendingK (k + 2) n`:**
works for EVERY `k, n : ℕ`, handling both new-slot and old-slot `.ask` branches cleanly. -/
theorem evalM_evalStage_readScoped_nodeF_seedK_le_pendingK {k : ℕ}
    (ds : List (Tree (sig (k + 1)))) (c₀ : C (sig k)) (u₀ : U (sig k)) (x : Tree (sig k))
    {c₁ : C (sig (k + 1))}
    (hc₁ : ∀ g, (∀ v, evalM k (evalStage k ds c₀ u₀ v x) < evalM k (evalStage k ds c₀ u₀ (g v) x)) →
      ∀ v, evalM k (evalStage k ds c₀ u₀ (g v) x) < evalM k (evalStage k ds c₀ u₀ (c₁ g v) x))
    {g₁ : U (sig (k + 1))}
    (hg₁ : ∀ v, evalM k (evalStage k ds c₀ u₀ v x) < evalM k (evalStage k ds c₀ u₀ (g₁ v) x))
    (y₁ : Tree (sig (k + 1))) (n : ℕ) (y₂ : Tree (sig (k + 2))) :
    evalM k (evalStage k ds c₀ u₀
        (readScoped (zeroK (k + 1)) c₁ (nodeF (seedK (k + 2)) .z y₂) g₁ y₁) x) ≤
      evalM k (evalStage k ds c₀ u₀
        (readScoped (zeroK (k + 1)) c₁ (pendingK (k + 2) n y₂) g₁ y₁) x) := by
  let E₁ : Tree (sig (k + 2)) → O := fun T =>
    evalM k (evalStage k ds c₀ u₀ (readScoped (zeroK (k + 1)) c₁ T g₁ y₁) x)
  have hE1_lim : ∀ f : ℕ → Tree (sig (k + 2)), E₁ (.lim f) = ⨆ m : ℕ, E₁ (f (m + 1)) := fun f => by
    change evalM k (evalStage k ds c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (.lim f) g₁ y₁) x) = _
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    rw [evalStage_lim, evalM_lim_tree]
  have hE1_ask_ge : ∀ (i : Fin (sig (k + 2)).length) (f : (sig (k + 2)).get i → Tree (sig (k + 2)))
      (B : O), (∀ z, B ≤ E₁ (f z)) → B ≤ E₁ (.ask i f) := by
    intro i f B hB
    change B ≤ evalM k (evalStage k ds c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (.ask i f) g₁ y₁) x)
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    by_cases hi : i.val < (sig (k + 1)).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig (k + 1)).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [ownerEnv_oldSlot]; dsimp only
      by_cases hj : j.val < (sig k).length
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin (sig k).length, j = oldSlot j' := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j'.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j'.val + 1) := omegaN_pos (j'.val + 1)
          haveI : Nonempty {t : Tree (sig j'.val) // (0 : O) ≤ evalM j'.val t} :=
            nonempty_above_evalM j'.val 0 h0
          have hinf : B ≤ ⨅ t : {t : Tree (sig j'.val) // (0 : O) ≤ evalM j'.val t},
              evalM (k' + 1) (evalStage (k' + 1) ds c₀ u₀
                (readScoped (zeroK (k' + 2)) c₁
                  (f (cast (oldSlot_get (oldSlot j')).symm (cast (oldSlot_get j').symm (treeToSlot j' t.val)))) g₁ y₁) x) :=
            le_ciInf fun t => hB _
          exact hinf.trans (Ordinal.le_iSup
            (fun α : Set.Iio (ΩN (j'.val + 1)) =>
              ⨅ t : {t : Tree (sig j'.val) // α.val ≤ evalM j'.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds c₀ u₀
                  (readScoped (zeroK (k' + 2)) c₁
                    (f (cast (oldSlot_get (oldSlot j')).symm (cast (oldSlot_get j').symm (treeToSlot j' t.val)))) g₁ y₁) x))
            ⟨0, h0⟩)
      · have heq : j = newSlot (sig k) := eq_newSlot_of_not_old j hj
        subst heq
        rw [evalStage_ask_new]
        exact hB _
    · have heq : i = newSlot (sig (k + 1)) := eq_newSlot_of_not_old i hi
      subst heq
      rw [ownerEnv_newSlot]; dsimp only
      exact hB _
  have hE1_lt_s : ∀ t : Tree (sig (k + 2)), E₁ t < E₁ (.s t) := by
    intro t
    have hc₁' : ∀ g, (∀ v, evalM k (evalStage k ds c₀ u₀ v x) < evalM k (evalStage k ds c₀ u₀ (g v) x)) →
        ∀ v, evalM k (evalStage k ds c₀ u₀ (g v) x) <
          evalM k (evalStage k ds c₀ u₀ (readScoped (zeroK (k + 1)) c₁ t g v) x) :=
      fun g hg v => (hc₁ g hg v).trans
        ((lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x t hc₁ hg v))
    have hstep : E₁ t < evalM k (evalStage k ds c₀ u₀
        (readScoped (zeroK (k + 1)) (readScoped (zeroK (k + 1)) c₁ t) t g₁ y₁) x) :=
      (lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x t hc₁' hg₁ y₁)
    have hdy : dy (fun d => readScoped (zeroK (k + 1)) d t) c₁ 1 =
        readScoped (zeroK (k + 1)) (readScoped (zeroK (k + 1)) c₁ t) t := rfl
    change E₁ t < evalM k (evalStage k ds c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (.s t) g₁ y₁) x)
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    rw [evalStage_lim, evalM_lim_tree]
    exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
      (fun j => evalM k (evalStage k ds c₀ u₀
        (dy (fun d => readScoped (zeroK (k + 1)) d t) c₁ (j + 1) g₁ y₁) x)) 0)
  have hnodeI : ∀ (w d : Tree (sig (k + 2))), E₁ (.s d) ≤ E₁ (nodeI d w) := by
    intro w
    induction w with
    | z => intro d; exact le_rfl
    | s w ih =>
      intro d
      have hstep : E₁ (.s d) ≤ E₁ (nodeI (nodeI d w) w) :=
        (ih d).trans ((hE1_lt_s (nodeI d w)).le.trans (ih (nodeI d w)))
      have hdy : dy (fun e => nodeI e w) d 1 = nodeI (nodeI d w) w := rfl
      rw [nodeI, hE1_lim]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup (fun j => E₁ (dy (fun e => nodeI e w) d (j + 1))) 0)
    | lim f ih =>
      intro d
      rw [nodeI, hE1_lim]
      exact (ih 1 d).trans (Ordinal.le_iSup (fun j => E₁ (nodeI d (f (j + 1)))) 0)
    | ask i f ih =>
      intro d
      rw [nodeI]
      exact hE1_ask_ge i _ _ (fun z => ih z d)
  have hfoldI : ∀ (i : Fin (sig (k + 2)).length)
      (H : (sig (k + 2)).get i → Tree (sig (k + 2)) → Tree (sig (k + 2))),
      (∀ z d, E₁ (.s d) ≤ E₁ (H z d)) →
      ∀ (w d : Tree (sig (k + 2))), E₁ (.s d) ≤ E₁ (foldReqI i H d w) := by
    intro i H hH w
    induction w with
    | z =>
      intro d
      rw [foldReqI]
      exact hE1_ask_ge i _ _ (fun z => hH z d)
    | s w ih =>
      intro d
      have hstep : E₁ (.s d) ≤ E₁ (foldReqI i H (foldReqI i H d w) w) :=
        (ih d).trans ((hE1_lt_s _).le.trans (ih _))
      have hdy : dy (fun e => foldReqI i H e w) d 1 = foldReqI i H (foldReqI i H d w) w := rfl
      rw [foldReqI, hE1_lim]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup
        (fun j => E₁ (dy (fun e => foldReqI i H e w) d (j + 1))) 0)
    | lim f ih =>
      intro d
      rw [foldReqI, hE1_lim]
      exact (ih 1 d).trans (Ordinal.le_iSup (fun j => E₁ (foldReqI i H d (f (j + 1)))) 0)
    | ask j f ih =>
      intro d
      rw [foldReqI]
      exact hE1_ask_ge j _ _ (fun z => ih z d)
  have hreadyI : ∀ {G : Config (sig (k + 2))} (R : Ready G) (r : Fin (sig (k + 2)).length)
      (d w : Tree (sig (k + 2))), E₁ (.s d) ≤ E₁ ((R.alg r).i d w) := by
    intro G R r
    induction hrv : r.val using Nat.strong_induction_on generalizing r with
    | h m ihm =>
      intro d w
      rw [Ready.alg]; simp only [reqAlgs]
      refine hfoldI r _ (fun z d' => ?_) w d
      split
      · exact hnodeI (R.liftReply r z) d'
      · rename_i j hj
        exact ihm j (hrv ▸ R.wellTyped r j hj) ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl d' (R.liftReply r z)
  have hseed_gt : ∀ t : Tree (sig (k + 2)), E₁ t < E₁ (seedK (k + 2) t) := by
    intro t
    refine (hE1_lt_s t).trans_le ?_
    change E₁ (.s t) ≤ E₁ ((algsK (k + 2)).i t t)
    unfold algsK boundedAlgs
    split
    · exact hnodeI t t
    · exact hreadyI (canonEnv (k + 2)).R _ t t
  have hgt_nodeF : ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
      ∀ v, E₁ (g' v) < E₁ (nodeF g' .z v) := fun {g'} hg' v => by
    have hdy : dy g' v 1 = g' (g' v) := rfl
    rw [nodeF, hE1_lim]
    exact (hg' (g' v)).trans_le (hdy ▸ Ordinal.le_iSup (fun j => E₁ (dy g' v (j + 1))) 0)
  have hnodeF_le_algsF : ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
      ∀ (t y : Tree (sig (k + 2))), E₁ (nodeF g' .z y) ≤ E₁ ((algsK (k + 2)).f g' t y) := by
    have hnodeF_gen : ∀ (t : Tree (sig (k + 2))) {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (nodeF g' t v) := by
      intro t
      induction t with
      | z => intro _ _ _; exact le_rfl
      | s t ih =>
        intro g' hg' v
        have hg1 : ∀ w, E₁ w < E₁ (nodeF g' t w) :=
          fun w => (hg' w).trans ((hgt_nodeF hg' w).trans_le (ih hg' w))
        have hstep : E₁ (nodeF g' .z v) ≤ E₁ (nodeF (nodeF g' t) t v) :=
          (ih hg' v).trans ((hgt_nodeF hg1 v).le.trans (ih hg1 v))
        have hdy : dy (fun e => nodeF e t) g' 1 = nodeF (nodeF g' t) t := rfl
        conv_rhs => rw [nodeF, hE1_lim]
        exact hstep.trans (hdy ▸ Ordinal.le_iSup
          (fun j => E₁ (dy (fun e => nodeF e t) g' (j + 1) v)) 0)
      | lim f ih =>
        intro g' hg' v
        conv_rhs => rw [nodeF, hE1_lim]
        exact (ih 1 hg' v).trans (Ordinal.le_iSup (fun j => E₁ (nodeF g' (f (j + 1)) v)) 0)
      | ask i f ih =>
        intro g' hg' v
        conv_rhs => rw [nodeF]
        exact hE1_ask_ge i _ _ (fun z => ih z hg' v)
    have hfoldF : ∀ (i : Fin (sig (k + 2)).length)
        (H : (sig (k + 2)).get i → U (sig (k + 2)) → U (sig (k + 2))),
        (∀ z {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
          ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (H z g' v)) →
        ∀ (t : Tree (sig (k + 2))) {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (foldReqF i H g' t v) := by
      intro i H hH t
      induction t with
      | z =>
        intro g' hg' v
        rw [foldReqF]
        exact hE1_ask_ge i _ _ (fun z => hH z hg' v)
      | s t ih =>
        intro g' hg' v
        have hg1 : ∀ w, E₁ w < E₁ (foldReqF i H g' t w) :=
          fun w => (hg' w).trans ((hgt_nodeF hg' w).trans_le (ih hg' w))
        have hstep : E₁ (nodeF g' .z v) ≤ E₁ (foldReqF i H (foldReqF i H g' t) t v) :=
          (ih hg' v).trans ((hgt_nodeF hg1 v).le.trans (ih hg1 v))
        have hdy : dy (fun e => foldReqF i H e t) g' 1 = foldReqF i H (foldReqF i H g' t) t := rfl
        conv_rhs => rw [foldReqF, hE1_lim]
        exact hstep.trans (hdy ▸ Ordinal.le_iSup
          (fun j => E₁ (dy (fun e => foldReqF i H e t) g' (j + 1) v)) 0)
      | lim f ih =>
        intro g' hg' v
        conv_rhs => rw [foldReqF, hE1_lim]
        exact (ih 1 hg' v).trans (Ordinal.le_iSup (fun j => E₁ (foldReqF i H g' (f (j + 1)) v)) 0)
      | ask j f ih =>
        intro g' hg' v
        conv_rhs => rw [foldReqF]
        exact hE1_ask_ge j _ _ (fun z => ih z hg' v)
    have hreadyF : ∀ {G : Config (sig (k + 2))} (R : Ready G) (r : Fin (sig (k + 2)).length)
        (t : Tree (sig (k + 2))) {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (nodeF g' .z v) ≤ E₁ ((R.alg r).f g' t v) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t g' hg' v
        rw [Ready.alg]; simp only [reqAlgs]
        refine hfoldF r _ (fun z {g''} hg'' v' => ?_) t hg' v
        split
        · exact hnodeF_gen (R.liftReply r z) hg'' v'
        · rename_i j hj
          exact ihm j (hrv ▸ R.wellTyped r j hj) ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl
            (R.liftReply r z) hg'' v'
    intro g' hg' t y
    unfold algsK boundedAlgs
    split
    · exact hnodeF_gen t hg' y
    · exact hreadyF (canonEnv (k + 2)).R _ t hg' y
  have hmu_gt : ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
      ∀ v, E₁ (g' v) < E₁ (muK (k + 2) g' v) := fun {g'} hg' v =>
    (hgt_nodeF hg' v).trans_le (hnodeF_le_algsF hg' v v)
  have hread_ge : ∀ (T : Tree (sig (k + 3))) {c₂ : C (sig (k + 2))},
      (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
      ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
      ∀ v, E₁ (c₂ g' v) < E₁ (readScoped (zeroK (k + 2)) c₂ T g' v) := by
    have hnodeB_gt : ∀ (t : Tree (sig (k + 2))) {c₂ : C (sig (k + 2))},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
        ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (c₂ g' v) < E₁ (nodeB c₂ t g' v) := by
      intro t
      induction t with
      | z =>
        intro c₂ hc₂ g' hg' v
        have hcg : ∀ w, E₁ w < E₁ (c₂ g' w) := fun w => (hg' w).trans (hc₂ g' hg' w)
        have hdy : dy c₂ g' 1 = c₂ (c₂ g') := rfl
        rw [nodeB, hE1_lim]
        exact (hc₂ (c₂ g') hcg v).trans_le (hdy ▸ Ordinal.le_iSup (fun j => E₁ (dy c₂ g' (j + 1) v)) 0)
      | s t ih =>
        intro c₂ hc₂ g' hg' v
        have hc1 : ∀ g'', (∀ w, E₁ w < E₁ (g'' w)) → ∀ w, E₁ (g'' w) < E₁ (nodeB c₂ t g'' w) :=
          fun g'' hg'' w => (hc₂ g'' hg'' w).trans (ih hc₂ hg'' w)
        have hstep : E₁ (c₂ g' v) < E₁ (nodeB (nodeB c₂ t) t g' v) :=
          (ih hc₂ hg' v).trans (ih hc1 hg' v)
        have hdy : dy (fun e => nodeB e t) c₂ 1 = nodeB (nodeB c₂ t) t := rfl
        rw [nodeB, hE1_lim]
        exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
          (fun j => E₁ (dy (fun e => nodeB e t) c₂ (j + 1) g' v)) 0)
      | lim f ih =>
        intro c₂ hc₂ g' hg' v
        rw [nodeB, hE1_lim]
        exact (ih 1 hc₂ hg' v).trans_le (Ordinal.le_iSup (fun j => E₁ (nodeB c₂ (f (j + 1)) g' v)) 0)
      | ask i f ih =>
        intro c₂ hc₂ g' hg' v
        rw [nodeB]
        exact (lt_add_one _).trans_le (hE1_ask_ge i _ _ (fun z => Order.add_one_le_of_lt (ih z hc₂ hg' v)))
    have hfoldB : ∀ (i : Fin (sig (k + 2)).length)
        (H : (sig (k + 2)).get i → C (sig (k + 2)) → C (sig (k + 2))),
        (∀ z {c₂ : C (sig (k + 2))},
          (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
          ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
          ∀ v, E₁ (c₂ g' v) < E₁ (H z c₂ g' v)) →
        ∀ (t : Tree (sig (k + 2))) {c₂ : C (sig (k + 2))},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
        ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (c₂ g' v) < E₁ (foldReqB i H c₂ t g' v) := by
      intro i H hH t
      induction t with
      | z =>
        intro c₂ hc₂ g' hg' v
        rw [foldReqB]
        exact (lt_add_one _).trans_le (hE1_ask_ge i _ _ (fun z => Order.add_one_le_of_lt (hH z hc₂ hg' v)))
      | s t ih =>
        intro c₂ hc₂ g' hg' v
        have hc1 : ∀ g'', (∀ w, E₁ w < E₁ (g'' w)) → ∀ w, E₁ (g'' w) < E₁ (foldReqB i H c₂ t g'' w) :=
          fun g'' hg'' w => (hc₂ g'' hg'' w).trans (ih hc₂ hg'' w)
        have hstep : E₁ (c₂ g' v) < E₁ (foldReqB i H (foldReqB i H c₂ t) t g' v) :=
          (ih hc₂ hg' v).trans (ih hc1 hg' v)
        have hdy : dy (fun e => foldReqB i H e t) c₂ 1 = foldReqB i H (foldReqB i H c₂ t) t := rfl
        rw [foldReqB, hE1_lim]
        exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
          (fun j => E₁ (dy (fun e => foldReqB i H e t) c₂ (j + 1) g' v)) 0)
      | lim f ih =>
        intro c₂ hc₂ g' hg' v
        rw [foldReqB, hE1_lim]
        exact (ih 1 hc₂ hg' v).trans_le (Ordinal.le_iSup (fun j => E₁ (foldReqB i H c₂ (f (j + 1)) g' v)) 0)
      | ask j f ih =>
        intro c₂ hc₂ g' hg' v
        rw [foldReqB]
        exact (lt_add_one _).trans_le (hE1_ask_ge j _ _ (fun z => Order.add_one_le_of_lt (ih z hc₂ hg' v)))
    have hreadyB : ∀ {G : Config (sig (k + 2))} (R : Ready G) (r : Fin (sig (k + 2)).length)
        (t : Tree (sig (k + 2))) {c₂ : C (sig (k + 2))},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
        ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (c₂ g' v) < E₁ ((R.alg r).b c₂ t g' v) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t c₂ hc₂ g' hg' v
        rw [Ready.alg]; simp only [reqAlgs]
        refine hfoldB r _ (fun z {c₂'} hc₂' {g''} hg'' v' => ?_) t hc₂ hg' v
        split
        · exact hnodeB_gt (R.liftReply r z) hc₂' hg'' v'
        · rename_i j hj
          exact ihm j (hrv ▸ R.wellTyped r j hj) ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl
            (R.liftReply r z) hc₂' hg'' v'
    have hzero_gt : ∀ {c₂ : C (sig (k + 2))},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
        ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (c₂ g' v) < E₁ (zeroK (k + 2) c₂ g' v) := by
      intro c₂ hc₂ g' hg' v
      change E₁ (c₂ g' v) < E₁ ((algsK (k + 2)).b c₂ v g' v)
      unfold algsK boundedAlgs
      split
      · exact hnodeB_gt v hc₂ hg' v
      · exact hreadyB (canonEnv (k + 2)).R _ v hc₂ hg' v
    intro T
    induction T with
    | z =>
      intro c₂ hc₂ g' hg' v
      exact hzero_gt hc₂ hg' v
    | s T ih =>
      intro c₂ hc₂ g' hg' v
      have hc1 : ∀ g'', (∀ w, E₁ w < E₁ (g'' w)) →
          ∀ w, E₁ (g'' w) < E₁ (readScoped (zeroK (k + 2)) c₂ T g'' w) :=
        fun g'' hg'' w => (hc₂ g'' hg'' w).trans (ih hc₂ hg'' w)
      have hstep : E₁ (c₂ g' v) <
          E₁ (readScoped (zeroK (k + 2)) (readScoped (zeroK (k + 2)) c₂ T) T g' v) :=
        (ih hc₂ hg' v).trans (ih hc1 hg' v)
      have hdy : dy (fun d => readScoped (zeroK (k + 2)) d T) c₂ 1 =
          readScoped (zeroK (k + 2)) (readScoped (zeroK (k + 2)) c₂ T) T := rfl
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [hE1_lim]
      exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
        (fun j => E₁ (dy (fun d => readScoped (zeroK (k + 2)) d T) c₂ (j + 1) g' v)) 0)
    | lim f ih =>
      intro c₂ hc₂ g' hg' v
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [hE1_lim]
      exact (ih 1 hc₂ hg' v).trans_le
        (Ordinal.le_iSup (fun j => E₁ (readScoped (zeroK (k + 2)) c₂ (f (j + 1)) g' v)) 0)
    | ask i f ih =>
      intro c₂ hc₂ g' hg' v
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      by_cases hi : i.val < (sig (k + 2)).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig (k + 2)).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [ownerEnv_oldSlot]; dsimp only
        exact (lt_add_one _).trans_le (hE1_ask_ge j _ _ (fun z => Order.add_one_le_of_lt (ih _ hc₂ hg' v)))
      · have heq : i = newSlot (sig (k + 2)) := eq_newSlot_of_not_old i hi
        subst heq
        rw [ownerEnv_newSlot]; dsimp only
        exact ih _ hc₂ hg' v
  have hpend_inc : ∀ m : ℕ, ∀ v, E₁ v < E₁ (pendingK (k + 2) m v) := by
    intro m
    induction m with
    | zero =>
      intro v
      exact (hseed_gt v).trans ((hmu_gt hseed_gt v).trans
        (hread_ge _ (fun _ hg => hmu_gt hg) hseed_gt v))
    | succ m ih =>
      intro v
      rw [pendingK_succ]
      exact (ih v).trans ((hmu_gt ih v).trans (hread_ge _ (fun _ hg => hmu_gt hg) ih v))
  have hpend_ge : ∀ m : ℕ, ∀ v, E₁ (nodeF (seedK (k + 2)) .z v) ≤ E₁ (pendingK (k + 2) m v) := by
    intro m
    induction m with
    | zero =>
      intro v
      exact (hnodeF_le_algsF hseed_gt v v).trans
        (hread_ge _ (fun _ hg => hmu_gt hg) hseed_gt v).le
    | succ m ih =>
      intro v
      rw [pendingK_succ]
      exact (ih v).trans ((hmu_gt (hpend_inc m) v).trans
        (hread_ge _ (fun _ hg => hmu_gt hg) (hpend_inc m) v)).le
  exact hpend_ge n y₂

/-- At stage 0, `pendingK (k + 2) n y₂` dominates `nodeF (seedK (k + 2)) .z y₂` in `gBodiesRelD`
for EVERY `N ≥ 2`, `k + 1 < N`, `n : ℕ`, and `y₂ : Tree (sig (k + 2))`. -/
theorem gBodiesRelD_nodeF_seedK_le_pendingK {N k : ℕ} (hkN : k < N) (x : Tree (sig (k + 1)))
    {c : C (sig (k + 1))} (hc : GExtK k c) (n : ℕ) (y₂ : Tree (sig (k + 2))) :
    gBodiesRelD N k hkN x (readScoped (zeroK (k + 1)) c (nodeF (seedK (k + 2)) .z y₂))
      (readScoped (zeroK (k + 1)) c (pendingK (k + 2) n y₂)) := by
  intro g hg _ w ds₀ c₀ r hr hc₀ u₀ hu₀
  exact evalM_evalStage_readScoped_nodeF_seedK_le_pendingK ds₀ c₀ u₀ w
    (hc ds₀ c₀ r w hr hc₀ u₀ hu₀) (hg ds₀ c₀ r w hr hc₀ u₀ hu₀) x n y₂

/-- Stage-0 enriched strength passes from `nodeF (seedK (k + 2)) .z y₂` to `pendingK (k + 2) n y₂`. -/
theorem sLiftGD_pendingK_of_nodeF {N k : ℕ} {hk : k + 1 < N} {α : O} {n : ℕ} {y₂ : Tree (sig (k + 2))}
    (h : SLiftGD N k hk 0 α (one (nodeF (seedK (k + 2)) .z y₂))) :
    SLiftGD N k hk 0 α (one (pendingK (k + 2) n y₂)) := by
  intro q v K pq hK d
  apply (gBodiesD N k hk).project (h pq hK d)
  rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
  exact ⟨_, ⟨c, hc, _, rfl, rfl⟩, gBodiesRelD_nodeF_seedK_le_pendingK (by omega) x (hK c hc) n y₂⟩

/-- **All-Level Enriched Collapse Bridge (`SLiftGD → MultiStrongD`):**
For EVERY `N ≥ 2`, `k + 1 < N`, `n : ℕ`, and `γ : O`,
`SLiftGD N k hk 0 γ (one (pendingK (k + 2) n .z))` yields
`MultiStrongD N k _ (psiD N (k + 1) γ) (pendingK (k + 1) (n + 2) .z)`. -/
theorem multiStrongD_of_sLiftGD {N k : ℕ} {hk : k + 1 < N} {n : ℕ} {γ : O}
    (h : SLiftGD N k hk 0 γ (one (pendingK (k + 2) n .z))) :
    MultiStrongD N k (by omega) (psiD N (k + 1) γ) (pendingK (k + 1) (n + 2) .z) := by
  have hK : ∀ c, one (muK (k + 1)) c → GExtK k c := by
    rintro _ rfl; exact gExtK_muK k
  have hbody : (gBodiesD N k hk).R 0 (bill 0 γ)
      (pair (readScoped (zeroK (k + 1))) (one (muK (k + 1))) (one (pendingK (k + 2) n .z))) :=
    h le_rfl hK (gBodiesD_muK hk)
  have hG : ∀ g, one (pendingK (k + 1) n) g → IncStage k g := by
    rintro _ rfl; exact incStage_pendingK k n
  have hg : (sGroundD N k hk).R 0 (bill 0 (bill 0 γ))
      (pair (fun g b => b g) (one (pendingK (k + 1) n))
        (pair (readScoped (zeroK (k + 1))) (one (muK (k + 1))) (one (pendingK (k + 2) n .z)))) :=
    hbody le_rfl hG (sBaseD_pendingK hk n)
  have hγ_le : γ ≤ bill 0 (bill 0 γ) :=
    ((right_le_opow _ one_lt_omega0).trans le_add_self).trans
      ((right_le_opow _ one_lt_omega0).trans le_add_self)
  have hg1 : (sGroundD N k hk).R 0 γ (one (pendingK (k + 1) (n + 1))) := by
    apply (sGroundD N k hk).project ((sGroundD N k hk).weaken hg le_rfl hγ_le)
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK (k + 1) n, rfl,
      readScoped (zeroK (k + 1)) (muK (k + 1)) (pendingK (k + 2) n .z),
      ⟨muK (k + 1), rfl, pendingK (k + 2) n .z, rfl, rfl⟩, rfl⟩, (sGroundD N k hk).refl x _⟩
  have hnode : MultiStrongD N k (by omega) (psiD N (k + 1) γ)
      (nodeF (pendingK (k + 1) (n + 1)) .z .z) :=
    sOrbitD_reflect hg1
  have hpsi_lt : psiD N (k + 1) γ < ΩN (k + 2) := (psiD_spec N (k + 1) γ).2.1
  rw [multiStrongD_iff_le_strMD (by omega) hpsi_lt]
  have hle1 : psiD N (k + 1) γ ≤ strMD N k (by omega) (nodeF (pendingK (k + 1) (n + 1)) .z .z) :=
    (multiStrongD_iff_le_strMD (by omega) hpsi_lt _).mp hnode
  have hle2 : strMD N k (by omega) (nodeF (pendingK (k + 1) (n + 1)) .z .z) ≤
      strMD N k (by omega) (pendingK (k + 1) (n + 2) .z) :=
    strMD_mono_stageRel (by omega) fun x => stageRel_nodeF_pendingK_le_succ k (n + 1) x .z
  exact hle1.trans hle2

/-- Abstract `Tree (sig (k + 2))` domination engine: for ANY `E₁ : Tree (sig (k + 2)) → O`
respecting `.lim`, `.ask`, and `.s`, `E₁ (nodeF (seedK (k + 2)) .z y₂) ≤ E₁ (pendingK (k + 2) n y₂)`
and `E₁ (nodeF (pendingK (k + 2) n) .z y₂) ≤ E₁ (pendingK (k + 2) (n + 1) y₂)`, AND
`E₁ ((algsK (k + 2)).i d t) < E₁ ((algsK (k + 2)).i d (.s t))`. -/
private theorem abstract_eval_domination {k : ℕ} (E₁ : Tree (sig (k + 2)) → O)
    (hE1_lim : ∀ f : ℕ → Tree (sig (k + 2)), E₁ (.lim f) = ⨆ m : ℕ, E₁ (f (m + 1)))
    (hE1_ask_ge : ∀ (i : Fin (sig (k + 2)).length) (f : (sig (k + 2)).get i → Tree (sig (k + 2)))
      (B : O), (∀ z, B ≤ E₁ (f z)) → B ≤ E₁ (.ask i f))
    (hE1_lt_s : ∀ t : Tree (sig (k + 2)), E₁ t < E₁ (.s t)) :
    (∀ d t, E₁ ((algsK (k + 2)).i d t) < E₁ ((algsK (k + 2)).i d (.s t))) ∧
    (∀ d w, E₁ (.s d) ≤ E₁ ((innerAlgK (k + 1)).i d w)) ∧
    (∀ n y₂, E₁ (nodeF (seedK (k + 2)) .z y₂) ≤ E₁ (pendingK (k + 2) n y₂)) ∧
    (∀ n y₂, E₁ (nodeF (seedK (k + 2)) .z (pendingK (k + 2) n y₂)) ≤
      E₁ (pendingK (k + 2) (n + 1) y₂)) := by
  have hnodeI : ∀ (w d : Tree (sig (k + 2))), E₁ (.s d) ≤ E₁ (nodeI d w) := by
    intro w
    induction w with
    | z => intro d; exact le_rfl
    | s w ih =>
      intro d
      have hstep : E₁ (.s d) ≤ E₁ (nodeI (nodeI d w) w) :=
        (ih d).trans ((hE1_lt_s (nodeI d w)).le.trans (ih (nodeI d w)))
      have hdy : dy (fun e => nodeI e w) d 1 = nodeI (nodeI d w) w := rfl
      rw [nodeI, hE1_lim]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup (fun j => E₁ (dy (fun e => nodeI e w) d (j + 1))) 0)
    | lim f ih =>
      intro d
      rw [nodeI, hE1_lim]
      exact (ih 1 d).trans (Ordinal.le_iSup (fun j => E₁ (nodeI d (f (j + 1)))) 0)
    | ask i f ih =>
      intro d
      rw [nodeI]
      exact hE1_ask_ge i _ _ (fun z => ih z d)
  have hfoldI : ∀ (i : Fin (sig (k + 2)).length)
      (H : (sig (k + 2)).get i → Tree (sig (k + 2)) → Tree (sig (k + 2))),
      (∀ z d, E₁ (.s d) ≤ E₁ (H z d)) →
      ∀ (w d : Tree (sig (k + 2))), E₁ (.s d) ≤ E₁ (foldReqI i H d w) := by
    intro i H hH w
    induction w with
    | z =>
      intro d
      rw [foldReqI]
      exact hE1_ask_ge i _ _ (fun z => hH z d)
    | s w ih =>
      intro d
      have hstep : E₁ (.s d) ≤ E₁ (foldReqI i H (foldReqI i H d w) w) :=
        (ih d).trans ((hE1_lt_s _).le.trans (ih _))
      have hdy : dy (fun e => foldReqI i H e w) d 1 = foldReqI i H (foldReqI i H d w) w := rfl
      rw [foldReqI, hE1_lim]
      exact hstep.trans (hdy ▸ Ordinal.le_iSup
        (fun j => E₁ (dy (fun e => foldReqI i H e w) d (j + 1))) 0)
    | lim f ih =>
      intro d
      rw [foldReqI, hE1_lim]
      exact (ih 1 d).trans (Ordinal.le_iSup (fun j => E₁ (foldReqI i H d (f (j + 1)))) 0)
    | ask j f ih =>
      intro d
      rw [foldReqI]
      exact hE1_ask_ge j _ _ (fun z => ih z d)
  have hreadyI : ∀ {G : Config (sig (k + 2))} (R : Ready G) (r : Fin (sig (k + 2)).length)
      (d w : Tree (sig (k + 2))), E₁ (.s d) ≤ E₁ ((R.alg r).i d w) := by
    intro G R r
    induction hrv : r.val using Nat.strong_induction_on generalizing r with
    | h m ihm =>
      intro d w
      rw [Ready.alg]; simp only [reqAlgs]
      refine hfoldI r _ (fun z d' => ?_) w d
      split
      · exact hnodeI (R.liftReply r z) d'
      · rename_i j hj
        exact ihm j (hrv ▸ R.wellTyped r j hj) ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl d' (R.liftReply r z)
  have halgsI_ge : ∀ d w, E₁ (.s d) ≤ E₁ ((algsK (k + 2)).i d w) := by
    intro d w
    unfold algsK boundedAlgs
    split
    · exact hnodeI w d
    · exact hreadyI (canonEnv (k + 2)).R _ d w
  have hreadyI_succ : ∀ {G : Config (sig (k + 2))} (R : Ready G) (r : Fin (sig (k + 2)).length)
      (d t : Tree (sig (k + 2))), E₁ ((R.alg r).i d t) < E₁ ((R.alg r).i d (.s t)) := by
    intro G R r d t
    have h1 : E₁ ((R.alg r).i d t) < E₁ ((R.alg r).i ((R.alg r).i d t) t) :=
      (hE1_lt_s _).trans_le (hreadyI R r _ t)
    have hdy : dy (fun e => (R.alg r).i e t) d 1 = (R.alg r).i ((R.alg r).i d t) t := rfl
    have hrew : (R.alg r).i d (.s t) = .lim (dy (fun e => (R.alg r).i e t) d) := by
      rw [Ready.alg]; simp only [reqAlgs, foldReqI]
    rw [hrew, hE1_lim]
    exact h1.trans_le (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy (fun e => (R.alg r).i e t) d (m + 1))) 0)
  have halgsI_succ : ∀ d t, E₁ ((algsK (k + 2)).i d t) < E₁ ((algsK (k + 2)).i d (.s t)) := by
    intro d t
    unfold algsK boundedAlgs
    split
    · have h1 : E₁ (nodeI d t) < E₁ (nodeI (nodeI d t) t) :=
        (hE1_lt_s (nodeI d t)).trans_le (hnodeI t (nodeI d t))
      have hdy : dy (fun e => nodeI e t) d 1 = nodeI (nodeI d t) t := rfl
      change E₁ (nodeI d t) < E₁ (.lim (dy (fun e => nodeI e t) d))
      rw [hE1_lim]
      exact h1.trans_le (hdy ▸ Ordinal.le_iSup (fun j => E₁ (dy (fun e => nodeI e t) d (j + 1))) 0)
    · exact hreadyI_succ (canonEnv (k + 2)).R _ d t
  have hseed_gt : ∀ t : Tree (sig (k + 2)), E₁ t < E₁ (seedK (k + 2) t) := fun t =>
    (hE1_lt_s t).trans_le (halgsI_ge t t)
  have hgt_nodeF : ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
      ∀ v, E₁ (g' v) < E₁ (nodeF g' .z v) := fun {g'} hg' v => by
    have hdy : dy g' v 1 = g' (g' v) := rfl
    rw [nodeF, hE1_lim]
    exact (hg' (g' v)).trans_le (hdy ▸ Ordinal.le_iSup (fun j => E₁ (dy g' v (j + 1))) 0)
  have hnodeF_le_algsF : ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
      ∀ (t y : Tree (sig (k + 2))), E₁ (nodeF g' .z y) ≤ E₁ ((algsK (k + 2)).f g' t y) := by
    have hnodeF_gen : ∀ (t : Tree (sig (k + 2))) {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (nodeF g' t v) := by
      intro t
      induction t with
      | z => intro _ _ _; exact le_rfl
      | s t ih =>
        intro g' hg' v
        have hg1 : ∀ w, E₁ w < E₁ (nodeF g' t w) :=
          fun w => (hg' w).trans ((hgt_nodeF hg' w).trans_le (ih hg' w))
        have hstep : E₁ (nodeF g' .z v) ≤ E₁ (nodeF (nodeF g' t) t v) :=
          (ih hg' v).trans ((hgt_nodeF hg1 v).le.trans (ih hg1 v))
        have hdy : dy (fun e => nodeF e t) g' 1 = nodeF (nodeF g' t) t := rfl
        conv_rhs => rw [nodeF, hE1_lim]
        exact hstep.trans (hdy ▸ Ordinal.le_iSup
          (fun j => E₁ (dy (fun e => nodeF e t) g' (j + 1) v)) 0)
      | lim f ih =>
        intro g' hg' v
        conv_rhs => rw [nodeF, hE1_lim]
        exact (ih 1 hg' v).trans (Ordinal.le_iSup (fun j => E₁ (nodeF g' (f (j + 1)) v)) 0)
      | ask i f ih =>
        intro g' hg' v
        conv_rhs => rw [nodeF]
        exact hE1_ask_ge i _ _ (fun z => ih z hg' v)
    have hfoldF : ∀ (i : Fin (sig (k + 2)).length)
        (H : (sig (k + 2)).get i → U (sig (k + 2)) → U (sig (k + 2))),
        (∀ z {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
          ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (H z g' v)) →
        ∀ (t : Tree (sig (k + 2))) {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (foldReqF i H g' t v) := by
      intro i H hH t
      induction t with
      | z =>
        intro g' hg' v
        rw [foldReqF]
        exact hE1_ask_ge i _ _ (fun z => hH z hg' v)
      | s t ih =>
        intro g' hg' v
        have hg1 : ∀ w, E₁ w < E₁ (foldReqF i H g' t w) :=
          fun w => (hg' w).trans ((hgt_nodeF hg' w).trans_le (ih hg' w))
        have hstep : E₁ (nodeF g' .z v) ≤ E₁ (foldReqF i H (foldReqF i H g' t) t v) :=
          (ih hg' v).trans ((hgt_nodeF hg1 v).le.trans (ih hg1 v))
        have hdy : dy (fun e => foldReqF i H e t) g' 1 = foldReqF i H (foldReqF i H g' t) t := rfl
        conv_rhs => rw [foldReqF, hE1_lim]
        exact hstep.trans (hdy ▸ Ordinal.le_iSup
          (fun j => E₁ (dy (fun e => foldReqF i H e t) g' (j + 1) v)) 0)
      | lim f ih =>
        intro g' hg' v
        conv_rhs => rw [foldReqF, hE1_lim]
        exact (ih 1 hg' v).trans (Ordinal.le_iSup (fun j => E₁ (foldReqF i H g' (f (j + 1)) v)) 0)
      | ask j f ih =>
        intro g' hg' v
        conv_rhs => rw [foldReqF]
        exact hE1_ask_ge j _ _ (fun z => ih z hg' v)
    have hreadyF : ∀ {G : Config (sig (k + 2))} (R : Ready G) (r : Fin (sig (k + 2)).length)
        (t : Tree (sig (k + 2))) {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (nodeF g' .z v) ≤ E₁ ((R.alg r).f g' t v) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t g' hg' v
        rw [Ready.alg]; simp only [reqAlgs]
        refine hfoldF r _ (fun z {g''} hg'' v' => ?_) t hg' v
        split
        · exact hnodeF_gen (R.liftReply r z) hg'' v'
        · rename_i j hj
          exact ihm j (hrv ▸ R.wellTyped r j hj) ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl
            (R.liftReply r z) hg'' v'
    intro g' hg' t y
    unfold algsK boundedAlgs
    split
    · exact hnodeF_gen t hg' y
    · exact hreadyF (canonEnv (k + 2)).R _ t hg' y
  have hmu_gt : ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
      ∀ v, E₁ (g' v) < E₁ (muK (k + 2) g' v) := fun {g'} hg' v =>
    (hgt_nodeF hg' v).trans_le (hnodeF_le_algsF hg' v v)
  have hread_ge : ∀ (T : Tree (sig (k + 3))) {c₂ : C (sig (k + 2))},
      (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
      ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
      ∀ v, E₁ (c₂ g' v) < E₁ (readScoped (zeroK (k + 2)) c₂ T g' v) := by
    have hnodeB_gt : ∀ (t : Tree (sig (k + 2))) {c₂ : C (sig (k + 2))},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
        ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (c₂ g' v) < E₁ (nodeB c₂ t g' v) := by
      intro t
      induction t with
      | z =>
        intro c₂ hc₂ g' hg' v
        have hcg : ∀ w, E₁ w < E₁ (c₂ g' w) := fun w => (hg' w).trans (hc₂ g' hg' w)
        have hdy : dy c₂ g' 1 = c₂ (c₂ g') := rfl
        rw [nodeB, hE1_lim]
        exact (hc₂ (c₂ g') hcg v).trans_le (hdy ▸ Ordinal.le_iSup (fun j => E₁ (dy c₂ g' (j + 1) v)) 0)
      | s t ih =>
        intro c₂ hc₂ g' hg' v
        have hc1 : ∀ g'', (∀ w, E₁ w < E₁ (g'' w)) → ∀ w, E₁ (g'' w) < E₁ (nodeB c₂ t g'' w) :=
          fun g'' hg'' w => (hc₂ g'' hg'' w).trans (ih hc₂ hg'' w)
        have hstep : E₁ (c₂ g' v) < E₁ (nodeB (nodeB c₂ t) t g' v) :=
          (ih hc₂ hg' v).trans (ih hc1 hg' v)
        have hdy : dy (fun e => nodeB e t) c₂ 1 = nodeB (nodeB c₂ t) t := rfl
        rw [nodeB, hE1_lim]
        exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
          (fun j => E₁ (dy (fun e => nodeB e t) c₂ (j + 1) g' v)) 0)
      | lim f ih =>
        intro c₂ hc₂ g' hg' v
        rw [nodeB, hE1_lim]
        exact (ih 1 hc₂ hg' v).trans_le (Ordinal.le_iSup (fun j => E₁ (nodeB c₂ (f (j + 1)) g' v)) 0)
      | ask i f ih =>
        intro c₂ hc₂ g' hg' v
        rw [nodeB]
        exact (lt_add_one _).trans_le (hE1_ask_ge i _ _ (fun z => Order.add_one_le_of_lt (ih z hc₂ hg' v)))
    have hfoldB : ∀ (i : Fin (sig (k + 2)).length)
        (H : (sig (k + 2)).get i → C (sig (k + 2)) → C (sig (k + 2))),
        (∀ z {c₂ : C (sig (k + 2))},
          (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
          ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
          ∀ v, E₁ (c₂ g' v) < E₁ (H z c₂ g' v)) →
        ∀ (t : Tree (sig (k + 2))) {c₂ : C (sig (k + 2))},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
        ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (c₂ g' v) < E₁ (foldReqB i H c₂ t g' v) := by
      intro i H hH t
      induction t with
      | z =>
        intro c₂ hc₂ g' hg' v
        rw [foldReqB]
        exact (lt_add_one _).trans_le (hE1_ask_ge i _ _ (fun z => Order.add_one_le_of_lt (hH z hc₂ hg' v)))
      | s t ih =>
        intro c₂ hc₂ g' hg' v
        have hc1 : ∀ g'', (∀ w, E₁ w < E₁ (g'' w)) → ∀ w, E₁ (g'' w) < E₁ (foldReqB i H c₂ t g'' w) :=
          fun g'' hg'' w => (hc₂ g'' hg'' w).trans (ih hc₂ hg'' w)
        have hstep : E₁ (c₂ g' v) < E₁ (foldReqB i H (foldReqB i H c₂ t) t g' v) :=
          (ih hc₂ hg' v).trans (ih hc1 hg' v)
        have hdy : dy (fun e => foldReqB i H e t) c₂ 1 = foldReqB i H (foldReqB i H c₂ t) t := rfl
        rw [foldReqB, hE1_lim]
        exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
          (fun j => E₁ (dy (fun e => foldReqB i H e t) c₂ (j + 1) g' v)) 0)
      | lim f ih =>
        intro c₂ hc₂ g' hg' v
        rw [foldReqB, hE1_lim]
        exact (ih 1 hc₂ hg' v).trans_le (Ordinal.le_iSup (fun j => E₁ (foldReqB i H c₂ (f (j + 1)) g' v)) 0)
      | ask j f ih =>
        intro c₂ hc₂ g' hg' v
        rw [foldReqB]
        exact (lt_add_one _).trans_le (hE1_ask_ge j _ _ (fun z => Order.add_one_le_of_lt (ih z hc₂ hg' v)))
    have hreadyB : ∀ {G : Config (sig (k + 2))} (R : Ready G) (r : Fin (sig (k + 2)).length)
        (t : Tree (sig (k + 2))) {c₂ : C (sig (k + 2))},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
        ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (c₂ g' v) < E₁ ((R.alg r).b c₂ t g' v) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t c₂ hc₂ g' hg' v
        rw [Ready.alg]; simp only [reqAlgs]
        refine hfoldB r _ (fun z {c₂'} hc₂' {g''} hg'' v' => ?_) t hc₂ hg' v
        split
        · exact hnodeB_gt (R.liftReply r z) hc₂' hg'' v'
        · rename_i j hj
          exact ihm j (hrv ▸ R.wellTyped r j hj) ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl
            (R.liftReply r z) hc₂' hg'' v'
    have hzero_gt : ∀ {c₂ : C (sig (k + 2))},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
        ∀ {g' : U (sig (k + 2))}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (c₂ g' v) < E₁ (zeroK (k + 2) c₂ g' v) := by
      intro c₂ hc₂ g' hg' v
      change E₁ (c₂ g' v) < E₁ ((algsK (k + 2)).b c₂ v g' v)
      unfold algsK boundedAlgs
      split
      · exact hnodeB_gt v hc₂ hg' v
      · exact hreadyB (canonEnv (k + 2)).R _ v hc₂ hg' v
    intro T
    induction T with
    | z =>
      intro c₂ hc₂ g' hg' v
      exact hzero_gt hc₂ hg' v
    | s T ih =>
      intro c₂ hc₂ g' hg' v
      have hc1 : ∀ g'', (∀ w, E₁ w < E₁ (g'' w)) →
          ∀ w, E₁ (g'' w) < E₁ (readScoped (zeroK (k + 2)) c₂ T g'' w) :=
        fun g'' hg'' w => (hc₂ g'' hg'' w).trans (ih hc₂ hg'' w)
      have hstep : E₁ (c₂ g' v) <
          E₁ (readScoped (zeroK (k + 2)) (readScoped (zeroK (k + 2)) c₂ T) T g' v) :=
        (ih hc₂ hg' v).trans (ih hc1 hg' v)
      have hdy : dy (fun d => readScoped (zeroK (k + 2)) d T) c₂ 1 =
          readScoped (zeroK (k + 2)) (readScoped (zeroK (k + 2)) c₂ T) T := rfl
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [hE1_lim]
      exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
        (fun j => E₁ (dy (fun d => readScoped (zeroK (k + 2)) d T) c₂ (j + 1) g' v)) 0)
    | lim f ih =>
      intro c₂ hc₂ g' hg' v
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [hE1_lim]
      exact (ih 1 hc₂ hg' v).trans_le
        (Ordinal.le_iSup (fun j => E₁ (readScoped (zeroK (k + 2)) c₂ (f (j + 1)) g' v)) 0)
    | ask i f ih =>
      intro c₂ hc₂ g' hg' v
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      by_cases hi : i.val < (sig (k + 2)).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig (k + 2)).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [ownerEnv_oldSlot]; dsimp only
        exact (lt_add_one _).trans_le (hE1_ask_ge j _ _ (fun z => Order.add_one_le_of_lt (ih _ hc₂ hg' v)))
      · have heq : i = newSlot (sig (k + 2)) := eq_newSlot_of_not_old i hi
        subst heq
        rw [ownerEnv_newSlot]; dsimp only
        exact ih _ hc₂ hg' v
  have hpend_inc : ∀ m : ℕ, ∀ v, E₁ v < E₁ (pendingK (k + 2) m v) := by
    intro m
    induction m with
    | zero =>
      intro v
      exact (hseed_gt v).trans ((hmu_gt hseed_gt v).trans
        (hread_ge _ (fun _ hg => hmu_gt hg) hseed_gt v))
    | succ m ih =>
      intro v
      rw [pendingK_succ]
      exact (ih v).trans ((hmu_gt ih v).trans (hread_ge _ (fun _ hg => hmu_gt hg) ih v))
  have hpend_ge : ∀ m : ℕ, ∀ v, E₁ (nodeF (seedK (k + 2)) .z v) ≤ E₁ (pendingK (k + 2) m v) := by
    intro m
    induction m with
    | zero =>
      intro v
      exact (hnodeF_le_algsF hseed_gt v v).trans
        (hread_ge _ (fun _ hg => hmu_gt hg) hseed_gt v).le
    | succ m ih =>
      intro v
      rw [pendingK_succ]
      exact (ih v).trans ((hmu_gt (hpend_inc m) v).trans
        (hread_ge _ (fun _ hg => hmu_gt hg) (hpend_inc m) v)).le
  have hpend_succ_ge : ∀ m : ℕ, ∀ v,
      E₁ (nodeF (seedK (k + 2)) .z (pendingK (k + 2) m v)) ≤ E₁ (pendingK (k + 2) (m + 1) v) := by
    intro m v
    -- `dy (seedK (k + 2)) (pendingK (k + 2) m v) (j + 1) ≤ pendingK (k + 2) (m + 1) v`?
    -- Better: `nodeF (seedK (k + 2)) .z (pendingK (k + 2) m v) ≤ nodeF (pendingK (k + 2) m) .z v`
    --Wait: `seedK (k + 2)` iterated on `pendingK (k + 2) m v` is bounded by `nodeF (pendingK (k + 2) m) .z v`?
    -- Actually `hpend_ge m (pendingK (k + 2) m v)` gives `E₁ (nodeF (seedK (k + 2)) .z (pendingK (k + 2) m v)) ≤ E₁ (pendingK (k + 2) m (pendingK (k + 2) m v))`!
    -- And `pendingK (k + 2) m (pendingK (k + 2) m v) = dy (pendingK (k + 2) m) v 1 ≤ nodeF (pendingK (k + 2) m) .z v ≤ pendingK (k + 2) (m + 1) v`!
    have h1 : E₁ (nodeF (seedK (k + 2)) .z (pendingK (k + 2) m v)) ≤
        E₁ (pendingK (k + 2) m (pendingK (k + 2) m v)) :=
      hpend_ge m (pendingK (k + 2) m v)
    have hdy : dy (pendingK (k + 2) m) v 1 = pendingK (k + 2) m (pendingK (k + 2) m v) := rfl
    have h2 : E₁ (pendingK (k + 2) m (pendingK (k + 2) m v)) ≤
        E₁ (nodeF (pendingK (k + 2) m) .z v) := by
      rw [nodeF, hE1_lim]
      exact hdy ▸ Ordinal.le_iSup (fun j => E₁ (dy (pendingK (k + 2) m) v (j + 1))) 0
    have h3 : E₁ (nodeF (pendingK (k + 2) m) .z v) ≤ E₁ (pendingK (k + 2) (m + 1) v) := by
      rw [pendingK_succ]
      exact (hnodeF_le_algsF (hpend_inc m) v v).trans
        (hread_ge _ (fun _ hg => hmu_gt hg) (hpend_inc m) v).le
    exact (h1.trans h2).trans h3
  have hinner_ge : ∀ d w, E₁ (.s d) ≤ E₁ ((innerAlgK (k + 1)).i d w) := by
    intro d w
    unfold innerAlgK boundedAlgs
    split
    · exact hnodeI w d
    · exact hreadyI (canonEnv (k + 2)).R _ d w
  exact ⟨halgsI_succ, hinner_ge, hpend_ge, hpend_succ_ge⟩

private theorem evalFold_lim_ask_s {k : ℕ} (x : Tree (sig (k + 1)))
    (ds : List (Tree (sig (k + 2)))) (c₁ : C (sig (k + 1))) (hc₁ : GExtK k c₁)
    (g₁ : U (sig (k + 1))) (hg₁ : IncStage k g₁)
    (w : Tree (sig k)) (ds₀ : List (Tree (sig (k + 1)))) (c₀ : C (sig k)) (r : O)
    (hr : r ≤ evalM k w) (hc₀ : ExtC k r c₀) (u₀ : U (sig k)) (hu₀ : IncK k r u₀) :
    let E : Tree (sig (k + 2)) → O := fun T =>
      evalM k (evalStage k ds₀ c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (evalFold (k + 1) ds T) g₁ x) w)
    (∀ f, E (.lim f) = ⨆ j : ℕ, E (f (j + 1))) ∧
    (∀ i f B, (∀ z, B ≤ E (f z)) → B ≤ E (.ask i f)) ∧
    (∀ t, E t < E (.s t)) := by
  have hbase_ask : ∀ (i : Fin (sig (k + 2)).length) (f : (sig (k + 2)).get i → Tree (sig (k + 2)))
      (B : O), (∀ z, B ≤ evalM k (evalStage k ds₀ c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (f z) g₁ x) w)) →
      B ≤ evalM k (evalStage k ds₀ c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (.ask i f) g₁ x) w) := by
    intro i f B hB
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    by_cases hi : i.val < (sig (k + 1)).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig (k + 1)).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [ownerEnv_oldSlot]; dsimp only
      by_cases hj : j.val < (sig k).length
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin (sig k).length, j = oldSlot j' := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        cases k with
        | zero => exact absurd j'.isLt (by simp [sig])
        | succ k' =>
          rw [evalM_ask_tree]
          have h0 : (0 : O) < ΩN (j'.val + 1) := omegaN_pos (j'.val + 1)
          haveI : Nonempty {t : Tree (sig j'.val) // (0 : O) ≤ evalM j'.val t} :=
            nonempty_above_evalM j'.val 0 h0
          exact (le_ciInf fun t => hB _).trans (Ordinal.le_iSup
            (fun α : Set.Iio (ΩN (j'.val + 1)) =>
              ⨅ t : {t : Tree (sig j'.val) // α.val ≤ evalM j'.val t},
                evalM (k' + 1) (evalStage (k' + 1) ds₀ c₀ u₀
                  (readScoped (zeroK (k' + 2)) c₁
                    (f (cast (oldSlot_get (oldSlot j')).symm (cast (oldSlot_get j').symm (treeToSlot j' t.val)))) g₁ x) w))
            ⟨0, h0⟩)
      · have heq : j = newSlot (sig k) := eq_newSlot_of_not_old j hj
        subst heq
        rw [evalStage_ask_new]
        exact hB _
    · have heq : i = newSlot (sig (k + 1)) := eq_newSlot_of_not_old i hi
      subst heq
      rw [ownerEnv_newSlot]; dsimp only
      exact hB _
  have hlim_all : ∀ (ds' : List (Tree (sig (k + 2)))) (f : ℕ → Tree (sig (k + 2))),
      evalM k (evalStage k ds₀ c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (evalFold (k + 1) ds' (.lim f)) g₁ x) w) =
        ⨆ j : ℕ, evalM k (evalStage k ds₀ c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (evalFold (k + 1) ds' (f (j + 1))) g₁ x) w) := by
    intro ds' f
    rw [evalFold_lim]
    change evalM k (evalStage k ds₀ c₀ u₀
        (.lim fun j => readScoped (zeroK (k + 1)) c₁ (evalFold (k + 1) ds' (f j)) g₁ x) w) = _
    rw [evalStage_lim, evalM_lim_tree]
  have hask_all : ∀ (ds' : List (Tree (sig (k + 2)))) (i : Fin (sig (k + 2)).length)
      (f : (sig (k + 2)).get i → Tree (sig (k + 2))) (B : O),
      (∀ z, B ≤ evalM k (evalStage k ds₀ c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (evalFold (k + 1) ds' (f z)) g₁ x) w)) →
      B ≤ evalM k (evalStage k ds₀ c₀ u₀ (readScoped (zeroK (k + 1)) c₁ (evalFold (k + 1) ds' (.ask i f)) g₁ x) w) := by
    intro ds' i f B hB
    rw [evalFold_ask]
    exact hbase_ask i (fun z => evalFold (k + 1) ds' (f z)) B hB
  refine ⟨hlim_all ds, hask_all ds, ?_⟩
  induction ds with
  | nil =>
    intro t
    dsimp only [evalFold]
    have hc₁' := hc₁ ds₀ c₀ r w hr hc₀ u₀ hu₀
    have hg₁' := hg₁ ds₀ c₀ r w hr hc₀ u₀ hu₀
    have hc₁'' : ∀ g, (∀ v, evalM k (evalStage k ds₀ c₀ u₀ v w) < evalM k (evalStage k ds₀ c₀ u₀ (g v) w)) →
        ∀ v, evalM k (evalStage k ds₀ c₀ u₀ (g v) w) <
          evalM k (evalStage k ds₀ c₀ u₀ (readScoped (zeroK (k + 1)) c₁ t g v) w) :=
      fun g hg v => (hc₁' g hg v).trans
        ((lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds₀ c₀ u₀ w t hc₁' hg v))
    have hstep := (lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds₀ c₀ u₀ w t hc₁'' hg₁' x)
    have hdy : dy (fun d => readScoped (zeroK (k + 1)) d t) c₁ 1 =
        readScoped (zeroK (k + 1)) (readScoped (zeroK (k + 1)) c₁ t) t := rfl
    change _ < evalM k (evalStage k ds₀ c₀ u₀
        (.lim fun j => dy (fun d => readScoped (zeroK (k + 1)) d t) c₁ j g₁ x) w)
    rw [evalStage_lim, evalM_lim_tree]
    exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
      (fun j => evalM k (evalStage k ds₀ c₀ u₀
        (dy (fun d => readScoped (zeroK (k + 1)) d t) c₁ (j + 1) g₁ x) w)) 0)
  | cons d ds ih =>
    intro t
    exact (abstract_eval_domination _ (hlim_all ds) (hask_all ds) ih).1 d t

/-- **All-Stage `sStageRelD` Domination of `nodeF (seedK (k + 2)) .z` by `pendingK (k + 2) n`**
and of `nodeF (seedK (k + 2)) .z (pendingK (k + 2) n y₂)` by `pendingK (k + 2) (n + 1) y₂`,
valid at EVERY stage `m` (arbitrary `ds`) and EVERY `N ≥ 2`, `k + 1 < N`, `n : ℕ`. -/
theorem sStageRelD_nodeF_seedK_le_pendingK {N k : ℕ} (hkN : k < N) (x : Tree (sig (k + 1)))
    (n : ℕ) (y₂ : Tree (sig (k + 2))) :
    sStageRelD N k hkN x (nodeF (seedK (k + 2)) .z y₂) (pendingK (k + 2) n y₂) ∧
    sStageRelD N k hkN x (nodeF (seedK (k + 2)) .z (pendingK (k + 2) n y₂))
      (pendingK (k + 2) (n + 1) y₂) := by
  refine ⟨?_, ?_⟩
  · intro ds c₁ hc₁ g₁ hg₁ _ w ds₀ c₀ r hr hc₀ u₀ hu₀
    obtain ⟨hlim, hask, hs⟩ := evalFold_lim_ask_s x ds c₁ hc₁ g₁ hg₁ w ds₀ c₀ r hr hc₀ u₀ hu₀
    exact (abstract_eval_domination _ hlim hask hs).2.2.1 n y₂
  · intro ds c₁ hc₁ g₁ hg₁ _ w ds₀ c₀ r hr hc₀ u₀ hu₀
    obtain ⟨hlim, hask, hs⟩ := evalFold_lim_ask_s x ds c₁ hc₁ g₁ hg₁ w ds₀ c₀ r hr hc₀ u₀ hu₀
    exact (abstract_eval_domination _ hlim hask hs).2.2.2 n y₂

/-- All-stage `sStageRelD` domination of `.s a` by `(innerAlgK (k + 1)).i a w₂`. -/
theorem sStageRelD_succ_le_innerAlgK_i {N k : ℕ} (hkN : k < N) (x : Tree (sig (k + 1)))
    (a w₂ : Tree (sig (k + 2))) :
    sStageRelD N k hkN x (.s a) ((innerAlgK (k + 1)).i a w₂) := by
  intro ds c₁ hc₁ g₁ hg₁ _ w ds₀ c₀ r hr hc₀ u₀ hu₀
  obtain ⟨hlim, hask, hs⟩ := evalFold_lim_ask_s x ds c₁ hc₁ g₁ hg₁ w ds₀ c₀ r hr hc₀ u₀ hu₀
  exact (abstract_eval_domination _ hlim hask hs).2.1 a w₂

/-- `SStartD N k hk` yields `SMultiD N k hk (ε_ (ΩN (k + 2) + 1)) (pendingK (k + 2) n .z)`
for every `n : ℕ`. -/
theorem sMultiD_pendingK_eps {N k : ℕ} {hk : k + 1 < N} (h : SStartD N k hk) (n : ℕ) :
    SMultiD N k hk (ε_ (ΩN (k + 2) + 1)) (pendingK (k + 2) n .z) := by
  have h1 : SMultiD N k hk (ε_ (ΩN (k + 2) + 1)) (nodeF (seedK (k + 2)) .z .z) := by
    rw [epsilon_omegaN_succ_add_one (k + 1)]
    exact sMultiD_tower h
  intro m
  apply (stTD N k hk m).project (h1 m)
  rintro x _ _ rfl
  refine ⟨_, rfl, ?_⟩
  rw [stTD_r]
  exact (sStageRelD_nodeF_seedK_le_pendingK (by omega) x n .z).1

/-- `SStartD N k hk` yields `SMultiD N k hk (nfp (ω ^ ·) (ε_ (ΩN (k + 2) + 1) + 1)) (pendingK (k + 2) 1 .z)`. -/
theorem sMultiD_pendingK_nextEps {N k : ℕ} {hk : k + 1 < N} (h : SStartD N k hk) :
    SMultiD N k hk (Ordinal.nfp (fun x : O => ω ^ x) (ε_ (ΩN (k + 2) + 1) + 1))
      (pendingK (k + 2) 1 .z) := by
  have h1 := sMultiD_tower (sMultiD_pendingK_eps h 0)
  intro m
  apply (stTD N k hk m).project (h1 m)
  rintro x _ _ rfl
  refine ⟨_, rfl, ?_⟩
  rw [stTD_r]
  exact (sStageRelD_nodeF_seedK_le_pendingK (by omega) x 0 .z).2

/-- **Top-Level Enriched Multiple from `SStartD`:**
For EVERY `M : ℕ` (so `N = M + 2 ≥ 2`) and `m : ℕ`,
`SStartD (M + 2) M _ → SMultiD (M + 2) M _ (capN (M + 2) * m) (pendingK (M + 2) 1 .z)`. -/
theorem sMultiD_top_capN_mul {M : ℕ} (h : SStartD (M + 2) M (by omega)) (m : ℕ) :
    SMultiD (M + 2) M (by omega) (capN (M + 2) * (m : O)) (pendingK (M + 2) 1 .z) := by
  have htop := sMultiD_pendingK_nextEps h
  have hcap : ε_ (ΩN (M + 2) + 1) = capN (M + 2) := by simp [capN, baseN]
  rw [hcap] at htop
  have hle : capN (M + 2) * (m : O) ≤ Ordinal.nfp (fun x : O => ω ^ x) (capN (M + 2) + 1) :=
    (capN_mul_nat_lt_nfp (M + 2) m).le
  intro r
  exact (stTD (M + 2) M (by omega) r).weaken (htop r) le_rfl hle

/-- **Top-Step Enriched Collapse Theorem (ALL `N = M + 2 ≥ 2`):**
`SStartD (M + 2) M _` closes the top enriched collapse step `M + 1 → M` at full `capN (M + 2) * (M + 3)`
strength: `MultiStrongD (M + 2) M _ (psiD (M + 2) (M + 1) (capN (M + 2) * (M + 3))) (pendingK (M + 1) 3 .z)`. -/
theorem top_step_of_sStartD {M : ℕ} (h : SStartD (M + 2) M (by omega)) :
    MultiStrongD (M + 2) M (by omega)
      (psiD (M + 2) (M + 1) (capN (M + 2) * ((M + 3 : ℕ) : O))) (pendingK (M + 1) 3 .z) :=
  multiStrongD_of_sLiftGD (sLiftGD_of_sMultiD (sMultiD_top_capN_mul h (M + 3)))

/-- **Level-2 Enriched Specialization (`M = 0`, `N = 2`):**
`SStartD 2 0 _` directly closes `TopBridgeD 2 3` and `L 2 < H 5`. -/
theorem level_two_of_sStartD (h : SStartD 2 0 (by omega)) :
    TopBridgeD 2 3 (by omega) ∧ L 2 < H 5 := by
  have htop : TopBridgeD 2 3 (by omega) := by
    unfold TopBridgeD
    have hnest : nestD 2 1 (capN 2 * ((3 : ℕ) : O)) = psiD 2 1 (capN 2 * ((3 : ℕ) : O)) := by
      rw [nestD_of_lt (by omega : 1 < 2), nestD_of_ge (le_refl 2)]
    rw [hnest]
    exact top_step_of_sStartD (M := 0) h
  exact ⟨htop, topBridgeD_level (by omega) htop⟩

end EnrichedSTowerAndBridge

/-! ### Section 4: All-Level `SStartD` Reduction to `SNodesBD` / `SNodesTD`, Band Elimination
Below `psiD N (k + 1) 0`, and Full `Down` Reduction via `STransferD` -/

section NodesBandEliminationAndDown

/-- Level-`(k + 1)` trees of enriched level-`k` strength at least `i`. -/
def aboveSD (N k : ℕ) (hkN : k < N) (i : O) : Fam (Tree (sig (k + 1))) :=
  fun y => i ≤ sValD N k hkN y

/-- Measured enriched body iteration law at `(N, k, i)`. -/
def SNodesBD (N k : ℕ) (hk : k + 1 < N) (i : O) : Prop :=
  ∀ ⦃p t : O⦄ ⦃K : Fam (C (sig (k + 1)))⦄, (∀ c, K c → GExtK k c) → (gBodiesD N k hk).R p t K →
    (gBodiesD N k hk).R p (t + ω ^ i)
      (pair (algsK (k + 1)).b K (aboveSD N k (by omega) i))

/-- Measured enriched stage-`m` iteration law at `(N, k, m, i)`. -/
def SNodesTD (N k : ℕ) (hk : k + 1 < N) (m : ℕ) (i : O) : Prop :=
  ∀ ⦃p t : O⦄ ⦃P : Fam (Tree (sig (k + 2)))⦄, (stTD N k hk m).R p t P →
    (stTD N k hk m).R p (t + ω ^ i)
      (pair (fun a (y : Tree (sig (k + 1))) => (innerAlgK (k + 1)).i a (weaken y)) P
        (aboveSD N k (by omega) i))

/-- At floors `≥ ΩN (k + 2)`, `sGroundD`, `gBodiesD`, and `stTD` hold vacuously. -/
theorem sGroundD_R_large {N k : ℕ} {hk : k + 1 < N} {q t : O} {F : Fam (U (sig (k + 1)))}
    (hq : ΩN (k + 2) ≤ q) (hF : ∀ g, F g → IncStage k g) : (sGroundD N k hk).R q t F :=
  ⟨fun _ hg => incStageAtD_of_incStage (hF _ hg),
    fun _ _ _ hx hlt => absurd (hx.trans_lt hlt) (not_lt.mpr hq),
    fun _ pa ha => absurd (pa.trans ha) (not_lt.mpr hq)⟩

theorem gBodiesD_R_large {N k : ℕ} {hk : k + 1 < N} {q t : O} {P : Fam (C (sig (k + 1)))}
    (hq : ΩN (k + 2) ≤ q) (hP : ∀ c, P c → GExtK k c) : (gBodiesD N k hk).R q t P := by
  intro q' v G hq' hG _
  apply sGroundD_R_large (hq.trans hq')
  rintro _ ⟨g, hg, c, hc, rfl⟩
  exact incStage_of_gExtK (hP c hc) (hG g hg)

theorem stTD_R_large {N k : ℕ} (hk : k + 1 < N) :
    ∀ (m : ℕ) {q t : O} {P : Fam (Tree (sig (k + 2)))}, ΩN (k + 2) ≤ q → (stTD N k hk m).R q t P
  | 0, _, _, _, hq => by
    intro q' v K hq' hK _
    apply gBodiesD_R_large (hq.trans hq')
    rintro _ ⟨c, hc, T, _, rfl⟩
    exact gExtK_readScoped (hK c hc) T
  | m + 1, _, _, _, hq => by
    intro q' v G hq' _
    exact stTD_R_large hk m (hq.trans hq')

/-- Floor collapse on `[0, ΩN (k + 1)]` for `sGroundD`: because `ΩN (k + 1) ≤ sValD x` for every
`x : Tree (sig (k + 1))`, any floor `p ≤ ΩN (k + 1)` is equivalent to `ΩN (k + 1)`. -/
theorem sGroundD_R_iff_omegaN_succ {N k : ℕ} {hk : k + 1 < N} {p t : O} {G : Fam (U (sig (k + 1)))}
    (hp : p ≤ ΩN (k + 1)) :
    (sGroundD N k hk).R p t G ↔ (sGroundD N k hk).R (ΩN (k + 1)) t G := by
  constructor
  · intro h; exact (sGroundD N k hk).weaken h hp le_rfl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro g hg v _
      exact h.1 hg (omegaN_succ_le_sValD (by omega) v)
    · intro g hg x _ hx_lt
      exact h.2.1 hg (omegaN_succ_le_sValD (by omega) x) hx_lt
    · intro a _ ha_lt hcof
      have hΩ_lt : ΩN (k + 1) < a := by
        obtain ⟨g, hg, x, _, hlt⟩ := hcof 0 ((zero_le (a := p)).trans_lt ‹p < a›)
        have hx_ge : ΩN (k + 1) ≤ sValD N k (by omega) x := omegaN_succ_le_sValD (by omega) x
        have hgx_ge : sValD N k (by omega) x ≤ sValD N k (by omega) (g x) :=
          sValD_le_of_incStageAtD (h.1 hg) hx_ge
        rcases eq_or_lt_of_le (sValD_le_omegaN (N := N) (k := k) (by omega) x) with htop | hx_lt
        · exact (omegaN_strictMono (Nat.lt_succ_self (k + 1))).trans_le
            (htop ▸ hgx_ge |>.trans hlt.le)
        · exact hx_ge.trans_lt ((h.2.1 hg hx_ge hx_lt).trans hlt)
      exact h.2.2 hΩ_lt ha_lt hcof

theorem gBodiesD_R_iff_omegaN_succ {N k : ℕ} {hk : k + 1 < N} {p t : O} {K : Fam (C (sig (k + 1)))}
    (hp : p ≤ ΩN (k + 1)) :
    (gBodiesD N k hk).R p t K ↔ (gBodiesD N k hk).R (ΩN (k + 1)) t K := by
  constructor
  · intro h; exact (gBodiesD N k hk).weaken h hp le_rfl
  · intro h q v G _ hG d
    rcases le_or_gt q (ΩN (k + 1)) with hq | hq
    · exact (sGroundD_R_iff_omegaN_succ hq).mpr
        (h le_rfl hG ((sGroundD_R_iff_omegaN_succ hq).mp d))
    · exact h hq.le hG d

theorem stTD_R_iff_omegaN_succ {N k : ℕ} (hk : k + 1 < N) :
    ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig (k + 2)))}, p ≤ ΩN (k + 1) →
      ((stTD N k hk m).R p t P ↔ (stTD N k hk m).R (ΩN (k + 1)) t P)
  | 0, p, t, P, hp => by
    constructor
    · intro h; exact (stTD N k hk 0).weaken h hp le_rfl
    · intro h q v K _ hK d
      rcases le_or_gt q (ΩN (k + 1)) with hq | hq
      · exact (gBodiesD_R_iff_omegaN_succ hq).mpr
          (h le_rfl hK ((gBodiesD_R_iff_omegaN_succ hq).mp d))
      · exact h hq.le hK d
  | m + 1, p, t, P, hp => by
    constructor
    · intro h; exact (stTD N k hk (m + 1)).weaken h hp le_rfl
    · intro h q v G _ d
      rcases le_or_gt q (ΩN (k + 1)) with hq | hq
      · exact (stTD_R_iff_omegaN_succ hk m hq).mpr
          (h le_rfl ((stTD_R_iff_omegaN_succ hk m hq).mp d))
      · exact h hq.le d

private theorem gBodiesD_R_of_max_omegaN_succ {N k : ℕ} {hk : k + 1 < N} {q t : O}
    {K : Fam (C (sig (k + 1)))}
    (h : (gBodiesD N k hk).R (max q (ΩN (k + 1))) t K) : (gBodiesD N k hk).R q t K := by
  rcases le_or_gt q (ΩN (k + 1)) with hq | hq
  · rw [max_eq_right hq] at h
    exact (gBodiesD_R_iff_omegaN_succ hq).mpr h
  · rwa [max_eq_left hq.le] at h

private theorem stTD_R_of_max_omegaN_succ {N k : ℕ} (hk : k + 1 < N) (m : ℕ) {q t : O}
    {P : Fam (Tree (sig (k + 2)))}
    (h : (stTD N k hk m).R (max q (ΩN (k + 1))) t P) : (stTD N k hk m).R q t P := by
  rcases le_or_gt q (ΩN (k + 1)) with hq | hq
  · rw [max_eq_right hq] at h
    exact (stTD_R_iff_omegaN_succ hk m hq).mpr h
  · rwa [max_eq_left hq.le] at h

/-- **Unconditional `i = 0` Body Iteration Law (`SNodesBD N k hk 0`):**
for every `N ≥ 2` and `k + 1 < N`, iterating a globally extensive body family `K` along any
tree `y : Tree (sig (k + 1))` via `(algsK (k + 1)).b` advances strength by `+ 1` (`ω ^ 0`). -/
theorem gBodiesD_nodes_zero {N k : ℕ} (hk : k + 1 < N) : SNodesBD N k hk 0 := by
  intro p t K hK d q v G pq hG dg
  rw [opow_zero, bill, opow_add_one]
  have aux (j : ℕ) : ∃ H, (∀ g, H g → IncStage k g) ∧
      (sGroundD N k hk).R q (v + ω ^ t * (j : O)) H ∧
      ∀ g, G g → ∀ c, K c → H (c^[j] g) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact ⟨G, hG, dg, fun _ hg _ _ => hg⟩
    | succ j ih =>
      obtain ⟨H, hH_inc, rH, hH⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨pair (fun g (b : C (sig (k + 1))) => b g) H K, ?_, by simpa [bill] using d pq hH_inc rH, fun g hg c hc => ?_⟩
      · rintro _ ⟨g', hg', c', hc', rfl⟩
        exact incStage_of_gExtK (hK c' hc') (hH_inc g' hg')
      · rw [Function.iterate_succ_apply']
        exact ⟨_, hH g hg c hc, c, hc, rfl⟩
  have sub (n : ℕ) : SPartD (N := N) (k := k) (by omega)
      (sGroundD N k hk).r (sGroundD N k hk).R
      (pair (fun g b => b g) G (pair (algsK (k + 1)).b K (aboveSD N k (by omega) 0)))
      q (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
    obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
    refine ⟨H, rH, ?_⟩
    rintro x hx _ ⟨g, hg, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
    refine ⟨_, hH g hg c hc, ?_⟩
    intro w ds₀ c₀ r hr hc₀ u₀ hu₀
    change evalM k (evalStage k ds₀ c₀ u₀ (dy c g (n + 1) x) w) ≤
      evalM k (evalStage k ds₀ c₀ u₀ ((algsK (k + 1)).b c y g x) w)
    have hcg := hK c hc ds₀ c₀ r w hr hc₀ u₀ hu₀
    have hgg := hG g hg ds₀ c₀ r w hr hc₀ u₀ hu₀
    have hdy_le_nodeB : evalM k (evalStage k ds₀ c₀ u₀ (dy c g (n + 1) x) w) ≤
        evalM k (evalStage k ds₀ c₀ u₀ (nodeB c .z g x) w) := by
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds₀ c₀ u₀ (dy c g (j + 1) x) w)) n
    -- `nodeB c .z g x ≤ (algsK (k + 1)).b c y g x`: prove directly via `evalM_evalStage_readScoped_ge_pub`?
    -- Even simpler: `evalM_evalStage_nodeB_zero_le_algsK_b`!
    have hnodeB_le_algsB : evalM k (evalStage k ds₀ c₀ u₀ (nodeB c .z g x) w) ≤
        evalM k (evalStage k ds₀ c₀ u₀ ((algsK (k + 1)).b c y g x) w) := by
      -- Reuse the exact `hnodeB` / `hfoldB` / `hreadyB` monotonicity pattern at level `k + 1`:
      let F : Tree (sig (k + 1)) → O := fun t => evalM k (evalStage k ds₀ c₀ u₀ t w)
      have hF_lim : ∀ f : ℕ → Tree (sig (k + 1)), F (.lim f) = ⨆ j : ℕ, F (f (j + 1)) := fun f => by
        dsimp only [F]; rw [evalStage_lim, evalM_lim_tree]
      have hF_ask_ge : ∀ (i : Fin (sig (k + 1)).length)
          (f : (sig (k + 1)).get i → Tree (sig (k + 1))) (B : O),
          (∀ z, B ≤ F (f z)) → B ≤ F (.ask i f) := by
        intro i f B hB
        dsimp only [F]
        by_cases hi : i.val < (sig k).length
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig k).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          rw [evalStage_ask_old]
          cases k with
          | zero => exact absurd j.isLt (by simp [sig])
          | succ k' =>
            rw [evalM_ask_tree]
            have h0 : (0 : O) < ΩN (j.val + 1) := omegaN_pos (j.val + 1)
            haveI : Nonempty {t : Tree (sig j.val) // (0 : O) ≤ evalM j.val t} :=
              nonempty_above_evalM j.val 0 h0
            exact (le_ciInf fun t => hB _).trans (Ordinal.le_iSup
              (fun α : Set.Iio (ΩN (j.val + 1)) =>
                ⨅ t : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds₀ c₀ u₀
                    (f (cast (oldSlot_get j).symm (treeToSlot j t.val))) w))
              ⟨0, h0⟩)
        · have heq : i = newSlot (sig k) := eq_newSlot_of_not_old i hi
          subst heq
          rw [evalStage_ask_new]
          exact hB _
      have hgt_nodeB_z : ∀ {c' : C (sig (k + 1))},
          (∀ g', (∀ v, F v < F (g' v)) → ∀ v, F (g' v) < F (c' g' v)) →
          ∀ {g' : U (sig (k + 1))}, (∀ v, F v < F (g' v)) →
          ∀ v, F (c' g' v) < F (nodeB c' .z g' v) := by
        intro c' hc' g' hg' v
        have hcg' : ∀ u, F u < F (c' g' u) := fun u => (hg' u).trans (hc' g' hg' u)
        have hdy : dy c' g' 1 = c' (c' g') := rfl
        rw [nodeB, hF_lim]
        exact (hc' (c' g') hcg' v).trans_le (hdy ▸ Ordinal.le_iSup (fun j => F (dy c' g' (j + 1) v)) 0)
      have hnodeB_gen : ∀ (t : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
          (∀ g', (∀ v, F v < F (g' v)) → ∀ v, F (g' v) < F (c' g' v)) →
          ∀ {g' : U (sig (k + 1))}, (∀ v, F v < F (g' v)) →
          ∀ v, F (nodeB c' .z g' v) ≤ F (nodeB c' t g' v) := by
        intro t
        induction t with
        | z => intro _ _ _ _ _; exact le_rfl
        | s t ih =>
          intro c' hc' g' hg' v
          have hc1 : ∀ g'', (∀ u, F u < F (g'' u)) → ∀ u, F (g'' u) < F (nodeB c' t g'' u) :=
            fun g'' hg'' u => (hc' g'' hg'' u).trans ((hgt_nodeB_z hc' hg'' u).trans_le (ih hc' hg'' u))
          have hstep : F (nodeB c' .z g' v) ≤ F (nodeB (nodeB c' t) t g' v) :=
            (ih hc' hg' v).trans ((hgt_nodeB_z hc1 hg' v).le.trans (ih hc1 hg' v))
          have hdy : dy (fun e => nodeB e t) c' 1 = nodeB (nodeB c' t) t := rfl
          conv_rhs => rw [nodeB, hF_lim]
          exact hstep.trans (hdy ▸ Ordinal.le_iSup
            (fun j => F (dy (fun e => nodeB e t) c' (j + 1) g' v)) 0)
        | lim f ih =>
          intro c' hc' g' hg' v
          conv_rhs => rw [nodeB, hF_lim]
          exact (ih 1 hc' hg' v).trans (Ordinal.le_iSup (fun j => F (nodeB c' (f (j + 1)) g' v)) 0)
        | ask i f ih =>
          intro c' hc' g' hg' v
          conv_rhs => rw [nodeB]
          exact hF_ask_ge i _ _ (fun z => ih z hc' hg' v)
      have hfoldB : ∀ (i : Fin (sig (k + 1)).length)
          (H : (sig (k + 1)).get i → C (sig (k + 1)) → C (sig (k + 1))),
          (∀ z {c' : C (sig (k + 1))},
            (∀ g', (∀ v, F v < F (g' v)) → ∀ v, F (g' v) < F (c' g' v)) →
            ∀ {g' : U (sig (k + 1))}, (∀ v, F v < F (g' v)) →
            ∀ v, F (nodeB c' .z g' v) ≤ F (H z c' g' v)) →
          ∀ (t : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
          (∀ g', (∀ v, F v < F (g' v)) → ∀ v, F (g' v) < F (c' g' v)) →
          ∀ {g' : U (sig (k + 1))}, (∀ v, F v < F (g' v)) →
          ∀ v, F (nodeB c' .z g' v) ≤ F (foldReqB i H c' t g' v) := by
        intro i H hH t
        induction t with
        | z =>
          intro c' hc' g' hg' v
          rw [foldReqB]
          exact hF_ask_ge i _ _ (fun z => hH z hc' hg' v)
        | s t ih =>
          intro c' hc' g' hg' v
          have hc1 : ∀ g'', (∀ u, F u < F (g'' u)) → ∀ u, F (g'' u) < F (foldReqB i H c' t g'' u) :=
            fun g'' hg'' u => (hc' g'' hg'' u).trans ((hgt_nodeB_z hc' hg'' u).trans_le (ih hc' hg'' u))
          have hstep : F (nodeB c' .z g' v) ≤ F (foldReqB i H (foldReqB i H c' t) t g' v) :=
            (ih hc' hg' v).trans ((hgt_nodeB_z hc1 hg' v).le.trans (ih hc1 hg' v))
          have hdy : dy (fun e => foldReqB i H e t) c' 1 = foldReqB i H (foldReqB i H c' t) t := rfl
          conv_rhs => rw [foldReqB, hF_lim]
          exact hstep.trans (hdy ▸ Ordinal.le_iSup
            (fun j => F (dy (fun e => foldReqB i H e t) c' (j + 1) g' v)) 0)
        | lim f ih =>
          intro c' hc' g' hg' v
          conv_rhs => rw [foldReqB, hF_lim]
          exact (ih 1 hc' hg' v).trans (Ordinal.le_iSup (fun j => F (foldReqB i H c' (f (j + 1)) g' v)) 0)
        | ask j f ih =>
          intro c' hc' g' hg' v
          conv_rhs => rw [foldReqB]
          exact hF_ask_ge j _ _ (fun z => ih z hc' hg' v)
      have hreadyB : ∀ {G : Config (sig (k + 1))} (R : Ready G) (r : Fin (sig (k + 1)).length)
          (t : Tree (sig (k + 1))) {c' : C (sig (k + 1))},
          (∀ g', (∀ v, F v < F (g' v)) → ∀ v, F (g' v) < F (c' g' v)) →
          ∀ {g' : U (sig (k + 1))}, (∀ v, F v < F (g' v)) →
          ∀ v, F (nodeB c' .z g' v) ≤ F ((R.alg r).b c' t g' v) := by
        intro G R r
        induction hrv : r.val using Nat.strong_induction_on generalizing r with
        | h m ihm =>
          intro t c' hc' g' hg' v
          rw [Ready.alg]; simp only [reqAlgs]
          refine hfoldB r _ (fun z {c''} hc'' {g''} hg'' v' => ?_) t hc' hg' v
          split
          · exact hnodeB_gen (R.liftReply r z) hc'' hg'' v'
          · rename_i j hj
            exact ihm j (hrv ▸ R.wellTyped r j hj) ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl
              (R.liftReply r z) hc'' hg'' v'
      change F (nodeB c .z g x) ≤ F ((algsK (k + 1)).b c y g x)
      unfold algsK boundedAlgs
      split
      · exact hnodeB_gen y hcg hgg x
      · exact hreadyB (canonEnv (k + 1)).R _ y hcg hgg x
    exact hdy_le_nodeB.trans hnodeB_le_algsB
  refine (sGroundD N k hk).join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
  obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
  have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
    hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
  exact ⟨q, pa, _, hj', sub j⟩

/-- Successor rise rule (`t ↦ t + 1`) at every stage `m` of `stTD N k hk`. -/
theorem stTD_rise {N k : ℕ} (hk : k + 1 < N) : ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig (k + 2)))},
    (stTD N k hk m).R p t P → (stTD N k hk m).R p (t + 1) (fun v => ∃ a, P a ∧ v = .s a)
  | 0, p, t, P, d => by
    intro q v K pq hK r
    rw [bill, opow_add_one]
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExtK k c) ∧
        (gBodiesD N k hk).R q (v + ω ^ t * (j : O)) H ∧
        ∀ c, K c → ∀ a, P a → H ((fun e => readScoped (zeroK (k + 1)) e a)^[j] c) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, r, fun _ hc _ _ => hc⟩
      | succ j ih =>
        obtain ⟨H, hH_ext, rH, hH⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (readScoped (zeroK (k + 1))) H P, ?_, d pq hH_ext rH, fun c hc a ha => ?_⟩
        · rintro _ ⟨c', hc', a', _, rfl⟩
          exact gExtK_readScoped (hH_ext c' hc') a'
        · rw [Function.iterate_succ_apply']
          exact ⟨_, hH c hc a ha, a, ha, rfl⟩
    have sub (n : ℕ) : SPartD (N := N) (k := k) (by omega)
        (gBodiesD N k hk).r (gBodiesD N k hk).R
        (pair (readScoped (zeroK (k + 1))) K (fun v => ∃ a, P a ∧ v = .s a))
        q (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, _, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨_, hH c hc a ha, fun g _ _ w ds c₀ r' hx hc₀ u₀ hu₀ => ?_⟩
      change evalM k (evalStage k ds c₀ u₀
          (dy (fun e => readScoped (zeroK (k + 1)) e a) c (n + 1) g x) w) ≤
        evalM k (evalStage k ds c₀ u₀ (readScoped (zeroK (k + 1)) c (.s a) g x) w)
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM k (evalStage k ds c₀ u₀
          (dy (fun e => readScoped (zeroK (k + 1)) e a) c (j + 1) g x) w)) n
    refine (gBodiesD N k hk).join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨q, pa, _, hj', sub j⟩
  | m + 1, p, t, P, d => by
    refine sRiseD (stTD N k hk m) (algsK (k + 2)).i Tree.s ?_ d
    intro x a b n
    rw [stTD_r]
    intro ds c _ g _ _ w ds₀ c₀ r' _ _ u₀ _
    change evalM k (evalStage k ds₀ c₀ u₀
        (readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds (dy (fun e => (algsK (k + 2)).i e b) a (n + 1))) g x) w) ≤
      evalM k (evalStage k ds₀ c₀ u₀
        (readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds ((algsK (k + 2)).i a (.s b))) g x) w)
    have hrew : (algsK (k + 2)).i a (.s b) = .lim (dy (fun e => (algsK (k + 2)).i e b) a) := by
      unfold algsK boundedAlgs
      split
      · rfl
      · rw [Ready.alg]; simp only [reqAlgs, foldReqI]
    rw [hrew, evalFold_lim]
    change _ ≤ evalM k (evalStage k ds₀ c₀ u₀
      (.lim fun j => readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds (dy (fun e => (algsK (k + 2)).i e b) a j)) g x) w)
    rw [evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM k (evalStage k ds₀ c₀ u₀
        (readScoped (zeroK (k + 1)) c (evalFold (k + 1) ds (dy (fun e => (algsK (k + 2)).i e b) a (j + 1))) g x) w)) n

/-- **Unconditional `i = 0` Stage-`m` Iteration Law (`SNodesTD N k hk m 0`):**
for every `N ≥ 2`, `k + 1 < N`, and `m : ℕ`, `(innerAlgK (k + 1)).i · (weaken y)` advances
`(stTD N k hk m).R p t P` by `+ 1` (`ω ^ 0`). -/
theorem stTD_nodes_zero {N k : ℕ} (hk : k + 1 < N) (m : ℕ) : SNodesTD N k hk m 0 := by
  intro p t P d
  rw [opow_zero]
  apply (stTD N k hk m).project (stTD_rise hk m d)
  rintro x _ _ ⟨a, ha, y, _, rfl⟩
  refine ⟨.s a, ⟨a, ha, rfl⟩, ?_⟩
  rw [stTD_r]
  exact sStageRelD_succ_le_innerAlgK_i (by omega) x a (weaken y)

/-- For any `a` with `E a` and `ΩN (k + 1) < a`, every `B < psiD N (k + 1) 0` satisfies `B + 1 < a`. -/
theorem add_one_lt_of_lt_psiD_zero {N k : ℕ} {B a : O}
    (hB : B < psiD N (k + 1) 0) (ha : E a) (hΩ : ΩN (k + 1) < a) : B + 1 < a := by
  have href : GenReflect (constD N) (fsD N (k + 1)) a 0 := by
    rw [GenReflect]
    exact ⟨ha, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩
  have hpsi_le : psiD N (k + 1) 0 ≤ a := genPsi_le (by simpa [baseN] using hΩ) href
  exact plus ha (hB.trans_le hpsi_le) (big ha)

/-- **Stage 0 of `SStartD N k hk` from `SNodesBD` below `ΩN (k + 2)`.** -/
theorem sLiftGD_zero_of_nodes {N k : ℕ} {hk : k + 1 < N}
    (hB : ∀ i < ΩN (k + 2), SNodesBD N k hk i) :
    SLiftGD N k hk 0 (ΩN (k + 2)) (one .z) := by
  intro q v K _ hK d
  rcases lt_or_ge q (ΩN (k + 2)) with hq | hq
  swap
  · apply gBodiesD_R_large hq
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact gExtK_zeroK (hK c hc)
  have sub (i : O) (l : q ≤ i) (hi : i < ΩN (k + 2)) :
      SPartD (N := N) (k := k) (by omega) (gBodiesD N k hk).r (gBodiesD N k hk).R
        (pair (readScoped (zeroK (k + 1))) K (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hB i hi hK ((gBodiesD N k hk).weaken d l le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  refine (gBodiesD N k hk).join ⟨q, le_rfl, _, sub q le_rfl hq⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_genD hk e c (omegaN_pos (k + 2)) v hz
  have ya : y + 1 < a := plus e (oldHull_genD hk e hy fy) (big e)
  exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..) (max_lt hq (ya.trans ha_lt))⟩

/-- **Stage `m + 1` of `SStartD N k hk` from `SNodesTD` below `ΩN (k + 2)`.** -/
theorem stTD_succ_zero_of_nodes {N k : ℕ} {hk : k + 1 < N} (m : ℕ)
    (hT : ∀ i < ΩN (k + 2), SNodesTD N k hk m i) :
    (stTD N k hk (m + 1)).R 0 (ΩN (k + 2)) (one .z) := by
  intro q v G _ d
  rcases lt_or_ge q (ΩN (k + 2)) with hq | hq
  swap
  · exact stTD_R_large hk m hq
  have sub (i : O) (l : q ≤ i) (hi : i < ΩN (k + 2)) :
      SPartD (N := N) (k := k) (by omega) (stTD N k hk m).r (stTD N k hk m).R
        (pair (algsK (k + 2)).i G (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hT i hi ((stTD N k hk m).weaken d l le_rfl), ?_⟩
    rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
    refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
    rw [stTD_r]
    intro ds c _ g _ _ w
    change stageRel k w (evalStage (k + 1) ds c g ((innerAlgK (k + 1)).i a (weaken x)) x)
      (evalStage (k + 1) ds c g ((algsK (k + 2)).i a .z) x)
    rw [evalStage_algsK_i_zero]
    exact fun _ _ _ _ _ _ _ => le_rfl
  refine (stTD N k hk m).join ⟨q, le_rfl, _, sub q le_rfl hq⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_genD hk e c (omegaN_pos (k + 2)) v hz
  have ya : y + 1 < a := plus e (oldHull_genD hk e hy fy) (big e)
  exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..) (max_lt hq (ya.trans ha_lt))⟩

theorem sStartD_of_nodes {N k : ℕ} {hk : k + 1 < N}
    (hB : ∀ i < ΩN (k + 2), SNodesBD N k hk i)
    (hT : ∀ m, ∀ i < ΩN (k + 2), SNodesTD N k hk m i) :
    SStartD N k hk
  | 0 => sLiftGD_zero_of_nodes hB
  | m + 1 => stTD_succ_zero_of_nodes m (hT m)

/-- **All-Level Enriched Band Elimination at Stage 0 (`[1, B]` for ANY `B < psiD N (k + 1) 0`):**
reduces Stage 0 of `SStartD N k hk` to `SNodesBD N k hk i` strictly above `B`. -/
theorem sLiftGD_zero_of_nodes_above {N k : ℕ} {hk : k + 1 < N} {B : O}
    (hB_lt : B < psiD N (k + 1) 0)
    (hB : ∀ i, B < i → i < ΩN (k + 2) → SNodesBD N k hk i) :
    SLiftGD N k hk 0 (ΩN (k + 2)) (one .z) := by
  intro q v K _ hK d
  apply gBodiesD_R_of_max_omegaN_succ
  set q' : O := max q (ΩN (k + 1))
  have hq1 : ΩN (k + 1) ≤ q' := le_max_right q (ΩN (k + 1))
  have d' := (gBodiesD N k hk).weaken d (le_max_left q (ΩN (k + 1))) le_rfl
  rcases lt_or_ge q' (ΩN (k + 2)) with hq | hq
  swap
  · apply gBodiesD_R_large hq
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact gExtK_zeroK (hK c hc)
  have sub0 : SPartD (N := N) (k := k) (by omega) (gBodiesD N k hk).r (gBodiesD N k hk).R
      (pair (readScoped (zeroK (k + 1))) K (one .z)) q' (v + ω ^ (0 : O)) := by
    refine ⟨_, gBodiesD_nodes_zero hk hK d', ?_⟩
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, zero_le (a := _), rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN (k + 2)) :
      SPartD (N := N) (k := k) (by omega) (gBodiesD N k hk).r (gBodiesD N k hk).R
        (pair (readScoped (zeroK (k + 1))) K (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hB i hiB hi2 hK ((gBodiesD N k hk).weaken d' l le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  refine (gBodiesD N k hk).join ⟨q', le_rfl, _, sub0⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_genD hk e c (omegaN_pos (k + 2)) v hz
  have ya : y + 1 < a := plus e (oldHull_genD hk e hy fy) (big e)
  have hBa : B + 1 < a := add_one_lt_of_lt_psiD_zero hB_lt e (hq1.trans_lt qa)
  let i : O := max (B + 1) (max q' (y + 1))
  have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
  have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hia : i < a := max_lt hBa (max_lt qa ya)
  have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨i, hia, v + ω ^ i,
    b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
    sub i hiB hqi (hia.trans ha_lt)⟩

/-- **All-Level Enriched Band Elimination at Stage `m + 1` (`[1, B]` for ANY `B < psiD N (k + 1) 0`):**
reduces Stage `m + 1` of `SStartD N k hk` to `SNodesTD N k hk m i` strictly above `B`. -/
theorem stTD_succ_zero_of_nodes_above {N k : ℕ} {hk : k + 1 < N} (m : ℕ) {B : O}
    (hB_lt : B < psiD N (k + 1) 0)
    (hT : ∀ i, B < i → i < ΩN (k + 2) → SNodesTD N k hk m i) :
    (stTD N k hk (m + 1)).R 0 (ΩN (k + 2)) (one .z) := by
  intro q v G _ d
  apply stTD_R_of_max_omegaN_succ hk m
  set q' : O := max q (ΩN (k + 1))
  have hq1 : ΩN (k + 1) ≤ q' := le_max_right q (ΩN (k + 1))
  have d' := (stTD N k hk m).weaken d (le_max_left q (ΩN (k + 1))) le_rfl
  rcases lt_or_ge q' (ΩN (k + 2)) with hq | hq
  swap
  · exact stTD_R_large hk m hq
  have sub0 : SPartD (N := N) (k := k) (by omega) (stTD N k hk m).r (stTD N k hk m).R
      (pair (algsK (k + 2)).i G (one .z)) q' (v + ω ^ (0 : O)) := by
    refine ⟨_, stTD_nodes_zero hk m d', ?_⟩
    rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
    refine ⟨_, ⟨a, ha, x, zero_le (a := _), rfl⟩, ?_⟩
    rw [stTD_r]
    intro ds c _ g _ _ w
    change stageRel k w (evalStage (k + 1) ds c g ((innerAlgK (k + 1)).i a (weaken x)) x)
      (evalStage (k + 1) ds c g ((algsK (k + 2)).i a .z) x)
    rw [evalStage_algsK_i_zero]
    exact fun _ _ _ _ _ _ _ => le_rfl
  have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN (k + 2)) :
      SPartD (N := N) (k := k) (by omega) (stTD N k hk m).r (stTD N k hk m).R
        (pair (algsK (k + 2)).i G (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hT i hiB hi2 ((stTD N k hk m).weaken d' l le_rfl), ?_⟩
    rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
    refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
    rw [stTD_r]
    intro ds c _ g _ _ w
    change stageRel k w (evalStage (k + 1) ds c g ((innerAlgK (k + 1)).i a (weaken x)) x)
      (evalStage (k + 1) ds c g ((algsK (k + 2)).i a .z) x)
    rw [evalStage_algsK_i_zero]
    exact fun _ _ _ _ _ _ _ => le_rfl
  refine (stTD N k hk m).join ⟨q', le_rfl, _, sub0⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_genD hk e c (omegaN_pos (k + 2)) v hz
  have ya : y + 1 < a := plus e (oldHull_genD hk e hy fy) (big e)
  have hBa : B + 1 < a := add_one_lt_of_lt_psiD_zero hB_lt e (hq1.trans_lt qa)
  let i : O := max (B + 1) (max q' (y + 1))
  have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
  have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hia : i < a := max_lt hBa (max_lt qa ya)
  have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨i, hia, v + ω ^ i,
    b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
    sub i hiB hqi (hia.trans ha_lt)⟩

/-- **All-Level Enriched `SStartD` from Nodes Strictly Above `B < psiD N (k + 1) 0`.** -/
theorem sStartD_of_nodes_above {N k : ℕ} {hk : k + 1 < N} {B : O}
    (hB_lt : B < psiD N (k + 1) 0)
    (hB : ∀ i, B < i → i < ΩN (k + 2) → SNodesBD N k hk i)
    (hT : ∀ m, ∀ i, B < i → i < ΩN (k + 2) → SNodesTD N k hk m i) :
    SStartD N k hk
  | 0 => sLiftGD_zero_of_nodes_above hB_lt hB
  | m + 1 => stTD_succ_zero_of_nodes_above m hB_lt (hT m)

/-- **Uniform Enriched `STransferD` Bridge (`MultiStrongD` → `SLiftGD`):**
at level `(N, k)` with `k + 1 < N`, any level-`(k + 1)` enriched strength `γ` on
`pendingK (k + 2) n .z` lifts to stage-0 `STower` strength `SLiftGD N k hk 0 γ`. -/
def STransferD (N k : ℕ) (hk : k + 1 < N) : Prop :=
  ∀ (n : ℕ) (γ : O), MultiStrongD N (k + 1) hk γ (pendingK (k + 2) n .z) →
    SLiftGD N k hk 0 γ (one (pendingK (k + 2) n .z))

/-- Uniform `(N + 1)`-level enriched descent from `STransferD` (with depth shift `n ↦ n + 2` per step). -/
theorem descentD_of_sTransferD {N : ℕ}
    (hSTr : ∀ k (hk : k + 1 < N + 1), STransferD (N + 1) k hk)
    {n₀ : ℕ} {γ : O}
    (htop : MultiStrongD (N + 1) N (Nat.lt_succ_self N) γ (pendingK (N + 1) n₀ .z)) :
    ∀ k : ℕ, (hk : k < N + 1) →
      MultiStrongD (N + 1) k hk (nestD (N + 1) (k + 1) γ)
        (pendingK (k + 1) (n₀ + 2 * (N - k)) .z) := by
  have aux : ∀ d : ℕ, ∀ k : ℕ, (hk : k < N + 1) → N - k = d →
      MultiStrongD (N + 1) k hk (nestD (N + 1) (k + 1) γ)
        (pendingK (k + 1) (n₀ + 2 * d) .z) := by
    intro d
    induction d with
    | zero =>
      intro k hk hkd
      have hkN : k = N := by omega
      subst hkN
      have hnest : nestD (k + 1) (k + 1) γ = γ := nestD_of_ge (le_refl (k + 1)) γ
      simpa only [Nat.mul_zero, Nat.add_zero, hnest] using htop
    | succ d ih =>
      intro k hk hkd
      have hk1 : k + 1 < N + 1 := by omega
      have hprev := ih (k + 1) hk1 (by omega)
      have hstep := multiStrongD_of_sLiftGD (hSTr k hk1 (n₀ + 2 * d) (nestD (N + 1) (k + 2) γ) hprev)
      have hnest : psiD (N + 1) (k + 1) (nestD (N + 1) (k + 2) γ) = nestD (N + 1) (k + 1) γ :=
        (nestD_of_lt hk1 γ).symm
      rw [hnest] at hstep
      have hidx : n₀ + 2 * d + 2 = n₀ + 2 * (d + 1) := by omega
      rwa [hidx] at hstep
  intro k hk
  exact aux (N - k) k hk rfl

/-- **Main Uniform `N ≥ 2` Level Theorem from `STransferD`:**
`∀ k + 1 < N, STransferD N k` implies `TopBridgeD N (2 * N - 1)`, `L N < H (2 * N + 1)`, and
`L N < fundamentalGain (2 * N + 1)`. -/
theorem level_N_of_sTransferD {N : ℕ} (hN : 2 ≤ N)
    (hSTr : ∀ k (hk : k + 1 < N), STransferD N k hk) :
    TopBridgeD N (2 * N - 1) (by omega) ∧
    L N < H (2 * N + 1) ∧
    L N < fundamentalGain (2 * N + 1) := by
  cases N with
  | zero => omega
  | succ M =>
    have hdesc := descentD_of_sTransferD hSTr (top_enriched_input M) 0 (Nat.zero_lt_succ M)
    have hidx1 : 1 + 2 * (M - 0) = 2 * (M + 1) - 1 := by omega
    have hbridge : TopBridgeD (M + 1) (2 * (M + 1) - 1) (by omega) := by
      unfold TopBridgeD
      rwa [hidx1] at hdesc
    have hH : L (M + 1) < H (2 * (M + 1) + 1) := by
      have h := topBridgeD_level (by omega : 1 ≤ M + 1) hbridge
      have hidx2 : 2 * (M + 1) - 1 + 2 = 2 * (M + 1) + 1 := by omega
      rwa [hidx2] at h
    exact ⟨hbridge, hH, (lt_height_iff_lt_gain (M + 1) (2 * (M + 1) + 1)).1 hH⟩

/-- **Full `CONE` Down (`O ≤ Bheight`) from Uniform `STransferD`.** -/
theorem down_of_sTransferD
    (hSTr : ∀ N : ℕ, 2 ≤ N → ∀ k (hk : k + 1 < N), STransferD N k hk) :
    Down :=
  down_iff_levels.2 fun N hN =>
    ⟨2 * N + 1, (level_N_of_sTransferD hN (hSTr N hN)).2.1⟩

/-- Full named `B = O` rank theorem from uniform `STransferD`. -/
theorem hasRankRaw_bo_O_of_sTransferD
    (hSTr : ∀ N : ℕ, 2 ≤ N → ∀ k (hk : k + 1 < N), STransferD N k hk) :
    HasRankRaw LogicUnity.Lanes.AstraA.Named.bo DotBuchholzReference.O :=
  down_iff_bo.1 (down_of_sTransferD hSTr)

end NodesBandEliminationAndDown

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) and `#print axioms` -/

section SanityAndAxioms

theorem r1_cone_down_enriched_stower_checks :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end SanityAndAxioms

#print axioms strMD_seedK_ge
#print axioms sPromoteD
#print axioms sRollD
#print axioms sRiseD
#print axioms sGroundD
#print axioms sBaseD_seedK
#print axioms sBaseD_pendingK
#print axioms sBaseD_nodeF_zero
#print axioms sOrbitD_reflect
#print axioms gExtK_muK
#print axioms gExtK_readScoped
#print axioms gExtK_zeroK
#print axioms gBodiesD
#print axioms gBodiesD_muK
#print axioms stageSD
#print axioms sMultiD_boost
#print axioms sMultiD_tower
#print axioms sStageRelD_nodeF_seedK_le_pendingK
#print axioms sMultiD_pendingK_eps
#print axioms sMultiD_pendingK_nextEps
#print axioms sMultiD_top_capN_mul
#print axioms multiStrongD_of_sLiftGD
#print axioms top_step_of_sStartD
#print axioms level_two_of_sStartD
#print axioms sGroundD_R_iff_omegaN_succ
#print axioms gBodiesD_R_iff_omegaN_succ
#print axioms stTD_R_iff_omegaN_succ
#print axioms gBodiesD_nodes_zero
#print axioms stTD_nodes_zero
#print axioms add_one_lt_of_lt_psiD_zero
#print axioms sLiftGD_zero_of_nodes
#print axioms stTD_succ_zero_of_nodes
#print axioms sStartD_of_nodes
#print axioms sLiftGD_zero_of_nodes_above
#print axioms stTD_succ_zero_of_nodes_above
#print axioms sStartD_of_nodes_above
#print axioms descentD_of_sTransferD
#print axioms level_N_of_sTransferD
#print axioms down_of_sTransferD
#print axioms hasRankRaw_bo_O_of_sTransferD
#print axioms r1_cone_down_enriched_stower_checks

end LogicUnity.CrossRepo.ConeDownEnrichedSTower

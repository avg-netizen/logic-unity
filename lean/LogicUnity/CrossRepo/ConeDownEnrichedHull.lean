import LogicUnity.CrossRepo.ConeDownCrossLevelBridge
import LogicUnity.CrossRepo.ConeDownUniformLower
import LogicUnity.CrossRepo.ConeDownOpusObstruction
import LogicUnity.CrossRepo.ConeUpBuchholzBound
import R1Calculator

/-!
# CONE Down (`N ≥ 3`): Enriched-Hull (`psiD`/`nestD`) Multi-Stage Strength,
# Uniform Top-Level `capN N * (N + 1)` Input, `TransferD` Reduction, and Depth Bound

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, second named deliverable after
`A-R1603` `ConeDownOpusObstruction`: formulation for `N ≥ 3` in the enriched hull of
`ConeDownUniformLower`) unconditionally in ZFC (zero `sorry`, zero `native_decide`, standard
axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Enriched Hull Regularity (`constD`, `fsD`, `oldHull_genD`, `interpolate_genD`):**
   Every constant `c ∈ constD N = [baseN N, capN N]` and every operator `f ∈ fsD N k` satisfies
   `E (·) ∧ ΩN (k + 1) ≤ ·`, yielding uniform `oldHull_genD` and `interpolate_genD`, plus
   contravariant reflection weakening `genReflect_D_to_N` (`GenReflect (constD N) (fsD N k) →
   GenReflect [baseN N] (fsN N k)`).
2. **Enriched Multi-Stage Strength Hierarchy (`TestD`, `BaseD`, `extBodiesD`, `stageTD`,
   `StrongExtD`, `MultiStrongD`):**
   Parallel to `ConeDownCrossLevelBridge` over `(constD N, fsD N k)`, reusing all dialogue
   evaluation and `stageRel` machinery directly, with `baseD_to_baseK`, `muD_rank_ext`,
   `strongExtD_zero`, `startD`, `boostD`, `towerD`, and `strongExtD_reflect_at`.
3. **Unconditional Top-Level Enriched Input for ALL `N ≥ 1` (`top_enriched_input`):**
   For every `N ≥ 1` and every `m : ℕ` (in particular `m = N + 1`):
   `MultiStrongD N (N - 1) _ (capN N * (m : O)) (pendingK N 1 .z)`,
   obtained unconditionally in ZFC by applying `towerD` once more to `multiStrongD_top_capN`.
4. **Uniform `N ≥ 2` Enriched Transfer Reduction (`TransferD`, `TopBridgeD`, `strMD`):**
   - `TopBridgeD N n hN := MultiStrongD N 0 _ (nestD N 1 (capN N * (N + 1))) (pendingK 1 n .z)`.
   - `topBridgeD_level`: `TopBridgeD N n hN → L N < H (n + 2)` (via
     `ConeDownUniformLower.collapse_absorption_level`, avoiding any intermediate hull-upgrade).
   - `topBridgeD_depth` & `not_topBridgeD_of_large`: `TopBridgeD N n hN → N ≤ 2 ^ (n + 3)`,
     consistent with `n = N` for every `N ≥ 1`.
   - `TransferD N k hk`: one-step enriched strength transfer `γ ↦ psiD N (k + 1) γ` along
     `pendingK (k + 2) n .z ↦ pendingK (k + 1) (n + 1) .z`.
   - `descentD_of_transferD` & `level_N_of_transferD`: iterating `TransferD` from `k = N - 1`
     down to `0` on `top_enriched_input` yields `TopBridgeD N N hN` and `L N < H (N + 2)` for
     every `N ≥ 1` (including all `N ≥ 3`).
   - `down_of_transferD` & `hasRankRaw_bo_O_of_transferD`: full `Down : O ≤ Bheight` and
     `HasRankRaw Named.bo O` from `∀ N ≥ 2, ∀ k < N - 1, TransferD N k _`.
   - Enriched supremum strength functional `strMD N k hkN T` with `multiStrongD_strMD`,
     `multiStrongD_iff_le_strMD`, `strMD_mono_stageRel`, and `topBridgeD_iff_strMD`.
5. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** and `#print axioms`.
-/

namespace LogicUnity.CrossRepo.ConeDownEnrichedHull

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.TrackA.Raw (HasRankRaw)
open LogicUnity.CrossRepo.DotBuchholzReferenceSource
open LogicUnity.CrossRepo.DotBuchholzReference
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain)
open LogicUnity.CrossRepo.DotConeCompactRank (fundamentalTree fundamentalGain_exact mass mass_normal)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownUniformLower
open LogicUnity.CrossRepo.ConeDownOpusObstruction (L H Down down_iff_levels down_iff_bo lt_height_iff_lt_gain)
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

private theorem one_le_of_pos {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

/-! ### Section 1: Enriched Hull Regularity (`constD`, `fsD`, `oldHull_genD`, `interpolate_genD`) -/

section EnrichedHullRegularity

theorem constD_E_and_ge {N k : ℕ} (hkN : k < N) {c : O} (hc : c ∈ constD N) :
    E c ∧ ΩN (k + 1) ≤ c := by
  simp only [constD, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hbase : E (baseN N) ∧ ΩN (k + 1) ≤ baseN N :=
    constN_E_and_ge hkN (List.mem_singleton_self _)
  rcases hc with rfl | rfl
  · exact hbase
  · exact ⟨capN_E N, hbase.2.trans (baseN_lt_capN N).le⟩

theorem psiStackD_E_and_ge {N d k : ℕ} (hd : d ≤ N) (hk : k + 1 ≤ N - d) :
    ∀ {f : O → O}, f ∈ psiStackD N d → ∀ x : O, E (f x) ∧ ΩN (k + 1) ≤ f x := by
  induction d with
  | zero =>
    intro f hf
    simp [psiStackD] at hf
  | succ d ih =>
    intro f hf x
    simp only [psiStackD, List.mem_cons] at hf
    rcases hf with rfl | hrest
    · have hj : k + 1 ≤ N - 1 - d := by omega
      have hspec := genPsi_spec (N - 1 - d) (constD N)
        (psiStackD N d ++ fsN N (N - 1 - d)) x (baseN_lt_omegaN_succ (N - 1 - d))
      have hbase_eq : ΩN (N - 1 - d) = baseN (N - 1 - d) := by
        cases h : N - 1 - d with
        | zero => omega
        | succ m => rfl
      refine ⟨hspec.2.2.e, ?_⟩
      exact (omegaN_strictMono.monotone hj).trans (hbase_eq.symm ▸ hspec.1.le)
    · exact ih (by omega) (by omega) hrest x

theorem fsD_E_and_ge {N k : ℕ} (hkN : k < N) {f : O → O} (hf : f ∈ fsD N k) (x : O) :
    E (f x) ∧ ΩN (k + 1) ≤ f x := by
  unfold fsD at hf
  rcases List.mem_append.mp hf with hD | hN
  · exact psiStackD_E_and_ge (by omega) (by omega) hD x
  · exact fsN_E_and_ge hkN hN x

/-- Every ordinal `< ΩN (k + 1)` in `GenHull (constD N) (fsD N k) a` lies strictly below `a`. -/
theorem oldHull_genD {N k : ℕ} (hkN : k < N) {a z : O} (ha : E a)
    (hz : z < ΩN (k + 1)) (h : GenHull (constD N) (fsD N k) a z) : z < a := by
  induction h with
  | old hlt => exact hlt
  | c hc => exact False.elim ((constD_E_and_ge hkN hc).2.not_gt hz)
  | add _ _ ih1 ih2 =>
    exact plus ha (ih1 (le_self_add.trans_lt hz)) (ih2 (le_add_self.trans_lt hz))
  | exp _ ih =>
    exact pow ha (ih ((right_le_opow _ one_lt_omega0).trans_lt hz))
  | app hf _ _ =>
    exact False.elim ((fsD_E_and_ge hkN hf _).2.not_gt hz)

/-- Uniform hull interpolation at level `k < N` for `GenHull (constD N) (fsD N k)`. -/
theorem interpolate_genD {N k : ℕ} (hkN : k < N) {a z t : O}
    (ha : E a) (hc : GenHull (constD N) (fsD N k) a z) (ht : 0 < t) (v : O)
    (hz : z < v + ω ^ t) :
    ∃ y < t, GenHull (constD N) (fsD N k) a y ∧ z < v + ω ^ (y + 1) := by
  have atom {w : O} (c : GenHull (constD N) (fsD N k) a w) {u : O} (h : ω ^ w < u + ω ^ t) :
      ∃ y < t, GenHull (constD N) (fsD N k) a y ∧ ω ^ w < u + ω ^ (y + 1) := by
    rcases le_or_gt (ω ^ w) u with b | b
    · exact ⟨0, ht, .old (ep ha), b.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))⟩
    have m : w < t := by
      by_contra! k'
      exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos k')).trans_eq
        (add_omega0_opow b))
    exact ⟨w, m, c, ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le le_add_self⟩
  induction hc generalizing v with
  | @old z b =>
    rcases lt_or_ge z t with hzt | htz
    · exact ⟨z, hzt, .old b,
        ((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le le_add_self⟩
    · obtain ⟨y, u, m⟩ := O11Gain2.pre ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) ht hz
      exact ⟨y, u, .old (u.trans (htz.trans_lt b)), m _ (lt_add_one _)⟩
  | @c c hc =>
    have hE : ω ^ c = c := (constD_E_and_ge hkN hc).1
    simpa only [hE] using atom (.c hc) (u := v) (by rwa [hE])
  | @exp w cw _ => exact atom cw hz
  | @app f x hf cx _ =>
    have hE : ω ^ (f x) = f x := (fsD_E_and_ge hkN hf x).1
    simpa only [hE] using atom (.app hf cx) (u := v) (by rwa [hE])
  | @add x y _ _ ihx ihy =>
    rcases le_total x v with b | b
    · have k' : y < v - x + ω ^ t := by
        apply (add_lt_add_iff_left x).mp
        rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b]
      obtain ⟨w, m, c, g⟩ := ihy _ k'
      exact ⟨w, m, c, by
        simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using
          (add_lt_add_iff_left x).mpr g⟩
    · have k' : y < 0 + ω ^ t := by
        rw [zero_add]
        exact (add_lt_add_iff_left v).mp ((add_le_add b le_rfl).trans_lt hz)
      obtain ⟨i, u, c, fi⟩ := ihx v (le_self_add.trans_lt hz)
      obtain ⟨j, w, g, fj⟩ := ihy _ k'
      rw [zero_add] at fj
      have inc {b' d' : O} (h : b' ≤ d') : ω ^ (b' + 1) ≤ ω ^ (d' + 1) :=
        opow_le_opow_right omega0_pos (add_le_add h le_rfl)
      refine ⟨max i j, max_lt u w, ?_, ?_⟩
      · rcases le_total i j with hij | hji
        · rwa [max_eq_right hij]
        · rwa [max_eq_left hji]
      · have f' : x < v + ω ^ (max i j + 1) :=
          fi.trans_le (add_le_add le_rfl (inc (le_max_left ..)))
        have q : x - v < ω ^ (max i j + 1) :=
          (add_lt_add_iff_left v).mp (by rwa [Ordinal.add_sub_cancel_of_le b])
        simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using
          (add_lt_add_iff_left v).mpr
            (isPrincipal_add_omega0_opow _ q (fj.trans_le (inc (le_max_right ..))))

/-- Enriched reflection is contravariantly stronger than plain reflection at the same `(b, t)`. -/
theorem genReflect_D_to_N {N k : ℕ} :
    ∀ {t b : O}, GenReflect (constD N) (fsD N k) b t → GenReflect [baseN N] (fsN N k) b t := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro b hR
    rw [GenReflect]
    refine ⟨hR.e, fun v hvt hv x hxb => ?_⟩
    obtain ⟨c, hxc, hcb, hRc⟩ := hR.sub hvt (genHull_N_to_D hv) hxb
    exact ⟨c, hxc, hcb, ih v hvt hRc⟩

end EnrichedHullRegularity

/-! ### Section 2: Enriched Multi-Stage Strength Hierarchy (`TestD`, `BaseD`, `extBodiesD`, `stageTD`, `MultiStrongD`) -/

section EnrichedTestHierarchy

/-- Level-`k` enriched lower test structure over `GenHull (constD N) (fsD N k)`. -/
structure TestD (N k : ℕ) (α : Type) where
  r : RelK k α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, PartK k r R P b w) →
    (∀ a, E a → p < a → a < ΩN (k + 1) → ∀ z < t, GenHull (constD N) (fsD N k) a z →
      ∃ q < a, ∃ w, z < w ∧ PartK k r R P q w) → R p t P

theorem TestD.project {N k : ℕ} {α : Type} (A : TestD N k α) {p t : O} {P Q : Fam α}
    (d : A.R p t P) (l : DropK k A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem TestD.weaken {N k : ℕ} {α : Type} (A : TestD N k α) {p q t w : O} {P : Fam α}
    (d : A.R p t P) (h : p ≤ q) (hw : w ≤ t) : A.R q w P := by
  have u : PartK k A.r A.R P p t := ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ _ z _ => ⟨p, h.trans_lt l, t, z.trans_le hw, u⟩

def LiftD (N k : ℕ) {α β : Type} (A : TestD N k α) (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def promoteD (N k : ℕ) (hkN : k < N) {α β : Type} (A : TestD N k α) (op : α → β → α)
    (r : RelK k β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : TestD N k β where
  r := r
  refl := re
  R := LiftD N k A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : PartK k r (LiftD N k A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        PartK k A.r A.R (pair op G P) c (bill v w) := by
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
    obtain ⟨y, hy, fy, m⟩ := interpolate_genD hkN e c ht v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Enriched base lower test on `U (sig k)` using `GenReflect (constD N) (fsD N k)`. -/
def BaseD (N k : ℕ) : Check (U (sig k)) := fun p t G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ evalM k x → evalM k x < evalM k (g x)) ∧
  ∀ ⦃a⦄, p < a → a < ΩN (k + 1) → CofK k G a → GenReflect (constD N) (fsD N k) a t

theorem baseD_to_baseK {N k : ℕ} {p t : O} {G : Fam (U (sig k))}
    (h : BaseD N k p t G) : BaseK N k p t G :=
  ⟨h.1, fun _ pa ha hc => genReflect_D_to_N (h.2 pa ha hc)⟩

def groundD (N k : ℕ) : TestD N k (U (sig k)) where
  r := fun x g f => evalM k (g x) ≤ evalM k (f x)
  refl := fun _ _ => le_rfl
  R := BaseD N k
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w, hw, l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa ha_lt c
    have close {q w} (qa : q < a)
        (v : PartK k (fun x g f => evalM k (g x) ≤ evalM k (f x)) (BaseD N k) G q w) :
        GenReflect (constD N) (fsD N k) a w := by
      obtain ⟨J, j, s'⟩ := v
      apply j.2 qa ha_lt
      intro y ya
      obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
      obtain ⟨w, hw, m⟩ := s' ((le_max_left ..).trans hx) hg
      exact ⟨_, hw, _, (le_max_right ..).trans hx, m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
    rw [GenReflect]
    refine ⟨e, ?_⟩
    intro z hz f y l
    obtain ⟨q, qa, w, j, v⟩ := co a e pa ha_lt z hz f
    obtain ⟨b', h', k', r'⟩ := (close qa v).sub j f l
    exact ⟨b', h', k', r'⟩

def bodiesD (N k : ℕ) (hkN : k < N) : TestD N k (C (sig k)) :=
  promoteD N k hkN (groundD N k) (fun g b => b g)
    (fun x b c => ∀ g, evalM k (b g x) ≤ evalM k (c g x))
    (fun _ _ _ => le_rfl)
    (fun h => h)

theorem rollD {N k : ℕ} {α β : Type} (A : TestD N k α) (op : α → β → α)
    {p t w : O} {P Q : Fam α} {L : Fam β}
    (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L))
    (sel : ∀ ⦃x⦄, p ≤ evalM k x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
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
  have sub (n : ℕ) : PartK k A.r A.R Q p (t + w * ((2 ^ (n + 1) : ℕ) : O)) := by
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

theorem riseD {N k : ℕ} {α β : Type} (A : TestD N k α) (op : α → β → α) (s : β → β)
    {p t : O} {L : Fam β}
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g (n + 1)) (op g (s b)))
    (d : LiftD N k A op p t L) : LiftD N k A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [bill, opow_add_one]
  refine rollD A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

structure SchemeD (N k : ℕ) {α : Type} (A : TestD N k α) (op : α → Tree (sig k) → α) : Prop where
  trans : ∀ {x u v w}, A.r x u v → A.r x v w → A.r x u w
  lim : ∀ x g v n, A.r x (op g (v (n + 1))) (op g (.lim v))
  suc : ∀ x g y n, A.r x (dy (fun a => op a y) g (n + 1)) (op g (.s y))
  ask : ∀ x g (j : Fin (sig k).length) (f : (sig k).get j → Tree (sig k))
    (α : Set.Iio (ΩN (j.val + 1))),
    ∃ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
      A.r x (op g (f (treeToSlot j y.val))) (op g (.ask j f))
  zero_all : ∀ {p t P}, A.R p t P → A.R p (t + 1) (pair op P (aboveK k 0))

theorem nodesD {N k : ℕ} {α : Type} {A : TestD N k α} {op : α → Tree (sig k) → α}
    (m : SchemeD N k A op) (i : O) {p t : O} {P : Fam α}
    (d : A.R p t P) : A.R p (t + ω ^ i) (pair op P (aboveK k i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]
    exact m.zero_all d
  | add_one i ih =>
    rw [opow_add_one]
    refine rollD A op (L := aboveK k i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
    rintro x _ _ ⟨g, hg, y, hy, rfl⟩ n
    refine ⟨g, hg, ?_⟩
    have hk : i < evalM k y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z =>
      rw [evalM_zero_tree] at hk
      exact False.elim ((not_lt_of_ge (zero_le (a := i))) hk)
    | s y =>
      rw [evalM_succ_tree] at hk
      exact ⟨y, Order.lt_add_one_iff.mp hk, m.suc x g y n⟩
    | lim f ihf =>
      rw [evalM_lim_tree] at hk
      obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hk
      obtain ⟨w, hw, hr⟩ := ihf (b + 1) hb
      exact ⟨w, hw, m.trans hr (m.lim x g f b)⟩
    | ask j f ihf =>
      cases k with
      | zero => exact absurd j.isLt (by simp [sig])
      | succ k' =>
        rw [evalM_ask_tree] at hk
        obtain ⟨α, hα⟩ := Ordinal.lt_iSup_iff.mp hk
        obtain ⟨y₀, hy₀⟩ := m.ask x g j f α
        have hi_y₀ : i < evalM (k' + 1) (f (treeToSlot j y₀.val)) :=
          lt_of_lt_of_le hα (ciInf_le (OrderBot.bddBelow _) y₀)
        obtain ⟨w, hw, hr⟩ := ihf (treeToSlot j y₀.val) hi_y₀
        exact ⟨w, hw, m.trans hr hy₀⟩
  | limit i li ih =>
    have sub (j : O) (u : j < i) : PartK k A.r A.R (pair op P (aboveK k i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨g, hg, y, hy, rfl⟩
      exact ⟨_, ⟨g, hg, y, u.le.trans hy, rfl⟩, A.refl x _⟩
    refine A.join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

theorem diagonalD {N k : ℕ} (hkN : k < N) {α : Type} {A : TestD N k α}
    {op : α → Tree (sig k) → α} (m : SchemeD N k A op)
    {p t : O} {P Q : Fam α} (d : A.R p t P)
    (s : ∀ ⦃x⦄, p ≤ evalM k x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bill t (ΩN (k + 1))) Q := by
  have sub (i : O) (l : p ≤ i) : PartK k A.r A.R Q i (t + ω ^ i) := by
    refine ⟨_, nodesD m i (A.weaken d l le_rfl), ?_⟩
    intro x hx v hv
    obtain ⟨g, hg, r⟩ := s (l.trans hx) hv
    exact ⟨_, ⟨g, hg, x, hx, rfl⟩, r⟩
  refine A.join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa _ z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_genD hkN e c (omegaN_pos (k + 1)) t hz
  have ya : y + 1 < a := plus e (oldHull_genD hkN e hy fy) (big e)
  exact ⟨_, max_lt pa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

theorem orbitD_nodeF {N k : ℕ} {p t : O} {G : Fam (U (sig k))}
    (d : BaseD N k p t G) {g : U (sig k)} (hg : G g) {x : Tree (sig k)} (hx : p ≤ evalM k x) :
    evalM k x < evalM k (nodeF g .z x) ∧
    GenReflect (constD N) (fsD N k) (evalM k (nodeF g .z x)) t := by
  let v (n : ℕ) := evalM k (g^[n] x)
  have inc (n : ℕ) : v n < v (n + 1) := by
    have l : p ≤ evalM k (g^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (d.1 hg ih).le
    unfold v; rw [Function.iterate_succ_apply']; exact d.1 hg l
  have mono := strictMono_nat_of_lt_succ inc
  have bound (n : ℕ) : v n < evalM k (nodeF g .z x) := by
    rw [nodeF, evalM_lim_tree]
    have hlt : n < 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n)).trans
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
    exact (mono hlt).trans_le (Ordinal.le_iSup (fun j => evalM k (dy g x (j + 1))) n)
  refine ⟨bound 0, d.2 (hx.trans_lt (bound 0)) (evalM_lt_omegaN_succ k _) ?_⟩
  intro y hy
  rw [nodeF, evalM_lim_tree] at hy
  obtain ⟨n, h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g, hg, g^[2 ^ (n + 1)] x, h.le, ?_⟩
  simpa only [v, Function.iterate_succ_apply'] using bound (2 ^ (n + 1) + 1)

theorem baseD_nodeF_zero {N k : ℕ} {p t : O} {P : Fam (U (sig k))}
    (d : BaseD N k p t P) :
    BaseD N k p (t + 1) (pair nodeF P (one .z)) := by
  constructor
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ x hx
    exact (orbitD_nodeF d hg hx).1
  · intro a pa ha_lt hcof
    have co (y : O) (hy : y < a) : ∃ b < a, y < b ∧ GenReflect (constD N) (fsD N k) b t := by
      obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, hlt⟩ := hcof _ (max_lt pa hy)
      obtain ⟨hl, hr⟩ := orbitD_nodeF d hg ((le_max_left ..).trans hx)
      exact ⟨_, hlt, ((le_max_right ..).trans hx).trans_lt hl, hr⟩
    rw [GenReflect]
    constructor
    · refine le_antisymm (le_of_not_gt fun h => ?_) (right_le_opow _ one_lt_omega0)
      obtain ⟨y, hy, hm⟩ := O11Gain2.pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
      obtain ⟨b, hba, hyb, hr⟩ := co y hy
      exact hba.not_ge ((hm b hyb).trans_eq hr.e).le
    · intro z hz _ x hx
      obtain ⟨b, hba, hxb, hr⟩ := co x hx
      exact ⟨b, hxb, hba, hr.down (Order.lt_add_one_iff.mp hz)⟩

theorem seedD_base (N k : ℕ) : (groundD N k).R 0 0 (one (seedK k)) := by
  constructor
  · rintro _ rfl x _
    exact evalM_seedK_gt k x
  · intro a pa ha_lt hcof
    rw [GenReflect]
    constructor
    · have hbase := seedK_base N k
      exact (hbase.2 pa ha_lt hcof).e
    · intro z hz
      exact False.elim ((not_lt_of_ge (zero_le (a := z))) hz)

theorem pendingD_base (N k n : ℕ) : (groundD N k).R 0 0 (one (pendingK k n)) := by
  apply (groundD N k).project (seedD_base N k)
  rintro x _ _ rfl
  exact ⟨seedK k, rfl, (evalM_seedK_lt_pendingK_and_inc k n).1 x |>.le⟩

theorem groveD_algsK (N k : ℕ) : SchemeD N k (groundD N k) (algsK k).f where
  trans := le_trans
  lim := (groveK_algsK N k).lim
  suc := (groveK_algsK N k).suc
  ask := (groveK_algsK N k).ask
  zero_all {p t P} d := by
    apply (groundD N k).project (baseD_nodeF_zero d)
    rintro x hx _ ⟨g, hg, y, _, rfl⟩
    exact ⟨_, ⟨g, hg, .z, rfl, rfl⟩,
      evalM_algsK_f_ge_nodeF_zero (fun w hw => d.1 hg hw) y hx⟩

theorem muD_rank (N k : ℕ) (hkN : k < N) :
    (bodiesD N k hkN).R 0 (ΩN (k + 1)) (one (muK k)) := by
  change LiftD N k (groundD N k) (fun g (b : C (sig k)) => b g) 0 (ΩN (k + 1)) (one (muK k))
  intro p v G _ r
  apply diagonalD hkN (groveD_algsK N k) r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
  exact ⟨g, hg, le_rfl⟩

/-- Enriched extensive body test at level `k < N`. -/
def extBodiesD (N k : ℕ) (hkN : k < N) : TestD N k (C (sig k)) where
  r := fun x b c => ∀ q, q ≤ evalM k x → ∀ u, IncK k q u → evalM k (b u x) ≤ evalM k (c u x)
  refl := fun _ _ _ _ _ _ => le_rfl
  R := fun p t L => (∀ ⦃c⦄, L c → ExtC k p c) ∧ LiftD N k (groundD N k) (fun g b => b g) p t L
  join := by
    intro p t P first co
    constructor
    · obtain ⟨b, bp, _, L, d, s⟩ := first
      intro c hc q pq u hu x hx
      obtain ⟨e, he, hle⟩ := s (bp.trans (pq.trans hx)) hc
      exact (d.1 he q (bp.trans pq) u hu x hx).trans_le (hle q hx u hu)
    · intro q v G pq d
      have sub {b w} (h : PartK k (fun x b c => ∀ q', q' ≤ evalM k x → ∀ u, IncK k q' u →
            evalM k (b u x) ≤ evalM k (c u x))
            (fun p t L => (∀ ⦃c⦄, L c → ExtC k p c) ∧ LiftD N k (groundD N k) (fun g b => b g) p t L)
            P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
          PartK k (groundD N k).r (groundD N k).R (pair (fun g b => b g) G P) c (bill v w) := by
        obtain ⟨L, l, s⟩ := h
        have d' := (groundD N k).weaken d qc le_rfl
        refine ⟨_, l.2 bc d', ?_⟩
        rintro x hx _ ⟨g, hg, y, hy, rfl⟩
        obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
        exact ⟨_, ⟨g, hg, u, hu, rfl⟩, hle c hx g (fun w hw => d'.1 hg hw)⟩
      obtain ⟨b, bp, u, h⟩ := first
      refine (groundD N k).join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
      intro a e qa ha_lt z hz c
      rcases eq_zero_or_pos t with rfl | ht
      · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
          sub h (bp.trans pq) le_rfl⟩
      obtain ⟨y, hy, fy, m⟩ := interpolate_genD hkN e c ht v hz
      obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
      exact ⟨_, max_lt ba qa, bill v w,
        m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
        sub s (le_max_left ..) (le_max_right ..)⟩

theorem muD_rank_ext (N k : ℕ) (hkN : k < N) :
    (extBodiesD N k hkN).R 0 (ΩN (k + 1)) (one (muK k)) :=
  ⟨by rintro _ rfl; exact extC_muK k, muD_rank N k hkN⟩

/-- Enriched family-level extensive strength at level `k`. -/
def StrongExtDF (N k : ℕ) (hkN : k < N) (p α : O) (L : Fam (Tree (sig (k + 1)))) : Prop :=
  LiftD N k (extBodiesD N k hkN) (readScoped (zeroK k)) p α L

/-- Enriched single-tree extensive strength at level `k`. -/
def StrongExtD (N k : ℕ) (hkN : k < N) (α : O) (T : Tree (sig (k + 1))) : Prop :=
  StrongExtDF N k hkN 0 α (one T)

/-- Enriched orbit reflection for `pendingK (k + 1)` from `StrongExtD` at any level `k < N`. -/
theorem strongExtD_reflect_at {N k n : ℕ} (hkN : k < N) {α : O}
    (hT : StrongExtD N k hkN α (pendingK (k + 1) n .z)) (x : Tree (sig k)) :
    evalM k x < evalM k (nodeF (pendingK k (n + 1)) .z x) ∧
    GenReflect (constD N) (fsD N k) (evalM k (nodeF (pendingK k (n + 1)) .z x)) α := by
  have hb := hT le_rfl (muD_rank_ext N k hkN)
  have hg : BaseD N k 0 (bill 0 (bill (ΩN (k + 1)) α))
      (pair (fun g b => b g) (one (pendingK k n))
        (pair (readScoped (zeroK k)) (one (muK k)) (one (pendingK (k + 1) n .z)))) :=
    hb.2 le_rfl (pendingD_base N k n)
  have hmem : pair (fun g b => b g) (one (pendingK k n))
      (pair (readScoped (zeroK k)) (one (muK k)) (one (pendingK (k + 1) n .z)))
      (pendingK k (n + 1)) :=
    ⟨pendingK k n, rfl, readScoped (zeroK k) (muK k) (pendingK (k + 1) n .z),
      ⟨muK k, rfl, pendingK (k + 1) n .z, rfl, rfl⟩, rfl⟩
  have horb := orbitD_nodeF hg hmem (x := x) (zero_le (a := _))
  have hlow : α ≤ bill 0 (bill (ΩN (k + 1)) α) :=
    ((right_le_opow _ one_lt_omega0).trans le_add_self).trans
      ((right_le_opow _ one_lt_omega0).trans le_add_self)
  exact ⟨horb.1, horb.2.down hlow⟩

theorem psiD_le_evalM_nodeF_pendingK_ext {N n : ℕ} (hN : 0 < N) {α : O}
    (hT : StrongExtD N 0 hN α (pendingK 1 n .z)) :
    psiD N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
  have horb := strongExtD_reflect_at hN hT .z
  have hgt0 : baseN 0 < evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
    simpa [baseN, evalM_zero_tree] using horb.1
  exact genPsi_le hgt0 horb.2

/-- Enriched stage-0 test on `Tree (sig (k + 1))`: `LiftD` of `extBodiesD N k` along `readScoped (zeroK k)`. -/
def stage0D (N k : ℕ) (hkN : k < N) : TestD N k (Tree (sig (k + 1))) where
  r := stageRel k
  refl := fun _ _ _ _ _ _ _ _ _ => le_rfl
  R := LiftD N k (extBodiesD N k hkN) (readScoped (zeroK k))
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : PartK k (stageRel k) (LiftD N k (extBodiesD N k hkN) (readScoped (zeroK k))) P b w)
        {c} (bc : b ≤ c) (qc : q ≤ c) :
        PartK k (extBodiesD N k hkN).r (extBodiesD N k hkN).R (pair (readScoped (zeroK k)) G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' := (extBodiesD N k hkN).weaken d qc le_rfl
      refine ⟨_, l bc d', ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      refine ⟨_, ⟨g, hg, u, hu, rfl⟩, fun q' hq' f hf => ?_⟩
      have hmax : max c q' ≤ evalM k x := max_le hx hq'
      have hExt : ExtC k (max c q') g := extC_mono (d'.1 hg) (le_max_left c q')
      have hInc : IncK k (max c q') f := fun w hw => hf w ((le_max_right c q').trans hw)
      exact hle [] g (max c q') hmax hExt f hInc
    obtain ⟨b, bp, u, h⟩ := first
    refine (extBodiesD N k hkN).join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt w hw c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hw.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_genD hkN e c ht v hw
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- Uniform `m`-th enriched stage test on `Tree (sig (k + 1))` at level `k < N`. -/
def stageD (N k : ℕ) (hkN : k < N) : ℕ → {A : TestD N k (Tree (sig (k + 1))) // A.r = stageRel k}
  | 0 => ⟨stage0D N k hkN, rfl⟩
  | m + 1 => ⟨promoteD N k hkN (stageD N k hkN m).1 (algsK (k + 1)).i
      (stageRel k) (fun _ _ _ _ _ _ _ _ _ => le_rfl)
      (fun {x v w} h d => by
        rw [(stageD N k hkN m).2]
        intro ds c q hq hExt u hu
        exact h (d :: ds) c q hq hExt u hu), rfl⟩

abbrev stageTD (N k : ℕ) (hkN : k < N) (m : ℕ) : TestD N k (Tree (sig (k + 1))) :=
  (stageD N k hkN m).1

theorem stageTD_r (N k : ℕ) (hkN : k < N) (m : ℕ) : (stageTD N k hkN m).r = stageRel k :=
  (stageD N k hkN m).2

/-- Enriched multi-stage strength at level `k < N` over `(constD N, fsD N k)`. -/
def MultiStrongD (N k : ℕ) (hkN : k < N) (α : O) (T : Tree (sig (k + 1))) : Prop :=
  ∀ m : ℕ, (stageTD N k hkN m).R 0 α (one T)

theorem strongExtD_of_multiStrongD {N k : ℕ} {hkN : k < N} {α : O} {T : Tree (sig (k + 1))}
    (h : MultiStrongD N k hkN α T) : StrongExtD N k hkN α T :=
  h 0

theorem stageTD_cofinal_join {N k : ℕ} (hkN : k < N) :
    ∀ (m : ℕ) {p W : O} {Q : Fam (Tree (sig (k + 1)))} {w : ℕ → O} {H : ℕ → Fam (Tree (sig (k + 1)))},
      (∀ n, (stageTD N k hkN m).R p (w n) (H n)) →
      (∀ a, E a → p < a → a < ΩN (k + 1) → ∀ z < W, GenHull (constD N) (fsD N k) a z → ∃ n, z < w n) →
      (∀ (x : Tree (sig k)) (ds : List (Tree (sig (k + 1)))), ds.length = m →
        ∀ (c : C (sig k)) (q : O), p ≤ q → q ≤ evalM k x → ExtC k q c →
        ∀ (u : U (sig k)), IncK k q u → ∀ (v : Tree (sig (k + 1))), Q v →
        ∀ n : ℕ, ∃ h, H n h ∧ evalM k (evalStage k ds c u h x) ≤ evalM k (evalStage k ds c u v x)) →
      (stageTD N k hkN m).R p W Q
  | 0, p, W, Q, w, H, hH, hcof, hsel => by
    intro q v G pq dG
    constructor
    · rintro _ ⟨c, hc, T, _, rfl⟩
      exact extC_readScoped (dG.1 hc) T
    · intro q' v' G' qq' dG'
      have sub (n : ℕ) : PartK k (groundD N k).r (groundD N k).R
          (pair (fun g b => b g) G' (pair (readScoped (zeroK k)) G Q))
          q' (bill v' (bill v (w n))) := by
        refine ⟨_, (hH n pq dG).2 qq' dG', ?_⟩
        rintro x hx _ ⟨g, hg, _, ⟨c, hc, T, hT, rfl⟩, rfl⟩
        have hExt : ExtC k q' c := extC_mono (dG.1 hc) qq'
        have hInc : IncK k q' g := fun y hy => dG'.1 hg hy
        obtain ⟨h, hh, hle⟩ := hsel x [] rfl c q' (pq.trans qq') hx hExt g hInc T hT n
        exact ⟨_, ⟨g, hg, readScoped (zeroK k) c h, ⟨c, hc, h, hh, rfl⟩, rfl⟩, hle⟩
      refine (groundD N k).join ⟨q', le_rfl, _, sub 0⟩ ?_
      intro a e qa' ha_lt z hz cz
      rcases eq_zero_or_pos W with rfl | hWpos
      · have h0 : bill v 0 ≤ bill v (w 0) :=
          add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := w 0)))
        have h1 : bill v' (bill v 0) ≤ bill v' (bill v (w 0)) :=
          add_le_add le_rfl (opow_le_opow_right omega0_pos h0)
        exact ⟨q', qa', _, hz.trans_le h1, sub 0⟩
      · have hbvpos : 0 < bill v W := (opow_pos W omega0_pos).trans_le le_add_self
        obtain ⟨y₁, hy₁, cy₁, m₁⟩ := interpolate_genD hkN e cz hbvpos v' hz
        obtain ⟨y₂, hy₂, cy₂, m₂⟩ := interpolate_genD hkN e cy₁ hWpos v hy₁
        obtain ⟨n, hn⟩ := hcof a e ((pq.trans qq').trans_lt qa') ha_lt y₂ hy₂ cy₂
        have hle1 : y₂ + 1 ≤ w n := Order.add_one_le_of_lt hn
        have hle2 : y₁ + 1 ≤ bill v (w n) :=
          Order.add_one_le_of_lt (m₂.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hle1)))
        exact ⟨q', qa', _, m₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hle2)), sub n⟩
  | m + 1, p, W, Q, w, H, hH, hcof, hsel => by
    intro q v G pq dG
    refine stageTD_cofinal_join hkN m (w := fun n => bill v (w n))
      (H := fun n => pair (algsK (k + 1)).i G (H n))
      (fun n => hH n pq dG) ?_ ?_
    · intro a e qa ha_lt z hz cz
      rcases eq_zero_or_pos W with rfl | hWpos
      · exact ⟨0, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := w 0))))⟩
      · obtain ⟨y, hy, cy, m₁⟩ := interpolate_genD hkN e cz hWpos v hz
        obtain ⟨n, hn⟩ := hcof a e (pq.trans_lt qa) ha_lt y hy cy
        exact ⟨n, m₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hn)))⟩
    · rintro x ds hlen c q' hqq' hx hExt u hu _ ⟨d, hd, T, hT, rfl⟩ n
      obtain ⟨h, hh, hle⟩ := hsel x (d :: ds) (by simp [hlen]) c q' (pq.trans hqq') hx hExt u hu T hT n
      exact ⟨(algsK (k + 1)).i d h, ⟨d, hd, h, hh, rfl⟩, hle⟩

end EnrichedTestHierarchy

/-! ### Section 3: Unconditional Enriched Engine (`startD`, `boostD`, `towerD`, `top_enriched_input`) -/

section UnconditionalEnrichedEngine

private theorem algsK_b_lim_loc (k : ℕ) (c : C (sig k)) (v : ℕ → Tree (sig k)) (u : U (sig k)) (x : Tree (sig k)) :
    (algsK k).b c (.lim v) u x = .lim fun n => (algsK k).b c (v n) u x := by
  unfold algsK boundedAlgs; split <;> [rfl; (rw [Ready.alg]; rfl)]

private theorem algsK_b_suc_loc (k : ℕ) (c : C (sig k)) (y : Tree (sig k)) (u : U (sig k)) (x : Tree (sig k)) :
    (algsK k).b c (.s y) u x = .lim fun n => dy (fun e => (algsK k).b e y) c n u x := by
  unfold algsK boundedAlgs; split <;> [rfl; (rw [Ready.alg]; rfl)]

private theorem algsK_b_ask_loc (k : ℕ) (c : C (sig k)) (j : Fin (sig k).length)
    (f : (sig k).get j → Tree (sig k)) (u : U (sig k)) (x : Tree (sig k)) :
    (algsK k).b c (.ask j f) u x = .ask j fun z => (algsK k).b c (f z) u x := by
  unfold algsK boundedAlgs; split <;> [rfl; (rw [Ready.alg]; rfl)]

private theorem algsK_i_suc_loc (k : ℕ) (d t : Tree (sig k)) :
    (algsK k).i d (.s t) = .lim (dy (fun u => (algsK k).i u t) d) := by
  unfold algsK boundedAlgs; split <;> [rfl; (rw [Ready.alg]; rfl)]

private theorem innerAlgK_i_lim_loc (k : ℕ) (d : Tree (sig (k + 1))) (f : ℕ → Tree (sig (k + 1))) :
    (innerAlgK k).i d (.lim f) = .lim fun n => (innerAlgK k).i d (f n) := by
  unfold innerAlgK boundedAlgs; split <;> [rfl; (rw [Ready.alg]; rfl)]

private theorem innerAlgK_i_suc_loc (k : ℕ) (d t : Tree (sig (k + 1))) :
    (innerAlgK k).i d (.s t) = .lim (dy (fun u => (innerAlgK k).i u t) d) := by
  unfold innerAlgK boundedAlgs; split <;> [rfl; (rw [Ready.alg]; rfl)]

private theorem innerAlgK_i_ask_loc (k : ℕ) (d : Tree (sig (k + 1))) (j : Fin (sig (k + 1)).length)
    (f : (sig (k + 1)).get j → Tree (sig (k + 1))) :
    (innerAlgK k).i d (.ask j f) = .ask j fun z => (innerAlgK k).i d (f z) := by
  unfold innerAlgK boundedAlgs; split <;> [rfl; (rw [Ready.alg]; rfl)]

/-- Enriched transfinite iteration of `(algsK k).b` on `extBodiesD N k hkN`. -/
theorem nodesD_extBodies {N k : ℕ} (hkN : k < N) (i : O) {p t : O} {P : Fam (C (sig k))}
    (d : (extBodiesD N k hkN).R p t P) :
    (extBodiesD N k hkN).R p (t + ω ^ i) (pair (algsK k).b P (aboveK k i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]
    constructor
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extC_algsK_b (d.1 hc) y
    · have hnodeB : LiftD N k (groundD N k) (fun g b => b g) p (t + 1) (pair nodeB P (one .z)) := by
        have hstep := riseD (groundD N k) (fun g (b : C (sig k)) => b g) (fun c => nodeB c .z)
          (fun x g b n => by
            change evalM k (dy b g (n + 1) x) ≤ evalM k (nodeB b .z g x)
            rw [nodeB, evalM_lim_tree]
            exact Ordinal.le_iSup (fun m => evalM k (dy b g (m + 1) x)) n) d.2
        intro q v G pq dG
        apply (groundD N k).project (hstep pq dG)
        rintro x _ _ ⟨g, hg, _, ⟨c, hc, _, rfl, rfl⟩, rfl⟩
        exact ⟨_, ⟨g, hg, nodeB c .z, ⟨c, hc, rfl⟩, rfl⟩, le_rfl⟩
      intro q v G pq dG
      apply (groundD N k).project (hnodeB pq dG)
      rintro x hx _ ⟨g, hg, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, nodeB c .z, ⟨c, hc, .z, rfl, rfl⟩, rfl⟩,
        evalM_nodeB_zero_le_algsK_b (d.1 hc) pq y (fun w hw => dG.1 hg hw) hx⟩
  | add_one i ih =>
    rw [opow_add_one]
    constructor
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extC_algsK_b (d.1 hc) y
    · have aux (j : ℕ) : ∃ H, (extBodiesD N k hkN).R p (t + ω ^ i * (j : O)) H ∧
          ∀ c, P c → ∀ y, aboveK k i y → H ((fun e => (algsK k).b e y)^[j] c) := by
        induction j with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, add_zero]
          exact ⟨P, d, fun _ hc _ _ => hc⟩
        | succ j ihj =>
          obtain ⟨H, rH, hH⟩ := ihj
          rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
          refine ⟨_, ih rH, fun c hc y hy => ?_⟩
          rw [Function.iterate_succ_apply']
          exact ⟨_, hH c hc y hy, y, hy, rfl⟩
      intro q v G pq dG
      have sub (n : ℕ) : PartK k (groundD N k).r (groundD N k).R
          (pair (fun g b => b g) G (pair (algsK k).b P (aboveK k (i + 1))))
          q (bill v (t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O))) := by
        obtain ⟨H, rH, hH⟩ := aux (2 ^ (n + 1))
        refine ⟨_, rH.2 pq dG, ?_⟩
        rintro x _ _ ⟨g, hg, _, ⟨c, hc, y, hy, rfl⟩, rfl⟩
        have hk : i < evalM k y := lt_of_lt_of_le (lt_add_one i) hy
        clear hy
        have hfind : ∃ w, aboveK k i w ∧
            evalM k (dy (fun e => (algsK k).b e w) c (n + 1) g x) ≤ evalM k ((algsK k).b c y g x) := by
          induction y with
          | z =>
            rw [evalM_zero_tree] at hk
            exact False.elim ((not_lt_of_ge (zero_le (a := i))) hk)
          | s y =>
            rw [evalM_succ_tree] at hk
            refine ⟨y, Order.lt_add_one_iff.mp hk, ?_⟩
            rw [algsK_b_suc_loc, evalM_lim_tree]
            exact Ordinal.le_iSup (fun m => evalM k (dy (fun e => (algsK k).b e y) c (m + 1) g x)) n
          | lim f ihf =>
            rw [evalM_lim_tree] at hk
            obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hk
            obtain ⟨w, hw, hle⟩ := ihf (b + 1) hb
            refine ⟨w, hw, hle.trans ?_⟩
            rw [algsK_b_lim_loc, evalM_lim_tree]
            exact Ordinal.le_iSup (fun m => evalM k ((algsK k).b c (f (m + 1)) g x)) b
          | ask j f ihf =>
            cases k with
            | zero => exact absurd j.isLt (by simp [sig])
            | succ k' =>
              rw [evalM_ask_tree] at hk
              obtain ⟨α, hα⟩ := Ordinal.lt_iSup_iff.mp hk
              haveI : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} :=
                nonempty_above_evalM j.val α.val α.2
              obtain ⟨y₀, hy₀⟩ := csInf_mem (Set.range_nonempty
                fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
                  evalM (k' + 1) ((algsK (k' + 1)).b c (f (treeToSlot j y.val)) g x))
              have hi_y₀ : i < evalM (k' + 1) (f (treeToSlot j y₀.val)) :=
                lt_of_lt_of_le hα (ciInf_le (OrderBot.bddBelow _) y₀)
              obtain ⟨w, hw, hle⟩ := ihf (treeToSlot j y₀.val) hi_y₀
              refine ⟨w, hw, hle.trans ?_⟩
              rw [algsK_b_ask_loc, evalM_ask_tree]
              have hinf : evalM (k' + 1) ((algsK (k' + 1)).b c (f (treeToSlot j y₀.val)) g x) =
                  ⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                    evalM (k' + 1) ((algsK (k' + 1)).b c (f (treeToSlot j y.val)) g x) := hy₀
              rw [hinf]
              exact Ordinal.le_iSup
                (fun β : Set.Iio (ΩN (j.val + 1)) =>
                  ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                    evalM (k' + 1) ((algsK (k' + 1)).b c (f (treeToSlot j y.val)) g x)) α
        obtain ⟨w, hw, hle⟩ := hfind
        exact ⟨_, ⟨g, hg, dy (fun e => (algsK k).b e w) c (n + 1), hH c hc w hw, rfl⟩, hle⟩
      refine (groundD N k).join ⟨q, le_rfl, _, sub 0⟩ ?_
      intro a e qa _ z hz c
      have htpos : 0 < t + ω ^ i * ω :=
        (mul_pos (opow_pos i omega0_pos) omega0_pos).trans_le le_add_self
      obtain ⟨y, hy, _, m⟩ := interpolate_genD hkN e c htpos v hz
      have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
      obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hy
      have hn' : y + 1 ≤ t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O) := by
        have hlt : y < t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O) :=
          hn.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
        exact Order.add_one_le_of_lt hlt
      exact ⟨q, qa, _, m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hn')), sub n⟩
  | limit i li ih =>
    have sub (j : O) (u : j < i) : PartK k (extBodiesD N k hkN).r (extBodiesD N k hkN).R
        (pair (algsK k).b P (aboveK k i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨c, hc, y, hy, rfl⟩
      exact ⟨_, ⟨c, hc, y, u.le.trans hy, rfl⟩, (extBodiesD N k hkN).refl x _⟩
    refine (extBodiesD N k hkN).join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

/-- Uniform enriched `.z` strength at all levels `k < N`. -/
theorem strongExtD_zero {N k : ℕ} (hkN : k < N) :
    StrongExtD N k hkN (ΩN (k + 1)) .z := by
  intro q v G _ d
  have sub (i : O) (l : q ≤ i) : PartK k (extBodiesD N k hkN).r (extBodiesD N k hkN).R
      (pair (readScoped (zeroK k)) G (one .z)) i (v + ω ^ i) := by
    refine ⟨_, nodesD_extBodies hkN i ((extBodiesD N k hkN).weaken d l le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ => le_rfl⟩
  refine (extBodiesD N k hkN).join ⟨q, le_rfl, _, sub q le_rfl⟩ ?_
  intro a e qa _ z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_genD hkN e c (omegaN_pos (k + 1)) v hz
  have ya : y + 1 < a := plus e (oldHull_genD hkN e hy fy) (big e)
  exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

/-- Enriched transfinite iteration of `(innerAlgK k).i · (weaken ·)` at every stage `m : ℕ`. -/
theorem nodesD_stageTD {N k : ℕ} (hkN : k < N) (m : ℕ) (i : O) {p t : O}
    {P : Fam (Tree (sig (k + 1)))} (d : (stageTD N k hkN m).R p t P) :
    (stageTD N k hkN m).R p (t + ω ^ i)
      (pair (fun a (y : Tree (sig k)) => (innerAlgK k).i a (weaken y)) P (aboveK k i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]
    have hr : (stageTD N k hkN m).R p (t + 1) (fun v => ∃ a, P a ∧ v = .s a) := by
      cases m with
      | zero =>
        exact riseD (extBodiesD N k hkN) (readScoped (zeroK k)) Tree.s
          (fun x c b n q' hq' u hu => by
            rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
            rw [evalM_lim_tree]
            exact Ordinal.le_iSup (fun j => evalM k (dy (fun e => readScoped (zeroK k) e b) c (j + 1) u x)) n)
          d
      | succ m =>
        exact riseD (stageTD N k hkN m) (algsK (k + 1)).i Tree.s
          (fun x a b n => by
            rw [stageTD_r]
            intro ds c q' hq' hc u hu
            rw [algsK_i_suc_loc, evalStage_lim, evalM_lim_tree]
            exact Ordinal.le_iSup
              (fun j => evalM k (evalStage k ds c u (dy (fun e => (algsK (k + 1)).i e b) a (j + 1)) x)) n)
          d
    apply (stageTD N k hkN m).project hr
    rintro x _ _ ⟨a, ha, y, _, rfl⟩
    refine ⟨.s a, ⟨a, ha, rfl⟩, ?_⟩
    rw [stageTD_r]
    intro ds c q' hq' hc u hu
    exact evalM_evalStage_succ_le_innerAlgK_i ds hq' hc hu a (weaken y)
  | add_one i ih =>
    rw [opow_add_one]
    have aux (j : ℕ) : ∃ H, (stageTD N k hkN m).R p (t + ω ^ i * (j : O)) H ∧
        ∀ a, P a → ∀ y, aboveK k i y →
          H ((fun e => (innerAlgK k).i e (weaken y))^[j] a) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨P, d, fun _ ha _ _ => ha⟩
      | succ j ihj =>
        obtain ⟨H, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, ih rH, fun a ha y hy => ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨_, hH a ha y hy, y, hy, rfl⟩
    let w : ℕ → O := fun n => t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O)
    let H : ℕ → Fam (Tree (sig (k + 1))) := fun n => (aux (2 ^ (n + 1))).choose
    have hH : ∀ n, (stageTD N k hkN m).R p (w n) (H n) := fun n => (aux (2 ^ (n + 1))).choose_spec.1
    have hHmem : ∀ n a, P a → ∀ y, aboveK k i y →
        H n (dy (fun e => (innerAlgK k).i e (weaken y)) a (n + 1)) :=
      fun n a ha y hy => (aux (2 ^ (n + 1))).choose_spec.2 a ha y hy
    refine stageTD_cofinal_join hkN m hH ?_ ?_
    · intro a _ _ _ z hz _
      have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
      obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
      exact ⟨j, hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))⟩
    · rintro x ds _ c q' _ _ _ u _ _ ⟨a, ha, y, hy, rfl⟩ n
      have hk : i < evalM k y := lt_of_lt_of_le (lt_add_one i) hy
      clear hy
      have hfind : ∃ v, aboveK k i v ∧
          evalM k (evalStage k ds c u (dy (fun e => (innerAlgK k).i e (weaken v)) a (n + 1)) x) ≤
          evalM k (evalStage k ds c u ((innerAlgK k).i a (weaken y)) x) := by
        induction y with
        | z =>
          rw [evalM_zero_tree] at hk
          exact False.elim ((not_lt_of_ge (zero_le (a := i))) hk)
        | s y =>
          rw [evalM_succ_tree] at hk
          refine ⟨y, Order.lt_add_one_iff.mp hk, ?_⟩
          have hw : (weaken (.s y) : Tree (sig (k + 1))) = Tree.s (weaken y : Tree (sig (k + 1))) := rfl
          rw [hw]
          erw [innerAlgK_i_suc_loc]
          rw [evalStage_lim, evalM_lim_tree]
          exact Ordinal.le_iSup
            (fun j => evalM k (evalStage k ds c u (dy (fun e => (innerAlgK k).i e (weaken y)) a (j + 1)) x)) n
        | lim f ihf =>
          rw [evalM_lim_tree] at hk
          obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hk
          obtain ⟨v, hv, hle⟩ := ihf (b + 1) hb
          refine ⟨v, hv, hle.trans ?_⟩
          have hw : (weaken (.lim f) : Tree (sig (k + 1))) =
              Tree.lim (fun j => (weaken (f j) : Tree (sig (k + 1)))) := rfl
          rw [hw]
          erw [innerAlgK_i_lim_loc]
          rw [evalStage_lim, evalM_lim_tree]
          exact Ordinal.le_iSup
            (fun j => evalM k (evalStage k ds c u ((innerAlgK k).i a (weaken (f (j + 1)))) x)) b
        | ask j f ihf =>
          cases k with
          | zero => exact absurd j.isLt (by simp [sig])
          | succ k' =>
            rw [evalM_ask_tree] at hk
            obtain ⟨α, hα⟩ := Ordinal.lt_iSup_iff.mp hk
            haveI : Nonempty {t : Tree (sig j.val) // α.val ≤ evalM j.val t} :=
              nonempty_above_evalM j.val α.val α.2
            obtain ⟨y₀, hy₀⟩ := csInf_mem (Set.range_nonempty
              fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
                evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y.val)))) x))
            have hi_y₀ : i < evalM (k' + 1) (f (treeToSlot j y₀.val)) :=
              lt_of_lt_of_le hα (ciInf_le (OrderBot.bddBelow _) y₀)
            obtain ⟨v, hv, hle⟩ := ihf (treeToSlot j y₀.val) hi_y₀
            refine ⟨v, hv, hle.trans ?_⟩
            have hw : (weaken (.ask j f) : Tree (sig (k' + 1 + 1))) =
                Tree.ask (oldSlot j) (fun z => (weaken (f (cast (oldSlot_get j) z)) : Tree (sig (k' + 1 + 1)))) := rfl
            rw [hw]
            erw [innerAlgK_i_ask_loc]
            rw [evalStage_ask_old, evalM_ask_tree]
            have hcast : ∀ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                cast (oldSlot_get j) (cast (oldSlot_get j).symm (treeToSlot j y.val)) = treeToSlot j y.val :=
              fun y => cast_cast _ _ _
            have hinf : evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y₀.val)))) x) =
                ⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y.val)))) x) := hy₀
            have hfun : (fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
                evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (cast (oldSlot_get j) (cast (oldSlot_get j).symm (treeToSlot j y.val)))))) x)) =
                (fun y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t} =>
                evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y.val)))) x)) := by
              funext y; rw [hcast y]
            have hstep : evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (treeToSlot j y₀.val)))) x) ≤
                ⨅ y : {t : Tree (sig j.val) // α.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (cast (oldSlot_get j) (cast (oldSlot_get j).symm (treeToSlot j y.val)))))) x) := by
              rw [hfun, hinf]
            exact hstep.trans (Ordinal.le_iSup
              (fun β : Set.Iio (ΩN (j.val + 1)) =>
                ⨅ y : {t : Tree (sig j.val) // β.val ≤ evalM j.val t},
                  evalM (k' + 1) (evalStage (k' + 1) ds c u ((innerAlgK (k' + 1)).i a (weaken (f (cast (oldSlot_get j) (cast (oldSlot_get j).symm (treeToSlot j y.val)))))) x)) α)
      obtain ⟨v, hv, hle⟩ := hfind
      exact ⟨dy (fun e => (innerAlgK k).i e (weaken v)) a (n + 1), hHmem n a ha v hv, hle⟩
  | limit i li ih =>
    have sub (j : O) (u : j < i) : PartK k (stageTD N k hkN m).r (stageTD N k hkN m).R
        (pair (fun a (y : Tree (sig k)) => (innerAlgK k).i a (weaken y)) P (aboveK k i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨a, ha, y, hy, rfl⟩
      exact ⟨_, ⟨a, ha, y, u.le.trans hy, rfl⟩, (stageTD N k hkN m).refl x _⟩
    refine (stageTD N k hkN m).join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

/-- Enriched `startD`: `.z` has `MultiStrongD N k hkN (ΩN (k + 1)) .z` at every level `k < N`. -/
theorem startD {N k : ℕ} (hkN : k < N) :
    MultiStrongD N k hkN (ΩN (k + 1)) .z := by
  intro m
  cases m with
  | zero => exact strongExtD_zero hkN
  | succ m =>
    intro q v G _ d
    have sub (i : O) (l : q ≤ i) : PartK k (stageTD N k hkN m).r (stageTD N k hkN m).R
        (pair (algsK (k + 1)).i G (one .z)) i (v + ω ^ i) := by
      refine ⟨_, nodesD_stageTD hkN m i ((stageTD N k hkN m).weaken d l le_rfl), ?_⟩
      rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
      rw [stageTD_r]
      intro ds c _ _ _ u _
      rw [evalStage_algsK_i_zero]
    refine (stageTD N k hkN m).join ⟨q, le_rfl, _, sub q le_rfl⟩ ?_
    intro a e qa _ z hz c
    obtain ⟨y, hy, fy, b⟩ := interpolate_genD hkN e c (omegaN_pos (k + 1)) v hz
    have ya : y + 1 < a := plus e (oldHull_genD hkN e hy fy) (big e)
    exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
      (le_max_right ..))), sub _ (le_max_left ..)⟩

/-- Enriched `boostD`: self-application `seedK (k + 1)` boosts `MultiStrongD t u` to `bill t t`. -/
theorem boostD {N k : ℕ} {hkN : k < N} {t : O} {u : Tree (sig (k + 1))}
    (d : MultiStrongD N k hkN t u) : MultiStrongD N k hkN (bill t t) (seedK (k + 1) u) := by
  intro m
  apply (stageTD N k hkN m).project (d (m + 1) le_rfl (d m))
  rintro x _ _ rfl
  exact ⟨_, ⟨u, rfl, u, rfl, rfl⟩, (stageTD N k hkN m).refl x _⟩

private theorem dyadic_bill_cofinal_nfp_loc (t : O) {z : O}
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
      exact add_le_add le_rfl (one_le_of_pos (opow_pos _ omega0_pos))
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
      exact (opow_le_opow_right omega0_pos ih).trans le_add_self
  have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  exact hm.trans ((hinc.monotone hlt.le).trans (hb n))

/-- Enriched `towerD`: `nodeF (seedK (k + 1)) .z` boosts `MultiStrongD t u` to `nfp (ω^·) (t + 1)`. -/
theorem towerD {N k : ℕ} {hkN : k < N} {t : O} {u : Tree (sig (k + 1))}
    (d : MultiStrongD N k hkN t u) :
    MultiStrongD N k hkN (Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) (nodeF (seedK (k + 1)) .z u) := by
  let f : O → O := fun s => bill s s
  have hiter : ∀ j : ℕ, MultiStrongD N k hkN (f^[j] t) ((seedK (k + 1))^[j] u) := by
    intro j
    induction j with
    | zero => exact d
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact boostD ih
  intro m
  have sub (n : ℕ) : PartK k (stageTD N k hkN m).r (stageTD N k hkN m).R
      (one (nodeF (seedK (k + 1)) .z u)) 0 (f^[2 ^ (n + 1)] t) := by
    refine ⟨_, hiter (2 ^ (n + 1)) m, ?_⟩
    rintro x _ _ rfl
    refine ⟨dy (seedK (k + 1)) u (n + 1), rfl, ?_⟩
    rw [stageTD_r]
    intro ds c _ _ _ g _
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c g (dy (seedK (k + 1)) u (j + 1)) x)) n
  refine (stageTD N k hkN m).join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨n, hn⟩ := dyadic_bill_cofinal_nfp_loc t hz
  exact ⟨0, pa, _, hn, sub n⟩

/-- Uniform enriched epsilon strength for `pendingK (k + 1) n .z` at every level `k < N`. -/
theorem multiStrongD_pendingK_eps {N k : ℕ} (hkN : k < N) (n : ℕ) :
    MultiStrongD N k hkN (ε_ (ΩN (k + 1) + 1)) (pendingK (k + 1) n .z) := by
  have h1 : MultiStrongD N k hkN (ε_ (ΩN (k + 1) + 1)) (nodeF (seedK (k + 1)) .z .z) := by
    rw [epsilon_omegaN_succ_add_one k]
    exact towerD (startD hkN)
  intro m
  apply (stageTD N k hkN m).project (h1 m)
  rintro x _ _ rfl
  refine ⟨_, rfl, ?_⟩
  rw [stageTD_r]
  exact stageRel_nodeF_seedK_le_pendingK k n x .z

/-- Unconditional top-level enriched `capN (N + 1)` strength for every `N, n : ℕ`. -/
theorem multiStrongD_top_capN (N n : ℕ) :
    MultiStrongD (N + 1) N (Nat.lt_succ_self N) (capN (N + 1)) (pendingK (N + 1) n .z) := by
  have hcap : capN (N + 1) = ε_ (ΩN (N + 1) + 1) := by simp [capN, baseN]
  rw [hcap]
  exact multiStrongD_pendingK_eps (N := N + 1) (k := N) (Nat.lt_succ_self N) n

/-- **Unconditional top-level enriched `nfp (ω^·) (capN (N + 1) + 1)` strength** at
`pendingK (N + 1) 1 .z`, for every `N : ℕ`. -/
theorem multiStrongD_top_nextEps (N : ℕ) :
    MultiStrongD (N + 1) N (Nat.lt_succ_self N)
      (Ordinal.nfp (fun x : O => ω ^ x) (capN (N + 1) + 1)) (pendingK (N + 1) 1 .z) := by
  have h1 := towerD (multiStrongD_top_capN N 0)
  intro m
  apply (stageTD (N + 1) N (Nat.lt_succ_self N) m).project (h1 m)
  rintro x _ _ rfl
  refine ⟨_, rfl, ?_⟩
  rw [stageTD_r]
  exact stageRel_nodeF_seedK_pendingK_le_succ N 0 x

/-- Every finite multiple `capN N * m` lies strictly below `Ordinal.nfp (ω^·) (capN N + 1)`. -/
theorem capN_mul_nat_lt_nfp (N m : ℕ) :
    capN N * (m : O) < Ordinal.nfp (fun x : O => ω ^ x) (capN N + 1) := by
  have hE : (ω : O) ^ capN N = capN N := capN_E N
  have hpos : (0 : O) < capN N := ep hE
  have h1 : capN N * (m : O) < capN N * ω :=
    (isNormal_mul_right hpos).strictMono (Ordinal.natCast_lt_omega0 m)
  have h2 : capN N * ω = (ω : O) ^ (capN N + 1) := by
    rw [Ordinal.opow_add, Ordinal.opow_one, hE]
  have h3 : (ω : O) ^ (capN N + 1) ≤ Ordinal.nfp (fun x : O => ω ^ x) (capN N + 1) := by
    simpa [Ordinal.nfp, Ordinal.nfpFamily] using
      Ordinal.le_iSup (fun l : List Unit => List.foldr (fun _ (x : O) => ω ^ x) (capN N + 1) l) [()]
  exact (h1.trans_eq h2).trans_le h3

/-- **Unconditional Top-Level Enriched Input for ALL `N, m : ℕ`:**
`MultiStrongD (N + 1) N _ (capN (N + 1) * m) (pendingK (N + 1) 1 .z)`. -/
theorem multiStrongD_top_capN_mul (N m : ℕ) :
    MultiStrongD (N + 1) N (Nat.lt_succ_self N) (capN (N + 1) * (m : O)) (pendingK (N + 1) 1 .z) := by
  have htop := multiStrongD_top_nextEps N
  have hle : capN (N + 1) * (m : O) ≤ Ordinal.nfp (fun x : O => ω ^ x) (capN (N + 1) + 1) :=
    (capN_mul_nat_lt_nfp (N + 1) m).le
  intro r
  exact (stageTD (N + 1) N (Nat.lt_succ_self N) r).weaken (htop r) le_rfl hle

/-- **Canonical Top-Level Enriched Input (`m = N + 2` for level `N + 1`):**
the exact top-level starting point for `nestD (N + 1) 0 (capN (N + 1) * (N + 2))`. -/
theorem top_enriched_input (N : ℕ) :
    MultiStrongD (N + 1) N (Nat.lt_succ_self N)
      (capN (N + 1) * ((N + 2 : ℕ) : O)) (pendingK (N + 1) 1 .z) :=
  multiStrongD_top_capN_mul N (N + 2)

end UnconditionalEnrichedEngine

/-! ### Section 4: Enriched `TopBridgeD`, `TransferD` Uniform `N ≥ 2` Reduction, Depth Constraint, and `strMD` -/

section EnrichedTransferAndStrMD

/-- **Enriched Top Bridge at `(N, n)`:** level-0 enriched strength `nestD N 1 (capN N * (N + 1))`
for `pendingK 1 n .z`. Unlike the plain `TopBridge` (which needed intermediate hull-upgrades
across levels), `TopBridgeD` connects directly to `ConeDownUniformLower.collapse_absorption_level`. -/
def TopBridgeD (N n : ℕ) (hN : 1 ≤ N) : Prop :=
  MultiStrongD N 0 (by omega) (nestD N 1 (capN N * ((N + 1 : ℕ) : O))) (pendingK 1 n .z)

/-- **Uniform `N ≥ 1` Level Domination from `TopBridgeD`:**
`TopBridgeD N n hN → L N < H (n + 2)` (and `L N < fundamentalGain (n + 2)`). -/
theorem topBridgeD_level {N n : ℕ} (hN : 1 ≤ N) (h : TopBridgeD N n hN) :
    L N < H (n + 2) := by
  have h0 : 0 < N := by omega
  have horb := strongExtD_reflect_at h0 (strongExtD_of_multiStrongD h) .z
  have hmul : capN N * ((N + 1 : ℕ) : O) = capN N * ((N - 0 : ℕ) : O) + capN N := by
    simp only [Nat.sub_zero, Nat.cast_succ, mul_add_one]
  have hrefD : GenReflect (constD N) (fsD N 0)
      (evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z))
      (nestD N (0 + 1) (capN N * ((N - 0 : ℕ) : O) + capN N)) := by
    simpa only [hmul, Nat.zero_add] using horb.2
  have hrefN : GenReflect [baseN N] (fsN N 0)
      (evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z)) (capN N) :=
    collapse_absorption_level hN h0 le_rfl (evalM_lt_omegaN_succ 0 _) hrefD
  have hgt0 : baseN 0 < evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
    simpa [baseN, evalM_zero_tree] using horb.1
  have h1 : L N ≤ psiN N 0 (capN N) := index_level_le_psiN hN
  have h2 : psiN N 0 (capN N) ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) :=
    genPsi_le hgt0 hrefN
  have h3 : evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) < H (n + 2) := by
    simpa only [evalM_zero_level] using evalM_nodeF_pendingK_lt_fundamentalTree n
  exact (h1.trans h2).trans_lt h3

/-- **Exact depth constraint on `TopBridgeD`:** combining `topBridgeD_level` with the proved
`Up` bound `H (n + 2) < L (2 ^ (n + 3) + 1)` forces `N ≤ 2 ^ (n + 3)`. -/
theorem topBridgeD_depth {N n : ℕ} (hN : 1 ≤ N) (h : TopBridgeD N n hN) :
    N ≤ 2 ^ (n + 3) := by
  have h1 : L N < H (n + 2) := topBridgeD_level hN h
  have h2 : H (n + 2) < L (2 ^ (n + 2 + 1) + 1) :=
    ConeUpBuchholzBound.fundamentalTree_height_lt_index_level (n + 2)
  have h3 : N < 2 ^ (n + 2 + 1) + 1 :=
    ConeBuchholzLevels.index_level_strictMono.lt_iff_lt.mp (h1.trans h2)
  have e : n + 2 + 1 = n + 3 := by omega
  rw [e] at h3
  omega

/-- For each fixed depth `n`, `TopBridgeD N n` fails at every `N > 2 ^ (n + 3)`. -/
theorem not_topBridgeD_of_large {N n : ℕ} (hN : 1 ≤ N) (hlarge : 2 ^ (n + 3) < N) :
    ¬ TopBridgeD N n hN :=
  fun h => absurd (topBridgeD_depth hN h) (by omega)

/-- **Uniform One-Step Enriched Strength Transfer (`TransferD`):**
for any `N` and `k + 1 < N`, level-`(k + 1)` enriched strength `γ` of `pendingK (k + 2) n .z`
transfers across one `readScoped (zeroK (k + 1)) (muK (k + 1))` collapse to level-`k` enriched
strength `psiD N (k + 1) γ` of `pendingK (k + 1) (n + 1) .z`. -/
def TransferD (N k : ℕ) (hk : k + 1 < N) : Prop :=
  ∀ (n : ℕ) (γ : O), MultiStrongD N (k + 1) hk γ (pendingK (k + 2) n .z) →
    MultiStrongD N k (by omega) (psiD N (k + 1) γ) (pendingK (k + 1) (n + 1) .z)

/-- **Uniform `(N + 1)`-Level Enriched Collapse Descent:**
given `TransferD (N + 1) k` for all `k + 1 < N + 1`, any top-level enriched strength `γ` at
`pendingK (N + 1) n₀ .z` descends `N - k` steps to `nestD (N + 1) (k + 1) γ` at
`pendingK (k + 1) (n₀ + (N - k)) .z`, for every `k < N + 1`. -/
theorem descentD_of_transferD {N : ℕ}
    (hTr : ∀ k (hk : k + 1 < N + 1), TransferD (N + 1) k hk)
    {n₀ : ℕ} {γ : O}
    (htop : MultiStrongD (N + 1) N (Nat.lt_succ_self N) γ (pendingK (N + 1) n₀ .z)) :
    ∀ k : ℕ, (hk : k < N + 1) →
      MultiStrongD (N + 1) k hk (nestD (N + 1) (k + 1) γ)
        (pendingK (k + 1) (n₀ + (N - k)) .z) := by
  have aux : ∀ d : ℕ, ∀ k : ℕ, (hk : k < N + 1) → N - k = d →
      MultiStrongD (N + 1) k hk (nestD (N + 1) (k + 1) γ)
        (pendingK (k + 1) (n₀ + d) .z) := by
    intro d
    induction d with
    | zero =>
      intro k hk hkd
      have hkN : k = N := by omega
      subst hkN
      have hnest : nestD (k + 1) (k + 1) γ = γ := nestD_of_ge (le_refl (k + 1)) γ
      simpa only [Nat.add_zero, hnest] using htop
    | succ d ih =>
      intro k hk hkd
      have hk1 : k + 1 < N + 1 := by omega
      have hprev := ih (k + 1) hk1 (by omega)
      have hstep := hTr k hk1 (n₀ + d) (nestD (N + 1) (k + 2) γ) hprev
      have hnest : psiD (N + 1) (k + 1) (nestD (N + 1) (k + 2) γ) = nestD (N + 1) (k + 1) γ :=
        (nestD_of_lt hk1 γ).symm
      rw [hnest] at hstep
      simpa only [Nat.add_assoc] using hstep
  intro k hk
  exact aux (N - k) k hk rfl

/-- **Main Uniform `N ≥ 1` Level Theorem (including all `N ≥ 3`):**
`∀ k < N - 1, TransferD N k` implies `TopBridgeD N N hN` and **`L N < H (N + 2)`**
(with depth `n = N`, satisfying `N ≤ 2 ^ (N + 3)` for every `N ≥ 1`). -/
theorem level_N_of_transferD {N : ℕ} (hN : 1 ≤ N)
    (hTr : ∀ k (hk : k + 1 < N), TransferD N k hk) :
    TopBridgeD N N hN ∧ L N < H (N + 2) ∧ L N < fundamentalGain (N + 2) := by
  cases N with
  | zero => omega
  | succ M =>
    have hdesc := descentD_of_transferD hTr (top_enriched_input M) 0 (Nat.zero_lt_succ M)
    have hbridge : TopBridgeD (M + 1) (M + 1) hN := by
      unfold TopBridgeD
      simpa only [Nat.sub_zero, Nat.add_comm 1 M] using hdesc
    have hH : L (M + 1) < H (M + 1 + 2) := topBridgeD_level hN hbridge
    exact ⟨hbridge, hH, (lt_height_iff_lt_gain (M + 1) (M + 1 + 2)).1 hH⟩

/-- **Full `CONE` Down Reduction in the Enriched Hull:**
uniform one-step enriched transfer `TransferD` for all `N ≥ 2` and `k + 1 < N` implies
`Down` (`O ≤ Bheight`). -/
theorem down_of_transferD
    (hTr : ∀ N : ℕ, 2 ≤ N → ∀ k (hk : k + 1 < N), TransferD N k hk) :
    Down :=
  down_iff_levels.2 fun N hN =>
    ⟨N + 2, (level_N_of_transferD (by omega) (hTr N hN)).2.1⟩

/-- Full named `B = O` rank theorem from uniform `TransferD`. -/
theorem hasRankRaw_bo_O_of_transferD
    (hTr : ∀ N : ℕ, 2 ≤ N → ∀ k (hk : k + 1 < N), TransferD N k hk) :
    HasRankRaw LogicUnity.Lanes.AstraA.Named.bo DotBuchholzReference.O :=
  down_iff_bo.1 (down_of_transferD hTr)

/-! #### Enriched Supremum Strength Functional `strMD` -/

/-- Enriched supremum strength below `ΩN (k + 2)` of a level-`(k + 1)` tree `T`. -/
noncomputable def strMD (N k : ℕ) (hkN : k < N) (T : Tree (sig (k + 1))) : O :=
  ⨆ α : {α : Set.Iio (ΩN (k + 2)) // MultiStrongD N k hkN α.val T}, α.val.val

theorem multiStrongD_omegaN_all {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    MultiStrongD N k hkN (ΩN (k + 1)) T := by
  intro m
  apply (stageTD N k hkN m).project (startD hkN m)
  rintro x _ v h
  cases h
  refine ⟨.z, rfl, ?_⟩
  rw [stageTD_r]
  exact stageRel_zero_le k x T

theorem strMD_le_omegaN {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    strMD N k hkN T ≤ ΩN (k + 2) :=
  Ordinal.iSup_le fun α => α.val.2.le

theorem omegaN_succ_le_strMD {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    ΩN (k + 1) ≤ strMD N k hkN T :=
  Ordinal.le_iSup
    (fun α : {α : Set.Iio (ΩN (k + 2)) // MultiStrongD N k hkN α.val T} => α.val.val)
    ⟨⟨ΩN (k + 1), omegaN_strictMono (Nat.lt_succ_self (k + 1))⟩, multiStrongD_omegaN_all hkN T⟩

/-- **Supremum Closure of `MultiStrongD`:** every `T` achieves its enriched supremum strength
`strMD N k hkN T`. -/
theorem multiStrongD_strMD {N k : ℕ} (hkN : k < N) (T : Tree (sig (k + 1))) :
    MultiStrongD N k hkN (strMD N k hkN T) T := by
  intro m
  have hpart0 : PartK k (stageTD N k hkN m).r (stageTD N k hkN m).R (one T) 0 (ΩN (k + 1)) :=
    ⟨one T, multiStrongD_omegaN_all hkN T m, fun x _ v hv => ⟨v, hv, (stageTD N k hkN m).refl x v⟩⟩
  refine (stageTD N k hkN m).join ⟨0, le_rfl, ΩN (k + 1), hpart0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨α, hα⟩ := Ordinal.lt_iSup_iff.mp hz
  exact ⟨0, pa, α.val.val, hα, ⟨one T, α.2 m, fun x _ v hv => ⟨v, hv, (stageTD N k hkN m).refl x v⟩⟩⟩

/-- Exact `< ΩN (k + 2)` characterization of `MultiStrongD` via `strMD`. -/
theorem multiStrongD_iff_le_strMD {N k : ℕ} (hkN : k < N) {α : O}
    (hα : α < ΩN (k + 2)) (T : Tree (sig (k + 1))) :
    MultiStrongD N k hkN α T ↔ α ≤ strMD N k hkN T := by
  constructor
  · intro h
    exact Ordinal.le_iSup
      (fun β : {β : Set.Iio (ΩN (k + 2)) // MultiStrongD N k hkN β.val T} => β.val.val)
      ⟨⟨α, hα⟩, h⟩
  · intro hle m
    exact (stageTD N k hkN m).weaken (multiStrongD_strMD hkN T m) le_rfl hle

/-- `stageRel`-monotonicity of `strMD`. -/
theorem strMD_mono_stageRel {N k : ℕ} (hkN : k < N) {T₁ T₂ : Tree (sig (k + 1))}
    (hrel : ∀ x : Tree (sig k), stageRel k x T₁ T₂) :
    strMD N k hkN T₁ ≤ strMD N k hkN T₂ := by
  refine Ordinal.iSup_le fun α => ?_
  have h2 : MultiStrongD N k hkN α.val.val T₂ := by
    intro m
    apply (stageTD N k hkN m).project (α.2 m)
    rintro x _ _ rfl
    refine ⟨T₁, rfl, ?_⟩
    rw [stageTD_r]
    exact hrel x
  exact (multiStrongD_iff_le_strMD hkN α.val.2 T₂).1 h2

/-- For every `N ≥ 2` and `x : O`, `nestD N 1 x < ΩN 2`. -/
theorem nestD_one_lt_omegaN_two {N : ℕ} (hN : 2 ≤ N) (x : O) :
    nestD N 1 x < ΩN 2 := by
  rw [nestD_of_lt (by omega : 1 < N)]
  exact (psiD_spec N 1 _).2.1

/-- **Uniform `N ≥ 2` `strMD` Characterization of `TopBridgeD`:**
for every `N ≥ 2` and `n : ℕ`,
`TopBridgeD N n _ ↔ nestD N 1 (capN N * (N + 1)) ≤ strMD N 0 _ (pendingK 1 n .z)`. -/
theorem topBridgeD_iff_strMD {N n : ℕ} (hN : 2 ≤ N) :
    TopBridgeD N n (by omega) ↔
      nestD N 1 (capN N * ((N + 1 : ℕ) : O)) ≤ strMD N 0 (by omega) (pendingK 1 n .z) :=
  multiStrongD_iff_le_strMD (by omega) (nestD_one_lt_omegaN_two hN _) _

end EnrichedTransferAndStrMD

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) and `#print axioms` -/

section SanityChecks

theorem r1_cone_down_enriched_checks :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) := by
  decide

end SanityChecks

#print axioms oldHull_genD
#print axioms interpolate_genD
#print axioms genReflect_D_to_N
#print axioms baseD_to_baseK
#print axioms muD_rank_ext
#print axioms strongExtD_zero
#print axioms startD
#print axioms boostD
#print axioms towerD
#print axioms multiStrongD_pendingK_eps
#print axioms multiStrongD_top_capN
#print axioms multiStrongD_top_nextEps
#print axioms capN_mul_nat_lt_nfp
#print axioms multiStrongD_top_capN_mul
#print axioms top_enriched_input
#print axioms topBridgeD_level
#print axioms topBridgeD_depth
#print axioms not_topBridgeD_of_large
#print axioms descentD_of_transferD
#print axioms level_N_of_transferD
#print axioms down_of_transferD
#print axioms hasRankRaw_bo_O_of_transferD
#print axioms multiStrongD_strMD
#print axioms multiStrongD_iff_le_strMD
#print axioms strMD_mono_stageRel
#print axioms topBridgeD_iff_strMD
#print axioms r1_cone_down_enriched_checks

end LogicUnity.CrossRepo.ConeDownEnrichedHull

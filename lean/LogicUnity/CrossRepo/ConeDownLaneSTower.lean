import LogicUnity.CrossRepo.ConeDownStrMTest
import LogicUnity.CrossRepo.ConeDownUnrestrictedPsi2

/-!
# CONE Down, level 2: the level-one engine rerun with level-zero strength as the measure

Lane module (Claude lane, 2026-12-18). It reruns the level-one part of the Down engine
(`startK` / `boostK` / `towerK` / the `pendingK` comparison of `ConeDownCrossLevelBridge` and
`ConeDownStrMVeblen`) with the measure `evalM 1` replaced by `sVal = strM 2 0`, i.e. on the
`STest` architecture of `ConeDownStrMTest`.

* `gBodies` is `sExtBodies` restricted to *globally* strict operators (`IncStage 0`) and bodies
  (`ExtStage0`); its lifting rule is weaker than `sExtBodies`'s and still feeds `sOrbit_reflect`.
* `stageS m` is the multi-stage tower on `Tree (sig 2)`: stage `0` lifts `gBodies` along
  `readScoped (zeroK 1)`, stage `m + 1` promotes stage `m` along `(algsK 2).i`.
  `SMulti α T` says `T` has strength `α` at every stage.
* Proved: `sMulti_boost` (`seedK 2`), `sMulti_tower` (`nodeF (seedK 2) .z`), the stage-0 comparison
  of `pendingK 2 0 .z` with `nodeF (seedK 2) .z .z`, and the bridge to `TopBridge 2 2`.

Main theorem `level_two_of_sStart`: `SStart → TopBridge 2 2 ∧ L 2 < H 5`, where
`SStart := SMulti (ΩN 2) .z` is the level-zero-measured analogue of `startK` at level one
(the empty level-two tree, i.e. the bare `zeroK 1` / `(algsK 2).i · .z` diagonal over level-one
inputs, reaches `Ω₂`). Everything about the shape of `pendingK 2 0 .z` (both kinds of `.ask`)
is discharged here; what remains is `SStart` alone. `SStart` is NOT proved.
-/

namespace LogicUnity.CrossRepo.ConeDownLaneSTower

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

private abbrev O := Ordinal.{0}

/-! ### Section 1: bodies restricted to globally strict operators -/

section GlobalBodies

/-- Globally extensive level-one body (`ExtStage0` of `ConeDownUnrestrictedPsi2`). -/
abbrev GExt (c : C (sig 1)) : Prop := ConeDownUnrestrictedPsi2.ExtStage0 c

/-- Comparison of bodies at `x`, on globally strict operators above the floor `sVal x`. -/
def gBodiesRel (x : Tree (sig 1)) (b c : C (sig 1)) : Prop :=
  ∀ g : U (sig 1), IncStage 0 g → IncStageAt (sVal x) g → sGroundRel x (b g) (c g)

/-- Lifting rule of a body family, tested only on globally strict operator families. -/
def GLift (p t : O) (P : Fam (C (sig 1))) : Prop :=
  ∀ ⦃q v : O⦄ ⦃G : Fam (U (sig 1))⦄, p ≤ q → (∀ g, G g → IncStage 0 g) →
    sGround.R q v G → sGround.R q (bill v t) (pair (fun g b => b g) G P)

/-- Body test on `C (sig 1)` measured by `sVal`, restricted to globally strict operators. -/
def gBodies : STest (C (sig 1)) where
  r := gBodiesRel
  refl := fun x b g _ _ => sGroundRel_refl x (b g)
  R := GLift
  join := by
    rintro p t P ⟨b₀, hb₀, u₀, L₀, d₀, s₀⟩ co
    intro q v G pq hG d
    have sub {b w} (h : SPart gBodiesRel GLift P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPart sGround.r sGround.R (pair (fun g b => b g) G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' : sGround.R c v G := sGround.weaken d qc le_rfl
      refine ⟨_, l bc hG d', ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, hle g (hG g hg) (incStageAt_mono hx (d'.1 hg))⟩
    have h₀ : SPart gBodiesRel GLift P b₀ u₀ := ⟨L₀, d₀, s₀⟩
    refine sGround.join ⟨q, le_rfl, _, sub h₀ (hb₀.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u₀)))), sub h₀ (hb₀.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c ht v hz
    obtain ⟨b', ba, w, j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- `muK 1` is a `gBodies` body at `0 0`. -/
theorem gBodies_muK_one : gBodies.R 0 0 (one (muK 1)) :=
  fun _ _ _ pq _ d => sExtBodies_muK_one.2 pq d

end GlobalBodies

/-! ### Section 2: the multi-stage tower `stageS` on `Tree (sig 2)` -/

section Tower

/-- Stage comparison of level-two trees at `x`: every `(algsK 2).i` stack, every globally
extensive body, every globally strict operator above the floor `sVal x`. -/
def sStageRel (x : Tree (sig 1)) (T₁ T₂ : Tree (sig 2)) : Prop :=
  ∀ (ds : List (Tree (sig 2))) (c : C (sig 1)), GExt c →
    ∀ g : U (sig 1), IncStage 0 g → IncStageAt (sVal x) g →
      sGroundRel x (readScoped (zeroK 1) c (evalFold 1 ds T₁) g)
        (readScoped (zeroK 1) c (evalFold 1 ds T₂) g)

theorem sStageRel_refl (x : Tree (sig 1)) (T : Tree (sig 2)) : sStageRel x T T :=
  fun _ c _ g _ _ => sGroundRel_refl x (readScoped (zeroK 1) c _ g)

/-- Stage-0 lifting rule along `readScoped (zeroK 1)`. -/
def SLiftG : Check (Tree (sig 2)) := fun p t L =>
  ∀ ⦃q v : O⦄ ⦃K : Fam (C (sig 1))⦄, p ≤ q → (∀ c, K c → GExt c) →
    gBodies.R q v K → gBodies.R q (bill v t) (pair (readScoped (zeroK 1)) K L)

/-- Stage 0 of the tower. -/
def stage0S : STest (Tree (sig 2)) where
  r := sStageRel
  refl := sStageRel_refl
  R := SLiftG
  join := by
    intro p t P first co q v K pq hK d
    have sub {b w} (h : SPart sStageRel SLiftG P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        SPart gBodies.r gBodies.R (pair (readScoped (zeroK 1)) K P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      have d' := gBodies.weaken d qc le_rfl
      refine ⟨_, l bc hK d', ?_⟩
      rintro x hx _ ⟨c', hc', y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨c', hc', u, hu, rfl⟩, fun g hg hg' => hle [] c' (hK c' hc') g hg hg'⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine gBodies.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa ha_lt w hw c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hw.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u)))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c ht v hw
    obtain ⟨b, ba, w', j, s⟩ := co a e (pq.trans_lt qa) ha_lt y hy fy
    exact ⟨_, max_lt ba qa, bill v w',
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- The tower: stage `m + 1` promotes stage `m` along `(algsK 2).i`. -/
def stageS : ℕ → {A : STest (Tree (sig 2)) // A.r = sStageRel}
  | 0 => ⟨stage0S, rfl⟩
  | m + 1 => ⟨sPromote (stageS m).1 (algsK 2).i sStageRel sStageRel_refl
      (fun {x v w} h d => by
        rw [(stageS m).2]
        intro ds c hc g hg hg'
        exact h (d :: ds) c hc g hg hg'), rfl⟩

abbrev stT (m : ℕ) : STest (Tree (sig 2)) := (stageS m).1

theorem stT_r (m : ℕ) : (stT m).r = sStageRel := (stageS m).2

/-- Multi-stage level-one strength measured by level-zero strength. -/
def SMulti (α : O) (T : Tree (sig 2)) : Prop :=
  ∀ m : ℕ, (stT m).R 0 α (one T)

/-- The single remaining statement: the empty level-two tree has measured strength `Ω₂`. -/
def SStart : Prop := SMulti (ΩN 2) .z

/-- Stage 0 of `SMulti` is the lifting rule `SLiftG`. -/
theorem sLiftG_of_sMulti {α : O} {T : Tree (sig 2)} (h : SMulti α T) :
    SLiftG 0 α (one T) := h 0

/-- `.lim f` dominates each branch `f (n + 1)` in `sStageRel`. -/
theorem sStageRel_lim (x : Tree (sig 1)) (f : ℕ → Tree (sig 2)) (n : ℕ) :
    sStageRel x (f (n + 1)) (.lim f) := by
  intro ds c _ g _ _ w ds₀ c₀ r _ _ u₀ _
  rw [evalFold_lim]
  change evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c (evalFold 1 ds (f (n + 1))) g x) w) ≤
    evalM 0 (evalStage 0 ds₀ c₀ u₀ (.lim fun j => readScoped (zeroK 1) c (evalFold 1 ds (f j)) g x) w)
  rw [evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup
    (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c (evalFold 1 ds (f (j + 1))) g x) w)) n

/-- Self-application `seedK 2` boosts measured strength `t` to `bill t t`. -/
theorem sMulti_boost {t : O} {u : Tree (sig 2)} (d : SMulti t u) :
    SMulti (bill t t) (seedK 2 u) := by
  intro m
  apply (stT m).project (d (m + 1) le_rfl (d m))
  rintro x _ _ rfl
  exact ⟨_, ⟨u, rfl, u, rfl, rfl⟩, (stT m).refl x _⟩

private theorem one_le_of_pos' {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

/-- Dyadic self-billing is cofinal in `nfp (ω ^ ·) (t + 1)` (copy of the private lemma of
`ConeDownCrossLevelBridge`). -/
theorem dyadic_bill_cofinal (t : O) {z : O}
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
      exact add_le_add le_rfl (one_le_of_pos' (opow_pos _ omega0_pos))
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
      exact (opow_le_opow_right omega0_pos ih).trans le_add_self
  have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  exact hm.trans ((hinc.monotone hlt.le).trans (hb n))

/-- Iterating `seedK 2` along `nodeF (seedK 2) .z` raises measured strength `t` to
`nfp (ω ^ ·) (t + 1)`. -/
theorem sMulti_tower {t : O} {u : Tree (sig 2)} (d : SMulti t u) :
    SMulti (Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) (nodeF (seedK 2) .z u) := by
  let f : O → O := fun s => bill s s
  have hiter : ∀ j : ℕ, SMulti (f^[j] t) ((seedK 2)^[j] u) := by
    intro j
    induction j with
    | zero => exact d
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact sMulti_boost ih
  intro m
  have sub (n : ℕ) : SPart (stT m).r (stT m).R (one (nodeF (seedK 2) .z u)) 0
      (f^[2 ^ (n + 1)] t) := by
    refine ⟨_, hiter (2 ^ (n + 1)) m, ?_⟩
    rintro x _ _ rfl
    refine ⟨dy (seedK 2) u (n + 1), rfl, ?_⟩
    rw [stT_r]
    have hn : nodeF (seedK 2) .z u = .lim (dy (seedK 2) u) := by rw [nodeF]
    rw [hn]
    exact sStageRel_lim x (dy (seedK 2) u) n
  refine (stT m).join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨n, hn⟩ := dyadic_bill_cofinal t hz
  exact ⟨0, pa, _, hn, sub n⟩

/-- `capN 2 = nfp (ω ^ ·) (ΩN 2 + 1)`. -/
theorem capN_two_eq_nfp : capN 2 = Ordinal.nfp (fun x : O => ω ^ x) (ΩN 2 + 1) := by
  have h := epsilon_omegaN_succ_add_one 1
  have hc : capN 2 = ε_ (ΩN 2 + 1) := by simp [capN, baseN]
  rw [hc]
  exact h

end Tower

/-! ### Section 3: stage-0 comparison with `pendingK 2 0 .z` and the bridge to level 2 -/

section Bridge

/-- At stage 0, `pendingK 2 0 .z` dominates `nodeF (seedK 2) .z .z` under `readScoped (zeroK 1) c`
for every globally extensive `c`, on globally strict operators. Uses
`ConeDownUnrestrictedPsi2.evalM_evalStage_readScoped_dy_seedK_le_pendingK_two`. -/
theorem gBodiesRel_nodeF_seedK_le_pendingK (x : Tree (sig 1)) {c : C (sig 1)} (hc : GExt c) :
    gBodiesRel x (readScoped (zeroK 1) c (nodeF (seedK 2) .z .z))
      (readScoped (zeroK 1) c (pendingK 2 0 .z)) := by
  intro g hg _ w ds₀ c₀ r hr hc₀ u₀ hu₀
  change evalM 0 (evalStage 0 ds₀ c₀ u₀
      (.lim fun j => readScoped (zeroK 1) c (dy (seedK 2) .z j) g x) w) ≤
    evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c (pendingK 2 0 .z) g x) w)
  rw [evalStage_lim, evalM_lim_tree]
  refine Ordinal.iSup_le fun n => ?_
  exact ConeDownUnrestrictedPsi2.evalM_evalStage_readScoped_dy_seedK_le_pendingK_two ds₀ c₀ u₀ w
    (hc ds₀ c₀ r w hr hc₀ u₀ hu₀) (hg ds₀ c₀ r w hr hc₀ u₀ hu₀) x n

/-- Stage-0 strength passes from `nodeF (seedK 2) .z .z` to `pendingK 2 0 .z`. -/
theorem sLiftG_pendingK_of_nodeF {α : O} (h : SLiftG 0 α (one (nodeF (seedK 2) .z .z))) :
    SLiftG 0 α (one (pendingK 2 0 .z)) := by
  intro q v K pq hK d
  apply gBodies.project (h pq hK d)
  rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
  exact ⟨_, ⟨c, hc, _, rfl, rfl⟩, gBodiesRel_nodeF_seedK_le_pendingK x (hK c hc)⟩

/-- `SLiftG 0 (capN 2) (one (pendingK 2 0 .z))` gives `TopBridge 2 2` and `L 2 < H 5`. -/
theorem topBridge_two_two_of_sLiftG (h : SLiftG 0 (capN 2) (one (pendingK 2 0 .z))) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hbody : gBodies.R 0 (bill 0 (capN 2))
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z))) :=
    h le_rfl hK gBodies_muK_one
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg : sGround.R 0 (bill 0 (bill 0 (capN 2)))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (readScoped (zeroK 1)) (one (muK 1)) (one (pendingK 2 0 .z)))) :=
    hbody le_rfl hG sBase_pendingK_zero
  have hcap : bill 0 (capN 2) = capN 2 := by simp [bill, capN_E 2]
  rw [hcap, hcap] at hg
  have hg1 : sGround.R 0 (capN 2) (one (pendingK 1 1)) := by
    apply sGround.project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z),
      ⟨muK 1, rfl, pendingK 2 0 .z, rfl, rfl⟩, rfl⟩, sGround.refl x _⟩
  have hnode : MultiStrongK 2 0 (by omega) (psiN 2 1 (capN 2)) (nodeF (pendingK 1 1) .z .z) :=
    sOrbit_reflect hg1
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

/-- **Main reduction.** The measured `startK` at level one (`SStart`) closes level 2 of Down:
`TopBridge 2 2` and `L 2 < H 5`. -/
theorem level_two_of_sStart (h : SStart) : TopBridge 2 2 le_rfl ∧ L 2 < H 5 := by
  have htow := sMulti_tower (t := ΩN 2) h
  rw [← capN_two_eq_nfp] at htow
  exact topBridge_two_two_of_sLiftG (sLiftG_pendingK_of_nodeF (sLiftG_of_sMulti htow))

/-- The same hypothesis gives the full multi-stage strength of the top tree. -/
theorem sMulti_capN_of_sStart (h : SStart) : SMulti (capN 2) (nodeF (seedK 2) .z .z) := by
  have htow := sMulti_tower (t := ΩN 2) h
  rwa [← capN_two_eq_nfp] at htow

end Bridge

/-! ### Section 4: `SStart` from the measured iteration laws (the `startK` diagonal) -/

section NodesReduction

/-- Level-one trees of level-zero strength at least `i`. -/
def aboveS (i : O) : Fam (Tree (sig 1)) := fun y => i ≤ sVal y

/-- **Measured iteration law for bodies at `i`.** Iterating a globally extensive body family
along level-one trees of level-zero strength `≥ i` (via `(algsK 1).b`, the operation inside
`zeroK 1`) adds `ω ^ i` to its measured strength. This is `nodesK_extBodies` at level one with
`evalM 1` replaced by `sVal`. -/
def SNodesB (i : O) : Prop :=
  ∀ ⦃p t : O⦄ ⦃K : Fam (C (sig 1))⦄, (∀ c, K c → GExt c) → gBodies.R p t K →
    gBodies.R p (t + ω ^ i) (pair (algsK 1).b K (aboveS i))

/-- **Measured iteration law at stage `m` and `i`** for the inner algebra that
`(algsK 2).i · .z` uses (`nodesK_stageT` at level one with `evalM 1` replaced by `sVal`). -/
def SNodesT (m : ℕ) (i : O) : Prop :=
  ∀ ⦃p t : O⦄ ⦃P : Fam (Tree (sig 2))⦄, (stT m).R p t P →
    (stT m).R p (t + ω ^ i)
      (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveS i))

/-- At floors `≥ Ω₂` the operator test holds for any globally strict family. -/
theorem sGround_R_large {q t : O} {F : Fam (U (sig 1))} (hq : ΩN 2 ≤ q)
    (hF : ∀ g, F g → IncStage 0 g) : sGround.R q t F :=
  ⟨fun _ hg => incStageAt_of_incStage (hF _ hg),
    fun _ _ _ hx hlt => absurd (hx.trans_lt hlt) (not_lt.mpr hq),
    fun _ pa ha => absurd (pa.trans ha) (not_lt.mpr hq)⟩

theorem gBodies_R_large {q t : O} {P : Fam (C (sig 1))} (hq : ΩN 2 ≤ q)
    (hP : ∀ c, P c → GExt c) : gBodies.R q t P := by
  intro q' v G hq' hG _
  apply sGround_R_large (hq.trans hq')
  rintro _ ⟨g, hg, c, hc, rfl⟩
  exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hP c hc) (hG g hg)

theorem stT_R_large : ∀ (m : ℕ) {q t : O} {P : Fam (Tree (sig 2))}, ΩN 2 ≤ q → (stT m).R q t P
  | 0, _, _, _, hq => by
    intro q' v K hq' hK _
    apply gBodies_R_large (hq.trans hq')
    rintro _ ⟨c, hc, T, _, rfl⟩
    exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T
  | m + 1, _, _, _, hq => by
    intro q' v G hq' _
    exact stT_R_large m (hq.trans hq')

/-- Stage 0 of `SStart` from the body iteration law below `Ω₂` (the `strongExtK_zero` diagonal). -/
theorem sLiftG_zero_of_nodes (hB : ∀ i < ΩN 2, SNodesB i) : SLiftG 0 (ΩN 2) (one .z) := by
  intro q v K _ hK d
  rcases lt_or_ge q (ΩN 2) with hq | hq
  swap
  · apply gBodies_R_large hq
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact ConeDownUnrestrictedPsi2.extStage0_zeroK_one (hK c hc)
  have sub (i : O) (l : q ≤ i) (hi : i < ΩN 2) : SPart gBodies.r gBodies.R
      (pair (readScoped (zeroK 1)) K (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hB i hi hK (gBodies.weaken d l le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  refine gBodies.join ⟨q, le_rfl, _, sub q le_rfl hq⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
  have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
  exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..) (max_lt hq (ya.trans ha_lt))⟩

/-- Stage `m + 1` of `SStart` from the stage-`m` iteration law below `Ω₂` (the `startK` diagonal). -/
theorem stT_succ_zero_of_nodes (m : ℕ) (hT : ∀ i < ΩN 2, SNodesT m i) :
    (stT (m + 1)).R 0 (ΩN 2) (one .z) := by
  intro q v G _ d
  rcases lt_or_ge q (ΩN 2) with hq | hq
  swap
  · exact stT_R_large m hq
  have sub (i : O) (l : q ≤ i) (hi : i < ΩN 2) : SPart (stT m).r (stT m).R
      (pair (algsK 2).i G (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hT i hi ((stT m).weaken d l le_rfl), ?_⟩
    rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
    refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
    rw [stT_r]
    intro ds c _ g _ _ w
    change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
      (evalStage 1 ds c g ((algsK 2).i a .z) x)
    rw [evalStage_algsK_i_zero]
    exact fun _ _ _ _ _ _ _ => le_rfl
  refine (stT m).join ⟨q, le_rfl, _, sub q le_rfl hq⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
  have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
  exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..) (max_lt hq (ya.trans ha_lt))⟩

theorem sStart_of_nodes (hB : ∀ i < ΩN 2, SNodesB i) (hT : ∀ m, ∀ i < ΩN 2, SNodesT m i) :
    SStart
  | 0 => sLiftG_zero_of_nodes hB
  | m + 1 => stT_succ_zero_of_nodes m (hT m)

/-- **Level 2 of Down from the measured iteration laws.** -/
theorem level_two_of_nodes (hB : ∀ i < ΩN 2, SNodesB i) (hT : ∀ m, ∀ i < ΩN 2, SNodesT m i) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 :=
  level_two_of_sStart (sStart_of_nodes hB hT)

end NodesReduction

#print axioms gBodies
#print axioms stageS
#print axioms sMulti_boost
#print axioms sMulti_tower
#print axioms gBodiesRel_nodeF_seedK_le_pendingK
#print axioms sLiftG_pendingK_of_nodeF
#print axioms topBridge_two_two_of_sLiftG
#print axioms level_two_of_sStart
#print axioms sLiftG_zero_of_nodes
#print axioms stT_succ_zero_of_nodes
#print axioms level_two_of_nodes

end LogicUnity.CrossRepo.ConeDownLaneSTower

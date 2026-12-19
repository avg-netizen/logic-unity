import LogicUnity.CrossRepo.ConeDownLaneSTower
import LogicUnity.CrossRepo.ConeDownQIndexedStrength
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Stage-`m` `STestNodesBase` (`stT m`),
# Pointwise-`sVal` `.ask 0` Collapse Counterexample, Vacuous-Floor Leak Diagnosis,
# and Truncated Epsilon-`α` `SStart` Bridge

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStart`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerAskObstructions`:

- **Section 1 (`< ε₀` Floor-Invariance, `GoodF₀`, `STestAskJoin`, `STestNodesBase`):**
  Self-contained `< ε₀` floor-invariance (`multiStrongKF_iff_zero_of_lt_eps0`,
  `strAt_eq_sVal_of_lt_eps0`), exact `0046` `FloorJoinPred` / `GoodF₀` / `STestAskJoin` /
  `STestNodesBase` interface, binary union closure for `sGround`/`gBodies`/`stT m`, and uniform
  `GoodF₀` / `AskFree1` iteration laws (`sTest_nodes_goodF0`, `sTest_nodes_askFree1`).
- **Section 2 (Unconditional `stTNodesBase (m : ℕ)` for Every Stage `m : ℕ`):**
  Proves `evalM_evalStage_one_lt_s_and_succ_le_boundedAlgs`, `sStageRel_succ_le_innerAlgK_i`,
  `stT_rise`, and constructs `stTNodesBase (m : ℕ)` for every stage `m : ℕ` unconditionally in ZFC,
  completing the `stT m` half of `STestNodesBase` left open by `0046` and yielding unconditional
  `AskFree1` iteration (`stT_nodes_askFree1`) at every stage `m`.
- **Section 3 (Sharp Pointwise-`sVal` `.ask 0` Collapse Counterexample):**
  For EVERY `BIG : Tree (sig 1)`, constructs a diagonal `.ask 0` tree `askDiagTree BIG` whose
  branches `askDiagBranch BIG w` satisfy `sVal (askDiagBranch BIG w) = sVal BIG` for all
  `evalM 0 w < ε₀` (in particular for `BIG = pendingK 1 1 .z`, every branch with `evalM 0 w < ε₀`
  has `psiN 2 1 (psiN 2 1 0) ≤ sVal`), while `askDiagTree BIG` is pointwise `stageRel 0`-equivalent
  to `.z` and satisfies `sVal (askDiagTree BIG) = sVal .z`.
- **Section 4 (Vacuous-Floor Leak Diagnosis for `0046`'s Unconstrained `FloorJoinPred` / `STestAskJoin`):**
  Proves that `FloorJoinPred (ΩN 1) g r` holds vacuously for every `g : O → O` and every
  `r < ΩN 2`, so `GoodF₀ (ΩN 1) r (askFam (fun _ => one .z))` holds for every `r < ΩN 2`.
  While `GoodF₀` remains sound for `MultiStrongKF 2 0 _ (ΩN 1) r` (vacuously, since
  `evalM 0 x < ΩN 1`), unconstrained `STestAskJoin` transfers this vacuous `q = ΩN 1` floor to
  `p = 0` on `STest`, forcing `gBodies.R 0 (ΩN 2)` on
  `(algsK 1).b (muK 1) (.ask (newSlot (sig 0)) (fun _ => .z))` (and `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 2))`
  on its `nodeF` orbit) and forcing `(stT m).R 0 (ΩN 2)` on
  `(innerAlgK 1).i a (weaken (.ask (newSlot (sig 0)) (fun _ => .z)))` for any `(stT m).R 0 0 (one a)`.
- **Section 5 (Truncated Epsilon-`α` `SStart` Bridge & `R1Calculator` Checks):**
  Proves that for any epsilon number `α ≤ ΩN 2` (`E α`),
  `(∀ i ≤ α, i < ΩN 2 → SNodesB i)` and `(∀ m, ∀ i ≤ α, i < ΩN 2 → SNodesT m i)` yield
  `SMulti α .z`, `SMulti (nfp (ω ^ ·) (α + 1)) (nodeF (seedK 2) .z .z)`, and
  `MultiStrongK 2 0 _ (psiN 2 1 (nfp (ω ^ ·) (α + 1))) (pendingK 1 2 .z)`.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerAskObstructions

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
open LogicUnity.CrossRepo.ConeDownQIndexedStrength

private abbrev O := Ordinal.{0}

/-! ### Section 1: `< ε₀` Floor-Invariance, `GoodF₀`, `STestAskJoin`, and `STestNodesBase` -/

section FloorInvarianceAndNodesBase

/-- The first epsilon number `ε₀ = nfp (ω ^ ·) 0`. -/
noncomputable def eps0 : O :=
  Ordinal.nfp (fun x : O => ω ^ x) 0

theorem eps0_le_of_E {a : O} (ea : E a) : eps0 ≤ a := by
  apply Ordinal.nfp_le
  intro n
  have hlt : (fun x : O => ω ^ x)^[n] 0 < a := by
    induction n with
    | zero => exact zero_lt_one.trans (big ea)
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact pow ea ihk
  exact hlt.le

theorem eps0_eq_phiStep : eps0 = phiStep 1 0 := by
  rw [eps0, phiStep_one_eq_nfp_opow, zero_add]
  apply le_antisymm
  · apply Ordinal.nfp_le
    intro n
    cases n with
    | zero => exact zero_le (a := _)
    | succ k =>
      have heq : (fun x : O => ω ^ x)^[k + 1] 0 = (fun x : O => ω ^ x)^[k] 1 := by
        rw [Function.iterate_succ_apply, opow_zero]
      rw [heq]
      exact Ordinal.nfp_le_iff.mp le_rfl k
  · apply Ordinal.nfp_le
    intro n
    have heq : (fun x : O => ω ^ x)^[n] 1 = (fun x : O => ω ^ x)^[n + 1] 0 := by
      rw [Function.iterate_succ_apply, opow_zero]
    rw [heq]
    exact Ordinal.nfp_le_iff.mp le_rfl (n + 1)

theorem eps0_E : E eps0 := by
  rw [eps0_eq_phiStep]
  exact phiStep_E 0 0

theorem lt_eps0_add_one {q : O} (hq : q < eps0) : q + 1 < eps0 :=
  plus eps0_E hq (big eps0_E)

/-- **Exact `< ε₀` floor-invariance for `MultiStrongKF 2 0`.** -/
theorem multiStrongKF_iff_zero_of_lt_eps0 {q α : O} (hq : q < eps0)
    {P : Fam (Tree (sig 1))} :
    MultiStrongKF 2 0 (by omega) q α P ↔ MultiStrongKF 2 0 (by omega) 0 α P := by
  constructor
  · intro h m
    have h0 : PartK 0 (stageT 2 0 (by omega) m).r (stageT 2 0 (by omega) m).R P 0 (ΩN 1) :=
      ⟨one (.z : Tree (sig 1)), startK (N := 2) (k := 0) (by omega) m, by
        rintro x _ v _
        refine ⟨.z, rfl, ?_⟩
        rw [stageT_r]
        exact stageRel_zero_le 0 x v⟩
    refine (stageT 2 0 (by omega) m).join ⟨0, le_rfl, ΩN 1, h0⟩ ?_
    intro a ea _ _ z hz _
    exact ⟨q, hq.trans_le (eps0_le_of_E ea), α, hz, P, h m,
      fun _ _ _ hv => ⟨_, hv, (stageT 2 0 (by omega) m).refl ..⟩⟩
  · intro h
    exact multiStrongKF_weaken h (zero_le (a := q)) le_rfl

/-- **Exact `< ε₀` floor-invariance for `strAt 2 0`.** -/
theorem strAt_eq_sVal_of_lt_eps0 {q : O} (hq : q < eps0) (T : Tree (sig 1)) :
    strAt 2 0 (by omega) q T = sVal T := by
  unfold strAt strAtF sVal strM
  congr 1
  ext γ
  exact and_congr_right fun _ => multiStrongKF_iff_zero_of_lt_eps0 hq

/-- Binary union of families. -/
def unionFam {α : Type} (P₁ P₂ : Fam α) : Fam α := fun x => P₁ x ∨ P₂ x

/-- Successor family. -/
def succFam {α : Type} (s : α → α) (Y : Fam α) : Fam α := fun v => ∃ y, Y y ∧ v = s y

/-- Limit family. -/
def limFam {α : Type} (lim : (ℕ → α) → α) (Fs : ℕ → Fam α) : Fam α :=
  fun v => ∃ f : ℕ → α, (∀ n, Fs n (f n)) ∧ v = lim f

/-- Branch family at floor `q` for `F : Tree (sig 0) → Fam (Tree (sig 1))`. -/
def branchFam (F : Tree (sig 0) → Fam (Tree (sig 1))) (q : O) : Fam (Tree (sig 1)) :=
  fun y => ∃ x : Tree (sig 0), q ≤ evalM 0 x ∧ F x y

/-- `.ask 0` family induced by `F : Tree (sig 0) → Fam (Tree (sig 1))`. -/
def askFam (F : Tree (sig 0) → Fam (Tree (sig 1))) : Fam (Tree (sig 1)) :=
  fun v => ∃ f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1),
    (∀ x : Tree (sig 0), F x (f (cast (newSlot_get (sig 0)).symm x))) ∧
    v = .ask (newSlot (sig 0)) f

/-- Level-0 `join`-style predicate on a family of branch strengths `g : O → O` (exact `0046` def). -/
def FloorJoinPred (p : O) (g : O → O) (t : O) : Prop :=
  t < ΩN 2 ∧
  (∃ b ≤ p, ∃ w, w ≤ g b) ∧
  (∀ a, E a → p < a → a < ΩN 1 → ∀ z < t, GenHull [baseN 2] (fsN 2 0) a z →
    ∃ q < a, z < g q)

/-- Inductive floor-indexed family predicate `GoodF₀ p i Y` on `Fam (Tree (sig 1))`
(exact `0046` def). -/
inductive GoodF₀ : O → O → Fam (Tree (sig 1)) → Prop where
  | zero (p : O) (Y : Fam (Tree (sig 1))) : GoodF₀ p 0 Y
  | weaken {p q i j : O} {Y : Fam (Tree (sig 1))} :
      GoodF₀ p i Y → p ≤ q → j ≤ i → GoodF₀ q j Y
  | subset {p i : O} {Y Z : Fam (Tree (sig 1))} :
      GoodF₀ p i Y → (∀ y, Z y → Y y) → GoodF₀ p i Z
  | union {p i : O} {Y₁ Y₂ : Fam (Tree (sig 1))} :
      GoodF₀ p i Y₁ → GoodF₀ p i Y₂ → GoodF₀ p i (unionFam Y₁ Y₂)
  | succ {p i : O} {Y : Fam (Tree (sig 1))} :
      GoodF₀ p i Y → GoodF₀ p (i + 1) (succFam .s Y)
  | lim {p : O} {f : ℕ → O} {Fs : ℕ → Fam (Tree (sig 1))} :
      (∀ n : ℕ, GoodF₀ p (f n) (Fs n)) → GoodF₀ p (⨆ n : ℕ, f (n + 1)) (limFam .lim Fs)
  | ask_join {p t : O} {F : Tree (sig 0) → Fam (Tree (sig 1))} {g : O → O} :
      (∀ q : O, GoodF₀ q (g q) (branchFam F q)) →
      FloorJoinPred p g t →
      GoodF₀ p t (askFam F)

/-- Ask-free predicate on `Tree (sig 1)`. -/
def AskFree1 : Tree (sig 1) → Prop
  | .z => True
  | .s t => AskFree1 t
  | .lim f => ∀ n : ℕ, AskFree1 (f n)
  | .ask _ _ => False

/-- Unconstrained `.ask 0` join hypothesis for a test `A` and operator `op` (exact `0046` def). -/
def STestAskJoin {α : Type} (A : STest α) (Inv : α → Prop) (op : α → Tree (sig 1) → α) : Prop :=
  ∀ ⦃p t q r : O⦄ ⦃P : Fam α⦄ ⦃F : Tree (sig 0) → Fam (Tree (sig 1))⦄ ⦃g : O → O⦄,
    (∀ a, P a → Inv a) → A.R p t P →
    (∀ q', A.R p (t + ω ^ (g q')) (pair op P (branchFam F q'))) →
    FloorJoinPred q g r →
    A.R p (t + ω ^ r) (pair op P (askFam F))

/-- Bundled structural obligations for `GoodF₀`-indexed `nodesK` on an `STest` (exact `0046` def). -/
structure STestNodesBase (α : Type) where
  A : STest α
  Inv : α → Prop
  op : α → Tree (sig 1) → α
  inv_op : ∀ a, Inv a → ∀ y, Inv (op a y)
  union : ∀ {p t : O} {P₁ P₂ : Fam α}, A.R p t P₁ → A.R p t P₂ → A.R p t (unionFam P₁ P₂)
  zero_step : ∀ {p t : O} {P : Fam α} {Y : Fam (Tree (sig 1))},
    (∀ a, P a → Inv a) → A.R p t P → A.R p (t + 1) (pair op P Y)
  s_rel : ∀ (x : Tree (sig 1)) (a : α), Inv a → ∀ (y : Tree (sig 1)) (n : ℕ),
    A.r x (dy (fun d => op d y) a (n + 1)) (op a (.s y))
  lim_rel : ∀ (x : Tree (sig 1)) (a : α), Inv a → ∀ (f : ℕ → Tree (sig 1)) (n : ℕ),
    A.r x (op a (f (n + 1))) (op a (.lim f))

/-- Uniform `GoodF₀`-indexed `nodesK` on any `STestNodesBase` given `STestAskJoin`. -/
theorem sTest_nodes_goodF0 {α : Type} (S : STestNodesBase α)
    (hAsk : STestAskJoin S.A S.Inv S.op)
    {q i : O} {Y : Fam (Tree (sig 1))} (hY : GoodF₀ q i Y) :
    ∀ ⦃p t : O⦄ ⦃P : Fam α⦄, (∀ a, P a → S.Inv a) → S.A.R p t P →
      S.A.R p (t + ω ^ i) (pair S.op P Y) := by
  induction hY with
  | zero _ Y =>
    intro p t P hP d
    simpa [opow_zero] using S.zero_step (Y := Y) hP d
  | weaken _ _ hji ih =>
    intro p t P hP d
    exact S.A.weaken (ih hP d) le_rfl (add_le_add le_rfl (opow_le_opow_right omega0_pos hji))
  | subset _ hsub ih =>
    intro p t P hP d
    apply S.A.project (ih hP d)
    rintro x _ _ ⟨a, ha, y, hy, rfl⟩
    exact ⟨S.op a y, ⟨a, ha, y, hsub y hy, rfl⟩, S.A.refl x _⟩
  | union _ _ ih₁ ih₂ =>
    intro p t P hP d
    have hu := S.union (ih₁ hP d) (ih₂ hP d)
    apply S.A.project hu
    rintro x _ _ ⟨a, ha, y, hy | hy, rfl⟩
    · exact ⟨S.op a y, Or.inl ⟨a, ha, y, hy, rfl⟩, S.A.refl x _⟩
    · exact ⟨S.op a y, Or.inr ⟨a, ha, y, hy, rfl⟩, S.A.refl x _⟩
  | @succ q' j Y₀ _ ih =>
    intro p t P hP d
    rw [opow_add_one]
    have haux : ∀ n : ℕ, ∃ H : Fam α, (∀ a, H a → S.Inv a) ∧
        S.A.R p (t + ω ^ j * (n : O)) H ∧
        ∀ a, P a → ∀ y, Y₀ y → H ((fun d => S.op d y)^[n] a) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨P, hP, d, fun _ ha _ _ => ha⟩
      | succ n ihn =>
        obtain ⟨H, hHinv, rH, hH⟩ := ihn
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, ?_, ih hHinv rH, fun a ha y hy => ?_⟩
        · rintro _ ⟨a, ha, y, _, rfl⟩; exact S.inv_op a (hHinv a ha) y
        · rw [Function.iterate_succ_apply']; exact ⟨_, hH a ha y hy, y, hy, rfl⟩
    have sub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (succFam .s Y₀)) p
        (t + ω ^ j * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := haux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, hH a ha y hy, S.s_rel x a (hP a ha) y n⟩
    refine S.A.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos j omega0_pos))
    obtain ⟨k, hk⟩ := O11Gain2.dyCof hnorm hz
    have hk' : z < t + ω ^ j * ((2 ^ (k + 1) : ℕ) : O) :=
      hk.trans (hnorm.strictMono (by
        exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)))
    exact ⟨p, pa, _, hk', sub k⟩
  | @lim q' f Fs _ ih =>
    intro p t P hP d
    have sub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (limFam .lim Fs)) p
        (t + ω ^ f (n + 1)) := by
      refine ⟨pair S.op P (Fs (n + 1)), ih (n + 1) hP d, ?_⟩
      rintro x _ _ ⟨a, ha, _, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, g (n + 1), hg (n + 1), rfl⟩, S.lim_rel x a (hP a ha) g n⟩
    refine S.A.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a ea pa _ z hz hc
    rcases eq_zero_or_pos (⨆ n : ℕ, f (n + 1)) with hsup | hsup
    · exact ⟨p, pa, _, by
        rw [hsup] at hz
        exact hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := _)))),
        sub 0⟩
    obtain ⟨y, hy, _, hzy⟩ := interpolate_gen (N := 2) (k := 1) (by omega) ea hc hsup t hz
    obtain ⟨n, hyn⟩ := Ordinal.lt_iSup_iff.mp hy
    exact ⟨p, pa, t + ω ^ f (n + 1),
      hzy.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hyn))),
      sub n⟩
  | @ask_join q' r F g _ hfj ih =>
    intro p t P hP d
    exact hAsk hP d (fun q'' => ih q'' hP d) hfj

/-- Unconditional `AskFree1` iteration on any `STestNodesBase` (no `STestAskJoin` needed). -/
theorem sTest_nodes_askFree1 {α : Type} (S : STestNodesBase α)
    {y : Tree (sig 1)} (hy : AskFree1 y) :
    ∀ ⦃p t : O⦄ ⦃P : Fam α⦄, (∀ a, P a → S.Inv a) → S.A.R p t P →
      S.A.R p (t + ω ^ evalM 1 y) (pair S.op P (one y)) := by
  induction y with
  | z =>
    intro p t P hP d
    rw [evalM_zero_tree, opow_zero]
    exact S.zero_step hP d
  | s t ih =>
    intro p t₀ P hP d
    rw [evalM_succ_tree, opow_add_one]
    have haux : ∀ n : ℕ, ∃ H : Fam α, (∀ a, H a → S.Inv a) ∧
        S.A.R p (t₀ + ω ^ evalM 1 t * (n : O)) H ∧
        ∀ a, P a → H ((fun e => S.op e t)^[n] a) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨P, hP, d, fun _ ha => ha⟩
      | succ n ihn =>
        obtain ⟨H, hHinv, rH, hH⟩ := ihn
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, ?_, ih hy hHinv rH, fun a ha => ?_⟩
        · rintro _ ⟨a, ha, y, _, rfl⟩; exact S.inv_op a (hHinv a ha) y
        · rw [Function.iterate_succ_apply']; exact ⟨_, hH a ha, t, rfl, rfl⟩
    have sub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (one (.s t))) p
        (t₀ + ω ^ evalM 1 t * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := haux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      exact ⟨_, hH a ha, S.s_rel x a (hP a ha) t n⟩
    refine S.A.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t₀).comp (isNormal_mul_right (opow_pos (evalM 1 t) omega0_pos))
    obtain ⟨k, hk⟩ := O11Gain2.dyCof hnorm hz
    have hk' : z < t₀ + ω ^ evalM 1 t * ((2 ^ (k + 1) : ℕ) : O) :=
      hk.trans (hnorm.strictMono (by
        exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)))
    exact ⟨p, pa, _, hk', sub k⟩
  | lim f ih =>
    intro p t₀ P hP d
    rw [evalM_lim_tree]
    have sub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (one (.lim f))) p
        (t₀ + ω ^ evalM 1 (f (n + 1))) := by
      refine ⟨pair S.op P (one (f (n + 1))), ih (n + 1) (hy (n + 1)) hP d, ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      exact ⟨_, ⟨a, ha, f (n + 1), rfl, rfl⟩, S.lim_rel x a (hP a ha) f n⟩
    refine S.A.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a ea pa _ z hz hc
    rcases eq_zero_or_pos (⨆ n : ℕ, evalM 1 (f (n + 1))) with hsup | hsup
    · exact ⟨p, pa, _, by
        rw [hsup] at hz
        exact hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := _)))),
        sub 0⟩
    obtain ⟨y, hy', _, hzy⟩ := interpolate_gen (N := 2) (k := 1) (by omega) ea hc hsup t₀ hz
    obtain ⟨n, hyn⟩ := Ordinal.lt_iSup_iff.mp hy'
    exact ⟨p, pa, t₀ + ω ^ evalM 1 (f (n + 1)),
      hzy.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hyn))),
      sub n⟩
  | ask _ _ => exact False.elim hy

/-- Binary union closure for `sGround`. -/
theorem sGround_union {p t : O} {F₁ F₂ : Fam (U (sig 1))}
    (h₁ : sGround.R p t F₁) (h₂ : sGround.R p t F₂) :
    sGround.R p t (unionFam F₁ F₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro g (hg | hg)
    · exact h₁.1 hg
    · exact h₂.1 hg
  · rintro g (hg | hg) v hv hvlt
    · exact h₁.2.1 hg hv hvlt
    · exact h₂.2.1 hg hv hvlt
  · intro a pa ha hcof
    by_cases h1 : SCof F₁ a
    · exact h₁.2.2 pa ha h1
    · apply h₂.2.2 pa ha
      unfold SCof at h1
      push Not at h1
      obtain ⟨y₁, hy₁a, hy₁⟩ := h1
      intro y hy
      obtain ⟨g, hg | hg, x, hle, hlt⟩ := hcof (max y y₁) (max_lt hy hy₁a)
      · exact absurd hlt (not_lt.mpr (hy₁ g hg x ((le_max_right y y₁).trans hle)))
      · exact ⟨g, hg, x, (le_max_left y y₁).trans hle, hlt⟩

/-- Binary union closure for `gBodies`. -/
theorem gBodies_union {p t : O} {P₁ P₂ : Fam (C (sig 1))}
    (h₁ : gBodies.R p t P₁) (h₂ : gBodies.R p t P₂) :
    gBodies.R p t (unionFam P₁ P₂) := by
  intro q v G pq hG d
  apply sGround.project (sGround_union (h₁ pq hG d) (h₂ pq hG d))
  rintro x _ _ ⟨g, hg, c, hc | hc, rfl⟩
  · exact ⟨c g, Or.inl ⟨g, hg, c, hc, rfl⟩, sGround.refl x _⟩
  · exact ⟨c g, Or.inr ⟨g, hg, c, hc, rfl⟩, sGround.refl x _⟩

/-- Binary union closure for `stT m` at every stage `m : ℕ`. -/
theorem stT_union : ∀ (m : ℕ) {p t : O} {P₁ P₂ : Fam (Tree (sig 2))},
    (stT m).R p t P₁ → (stT m).R p t P₂ → (stT m).R p t (unionFam P₁ P₂)
  | 0, _, _, _, _, h₁, h₂ => by
    intro q v K pq hK d
    apply gBodies.project (gBodies_union (h₁ pq hK d) (h₂ pq hK d))
    rintro x _ _ ⟨c, hc, T, hT | hT, rfl⟩
    · exact ⟨readScoped (zeroK 1) c T, Or.inl ⟨c, hc, T, hT, rfl⟩, gBodies.refl x _⟩
    · exact ⟨readScoped (zeroK 1) c T, Or.inr ⟨c, hc, T, hT, rfl⟩, gBodies.refl x _⟩
  | m + 1, _, _, _, _, h₁, h₂ => by
    intro q v G pq d
    apply (stT m).project (stT_union m (h₁ pq d) (h₂ pq d))
    rintro x _ _ ⟨a, ha, T, hT | hT, rfl⟩
    · exact ⟨(algsK 2).i a T, Or.inl ⟨a, ha, T, hT, rfl⟩, (stT m).refl x _⟩
    · exact ⟨(algsK 2).i a T, Or.inr ⟨a, ha, T, hT, rfl⟩, (stT m).refl x _⟩

end FloorInvarianceAndNodesBase

/-! ### Section 2: Unconditional `stTNodesBase (m : ℕ)` for Every Stage `m : ℕ` -/

section StageMNodesBase

private theorem innerAlgK_i_lim_one (d : Tree (sig 2)) (f : ℕ → Tree (sig 2)) :
    (innerAlgK 1).i d (.lim f) = .lim fun n => (innerAlgK 1).i d (f n) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_i_suc_one (d t : Tree (sig 2)) :
    (innerAlgK 1).i d (.s t) = .lim (dy (fun u => (innerAlgK 1).i u t) d) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_i_suc_two (d t : Tree (sig 2)) :
    (algsK 2).i d (.s t) = .lim (dy (fun u => (algsK 2).i u t) d) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

/-- Simultaneous induction on `ds : List (Tree (sig 2))`:
1. `T ↦ .s T` strictly advances `evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g T x) w)`;
2. `(boundedAlgs (canonEnv 2).R o ho).i d t` dominates `.s d` under `evalM 0 (evalStage 0 ... (evalStage 1 ds ...))`. -/
theorem evalM_evalStage_one_lt_s_and_succ_le_boundedAlgs
    (ds₀ : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (w : Tree (sig 0))
    {c : C (sig 1)}
    (hc : ∀ g, (∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ v w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w)) →
      ∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (c g v) w))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ v w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w))
    (x : Tree (sig 1)) :
    ∀ (ds : List (Tree (sig 2))),
      (∀ T : Tree (sig 2),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g T x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s T) x) w)) ∧
      (∀ (o : DotConeForest.Form) (ho : Bounded (sig 2).length o) (d t : Tree (sig 2)),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s d) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((boundedAlgs (canonEnv 2).R o ho).i d t) x) w)) := by
  have hstep_from_lt : ∀ (ds : List (Tree (sig 2))),
      (∀ T : Tree (sig 2),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g T x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s T) x) w)) →
      ∀ (o : DotConeForest.Form) (ho : Bounded (sig 2).length o) (d t : Tree (sig 2)),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s d) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((boundedAlgs (canonEnv 2).R o ho).i d t) x) w) := by
    intro ds hlt o ho d t
    let M : Tree (sig 2) → O := fun T => evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g T x) w)
    have hM_lim : ∀ (f : ℕ → Tree (sig 2)) (n : ℕ), M (f (n + 1)) ≤ M (.lim f) := by
      intro f n
      dsimp only [M]
      rw [evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (f (j + 1)) x) w)) n
    have hM_ask : ∀ (i : Fin (sig 2).length) (f : (sig 2).get i → Tree (sig 2)),
        ∃ z, M (f z) = M (.ask i f) := by
      intro i f
      by_cases hi : i.val < (sig 1).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
        subst hj
        refine ⟨cast (oldSlot_get (newSlot (sig 0))).symm (cast (newSlot_get (sig 0)).symm w), ?_⟩
        dsimp only [M]
        rw [evalStage_ask_old, evalStage_ask_new]
        rfl
      · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
        subst heq
        refine ⟨cast (newSlot_get (sig 1)).symm x, ?_⟩
        dsimp only [M]
        rw [evalStage_ask_new]
    have hle_nodeI : ∀ (t₀ d₀ : Tree (sig 2)), M (.s d₀) ≤ M (nodeI d₀ t₀) := by
      intro t₀
      induction t₀ with
      | z => intro d₀; exact le_rfl
      | s t₀ iht =>
        intro d₀
        have h1 : M (.s d₀) ≤ M (nodeI d₀ t₀) := iht d₀
        have h2 : M (nodeI d₀ t₀) < M (.s (nodeI d₀ t₀)) := hlt (nodeI d₀ t₀)
        have h3 : M (.s (nodeI d₀ t₀)) ≤ M (nodeI (nodeI d₀ t₀) t₀) := iht (nodeI d₀ t₀)
        have hdy : dy (fun a => nodeI a t₀) d₀ 1 = nodeI (nodeI d₀ t₀) t₀ := rfl
        exact ((h1.trans h2.le).trans h3).trans (hdy ▸ hM_lim (dy (fun a => nodeI a t₀) d₀) 0)
      | lim f ihf =>
        intro d₀
        exact (ihf 1 d₀).trans (hM_lim (fun n => nodeI d₀ (f n)) 0)
      | ask i f ihf =>
        intro d₀
        obtain ⟨z, hz⟩ := hM_ask i (fun a => nodeI d₀ (f a))
        exact (ihf z d₀).trans hz.le
    have hgt_nodeI : ∀ (t₀ d₀ : Tree (sig 2)), M d₀ < M (nodeI d₀ t₀) :=
      fun t₀ d₀ => (hlt d₀).trans_le (hle_nodeI t₀ d₀)
    have hle_foldReqI : ∀ (r : Fin (sig 2).length) (H : (sig 2).get r → Tree (sig 2) → Tree (sig 2)),
        (∀ z d₀, M d₀ < M (H z d₀)) → (∀ z d₀, M (.s d₀) ≤ M (H z d₀)) →
        ∀ (t₀ d₀ : Tree (sig 2)), M (.s d₀) ≤ M (foldReqI r H d₀ t₀) := by
      intro r H hH_gt hH_le
      have hgt_fold : ∀ (t₀ d₀ : Tree (sig 2)), M d₀ < M (foldReqI r H d₀ t₀) := by
        intro t₀
        induction t₀ with
        | z =>
          intro d₀; rw [foldReqI]
          obtain ⟨z, hz⟩ := hM_ask r (fun a => H a d₀)
          exact (hH_gt z d₀).trans_eq hz
        | s t₀ iht =>
          intro d₀; rw [foldReqI]
          have h1 := iht d₀
          have h2 := iht (foldReqI r H d₀ t₀)
          have hdy : dy (fun a => foldReqI r H a t₀) d₀ 1 = foldReqI r H (foldReqI r H d₀ t₀) t₀ := rfl
          exact (h1.trans h2).trans_le (hdy ▸ hM_lim (dy (fun a => foldReqI r H a t₀) d₀) 0)
        | lim f ihf =>
          intro d₀; rw [foldReqI]
          exact (ihf 1 d₀).trans_le (hM_lim (fun n => foldReqI r H d₀ (f n)) 0)
        | ask i f ihf =>
          intro d₀; rw [foldReqI]
          obtain ⟨z, hz⟩ := hM_ask i (fun a => foldReqI r H d₀ (f a))
          exact (ihf z d₀).trans_eq hz
      intro t₀
      induction t₀ with
      | z =>
        intro d₀; rw [foldReqI]
        obtain ⟨z, hz⟩ := hM_ask r (fun a => H a d₀)
        exact (hH_le z d₀).trans_eq hz
      | s t₀ iht =>
        intro d₀; rw [foldReqI]
        have h1 := iht d₀
        have h2 := hgt_fold t₀ (foldReqI r H d₀ t₀)
        have hdy : dy (fun a => foldReqI r H a t₀) d₀ 1 = foldReqI r H (foldReqI r H d₀ t₀) t₀ := rfl
        exact (h1.trans h2.le).trans (hdy ▸ hM_lim (dy (fun a => foldReqI r H a t₀) d₀) 0)
      | lim f ihf =>
        intro d₀; rw [foldReqI]
        exact (ihf 1 d₀).trans (hM_lim (fun n => foldReqI r H d₀ (f n)) 0)
      | ask i f ihf =>
        intro d₀; rw [foldReqI]
        obtain ⟨z, hz⟩ := hM_ask i (fun a => foldReqI r H d₀ (f a))
        exact (ihf z d₀).trans_eq hz
    have hle_ready : ∀ {G : Config (sig 2)} (R : Ready G) (r : Fin (sig 2).length)
        (t₀ d₀ : Tree (sig 2)), M (.s d₀) ≤ M ((R.alg r).i d₀ t₀) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t₀ d₀
        rw [Ready.alg]; simp only [reqAlgs]
        refine hle_foldReqI r _ (fun z d₁ => ?_) (fun z d₁ => ?_) t₀ d₀
        · split
          · exact hgt_nodeI (R.liftReply r z) d₁
          · rename_i j hj
            have hjlt : j < m := hrv ▸ R.wellTyped r j hj
            exact (hlt d₁).trans_le
              (ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) d₁)
        · split
          · exact hle_nodeI (R.liftReply r z) d₁
          · rename_i j hj
            have hjlt : j < m := hrv ▸ R.wellTyped r j hj
            exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) d₁
    change M (.s d) ≤ M ((boundedAlgs (canonEnv 2).R o ho).i d t)
    unfold boundedAlgs
    split
    · exact hle_nodeI t d
    · exact hle_ready (canonEnv 2).R _ t d
  intro ds
  induction ds with
  | nil =>
    have hlt : ∀ T : Tree (sig 2),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 [] c g T x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 [] c g (.s T) x) w) := fun T =>
      ConeDownUnrestrictedPsi2.evalM_evalStage_readScoped_lt_s ds₀ c₀ u₀ w T hc hg x
    exact ⟨hlt, hstep_from_lt [] hlt⟩
  | cons d ds' ih =>
    have hlt : ∀ T : Tree (sig 2),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 (d :: ds') c g T x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 (d :: ds') c g (.s T) x) w) := by
      intro T
      change evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds' c g ((algsK 2).i d T) x) w) <
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds' c g ((algsK 2).i d (.s T)) x) w)
      have h1 : evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds' c g ((algsK 2).i d T) x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds' c g (.s ((algsK 2).i d T)) x) w) :=
        ih.1 ((algsK 2).i d T)
      have h2 : evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds' c g (.s ((algsK 2).i d T)) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds' c g ((algsK 2).i ((algsK 2).i d T) T) x) w) :=
        ih.2 (canonEnv 2).o (canonEnv 2).h ((algsK 2).i d T) T
      have hdy : dy (fun u => (algsK 2).i u T) d 1 = (algsK 2).i ((algsK 2).i d T) T := rfl
      rw [algsK_i_suc_two, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact (h1.trans_le h2).trans_le (hdy ▸ Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds' c g (dy (fun u => (algsK 2).i u T) d (n + 1)) x) w)) 0)
    exact ⟨hlt, hstep_from_lt (d :: ds') hlt⟩

/-- `sStageRel` domination of `.s a` by `(innerAlgK 1).i a t` for every `a t : Tree (sig 2)`. -/
theorem sStageRel_succ_le_innerAlgK_i (x : Tree (sig 1)) (a t : Tree (sig 2)) :
    sStageRel x (.s a) ((innerAlgK 1).i a t) := by
  intro ds c hc g hg _ w ds₀ c₀ r hr hc₀ u₀ hu₀
  exact (evalM_evalStage_one_lt_s_and_succ_le_boundedAlgs ds₀ c₀ u₀ w
    (hc ds₀ c₀ r w hr hc₀ u₀ hu₀) (hg ds₀ c₀ r w hr hc₀ u₀ hu₀) x ds).2
    (canonEnv 1).o ((canonEnv 1).h.mono (by rw [sig_length, sig_length]; omega)) a t

/-- `sStageRel` domination of `dy` by `(innerAlgK 1).i a (weaken (.s y))`. -/
theorem sStageRel_innerAlgK_i_s (x : Tree (sig 1)) (a : Tree (sig 2)) (y : Tree (sig 1)) (n : ℕ) :
    sStageRel x (dy (fun d => (innerAlgK 1).i d (weaken y)) a (n + 1))
      ((innerAlgK 1).i a (weaken (.s y))) := by
  change sStageRel x (dy (fun d => (innerAlgK 1).i d (weaken y)) a (n + 1))
    ((innerAlgK 1).i a (.s (weaken y)))
  rw [innerAlgK_i_suc_one]
  exact sStageRel_lim x (dy (fun d => (innerAlgK 1).i d (weaken y)) a) n

/-- `sStageRel` domination of `f (n + 1)` by `(innerAlgK 1).i a (weaken (.lim f))`. -/
theorem sStageRel_innerAlgK_i_lim (x : Tree (sig 1)) (a : Tree (sig 2))
    (f : ℕ → Tree (sig 1)) (n : ℕ) :
    sStageRel x ((innerAlgK 1).i a (weaken (f (n + 1))))
      ((innerAlgK 1).i a (weaken (.lim f))) := by
  change sStageRel x ((innerAlgK 1).i a (weaken (f (n + 1))))
    ((innerAlgK 1).i a (.lim fun j => weaken (f j)))
  rw [innerAlgK_i_lim_one]
  exact sStageRel_lim x (fun j => (innerAlgK 1).i a (weaken (f j))) n

/-- Successor lift (`t ↦ t + 1`) on `stT m` for every stage `m : ℕ`. -/
theorem stT_rise : ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))},
    (stT m).R p t P → (stT m).R p (t + 1) (fun v => ∃ a, P a ∧ v = .s a)
  | 0, p, t, P, d => by
    intro q v K pq hK r
    rw [bill, opow_add_one]
    have haux : ∀ j : ℕ, ∃ H : Fam (C (sig 1)), (∀ c, H c → GExt c) ∧
        gBodies.R q (v + ω ^ t * (j : O)) H ∧
        ∀ c, K c → ∀ T, P T → H ((fun e => readScoped (zeroK 1) e T)^[j] c) := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, r, fun _ hc _ _ => hc⟩
      | succ j ihj =>
        obtain ⟨H, hHext, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, ?_, d pq hHext rH, fun c hc T hT => ?_⟩
        · rintro _ ⟨e, he, T, _, rfl⟩
          exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hHext e he) T
        · rw [Function.iterate_succ_apply']
          exact ⟨_, hH c hc T hT, T, hT, rfl⟩
    have sub (n : ℕ) : SPart gBodies.r gBodies.R
        (pair (readScoped (zeroK 1)) K (fun w => ∃ a, P a ∧ w = .s a)) q
        (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := haux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, _, ⟨T, hT, rfl⟩, rfl⟩
      refine ⟨_, hH c hc T hT, ?_⟩
      intro g _ _ w ds₀ c₀ r₀ _ _ u₀ _
      change evalM 0 (evalStage 0 ds₀ c₀ u₀
          (dy (fun e => readScoped (zeroK 1) e T) c (n + 1) g x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀
          (.lim fun j => dy (fun e => readScoped (zeroK 1) e T) c j g x) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (dy (fun e => readScoped (zeroK 1) e T) c (j + 1) g x) w)) n
    refine gBodies.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa _ z hz _
    have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
    obtain ⟨k, hk⟩ := O11Gain2.dyCof hnorm hz
    have hk' : z < v + ω ^ t * ((2 ^ (k + 1) : ℕ) : O) :=
      hk.trans (hnorm.strictMono (by
        exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)))
    exact ⟨q, qa, _, hk', sub k⟩
  | m + 1, p, t, P, d =>
    sRise (stT m) (algsK 2).i Tree.s
      (fun x a b n => by
        rw [stT_r]
        intro ds c _ g _ _ w ds₀ c₀ r₀ _ _ u₀ _
        change evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => (algsK 2).i e b) a (n + 1)) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g ((algsK 2).i a (.s b)) x) w)
        rw [algsK_i_suc_two, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => (algsK 2).i e b) a (j + 1)) x) w)) n)
      d

/-- **Unconditional `STestNodesBase` for `stT m` at every stage `m : ℕ`**
(completing the `stT m` half left open by `0046`). -/
def stTNodesBase (m : ℕ) : STestNodesBase (Tree (sig 2)) where
  A := stT m
  Inv := fun _ => True
  op := fun a y => (innerAlgK 1).i a (weaken y)
  inv_op := fun _ _ _ => trivial
  union := fun h₁ h₂ => stT_union m h₁ h₂
  zero_step := fun {p t P Y} _ d => by
    apply (stT m).project (stT_rise m d)
    rintro x _ _ ⟨a, ha, y, _, rfl⟩
    refine ⟨.s a, ⟨a, ha, rfl⟩, ?_⟩
    rw [stT_r]
    exact sStageRel_succ_le_innerAlgK_i x a (weaken y)
  s_rel := fun x a _ y n => by
    rw [stT_r]
    exact sStageRel_innerAlgK_i_s x a y n
  lim_rel := fun x a _ f n => by
    rw [stT_r]
    exact sStageRel_innerAlgK_i_lim x a f n

/-- Uniform `GoodF₀`-indexed iteration at stage `m : ℕ`, conditional on `STestAskJoin` for `stT m`. -/
theorem stT_nodes_goodF0_of_askJoin (m : ℕ)
    (hAsk : STestAskJoin (stT m) (fun _ => True) (fun a y => (innerAlgK 1).i a (weaken y)))
    {q i : O} {Y : Fam (Tree (sig 1))} (hY : GoodF₀ q i Y)
    {p t : O} {P : Fam (Tree (sig 2))} (d : (stT m).R p t P) :
    (stT m).R p (t + ω ^ i)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P Y) :=
  sTest_nodes_goodF0 (stTNodesBase m) hAsk hY (fun _ _ => trivial) d

/-- **Unconditional `AskFree1` iteration at every stage `m : ℕ`:**
for every ask-free `y : Tree (sig 1)`, `(stT m).R p t P` lifts to `(stT m).R p (t + ω ^ evalM 1 y)`
on `pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one y)`. -/
theorem stT_nodes_askFree1 (m : ℕ) {y : Tree (sig 1)} (hy : AskFree1 y)
    {p t : O} {P : Fam (Tree (sig 2))} (d : (stT m).R p t P) :
    (stT m).R p (t + ω ^ evalM 1 y)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (one y)) :=
  sTest_nodes_askFree1 (stTNodesBase m) hy (fun _ _ => trivial) d

end StageMNodesBase

/-! ### Section 3: Sharp Pointwise-`sVal` `.ask 0` Collapse Counterexample -/

section PointwiseAskCollapse

/-- Branch family for the diagonal `.ask 0` collapse counterexample:
given any target tree `BIG : Tree (sig 1)` and `w : Tree (sig 0)`, `askDiagBranch BIG w`
queries a fresh `w' : Tree (sig 0)` and returns `BIG` iff `evalM 0 w < evalM 0 w'`, else `.z`. -/
noncomputable def askDiagBranch (BIG : Tree (sig 1)) (w : Tree (sig 0)) : Tree (sig 1) :=
  .ask (newSlot (sig 0)) fun w' =>
    if evalM 0 w < evalM 0 (cast (newSlot_get (sig 0)) w') then BIG else .z

/-- Diagonal `.ask 0` tree built from `askDiagBranch BIG`:
queries `w : Tree (sig 0)` and runs `askDiagBranch BIG w`. -/
noncomputable def askDiagTree (BIG : Tree (sig 1)) : Tree (sig 1) :=
  .ask (newSlot (sig 0)) fun w => askDiagBranch BIG (cast (newSlot_get (sig 0)) w)

/-- At every input `x : Tree (sig 0)`, `askDiagTree BIG` evaluates identically to `.z` under
`evalStage 0` (since `¬ evalM 0 x < evalM 0 x`). -/
theorem evalStage_askDiagTree_eq_zero (BIG : Tree (sig 1))
    (ds : List (Tree (sig 1))) (c : C (sig 0)) (u : U (sig 0)) (x : Tree (sig 0)) :
    evalStage 0 ds c u (askDiagTree BIG) x = evalStage 0 ds c u .z x := by
  unfold askDiagTree askDiagBranch
  rw [evalStage_ask_new, evalStage_ask_new]
  simp

/-- Pointwise `stageRel 0` equivalence of `askDiagTree BIG` with `.z`. -/
theorem askDiagTree_stageRel_zero (BIG : Tree (sig 1)) (x : Tree (sig 0)) :
    stageRel 0 x (askDiagTree BIG) .z ∧ stageRel 0 x .z (askDiagTree BIG) := by
  constructor <;> intro ds c q _ _ u _
  · rw [evalStage_askDiagTree_eq_zero]
  · rw [evalStage_askDiagTree_eq_zero]

/-- **Total diagonal collapse:** `sVal (askDiagTree BIG) = sVal .z` for EVERY `BIG : Tree (sig 1)`. -/
theorem sVal_askDiagTree_eq_zero (BIG : Tree (sig 1)) :
    sVal (askDiagTree BIG) = sVal .z :=
  le_antisymm
    (sVal_mono_stageRel fun x => (askDiagTree_stageRel_zero BIG x).1)
    (sVal_mono_stageRel fun x => (askDiagTree_stageRel_zero BIG x).2)

/-- Above floor `evalM 0 w + 1`, `askDiagBranch BIG w` evaluates identically to `BIG`. -/
theorem askDiagBranch_stageRelAt_eq (BIG : Tree (sig 1)) (w : Tree (sig 0)) :
    stageRelAt 0 (evalM 0 w + 1) BIG (askDiagBranch BIG w) ∧
    stageRelAt 0 (evalM 0 w + 1) (askDiagBranch BIG w) BIG := by
  have heq : ∀ x : Tree (sig 0), evalM 0 w + 1 ≤ evalM 0 x →
      ∀ ds c u, evalStage 0 ds c u (askDiagBranch BIG w) x = evalStage 0 ds c u BIG x := by
    intro x hx ds c u
    unfold askDiagBranch
    rw [evalStage_ask_new]
    have hlt : evalM 0 w < evalM 0 x := (lt_add_one (evalM 0 w)).trans_le hx
    have hcast : cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x) = x := by simp
    change evalStage 0 ds c u
      (if evalM 0 w < evalM 0 (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x))
       then BIG else .z) x = evalStage 0 ds c u BIG x
    rw [hcast, if_pos hlt]
  constructor <;> intro x hx ds c q _ _ u _
  · rw [heq x hx]
  · rw [heq x hx]

/-- **Sharp branch-strength preservation below `ε₀`:**
for EVERY `BIG : Tree (sig 1)` and EVERY `w : Tree (sig 0)` with `evalM 0 w < ε₀`,
`sVal (askDiagBranch BIG w) = sVal BIG` — even though `sVal (askDiagTree BIG) = sVal .z`. -/
theorem sVal_askDiagBranch_eq_of_lt_eps0 (BIG : Tree (sig 1)) {w : Tree (sig 0)}
    (hw : evalM 0 w < eps0) :
    sVal (askDiagBranch BIG w) = sVal BIG := by
  have hw1 : evalM 0 w + 1 < eps0 := lt_eps0_add_one hw
  rw [← strAt_eq_sVal_of_lt_eps0 hw1 (askDiagBranch BIG w),
      ← strAt_eq_sVal_of_lt_eps0 hw1 BIG]
  exact le_antisymm
    (strAt_mono_stageRelAt (by omega) (askDiagBranch_stageRelAt_eq BIG w).2)
    (strAt_mono_stageRelAt (by omega) (askDiagBranch_stageRelAt_eq BIG w).1)

/-- Concrete high-strength instantiation (`BIG = pendingK 1 1 .z`):
every branch with `evalM 0 w < ε₀` has `psiN 2 1 (psiN 2 1 0) ≤ sVal (askDiagBranch BIG w)`,
while `sVal (askDiagTree BIG) = sVal .z`. -/
theorem askDiag_pendingK_collapse :
    (∀ w : Tree (sig 0), evalM 0 w < eps0 →
      psiN 2 1 (psiN 2 1 0) ≤ sVal (askDiagBranch (pendingK 1 1 .z) w)) ∧
    sVal (askDiagTree (pendingK 1 1 .z)) = sVal .z := by
  refine ⟨fun w hw => ?_, sVal_askDiagTree_eq_zero _⟩
  rw [sVal_askDiagBranch_eq_of_lt_eps0 (pendingK 1 1 .z) hw]
  exact (multiStrongK_iff_le_strM (N := 2) (k := 0) (by omega)
    (psiN_spec 2 1 (psiN 2 1 0)).2.1 (pendingK 1 1 .z)).mp
    multiStrongK_pendingK_one_one_psiN_psiN_zero

end PointwiseAskCollapse

/-! ### Section 4: Vacuous-Floor Leak in `0046`'s Unconstrained `FloorJoinPred` / `STestAskJoin` -/

section VacuousFloorLeak

/-- Constant `.ask 0 (fun _ => .z)` tree (extensionally identical to `.z` under `evalStage 0`). -/
def askZeroTree : Tree (sig 1) :=
  .ask (newSlot (sig 0)) fun _ => .z

/-- **`FloorJoinPred` is vacuously true at `p = ΩN 1` for EVERY `g : O → O` and EVERY `r < ΩN 2`:**
the universal quantifier `∀ a, E a → ΩN 1 < a → a < ΩN 1 → ...` is empty. -/
theorem floorJoinPred_omegaN_one (g : O → O) {r : O} (hr : r < ΩN 2) :
    FloorJoinPred (ΩN 1) g r :=
  ⟨hr, ⟨ΩN 1, le_rfl, 0, zero_le (a := g (ΩN 1))⟩,
    fun _ _ hgt hlt => absurd (hgt.trans hlt) (lt_irrefl (ΩN 1))⟩

/-- Therefore `GoodF₀ (ΩN 1) r (askFam (fun _ => one .z))` holds for EVERY `r < ΩN 2`,
even though `askZeroTree ∈ askFam (fun _ => one .z)` is extensionally `.z`. -/
theorem goodF0_vacuous_omegaN_one {r : O} (hr : r < ΩN 2) :
    GoodF₀ (ΩN 1) r (askFam (fun _ => one .z)) :=
  GoodF₀.ask_join (g := fun _ => 0)
    (fun q => GoodF₀.zero q (branchFam (fun _ => one .z) q))
    (floorJoinPred_omegaN_one (fun _ => 0) hr)

theorem askZeroTree_mem_askFam_zero :
    askFam (fun _ => one .z) askZeroTree :=
  ⟨fun _ => .z, fun _ => rfl, rfl⟩

/-- **Generic vacuous-floor leak on any `STestNodesBase`:**
under unconstrained `STestAskJoin`, ANY `a` with `S.Inv a` and `S.A.R 0 0 (one a)` is forced
all the way to `S.A.R 0 (ΩN 2) (one (S.op a askZeroTree))`. -/
theorem sTestAskJoin_forces_omegaN_two {α : Type} (S : STestNodesBase α)
    (hAsk : STestAskJoin S.A S.Inv S.op) {a : α} (ha : S.Inv a) (da : S.A.R 0 0 (one a)) :
    S.A.R 0 (ΩN 2) (one (S.op a askZeroTree)) := by
  have hsub : ∀ r < ΩN 2, SPart S.A.r S.A.R (one (S.op a askZeroTree)) 0 (ω ^ r) := by
    intro r hr
    have h1 : S.A.R 0 (0 + ω ^ r) (pair S.op (one a) (askFam (fun _ => one .z))) :=
      sTest_nodes_goodF0 S hAsk (goodF0_vacuous_omegaN_one hr) (by rintro _ rfl; exact ha) da
    rw [zero_add] at h1
    refine ⟨pair S.op (one a) (askFam (fun _ => one .z)), h1, ?_⟩
    rintro x _ _ rfl
    exact ⟨S.op a askZeroTree, ⟨a, rfl, askZeroTree, askZeroTree_mem_askFam_zero, rfl⟩,
      S.A.refl x _⟩
  refine S.A.join ⟨0, le_rfl, ω ^ (0 : O), hsub 0 (omegaN_pos 2)⟩ ?_
  intro a' _ ha'_pos _ z hz _
  have hzw : z < ω ^ (z + 1) :=
    (lt_add_one z).trans_le (right_le_opow (z + 1) one_lt_omega0)
  exact ⟨0, ha'_pos, ω ^ (z + 1), hzw, hsub (z + 1) (omegaN_succ_succ hz)⟩

/-- **Vacuous-floor leak on `stT m`:**
unconstrained `STestAskJoin` for `stT m` forces `(stT m).R 0 (ΩN 2)` on
`(innerAlgK 1).i a (weaken askZeroTree)` for every `a` with `(stT m).R 0 0 (one a)`. -/
theorem sTestAskJoin_stT_forces_omegaN_two (m : ℕ)
    (hAsk : STestAskJoin (stT m) (fun _ => True) (fun a y => (innerAlgK 1).i a (weaken y)))
    {a : Tree (sig 2)} (da : (stT m).R 0 0 (one a)) :
    (stT m).R 0 (ΩN 2) (one ((innerAlgK 1).i a (weaken askZeroTree))) :=
  sTestAskJoin_forces_omegaN_two (stTNodesBase m) hAsk trivial da

/-- **Vacuous-floor leak on `gBodies`:**
unconstrained `STestAskJoin` for `gBodies` forces `gBodies.R 0 (ΩN 2)` on the trivial body
`(algsK 1).b (muK 1) askZeroTree` (and `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 2))` on its `nodeF`
orbit at `pendingK 1 0`). -/
theorem sTestAskJoin_gBodies_forces_omegaN_two
    (hAsk : STestAskJoin gBodies GExt (algsK 1).b) :
    gBodies.R 0 (ΩN 2) (one ((algsK 1).b (muK 1) askZeroTree)) ∧
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ΩN 2))
      (nodeF ((algsK 1).b (muK 1) askZeroTree (pendingK 1 0)) .z .z) := by
  have hnodeB_le_weaken : ∀ (ds₀ : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0))
      (w : Tree (sig 0)) (c : C (sig 1)),
      (∀ g, (∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ v w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (c g v) w)) →
      ∀ (g : U (sig 1)),
      (∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ v w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w)) →
      ∀ (t : Tree (sig 0)) (x : Tree (sig 1)),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB c .z g x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB c (weaken t) g x) w) := by
    intro ds₀ c₀ u₀ w c hc g hg t
    induction t generalizing c with
    | z => intro x; exact le_rfl
    | s t iht =>
      intro x
      have h1 := iht c hc x
      have hc1 : ∀ g', (∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ v w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (g' v) w)) →
          ∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ (g' v) w) <
            evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB c (weaken t) g' v) w) :=
        fun g' hg' v => (hc g' hg' v).trans
          (ConeDownUnrestrictedPsi2.evalM_evalStage_nodeB_gt (weaken t) hc hg' v)
      have h3 : evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB c (weaken t) g x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB (nodeB c (weaken t)) (weaken t) g x) w) :=
        ConeDownUnrestrictedPsi2.evalM_evalStage_nodeB_gt (weaken t) hc1 hg x
      have hdy : dy (fun e => nodeB e (weaken t)) c 1 = nodeB (nodeB c (weaken t)) (weaken t) := rfl
      change evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB c .z g x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (.lim fun j => dy (fun e => nodeB e (weaken t)) c j g x) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact (h1.trans h3.le).trans (hdy ▸ Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ (dy (fun e => nodeB e (weaken t)) c (j + 1) g x) w)) 0)
    | lim f ihf =>
      intro x
      change evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB c .z g x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (.lim fun j => nodeB c (weaken (f j)) g x) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact (ihf 1 c hc x).trans (Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB c (weaken (f (j + 1))) g x) w)) 0)
    | ask i _ => exact absurd i.isLt (by simp [sig])
  have hbranch : ∀ q' : O, gBodies.R 0 (0 + ω ^ (0 : O))
      (pair (algsK 1).b (one (muK 1)) (branchFam (fun _ => one .z) q')) := by
    intro q'
    rw [zero_add, opow_zero]
    intro q v G _ hG d
    rw [bill, opow_one]
    have haux : ∀ n : ℕ, ∃ H : Fam (U (sig 1)), (∀ g, H g → IncStage 0 g) ∧
        sGround.R q (v + (n : O)) H ∧ ∀ g, G g → H ((muK 1)^[n] g) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        exact ⟨G, hG, d, fun _ hg => hg⟩
      | succ n ihn =>
        obtain ⟨H, hHinc, rH, hH⟩ := ihn
        rw [Nat.cast_succ, ← add_assoc]
        have hstep : sGround.R q (v + (n : O) + 1) (pair (fun g b => b g) H (one (muK 1))) := by
          simpa [bill] using gBodies_muK_one (zero_le (a := q)) hHinc rH
        refine ⟨_, ?_, hstep, fun g hg => ?_⟩
        · rintro _ ⟨g, hg, _, rfl, rfl⟩
          exact ConeDownUnrestrictedPsi2.incStage_of_extStage0
            ConeDownUnrestrictedPsi2.extStage0_muK_one (hHinc g hg)
        · rw [Function.iterate_succ_apply']
          exact ⟨_, hH g hg, muK 1, rfl, rfl⟩
    have hsub (n : ℕ) : SPart sGround.r sGround.R
        (pair (fun g b => b g) G (pair (algsK 1).b (one (muK 1)) (branchFam (fun _ => one .z) q')))
        q (v + ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := haux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨g, hg, _, ⟨_, rfl, _, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
      refine ⟨dy (muK 1) g (n + 1), hH g hg, ?_⟩
      intro w ds₀ c₀ r hr hc₀ u₀ hu₀
      have hdy_le : evalM 0 (evalStage 0 ds₀ c₀ u₀ (dy (muK 1) g (n + 1) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB (muK 1) .z g x) w) := by
        change evalM 0 (evalStage 0 ds₀ c₀ u₀ (dy (muK 1) g (n + 1) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (.lim fun j => dy (muK 1) g j x) w)
        rw [evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ (dy (muK 1) g (j + 1) x) w)) n
      have h2 := hnodeB_le_weaken ds₀ c₀ u₀ w (muK 1)
        (ConeDownUnrestrictedPsi2.extStage0_muK_one ds₀ c₀ r w hr hc₀ u₀ hu₀)
        g (hG g hg ds₀ c₀ r w hr hc₀ u₀ hu₀) w x
      have heq : evalStage 0 ds₀ c₀ u₀ ((algsK 1).b (muK 1) .z g x) w =
          evalStage 0 ds₀ c₀ u₀ (nodeB (muK 1) (weaken w) g x) w := by
        change evalStage 0 ds₀ c₀ u₀ (((canonEnv 1).R.alg (newSlot (sig 0))).b (muK 1) .z g x) w = _
        rw [Ready.alg]
        simp only [reqAlgs, foldReqB]
        rw [evalStage_ask_new]
        rfl
      exact (hdy_le.trans h2).trans_eq (congrArg (evalM 0) heq.symm)
    refine sGround.join ⟨q, le_rfl, _, hsub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm : Order.IsNormal (fun s : O => v + s) := isNormal_add_right v
    obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hz
    have hn' : z < v + ((2 ^ (n + 1) : ℕ) : O) :=
      hn.trans (hnorm.strictMono (by
        exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
    exact ⟨q, pa, _, hn', hsub n⟩
  have hsub : ∀ r < ΩN 2, SPart gBodies.r gBodies.R
      (one ((algsK 1).b (muK 1) askZeroTree)) 0 (ω ^ r) := by
    intro r hr
    have h1 := hAsk (p := 0) (t := 0) (q := ΩN 1) (r := r)
      (P := one (muK 1)) (F := fun _ => one .z) (g := fun _ => 0)
      (by rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one)
      gBodies_muK_one hbranch (floorJoinPred_omegaN_one (fun _ => 0) hr)
    rw [zero_add] at h1
    refine ⟨_, h1, ?_⟩
    rintro x _ _ rfl
    exact ⟨_, ⟨muK 1, rfl, askZeroTree, askZeroTree_mem_askFam_zero, rfl⟩, gBodies.refl x _⟩
  have hgb : gBodies.R 0 (ΩN 2) (one ((algsK 1).b (muK 1) askZeroTree)) := by
    refine gBodies.join ⟨0, le_rfl, ω ^ (0 : O), hsub 0 (omegaN_pos 2)⟩ ?_
    intro a' _ ha'_pos _ z hz _
    have hzw : z < ω ^ (z + 1) :=
      (lt_add_one z).trans_le (right_le_opow (z + 1) one_lt_omega0)
    exact ⟨0, ha'_pos, ω ^ (z + 1), hzw, hsub (z + 1) (omegaN_succ_succ hz)⟩
  refine ⟨hgb, ?_⟩
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg0 := hgb le_rfl hG sBase_pendingK_zero
  have hbill : bill 0 (ΩN 2) = ΩN 2 := by
    rw [bill, zero_add]
    exact omegaN_succ_E 1
  rw [hbill] at hg0
  have hg1 : sGround.R 0 (ΩN 2) (one ((algsK 1).b (muK 1) askZeroTree (pendingK 1 0))) := by
    apply sGround.project hg0
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) askZeroTree, rfl, rfl⟩, sGround.refl x _⟩
  exact sOrbit_reflect hg1

end VacuousFloorLeak

/-! ### Section 5: Truncated Epsilon-`α` `SStart` Bridge & `R1Calculator` Checks -/

section TruncatedEpsilonBridge

/-- **Truncated stage-0 `SStart` bridge for any epsilon number `α ≤ ΩN 2`:**
`SNodesB i` for all `i ≤ α` with `i < ΩN 2` yields `SLiftG 0 α (one .z)`. -/
theorem sLiftG_zero_of_nodes_E {α : O} (hE : E α) (hα : α ≤ ΩN 2)
    (hB : ∀ i, i ≤ α → i < ΩN 2 → SNodesB i) :
    SLiftG 0 α (one .z) := by
  intro q v K _ hK d
  rcases lt_or_ge q α with hq | hq
  · have sub (i : O) (l : q ≤ i) (hi : i < α) : SPart gBodies.r gBodies.R
        (pair (readScoped (zeroK 1)) K (one .z)) i (v + ω ^ i) := by
      refine ⟨_, hB i hi.le (hi.trans_le hα) hK (gBodies.weaken d l le_rfl), ?_⟩
      rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    refine gBodies.join ⟨q, le_rfl, _, sub q le_rfl hq⟩ ?_
    intro a e qa _ z hz c
    have hα_pos : 0 < α := zero_lt_one.trans (big hE)
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c hα_pos v hz
    have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e (hy.trans_le hα) fy) (big e)
    have yα : y + 1 < α := plus hE hy (big hE)
    exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
      (le_max_right ..))), sub _ (le_max_left ..) (max_lt hq yα)⟩
  · rcases lt_or_ge α (ΩN 2) with hα_lt | hα_ge
    · have hstep := hB α le_rfl hα_lt hK d
      apply gBodies.project hstep
      rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, hq.trans hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    · apply gBodies_R_large (hα_ge.trans hq)
      rintro _ ⟨c, hc, _, rfl, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_zeroK_one (hK c hc)

/-- **Truncated stage-`m + 1` `SStart` bridge for any epsilon number `α ≤ ΩN 2`:**
`SNodesT m i` for all `i ≤ α` with `i < ΩN 2` yields `(stT (m + 1)).R 0 α (one .z)`. -/
theorem stT_succ_zero_of_nodes_E (m : ℕ) {α : O} (hE : E α) (hα : α ≤ ΩN 2)
    (hT : ∀ i, i ≤ α → i < ΩN 2 → SNodesT m i) :
    (stT (m + 1)).R 0 α (one .z) := by
  intro q v G _ d
  rcases lt_or_ge q α with hq | hq
  · have sub (i : O) (l : q ≤ i) (hi : i < α) : SPart (stT m).r (stT m).R
        (pair (algsK 2).i G (one .z)) i (v + ω ^ i) := by
      refine ⟨_, hT i hi.le (hi.trans_le hα) ((stT m).weaken d l le_rfl), ?_⟩
      rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
      rw [stT_r]
      intro ds c _ g _ _ w
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    refine (stT m).join ⟨q, le_rfl, _, sub q le_rfl hq⟩ ?_
    intro a e qa _ z hz c
    have hα_pos : 0 < α := zero_lt_one.trans (big hE)
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c hα_pos v hz
    have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e (hy.trans_le hα) fy) (big e)
    have yα : y + 1 < α := plus hE hy (big hE)
    exact ⟨_, max_lt qa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
      (le_max_right ..))), sub _ (le_max_left ..) (max_lt hq yα)⟩
  · rcases lt_or_ge α (ΩN 2) with hα_lt | hα_ge
    · have hstep := hT α le_rfl hα_lt d
      apply (stT m).project hstep
      rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, hq.trans hx, rfl⟩, ?_⟩
      rw [stT_r]
      intro ds c _ g _ _ w
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    · exact stT_R_large m (hα_ge.trans hq)

/-- **Truncated multi-stage `SStart` for any epsilon number `α ≤ ΩN 2`.** -/
theorem sMulti_zero_of_nodes_E {α : O} (hE : E α) (hα : α ≤ ΩN 2)
    (hB : ∀ i, i ≤ α → i < ΩN 2 → SNodesB i)
    (hT : ∀ m, ∀ i, i ≤ α → i < ΩN 2 → SNodesT m i) :
    SMulti α .z
  | 0 => sLiftG_zero_of_nodes_E hE hα hB
  | m + 1 => stT_succ_zero_of_nodes_E m hE hα (hT m)

/-- **Truncated `seedK 2` tower & `pendingK 1 2 .z` reflection for any epsilon number `α ≤ ΩN 2`:**
`SMulti α .z` raises `nodeF (seedK 2) .z .z` to `nfp (ω ^ ·) (α + 1)` at all stages and gives
`MultiStrongK 2 0 _ (psiN 2 1 (nfp (ω ^ ·) (α + 1))) (pendingK 1 2 .z)`. -/
theorem multiStrongK_pendingK_of_sMulti_E {α : O} (hα : α ≤ ΩN 2) (h : SMulti α .z) :
    SMulti (Ordinal.nfp (fun x : O => ω ^ x) (α + 1)) (nodeF (seedK 2) .z .z) ∧
    MultiStrongK 2 0 (by omega)
      (psiN 2 1 (Ordinal.nfp (fun x : O => ω ^ x) (α + 1))) (pendingK 1 2 .z) := by
  have htow : SMulti (Ordinal.nfp (fun x : O => ω ^ x) (α + 1)) (nodeF (seedK 2) .z .z) :=
    sMulti_tower h
  refine ⟨htow, ?_⟩
  let β : O := Ordinal.nfp (fun x : O => ω ^ x) (α + 1)
  have hβE : E β := by
    dsimp only [β]
    rw [← phiStep_one_eq_nfp_opow]
    exact phiStep_E 0 α
  have hβ_cap : β ≤ capN 2 := by
    rw [capN_two_eq_nfp]
    apply Ordinal.nfp_le
    intro n
    have hmono : ∀ k : ℕ, (fun x : O => ω ^ x)^[k] (α + 1) ≤ (fun x : O => ω ^ x)^[k] (ΩN 2 + 1) := by
      intro k
      induction k with
      | zero => exact add_le_add hα le_rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact opow_le_opow_right omega0_pos ihk
    exact (hmono n).trans (Ordinal.nfp_le_iff.mp le_rfl n)
  have hpend : SLiftG 0 β (one (pendingK 2 0 .z)) :=
    sLiftG_pendingK_of_nodeF (sLiftG_of_sMulti htow)
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hbody := hpend le_rfl hK gBodies_muK_one
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg := hbody le_rfl hG sBase_pendingK_zero
  have hbill : bill 0 β = β := by
    rw [bill, zero_add]
    exact hβE
  rw [hbill, hbill] at hg
  have hg1 : sGround.R 0 β (one (pendingK 1 1)) := by
    apply sGround.project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z),
      ⟨muK 1, rfl, pendingK 2 0 .z, rfl, rfl⟩, rfl⟩, sGround.refl x _⟩
  have hnode : MultiStrongK 2 0 (by omega) (psiN 2 1 β) (nodeF (pendingK 1 1) .z .z) :=
    sOrbit_reflect hg1
  have hle1 : psiN 2 1 β ≤ strM 2 0 (by omega) (nodeF (pendingK 1 1) .z .z) :=
    (multiStrongK_iff_le_strM (N := 2) (k := 0) (by omega) (psiN_spec 2 1 β).2.1 _).mp hnode
  have hle2 : strM 2 0 (by omega) (nodeF (pendingK 1 1) .z .z) ≤
      strM 2 0 (by omega) (pendingK 1 2 .z) :=
    strM_mono_stageRel (N := 2) (k := 0) (by omega) fun x =>
      stageRel_nodeF_pendingK_le_succ 0 1 x .z
  exact (multiStrongK_iff_le_strM (N := 2) (k := 0) (by omega) (psiN_spec 2 1 β).2.1 _).mpr
    (hle1.trans hle2)

/-- Combined truncated bridge directly from `SNodesB` and `SNodesT` up to `α ≤ ΩN 2` (`E α`). -/
theorem multiStrongK_pendingK_of_nodes_E {α : O} (hE : E α) (hα : α ≤ ΩN 2)
    (hB : ∀ i, i ≤ α → i < ΩN 2 → SNodesB i)
    (hT : ∀ m, ∀ i, i ≤ α → i < ΩN 2 → SNodesT m i) :
    MultiStrongK 2 0 (by omega)
      (psiN 2 1 (Ordinal.nfp (fun x : O => ω ^ x) (α + 1))) (pendingK 1 2 .z) :=
  (multiStrongK_pendingK_of_sMulti_E hα (sMulti_zero_of_nodes_E hE hα hB hT)).2

/-- `R1Calculator` kernel verification for `< ε₀` base ordinals (`by decide`). -/
theorem r1_cone_down_stower_ask_obstructions_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end TruncatedEpsilonBridge

#print axioms eps0_le_of_E
#print axioms multiStrongKF_iff_zero_of_lt_eps0
#print axioms strAt_eq_sVal_of_lt_eps0
#print axioms sTest_nodes_goodF0
#print axioms sTest_nodes_askFree1
#print axioms sStageRel_succ_le_innerAlgK_i
#print axioms stT_rise
#print axioms stTNodesBase
#print axioms stT_nodes_goodF0_of_askJoin
#print axioms stT_nodes_askFree1
#print axioms sVal_askDiagTree_eq_zero
#print axioms sVal_askDiagBranch_eq_of_lt_eps0
#print axioms askDiag_pendingK_collapse
#print axioms floorJoinPred_omegaN_one
#print axioms goodF0_vacuous_omegaN_one
#print axioms sTestAskJoin_forces_omegaN_two
#print axioms sTestAskJoin_stT_forces_omegaN_two
#print axioms sTestAskJoin_gBodies_forces_omegaN_two
#print axioms sLiftG_zero_of_nodes_E
#print axioms stT_succ_zero_of_nodes_E
#print axioms sMulti_zero_of_nodes_E
#print axioms multiStrongK_pendingK_of_sMulti_E
#print axioms multiStrongK_pendingK_of_nodes_E
#print axioms r1_cone_down_stower_ask_obstructions_check

end LogicUnity.CrossRepo.ConeDownSTowerAskObstructions

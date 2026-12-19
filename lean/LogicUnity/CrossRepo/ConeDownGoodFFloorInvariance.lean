import LogicUnity.CrossRepo.ConeDownLaneSTower
import LogicUnity.CrossRepo.ConeDownQIndexedStrength

/-!
# CONE (Down Direction, Level 2) — `< ε₀` Floor-Invariance of `MultiStrongKF`/`strAtF`,
# Syntax-Directed Family Grading `GoodF₀`, Automatic Honesty, and `STest` `nodesK` Reduction

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction: `O ≤ Bheight`, level 2 — Step 2
of the `e0c361e` hand-off in `lanes/main/agents/cone-down-transfer2-report.md` §4) under the
fresh module `LogicUnity.CrossRepo.ConeDownGoodFFloorInvariance`:

- **Section 1 (Sharp `< ε₀` Floor-Invariance):**
  Proves `eps0_le_of_E : E a → eps0 ≤ a`, `E_eps0`, `eps0_lt_omegaN_one`, and for all `q < eps0`:
  `MultiStrongKF N k hkN q α P ↔ MultiStrongKF N k hkN 0 α P`,
  `strAtF N k hkN q P = strAtF N k hkN 0 P`, and `strAt N k hkN q T = strM N k hkN T`
  (in particular `strAt 2 0 _ q T = sVal T`).
- **Section 2 (Binary Union Closure & `floorJoin` Soundness):**
  Proves binary union closure for `groundK`, `LiftK`, `extBodiesK`, `stage0`, `stageT`,
  `MultiStrongKF`, `sGround`, `gBodies`, `stage0S`, and `stT m` (via `max`-pigeonhole on
  `CofK`/`SCof`); proves floor-indexed `succ` and `lim` closure for `MultiStrongKF`; defines
  `FloorJoinPred`/`floorJoin` and proves `add_omegaN_one_le_floorJoin` and
  `multiStrongKF_askFam_of_floorJoin`.
- **Section 3 (Syntax-Directed Family Grading `GoodF₀` & Automatic Honesty):**
  Defines `GoodF₀ : O → O → Fam (Tree (sig 1)) → Prop` inductively (`zero`, `weaken`, `subset`,
  `union`, `succ`, `lim`, `ask_join`), proves unconditional soundness
  `goodF0_sound : GoodF₀ p i Y → MultiStrongKF 2 0 _ p i Y`, `< ε₀` floor-drop soundness,
  exact `AskFree1` inclusion `goodF0_of_askFree1`, and `floorJoin` diagonalization.
- **Section 4 (`GoodF₀`-Indexed `nodesK` on `STest` — `gBodies` and `stT m`):**
  Proves `sTest_nodes_goodF0` on any `STestNodesBase` scheme (union closure, `zero_step`,
  `s_rel`, `lim_rel`) given `STestAskJoin`, plus unconditional `sTest_nodes_askFree1`;
  discharges all `STestNodesBase` obligations unconditionally for `gBodies` (with `(algsK 1).b`),
  yielding `gBodies_nodes_goodF0_of_askJoin` and unconditional `gBodies_nodes_askFree1`, and
  proves binary union closure (`stT_union`) and successor lift (`stT_succ`) for `stT m`.
- **Section 5 (Pointwise `nodeB` Domination Below `(algsK 1).b` & `< ε₀` Family Lower Bound):**
  Proves `stageRel 0 w (nodeB c (weaken w) g x) (((algsK 1).b c y) g x)` and deduces
  `strAtF 2 0 _ q { nodeB c (weaken w) g x | q ≤ evalM 0 w } ≤ sVal (((algsK 1).b c y) g x)`
  for all `q < eps0`.
-/

namespace LogicUnity.CrossRepo.ConeDownGoodFFloorInvariance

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

/-! ### Section 1: Sharp `< ε₀` Floor-Invariance of `MultiStrongKF`, `strAtF`, and `strAt` -/

section FloorInvariance

/-- `ε₀ = sup_n ω↑↑n = nfp (ω ^ ·) 0`. -/
noncomputable abbrev eps0 : O :=
  Ordinal.nfp (fun x : O => ω ^ x) 0

/-- Every epsilon number (`ω ^ a = a`) is at least `ε₀`. -/
theorem eps0_le_of_E {a : O} (ea : E a) : eps0 ≤ a := by
  apply Ordinal.nfp_le
  intro n
  have hlt : (fun x : O => ω ^ x)^[n] 0 < a := by
    induction n with
    | zero => exact (zero_lt_one).trans (big ea)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact pow ea ih
  exact hlt.le

/-- `ε₀` is itself an epsilon number (`ω ^ ε₀ = ε₀`). -/
theorem E_eps0 : E eps0 := by
  rw [O6Gain2.E]
  apply le_antisymm
  · have hlt_iter : ∀ n : ℕ, (fun x : O => ω ^ x)^[n] 0 < (fun x : O => ω ^ x)^[n + 1] 0 := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (isNormal_opow one_lt_omega0).strictMono ihm
    have hlim : Order.IsSuccLimit eps0 := by
      rw [Ordinal.isSuccLimit_iff]
      refine ⟨?_, ?_⟩
      · have hpos : (0 : O) < eps0 := by
          have h1 : (1 : O) = (fun x : O => ω ^ x)^[1] 0 := by simp
          exact zero_lt_one.trans_le (h1 ▸ Ordinal.nfp_le_iff.mp le_rfl 1)
        exact hpos.ne'
      · intro b hb
        have hex : ∃ n : ℕ, b < (fun x : O => ω ^ x)^[n] 0 := by
          by_contra! hall
          exact hb.1.not_ge (Ordinal.nfp_le hall)
        obtain ⟨n, hn⟩ := hex
        have hsucc_lt : b + 1 < (fun x : O => ω ^ x)^[n + 1] 0 :=
          (Order.add_one_le_of_lt hn).trans_lt (hlt_iter n)
        exact hb.2 (lt_add_one b) (hsucc_lt.trans_le (Ordinal.nfp_le_iff.mp le_rfl (n + 1)))
    rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    apply Ordinal.iSup_le
    rintro ⟨x, hx⟩
    have hex : ∃ n : ℕ, x < (fun y : O => ω ^ y)^[n] 0 := by
      by_contra! hall
      exact hx.not_ge (Ordinal.nfp_le hall)
    obtain ⟨n, hn⟩ := hex
    have hpow : ω ^ x ≤ (fun y : O => ω ^ y)^[n + 1] 0 := by
      rw [Function.iterate_succ_apply']
      exact opow_le_opow_right omega0_pos hn.le
    exact hpow.trans (Ordinal.nfp_le_iff.mp le_rfl (n + 1))
  · exact right_le_opow _ one_lt_omega0

/-- `ε₀ < Ω₁`. -/
theorem eps0_lt_omegaN_one : eps0 < ΩN 1 := by
  have hiter : ∀ n : ℕ, (fun x : O => ω ^ x)^[n] 0 < ΩN 1 := by
    intro n
    induction n with
    | zero => exact omegaN_pos 1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact omegaN_succ_pow (k := 0) ih
  have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((1 : ℕ) : Ordinal.{0})) := by
    rw [Cardinal.lift_id, Cardinal.mk_nat]
    exact aleph0_lt_aleph_succ 0
  exact (Ordinal.nfp_le fun m =>
    Ordinal.le_iSup (fun j => (fun x : O => ω ^ x)^[j] 0) m).trans_lt
    (iSup_lt_omegaN_succ (k := 0) hnat hiter)

/-- **Sharp `< ε₀` floor-drop for `MultiStrongKF`.**
If `q < ε₀`, then `MultiStrongKF N k hkN q α P` implies `MultiStrongKF N k hkN 0 α P`, because
every epsilon number `a` (`E a`) in `(MTest N k hkN).join` automatically satisfies `q < ε₀ ≤ a`. -/
theorem multiStrongKF_zero_of_lt_eps0 {N k : ℕ} (hkN : k < N) {q α : O} (hq : q < eps0)
    {P : Fam (Tree (sig (k + 1)))} (h : MultiStrongKF N k hkN q α P) :
    MultiStrongKF N k hkN 0 α P := by
  have hfirst : PartK k (MTest N k hkN).r (MTest N k hkN).R P 0 (ΩN (k + 1)) :=
    ⟨P, multiStrongKF_omegaN_all hkN 0 P, fun x _ v hv => ⟨v, hv, (MTest N k hkN).refl x v⟩⟩
  refine (MTest N k hkN).join ⟨0, le_rfl, ΩN (k + 1), hfirst⟩ ?_
  intro a ea _ _ z hz _
  have hqa : q < a := hq.trans_le (eps0_le_of_E ea)
  exact ⟨q, hqa, α, hz, P, h, fun x _ v hv => ⟨v, hv, (MTest N k hkN).refl x v⟩⟩

/-- **Sharp `< ε₀` floor-invariance equivalence for `MultiStrongKF`.** -/
theorem multiStrongKF_iff_zero_of_lt_eps0 {N k : ℕ} (hkN : k < N) {q α : O} (hq : q < eps0)
    (P : Fam (Tree (sig (k + 1)))) :
    MultiStrongKF N k hkN q α P ↔ MultiStrongKF N k hkN 0 α P :=
  ⟨multiStrongKF_zero_of_lt_eps0 hkN hq, fun h => multiStrongKF_weaken h (zero_le (a := q)) le_rfl⟩

/-- **Sharp `< ε₀` floor-invariance for `strAtF`.** -/
theorem strAtF_eq_zero_of_lt_eps0 {N k : ℕ} (hkN : k < N) {q : O} (hq : q < eps0)
    (P : Fam (Tree (sig (k + 1)))) :
    strAtF N k hkN q P = strAtF N k hkN 0 P := by
  unfold strAtF
  congr 1
  ext γ
  exact and_congr_right fun _ => multiStrongKF_iff_zero_of_lt_eps0 hkN hq P

/-- **Sharp `< ε₀` floor-invariance for `strAt` / `strM`.** -/
theorem strAt_eq_strM_of_lt_eps0 {N k : ℕ} (hkN : k < N) {q : O} (hq : q < eps0)
    (T : Tree (sig (k + 1))) :
    strAt N k hkN q T = strM N k hkN T :=
  strAtF_eq_zero_of_lt_eps0 hkN hq (one T)

/-- Level-2 (`N = 2, k = 0`) specialization: `strAt 2 0 _ q T = sVal T` for all `q < ε₀`. -/
theorem strAt_eq_sVal_of_lt_eps0 {q : O} (hq : q < eps0) (T : Tree (sig 1)) :
    strAt 2 0 (by omega) q T = sVal T :=
  strAt_eq_strM_of_lt_eps0 (N := 2) (k := 0) (by omega) hq T

end FloorInvariance

/-! ### Section 2: Binary Union Closure (`MTest`, `sGround`, `gBodies`, `stT`) & `floorJoin` -/

section UnionAndFloorJoin

/-- Binary union of families. -/
def unionFam {α : Type} (P Q : Fam α) : Fam α :=
  fun x => P x ∨ Q x

/-- Image of a family under a unary constructor. -/
def succFam {α : Type} (s : α → α) (P : Fam α) : Fam α :=
  fun y => ∃ x, P x ∧ y = s x

/-- Image of a sequence of families under a limit constructor. -/
def limFam {α : Type} (l : (ℕ → α) → α) (F : ℕ → Fam α) : Fam α :=
  fun y => ∃ f : ℕ → α, (∀ n, F n (f n)) ∧ y = l f

/-- Family of `.ask (newSlot (sig 0))` trees whose branch at `x : Tree (sig 0)` lies in `F x`. -/
def askFam (F : Tree (sig 0) → Fam (Tree (sig 1))) : Fam (Tree (sig 1)) :=
  fun y => ∃ f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1),
    (∀ x : Tree (sig 0), F x (f (cast (newSlot_get (sig 0)).symm x))) ∧
    y = .ask (newSlot (sig 0)) f

/-- Union of branches `F x` over all `x : Tree (sig 0)` with `q ≤ evalM 0 x`. -/
def branchFam (F : Tree (sig 0) → Fam (Tree (sig 1))) (q : O) : Fam (Tree (sig 1)) :=
  fun y => ∃ x : Tree (sig 0), q ≤ evalM 0 x ∧ F x y

theorem pair_union_right {α β : Type} (op : α → β → α) (G : Fam α) (P Q : Fam β) :
    pair op G (unionFam P Q) = unionFam (pair op G P) (pair op G Q) := by
  funext z
  apply propext
  constructor
  · rintro ⟨g, hg, b, hb | hb, rfl⟩
    · exact Or.inl ⟨g, hg, b, hb, rfl⟩
    · exact Or.inr ⟨g, hg, b, hb, rfl⟩
  · rintro (⟨g, hg, b, hb, rfl⟩ | ⟨g, hg, b, hb, rfl⟩)
    · exact ⟨g, hg, b, Or.inl hb, rfl⟩
    · exact ⟨g, hg, b, Or.inr hb, rfl⟩

/-- Binary union closure for `groundK` (using `max` pigeonhole on `CofK`). -/
theorem groundK_union {N k : ℕ} {p t : O} {P Q : Fam (U (sig k))}
    (hP : (groundK N k).R p t P) (hQ : (groundK N k).R p t Q) :
    (groundK N k).R p t (unionFam P Q) := by
  refine ⟨?_, ?_⟩
  · rintro u (hu | hu) x hx
    · exact hP.1 hu hx
    · exact hQ.1 hu hx
  · intro a pa ha_lt hc
    by_cases hP_cof : CofK k P a
    · exact hP.2 pa ha_lt hP_cof
    · by_cases hQ_cof : CofK k Q a
      · exact hQ.2 pa ha_lt hQ_cof
      · exfalso
        simp only [CofK, not_forall, not_exists, not_and, not_lt] at hP_cof hQ_cof
        obtain ⟨u₁, hu₁, h1⟩ := hP_cof
        obtain ⟨u₂, hu₂, h2⟩ := hQ_cof
        obtain ⟨g, hg | hg, x, hx, hgx⟩ := hc (max u₁ u₂) (max_lt hu₁ hu₂)
        · exact (h1 g hg x ((le_max_left u₁ u₂).trans hx)).not_gt hgx
        · exact (h2 g hg x ((le_max_right u₁ u₂).trans hx)).not_gt hgx

/-- Binary union closure propagates across `LiftK`. -/
theorem liftK_union {N k : ℕ} {α β : Type} {A : TestK N k α} {op : α → β → α}
    (hA : ∀ {p t : O} {G₁ G₂ : Fam α}, A.R p t G₁ → A.R p t G₂ → A.R p t (unionFam G₁ G₂))
    {p t : O} {P Q : Fam β} (hP : LiftK N k A op p t P) (hQ : LiftK N k A op p t Q) :
    LiftK N k A op p t (unionFam P Q) := by
  intro q v G pq d
  rw [pair_union_right]
  exact hA (hP pq d) (hQ pq d)

/-- Binary union closure for `extBodiesK`. -/
theorem extBodiesK_union {N k : ℕ} (hkN : k < N) {p t : O} {P Q : Fam (C (sig k))}
    (hP : (extBodiesK N k hkN).R p t P) (hQ : (extBodiesK N k hkN).R p t Q) :
    (extBodiesK N k hkN).R p t (unionFam P Q) :=
  ⟨fun c hc => hc.elim (hP.1 c) (hQ.1 c),
    liftK_union (fun h1 h2 => groundK_union h1 h2) hP.2 hQ.2⟩

/-- Binary union closure for `stage0`. -/
theorem stage0_union {N k : ℕ} (hkN : k < N) {p t : O} {P Q : Fam (Tree (sig (k + 1)))}
    (hP : (stage0 N k hkN).R p t P) (hQ : (stage0 N k hkN).R p t Q) :
    (stage0 N k hkN).R p t (unionFam P Q) := by
  intro q v K pq d
  change (extBodiesK N k hkN).R q (bill v t) (pair (readScoped (zeroK k)) K (unionFam P Q))
  rw [pair_union_right]
  exact extBodiesK_union hkN (hP pq d) (hQ pq d)

/-- Binary union closure for `stageT N k hkN m`. -/
theorem stageT_union {N k : ℕ} (hkN : k < N) :
    ∀ (m : ℕ) {p t : O} {P Q : Fam (Tree (sig (k + 1)))},
      (stageT N k hkN m).R p t P → (stageT N k hkN m).R p t Q →
      (stageT N k hkN m).R p t (unionFam P Q)
  | 0, _, _, _, _, hP, hQ => stage0_union hkN hP hQ
  | m + 1, _, _, _, _, hP, hQ =>
    liftK_union (fun h1 h2 => stageT_union hkN m h1 h2) hP hQ

/-- Binary union closure for `MultiStrongKF`. -/
theorem multiStrongKF_union {N k : ℕ} (hkN : k < N) {p t : O}
    {P Q : Fam (Tree (sig (k + 1)))}
    (hP : MultiStrongKF N k hkN p t P) (hQ : MultiStrongKF N k hkN p t Q) :
    MultiStrongKF N k hkN p t (unionFam P Q) :=
  fun m => stageT_union hkN m (hP m) (hQ m)

/-- Binary union closure for `sGround` (using `max` pigeonhole on `SCof`). -/
theorem sGround_union {p t : O} {P Q : Fam (U (sig 1))}
    (hP : sGround.R p t P) (hQ : sGround.R p t Q) :
    sGround.R p t (unionFam P Q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro g (hg | hg)
    · exact hP.1 hg
    · exact hQ.1 hg
  · rintro g (hg | hg) x hx hlt
    · exact hP.2.1 hg hx hlt
    · exact hQ.2.1 hg hx hlt
  · intro a pa ha hc
    by_cases hP_cof : SCof P a
    · exact hP.2.2 pa ha hP_cof
    · by_cases hQ_cof : SCof Q a
      · exact hQ.2.2 pa ha hQ_cof
      · exfalso
        simp only [SCof, not_forall, not_exists, not_and, not_lt] at hP_cof hQ_cof
        obtain ⟨u₁, hu₁, h1⟩ := hP_cof
        obtain ⟨u₂, hu₂, h2⟩ := hQ_cof
        obtain ⟨g, hg | hg, x, hx, hgx⟩ := hc (max u₁ u₂) (max_lt hu₁ hu₂)
        · exact (h1 g hg x ((le_max_left u₁ u₂).trans hx)).not_gt hgx
        · exact (h2 g hg x ((le_max_right u₁ u₂).trans hx)).not_gt hgx

/-- Binary union closure for `gBodies`. -/
theorem gBodies_union {p t : O} {P Q : Fam (C (sig 1))}
    (hP : gBodies.R p t P) (hQ : gBodies.R p t Q) :
    gBodies.R p t (unionFam P Q) := by
  intro q v G pq hG d
  rw [pair_union_right]
  exact sGround_union (hP pq hG d) (hQ pq hG d)

/-- Binary union closure for `stage0S`. -/
theorem stage0S_union {p t : O} {P Q : Fam (Tree (sig 2))}
    (hP : stage0S.R p t P) (hQ : stage0S.R p t Q) :
    stage0S.R p t (unionFam P Q) := by
  intro q v K pq hK d
  change gBodies.R q (bill v t) (pair (readScoped (zeroK 1)) K (unionFam P Q))
  rw [pair_union_right]
  exact gBodies_union (hP pq hK d) (hQ pq hK d)

/-- Binary union closure for `stT m`. -/
theorem stT_union : ∀ (m : ℕ) {p t : O} {P Q : Fam (Tree (sig 2))},
    (stT m).R p t P → (stT m).R p t Q → (stT m).R p t (unionFam P Q)
  | 0, _, _, _, _, hP, hQ => stage0S_union hP hQ
  | m + 1, _, _, _, _, hP, hQ => by
    intro q v G pq d
    rw [pair_union_right]
    exact stT_union m (hP pq d) (hQ pq d)

private theorem algsK_i_s (k : ℕ) (a b : Tree (sig (k + 1))) :
    (algsK (k + 1)).i a (.s b) = .lim fun j => dy (fun d => (algsK (k + 1)).i d b) a j := by
  change ((canonEnv (k + 1)).R.alg (newSlot (sig k))).i a (.s b) =
    .lim fun j => dy (fun d => ((canonEnv (k + 1)).R.alg (newSlot (sig k))).i d b) a j
  rw [Ready.alg]
  rfl

private theorem algsK_b_s (k : ℕ) (c : C (sig (k + 1))) (y : Tree (sig (k + 1))) :
    (algsK (k + 1)).b c (.s y) =
      fun g x => .lim fun j => dy (fun d => (algsK (k + 1)).b d y) c j g x := by
  change ((canonEnv (k + 1)).R.alg (newSlot (sig k))).b c (.s y) =
    fun g x => .lim fun j => dy (fun d => ((canonEnv (k + 1)).R.alg (newSlot (sig k))).b d y) c j g x
  rw [Ready.alg]
  rfl

private theorem algsK_b_lim (k : ℕ) (c : C (sig (k + 1))) (f : ℕ → Tree (sig (k + 1))) :
    (algsK (k + 1)).b c (.lim f) =
      fun g x => .lim fun j => (algsK (k + 1)).b c (f j) g x := by
  change ((canonEnv (k + 1)).R.alg (newSlot (sig k))).b c (.lim f) =
    fun g x => .lim fun j => ((canonEnv (k + 1)).R.alg (newSlot (sig k))).b c (f j) g x
  rw [Ready.alg]
  rfl

/-- Floor-indexed successor closure for `MultiStrongKF`. -/
theorem multiStrongKF_succ {N k : ℕ} (hkN : k < N) {p α : O} {P : Fam (Tree (sig (k + 1)))}
    (hP : MultiStrongKF N k hkN p α P) :
    MultiStrongKF N k hkN p (α + 1) (succFam .s P) := by
  intro m
  cases m with
  | zero =>
    intro q v K pq d
    rw [bill, opow_add_one]
    apply rollK (extBodiesK N k hkN) (readScoped (zeroK k)) d (opow_pos α omega0_pos)
    · intro w G hw
      exact hP 0 pq hw
    · rintro x _ _ ⟨c, hc, _, ⟨t, ht, rfl⟩, rfl⟩ n
      refine ⟨c, hc, t, ht, ?_⟩
      intro q' hq' g hg
      change evalM k (dy (fun d => readScoped (zeroK k) d t) c (n + 1) g x) ≤
        evalM k (readScoped (zeroK k) c (.s t) g x)
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM k (dy (fun d => readScoped (zeroK k) d t) c (j + 1) g x)) n
  | succ m =>
    intro q v G pq d
    rw [bill, opow_add_one]
    apply rollK (stageT N k hkN m) (algsK (k + 1)).i d (opow_pos α omega0_pos)
    · intro w H hw
      exact hP (m + 1) pq hw
    · rintro x _ _ ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ n
      refine ⟨a, ha, b, hb, ?_⟩
      rw [stageT_r]
      intro ds c q' hq' hc u hu
      rw [algsK_i_s, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM k (evalStage k ds c u (dy (fun d => (algsK (k + 1)).i d b) a (j + 1)) x)) n

/-- Floor-indexed limit closure for `MultiStrongKF`. -/
theorem multiStrongKF_lim {N k : ℕ} (hkN : k < N) {p : O} {f : ℕ → O}
    {Fs : ℕ → Fam (Tree (sig (k + 1)))}
    (hFs : ∀ n, MultiStrongKF N k hkN p (f n) (Fs n)) :
    MultiStrongKF N k hkN p (⨆ n : ℕ, f (n + 1)) (limFam .lim Fs) := by
  have sub (n : ℕ) : PartK k (MTest N k hkN).r (MTest N k hkN).R (limFam .lim Fs) p (f (n + 1)) := by
    refine ⟨Fs (n + 1), hFs (n + 1), ?_⟩
    rintro x _ _ ⟨g, hg, rfl⟩
    refine ⟨g (n + 1), hg (n + 1), ?_⟩
    intro ds c q hq hc u hu
    rw [evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (g (j + 1)) x)) n
  refine (MTest N k hkN).join ⟨p, le_rfl, f 1, sub 0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hz
  exact ⟨p, pa, f (n + 1), hn, sub n⟩

/-- Hull floor-join predicate at level 0 (`N = 2, k = 0`): `t` is reachable from `g : O → O`
above floor `p` via the `GenHull [baseN 2] (fsN 2 0)` join rule. -/
def FloorJoinPred (p : O) (g : O → O) (t : O) : Prop :=
  t < ΩN 2 ∧
  (∃ b ≤ p, ∃ w, w ≤ g b) ∧
  (∀ a, E a → p < a → a < ΩN 1 → ∀ z < t, GenHull [baseN 2] (fsN 2 0) a z →
    ∃ q < a, z < g q)

/-- Hull floor-join operator `floorJoin p g`. -/
noncomputable def floorJoin (p : O) (g : O → O) : O :=
  sSup {t : O | FloorJoinPred p g t}

theorem floorJoinPred_zero (p : O) (g : O → O) : FloorJoinPred p g 0 :=
  ⟨omegaN_pos 2, ⟨p, le_rfl, 0, zero_le (a := g p)⟩, fun _ _ _ _ z hz _ => (not_lt_of_ge (zero_le (a := z)) hz).elim⟩

theorem floorJoin_le_omegaN (p : O) (g : O → O) : floorJoin p g ≤ ΩN 2 :=
  csSup_le' fun _ h => h.1.le

theorem le_floorJoin {p t : O} {g : O → O} (h : FloorJoinPred p g t) : t ≤ floorJoin p g :=
  le_csSup ⟨ΩN 2, fun _ ht => ht.1.le⟩ h

/-- Diagonalization rule via `interpolate_gen`: if `bill D q ≤ g q` for all `q < Ω₁` and
`D + Ω₁ < Ω₂`, then `FloorJoinPred p g (D + Ω₁)` and `D + Ω₁ ≤ floorJoin p g`. -/
theorem floorJoinPred_add_omegaN_one {p D : O} {g : O → O}
    (hD : D + ΩN 1 < ΩN 2) (hg : ∀ q < ΩN 1, bill D q ≤ g q) :
    FloorJoinPred p g (D + ΩN 1) := by
  refine ⟨hD, ⟨p, le_rfl, 0, zero_le (a := g p)⟩, ?_⟩
  intro a ea _ ha_lt z hz hc
  have hz' : z < bill D (ΩN 1) := by
    rwa [bill, omegaN_succ_E 0]
  obtain ⟨y, hy, fy, hm⟩ :=
    interpolate_gen (N := 2) (k := 0) (by omega) ea hc (omegaN_pos 1) D hz'
  have hya : y < a := oldHull_gen (N := 2) (k := 0) (by omega) ea hy fy
  have hy1a : y + 1 < a := plus ea hya (big ea)
  have hlt : z < bill D (y + 1) := hm
  exact ⟨y + 1, hy1a, hlt.trans_le (hg (y + 1) (hy1a.trans ha_lt))⟩

theorem add_omegaN_one_le_floorJoin {p D : O} {g : O → O}
    (hD : D + ΩN 1 < ΩN 2) (hg : ∀ q < ΩN 1, bill D q ≤ g q) :
    D + ΩN 1 ≤ floorJoin p g :=
  le_floorJoin (floorJoinPred_add_omegaN_one hD hg)

/-- `askFam` soundness from `FloorJoinPred`: if each threshold branch family `branchFam F q`
has `MultiStrongKF` strength `g q` at floor `q`, and `FloorJoinPred p g t`, then `askFam F`
has `MultiStrongKF` strength `t` at floor `p`. -/
theorem multiStrongKF_askFam_of_floorJoin {p t : O}
    {F : Tree (sig 0) → Fam (Tree (sig 1))} {g : O → O}
    (hbr : ∀ q, MultiStrongKF 2 0 (by omega) q (g q) (branchFam F q))
    (hj : FloorJoinPred p g t) :
    MultiStrongKF 2 0 (by omega) p t (askFam F) := by
  have hdrop : ∀ q, DropK 0 (stageRel 0) q (askFam F) (branchFam F q) := by
    rintro q x hx _ ⟨f, hf, rfl⟩
    refine ⟨f (cast (newSlot_get (sig 0)).symm x), ⟨x, hx, hf x⟩, ?_⟩
    intro ds c q' hq' hc u hu
    rw [evalStage_ask_new]
  obtain ⟨_, ⟨b, bp, w, hw⟩, co⟩ := hj
  refine (MTest 2 0 (by omega)).join
    ⟨b, bp, w, branchFam F b, multiStrongKF_weaken (hbr b) le_rfl hw, hdrop b⟩ ?_
  intro a ea pa ha_lt z hz hc
  obtain ⟨q, qa, hzg⟩ := co a ea pa ha_lt z hz hc
  exact ⟨q, qa, g q, hzg, branchFam F q, hbr q, hdrop q⟩

end UnionAndFloorJoin

/-! ### Section 3: Syntax-Directed Family Grading `GoodF₀` and Automatic Honesty -/

section GoodF0

/-- Syntax-directed inductive grading of families `Y : Fam (Tree (sig 1))` at floor `p` and
strength index `i`, closed under `zero`, `weaken`, `subset`, `union`, `succ`, `lim`, and
`floorJoin`-based `ask_join`. -/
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

/-- **Automatic honesty of `GoodF₀`:** every `GoodF₀ p i Y` derivation is unconditionally sound
for `MultiStrongKF 2 0 _ p i Y`. -/
theorem goodF0_sound {p i : O} {Y : Fam (Tree (sig 1))} (h : GoodF₀ p i Y) :
    MultiStrongKF 2 0 (by omega) p i Y := by
  induction h with
  | zero p Y =>
    exact multiStrongKF_weaken (multiStrongKF_omegaN_all (N := 2) (k := 0) (by omega) p Y)
      le_rfl (zero_le (a := ΩN 1))
  | weaken _ hpq hji ih =>
    exact multiStrongKF_weaken ih hpq hji
  | subset _ hsub ih =>
    apply (MTest 2 0 (by omega)).project ih
    intro x _ v hv
    exact ⟨v, hsub v hv, (MTest 2 0 (by omega)).refl x v⟩
  | union _ _ ih₁ ih₂ =>
    exact multiStrongKF_union (N := 2) (k := 0) (by omega) ih₁ ih₂
  | succ _ ih =>
    exact multiStrongKF_succ (N := 2) (k := 0) (by omega) ih
  | lim _ ih =>
    exact multiStrongKF_lim (N := 2) (k := 0) (by omega) ih
  | ask_join _ hj ih =>
    exact multiStrongKF_askFam_of_floorJoin ih hj

/-- `GoodF₀` honesty stated via `strAtF`. -/
theorem goodF0_le_strAtF {p i : O} {Y : Fam (Tree (sig 1))}
    (h : GoodF₀ p i Y) (hi : i < ΩN 2) :
    i ≤ strAtF 2 0 (by omega) p Y :=
  (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) hi Y).mp (goodF0_sound h)

/-- Combined with Section 1: any `GoodF₀ q i Y` derivation at floor `q < ε₀` automatically
drops to floor `0` (`MultiStrongKF 2 0 _ 0 i Y`). -/
theorem goodF0_sound_zero_of_lt_eps0 {q i : O} {Y : Fam (Tree (sig 1))}
    (hq : q < eps0) (h : GoodF₀ q i Y) :
    MultiStrongKF 2 0 (by omega) 0 i Y :=
  multiStrongKF_zero_of_lt_eps0 (N := 2) (k := 0) (by omega) hq (goodF0_sound h)

/-- Ask-free predicate on `Tree (sig 1)`. -/
def AskFree1 : Tree (sig 1) → Prop
  | .z => True
  | .s t => AskFree1 t
  | .lim f => ∀ n : ℕ, AskFree1 (f n)
  | .ask _ _ => False

/-- Every ask-free level-1 tree `y` satisfies `GoodF₀ 0 (evalM 1 y) (one y)`. -/
theorem goodF0_of_askFree1 {y : Tree (sig 1)} (hy : AskFree1 y) :
    GoodF₀ 0 (evalM 1 y) (one y) := by
  induction y with
  | z =>
    rw [evalM_zero_tree]
    exact GoodF₀.zero 0 (one .z)
  | s t ih =>
    rw [evalM_succ_tree]
    have hsucc : GoodF₀ 0 (evalM 1 t + 1) (succFam .s (one t)) :=
      GoodF₀.succ (ih hy)
    refine GoodF₀.subset hsucc ?_
    rintro _ rfl
    exact ⟨t, rfl, rfl⟩
  | lim f ih =>
    rw [evalM_lim_tree]
    have hlim : GoodF₀ 0 (⨆ n : ℕ, evalM 1 (f (n + 1))) (limFam .lim (fun n => one (f n))) :=
      GoodF₀.lim fun n => ih n (hy n)
    refine GoodF₀.subset hlim ?_
    rintro _ rfl
    exact ⟨f, fun _ => rfl, rfl⟩
  | ask _ _ =>
    exact False.elim hy

/-- Diagonalization in `GoodF₀`: if `branchFam F q` is `GoodF₀ q (bill D q)` for all `q < Ω₁`,
then `askFam F` is `GoodF₀ p (D + Ω₁)` (whenever `D + Ω₁ < Ω₂`). -/
theorem goodF0_askFam_diag {p D : O} {F : Tree (sig 0) → Fam (Tree (sig 1))}
    (hD : D + ΩN 1 < ΩN 2)
    (hbr : ∀ q < ΩN 1, GoodF₀ q (bill D q) (branchFam F q)) :
    GoodF₀ p (D + ΩN 1) (askFam F) := by
  let g : O → O := fun q => if q < ΩN 1 then bill D q else 0
  refine GoodF₀.ask_join (g := g) ?_ ?_
  · intro q
    by_cases hq : q < ΩN 1
    · simpa [g, hq] using hbr q hq
    · simpa [g, hq] using GoodF₀.zero q (branchFam F q)
  · exact floorJoinPred_add_omegaN_one hD fun q hq => by simp [g, hq]

end GoodF0

/-! ### Section 4: `GoodF₀`-Indexed `nodesK` on `STest` (`gBodies` and `stT m`) -/

section STestNodesGoodF0

/-- The single remaining `ask_join` hypothesis for `GoodF₀`-indexed `nodesK` on an `STest`
scheme `(A, Inv, op)`. -/
def STestAskJoin {α : Type} (A : STest α) (Inv : α → Prop) (op : α → Tree (sig 1) → α) : Prop :=
  ∀ ⦃p t q r : O⦄ ⦃P : Fam α⦄ ⦃F : Tree (sig 0) → Fam (Tree (sig 1))⦄ ⦃g : O → O⦄,
    (∀ a, P a → Inv a) → A.R p t P →
    (∀ q', A.R p (t + ω ^ (g q')) (pair op P (branchFam F q'))) →
    FloorJoinPred q g r →
    A.R p (t + ω ^ r) (pair op P (askFam F))

/-- Bundled structural obligations for `GoodF₀`-indexed `nodesK` on an `STest` (everything
except `STestAskJoin`). -/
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

/-- **`GoodF₀`-indexed `nodesK` on any `STestNodesBase` given `STestAskJoin`.** -/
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
        obtain ⟨H, hHinv, hHR, hHmem⟩ := ihn
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair S.op H Y₀, ?_, ih hHinv hHR, ?_⟩
        · rintro _ ⟨a, ha, y, _, rfl⟩
          exact S.inv_op a (hHinv a ha) y
        · intro a ha y hy
          rw [Function.iterate_succ_apply']
          exact ⟨_, hHmem a ha y hy, y, hy, rfl⟩
    have hsub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (succFam .s Y₀)) p
        (t + ω ^ j * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, hHR, hHmem⟩ := haux (2 ^ (n + 1))
      refine ⟨H, hHR, ?_⟩
      rintro x _ _ ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨dy (fun d => S.op d y) a (n + 1), hHmem a ha y hy, S.s_rel x a (hP a ha) y n⟩
    refine S.A.join ⟨p, le_rfl, _, hsub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos j omega0_pos))
    obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hz
    have hn' : z < t + ω ^ j * ((2 ^ (n + 1) : ℕ) : O) :=
      hn.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
    exact ⟨p, pa, _, hn', hsub n⟩
  | @lim q' f Fs _ ih =>
    intro p t P hP d
    have sub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (limFam .lim Fs)) p (t + ω ^ (f (n + 1))) := by
      refine ⟨_, ih (n + 1) hP d, ?_⟩
      rintro x _ _ ⟨a, ha, _, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨S.op a (g (n + 1)), ⟨a, ha, g (n + 1), hg (n + 1), rfl⟩, S.lim_rel x a (hP a ha) g n⟩
    refine S.A.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a ea pa ha_lt z hz hc
    rcases eq_zero_or_pos (⨆ n : ℕ, f (n + 1)) with hzero | hpos
    · rw [hzero, opow_zero] at hz
      have h1 : (1 : O) ≤ ω ^ (f 1) := Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)
      exact ⟨p, pa, _, hz.trans_le (add_le_add le_rfl h1), sub 0⟩
    · obtain ⟨y, hy, _, hm⟩ :=
        interpolate_gen (N := 2) (k := 1) (by omega) ea hc hpos t hz
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
      exact ⟨p, pa, _, hm.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (Order.add_one_le_of_lt hn))), sub n⟩
  | ask_join _ hj ih =>
    intro p t P hP d
    exact hAsk hP d (fun q' => ih q' hP d) hj

end STestNodesGoodF0

section STestInstancesAndPointwise

/-- Unconditional `AskFree1` `nodesK` on any `STestNodesBase` (no `STestAskJoin` needed). -/
theorem sTest_nodes_askFree1 {α : Type} (S : STestNodesBase α)
    {y : Tree (sig 1)} (hy : AskFree1 y) :
    ∀ ⦃p t : O⦄ ⦃P : Fam α⦄, (∀ a, P a → S.Inv a) → S.A.R p t P →
      S.A.R p (t + ω ^ (evalM 1 y)) (pair S.op P (one y)) := by
  induction y with
  | z =>
    intro p t P hP d
    rw [evalM_zero_tree]
    simpa [opow_zero] using S.zero_step (Y := one .z) hP d
  | s y ih =>
    intro p t P hP d
    rw [evalM_succ_tree, opow_add_one]
    have haux : ∀ n : ℕ, ∃ H : Fam α, (∀ a, H a → S.Inv a) ∧
        S.A.R p (t + ω ^ (evalM 1 y) * (n : O)) H ∧
        ∀ a, P a → H ((fun d => S.op d y)^[n] a) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨P, hP, d, fun _ ha => ha⟩
      | succ n ihn =>
        obtain ⟨H, hHinv, hHR, hHmem⟩ := ihn
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair S.op H (one y), ?_, ih hy hHinv hHR, ?_⟩
        · rintro _ ⟨a, ha, y', _, rfl⟩
          exact S.inv_op a (hHinv a ha) y'
        · intro a ha
          rw [Function.iterate_succ_apply']
          exact ⟨_, hHmem a ha, y, rfl, rfl⟩
    have hsub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (one (.s y))) p
        (t + ω ^ (evalM 1 y) * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, hHR, hHmem⟩ := haux (2 ^ (n + 1))
      refine ⟨H, hHR, ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      exact ⟨dy (fun d => S.op d y) a (n + 1), hHmem a ha, S.s_rel x a (hP a ha) y n⟩
    refine S.A.join ⟨p, le_rfl, _, hsub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos (evalM 1 y) omega0_pos))
    obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hz
    have hn' : z < t + ω ^ (evalM 1 y) * ((2 ^ (n + 1) : ℕ) : O) :=
      hn.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
    exact ⟨p, pa, _, hn', hsub n⟩
  | lim f ih =>
    intro p t P hP d
    rw [evalM_lim_tree]
    have sub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (one (.lim f))) p
        (t + ω ^ (evalM 1 (f (n + 1)))) := by
      refine ⟨_, ih (n + 1) (hy (n + 1)) hP d, ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      exact ⟨S.op a (f (n + 1)), ⟨a, ha, f (n + 1), rfl, rfl⟩, S.lim_rel x a (hP a ha) f n⟩
    refine S.A.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a ea pa ha_lt z hz hc
    rcases eq_zero_or_pos (⨆ n : ℕ, evalM 1 (f (n + 1))) with hzero | hpos
    · rw [hzero, opow_zero] at hz
      have h1 : (1 : O) ≤ ω ^ (evalM 1 (f 1)) := Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)
      exact ⟨p, pa, _, hz.trans_le (add_le_add le_rfl h1), sub 0⟩
    · obtain ⟨y', hy', _, hm⟩ :=
        interpolate_gen (N := 2) (k := 1) (by omega) ea hc hpos t hz
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy'
      exact ⟨p, pa, _, hm.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (Order.add_one_le_of_lt hn))), sub n⟩
  | ask _ _ =>
    exact False.elim hy

/-! #### Pointwise `nodeB` domination below `(algsK 1).b` -/

/-- For any `GExt c` and `IncStage 0 g`, `nodeB c (weaken w) g x` dominates `nodeB c .z g x`
pointwise at `w : Tree (sig 0)`. -/
theorem evalM_evalStage_nodeB_zero_le_nodeB_weaken
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (w : Tree (sig 0))
    {c : C (sig 1)}
    (hc : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) w)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) w))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) w))
    (x : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g x) w) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken w) g x) w) := by
  have hgt_nodeB : ∀ (t : Tree (sig 0)) {c' : C (sig 1)},
      (∀ g₁, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w)) →
      ∀ {g₁ : U (sig 1)},
        (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w) <
          evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' (weaken t) g₁ v) w) := by
    intro t
    induction t with
    | z =>
      intro c' hc' g₁ hg₁ v
      have hdy : dy c' g₁ 1 = c' (c' g₁) := rfl
      have hg2 : ∀ u, evalM 0 (evalStage 0 ds c₀ u₀ u w) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ u) w) :=
        fun u => (hg₁ u).trans (hc' g₁ hg₁ u)
      have h2 := hc' (c' g₁) hg2 v
      change evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w) <
        evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun n => dy c' g₁ n v) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact h2.trans_le
        (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy c' g₁ (n + 1) v) w)) 0)
    | s t ih =>
      intro c' hc' g₁ hg₁ v
      let c₂ : C (sig 1) := nodeB c' (weaken t)
      have hc₂ : ∀ g₂, (∀ u, evalM 0 (evalStage 0 ds c₀ u₀ u w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₂ u) w)) →
          ∀ u, evalM 0 (evalStage 0 ds c₀ u₀ (g₂ u) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₂ u) w) :=
        fun g₂ hg₂ u => (hc' g₂ hg₂ u).trans (ih hc' hg₂ u)
      have hstep := (ih hc' hg₁ v).trans (ih hc₂ hg₁ v)
      have hdy : dy (fun e => nodeB e (weaken t)) c' 1 = nodeB c₂ (weaken t) := rfl
      change evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w) <
        evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun n => dy (fun e => nodeB e (weaken t)) c' n g₁ v) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact hstep.trans_le
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e (weaken t)) c' (n + 1) g₁ v) w)) 0)
    | lim f ih =>
      intro c' hc' g₁ hg₁ v
      change evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w) <
        evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun n => nodeB c' (weaken (f n)) g₁ v) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact (ih 1 hc' hg₁ v).trans_le
        (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' (weaken (f (n + 1))) g₁ v) w)) 0)
    | ask i _ =>
      exact absurd i.isLt (by simp [sig])
  have hle : ∀ (t : Tree (sig 0)) {c' : C (sig 1)},
      (∀ g₁, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w)) →
      ∀ {g₁ : U (sig 1)},
        (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' .z g₁ v) w) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' (weaken t) g₁ v) w) := by
    intro t
    induction t with
    | z => intro _ _ _ _ _; exact le_rfl
    | s t ih =>
      intro c' hc' g₁ hg₁ v
      let c₂ : C (sig 1) := nodeB c' (weaken t)
      have hc₂ : ∀ g₂, (∀ u, evalM 0 (evalStage 0 ds c₀ u₀ u w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₂ u) w)) →
          ∀ u, evalM 0 (evalStage 0 ds c₀ u₀ (g₂ u) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₂ u) w) :=
        fun g₂ hg₂ u => (hc' g₂ hg₂ u).trans (hgt_nodeB t hc' hg₂ u)
      have h1 := ih hc' hg₁ v
      have h2 := hgt_nodeB t hc₂ hg₁ v
      have hdy : dy (fun e => nodeB e (weaken t)) c' 1 = nodeB c₂ (weaken t) := rfl
      change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' .z g₁ v) w) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun n => dy (fun e => nodeB e (weaken t)) c' n g₁ v) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact (h1.trans h2.le).trans
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e (weaken t)) c' (n + 1) g₁ v) w)) 0)
    | lim f ih =>
      intro c' hc' g₁ hg₁ v
      change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' .z g₁ v) w) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun n => nodeB c' (weaken (f n)) g₁ v) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact (ih 1 hc' hg₁ v).trans
        (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' (weaken (f (n + 1))) g₁ v) w)) 0)
    | ask i _ =>
      exact absurd i.isLt (by simp [sig])
  exact hle w hc hg x

end STestInstancesAndPointwise

section InstancesAndSection5

/-- Pointwise `evalStage 0` domination of `nodeB c (weaken w) g x` below `((algsK 1).b c y) g x`
for EVERY `y : Tree (sig 1)` and `x : Tree (sig 1)`. -/
theorem evalM_evalStage_nodeB_weaken_le_algsK_b
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (w : Tree (sig 0))
    {c : C (sig 1)}
    (hc : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) w)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) w))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) w))
    (y x : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken w) g x) w) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c y g x) w) := by
  let slot0 : Fin (sig 1).length := newSlot (sig 0)
  let H0 := fun a e => nodeB e ((canonEnv 1).R.liftReply slot0 a)
  have hgt_fold : ∀ (t : Tree (sig 1)) {c' : C (sig 1)},
      (∀ g₁, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w)) →
      ∀ {g₁ : U (sig 1)},
        (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w) <
          evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' t g₁ v) w) := by
    intro t
    induction t with
    | z =>
      intro c' hc' g₁ hg₁ v
      rw [foldReqB]; dsimp only
      rw [evalStage_ask_new]
      have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w) <
          evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' .z g₁ v) w) := by
        have hdy : dy c' g₁ 1 = c' (c' g₁) := rfl
        have hg2 : ∀ u, evalM 0 (evalStage 0 ds c₀ u₀ u w) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ u) w) :=
          fun u => (hg₁ u).trans (hc' g₁ hg₁ u)
        change evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w) <
          evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun n => dy c' g₁ n v) w)
        rw [evalStage_lim, evalM_lim_tree]
        exact (hc' (c' g₁) hg2 v).trans_le
          (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy c' g₁ (n + 1) v) w)) 0)
      exact h1.trans_le (evalM_evalStage_nodeB_zero_le_nodeB_weaken ds c₀ u₀ w hc' hg₁ v)
    | s t ih =>
      intro c' hc' g₁ hg₁ v
      let c₂ : C (sig 1) := foldReqB slot0 H0 c' t
      have hc₂ : ∀ g₂, (∀ u, evalM 0 (evalStage 0 ds c₀ u₀ u w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₂ u) w)) →
          ∀ u, evalM 0 (evalStage 0 ds c₀ u₀ (g₂ u) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₂ u) w) :=
        fun g₂ hg₂ u => (hc' g₂ hg₂ u).trans (ih hc' hg₂ u)
      have hstep := (ih hc' hg₁ v).trans (ih hc₂ hg₁ v)
      have hdy : dy (fun e => foldReqB slot0 H0 e t) c' 1 = foldReqB slot0 H0 c₂ t := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact hstep.trans_le
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqB slot0 H0 e t) c' (n + 1) g₁ v) w)) 0)
    | lim f ih =>
      intro c' hc' g₁ hg₁ v
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (ih 1 hc' hg₁ v).trans_le
        (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' (f (n + 1)) g₁ v) w)) 0)
    | ask i f ih =>
      intro c' hc' g₁ hg₁ v
      have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
      subst heq
      rw [foldReqB, evalStage_ask_new]
      exact ih _ hc' hg₁ v
  have hfold : ∀ (t : Tree (sig 1)) {c' : C (sig 1)},
      (∀ g₁, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g₁ v) w)) →
      ∀ {g₁ : U (sig 1)},
        (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' (weaken w) g₁ v) w) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' t g₁ v) w) := by
    intro t
    induction t with
    | z =>
      intro c' _ g₁ _ v
      rw [foldReqB]; dsimp only
      rw [evalStage_ask_new]
      rfl
    | s t ih =>
      intro c' hc' g₁ hg₁ v
      let c₂ : C (sig 1) := foldReqB slot0 H0 c' t
      have hc₂ : ∀ g₂, (∀ u, evalM 0 (evalStage 0 ds c₀ u₀ u w) < evalM 0 (evalStage 0 ds c₀ u₀ (g₂ u) w)) →
          ∀ u, evalM 0 (evalStage 0 ds c₀ u₀ (g₂ u) w) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₂ u) w) :=
        fun g₂ hg₂ u => (hc' g₂ hg₂ u).trans (hgt_fold t hc' hg₂ u)
      have h1 := ih hc' hg₁ v
      have h2 := hgt_fold t hc₂ hg₁ v
      have hdy : dy (fun e => foldReqB slot0 H0 e t) c' 1 = foldReqB slot0 H0 c₂ t := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (h1.trans h2.le).trans
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqB slot0 H0 e t) c' (n + 1) g₁ v) w)) 0)
    | lim f ih =>
      intro c' hc' g₁ hg₁ v
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (ih 1 hc' hg₁ v).trans
        (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' (f (n + 1)) g₁ v) w)) 0)
    | ask i f ih =>
      intro c' hc' g₁ hg₁ v
      have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
      subst heq
      rw [foldReqB, evalStage_ask_new]
      exact ih _ hc' hg₁ v
  change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken w) g x) w) ≤
    evalM 0 (evalStage 0 ds c₀ u₀ (((canonEnv 1).R.alg slot0).b c y g x) w)
  rw [Ready.alg]
  exact hfold y hc hg x

/-- `(algsK 1).b` preserves `GExt`. -/
theorem gExt_algsK_b {c : C (sig 1)} (hc : GExt c) (y : Tree (sig 1)) : GExt ((algsK 1).b c y) := by
  intro ds c₀ q w hq hc₀ u₀ hu₀ g hg v
  have h1 := hc ds c₀ q w hq hc₀ u₀ hu₀ g hg v
  have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (c g v) w) <
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) w) := by
    have hdy : dy c g 1 = c (c g) := rfl
    have hg2 : ∀ u, evalM 0 (evalStage 0 ds c₀ u₀ u w) < evalM 0 (evalStage 0 ds c₀ u₀ (c g u) w) :=
      fun u => (hg u).trans (hc ds c₀ q w hq hc₀ u₀ hu₀ g hg u)
    change evalM 0 (evalStage 0 ds c₀ u₀ (c g v) w) <
      evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun n => dy c g n v) w)
    rw [evalStage_lim, evalM_lim_tree]
    exact (hc ds c₀ q w hq hc₀ u₀ hu₀ (c g) hg2 v).trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (n + 1) v) w)) 0)
  have h3 := evalM_evalStage_nodeB_zero_le_nodeB_weaken ds c₀ u₀ w
    (hc ds c₀ q w hq hc₀ u₀ hu₀) hg v
  have h4 := evalM_evalStage_nodeB_weaken_le_algsK_b ds c₀ u₀ w
    (hc ds c₀ q w hq hc₀ u₀ hu₀) hg y v
  exact (h1.trans h2).trans_le (h3.trans h4)

/-- Unconditional `STestNodesBase` instance for `gBodies` with `Inv := GExt` and
`op := (algsK 1).b`. -/
def gBodiesNodesBase : STestNodesBase (C (sig 1)) where
  A := gBodies
  Inv := GExt
  op := (algsK 1).b
  inv_op := fun _ hc y => gExt_algsK_b hc y
  union := fun hP hQ => gBodies_union hP hQ
  zero_step := by
    intro p t P Y hP d q v G pq hG hGd
    rw [bill, opow_add_one]
    have haux : ∀ n : ℕ, ∃ H : Fam (U (sig 1)), (∀ g, H g → IncStage 0 g) ∧
        sGround.R q (v + ω ^ t * (n : O)) H ∧
        ∀ g, G g → ∀ c, P c → H (c^[n] g) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨G, hG, hGd, fun _ hg _ _ => hg⟩
      | succ n ihn =>
        obtain ⟨H, hHinc, hHR, hHmem⟩ := ihn
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (fun g b => b g) H P, ?_, by simpa [bill] using d pq hHinc hHR, ?_⟩
        · rintro _ ⟨g, hg, c, hc, rfl⟩
          exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hP c hc) (hHinc g hg)
        · intro g hg c hc
          rw [Function.iterate_succ_apply']
          exact ⟨_, hHmem g hg c hc, c, hc, rfl⟩
    have hsub (n : ℕ) : SPart sGround.r sGround.R
        (pair (fun g b => b g) G (pair (algsK 1).b P Y)) q
        (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, hHR, hHmem⟩ := haux (2 ^ (n + 1))
      refine ⟨H, hHR, ?_⟩
      rintro x _ _ ⟨g, hg, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
      refine ⟨dy c g (n + 1), hHmem g hg c hc, ?_⟩
      intro w ds₀ c₀ r hr hc₀ u₀ hu₀
      have hdy_le : evalM 0 (evalStage 0 ds₀ c₀ u₀ (dy c g (n + 1) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (nodeB c .z g x) w) := by
        change evalM 0 (evalStage 0 ds₀ c₀ u₀ (dy c g (n + 1) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (.lim fun j => dy c g j x) w)
        rw [evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ (dy c g (j + 1) x) w)) n
      have h0 := evalM_evalStage_nodeB_zero_le_nodeB_weaken ds₀ c₀ u₀ w
        (hP c hc ds₀ c₀ r w hr hc₀ u₀ hu₀) (hG g hg ds₀ c₀ r w hr hc₀ u₀ hu₀) x
      have h1 := evalM_evalStage_nodeB_weaken_le_algsK_b ds₀ c₀ u₀ w
        (hP c hc ds₀ c₀ r w hr hc₀ u₀ hu₀) (hG g hg ds₀ c₀ r w hr hc₀ u₀ hu₀) y x
      exact (hdy_le.trans h0).trans h1
    refine sGround.join ⟨q, le_rfl, _, hsub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
    obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hz
    have hn' : z < v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O) :=
      hn.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
    exact ⟨q, pa, _, hn', hsub n⟩
  s_rel := by
    intro x c _ y n g _ _ w ds₀ c₀ r _ _ u₀ _
    rw [algsK_b_s, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ (dy (fun d => (algsK 1).b d y) c (j + 1) g x) w)) n
  lim_rel := by
    intro x c _ f n g _ _ w ds₀ c₀ r _ _ u₀ _
    rw [algsK_b_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀ ((algsK 1).b c (f (j + 1)) g x) w)) n

/-- **`GoodF₀`-indexed `nodesK` for `gBodies`**, reduced to the single `STestAskJoin` rule. -/
theorem gBodies_nodes_goodF0_of_askJoin
    (hAsk : STestAskJoin gBodies GExt (algsK 1).b)
    {q i : O} {Y : Fam (Tree (sig 1))} (hY : GoodF₀ q i Y)
    {p t : O} {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c) (d : gBodies.R p t K) :
    gBodies.R p (t + ω ^ i) (pair (algsK 1).b K Y) :=
  sTest_nodes_goodF0 gBodiesNodesBase hAsk hY hK d

/-- Unconditional `AskFree1` `nodesK` for `gBodies`. -/
theorem gBodies_nodes_askFree1 {y : Tree (sig 1)} (hy : AskFree1 y)
    {p t : O} {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c) (d : gBodies.R p t K) :
    gBodies.R p (t + ω ^ (evalM 1 y)) (pair (algsK 1).b K (one y)) :=
  sTest_nodes_askFree1 gBodiesNodesBase hy hK d

/-! #### `stT m` successor closure -/

/-- `stT m` successor lift: `(stT m).R p t P → (stT m).R p (t + 1) (succFam .s P)`. -/
theorem stT_succ : ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))},
    (stT m).R p t P → (stT m).R p (t + 1) (succFam .s P)
  | 0, p, t, P, d => by
    intro q v K pq hK hKd
    rw [bill, opow_add_one]
    have haux : ∀ n : ℕ, ∃ H : Fam (C (sig 1)), (∀ c, H c → GExt c) ∧
        gBodies.R q (v + ω ^ t * (n : O)) H ∧
        ∀ c, K c → ∀ u, P u → H ((fun d => readScoped (zeroK 1) d u)^[n] c) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, hKd, fun _ hc _ _ => hc⟩
      | succ n ihn =>
        obtain ⟨H, hHext, hHR, hHmem⟩ := ihn
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (readScoped (zeroK 1)) H P, ?_, by simpa [bill] using d pq hHext hHR, ?_⟩
        · rintro _ ⟨c, hc, u, _, rfl⟩
          exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hHext c hc) u
        · intro c hc u hu
          rw [Function.iterate_succ_apply']
          exact ⟨_, hHmem c hc u hu, u, hu, rfl⟩
    have hsub (n : ℕ) : SPart gBodies.r gBodies.R
        (pair (readScoped (zeroK 1)) K (succFam .s P)) q
        (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, hHR, hHmem⟩ := haux (2 ^ (n + 1))
      refine ⟨H, hHR, ?_⟩
      rintro x _ _ ⟨c, hc, _, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨dy (fun d => readScoped (zeroK 1) d u) c (n + 1), hHmem c hc u hu, ?_⟩
      intro g _ _ w ds₀ c₀ r _ _ u₀ _
      change evalM 0 (evalStage 0 ds₀ c₀ u₀
          (dy (fun d => readScoped (zeroK 1) d u) c (n + 1) g x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c (.s u) g x) w)
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (dy (fun d => readScoped (zeroK 1) d u) c (j + 1) g x) w)) n
    refine gBodies.join ⟨q, le_rfl, _, hsub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
    obtain ⟨n, hn⟩ := O11Gain2.dyCof hnorm hz
    have hn' : z < v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O) :=
      hn.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
    exact ⟨q, pa, _, hn', hsub n⟩
  | m + 1, p, t, P, d =>
    sRise (stT m) (algsK 2).i .s
      (fun x g b n => by
        rw [stT_r]
        intro ds c _ g₁ _ _ w ds₀ c₀ r _ _ u₀ _
        rw [algsK_i_s, evalFold_lim]
        change evalM 0 (evalStage 0 ds₀ c₀ u₀
            (readScoped (zeroK 1) c (evalFold 1 ds (dy (fun a => (algsK 2).i a b) g (n + 1))) g₁ x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀
            (.lim fun j => readScoped (zeroK 1) c (evalFold 1 ds (dy (fun a => (algsK 2).i a b) g j)) g₁ x) w)
        rw [evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (readScoped (zeroK 1) c (evalFold 1 ds (dy (fun a => (algsK 2).i a b) g (j + 1))) g₁ x) w)) n)
      d

/-! ### Section 5: Pointwise `stageRel 0` Domination & `< ε₀` Family Lower Bound -/

/-- Pointwise `stageRel 0` domination of `nodeB c (weaken w) g x` below `((algsK 1).b c y) g x`
for all `GExt c`, `IncStage 0 g`, `y x : Tree (sig 1)`, `w : Tree (sig 0)`. -/
theorem stageRel_nodeB_weaken_le_algsK_b {c : C (sig 1)} (hc : GExt c)
    {g : U (sig 1)} (hg : IncStage 0 g) (y x : Tree (sig 1)) (w : Tree (sig 0)) :
    stageRel 0 w (nodeB c (weaken w) g x) ((algsK 1).b c y g x) :=
  fun ds c₀ q hq hc₀ u₀ hu₀ =>
    evalM_evalStage_nodeB_weaken_le_algsK_b ds c₀ u₀ w
      (hc ds c₀ q w hq hc₀ u₀ hu₀) (hg ds c₀ q w hq hc₀ u₀ hu₀) y x

/-- Family-level `strAtF` lower bound for `((algsK 1).b c y) g x` at any floor `q`:
the family `{ nodeB c (weaken w) g x | q ≤ evalM 0 w }` has `strAtF` at most
`strAt 2 0 _ q (((algsK 1).b c y) g x)`. -/
theorem strAtF_nodeB_family_le_strAt_algsK_b {c : C (sig 1)} (hc : GExt c)
    {g : U (sig 1)} (hg : IncStage 0 g) (y x : Tree (sig 1)) (q : O) :
    strAtF 2 0 (by omega) q (fun v => ∃ w : Tree (sig 0), q ≤ evalM 0 w ∧ v = nodeB c (weaken w) g x) ≤
      strAt 2 0 (by omega) q ((algsK 1).b c y g x) := by
  apply csSup_le'
  rintro γ ⟨hγ, hM⟩
  refine le_csSup ⟨ΩN 2, fun _ h => h.1.le⟩ ⟨hγ, ?_⟩
  apply (MTest 2 0 (by omega)).project hM
  rintro w hw _ rfl
  exact ⟨nodeB c (weaken w) g x, ⟨w, hw, rfl⟩, stageRel_nodeB_weaken_le_algsK_b hc hg y x w⟩

/-- **Sharp `< ε₀` family-strength lower bound on `sVal (((algsK 1).b c y) g x)`.**
Combining `strAtF_nodeB_family_le_strAt_algsK_b` with `< ε₀` floor-invariance
(`strAt_eq_sVal_of_lt_eps0`), for every `q < ε₀`, the family strength of
`{ nodeB c (weaken w) g x | q ≤ evalM 0 w }` at floor `q` bounds `sVal (((algsK 1).b c y) g x)`
from below. -/
theorem strAtF_nodeB_family_le_sVal_algsK_b_of_lt_eps0 {c : C (sig 1)} (hc : GExt c)
    {g : U (sig 1)} (hg : IncStage 0 g) (y x : Tree (sig 1)) {q : O} (hq : q < eps0) :
    strAtF 2 0 (by omega) q (fun v => ∃ w : Tree (sig 0), q ≤ evalM 0 w ∧ v = nodeB c (weaken w) g x) ≤
      sVal ((algsK 1).b c y g x) := by
  rw [← strAt_eq_sVal_of_lt_eps0 hq]
  exact strAtF_nodeB_family_le_strAt_algsK_b hc hg y x q

end InstancesAndSection5

#print axioms eps0_le_of_E
#print axioms E_eps0
#print axioms eps0_lt_omegaN_one
#print axioms multiStrongKF_iff_zero_of_lt_eps0
#print axioms strAtF_eq_zero_of_lt_eps0
#print axioms strAt_eq_sVal_of_lt_eps0
#print axioms multiStrongKF_union
#print axioms gBodies_union
#print axioms stT_union
#print axioms multiStrongKF_succ
#print axioms multiStrongKF_lim
#print axioms add_omegaN_one_le_floorJoin
#print axioms multiStrongKF_askFam_of_floorJoin
#print axioms goodF0_sound
#print axioms goodF0_sound_zero_of_lt_eps0
#print axioms goodF0_of_askFree1
#print axioms goodF0_askFam_diag
#print axioms sTest_nodes_goodF0
#print axioms sTest_nodes_askFree1
#print axioms gBodies_nodes_goodF0_of_askJoin
#print axioms gBodies_nodes_askFree1
#print axioms stT_succ
#print axioms stageRel_nodeB_weaken_le_algsK_b
#print axioms strAtF_nodeB_family_le_sVal_algsK_b_of_lt_eps0

end LogicUnity.CrossRepo.ConeDownGoodFFloorInvariance

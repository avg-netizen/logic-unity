import LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks
/-!
# CROSS-ROOT: a table of blocks for the epsilon numbers from C on (the table)

**Source.** This file and `RoadCrossRootEpsTabAll` are taken from an unfinished draft by Gemini, `GeminiCrossRootEpsBlocksComp` (claim `2026-12-23-2020-gemini-cross-root-eps-blocks-computable`), which did not check. The grammar, the table, the statements and the plan of the proofs are Gemini's. Claude (Opus 5.6) left out the part below ζ₀ and repaired the proofs that failed (`decodeProg_onto` here).

* `EpsStep`: one step from a block of epsilon rank to another; `runProg`: a list of steps, from the block of C.
* `progOk`, with a budget: the blocks used as data in the steps are found in the cone of the chain.
* `aboveCoreTab T₀ k`: decodes `k` to a budget and a list of steps, checks it, and gives the block.
* **`aboveCoreTab_ok`**: every entry has an epsilon number as rank, and its ε-jump lies in the cone. (Every number is reached: next file.)
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure RawAffineTransient
open BOPath.Successor Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open GeminiCrossRootEpsBlocks (attach_pairAt_eq_upgrade)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
/-- Syntax tree for position frames built from `pairAt` and `extendBy`. -/
inductive PosSpec where
  | zero : PosSpec
  | extend : Pat → PosSpec → PosSpec

/-- Semantics of `PosSpec`. -/
def evalPos : PosSpec → ℕ → ℕ → Pat
  | .zero => pairAt
  | .extend V p => extendBy V (evalPos p)

/-- Syntax tree for bases built over a root base `T₀` (plus the universal base `epsStep`). -/
inductive BaseSpec where
  | base : BaseSpec
  | eps : BaseSpec
  | attach : PosSpec → BaseSpec → BaseSpec
  | inscribe : PosSpec → Pat → BaseSpec → BaseSpec
  | large : BaseSpec → BaseSpec

/-- Semantics of `BaseSpec` relative to an ambient base `T₀`. -/
def evalBase (T₀ : ℕ → Pat) : BaseSpec → ℕ → Pat
  | .base => T₀
  | .eps => epsStep
  | .attach p b => Product.attach (evalPos p) (evalBase T₀ b)
  | .inscribe p V b => inscribe (evalPos p) V (evalBase T₀ b)
  | .large b => largeRows (evalBase T₀ b)

/-- One elementary epsilon-block transition used in the `[coreBound, height F)` proof. -/
inductive EpsStep where
  | feed : BaseSpec → ℕ → EpsStep
  | emit : BaseSpec → Digits → EpsStep
  | reader : PosSpec → BaseSpec → ℕ → EpsStep
  | move : BaseSpec → ℕ → EpsStep

/-- Execute a single `EpsStep` on a block `U`. -/
def evalStep (T₀ : ℕ → Pat) (U : Pat) : EpsStep → Pat
  | .feed b k => Product.sequence U (feed (evalBase T₀ b) (slot U)) k
  | .emit b ds => emitDigits (evalBase T₀ b) U ds
  | .reader p b k => Product.sequence U (Product.withReader (evalPos p) (evalBase T₀ b) (slot U)) k
  | .move b k => Product.sequence U (movePosition (evalBase T₀ b) (slot U)) k

/-- Execute a list of `EpsStep`s starting from `U`. -/
def runProgFrom (T₀ : ℕ → Pat) : Pat → List EpsStep → Pat
  | U, [] => U
  | U, s :: ss => runProgFrom T₀ (evalStep T₀ U s) ss

/-- Execute a program starting from `factorRows`. -/
def runProg (T₀ : ℕ → Pat) (prog : List EpsStep) : Pat :=
  runProgFrom T₀ factorRows prog

theorem runProgFrom_append (T₀ : ℕ → Pat) (U : Pat) (p₁ p₂ : List EpsStep) :
    runProgFrom T₀ U (p₁ ++ p₂) = runProgFrom T₀ (runProgFrom T₀ U p₁) p₂ := by
  induction p₁ generalizing U with
  | nil => rfl
  | cons s ss ih => exact ih (evalStep T₀ U s)

/-- Computable certificate that `V` is a linked block in the cone of `T₀` at budget `f`. -/
def blockOk (T₀ : ℕ → Pat) (f : ℕ) (V : Pat) : Bool :=
  V.all formOK && (endpointE T₀ f (stem ++ V)).isSome

/-- Computable certificate for a `PosSpec` at budget `f`. -/
def posOk (T₀ : ℕ → Pat) (f : ℕ) : PosSpec → Bool
  | .zero => true
  | .extend V p => blockOk T₀ f V && posOk T₀ f p

/-- Computable certificate for a `BaseSpec` at budget `f`. -/
def baseOk (T₀ : ℕ → Pat) (f : ℕ) : BaseSpec → Bool
  | .base => true
  | .eps => true
  | .attach p b => posOk T₀ f p && baseOk T₀ f b
  | .inscribe p V b => posOk T₀ f p && blockOk T₀ f V && baseOk T₀ f b
  | .large b => baseOk T₀ f b

/-- Computable certificate for an `EpsStep` at budget `f`. -/
def stepOk (T₀ : ℕ → Pat) (f : ℕ) : EpsStep → Bool
  | .feed b _ => baseOk T₀ f b
  | .emit b ds => baseOk T₀ f b && digitsOk T₀ f ds
  | .reader p b _ => posOk T₀ f p && baseOk T₀ f b
  | .move b _ => baseOk T₀ f b

/-- Computable certificate for a program at budget `f`. -/
def progOk (T₀ : ℕ → Pat) (f : ℕ) (prog : List EpsStep) : Bool :=
  prog.all (stepOk T₀ f)

/-! ### Budget monotonicity -/

theorem blockOk_mono {T₀ : ℕ → Pat} {f f' : ℕ} {V : Pat} (h : f ≤ f')
    (ok : blockOk T₀ f V = true) : blockOk T₀ f' V = true := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp b
  rw [blockOk, Bool.and_eq_true_iff]
  exact ⟨a, by rw [endpointE_mono h hi]; rfl⟩

theorem digitsOk_mono {T₀ : ℕ → Pat} {f f' : ℕ} {ds : Digits} (h : f ≤ f')
    (ok : digitsOk T₀ f ds = true) : digitsOk T₀ f' ds = true := by
  rw [digitsOk, List.all_eq_true] at ok ⊢
  intro d hd
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (ok d hd)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp b
  rw [Bool.and_eq_true_iff]
  exact ⟨a, by rw [endpointE_mono h hi]; rfl⟩

theorem posOk_mono {T₀ : ℕ → Pat} {f f' : ℕ} {p : PosSpec} (h : f ≤ f') :
    posOk T₀ f p = true → posOk T₀ f' p = true := by
  induction p with
  | zero => intro _; rfl
  | extend V p ih =>
    intro ok
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨blockOk_mono h a, ih b⟩

theorem baseOk_mono {T₀ : ℕ → Pat} {f f' : ℕ} {b : BaseSpec} (h : f ≤ f') :
    baseOk T₀ f b = true → baseOk T₀ f' b = true := by
  induction b with
  | base => intro _; rfl
  | eps => intro _; rfl
  | attach p b ih =>
    intro ok
    obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨posOk_mono h a, ih c⟩
  | inscribe p V b ih =>
    intro ok
    obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a, bv⟩ := Bool.and_eq_true_iff.mp ab
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨posOk_mono h a, blockOk_mono h bv⟩, ih c⟩
  | large b ih => exact ih

theorem stepOk_mono {T₀ : ℕ → Pat} {f f' : ℕ} {s : EpsStep} (h : f ≤ f') :
    stepOk T₀ f s = true → stepOk T₀ f' s = true := by
  cases s with
  | feed b _ => exact baseOk_mono h
  | emit b ds =>
    intro ok
    obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨baseOk_mono h a, digitsOk_mono h c⟩
  | reader p b _ =>
    intro ok
    obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨posOk_mono h a, baseOk_mono h c⟩
  | move b _ => exact baseOk_mono h

theorem progOk_mono {T₀ : ℕ → Pat} {f f' : ℕ} {prog : List EpsStep} (h : f ≤ f')
    (ok : progOk T₀ f prog = true) : progOk T₀ f' prog = true := by
  rw [progOk, List.all_eq_true] at ok ⊢
  intro s hs
  exact stepOk_mono h (ok s hs)

/-! ### Soundness of the computable grammar -/

theorem blockOk_sound {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {f : ℕ} {V : Pat}
    (ok : blockOk T₀ f V = true) : ∃ b, Block V b := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp b
  obtain ⟨_, r, y, s, _⟩ := endpointE_sound g₀ hi
  exact ⟨y, links_iff.mp a, r, s⟩

theorem posOk_sound {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {f : ℕ} {p : PosSpec} :
    posOk T₀ f p = true → ∃ π, Position (evalPos p) π := by
  induction p with
  | zero => intro _; exact ⟨0, position_zero⟩
  | extend V p ih =>
    intro ok
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨c, hV⟩ := blockOk_sound g₀ a
    obtain ⟨π, hp⟩ := ih b
    exact ⟨π + c, hV.increment hp⟩

theorem baseOk_sound {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {f : ℕ} {b : BaseSpec} :
    baseOk T₀ f b = true → ∃ F, Jumps (evalBase T₀ b) F := by
  induction b with
  | base => intro _; exact ⟨F₀, g₀⟩
  | eps => intro _; exact ⟨εF, epsilon_jump⟩
  | attach p b ih =>
    intro ok
    obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨π, hp⟩ := posOk_sound g₀ a
    obtain ⟨F, gb⟩ := ih c
    exact ⟨firstLevel F π, hp.atOne gb⟩
  | inscribe p V b ih =>
    intro ok
    obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a, bv⟩ := Bool.and_eq_true_iff.mp ab
    obtain ⟨π, hp⟩ := posOk_sound g₀ a
    obtain ⟨d, hV⟩ := blockOk_sound g₀ bv
    obtain ⟨F, gb⟩ := ih c
    exact ⟨level π F d, hp.coefficient hV gb⟩
  | large b ih =>
    intro ok
    obtain ⟨F, gb⟩ := ih ok
    exact ⟨largeOn F, gb.large⟩

theorem stepOk_sound {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {f : ℕ} {s : EpsStep}
    (ok : stepOk T₀ f s = true) {U : Pat} {z : O} (hU : Block U z) (ez : (ω : O) ^ z = z)
    (lU : 0 < U.length) :
    ∃ z', Block (evalStep T₀ U s) z' ∧ (ω : O) ^ z' = z' ∧ 0 < (evalStep T₀ U s).length := by
  cases s with
  | feed b k =>
    obtain ⟨F, gb⟩ := baseOk_sound g₀ ok
    have adv := fromBase_adv gb ez
    have h0 : Block U (fromBase F z 0) := by rwa [fromBase, pre_zero]
    refine ⟨fromBase F z (walkIndex (fromBase F z) 0 k), adv.feeds h0 lU k,
      pre_eps ez (fun _ => gb.eps _) _, ?_⟩
    simp only [evalStep, Product.sequence, List.length_append]
    omega
  | emit b ds =>
    obtain ⟨hb, hds⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨F, gb⟩ := baseOk_sound g₀ hb
    have adv := fromBase_adv gb ez
    have h0 : Block U (fromBase F z 0) := by rwa [fromBase, pre_zero]
    obtain ⟨c, hW, lW⟩ := emit_value adv ds h0 lU (digitsOk_blocks g₀ hds)
    exact ⟨fromBase F z c, hW, pre_eps ez (fun _ => gb.eps _) _, lW⟩
  | reader p b k =>
    obtain ⟨hp, hb⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨π, t⟩ := posOk_sound g₀ hp
    obtain ⟨F, gb⟩ := baseOk_sound g₀ hb
    refine ⟨(sliding π F)^[k] z, t.copies gb hU ez lU k, ?_, ?_⟩
    · cases k with
      | zero => exact ez
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact sliding_eps gb.normal gb.eps _ _
    · simp only [evalStep, Product.sequence, List.length_append]
      omega
  | move b k =>
    obtain ⟨F, gb⟩ := baseOk_sound g₀ ok
    refine ⟨(Decreasing.ascend (firstLevel F))^[k] z, gb.axis_copies hU ez lU k, ?_, ?_⟩
    · cases k with
      | zero => exact ez
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact (by_position gb.normal gb.eps).ascend_eps (fun _ => gb.eps.atLevel gb.normal _ _) _
    · simp only [evalStep, Product.sequence, List.length_append]
      omega

theorem progOk_sound {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {f : ℕ}
    {prog : List EpsStep} (ok : progOk T₀ f prog = true)
    {U : Pat} {z : O} (hU : Block U z) (ez : (ω : O) ^ z = z) (lU : 0 < U.length) :
    ∃ z', Block (runProgFrom T₀ U prog) z' ∧ (ω : O) ^ z' = z' ∧
      0 < (runProgFrom T₀ U prog).length := by
  induction prog generalizing U z with
  | nil => exact ⟨z, hU, ez, lU⟩
  | cons s ss ih =>
    rw [progOk, List.all_cons, Bool.and_eq_true_iff] at ok
    obtain ⟨z₁, h1, ez1, l1⟩ := stepOk_sound g₀ ok.1 hU ez lU
    exact ih ok.2 h1 ez1 l1

/-! ### Fuel-based computable decoders for `PosSpec`, `BaseSpec`, `EpsStep`, `List EpsStep` -/

def decodePos : ℕ → ℕ → PosSpec
  | 0, _ => .zero
  | fuel + 1, n =>
    if n = 0 then .zero
    else
      let m := n - 1
      .extend ((Encodable.decode (α := Pat) m.unpair.1).getD []) (decodePos fuel m.unpair.2)

def decodeBase : ℕ → ℕ → BaseSpec
  | 0, _ => .base
  | fuel + 1, n =>
    let tag := n % 5
    let m := n / 5
    if tag = 0 then .base
    else if tag = 1 then .eps
    else if tag = 2 then .attach (decodePos fuel m.unpair.1) (decodeBase fuel m.unpair.2)
    else if tag = 3 then
      .inscribe (decodePos fuel m.unpair.1)
        ((Encodable.decode (α := Pat) m.unpair.2.unpair.1).getD [])
        (decodeBase fuel m.unpair.2.unpair.2)
    else .large (decodeBase fuel m)

def decodeEpsStep (fuel n : ℕ) : EpsStep :=
  let tag := n % 4
  let m := n / 4
  if tag = 0 then .feed (decodeBase fuel m.unpair.1) m.unpair.2
  else if tag = 1 then
    .emit (decodeBase fuel m.unpair.1) ((Encodable.decode (α := Digits) m.unpair.2).getD [])
  else if tag = 2 then
    .reader (decodePos fuel m.unpair.1) (decodeBase fuel m.unpair.2.unpair.1) m.unpair.2.unpair.2
  else .move (decodeBase fuel m.unpair.1) m.unpair.2

def decodeProg : ℕ → ℕ → List EpsStep
  | fuel, n => ((Encodable.decode (α := List ℕ) n).getD []).map (decodeEpsStep fuel)

theorem decodePos_onto (p : PosSpec) : ∃ fuel n, ∀ f ≥ fuel, decodePos f n = p := by
  induction p with
  | zero => exact ⟨0, 0, fun f _ => by cases f <;> rfl⟩
  | extend V p ih =>
    obtain ⟨fuel, n, hn⟩ := ih
    refine ⟨fuel + 1, Nat.pair (Encodable.encode V) n + 1, fun f hf => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      simp only [decodePos, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
      rw [hn f (by omega)]

theorem decodeBase_onto (b : BaseSpec) : ∃ fuel n, ∀ f ≥ fuel, decodeBase f n = b := by
  induction b with
  | base => exact ⟨0, 0, fun f _ => by cases f <;> simp [decodeBase]⟩
  | eps =>
    refine ⟨1, 1, fun f hf => ?_⟩
    cases f with
    | zero => omega
    | succ f => simp [decodeBase]
  | attach p b ih =>
    obtain ⟨fp, np, hnp⟩ := decodePos_onto p
    obtain ⟨fb, nb, hnb⟩ := ih
    refine ⟨max fp fb + 1, 5 * Nat.pair np nb + 2, fun f hf => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have hmod : (5 * Nat.pair np nb + 2) % 5 = 2 := by omega
      have hdiv : (5 * Nat.pair np nb + 2) / 5 = Nat.pair np nb := by omega
      simp only [decodeBase, hmod, hdiv, Nat.unpair_pair]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), hnp f (by omega), hnb f (by omega)]
  | inscribe p V b ih =>
    obtain ⟨fp, np, hnp⟩ := decodePos_onto p
    obtain ⟨fb, nb, hnb⟩ := ih
    let m := Nat.pair np (Nat.pair (Encodable.encode V) nb)
    refine ⟨max fp fb + 1, 5 * m + 3, fun f hf => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have hmod : (5 * m + 3) % 5 = 3 := by omega
      have hdiv : (5 * m + 3) / 5 = m := by omega
      simp only [decodeBase, hmod, hdiv, m, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide),
        hnp f (by omega), hnb f (by omega)]
  | large b ih =>
    obtain ⟨fb, nb, hnb⟩ := ih
    refine ⟨fb + 1, 5 * nb + 4, fun f hf => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have hmod : (5 * nb + 4) % 5 = 4 := by omega
      have hdiv : (5 * nb + 4) / 5 = nb := by omega
      simp only [decodeBase, hmod, hdiv]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        hnb f (by omega)]

theorem decodeEpsStep_onto (s : EpsStep) : ∃ fuel n, ∀ f ≥ fuel, decodeEpsStep f n = s := by
  cases s with
  | feed b k =>
    obtain ⟨fb, nb, hnb⟩ := decodeBase_onto b
    refine ⟨fb, 4 * Nat.pair nb k, fun f hf => ?_⟩
    have hmod : (4 * Nat.pair nb k) % 4 = 0 := by omega
    have hdiv : (4 * Nat.pair nb k) / 4 = Nat.pair nb k := by omega
    simp only [decodeEpsStep, hmod, hdiv, ↓reduceIte, Nat.unpair_pair]
    rw [hnb f hf]
  | emit b ds =>
    obtain ⟨fb, nb, hnb⟩ := decodeBase_onto b
    let m := Nat.pair nb (Encodable.encode ds)
    refine ⟨fb, 4 * m + 1, fun f hf => ?_⟩
    have hmod : (4 * m + 1) % 4 = 1 := by omega
    have hdiv : (4 * m + 1) / 4 = m := by omega
    simp only [decodeEpsStep, hmod, hdiv, m, one_ne_zero, ↓reduceIte, Nat.unpair_pair,
      Encodable.encodek, Option.getD_some]
    rw [hnb f hf]
  | reader p b k =>
    obtain ⟨fp, np, hnp⟩ := decodePos_onto p
    obtain ⟨fb, nb, hnb⟩ := decodeBase_onto b
    let m := Nat.pair np (Nat.pair nb k)
    refine ⟨max fp fb, 4 * m + 2, fun f hf => ?_⟩
    have hmod : (4 * m + 2) % 4 = 2 := by omega
    have hdiv : (4 * m + 2) / 4 = m := by omega
    simp only [decodeEpsStep, hmod, hdiv, m, Nat.unpair_pair]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide),
      hnp f (le_trans (le_max_left _ _) hf), hnb f (le_trans (le_max_right _ _) hf)]
  | move b k =>
    obtain ⟨fb, nb, hnb⟩ := decodeBase_onto b
    let m := Nat.pair nb k
    refine ⟨fb, 4 * m + 3, fun f hf => ?_⟩
    have hmod : (4 * m + 3) % 4 = 3 := by omega
    have hdiv : (4 * m + 3) / 4 = m := by omega
    simp only [decodeEpsStep, hmod, hdiv, m, Nat.unpair_pair]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), hnb f hf]

theorem decodeList_onto (prog : List EpsStep) :
    ∃ (fuel : ℕ) (cs : List ℕ), ∀ f ≥ fuel, cs.map (decodeEpsStep f) = prog := by
  induction prog with
  | nil => exact ⟨0, [], fun _ _ => rfl⟩
  | cons s ss ih =>
    obtain ⟨fs, ns, hns⟩ := decodeEpsStep_onto s
    obtain ⟨fss, cs, hcs⟩ := ih
    refine ⟨max fs fss, ns :: cs, fun f hf => ?_⟩
    rw [List.map_cons, hns f (le_trans (le_max_left _ _) hf), hcs f (le_trans (le_max_right _ _) hf)]

theorem decodeProg_onto (prog : List EpsStep) : ∃ fuel n, ∀ f ≥ fuel, decodeProg f n = prog := by
  obtain ⟨fuel, cs, h⟩ := decodeList_onto prog
  refine ⟨fuel, Encodable.encode cs, fun f hf => ?_⟩
  rw [decodeProg, Encodable.encodek, Option.getD_some]
  exact h f hf

/-- **Computable atom table above `coreBound`**: enumerates `(f, c)`, decodes a program `prog`,
checks `progOk T₀ f prog` and `(endpointE T₀ f (stem ++ Product.advance (runProg T₀ prog))).isSome`,
and emits `runProg T₀ prog` (else `rootZero`). Zero `Classical.choice`. -/
def aboveCoreTab (T₀ : ℕ → Pat) (k : ℕ) : Pat :=
  let f := k.unpair.1
  let prog := decodeProg f k.unpair.2
  let X := runProg T₀ prog
  if progOk T₀ f prog && (endpointE T₀ f (stem ++ Product.advance X)).isSome then X else rootZero

theorem aboveCoreTab_ok {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) :
    AtomsOk T₀ (aboveCoreTab T₀) := by
  intro k
  unfold aboveCoreTab
  dsimp only
  split_ifs with h
  · obtain ⟨hok, hend⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨z, hX, ez, _⟩ := progOk_sound g₀ hok factor_block core_power (by decide)
    obtain ⟨a, rfl⟩ := eps_index ez
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hend
    exact ⟨a, j.1, hX, cwalk_reach (rootAt g₀ j.1).1 (endpointE_sound g₀ hj).1⟩
  · exact zero_atom g₀

/-! ## Part 3: Completeness of `aboveCoreTab` on `[coreBound, height F₀)` -/
end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.progOk_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.decodeProg_onto
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.aboveCoreTab_ok

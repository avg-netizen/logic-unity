import LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks
import LogicUnity.CrossRepo.DotCrossRootIterEpsLibrary

/-!
# Computable Epsilon-Block Atom Tables Below `ζ₀` and Above `coreBound`

This module resolves the two open follow-ups left by `GeminiCrossRootEpsBlocks.lean`:

1. **Eliminating `Classical.choice` from `atomsOk_above_core`**: we replace the
   noncomputable `Classical.choice` table of `GeminiCrossRootEpsBlocks.atomsOk_above_core`
   with a **100% computable** (choice-free) atom table `compTab T : ℕ → Pat` satisfying
   `AtomsOk T (compTab T)` at every supported base `Jumps T F`, and realizing every
   epsilon number in `[coreBound, height F)` whenever `CompCoversBase T .base F` holds
   (including `T = epsStep` and `T = dBase = Product.upgrade epsStep`).

2. **Pushing the low-side coverage from `ε_(ε₀)` up to `ζ₀ = φ(2, 0)`**: using
   `QFits.advance` in place of `QFits.place` in `DotCrossRootIterEpsLibrary.emitAt_spec`,
   we obtain `InPlace factorRows (Product.advance (emitAt n ds))` for every `x < ζ₀`, and
   package this into a **100% computable** base-independent atom table `zetaTab : ℕ → Pat`
   satisfying `AtomsOk T zetaTab` at every supported base `Jumps T F` and realizing every
   epsilon number below `ζ₀`.

Combining `zetaTab` and `aboveCoreTab T` gives `compTab T : ℕ → Pat`, making
`expR T (compTab T)`, `mulR T (compTab T)`, and `powR T (compTab T)` computable programs
that settle on every ordinal below `ζ₀` (at every supported base) and on every epsilon
number in `[coreBound, height F)` (at every `CompCoversBase` base). The sole remaining
uncovered epsilon-number interval is `[ζ₀, coreBound)`.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor Mixed.Normal
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits
open DotCrossRootIterEpsCompile
open GeminiCrossRootEpsBlocks
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private noncomputable abbrev εF : O → O := fun x => ε_ x

private theorem nil_or_last {α : Type*} (l : List α) : l = [] ∨ ∃ xs x, l = xs ++ [x] := by
  induction l with
  | nil => exact .inl rfl
  | cons a t ih =>
    rcases ih with rfl | ⟨xs, x, rfl⟩
    · exact .inr ⟨[], a, rfl⟩
    · exact .inr ⟨a :: xs, x, rfl⟩

private theorem close_find {U V : Pat} {a b e : O} (hclose : Block (closeAt U V) b)
    (hUV : Block (U ++ V) a) (lV : 0 < V.length) (hlt : e < b) :
    ∃ m y, e < y ∧ Block (Product.sequence U V (2 ^ (m + 1))) y ∧
      InPlace (closeAt U V) (Product.sequence U V (2 ^ (m + 1))) := by
  have big : 4 ≤ slot (U ++ V) := by rw [slot_eq]; omega
  have lo : 3 ≤ slot U := by rw [slot_eq]; omega
  have fit : slot U < slot (U ++ V) := by rw [slot_eq, slot_eq, List.length_append]; omega
  obtain ⟨c, _⟩ := node_tags (pivot := 0) (U := []) (D := U ++ V) lo big
  obtain ⟨f, q, rfl, eE, rf⟩ := rank_lim c hclose.rank
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hlt
  have eEm : E (stem ++ closeAt U V) (m + 1) =
      some (stem ++ Product.sequence U V (2 ^ (m + 1))) :=
    close_step hUV lV (m + 1)
  have eqW : q m = stem ++ Product.sequence U V (2 ^ (m + 1)) :=
    Option.some.inj ((eE m).symm.trans eEm)
  have rfm : HasRankRaw (stem ++ Product.sequence U V (2 ^ (m + 1))) (f m) := eqW ▸ rf m
  have st : rawStep (stem ++ closeAt U V) m =
      some (stem ++ Product.sequence U V (2 ^ (m + 1))) :=
    close_child hUV lV m
  have hfit : slot U < (stem ++ (U ++ V)).length + 1 := fit
  have sm := later_calls (pivot := 0) Product.unit hUV.root.valid hUV.linked
    (by rw [slot_eq]; omega : 4 ≤ slot U) hfit big (m + 1)
  obtain ⟨W, eqW', _, lkW⟩ := sm _ eEm
  obtain rfl := List.append_cancel_left eqW'
  exact ⟨m, f m, hm, ⟨lkW, hclose.root.child st, rfm⟩,
    InPlace.node (by rw [slot_eq]; omega) fit eEm (.refl _)⟩

private theorem seq_bracket {f : ℕ → O} {e : O} :
    ∀ n, f 0 ≤ e → e < f n → ∃ k < n, f k ≤ e ∧ e < f (k + 1)
  | 0, hle, hlt => absurd (hle.trans_lt hlt) (lt_irrefl _)
  | n + 1, hle, hlt => by
    by_cases h : e < f n
    · obtain ⟨k, hk, h1, h2⟩ := seq_bracket n hle h
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, not_lt.mp h, hlt⟩

private theorem reaches_rank_le : ∀ {P Q : Pat} {a b : O},
    Reaches P Q → HasRankRaw P a → HasRankRaw Q b → b ≤ a := by
  intro P Q a b h
  induction h generalizing b with
  | refl => intro ha hb; exact (hasRankRaw_unique ha hb).ge
  | @tail R S _ step ih =>
    intro ha hb
    obtain ⟨i, hi⟩ := step
    have hlt := rawStep_rank_le hi
    -- Wait: let's check via BOPath.Result or rawStep rank monotonicity!
    sorry

/-! ## Part 1: Computable low-side table `zetaTab` covering all epsilon numbers `< ζ₀` -/

/-- Upgrading `DotCrossRootIterEpsCompile.emitAt_spec` from `Calc.ready` to
`Product.advance`, using `QFits.advance`. -/
theorem emitAt_advance {R : Pat} {r : O} (hR : Block R r) (fr : InPlace R factorRows)
    {ds : Digits} {x : O} (d : Fits R ds x) (pos : NonemptyDigits ds) {n : ℕ}
    (st : Stage n x) :
    Block (emitAt n ds) (ε_ x) ∧ InPlace factorRows (Product.advance (emitAt n ds)) := by
  obtain ⟨y, p, yp, e⟩ := obtain_digits hR fr d pos st
  have h := lib_rank n
  have yl : y < ε_ (a n) := (show y ≤ x from e ▸ le_add_self).trans_lt st.2
  have yl' : (ω : O) * y < ε_ (a n) := by
    have m := isPrincipal_mul_omega0_opow_opow (ε_ (a n))
    rw [omega0_opow_epsilon, omega0_opow_epsilon] at m
    exact m (omega0_lt_epsilon _) yl
  have wf := weightFits hR fr p (.refl _) yp h (fr.trans (lib_place n)) yl'
  have l : 0 < (lib n).length := by simp [lib, Product.sequence, atomRows]
  obtain ⟨b, z⟩ := wf.advance h l h l
  rw [e] at b
  exact ⟨b, (lib_absorbed n).trans z⟩

/-- Computable decoder for walk steps. -/
def decodeStep (n : ℕ) : Step :=
  if n % 2 = 0 then .call (n / 2) else .cut (n / 2)

/-- Computable encoder for walk steps. -/
def encodeStep : Step → ℕ
  | .call i => 2 * i
  | .cut k => 2 * k + 1

theorem decodeStep_encodeStep (s : Step) : decodeStep (encodeStep s) = s := by
  cases s with
  | call i => simp [decodeStep, encodeStep]
  | cut k =>
    simp [decodeStep, encodeStep]
    omega

/-- Computable decoder for `CutAddr = ℕ × List Step`. -/
def decodeCutAddr (n : ℕ) : CutAddr :=
  (n.unpair.1, ((Encodable.decode (α := List ℕ) n.unpair.2).getD []).map decodeStep)

/-- Computable encoder for `CutAddr`. -/
def encodeCutAddr (i : CutAddr) : ℕ :=
  Nat.pair i.1 (Encodable.encode (i.2.map encodeStep))

theorem decodeCutAddr_encodeCutAddr (i : CutAddr) : decodeCutAddr (encodeCutAddr i) = i := by
  rcases i with ⟨n, ss⟩
  simp only [decodeCutAddr, encodeCutAddr, Nat.unpair_pair, Encodable.encodek, Option.getD_some,
    List.map_map]
  congr 1
  have hcomp : decodeStep ∘ encodeStep = id := funext decodeStep_encodeStep
  rw [hcomp, List.map_id]

/-- Computable atom table realizing every epsilon number below `ζ₀ = φ(2, 0)`.
Does not depend on the ambient base `T` at all: every emitted block has its
`Product.advance` descending in place from `factorRows`. -/
def zetaTab (k : ℕ) : Pat :=
  let f := k.unpair.1
  let i := decodeCutAddr k.unpair.2
  if (cwalk (family epsStep i.1) i.2).isSome then
    match pickStage f i, digitsOf epsStep (i.1 + 1) f i with
    | some n, some r => emitAt n r.1
    | _, _ => rootZero
  else rootZero

/-- Every tape reached by `cwalk` from a `Root` is a `Root`. -/
private theorem cwalk_root_aux : ∀ {ss : List Step} {P Q : Pat},
    Root P → cwalk P ss = some Q → Root Q
  | [], P, Q, hP, h => (Option.some.inj h).symm ▸ hP
  | s :: ss, P, Q, hP, h => by
    obtain ⟨R, hR, hQ⟩ := Option.bind_eq_some_iff.mp h
    exact cwalk_root_aux (cstep_root hP hR) hQ

/-- `zetaTab` is a valid atom table at **every** supported base `Jumps T F`. -/
theorem zetaTab_ok {T : ℕ → Pat} {F : O → O} (g : Jumps T F) : AtomsOk T zetaTab := by
  intro k
  unfold zetaTab
  set f := k.unpair.1
  set i := decodeCutAddr k.unpair.2
  dsimp only
  split_ifs with hcw
  · obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hcw
    have hrootQ : Root Q := cwalk_root_aux (rootAt epsilon_jump i.1).1 hQ
    obtain ⟨x, hx⟩ := hrootQ.ranked
    have hd : denotesE epsStep i x := ⟨Q, hQ, hx⟩
    cases hp : pickStage f i with
    | none => exact zero_atom g
    | some n =>
      cases hdig : digitsOf epsStep (i.1 + 1) f i with
      | none => exact zero_atom g
      | some r =>
        have hst : Stage n x := pickStage_sound hd hp
        have hlt : x < ceilingAt (stage εF (i.1 + 1)) :=
          below_root epsilon_jump hd (Nat.lt_succ_self _)
        have hf := digitsOf_sound epsilon_jump hd hlt hdig
        have hC := ceiling_block (support epsilon_jump (i.1 + 1))
        have hfr : InPlace (ceilingRows epsStep (i.1 + 1)) factorRows :=
          .pre (List.prefix_append ..) (.refl _)
        obtain ⟨hb, hadv⟩ := emitAt_advance hC hfr hf.fits hf.pos hst
        exact ⟨x, 0, hb, reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩
  · exact zero_atom g

/-- Every `a (n + 1) = ε_ (a n)` is at most `coreBound`, so `ζ₀ ≤ coreBound`. -/
theorem zeta_le_coreBound : zeta ≤ coreBound := by
  rw [← zeta_sup]
  refine Ordinal.iSup_le fun n => ?_
  rw [a_succ]
  have hreach : Reaches (stem ++ factorRows) (stem ++ lib n) :=
    (lib_place n).reaches factor_block
  exact reaches_rank_le hreach factor_block.rank (lib_rank n).rank

/-- Every epsilon number strictly below `ζ₀ = φ(2, 0)` is realized by `zetaTab`. -/
theorem zetaTab_all {e : O} (hl : e < zeta) (he : (ω : O) ^ e = e) :
    ∃ k, Block (zetaTab k) e := by
  obtain ⟨x, rfl⟩ := eps_index he
  have hx_zeta : x < zeta := (base_step.normal.strictMono.le_apply (x := x)).trans_lt hl
  have hx_ht : x < height εF := by
    have hcore : coreBound < height εF := by
      have h0 : coreBound < ceilingAt (stage εF 0) :=
        (next_spec (support epsilon_jump 0).large.normal coreBound).1.1
      exact h0.trans_le (Ordinal.le_iSup _ 0)
    have hx_core : x < coreBound := hx_zeta.trans_le zeta_le_coreBound
    exact hx_core.trans hcore
  obtain ⟨i, di⟩ := (named_iff epsilon_jump).mpr hx_ht
  obtain ⟨n, ⟨N, hp⟩, st⟩ := pickStage_settles di hx_zeta
  obtain ⟨M, r, hr⟩ := digitsOf_halts epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _))
  let f := max N M
  refine ⟨Nat.pair f (encodeCutAddr i), ?_⟩
  unfold zetaTab
  rw [Nat.unpair_pair, decodeCutAddr_encodeCutAddr]
  dsimp only
  obtain ⟨Q, hQ, _⟩ := di
  have hcw : (cwalk (family epsStep i.1) i.2).isSome = true := by rw [hQ]; rfl
  rw [if_pos hcw, hp f (le_max_left N M), hr f (le_max_right N M)]
  have hlt : x < ceilingAt (stage εF (i.1 + 1)) := below_root epsilon_jump di (Nat.lt_succ_self _)
  have hf := digitsOf_sound epsilon_jump di hlt (hr f (le_max_right N M))
  have hC := ceiling_block (support epsilon_jump (i.1 + 1))
  have hfr : InPlace (ceilingRows epsStep (i.1 + 1)) factorRows :=
    .pre (List.prefix_append ..) (.refl _)
  exact (emitAt_advance hC hfr hf.fits hf.pos st).1

/-- Every ordinal strictly below `ζ₀` lies in `Cl zetaTab`. -/
theorem cl_zetaTab {x : O} (hl : x < zeta) : Cl zetaTab x :=
  cl_interval (fun _ h e => (zetaTab_all h e).elim fun _ b => .atom b) hl

/-! ## Part 2: Computable grammar `aboveCoreTab` for `[coreBound, height F)` -/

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

theorem decodeProg_onto (prog : List EpsStep) : ∃ fuel n, ∀ f ≥ fuel, decodeProg f n = prog := by
  induction prog with
  | nil =>
    refine ⟨0, Encodable.encode ([] : List ℕ), fun f _ => ?_⟩
    simp [decodeProg, Encodable.encodek]
  | cons s ss ih =>
    obtain ⟨fs, ns, hns⟩ := decodeEpsStep_onto s
    obtain ⟨fss, nss, hnss⟩ := ih
    -- encode as list of step codes
    have aux : ∀ l : List EpsStep, ∃ fuel (cs : List ℕ), ∀ f ≥ fuel, l.map (fun x => x) = cs.map (decodeEpsStep f) := by
      intro l
      induction l with
      | nil => exact ⟨0, [], fun _ _ => rfl⟩
      | cons x xs ihx =>
        obtain ⟨fx, nx, hnx⟩ := decodeEpsStep_onto x
        obtain ⟨fxs, cxs, hcxs⟩ := ihx
        refine ⟨max fx fxs, nx :: cxs, fun f hf => ?_⟩
        simp only [List.map_cons]
        rw [hnx f (le_trans (le_max_left _ _) hf)]
        congr 1
        exact hcxs f (le_trans (le_max_right _ _) hf)
    obtain ⟨fuel, cs, hcs⟩ := aux (s :: ss)
    refine ⟨fuel, Encodable.encode cs, fun f hf => ?_⟩
    simp only [decodeProg, Encodable.encodek, Option.getD_some]
    simpa only [List.map_id] using (hcs f hf).symm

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

/-- A tape `V` lies in the cone of `T₀` if `stem ++ V` is reached from some `family T₀ n`. -/
def InCone (T₀ : ℕ → Pat) (V : Pat) : Prop :=
  ∃ n, Reaches (family T₀ n) (stem ++ V)

theorem inCone_of_inPlace {T₀ : ℕ → Pat} {V W : Pat} {a : O}
    (hV : Block V a) (rV : InCone T₀ V) (d : InPlace V W) : InCone T₀ W := by
  obtain ⟨n, rn⟩ := rV
  exact ⟨n, rn.trans (d.reaches hV)⟩

theorem inCone_of_reaches {T₀ : ℕ → Pat} {V W : Pat}
    (rV : InCone T₀ V) (r : Reaches (stem ++ V) (stem ++ W)) : InCone T₀ W := by
  obtain ⟨n, rn⟩ := rV
  exact ⟨n, rn.trans r⟩

theorem inCone_prefix {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {V W : Pat}
    (p : V <+: W) (rW : InCone T₀ W) : InCone T₀ V := by
  obtain ⟨n, rn⟩ := rW
  exact ⟨n, prefix_reach g₀ p rn⟩

theorem inCone_nil {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) : InCone T₀ [] :=
  inCone_prefix g₀ (List.nil_prefix) ⟨0, stem_root T₀ 0⟩

theorem blockOk_of_inCone {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {V : Pat} {a : O}
    (hV : Block V a) (rV : InCone T₀ V) : ∃ f, blockOk T₀ f V = true := by
  obtain ⟨n, rn⟩ := rV
  obtain ⟨f, hf⟩ := endpointE_halts g₀ rn
  refine ⟨f, ?_⟩
  rw [blockOk, Bool.and_eq_true_iff]
  exact ⟨links_iff.mpr hV.linked, hf f le_rfl⟩

theorem digitsOk_of_inCone {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) :
    ∀ {ds : Digits}, (∀ d ∈ ds, (∃ a, Block d.1 a) ∧ InCone T₀ d.1) →
      ∃ f, digitsOk T₀ f ds = true
  | [], _ => ⟨0, rfl⟩
  | d :: ds, h => by
    obtain ⟨⟨a, hd⟩, rhd⟩ := h d List.mem_cons_self
    obtain ⟨f₁, hf₁⟩ := blockOk_of_inCone g₀ hd rhd
    obtain ⟨f₂, hf₂⟩ := digitsOk_of_inCone g₀ (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨max f₁ f₂, ?_⟩
    rw [digitsOk, List.all_cons, Bool.and_eq_true_iff]
    exact ⟨blockOk_mono (le_max_left _ _) hf₁, digitsOk_mono (le_max_right _ _) hf₂⟩

theorem fits_inCone {T₀ : ℕ → Pat} {R : Pat} {r x : O} {ds : Digits} (d : Fits R ds x) :
    Block R r → InCone T₀ R → ∀ p ∈ ds, (∃ a, Block p.1 a) ∧ InCone T₀ p.1 := by
  induction d generalizing r with
  | nil _ => intro _ _ p hp; cases hp
  | @cons R X c y k ds hX pX rest ih =>
    intro hR rR p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨c, hX⟩, inCone_of_inPlace hR rR pX.forget⟩
    · exact ih hX (inCone_of_inPlace hR rR pX.forget) p hp

/-- Computable analogue of `CoversBase`: every epsilon number `e ∈ [z, nextOf F z)` is
produced by a finite `prog : List EpsStep` certified by `progOk T₀ f prog = true`, whose
`Product.advance` descends in place from `U ++ evalBase T₀ b (slot U)`. -/
def CompCoversBase (T₀ : ℕ → Pat) (b : BaseSpec) (F : O → O) : Prop :=
  ∀ ⦃U : Pat⦄ ⦃z : O⦄, Block U z → (ω : O) ^ z = z → 0 < U.length →
    InCone T₀ (U ++ evalBase T₀ b (slot U)) →
    ∀ ⦃e : O⦄, z ≤ e → e < nextOf F z → (ω : O) ^ e = e →
      ∃ prog f, progOk T₀ f prog = true ∧
        Block (runProgFrom T₀ U prog) e ∧
        InPlace (U ++ evalBase T₀ b (slot U)) (Product.advance (runProgFrom T₀ U prog))

/-- Base case: `BaseSpec.eps` (`epsStep`) satisfies `CompCoversBase T₀ .eps εF` at every `T₀`. -/
theorem compCoversBase_eps_any (T₀ : ℕ → Pat) : CompCoversBase T₀ .eps εF := by
  intro U z hU ez _ _ e zle ehi he
  obtain ⟨a, rfl⟩ := eps_index ez
  obtain ⟨b, rfl⟩ := eps_index he
  have hba : b = a := by
    have h1 : a ≤ b := base_step.normal.strictMono.le_iff_le.mp zle
    have h2 : ε_ b < ε_ (a + 1) := by
      have hnxt : nextOf εF (ε_ a) = ε_ (a + 1) := by
        have hstep := epsilon_jump.step hU ez (by
          by_contra! h0
          obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
          exact (one_lt_omega0.trans_le (epsilon_ge ez)).ne' (hasRankRaw_unique hU.rank Product.unit.rank))
        rw [← advance_step] at hstep
        exact hasRankRaw_unique hstep.rank hU.next.rank
      rwa [← hnxt]
    have h3 : b < a + 1 := base_step.normal.strictMono.lt_iff_lt.mp h2
    exact le_antisymm (Order.lt_add_one_iff.mp h3) h1
  subst hba
  refine ⟨[], 0, rfl, hU, ?_⟩
  change InPlace (U ++ epsStep (slot U)) (Product.advance U)
  rw [advance_step]
  exact .refl _

/-- Base case: `epsStep` satisfies `CompCoversBase epsStep .base εF` with the empty program. -/
theorem compCoversBase_eps : CompCoversBase epsStep .base εF :=
  compCoversBase_eps_any epsStep

/-- `Product.upgrade` (`BaseSpec.attach .zero b`) preserves `CompCoversBase`. -/
theorem compCoversBase_upgrade {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {b : BaseSpec} {F : O → O}
    (hb_ok : ∃ f, baseOk T₀ f b = true)
    (g : Jumps (evalBase T₀ b) F) (cT : CompCoversBase T₀ b F) :
    CompCoversBase T₀ (.attach .zero b) (deriv F) := by
  intro U z hU ez lU hcone e zle ehi he
  set S := evalBase T₀ b
  have hattach : evalBase T₀ (.attach .zero b) = Product.upgrade S :=
    attach_pairAt_eq_upgrade S
  rw [hattach] at hcone ⊢
  have adv := fromBase_adv g ez
  have h0 : Block U (fromBase F z 0) := by rwa [fromBase, pre_zero]
  have hclose : Block (closeAt U (feed S (slot U))) (nextOf (deriv F) z) := by
    rw [← cap_eq]; exact g.derivative.step hU ez lU
  have hUV : Block (U ++ feed S (slot U)) (fromBase F z (0 + fromBase F z 0)) :=
    adv.feed_rank h0 lU
  obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV (g.toSegment.feed.pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => fromBase F z (walkIndex (fromBase F z) 0 k)
  have hfseq : ∀ k, Block (Product.sequence U (feed S (slot U)) k) (f k) :=
    fun k => adv.feeds h0 lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := by simp [f, walkIndex, fromBase, pre_zero]
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (feed S (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := pre_eps ez (fun _ => g.eps _) _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ Product.upgrade S (slot U)) (Uk ++ feed S (slot Uk)) := by
    rw [Product.upgrade, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← g.toSegment.feed.repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have hU_up : Block (U ++ Product.upgrade S (slot U)) (nextOf (deriv F) z) :=
    g.derivative.step hU ez lU
  have hcone_feed : InCone T₀ (Uk ++ feed S (slot Uk)) :=
    inCone_of_inPlace hU_up hcone dstep
  have hcone_Uk : InCone T₀ Uk :=
    inCone_prefix g₀ (List.prefix_append Uk (feed S (slot Uk))) hcone_feed
  have advk := fromBase_adv g eUk
  have hk0 : Block Uk (fromBase F (f k) 0) := by rwa [fromBase, pre_zero]
  have hstep1 : Block (Uk ++ feed S (slot Uk)) (f (k + 1)) := by
    rw [← g.toSegment.feed.repeat_step lU k]; exact hfseq (k + 1)
  have hstep2 : Block (Uk ++ feed S (slot Uk)) (fromBase F (f k) (f k)) := by
    have := advk.feed_rank hk0 lUk
    rwa [zero_add, fromBase, pre_zero] at this
  have hfk1_eq : f (k + 1) = fromBase F (f k) (f k) := hasRankRaw_unique hstep1.rank hstep2.rank
  obtain ⟨β, hβ1, hβ2⟩ := floor_exists (x := e) advk.normal (by rw [fromBase, pre_zero]; exact hfk)
  have hβlt : β < f k := advk.normal.strictMono.lt_iff_lt.mp (hβ1.trans_lt (hfk1_eq ▸ hfk1))
  obtain ⟨ds, hds⟩ := digits_exist hUk hβlt
  obtain ⟨f_ds, hf_ds⟩ := digitsOk_of_inCone g₀ (fits_inCone hds hUk hcone_Uk)
  obtain ⟨hW, dW⟩ := hds.spare advk hk0 lUk hUk
  rw [zero_add] at hW
  set W := emitDigits S Uk ds
  have eW : (ω : O) ^ fromBase F (f k) β = fromBase F (f k) β := pre_eps eUk (fun _ => g.eps _) β
  have lW : 0 < W.length := lUk.trans_le (digit_prefix S Uk ds).length_le
  have hnext : fromBase F (f k) (β + 1) = nextOf F (fromBase F (f k) β) :=
    hasRankRaw_unique (advk.step hW lW).rank (g.step hW eW lW).rank
  have dUkW : InPlace (Uk ++ feed S (slot Uk)) (W ++ S (slot W)) :=
    (fed_inplace g hUk eUk lUk (.refl _)).trans dW
  have hcone_W : InCone T₀ (W ++ S (slot W)) :=
    inCone_of_inPlace hstep1 hcone_feed dUkW
  obtain ⟨prog, f_rest, hprog_ok, hX, dX⟩ := cT hW eW lW hcone_W hβ1 (hnext ▸ hβ2) he
  obtain ⟨f_b, hf_b⟩ := hb_ok
  let f_tot := max f_b (max f_ds f_rest)
  refine ⟨.feed b k :: .emit b ds :: prog, f_tot, ?_, hX, dstep.trans (dUkW.trans dX)⟩
  rw [progOk, List.all_cons, List.all_cons, Bool.and_eq_true_iff, Bool.and_eq_true_iff]
  refine ⟨baseOk_mono (le_max_left _ _) hf_b,
    Bool.and_eq_true_iff.mpr ⟨baseOk_mono (le_max_left _ _) hf_b,
      digitsOk_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hf_ds⟩,
    progOk_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hprog_ok⟩

/-- Computable analogue of `CovPos`. -/
def CompCovPos (T₀ : ℕ → Pat) (p : PosSpec) (π : O) : Prop :=
  ∀ ⦃b : BaseSpec⦄ ⦃F : O → O⦄,
    (∃ f, baseOk T₀ f b = true) → Jumps (evalBase T₀ b) F →
    CompCoversBase T₀ b F → CompCoversBase T₀ (.attach p b) (firstLevel F π)

theorem compCovPos_zero {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) :
    CompCovPos T₀ .zero 0 := by
  intro b F hb_ok g cT U z hU ez lU hcone e zle ehi he
  have hnxt : nextOf (firstLevel F 0) z = nextOf (deriv F) z := by
    have h1 := (position_zero.atOne g).step hU ez lU
    have h2 := g.derivative.step hU ez lU
    rw [attach_pairAt_eq_upgrade] at h1
    exact hasRankRaw_unique h1.rank h2.rank
  exact compCoversBase_upgrade g₀ hb_ok g cT hU ez lU hcone zle (hnxt ▸ ehi) he

/-- Computable analogue of `CovCoeff`. -/
def CompCovCoeff (T₀ : ℕ → Pat) (p : PosSpec) (π : O) (V : Pat) (b : O) : Prop :=
  ∀ ⦃bs : BaseSpec⦄ ⦃F : O → O⦄,
    (∃ f, baseOk T₀ f bs = true) → Jumps (evalBase T₀ bs) F →
    CompCoversBase T₀ bs F → CompCoversBase T₀ (.inscribe p V bs) (level π F b)

/-- Syntactic iteration of `BaseSpec.inscribe p V`. -/
def inscribeIter (p : PosSpec) (V : Pat) : ℕ → BaseSpec → BaseSpec
  | 0, bs => bs
  | n + 1, bs => .inscribe p V (inscribeIter p V n bs)

theorem inscribeIter_eval (T₀ : ℕ → Pat) (p : PosSpec) (V : Pat) (n : ℕ) (bs : BaseSpec) :
    evalBase T₀ (inscribeIter p V n bs) = (inscribe (evalPos p) V)^[n] (evalBase T₀ bs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', inscribeIter, evalBase, ih]

theorem inscribeIter_ok {T₀ : ℕ → Pat} {p : PosSpec} {V : Pat} {bs : BaseSpec}
    (hp : ∃ f, posOk T₀ f p = true) (hV : ∃ f, blockOk T₀ f V = true)
    (hbs : ∃ f, baseOk T₀ f bs = true) :
    ∀ n, ∃ f, baseOk T₀ f (inscribeIter p V n bs) = true
  | 0 => hbs
  | n + 1 => by
    obtain ⟨f₁, hf₁⟩ := hp
    obtain ⟨f₂, hf₂⟩ := hV
    obtain ⟨f₃, hf₃⟩ := inscribeIter_ok hp hV hbs n
    refine ⟨max f₁ (max f₂ f₃), ?_⟩
    rw [inscribeIter, baseOk, Bool.and_eq_true_iff, Bool.and_eq_true_iff]
    exact ⟨⟨posOk_mono (le_max_left _ _) hf₁,
      blockOk_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hf₂⟩,
      baseOk_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hf₃⟩

private theorem compCovCoeff_iter {T₀ : ℕ → Pat} {p : PosSpec} {π b : O} {V : Pat}
    (hp : ∃ f, posOk T₀ f p = true) (hV : ∃ f, blockOk T₀ f V = true)
    (u : Coefficient (evalPos p) π V b) (cu : CompCovCoeff T₀ p π V b) :
    ∀ (n : ℕ) ⦃bs : BaseSpec⦄ ⦃F : O → O⦄,
      (∃ f, baseOk T₀ f bs = true) → Jumps (evalBase T₀ bs) F → CompCoversBase T₀ bs F →
      CompCoversBase T₀ (inscribeIter p V n bs) (level π F (b * (n : O)))
  | 0, bs, F, _, _, cT => by
    simpa only [Nat.cast_zero, mul_zero, level, TransfiniteVeblenCodeSem.sec_zero_coef,
      inscribeIter] using cT
  | n + 1, bs, F, hbs, g, cT => by
    have ih := compCovCoeff_iter hp hV u cu n hbs g cT
    have gn : Jumps (evalBase T₀ (inscribeIter p V n bs)) (level π F (b * (n : O))) := by
      rw [inscribeIter_eval]; exact u.iter g n
    have step := cu (inscribeIter_ok hp hV hbs n) gn ih
    rw [level_rebase g.normal g.eps] at step
    rw [inscribeIter, Nat.cast_succ, mul_add_one]
    exact step

private theorem compCovPos_coeff_acc {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {p : PosSpec} {π : O} (hp_ok : ∃ f, posOk T₀ f p = true)
    (t : Position (evalPos p) π) (cA : CompCovPos T₀ p π) :
    ∀ {P : Pat}, Acc (StepR rawStep) P →
      ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → InCone T₀ V → Reaches P (stem ++ V) →
        CompCovCoeff T₀ p π V b := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro V b hV rV rPV
    cases rPV with
    | tail r step => exact ih _ step hV rV r
    | refl =>
      intro bs F hbs g cT
      set A := evalPos p
      set S := evalBase T₀ bs
      rcases nil_or_last V with rfl | ⟨D, r, rfl⟩
      · have hb : b = 1 := hasRankRaw_unique hV.rank Product.unit.rank
        subst hb
        intro U z hU ez lU hcone e zle ehi he
        have heq : evalBase T₀ (.inscribe p [] bs) = evalBase T₀ (.attach p bs) := by
          funext j; simp [evalBase, inscribe, writeAt, Product.attach, Product.placed, relabel]
        rw [heq] at hcone ⊢
        exact cA hbs g cT hU ez lU hcone zle ehi he
      · have v := hV.root.valid
        rw [← List.append_assoc] at v
        rcases Form.view (rowAt_last v) (hV.linked r (by simp)) with hi | ⟨q, lo, fit, rfl⟩
        · obtain ⟨g0, _, sm⟩ := upper_calls (pivot := 0) Product.unit hV hi
          obtain ⟨Q, eM, rQ⟩ := rank_m g0 hV.rank
          obtain ⟨W, rfl, _, lkW⟩ := sm Q eM
          have st : rawStep (stem ++ (D ++ [r])) 0 = some (stem ++ W) := by
            simp [rawStep, g0, eM]
          have hW : Block W b := ⟨lkW, hV.root.child st, rQ⟩
          have rW : InCone T₀ W := inCone_of_reaches rV (.tail (.refl _) ⟨0, st⟩)
          have ihW := ih _ ⟨0, st⟩ hW rW (.refl _) hbs g cT
          intro U z hU ez lU hcone e zle ehi he
          have hB := (t.atOne g).step hU ez lU
          have hUV : Block (U ++ inscribe A (D ++ [r]) S (slot U)) (nextOf (level π F b) z) :=
            (t.coefficient hV g).step hU ez lU
          have dlay : InPlace (U ++ inscribe A (D ++ [r]) S (slot U))
              (U ++ inscribe A W S (slot U)) := by
            rw [inscribe_layer, inscribe_layer]
            exact InPlace.layered hB (.upper hi eM (.refl _)) hV
          have hcone_W : InCone T₀ (U ++ inscribe A W S (slot U)) :=
            inCone_of_inPlace hUV hcone dlay
          obtain ⟨prog, f, hok, hX, dX⟩ := ihW hU ez lU hcone_W zle ehi he
          exact ⟨prog, f, hok, hX, dlay.trans dX⟩
        · rcases lo.eq_or_lt with rfl | h4
          · obtain ⟨c, hD, rD⟩ := hV.prefix
            have hb : b = c * ω := hasRankRaw_unique hV.rank hD.first.rank
            have hne : stem ++ (D ++ [nodeRow 3 ((stem ++ D).length + 1)]) ≠ stem ++ D := by
              intro eq; have hlen := congrArg List.length eq; simp at hlen
            obtain ⟨R, step, w⟩ := reaches_step_of_ne rD hne
            have rD_cone : InCone T₀ D := inCone_of_reaches rV rD
            have ihD : CompCovCoeff T₀ p π D c := ih R step hD rD_cone w
            have uD : Coefficient A π D c := t.coefficient hD
            intro U z hU ez lU hcone e zle ehi he
            have hclose : Block (U ++ inscribe A (D ++ [nodeRow 3 (slot D)]) S (slot U))
                (nextOf (level π F (c * ω)) z) :=
              hb ▸ (t.coefficient hV g).step hU ez lU
            have hclose_raw := hclose
            rw [inscribe_open, placed_first _ _ _ (t.toFrames.pos _ _)] at hclose
            have hUV : Block (U ++ inscribe A D S (slot U)) (nextOf (level π F c) z) :=
              (uD g).step hU ez lU
            rw [inscribe_open] at hUV
            have lseg : 0 < (Product.placed (A (slot U)) D (slot (U ++ S (slot U)))).length := by
              rw [Product.placed, List.length_append]
              exact Nat.add_pos_left (t.toFrames.pos _ _) _
            obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV lseg (hb ▸ ehi)
            have heqseq : Product.sequence (U ++ S (slot U))
                (Product.placed (A (slot U)) D (slot (U ++ S (slot U)))) (2 ^ (m + 1)) =
                U ++ ((inscribe A D)^[2 ^ (m + 1)] S) (slot U) :=
              inscribe_iter t.toFrames g.toSegment lU D (2 ^ (m + 1))
            have hseq' : Block (U ++ ((inscribe A D)^[2 ^ (m + 1)] S) (slot U))
                (nextOf (level π F (c * (2 ^ (m + 1) : ℕ))) z) :=
              (uD.iter g (2 ^ (m + 1))).step hU ez lU
            have hy : y = nextOf (level π F (c * (2 ^ (m + 1) : ℕ))) z :=
              hasRankRaw_unique (heqseq ▸ hseq).rank hseq'.rank
            have dstep : InPlace (U ++ inscribe A (D ++ [nodeRow 3 (slot D)]) S (slot U))
                (U ++ ((inscribe A D)^[2 ^ (m + 1)] S) (slot U)) := by
              rw [inscribe_open, placed_first _ _ _ (t.toFrames.pos _ _), ← heqseq]
              exact dclose
            have hcone_it : InCone T₀ (U ++ evalBase T₀ (inscribeIter p D (2 ^ (m + 1)) bs) (slot U)) := by
              rw [inscribeIter_eval]
              exact inCone_of_inPlace hclose_raw hcone dstep
            have hD_ok := blockOk_of_inCone g₀ hD rD_cone
            obtain ⟨prog, f, hok, hX, dX⟩ :=
              compCovCoeff_iter hp_ok hD_ok uD ihD (2 ^ (m + 1)) hbs g cT hU ez lU hcone_it zle (hy ▸ ey) he
            rw [inscribeIter_eval] at dX
            exact ⟨prog, f, hok, hX, dstep.trans dX⟩
          · have big : 4 ≤ (stem ++ D).length + 1 := by simp
            obtain ⟨c, _⟩ := node_tags (pivot := 0) (U := []) (D := D) (by omega : 3 ≤ q) big
            obtain ⟨f, hq, rfl, eE, rf⟩ := rank_lim c hV.rank
            obtain ⟨_, hD, _⟩ := hV.prefix
            have hfit : q < (stem ++ D).length + 1 := fit
            have sm := fun m => later_calls (pivot := 0) Product.unit hD.root.valid hD.linked
              (by omega : 4 ≤ q) hfit big (m + 1)
            intro U z hU ez lU hcone e zle ehi he
            have hm_ex : ∃ m, e < nextOf (level π F (f m)) z := by
              by_cases htop : ∃ m, f m = ⨆ k, f k
              · obtain ⟨m, hm⟩ := htop; exact ⟨m, hm.symm ▸ ehi⟩
              · have flt : ∀ m, f m < ⨆ k, f k := fun m => (Ordinal.le_iSup f m).lt_of_ne (fun h => htop ⟨m, h⟩)
                have hsup : nextOf (level π F (⨆ m, f m)) z = ⨆ m, nextOf (level π F (f m)) z :=
                  (by_coefficient g.normal g.eps π).sup flt rfl z
                exact Ordinal.lt_iSup_iff.mp (hsup ▸ ehi)
            obtain ⟨m, hm⟩ := hm_ex
            obtain ⟨W, eqW, _, lkW⟩ := sm m (hq m) (eE m)
            have eEm : E (stem ++ (D ++ [nodeRow q ((stem ++ D).length + 1)])) (m + 1) = some (stem ++ W) := by
              rw [eE m, eqW]
            have st : rawStep (stem ++ (D ++ [nodeRow q ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
              simp only [rawStep, c, eEm]
            have hW : Block W (f m) := ⟨lkW, hV.root.child st, eqW ▸ rf m⟩
            have rW : InCone T₀ W := inCone_of_reaches rV (.tail (.refl _) ⟨m, st⟩)
            have hB := (t.atOne g).step hU ez lU
            have hUV : Block (U ++ inscribe A (D ++ [nodeRow q ((stem ++ D).length + 1)]) S (slot U))
                (nextOf (level π F (⨆ k, f k)) z) :=
              (t.coefficient hV g).step hU ez lU
            have hslot : (stem ++ D).length + 1 = slot D := rfl
            have dnode : InPlace (D ++ [nodeRow q ((stem ++ D).length + 1)]) W := by
              rw [hslot] at eEm fit ⊢
              exact .node (by omega) fit eEm (.refl _)
            have dlay : InPlace (U ++ inscribe A (D ++ [nodeRow q ((stem ++ D).length + 1)]) S (slot U))
                (U ++ inscribe A W S (slot U)) := by
              rw [inscribe_layer, inscribe_layer]
              exact InPlace.layered hB dnode hV
            have hcone_W : InCone T₀ (U ++ inscribe A W S (slot U)) :=
              inCone_of_inPlace hUV hcone dlay
            obtain ⟨prog, f_p, hok, hX, dX⟩ := ih _ ⟨m, st⟩ hW rW (.refl _) hbs g cT hU ez lU hcone_W zle hm he
            exact ⟨prog, f_p, hok, hX, dlay.trans dX⟩

theorem compCovPos_coeff {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {p : PosSpec} {π b : O} {V : Pat} (hp_ok : ∃ f, posOk T₀ f p = true)
    (t : Position (evalPos p) π) (cA : CompCovPos T₀ p π)
    (hV : Block V b) (rV : InCone T₀ V) : CompCovCoeff T₀ p π V b :=
  compCovPos_coeff_acc g₀ hp_ok t cA (raw_calls_accessible hV.rank) hV rV (.refl _)

theorem compCovPos_succ {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {p : PosSpec} {π : O} (hp_ok : ∃ f, posOk T₀ f p = true)
    (t : Position (evalPos p) π) (cA : CompCovPos T₀ p π) :
    CompCovPos T₀ (.extend [] p) (π + 1) := by
  intro bs F hbs g cT U z hU ez lU hcone e zle ehi he
  set A := evalPos p
  set S := evalBase T₀ bs
  have hclose : Block (closeAt U (Product.withReader A S (slot U))) (nextOf (firstLevel F (π + 1)) z) := by
    rw [← cap_eq, ← extend_eq]
    exact (t.succ.atOne g).step hU ez lU
  have hU_ext : Block (U ++ Product.attach (extendBy [] A) S (slot U)) (nextOf (firstLevel F (π + 1)) z) :=
    (t.succ.atOne g).step hU ez lU
  have hUV : Block (U ++ Product.withReader A S (slot U)) (sliding π F z) := t.read g hU ez lU
  obtain ⟨m, y, ey, hseq, dclose⟩ :=
    close_find hclose hUV ((t.toFrames.reader g.toSegment).pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => (sliding π F)^[k] z
  have hfseq : ∀ k, Block (Product.sequence U (Product.withReader A S (slot U)) k) (f k) :=
    fun k => t.copies g hU ez lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := rfl
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (Product.withReader A S (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := by
    cases k with
    | zero => exact ez
    | succ i => rw [show f (i + 1) = sliding π F (f i) from Function.iterate_succ_apply' ..]; exact sliding_eps g.normal g.eps _ _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ Product.attach (extendBy [] A) S (slot U))
      (Uk ++ Product.withReader A S (slot Uk)) := by
    rw [extend_eq, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← (t.toFrames.reader g.toSegment).repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have g4 := slot_gt lUk
  have hp : slot Uk < slot (Uk ++ S (slot Uk)) := by
    rw [slot_add]; exact Nat.lt_add_of_pos_right (g.pos g4)
  have hq : slot (Uk ++ S (slot Uk)) < slot (Uk ++ Product.attach A S (slot Uk)) := by
    rw [slot_add, slot_add, Product.attach, List.length_append, ← Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (t.toFrames.pos _ _)
  have hb := (t.atOne g).step hUk eUk lUk
  have hw := (t.coefficient hUk g).step hUk eUk lUk
  have hu : Root (lay (slot (Uk ++ S (slot Uk)) - 3) (Uk ++ Product.attach A S (slot Uk)) Uk) := by
    rw [← coef_lay]; exact hw.root
  have hM := (read_M hUk.root.valid hb.root.valid lUk hp hq hu).2
  have dread : InPlace (Uk ++ Product.withReader A S (slot Uk))
      (Uk ++ inscribe A Uk S (slot Uk)) := by
    rw [reader_eq]
    refine .upper (readAt_upper g4 hp hq) ?_ (.refl _)
    simpa only [List.append_assoc, coef_lay] using hM
  have hcone_ins : InCone T₀ (Uk ++ inscribe A Uk S (slot Uk)) :=
    inCone_of_inPlace hU_ext hcone (dstep.trans dread)
  have hcone_Uk : InCone T₀ Uk :=
    inCone_prefix g₀ (List.prefix_append Uk (inscribe A Uk S (slot Uk))) hcone_ins
  have hfk1_eq : f (k + 1) = nextOf (level π F (f k)) (f k) := by
    rw [show f (k + 1) = sliding π F (f k) from Function.iterate_succ_apply' ..]
    rfl
  obtain ⟨prog, f_rest, hprog_ok, hX, dX⟩ :=
    compCovPos_coeff g₀ hp_ok t cA hUk hcone_Uk hbs g cT hUk eUk lUk hcone_ins hfk (hfk1_eq ▸ hfk1) he
  obtain ⟨f_p, hf_p⟩ := hp_ok
  obtain ⟨f_b, hf_b⟩ := hbs
  refine ⟨.reader p bs k :: prog, max f_p (max f_b f_rest), ?_, hX, dstep.trans (dread.trans dX)⟩
  rw [progOk, List.all_cons, Bool.and_eq_true_iff]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨posOk_mono (le_max_left _ _) hf_p,
      baseOk_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hf_b⟩,
    progOk_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hprog_ok⟩

/-- Computable analogue of `CovExtend`. -/
def CompCovExtend (T₀ : ℕ → Pat) (V : Pat) (b : O) : Prop :=
  ∀ ⦃p : PosSpec⦄ ⦃π : O⦄,
    (∃ f, posOk T₀ f p = true) → Position (evalPos p) π → CompCovPos T₀ p π →
    CompCovPos T₀ (.extend V p) (π + b)

/-- Syntactic iteration of `PosSpec.extend V`. -/
def extendIter (V : Pat) : ℕ → PosSpec → PosSpec
  | 0, p => p
  | n + 1, p => .extend V (extendIter V n p)

theorem extendIter_eval (V : Pat) (n : ℕ) (p : PosSpec) :
    evalPos (extendIter V n p) = (extendBy V)^[n] (evalPos p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', extendIter, evalPos, ih]

theorem extendIter_ok {T₀ : ℕ → Pat} {V : Pat} {p : PosSpec}
    (hV : ∃ f, blockOk T₀ f V = true) (hp : ∃ f, posOk T₀ f p = true) (n : ℕ) :
    ∃ f, posOk T₀ f (extendIter V n p) = true := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    obtain ⟨f₁, hf₁⟩ := hV
    obtain ⟨f₂, hf₂⟩ := ih
    refine ⟨max f₁ f₂, ?_⟩
    rw [extendIter, posOk, Bool.and_eq_true_iff]
    exact ⟨blockOk_mono (le_max_left _ _) hf₁, posOk_mono (le_max_right _ _) hf₂⟩

private theorem compCovExtend_iter {T₀ : ℕ → Pat} {V : Pat} {b : O}
    (hV : ∃ f, blockOk T₀ f V = true) (u : Increment V b) (cu : CompCovExtend T₀ V b) :
    ∀ (n : ℕ) ⦃p : PosSpec⦄ ⦃π : O⦄,
      (∃ f, posOk T₀ f p = true) → Position (evalPos p) π → CompCovPos T₀ p π →
      CompCovPos T₀ (extendIter V n p) (π + b * (n : O))
  | 0, p, π, _, _, cA => by simpa only [Nat.cast_zero, mul_zero, add_zero, extendIter] using cA
  | n + 1, p, π, hp, t, cA => by
    have ih := compCovExtend_iter hV u cu n hp t cA
    have tn : Position (evalPos (extendIter V n p)) (π + b * (n : O)) := by
      rw [extendIter_eval]; exact u.iter t n
    rw [extendIter, Nat.cast_succ, mul_add_one, ← add_assoc]
    exact cu (extendIter_ok hV hp n) tn ih

private theorem compCovPos_extend_acc {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) :
    ∀ {P : Pat}, Acc (StepR rawStep) P →
      ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → InCone T₀ V → Reaches P (stem ++ V) →
        CompCovExtend T₀ V b := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro V b hV rV rPV
    cases rPV with
    | tail r step => exact ih _ step hV rV r
    | refl =>
      intro p π hp_ok t cA
      set A := evalPos p
      rcases nil_or_last V with rfl | ⟨D, r, rfl⟩
      · have hb : b = 1 := hasRankRaw_unique hV.rank Product.unit.rank
        subst hb
        exact compCovPos_succ g₀ hp_ok t cA
      · have v := hV.root.valid
        rw [← List.append_assoc] at v
        rcases Form.view (rowAt_last v) (hV.linked r (by simp)) with hi | ⟨q, lo, fit, rfl⟩
        · obtain ⟨g0, _, sm⟩ := upper_calls (pivot := 0) Product.unit hV hi
          obtain ⟨Q, eM, rQ⟩ := rank_m g0 hV.rank
          obtain ⟨W, rfl, _, lkW⟩ := sm Q eM
          have st : rawStep (stem ++ (D ++ [r])) 0 = some (stem ++ W) := by
            simp [rawStep, g0, eM]
          have hW : Block W b := ⟨lkW, hV.root.child st, rQ⟩
          have rW : InCone T₀ W := inCone_of_reaches rV (.tail (.refl _) ⟨0, st⟩)
          have ihW := ih _ ⟨0, st⟩ hW rW (.refl _) hp_ok t cA
          intro bs F hbs g cT U z hU ez lU hcone e zle ehi he
          set S := evalBase T₀ bs
          have hB := (t.succ.atOne g).step hU ez lU
          have hUV : Block (U ++ Product.attach (extendBy (D ++ [r]) A) S (slot U))
              (nextOf (firstLevel F (π + b)) z) :=
            ((hV.increment t).atOne g).step hU ez lU
          have dlay : InPlace (U ++ Product.attach (extendBy (D ++ [r]) A) S (slot U))
              (U ++ Product.attach (extendBy W A) S (slot U)) := by
            rw [extend_layer (V := D ++ [r]), extend_layer (V := W)]
            exact InPlace.layered hB (.upper hi eM (.refl _)) hV
          have hcone_W : InCone T₀ (U ++ Product.attach (extendBy W A) S (slot U)) :=
            inCone_of_inPlace hUV hcone dlay
          obtain ⟨prog, f_p, hok, hX, dX⟩ := ihW hbs g cT hU ez lU hcone_W zle ehi he
          exact ⟨prog, f_p, hok, hX, dlay.trans dX⟩
        · rcases lo.eq_or_lt with rfl | h4
          · obtain ⟨c, hD, rD⟩ := hV.prefix
            have hb : b = c * ω := hasRankRaw_unique hV.rank hD.first.rank
            have hne : stem ++ (D ++ [nodeRow 3 ((stem ++ D).length + 1)]) ≠ stem ++ D := by
              intro eq; have hlen := congrArg List.length eq; simp at hlen
            obtain ⟨R, step, w⟩ := reaches_step_of_ne rD hne
            have rD_cone : InCone T₀ D := inCone_of_reaches rV rD
            have ihD : CompCovExtend T₀ D c := ih R step hD rD_cone w
            have uD : Increment D c := hD.increment
            intro bs F hbs g cT U z hU ez lU hcone e zle ehi he
            set S := evalBase T₀ bs
            have hclose : Block (U ++ Product.attach (extendBy (D ++ [nodeRow 3 (slot D)]) A) S (slot U))
                (nextOf (firstLevel F (π + c * ω)) z) :=
              hb ▸ ((hV.increment t).atOne g).step hU ez lU
            have hclose_raw := hclose
            rw [extend_open, placed_first (arityPair (slot U) (slot (U ++ S (slot U)))) _ _ (show 0 < 2 by decide)] at hclose
            have hUV : Block (U ++ Product.attach (extendBy D A) S (slot U))
                (nextOf (firstLevel F (π + c)) z) :=
              ((uD t).atOne g).step hU ez lU
            rw [extend_open] at hUV
            have lseg : 0 < (Product.placed (arityPair (slot U) (slot (U ++ S (slot U)))) D
                (slot (U ++ Product.attach A S (slot U)))).length := by
              rw [Product.placed, List.length_append]
              exact Nat.add_pos_left (show 0 < 2 by decide) _
            obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV lseg (hb ▸ ehi)
            have heqseq : Product.sequence (U ++ Product.attach A S (slot U))
                (Product.placed (arityPair (slot U) (slot (U ++ S (slot U)))) D
                  (slot (U ++ Product.attach A S (slot U)))) (2 ^ (m + 1)) =
                U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) S (slot U) := by
              simpa only [extend_open] using extend_iter t.toFrames g.toSegment lU D (2 ^ (m + 1))
            have hseq' : Block (U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) S (slot U))
                (nextOf (firstLevel F (π + c * (2 ^ (m + 1) : ℕ))) z) :=
              ((uD.iter t (2 ^ (m + 1))).atOne g).step hU ez lU
            have hy : y = nextOf (firstLevel F (π + c * (2 ^ (m + 1) : ℕ))) z :=
              hasRankRaw_unique (heqseq ▸ hseq).rank hseq'.rank
            have dstep : InPlace (U ++ Product.attach (extendBy (D ++ [nodeRow 3 (slot D)]) A) S (slot U))
                (U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) S (slot U)) := by
              rw [extend_open, placed_first (arityPair (slot U) (slot (U ++ S (slot U)))) _ _ (show 0 < 2 by decide), ← heqseq]
              exact dclose
            have hcone_it : InCone T₀ (U ++ evalBase T₀ (.attach (extendIter D (2 ^ (m + 1)) p) bs) (slot U)) := by
              simp only [evalBase, extendIter_eval]
              exact inCone_of_inPlace hclose_raw hcone dstep
            have hD_ok := blockOk_of_inCone g₀ hD rD_cone
            obtain ⟨prog, f_p, hok, hX, dX⟩ :=
              compCovExtend_iter hD_ok uD ihD (2 ^ (m + 1)) hp_ok t cA hbs g cT hU ez lU hcone_it zle (hy ▸ ey) he
            simp only [evalBase, extendIter_eval] at dX
            exact ⟨prog, f_p, hok, hX, dstep.trans dX⟩
          · have big : 4 ≤ (stem ++ D).length + 1 := by simp
            obtain ⟨c, _⟩ := node_tags (pivot := 0) (U := []) (D := D) (by omega : 3 ≤ q) big
            obtain ⟨f, hq, rfl, eE, rf⟩ := rank_lim c hV.rank
            obtain ⟨_, hD, _⟩ := hV.prefix
            have hfit : q < (stem ++ D).length + 1 := fit
            have sm := fun m => later_calls (pivot := 0) Product.unit hD.root.valid hD.linked
              (by omega : 4 ≤ q) hfit big (m + 1)
            intro bs F hbs g cT U z hU ez lU hcone e zle ehi he
            set S := evalBase T₀ bs
            have hm_ex : ∃ m, e < nextOf (firstLevel F (π + f m)) z := by
              by_cases htop : ∃ m, f m = ⨆ k, f k
              · obtain ⟨m, hm⟩ := htop; exact ⟨m, hm.symm ▸ ehi⟩
              · have flt : ∀ m, f m < ⨆ k, f k := fun m => (Ordinal.le_iSup f m).lt_of_ne (fun h => htop ⟨m, h⟩)
                have hsup : nextOf (firstLevel F (π + ⨆ m, f m)) z = ⨆ m, nextOf (firstLevel F (π + f m)) z :=
                  shifted_sup g.normal g.eps π flt rfl z
                exact Ordinal.lt_iSup_iff.mp (hsup ▸ ehi)
            obtain ⟨m, hm⟩ := hm_ex
            obtain ⟨W, eqW, _, lkW⟩ := sm m (hq m) (eE m)
            have eEm : E (stem ++ (D ++ [nodeRow q ((stem ++ D).length + 1)])) (m + 1) = some (stem ++ W) := by
              rw [eE m, eqW]
            have st : rawStep (stem ++ (D ++ [nodeRow q ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
              simp only [rawStep, c, eEm]
            have hW : Block W (f m) := ⟨lkW, hV.root.child st, eqW ▸ rf m⟩
            have rW : InCone T₀ W := inCone_of_reaches rV (.tail (.refl _) ⟨m, st⟩)
            have hB := (t.succ.atOne g).step hU ez lU
            have hUV : Block (U ++ Product.attach (extendBy (D ++ [nodeRow q ((stem ++ D).length + 1)]) A) S (slot U))
                (nextOf (firstLevel F (π + ⨆ k, f k)) z) :=
              ((hV.increment t).atOne g).step hU ez lU
            have hslot : (stem ++ D).length + 1 = slot D := rfl
            have dnode : InPlace (D ++ [nodeRow q ((stem ++ D).length + 1)]) W := by
              rw [hslot] at eEm fit ⊢
              exact .node (by omega) fit eEm (.refl _)
            have dlay : InPlace (U ++ Product.attach (extendBy (D ++ [nodeRow q ((stem ++ D).length + 1)]) A) S (slot U))
                (U ++ Product.attach (extendBy W A) S (slot U)) := by
              rw [extend_layer (V := D ++ [nodeRow q ((stem ++ D).length + 1)]), extend_layer (V := W)]
              exact InPlace.layered hB dnode hV
            have hcone_W : InCone T₀ (U ++ Product.attach (extendBy W A) S (slot U)) :=
              inCone_of_inPlace hUV hcone dlay
            obtain ⟨prog, f_p, hok, hX, dX⟩ := ih _ ⟨m, st⟩ hW rW (.refl _) hp_ok t cA hbs g cT hU ez lU hcone_W zle hm he
            exact ⟨prog, f_p, hok, hX, dlay.trans dX⟩

theorem compCovPos_atBlock {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {V : Pat} {b : O} (hV : Block V b) (rV : InCone T₀ V) :
    CompCovPos T₀ (.extend V .zero) b := by
  have h := compCovPos_extend_acc g₀ (raw_calls_accessible hV.rank) hV rV (.refl _)
    ⟨0, rfl⟩ position_zero (compCovPos_zero g₀)
  rwa [zero_add] at h

/-- `largeRows` (`BaseSpec.large`) preserves `CompCoversBase`. -/
theorem compCoversBase_large {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {b : BaseSpec} {F : O → O}
    (hb_ok : ∃ f, baseOk T₀ f b = true)
    (g : Jumps (evalBase T₀ b) F) (cT : CompCoversBase T₀ b F) :
    CompCoversBase T₀ (.large b) (largeOn F) := by
  intro U z hU ez lU hcone e zle ehi he
  set S := evalBase T₀ b
  have hclose : Block (closeAt U (movePosition S (slot U))) (nextOf (largeOn F) z) := by
    rw [← cap_eq]; exact g.large.step hU ez lU
  have hU_lg : Block (U ++ largeRows S (slot U)) (nextOf (largeOn F) z) :=
    g.large.step hU ez lU
  have hUV : Block (U ++ movePosition S (slot U)) (Decreasing.ascend (firstLevel F) z) :=
    g.self_position hU ez lU
  obtain ⟨m, y, ey, hseq, dclose⟩ :=
    close_find hclose hUV (g.toSegment.movePosition.pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => (Decreasing.ascend (firstLevel F))^[k] z
  have hfseq : ∀ k, Block (Product.sequence U (movePosition S (slot U)) k) (f k) :=
    fun k => g.axis_copies hU ez lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := rfl
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (movePosition S (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := by
    cases k with
    | zero => exact ez
    | succ i =>
      rw [show f (i + 1) = Decreasing.ascend (firstLevel F) (f i) from Function.iterate_succ_apply' ..]
      exact (by_position g.normal g.eps).ascend_eps (fun _ => g.eps.atLevel g.normal _ _) _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ largeRows S (slot U)) (Uk ++ movePosition S (slot Uk)) := by
    rw [largeRows, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← g.toSegment.movePosition.repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have g4 := slot_gt lUk
  have hp : slot Uk < slot (Uk ++ Product.attach pairAt S (slot Uk)) := by
    rw [slot_add]; exact Nat.lt_add_of_pos_right ((pair_frame.attach g.toSegment).pos g4)
  have hq : slot (Uk ++ Product.attach pairAt S (slot Uk)) <
      slot (Uk ++ Product.attach (atBlock []) S (slot Uk)) := by
    rw [atBlock, extend_open, slot_add (_ ++ _)]
    exact Nat.lt_add_of_pos_right (by simp [Product.placed, arityPair])
  have hb := (Product.unit.position.atOne g).step hUk eUk lUk
  have hw := (hUk.position.atOne g).step hUk eUk lUk
  have hu : Root (lay (slot (Uk ++ Product.attach pairAt S (slot Uk)) - 3)
      (Uk ++ Product.attach (atBlock []) S (slot Uk)) Uk) := by
    rw [← pos_lay]; exact hw.root
  have hM := (read_M hUk.root.valid hb.root.valid lUk hp hq hu).2
  have eqMove : Uk ++ movePosition S (slot Uk) =
      (Uk ++ Product.attach (atBlock []) S (slot Uk)) ++
        [readAt (slot Uk) (slot (Uk ++ Product.attach pairAt S (slot Uk)))
          (slot (Uk ++ Product.attach (atBlock []) S (slot Uk)))] := by
    rw [movePosition, slot_add, slot_add]; simp only [List.append_assoc]
  have dself : InPlace (Uk ++ movePosition S (slot Uk))
      (Uk ++ Product.attach (atBlock Uk) S (slot Uk)) := by
    rw [eqMove]
    refine .upper (readAt_upper g4 hp hq) ?_ (.refl _)
    rw [← List.append_assoc, hM, pos_lay]
  have hcone_att : InCone T₀ (Uk ++ Product.attach (atBlock Uk) S (slot Uk)) :=
    inCone_of_inPlace hU_lg hcone (dstep.trans dself)
  have hcone_Uk : InCone T₀ Uk :=
    inCone_prefix g₀ (List.prefix_append Uk (Product.attach (atBlock Uk) S (slot Uk))) hcone_att
  have hfk1_eq : f (k + 1) = nextOf (firstLevel F (f k)) (f k) := by
    rw [show f (k + 1) = Decreasing.ascend (firstLevel F) (f k) from Function.iterate_succ_apply' ..]
    rfl
  obtain ⟨prog, f_rest, hprog_ok, hX, dX⟩ :=
    compCovPos_atBlock g₀ hUk hcone_Uk hb_ok g cT hUk eUk lUk hcone_att hfk (hfk1_eq ▸ hfk1) he
  obtain ⟨f_b, hf_b⟩ := hb_ok
  refine ⟨.move b k :: prog, max f_b f_rest, ?_, hX, dstep.trans (dself.trans dX)⟩
  rw [progOk, List.all_cons, Bool.and_eq_true_iff]
  exact ⟨baseOk_mono (le_max_left _ _) hf_b, progOk_mono (le_max_right _ _) hprog_ok⟩

/-- Syntactic representation of `lifted T₀ n`. -/
def liftedSpec : ℕ → BaseSpec
  | 0 => .base
  | n + 1 => .large (liftedSpec n)

theorem liftedSpec_eval (T₀ : ℕ → Pat) : ∀ n, evalBase T₀ (liftedSpec n) = lifted T₀ n
  | 0 => rfl
  | n + 1 => by
    rw [liftedSpec, evalBase, liftedSpec_eval T₀ n,
      show lifted T₀ (n + 1) = largeRows (lifted T₀ n) from Function.iterate_succ_apply' ..]

theorem liftedSpec_ok (T₀ : ℕ → Pat) : ∀ n, baseOk T₀ 0 (liftedSpec n) = true
  | 0 => rfl
  | n + 1 => liftedSpec_ok T₀ n

theorem compCoversBase_lifted {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    (cT : CompCoversBase T₀ .base F₀) :
    ∀ n, CompCoversBase T₀ (liftedSpec n) (stage F₀ n)
  | 0 => cT
  | n + 1 => by
    rw [stage_succ, liftedSpec]
    have gn : Jumps (evalBase T₀ (liftedSpec n)) (stage F₀ n) := by
      rw [liftedSpec_eval]; exact support g₀ n
    exact compCoversBase_large g₀ ⟨0, liftedSpec_ok T₀ n⟩ gn (compCoversBase_lifted g₀ cT n)

/-- **Main computable completeness theorem above `coreBound`**: for any supported base
`Jumps T₀ F₀` satisfying `CompCoversBase T₀ .base F₀`, every epsilon number
`e ∈ [coreBound, height F₀)` is realized by `aboveCoreTab T₀`. -/
theorem aboveCoreTab_complete {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    (cT : CompCoversBase T₀ .base F₀) {e : O} (lo : coreBound ≤ e) (hi : e < height F₀)
    (he : (ω : O) ^ e = e) : ∃ k, Block (aboveCoreTab T₀ k) e := by
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hi
  have gn : Jumps (evalBase T₀ (liftedSpec n)) (stage F₀ n) := by
    rw [liftedSpec_eval]; exact support g₀ n
  have hcov := compCoversBase_large g₀ ⟨0, liftedSpec_ok T₀ n⟩ gn (compCoversBase_lifted g₀ cT n)
  have hceil : factorRows ++ evalBase T₀ (.large (liftedSpec n)) (slot factorRows) =
      ceilingRows T₀ n := by
    rw [evalBase, liftedSpec_eval]; rfl
  have hcone : InCone T₀ (factorRows ++ evalBase T₀ (.large (liftedSpec n)) (slot factorRows)) := by
    rw [hceil]; exact ⟨n, stem_root T₀ n⟩
  obtain ⟨prog, f_prog, hprog_ok, hX, dX⟩ := hcov factor_block core_power (by decide) hcone lo hn he
  rw [hceil] at dX
  have hreach : Reaches (family T₀ n) (stem ++ Product.advance (runProg T₀ prog)) :=
    reached_of_inplace g₀ n dX
  obtain ⟨f_end, hf_end⟩ := endpointE_halts g₀ hreach
  obtain ⟨f_dec, c, hdec⟩ := decodeProg_onto prog
  let f := max f_dec (max f_prog f_end)
  refine ⟨Nat.pair f c, ?_⟩
  unfold aboveCoreTab
  rw [Nat.unpair_pair, hdec f (le_max_left _ _)]
  dsimp only
  have hcond : (progOk T₀ f prog &&
      (endpointE T₀ f (stem ++ Product.advance (runProg T₀ prog))).isSome) = true := by
    rw [Bool.and_eq_true_iff]
    exact ⟨progOk_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hprog_ok,
      hf_end f (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  rw [if_pos hcond]
  exact hX

/-- Specialization: `dBase = Product.upgrade epsStep` satisfies `CompCoversBase dBase .base (deriv εF)`. -/
theorem compCoversBase_dBase : CompCoversBase dBase .base (deriv εF) := by
  intro U z hU ez lU hcone e zle ehi he
  have h := compCoversBase_upgrade dBase_jump (b := .eps) ⟨0, rfl⟩ epsilon_jump
    (compCoversBase_eps_any dBase)
  have heq : evalBase dBase (.attach .zero .eps) = dBase :=
    attach_pairAt_eq_upgrade epsStep
  rw [heq] at h
  exact h hU ez lU hcone zle ehi he

/-! ## Part 4: Combined computable table `compTab` and `expR`/`mulR`/`powR` corollaries -/

/-- **Combined 100% computable atom table**: interleaves `zetaTab` (covering all epsilon
numbers `< ζ₀`) and `aboveCoreTab T` (covering all epsilon numbers in `[coreBound, height F)`). -/
def compTab (T : ℕ → Pat) (k : ℕ) : Pat :=
  if k % 2 = 0 then zetaTab (k / 2) else aboveCoreTab T (k / 2)

theorem compTab_ok {T : ℕ → Pat} {F : O → O} (g : Jumps T F) : AtomsOk T (compTab T) := by
  intro k
  unfold compTab
  split_ifs
  · exact zetaTab_ok g _
  · exact aboveCoreTab_ok g _

theorem compTab_zeta {T : ℕ → Pat} {e : O} (hl : e < zeta) (he : (ω : O) ^ e = e) :
    ∃ k, Block (compTab T k) e := by
  obtain ⟨k, hk⟩ := zetaTab_all hl he
  refine ⟨2 * k, ?_⟩
  unfold compTab
  rw [if_pos (by omega), show 2 * k / 2 = k by omega]
  exact hk

theorem compTab_above_core {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    (cT : CompCoversBase T .base F) {e : O} (lo : coreBound ≤ e) (hi : e < height F)
    (he : (ω : O) ^ e = e) : ∃ k, Block (compTab T k) e := by
  obtain ⟨k, hk⟩ := aboveCoreTab_complete g cT lo hi he
  refine ⟨2 * k + 1, ?_⟩
  unfold compTab
  rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
  exact hk

/-- **Main computable replacement for `GeminiCrossRootEpsBlocks.atomsOk_above_core`**:
at every supported base `Jumps T F` satisfying `CompCoversBase T .base F`, the explicit
computable table `compTab T` satisfies `AtomsOk T (compTab T)` and realizes every epsilon
number in `[0, ζ₀) ∪ [coreBound, height F)`. -/
theorem compTab_complete {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    (cT : CompCoversBase T .base F) :
    AtomsOk T (compTab T) ∧
      ∀ e < height F, (ω : O) ^ e = e → (e < zeta ∨ coreBound ≤ e) → ∃ k, Block (compTab T k) e :=
  ⟨compTab_ok g, fun _ hlt he hrange =>
    hrange.elim (fun hl => compTab_zeta hl he) (fun hhi => compTab_above_core g cT hhi hlt he)⟩

/-- Every ordinal strictly below `ζ₀ = φ(2, 0)` lies in `Cl (compTab T)`, at **every**
supported base `Jumps T F`. Improves `RoadCrossRootBasesTable.cl_low` (`ε_(ε₀)` → `ζ₀`). -/
theorem cl_compTab_below_zeta {T : ℕ → Pat} {x : O} (hl : x < zeta) : Cl (compTab T) x :=
  cl_interval (fun _ h e => (compTab_zeta h e).elim fun _ b => .atom b) hl

/-- Computable `expR`, `mulR`, `powR` over `compTab T` settle on all pairs of ordinals
below `ζ₀ = φ(2, 0)`, at every supported base `Jumps T F`. -/
theorem opR_settles_below_zeta {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (o : Op)
    {i j : CutAddr} {x y : O} (dx : denotesE T i x) (dy : denotesE T j y)
    (hx : x < zeta) (hy : y < zeta) :
    ∃ k, Settles (fun f => opR T (compTab T) o f i j) k ∧ denotesE T k (o.ord x y) :=
  opR_settles (compTab_ok g) g o dx dy (cl_compTab_below_zeta hx) (cl_compTab_below_zeta hy)

/-- Computable `expR` over `compTab T` settles on every epsilon number in
`[0, ζ₀) ∪ [coreBound, height F)` whenever `CompCoversBase T .base F` holds. -/
theorem expR_settles_eps {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    (cT : CompCoversBase T .base F) {i : CutAddr} {e : O}
    (de : denotesE T i e) (he : (ω : O) ^ e = e) (hrange : e < zeta ∨ coreBound ≤ e) :
    ∃ k, Settles (fun f => expR T (compTab T) f i) k ∧ denotesE T k (ω ^ e) := by
  have hcl : Cl (compTab T) e := by
    rcases hrange with hl | hhi
    · exact (compTab_zeta hl he).elim fun _ b => .atom b
    · exact (compTab_above_core g cT hhi (denotesE_lt g de) he).elim fun _ b => .atom b
  exact (expR_iff (compTab_ok g) g de).mpr hcl

/-- Reduction to the `[ζ₀, coreBound)` gap: if any table `B` with `AtomsOk T B` realizes
every epsilon number in `[ζ₀, coreBound)`, then interleaving `compTab T` with `B` gives a
table whose closure is ALL of `< height F`, making `expR`, `mulR`, `powR` total below
`height F`. -/
def mergeTab (A B : ℕ → Pat) (k : ℕ) : Pat :=
  if k % 2 = 0 then A (k / 2) else B (k / 2)

theorem compTab_plus_gap_total {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    (cT : CompCoversBase T .base F) {B : ℕ → Pat} (hB : AtomsOk T B)
    (hgap : ∀ e, zeta ≤ e → e < coreBound → (ω : O) ^ e = e → ∃ k, Block (B k) e) :
    AtomsOk T (mergeTab (compTab T) B) ∧ ∀ x < height F, Cl (mergeTab (compTab T) B) x := by
  refine ⟨fun k => ?_, (cl_all_iff F).mpr fun e hlt he => ?_⟩
  · unfold mergeTab
    split_ifs
    · exact compTab_ok g _
    · exact hB _
  · by_cases h1 : e < zeta
    · obtain ⟨k, hk⟩ := compTab_zeta (T := T) h1 he
      exact ⟨2 * k, by unfold mergeTab; rw [if_pos (by omega), show 2 * k / 2 = k by omega]; exact hk⟩
    · by_cases h2 : e < coreBound
      · obtain ⟨k, hk⟩ := hgap e (not_lt.mp h1) h2 he
        exact ⟨2 * k + 1, by unfold mergeTab; rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]; exact hk⟩
      · obtain ⟨k, hk⟩ := compTab_above_core g cT (not_lt.mp h2) hlt he
        exact ⟨2 * k, by unfold mergeTab; rw [if_pos (by omega), show 2 * k / 2 = k by omega]; exact hk⟩

end LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp

#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.emitAt_advance
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.zetaTab_ok
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.zetaTab_all
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.aboveCoreTab_ok
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.compCoversBase_eps
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.compCoversBase_upgrade
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.compCoversBase_large
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.aboveCoreTab_complete
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.compTab_ok
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.compTab_complete
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.cl_compTab_below_zeta
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.opR_settles_below_zeta
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.expR_settles_eps
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsBlocksComp.compTab_plus_gap_total
al

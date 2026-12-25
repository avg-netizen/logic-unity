import LogicUnity.CrossRepo.RoadCrossRootEpsZetaNames
import LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen

/-!
# CROSS-ROOT: general Veblen index rule, level descent, and a computable table below `φ(ω, 0)`

Resolves the finite-Veblen general rule (index rule + level `k` to `k + 1` step) of Row 25 / Row 13
of `BLOCKED-OPUS56.md`, and extends `RoadCrossRootEpsZetaNames` from `ζ_ω = φ(2, ω)` to
`φ(ω, 0) = ⨆ k, φ(k + 1, 0)`.

* `phiOmegaTape_place`, `zeroBase_place`, `close_atom_place`: upgrades `GeminiCrossRootFreeBaseVeblen`'s
  cone reachability to `InPlace factorRows`.
* `emitK`, `QFits.closeK`, `emitK_spec`: the general level-`k` index rule — for any block `U` of
  rank `φ(k + 1, a)` with `U ++ segK k U (slot U)` in place below `factorRows` and any digits for
  `y < φ(k + 1, a)`, `emitK k U (weightDigits ds)` has rank `φ(k + 1, a + y)` and its level-`k`
  closure `closeAt _ (feed k _)` is in place below `factorRows` (at `k = 0`, this is `Product.advance`).
* `phiOmTab`, `phiOmTab_spec`: a single computable table of blocks with `AtomsOk epsStep phiOmTab`
  covering every epsilon number below `φ(ω, 0)` via uniform descent from level `k` to level `0`.
* `tabPhiOm_spec`, `op_below_phiOm`, `named_tabPhiOm`, `names_tabPhiOm`, `namesC_of_phiOm_gap`:
  joins `phiOmTab` with `tabW` and narrows the `NamesC` gap from `[ζ_ω, C)` to `[φ(ω, 0), C)`.
-/

set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace LogicUnity.CrossRepo.GeminiCrossRootEpsLevel

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (NamedC WideN BlkA)
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Part 1: `InPlace factorRows` for `phiOmegaTape`, `zeroBase`, and level-`k` spines -/

private theorem phiOmegaTape_cwalk :
    cwalk (stem ++ factorRows) [.cut 7, .call 0, .cut 7, .call 0] =
      some (stem ++ GeminiCrossRootFreeBaseVeblen.phiOmegaTape) := by decide

theorem phiOmegaTape_place : InPlace factorRows GeminiCrossRootFreeBaseVeblen.phiOmegaTape :=
  inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _)
    GeminiCrossRootFreeBaseVeblen.phiOmegaTape_rank.linked
    (cwalk_reach factor_block.root phiOmegaTape_cwalk)

theorem zeroBase_place (k : ℕ) : InPlace factorRows (GeminiCrossRootFreeBaseVeblen.zeroBase k) := by
  have hk : k ≤ 2 ^ (k + 1) - 1 := by
    have h := Nat.lt_two_pow_self (n := k + 1)
    omega
  have heq : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by
    have h := Nat.one_le_two_pow (n := k + 1)
    omega
  have hpre : GeminiCrossRootFreeBaseVeblen.zeroBase k <+:
      Product.sequence [nodeRow 3 4, stub 5] [back 5 6] (2 ^ (k + 1)) := by
    rw [heq, GeminiCrossRootFreeBaseVeblen.seq_phiOmega_eq]
    exact GeminiCrossRootFreeBaseVeblen.zeroBase_mono hk
  have hp : InPlace factorRows (closeAt [nodeRow 3 4, stub 5] [back 5 6]) :=
    GeminiCrossRootFreeBaseVeblen.phiOmegaTape_eq_close ▸ phiOmegaTape_place
  exact hp.trans (inplace_close (GeminiCrossRootFreeBaseVeblen.zeroBase_rank 0)
    (by decide) (by decide) k (.pre hpre (.refl _)))

theorem close_atom_place (k : ℕ) :
    InPlace factorRows (closeAt atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5)) := by
  have hslot : slot (atomRows ++ GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) = 5 + (k + 1) + 1 := by
    rw [slot_add, GeminiCrossRootFreeBaseVeblen.feed_len]
    simp [atomRows, slot_eq]
    omega
  have hlayer : layer (slot atomRows - 3)
      (atomRows ++ GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) atomRows =
      closeAt atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) := by
    change layer (slot atomRows - 3)
      (atomRows ++ GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot atomRows)) atomRows =
      closeAt atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot atomRows))
    rw [← GeminiCrossRootFreeBaseVeblen.shift_eqK (k + 1) atomRows atomRows]
    exact GeminiCrossRootFreeBaseVeblen.segK_atom (k + 1) atomRows (by decide)
  have hd : InPlace (GeminiCrossRootFreeBaseVeblen.zeroBase (k + 1))
      (closeAt atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5)) := by
    rw [GeminiCrossRootFreeBaseVeblen.zeroBase_succ]
    change InPlace ((atomRows ++ GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) ++
      [back (slot atomRows) (5 + (k + 1) + 1)]) _
    rw [← hslot, ← hlayer]
    exact inplace_back GeminiCrossRootFreeBaseVeblen.atomRows_block
      (GeminiCrossRootFreeBaseVeblen.zeroBase_rank k) (by decide)
      (GeminiCrossRootFreeBaseVeblen.feed_pos (k + 1) 5) (.refl _)
  exact (zeroBase_place (k + 1)).trans hd

theorem seq_atom_seg_place (k j : ℕ) :
    let W := Product.sequence atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) (j + 1)
    InPlace factorRows (W ++ GeminiCrossRootFreeBaseVeblen.segK k W (slot W)) := by
  dsimp only
  set W := Product.sequence atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) (j + 1)
  have hW : Block W (GeminiCrossRootFreeBaseVeblen.fVeb k (GeminiCrossRootFreeBaseVeblen.stairK k 0 j)) :=
    GeminiCrossRootFreeBaseVeblen.seq_atom_rank k j
  have lW : 0 < W.length := by
    simp only [W, Product.sequence, List.length_append, atomRows, List.length_singleton]; omega
  have hstep : W ++ GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot W) =
      Product.sequence atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) (j + 2) :=
    ((GeminiCrossRootFreeBaseVeblen.feed_segment (k + 1)).repeat_step (U := atomRows) (by decide) (j + 1)).symm
  have hW1 : InPlace factorRows (W ++ GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot W)) := by
    rw [hstep]
    refine (close_atom_place k).trans
      (inplace_close (GeminiCrossRootFreeBaseVeblen.zeroBase_rank k)
        (GeminiCrossRootFreeBaseVeblen.feed_pos (k + 1) 5) (by decide) (j + 1) ?_)
    exact .pre (sequence_mono (Nat.lt_two_pow_self (n := j + 2)).le) (.refl _)
  exact hW1.trans (GeminiCrossRootFreeBaseVeblen.inplace_feed_succ k hW lW)

theorem seq_feed_seg_place (k : ℕ) {U : Pat} {a : O}
    (hU : Block U (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) a)) (lU : 0 < U.length)
    (hp : InPlace factorRows (closeAt U (GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot U)))) (j : ℕ) :
    let W := Product.sequence U (GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot U)) j
    InPlace factorRows (W ++ GeminiCrossRootFreeBaseVeblen.segK k W (slot W)) := by
  dsimp only
  set W := Product.sequence U (GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot U)) j
  have hW : Block W (GeminiCrossRootFreeBaseVeblen.fVeb k
      (GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) a) j)) :=
    GeminiCrossRootFreeBaseVeblen.seq_feed_rank k hU lU j
  have lW : 0 < W.length := by
    simp only [W, Product.sequence, List.length_append]; omega
  have hstep : W ++ GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot W) =
      Product.sequence U (GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot U)) (j + 1) :=
    ((GeminiCrossRootFreeBaseVeblen.feed_segment (k + 1)).repeat_step lU j).symm
  have hW1 : InPlace factorRows (W ++ GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot W)) := by
    rw [hstep]
    have h1 := GeminiCrossRootFreeBaseVeblen.feed_rank (k + 1) hU lU
    refine hp.trans (inplace_close h1 (GeminiCrossRootFreeBaseVeblen.feed_pos (k + 1) (slot U)) lU j ?_)
    exact .pre (sequence_mono (Nat.lt_two_pow_self (n := j + 1)).le) (.refl _)
  exact hW1.trans (GeminiCrossRootFreeBaseVeblen.inplace_feed_succ k hW lW)

/-! ## Part 2: General level-`k` index rule (`emitK`, `QFits.closeK`, `emitK_spec`) -/

/-- Level-`k` digit emission: iterates `segK k` over weighted digits. -/
def emitK (k : ℕ) : Pat → Digits → Pat
  | U, [] => U
  | U, (X, m) :: ds => emitK k (Product.sequence U (GeminiCrossRootFreeBaseVeblen.segK k X (slot U)) m) ds

theorem closeAt_feed_zero (U : Pat) :
    closeAt U (GeminiCrossRootFreeBaseVeblen.feed 0 (slot U)) = Product.advance U := by
  rw [RoadCrossRoot.Compose.advance_step]
  simp [closeAt, GeminiCrossRootFreeBaseVeblen.feed, epsStep, slot_add, List.append_assoc]

theorem QFits.closeK (k : ℕ) {B : Pat} {ds : Digits} {x : O} (f : QFits B ds x)
    {U : Pat} {a b : O} (h : Block U (GeminiCrossRootFreeBaseVeblen.fVeb k a)) (l : 0 < U.length)
    (r : Block B b) (lb : 0 < B.length) :
    Block (emitK k U ds) (GeminiCrossRootFreeBaseVeblen.fVeb k (a + x)) ∧
      0 < (emitK k U ds).length ∧
      InPlace (U ++ GeminiCrossRootFreeBaseVeblen.segK k B (slot U))
        (closeAt (emitK k U ds) (GeminiCrossRootFreeBaseVeblen.feed k (slot (emitK k U ds)))) := by
  induction f generalizing U a b with
  | nil B =>
    rw [emitK, add_zero]
    refine ⟨h, l, .pre ?_ (.refl _)⟩
    rw [← GeminiCrossRootFreeBaseVeblen.segK_atom k U l]
    exact (List.prefix_append_right_inj _).mpr
      (GeminiCrossRootFreeBaseVeblen.segK_mono k (slot U) (block_fronted r lb))
  | @cons B X x y m ds xp v d f ih =>
    obtain ⟨p, ml, z⟩ := GeminiCrossRootFreeBaseVeblen.digitK k h l r xp v d m
    have lx : 0 < X.length := by
      by_contra! h0
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
      have hr := hasRankRaw_unique v.rank unit.rank
      have hge : (ω : O) ≤ ω * x := Ordinal.le_mul_left ω xp
      exact one_lt_omega0.not_ge (hr ▸ hge)
    obtain ⟨u, lu, w⟩ := ih p ml v lx
    rw [emitK, ← add_assoc]
    exact ⟨u, lu, z.trans w⟩

/-- **The general level-`k` index rule.** Over any block `U` of rank `fVeb k a` whose absorbed
level-`k` segment `U ++ segK k U (slot U)` is in place below `factorRows`, weighted digits for
any `y < fVeb k a` give a block `U' = emitK k U (weightDigits ds)` of rank `fVeb k (a + y)` whose
level-`k` closure `closeAt U' (feed k (slot U'))` is in place below `factorRows`.
For `k = 0`, `closeAt U' (feed 0 (slot U')) = Product.advance U'`. -/
theorem emitK_spec (k : ℕ) {R U : Pat} {r a : O}
    (hR : Block R r) (fr : InPlace R factorRows)
    (hU : Block U (GeminiCrossRootFreeBaseVeblen.fVeb k a)) (lU : 0 < U.length)
    (hUp : InPlace factorRows (U ++ GeminiCrossRootFreeBaseVeblen.segK k U (slot U)))
    {ds : Digits} {y : O} (d : Fits R ds y) (pos : NonemptyDigits ds)
    (yl : y < GeminiCrossRootFreeBaseVeblen.fVeb k a) :
    Block (emitK k U (weightDigits ds)) (GeminiCrossRootFreeBaseVeblen.fVeb k (a + y)) ∧
      0 < (emitK k U (weightDigits ds)).length ∧
      InPlace factorRows (closeAt (emitK k U (weightDigits ds))
        (GeminiCrossRootFreeBaseVeblen.feed k (slot (emitK k U (weightDigits ds))))) := by
  have hU_place : InPlace factorRows U := hUp.trans (.pre (List.prefix_append ..) (.refl _))
  have yl' : (ω : O) * y < GeminiCrossRootFreeBaseVeblen.fVeb k a := by
    obtain ⟨b, hb⟩ := GeminiCrossRootFreeBaseVeblen.fVeb_is_eps k a
    rw [hb] at yl ⊢
    have m := isPrincipal_mul_omega0_opow_opow (ε_ b)
    rw [omega0_opow_epsilon, omega0_opow_epsilon] at m
    exact m (omega0_lt_epsilon _) yl
  have qf := weightFits hR fr d (.refl _) pos hU (fr.trans hU_place) yl'
  obtain ⟨hb, hl, hp⟩ := QFits.closeK k qf hU lU hU lU
  exact ⟨hb, hl, hUp.trans hp⟩

/-! ## Part 3: Uniform descent and the computable table `phiOmTab` below `φ(ω, 0)` -/

/-- One checked level-`k` index step: compares `i` against `W`, extracts digits, and emits `emitK k`. -/
def stepEmit (k : ℕ) (W : Pat) (f : ℕ) (i : CutAddr) : Option Pat :=
  if (cwalk (RoadCrossRoot.family epsStep i.1) i.2).isSome = true then
    match endpointE epsStep f (stem ++ W), digitsOf epsStep (i.1 + 1) f i with
    | some m, some r => if ltE epsStep i m = true then some (emitK k W (weightDigits r.1)) else none
    | _, _ => none
  else none

/-- Uniform descent from level `rest.length` down to level `0`. -/
def descend : List ℕ → Pat → Pat
  | [], U => U
  | x :: rest, U =>
    let k := rest.length
    let j := x.unpair.1
    let f := x.unpair.2.unpair.1
    let i := EpsLow.nameN x.unpair.2.unpair.2
    let W := Product.sequence U (GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot U)) j
    match stepEmit k W f i with
    | some U' => descend rest U'
    | none => rootZero

/-- **The computable table for all epsilon numbers below `φ(ω, 0)`.** -/
def phiOmTab (n : ℕ) : Pat :=
  match lstN n with
  | [] => rootZero
  | x₀ :: rest =>
    let k := rest.length
    let j₀ := x₀.unpair.1
    let f₀ := x₀.unpair.2.unpair.1
    let i₀ := EpsLow.nameN x₀.unpair.2.unpair.2
    let W₀ := Product.sequence atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) (j₀ + 1)
    match stepEmit k W₀ f₀ i₀ with
    | some U₀ => descend rest U₀
    | none => rootZero

private theorem ceil_factor (n : ℕ) : InPlace (ceilingRows epsStep n) factorRows :=
  .pre (List.prefix_append ..) (.refl _)

theorem stepEmit_sound {k f : ℕ} {W U' : Pat} {c : O} {i : CutAddr}
    (hW : Block W (GeminiCrossRootFreeBaseVeblen.fVeb k c)) (lW : 0 < W.length)
    (hWp : InPlace factorRows (W ++ GeminiCrossRootFreeBaseVeblen.segK k W (slot W)))
    (hs : stepEmit k W f i = some U') :
    ∃ y < GeminiCrossRootFreeBaseVeblen.fVeb k c,
      Block U' (GeminiCrossRootFreeBaseVeblen.fVeb k (c + y)) ∧ 0 < U'.length ∧
      InPlace factorRows (closeAt U' (GeminiCrossRootFreeBaseVeblen.feed k (slot U'))) := by
  unfold stepEmit at hs
  split_ifs at hs with hcw
  · obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hcw
    have rQ := (rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 hQ)
    obtain ⟨y, hy⟩ := rQ.ranked
    have hd : denotesE epsStep i y := ⟨Q, hQ, hy⟩
    cases hm : endpointE epsStep f (stem ++ W) with
    | none => simp [hm] at hs
    | some m =>
      rw [hm] at hs
      cases hdig : digitsOf epsStep (i.1 + 1) f i with
      | none => simp [hdig] at hs
      | some r =>
        rw [hdig] at hs
        dsimp only at hs
        split_ifs at hs with hlt
        obtain rfl := Option.some.inj hs
        have yl : y < GeminiCrossRootFreeBaseVeblen.fVeb k c :=
          (comparisonE epsilon_jump hd (endpointE_rank epsilon_jump hm hW.rank)).mp hlt
        have hf := digitsOf_sound epsilon_jump hd (below_root epsilon_jump hd (Nat.lt_succ_self _)) hdig
        obtain ⟨hb, hl, hp⟩ := emitK_spec k (ceiling_block (support epsilon_jump (i.1 + 1)))
          (ceil_factor _) hW lW hWp hf.fits hf.pos yl
        exact ⟨y, yl, hb, hl, hp⟩

theorem descend_ok : ∀ (rest : List ℕ) {U : Pat} {c : O},
    Block U (GeminiCrossRootFreeBaseVeblen.fVeb rest.length c) → 0 < U.length →
    InPlace factorRows (closeAt U (GeminiCrossRootFreeBaseVeblen.feed rest.length (slot U))) →
    ∃ a : O, Block (descend rest U) (ε_ a) ∧ InPlace factorRows (Product.advance (descend rest U))
  | [], U, c, hU, _, hp => by
    rw [descend]
    rw [List.length_nil, closeAt_feed_zero] at hp
    exact ⟨c, hU, hp⟩
  | x :: rest, U, c, hU, lU, hp => by
    rw [descend]
    set k := rest.length
    set j := x.unpair.1
    set f := x.unpair.2.unpair.1
    set i := EpsLow.nameN x.unpair.2.unpair.2
    set W := Product.sequence U (GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot U)) j
    have hW : Block W (GeminiCrossRootFreeBaseVeblen.fVeb k
        (GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) c) j)) :=
      GeminiCrossRootFreeBaseVeblen.seq_feed_rank k hU lU j
    have lW : 0 < W.length := by simp only [W, Product.sequence, List.length_append]; omega
    have hWp : InPlace factorRows (W ++ GeminiCrossRootFreeBaseVeblen.segK k W (slot W)) :=
      seq_feed_seg_place k hU lU hp j
    cases hs : stepEmit k W f i with
    | none =>
      refine ⟨0, rootZero_block, ?_⟩
      have h0 : InPlace factorRows (Product.advance (GeminiCrossRootFreeBaseVeblen.zeroBase 0)) := by
        have hp0 : InPlace factorRows (GeminiCrossRootFreeBaseVeblen.zeroBase 0 ++
            GeminiCrossRootFreeBaseVeblen.segK 0 (GeminiCrossRootFreeBaseVeblen.zeroBase 0)
              (slot (GeminiCrossRootFreeBaseVeblen.zeroBase 0))) := by
          have := seq_atom_seg_place 0 0
          simpa [Product.sequence, RawTransientClosure.copies_one, GeminiCrossRootFreeBaseVeblen.zeroBase] using this
        have hpre := QFits.closeK 0 (QFits.nil (GeminiCrossRootFreeBaseVeblen.zeroBase 0))
          (GeminiCrossRootFreeBaseVeblen.zeroBase_rank 0) (by decide)
          (GeminiCrossRootFreeBaseVeblen.zeroBase_rank 0) (by decide)
        rw [emitK, closeAt_feed_zero] at hpre
        exact hp0.trans hpre.2.2
      rwa [GeminiCrossRootFreeBaseVeblen.zeroBase_zero] at h0
    | some U' =>
      obtain ⟨_, _, hb, hl, hup⟩ := stepEmit_sound hW lW hWp hs
      exact descend_ok rest hb hl hup

/-- **Every entry of `phiOmTab` is allowed**, at every supported base. -/
theorem phiOmTab_ok {T : ℕ → Pat} {F : O → O} (g : Jumps T F) : AtomsOk T phiOmTab := by
  intro n
  unfold phiOmTab
  cases hl : lstN n with
  | nil => exact zero_atom g
  | cons x₀ rest =>
    dsimp only
    set k := rest.length
    set j₀ := x₀.unpair.1
    set f₀ := x₀.unpair.2.unpair.1
    set i₀ := EpsLow.nameN x₀.unpair.2.unpair.2
    set W₀ := Product.sequence atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) (j₀ + 1)
    have hW₀ : Block W₀ (GeminiCrossRootFreeBaseVeblen.fVeb k
        (GeminiCrossRootFreeBaseVeblen.stairK k 0 j₀)) :=
      GeminiCrossRootFreeBaseVeblen.seq_atom_rank k j₀
    have lW₀ : 0 < W₀.length := by
      simp only [W₀, Product.sequence, List.length_append, atomRows, List.length_singleton]; omega
    have hW₀p : InPlace factorRows (W₀ ++ GeminiCrossRootFreeBaseVeblen.segK k W₀ (slot W₀)) :=
      seq_atom_seg_place k j₀
    cases hs : stepEmit k W₀ f₀ i₀ with
    | none => exact zero_atom g
    | some U₀ =>
      obtain ⟨_, _, hb, hl0, hup⟩ := stepEmit_sound hW₀ lW₀ hW₀p hs
      obtain ⟨a, hba, hadv⟩ := descend_ok rest hb hl0 hup
      exact ⟨a, 0, hba, reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩

/-! ## Part 4: Completeness below `φ(ω, 0)` -/

theorem block_le_core {W : Pat} {x : O} (hW : Block W x) (hp : InPlace factorRows W) :
    x ≤ coreBound := by
  obtain ⟨y, l, r⟩ := reach_rank (hp.reaches factor_block) factor_block.rank
  exact (hasRankRaw_unique hW.rank r).trans_le l

theorem stepEmit_complete {k : ℕ} {W : Pat} {c y : O}
    (hW : Block W (GeminiCrossRootFreeBaseVeblen.fVeb k c)) (lW : 0 < W.length)
    (hWp : InPlace factorRows (W ++ GeminiCrossRootFreeBaseVeblen.segK k W (slot W)))
    (yl : y < GeminiCrossRootFreeBaseVeblen.fVeb k c) :
    ∃ (f : ℕ) (i : CutAddr) (U' : Pat),
      stepEmit k W f i = some U' ∧
      Block U' (GeminiCrossRootFreeBaseVeblen.fVeb k (c + y)) ∧ 0 < U'.length ∧
      InPlace factorRows (closeAt U' (GeminiCrossRootFreeBaseVeblen.feed k (slot U'))) := by
  have hW_place : InPlace factorRows W := hWp.trans (.pre (List.prefix_append ..) (.refl _))
  have hW_core : GeminiCrossRootFreeBaseVeblen.fVeb k c ≤ coreBound := block_le_core hW hW_place
  obtain ⟨i, di⟩ := (named_iff epsilon_jump).mpr ((yl.trans_le hW_core).trans core_height)
  obtain ⟨N, hN⟩ := endpointE_halts epsilon_jump (n := 0) (P := stem ++ W)
    (InPlace.reaches (.pre (List.prefix_append ..) hW_place) (ceiling_block (support epsilon_jump 0)))
  obtain ⟨M, r, hr⟩ := digitsOf_halts epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _))
  have hf := digitsOf_sound epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _)) (hr M le_rfl)
  obtain ⟨Q, hQ, _⟩ := id di
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hN _ (le_max_left N M))
  have hr' : digitsOf epsStep (i.1 + 1) (max N M) i = some r := hr _ (le_max_right N M)
  have lt := (comparisonE epsilon_jump di (endpointE_rank epsilon_jump hm hW.rank)).mpr yl
  obtain ⟨hb, hl, hp⟩ := emitK_spec k (ceiling_block (support epsilon_jump (i.1 + 1)))
    (ceil_factor _) hW lW hWp hf.fits hf.pos yl
  refine ⟨max N M, i, emitK k W (weightDigits r.1), ?_, hb, hl, hp⟩
  unfold stepEmit
  rw [if_pos (by rw [hQ]; rfl), hm, hr']
  dsimp only
  rw [if_pos lt]

private theorem split_stair_step (k : ℕ) {c z : O}
    (hlo : GeminiCrossRootFreeBaseVeblen.fVeb k c ≤ z)
    (hhi : z < GeminiCrossRootFreeBaseVeblen.fVeb k (c + GeminiCrossRootFreeBaseVeblen.fVeb k c))
    (ha : ∀ e, z = ε_ e → True) :
    (k = 0 → ∀ a, z = ε_ a → ∃ y < GeminiCrossRootFreeBaseVeblen.fVeb 0 c,
      GeminiCrossRootFreeBaseVeblen.fVeb 0 (c + y) = ε_ a) ∧
    (0 < k → ∃ y < GeminiCrossRootFreeBaseVeblen.fVeb k c,
      GeminiCrossRootFreeBaseVeblen.fVeb k (c + y) ≤ z ∧
      z < GeminiCrossRootFreeBaseVeblen.fVeb k (c + y + 1)) := by
  constructor
  · rintro rfl a rfl
    have hca : c ≤ a := (GeminiCrossRootFreeBaseVeblen.fVeb_normal 0).strictMono.le_iff_le.mp hlo
    have hac : a < c + ε_ c := (GeminiCrossRootFreeBaseVeblen.fVeb_normal 0).strictMono.lt_iff_lt.mp hhi
    refine ⟨a - c, (Ordinal.sub_lt_of_le hca).mpr hac, ?_⟩
    rw [Ordinal.add_sub_cancel_of_le hca]; rfl
  · intro _
    obtain ⟨y, hy1, hy_lo, hy_hi⟩ := GeminiCrossRootFreeBaseVeblen.veb_interval k hlo hhi
      (GeminiCrossRootFreeBaseVeblen.fVeb_isSuccLimit k c)
    have hylt : y < GeminiCrossRootFreeBaseVeblen.fVeb k c := (lt_add_one y).trans_le hy1
    rw [← add_assoc] at hy_hi
    exact ⟨y, hylt, hy_lo, hy_hi⟩

theorem descend_complete : ∀ (k : ℕ) {U : Pat} {d a : O},
    Block U (GeminiCrossRootFreeBaseVeblen.fVeb k d) → 0 < U.length →
    InPlace factorRows (closeAt U (GeminiCrossRootFreeBaseVeblen.feed k (slot U))) →
    (k = 0 → GeminiCrossRootFreeBaseVeblen.fVeb 0 d = ε_ a) →
    (0 < k → GeminiCrossRootFreeBaseVeblen.fVeb k d ≤ ε_ a ∧
      ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb k (d + 1)) →
    ∃ rest : List ℕ, rest.length = k ∧ Block (descend rest U) (ε_ a)
  | 0, U, d, a, hU, _, _, h0, _ => by
    refine ⟨[], rfl, ?_⟩
    rw [descend, ← h0 rfl]
    exact hU
  | k + 1, U, d, a, hU, lU, hp, _, hpos => by
    classical
    obtain ⟨hlo, hhi⟩ := hpos (Nat.succ_pos k)
    have hsup := GeminiCrossRootFreeBaseVeblen.iSup_fVeb_stairK_succ k d
    have hlt_sup : ε_ a < ⨆ j : ℕ, GeminiCrossRootFreeBaseVeblen.fVeb k
        (GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) d) j) := by
      rw [← hsup] at hhi
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hhi
      exact hm.trans_le (Ordinal.le_iSup _ (2 ^ (m + 1)))
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hlt_sup
    have hex : ∃ j : ℕ, ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb k
        (GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) d) j) := ⟨m, hm⟩
    set j0 := Nat.find hex
    have hj0_lt : ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb k
        (GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) d) j0) :=
      Nat.find_spec hex
    have hj0_pos : 0 < j0 := by
      by_contra h0
      have heq0 : j0 = 0 := by omega
      rw [heq0, GeminiCrossRootFreeBaseVeblen.stairK_zero, GeminiCrossRootFreeBaseVeblen.fVeb_fix] at hj0_lt
      exact absurd hlo (not_le.mpr hj0_lt)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0_pos)
    have hj_lo : GeminiCrossRootFreeBaseVeblen.fVeb k
        (GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) d) j) ≤ ε_ a :=
      not_lt.mp (Nat.find_min hex (m := j) (by omega))
    have hj_hi : ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb k
        (GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) d) j +
          GeminiCrossRootFreeBaseVeblen.fVeb k
            (GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) d) j)) := by
      rwa [hj, GeminiCrossRootFreeBaseVeblen.stairK_succ] at hj0_lt
    set c : O := GeminiCrossRootFreeBaseVeblen.stairK k (GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) d) j
    set W : Pat := Product.sequence U (GeminiCrossRootFreeBaseVeblen.feed (k + 1) (slot U)) j
    have hW : Block W (GeminiCrossRootFreeBaseVeblen.fVeb k c) :=
      GeminiCrossRootFreeBaseVeblen.seq_feed_rank k hU lU j
    have lW : 0 < W.length := by simp only [W, Product.sequence, List.length_append]; omega
    have hWp : InPlace factorRows (W ++ GeminiCrossRootFreeBaseVeblen.segK k W (slot W)) :=
      seq_feed_seg_place k hU lU hp j
    have hsplit := split_stair_step k hj_lo hj_hi (fun _ _ => trivial)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨y, yl, hy_eq⟩ := hsplit.1 rfl a rfl
      obtain ⟨f, i, U', hs, hU', lU', hU'p⟩ := stepEmit_complete hW lW hWp yl
      refine ⟨[Nat.pair j (Nat.pair f (Encodable.encode i))], rfl, ?_⟩
      have e' : EpsLow.nameN (Encodable.encode i) = i := by rw [EpsLow.nameN, Encodable.encodek]; rfl
      rw [descend]
      dsimp only [W] at hs
      simp only [List.length_nil, Nat.unpair_pair, e', hs, descend]
      rwa [hy_eq] at hU'
    · obtain ⟨y, yl, hy_lo, hy_hi⟩ := hsplit.2 hkpos
      obtain ⟨f, i, U', hs, hU', lU', hU'p⟩ := stepEmit_complete hW lW hWp yl
      obtain ⟨rest, hlen, hdesc⟩ := descend_complete k hU' lU' hU'p
        (fun h0 => absurd h0 (Nat.ne_of_gt hkpos)) (fun _ => ⟨hy_lo, hy_hi⟩)
      refine ⟨Nat.pair j (Nat.pair f (Encodable.encode i)) :: rest, by simp [hlen], ?_⟩
      have e' : EpsLow.nameN (Encodable.encode i) = i := by rw [EpsLow.nameN, Encodable.encodek]; rfl
      rw [descend]
      dsimp only [W] at hs
      simp only [hlen, Nat.unpair_pair, e', hs]
      exact hdesc

/-- **Every epsilon number below `φ(ω, 0)` is the rank of an entry of `phiOmTab`.** -/
theorem phiOmTab_all {a : O} (hi : ε_ a < GeminiCrossRootFreeBaseVeblen.phiOmega) :
    ∃ n : ℕ, Block (phiOmTab n) (ε_ a) := by
  classical
  have hge0 : GeminiCrossRootFreeBaseVeblen.fVeb 0 0 ≤ ε_ a :=
    (GeminiCrossRootFreeBaseVeblen.fVeb_normal 0).monotone zero_le
  obtain ⟨m0, hm0⟩ := Ordinal.lt_iSup_iff.mp hi
  have hexm : ∃ m : ℕ, ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb m 0 := ⟨m0, hm0⟩
  set m := Nat.find hexm
  have hm_lt : ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb m 0 := Nat.find_spec hexm
  have hm_pos : 0 < m := by
    by_contra h0
    have heq0 : m = 0 := by omega
    rw [heq0] at hm_lt
    exact absurd hge0 (not_le.mpr hm_lt)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  have hk_lo : GeminiCrossRootFreeBaseVeblen.fVeb k 0 ≤ ε_ a :=
    not_lt.mp (Nat.find_min hexm (m := k) (by omega))
  have hk_hi : ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb (k + 1) 0 := by rwa [hk] at hm_lt
  have hsup := GeminiCrossRootFreeBaseVeblen.iSup_fVeb_stairK_zero k
  have hlt_s : ε_ a < ⨆ j : ℕ, GeminiCrossRootFreeBaseVeblen.fVeb k
      (GeminiCrossRootFreeBaseVeblen.stairK k 0 j) := by
    rw [← hsup] at hk_hi
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hk_hi
    exact hn.trans_le (Ordinal.le_iSup _ (2 ^ (n + 1) - 1))
  obtain ⟨j1, hj1⟩ := Ordinal.lt_iSup_iff.mp hlt_s
  have hexj : ∃ j : ℕ, ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb k
      (GeminiCrossRootFreeBaseVeblen.stairK k 0 j) := ⟨j1, hj1⟩
  set r0 := Nat.find hexj
  have hr0_lt : ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb k
      (GeminiCrossRootFreeBaseVeblen.stairK k 0 r0) := Nat.find_spec hexj
  have hr0_pos : 0 < r0 := by
    by_contra h0
    have heq0 : r0 = 0 := by omega
    rw [heq0, GeminiCrossRootFreeBaseVeblen.stairK_zero] at hr0_lt
    exact absurd hk_lo (not_le.mpr hr0_lt)
  obtain ⟨j₀, hj₀⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr0_pos)
  have hj₀_lo : GeminiCrossRootFreeBaseVeblen.fVeb k (GeminiCrossRootFreeBaseVeblen.stairK k 0 j₀) ≤ ε_ a :=
    not_lt.mp (Nat.find_min hexj (m := j₀) (by omega))
  have hj₀_hi : ε_ a < GeminiCrossRootFreeBaseVeblen.fVeb k
      (GeminiCrossRootFreeBaseVeblen.stairK k 0 j₀ +
        GeminiCrossRootFreeBaseVeblen.fVeb k (GeminiCrossRootFreeBaseVeblen.stairK k 0 j₀)) := by
    rwa [hj₀, GeminiCrossRootFreeBaseVeblen.stairK_succ] at hr0_lt
  set c₀ : O := GeminiCrossRootFreeBaseVeblen.stairK k 0 j₀
  set W₀ : Pat := Product.sequence atomRows (GeminiCrossRootFreeBaseVeblen.feed (k + 1) 5) (j₀ + 1)
  have hW₀ : Block W₀ (GeminiCrossRootFreeBaseVeblen.fVeb k c₀) :=
    GeminiCrossRootFreeBaseVeblen.seq_atom_rank k j₀
  have lW₀ : 0 < W₀.length := by
    simp only [W₀, Product.sequence, List.length_append, atomRows, List.length_singleton]; omega
  have hW₀p : InPlace factorRows (W₀ ++ GeminiCrossRootFreeBaseVeblen.segK k W₀ (slot W₀)) :=
    seq_atom_seg_place k j₀
  have hsplit := split_stair_step k hj₀_lo hj₀_hi (fun _ _ => trivial)
  have hbuild : ∃ (f₀ : ℕ) (i₀ : CutAddr) (rest : List ℕ), rest.length = k ∧
      match stepEmit k W₀ f₀ i₀ with
      | some U₀ => Block (descend rest U₀) (ε_ a)
      | none => False := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨y₀, yl₀, hy₀_eq⟩ := hsplit.1 rfl a rfl
      obtain ⟨f₀, i₀, U₀, hs, hU₀, _, _⟩ := stepEmit_complete hW₀ lW₀ hW₀p yl₀
      refine ⟨f₀, i₀, [], rfl, ?_⟩
      simp only [hs, descend]
      rwa [hy₀_eq] at hU₀
    · obtain ⟨y₀, yl₀, hy₀_lo, hy₀_hi⟩ := hsplit.2 hkpos
      obtain ⟨f₀, i₀, U₀, hs, hU₀, lU₀, hU₀p⟩ := stepEmit_complete hW₀ lW₀ hW₀p yl₀
      obtain ⟨rest, hlen, hdesc⟩ := descend_complete k hU₀ lU₀ hU₀p
        (fun h0 => absurd h0 (Nat.ne_of_gt hkpos)) (fun _ => ⟨hy₀_lo, hy₀_hi⟩)
      refine ⟨f₀, i₀, rest, hlen, ?_⟩
      simp only [hs]
      exact hdesc
  obtain ⟨f₀, i₀, rest, hlen, hres⟩ := hbuild
  let x₀ : ℕ := Nat.pair j₀ (Nat.pair f₀ (Encodable.encode i₀))
  refine ⟨Encodable.encode (x₀ :: rest), ?_⟩
  have hlst : lstN (Encodable.encode (x₀ :: rest)) = x₀ :: rest := by
    rw [lstN, Encodable.encodek]; rfl
  have e' : EpsLow.nameN (Encodable.encode i₀) = i₀ := by
    rw [EpsLow.nameN, Encodable.encodek]; rfl
  unfold phiOmTab
  rw [hlst]
  simp only [hlen, x₀, Nat.unpair_pair, e']
  cases hs : stepEmit k W₀ f₀ i₀ with
  | none =>
    rw [hs] at hres
    exact False.elim hres
  | some U₀ =>
    rw [hs] at hres
    exact hres

/-! ## Part 5: Computability of `phiOmTab` and the joined table `tabPhiOm` -/

@[rcomp] theorem c_vebFeed : Computable fun p : ℕ × ℕ => GeminiCrossRootFreeBaseVeblen.feed p.1 p.2 := by
  comp_rec fun p => p.1

@[rcomp] theorem c_segK : Computable fun p : ℕ × Pat × ℕ =>
    GeminiCrossRootFreeBaseVeblen.segK p.1 p.2.1 p.2.2 := by
  have h : (fun p : ℕ × Pat × ℕ => GeminiCrossRootFreeBaseVeblen.segK p.1 p.2.1 p.2.2) =
      fun p => placed (GeminiCrossRootFreeBaseVeblen.feed p.1) p.2.1 p.2.2 := rfl
  rw [h]; comp

@[rcomp] theorem c_emitK : Computable fun p : ℕ × Pat × Digits => emitK p.1 p.2.1 p.2.2 := by
  comp_rec fun p => p.2.2.length

@[rcomp] theorem c_stepEmit : Computable fun p : ℕ × Pat × ℕ × CutAddr =>
    stepEmit p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp

@[rcomp] theorem c_descend : Computable fun p : List ℕ × Pat => descend p.1 p.2 := by
  comp_rec fun p => p.1.length

/-- **`phiOmTab` is computable.** -/
theorem phiOmTab_computable : Computable phiOmTab := by
  have h : Computable fun p : ℕ => phiOmTab p := by comp
  exact h

/-- **The table for all epsilon numbers below `φ(ω, 0)`**: computable, entries allowed at every supported base, and every epsilon number below `φ(ω, 0)` is reached. -/
theorem phiOmTab_spec : Computable phiOmTab ∧ AtomsOk epsStep phiOmTab ∧
    ∀ a : O, ε_ a < GeminiCrossRootFreeBaseVeblen.phiOmega → ∃ n, Block (phiOmTab n) (ε_ a) :=
  ⟨phiOmTab_computable, phiOmTab_ok epsilon_jump, fun _ => phiOmTab_all⟩

/-- Joined table combining `tabW` (below `ζ_ω` and `≥ coreBound`) with `phiOmTab` (below `φ(ω, 0)`). -/
def tabPhiOm : ℕ → Pat := zipTab tabW phiOmTab

theorem tabPhiOm_ok : AtomsOk epsStep tabPhiOm :=
  zipTab_ok tabW_ok (phiOmTab_ok epsilon_jump)

/-- **A computable table for all epsilon numbers below `H` except those in `[φ(ω, 0), coreBound)`.** -/
theorem tabPhiOm_spec : Computable tabPhiOm ∧ AtomsOk epsStep tabPhiOm ∧
    ∀ a : O, ε_ a < height εF →
      ε_ a < GeminiCrossRootFreeBaseVeblen.phiOmega ∨ coreBound ≤ ε_ a →
      ∃ n, Block (tabPhiOm n) (ε_ a) := by
  refine ⟨zipTab_comp tabW_spec.1 phiOmTab_computable, tabPhiOm_ok, fun a hi h => ?_⟩
  rcases h with h | h
  · obtain ⟨n, b⟩ := phiOmTab_all h
    exact ⟨2 * n + 1, by rw [tabPhiOm, zipTab_right]; exact b⟩
  · obtain ⟨n, b⟩ := tabW_spec.2.2 a hi (.inr h)
    exact ⟨2 * n, by rw [tabPhiOm, zipTab_left]; exact b⟩

theorem cl_below_phiOm {x : O} (h : x < GeminiCrossRootFreeBaseVeblen.phiOmega) : Cl tabPhiOm x :=
  cl_interval (fun x l e => by
    obtain ⟨a, rfl⟩ := eps_index e
    obtain ⟨n, b⟩ := tabPhiOm_spec.2.2 a
      (l.trans_le (GeminiCrossRootFreeBaseVeblen.phi_omega_lt_coreBound.le.trans core_height.le))
      (.inl l)
    exact .atom b) h

/-- **Product and power on names below `φ(ω, 0)`**: all large budgets settle on the right name. -/
theorem op_below_phiOm (o : Op) {i j : CutAddr} {x y : O}
    (dx : denotesE epsStep i x) (dy : denotesE epsStep j y)
    (hx : x < GeminiCrossRootFreeBaseVeblen.phiOmega)
    (hy : y < GeminiCrossRootFreeBaseVeblen.phiOmega) :
    ∃ k, Walk.Settles (fun f => opR epsStep tabPhiOm o f i j) k ∧ denotesE epsStep k (o.ord x y) :=
  opR_settles tabPhiOm_ok epsilon_jump o dx dy (cl_below_phiOm hx) (cl_below_phiOm hy)

theorem clPhiOm {x : O} (h : Cl tabW x) : Cl tabPhiOm x :=
  h.mono fun k _ b => .atom (k := 2 * k) (by rw [tabPhiOm, zipTab_left]; exact b)

theorem blkPhiOm {U : Pat} (h : BlkA tabW U) : BlkA tabPhiOm U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ a b hx hy u v => exact .mul u v a b (clPhiOm hx) (clPhiOm hy)
  | pow _ _ a b hx hy l u v => exact .pow u v a b (clPhiOm hx) (clPhiOm hy) l
  | self _ a hx l u => exact .self u a (clPhiOm hx) l

/-- The joined table `tabPhiOm` preserves every tape in `NamedC tabW`. -/
theorem named_tabPhiOm {P : Pat} (h : NamedC tabW P) : NamedC tabPhiOm P :=
  h.mono fun _ h => h.imp id fun ⟨U, e, h⟩ => ⟨U, e, blkPhiOm h⟩

/-- **Names on the class `NamedC tabPhiOm`.** -/
theorem names_tabPhiOm : Open.Names (NamedC tabPhiOm) :=
  GeminiCrossRootNamesBridge.names_namedC_of_computable tabPhiOm_spec.1 tabPhiOm_ok

/-- **What remains for `NamesC` after `tabPhiOm`**: a computable table with allowed entries
for the epsilon numbers in `[φ(ω, 0), coreBound)`. -/
theorem namesC_of_phiOm_gap (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧
    ∀ a : O, GeminiCrossRootFreeBaseVeblen.phiOmega ≤ ε_ a → ε_ a < coreBound →
      ∃ n, Block (B n) (ε_ a)) : NamesC := by
  obtain ⟨B, c, ok, all⟩ := h
  refine namesC_of_zetaOm_gap ⟨zipTab phiOmTab B, zipTab_comp phiOmTab_computable c,
    zipTab_ok (phiOmTab_ok epsilon_jump) ok, fun a _ hi => ?_⟩
  rcases lt_or_ge (ε_ a) GeminiCrossRootFreeBaseVeblen.phiOmega with l | l
  · obtain ⟨n, b⟩ := phiOmTab_all l
    exact ⟨2 * n, by rw [zipTab_left]; exact b⟩
  · obtain ⟨n, b⟩ := all a l hi
    exact ⟨2 * n + 1, by rw [zipTab_right]; exact b⟩

end LogicUnity.CrossRepo.GeminiCrossRootEpsLevel

#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.emitK_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.phiOmTab_ok
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.phiOmTab_all
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.phiOmTab_computable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.phiOmTab_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.tabPhiOm_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.op_below_phiOm
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.named_tabPhiOm
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.names_tabPhiOm
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsLevel.namesC_of_phiOm_gap

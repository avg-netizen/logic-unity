import LogicUnity.CrossRepo.RoadCrossRootOpsCountFive
import LogicUnity.CrossRepo.GeminiFirstLimitBlock

/-!
# CROSS-ROOT: First Limit Tape Over All Seven Block Classes

Completes the remaining unformalized sub-items of item #16 of
`lanes/main/BLOCKED-OPUS56.md` now that `RoadCrossRootOpsCountFive` is compiled:

1. **Strict `.limit` termination for all nonempty blocks (`block_not_del`,
   `block_case_dichotomy`, `block_firstLimit_is_limit`)**: improves
   `GeminiFirstLimitBlock.block_case_trichotomy` by ruling out `.del` via `Root.free`,
   so every nonempty block tape runs by rule 5 to a `.limit` tape (never `.del`,
   `.zero`, or `.successor`).
2. **Multi-step rule-5 preservation for all seven block classes (`cl5_mrun`,
   `cl5_firstLimit`, `blo_firstLimit`, `class_in_firstLimit`,
   `treeBase_firstLimit_is_limit`)**: every `Cl5` block class (and every `c : Cla`) is
   preserved along `MRun` to the unique first non-`M` tape.
3. **Exact invariant preservation on `TreeBase` (`Tr.desc`) and `WideT` (`Bl.ex`)**:
   `tr_firstLimit_same_desc` (same `Desc`, terminal case `.limit`) and
   `bl_firstLimit_same_ex` (same `Wide.Tm` exponent and part-counterpart invariant).
4. **Exact call-count and row-growth laws for `BlkG` (`product`, `layer 1`, `ready`),
   `GapB` (`rootZero → zeroR`: 1 call, 2 added rows), and `LE` constructors of `Tr`
   (0 calls)**.
5. **Lean-checked non-dependence on `Tr`/`Desc` and `Wide.Bl`/`Bl.ex`, and
   incompleteness of `eqByFirstLimit` across all seven classes `c : Cla`**:
   upgrades the hand proof of `2026-12-23-1448-gemini-cross-root-first-limit.md` to
   Lean-checked theorems (`tr_desc_not_determine_calls`,
   `tr_same_desc_diff_firstLimit`, `bl_ex_not_determine_calls`,
   `bl_same_ex_diff_firstLimit`, `eqByFirstLimit_incomplete_all_classes`).
-/

namespace LogicUnity.CrossRepo.GeminiFirstLimitClasses

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.CrossRepo.GeminiFirstLimitBlock
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {P Q R L U V W : Pat} {x y : O} {k k₁ k₂ n : ℕ}

/-! ## 1. Strict `.limit` dichotomy for every nonempty block -/

/-- No block tape falls under rule 3 (`.del`), because every block tape is a `Root`
(hence `Free`). -/
theorem block_not_del (h : Block U x) : Raw.case (stem ++ U) ≠ .del :=
  fun hc => h.root.free.here hc

/-- **Exact dichotomy for nonempty blocks**: `Raw.case (stem ++ U)` is exclusively
`.limit` or `.M` (never `.zero`, `.successor`, or `.del`). -/
theorem block_case_dichotomy (h : Block U x) (ne : U ≠ []) :
    Raw.case (stem ++ U) = .limit ∨ Raw.case (stem ++ U) = .M := by
  rcases block_case_trichotomy h ne with hlim | hm | hdel
  · exact .inl hlim
  · exact .inr hm
  · exact absurd hdel (block_not_del h)

/-- Every nonempty block tape runs by rule 5 to a **`.limit`** tape (never `.del`,
`.zero`, or `.successor`). -/
theorem block_firstLimit_is_limit (h : Block U x) (ne : U ≠ [])
    (fl : FirstLimit (stem ++ U) L k) :
    ∃ V, L = stem ++ V ∧ Block V x ∧ V ≠ [] ∧ Raw.case (stem ++ V) = .limit := by
  obtain ⟨V, rfl, hV, hrest⟩ := block_mrun h fl.1
  have neV : V ≠ [] := (hrest ne).1
  refine ⟨V, rfl, hV, neV, ?_⟩
  rcases block_case_dichotomy hV neV with hlim | hm
  · exact hlim
  · exact absurd hm fl.2

/-! ## 2. Multi-step rule-5 preservation for `Cl5` classes and all seven `Cla` classes -/

/-- Any `Cl5` predicate on blocks is preserved along an entire `MRun`. -/
theorem cl5_mrun {K : Pat → Prop} (hc : Cl5 K) (hU : K U)
    (hm : MRun k (stem ++ U) Q) :
    ∃ V, K V ∧ Q = stem ++ V := by
  generalize eP : stem ++ U = P at hm
  induction hm generalizing U with
  | refl _ => exact ⟨U, hU, eP.symm⟩
  | step c e _ ih =>
    subst eP
    obtain ⟨U', hU', g⟩ := hc U hU
    have e' := g c
    rw [e'] at e
    obtain rfl := Option.some.inj e
    exact ih hU' rfl

/-- Every `Cl5` class of blocks reaches its unique first non-`M` block inside the class,
preserving rank, and landing on `.limit` whenever `U ≠ []`. -/
theorem cl5_firstLimit {K : Pat → Prop} (hc : Cl5 K) (hb : ∀ U, K U → ∃ x, Block U x)
    (hU : K U) :
    ∃ V k x, K V ∧ Block U x ∧ Block V x ∧
      FirstLimit (stem ++ U) (stem ++ V) k ∧
      (U ≠ [] → V ≠ [] ∧ Raw.case (stem ++ V) = .limit) := by
  obtain ⟨x, bx⟩ := hb U hU
  obtain ⟨L, k, fl⟩ := firstLimit_exists ⟨x, bx.rank⟩
  obtain ⟨V, hV, rfl⟩ := cl5_mrun hc hU fl.1
  have bxV : Block V x := by
    obtain ⟨W, eqW, bW, _⟩ := block_mrun bx fl.1
    obtain rfl := List.append_cancel_left eqW
    exact bW
  refine ⟨V, k, x, hV, bx, bxV, fl, fun neU => ?_⟩
  obtain ⟨W, eqW, _, neW, hlim⟩ := block_firstLimit_is_limit bx neU fl
  obtain rfl := List.append_cancel_left eqW
  exact ⟨neW, hlim⟩

/-- Helper: every `Blo c U` is a `Block U x` for some rank `x`. -/
theorem blo_block {c : Cla} (h : Blo c U) : ∃ x, Block U x := by
  have r : Root (stem ++ U) := blo_root h
  have l : Linked U := blo_linked h
  have hIn : c.In (stem ++ U) := by
    rcases eq_or_ne c .tree with rfl | t
    · exact h.elim
    · exact (gen_iff t).mpr (.leaf r.valid (.inr (.inr ⟨U, rfl, h⟩)))
  obtain ⟨x, rx⟩ := ranked_in hIn
  exact ⟨x, ⟨l, r, rx⟩⟩

/-- **All seven block classes `Blo c`** are preserved to the unique first non-`M` tape. -/
theorem blo_firstLimit {c : Cla} (h : Blo c U) :
    ∃ V k x, Blo c V ∧ Block U x ∧ Block V x ∧
      FirstLimit (stem ++ U) (stem ++ V) k ∧
      (U ≠ [] → V ≠ [] ∧ Raw.case (stem ++ V) = .limit) :=
  cl5_firstLimit (blo_five c) (fun _ h => blo_block h) h

/-- **All seven tape classes `c.In`** are preserved along `MRun`. -/
theorem class_in_mrun {c : Cla} (h : c.In P) (hm : MRun k P Q) : c.In Q := by
  induction hm with
  | refl => exact h
  | step cm e _ ih =>
    exact ih (trans_in c _ _ 0 h cm (by rw [rawStep, cm]; exact e))

/-- **All seven tape classes `c.In`** reach their unique first non-`M` tape inside `c.In`,
preserving rank. -/
theorem class_in_firstLimit {c : Cla} (h : c.In P) :
    ∃ L k, c.In L ∧ FirstLimit P L k ∧ ∀ x, HasRankRaw P x → HasRankRaw L x := by
  obtain ⟨L, k, fl⟩ := firstLimit_exists (ranked_in h)
  exact ⟨L, k, class_in_mrun h fl.1, fl, fun _ rx => mrun_rank fl.1 rx⟩

/-- `firstLimitFuel` computes the first non-`M` tape inside `c.In` for every `c : Cla`. -/
theorem class_in_firstLimitFuel {c : Cla} (h : c.In P) :
    ∃ n L k, firstLimitFuel n P = some L ∧ c.In L ∧ FirstLimit P L k := by
  obtain ⟨L, k, hL, fl, _⟩ := class_in_firstLimit h
  exact ⟨k, L, k, firstLimitFuel_of_firstLimit le_rfl fl, hL, fl⟩

/-! ## 3. Exact invariant preservation on `TreeBase` (`Tr.desc`) and `WideT` (`Bl.ex`) -/

/-- `MRun` preserves `Tr` and its exact `Desc` `D`. -/
theorem tr_mrun_same_desc {s : Tr} {D : RoadCrossRoot.Calc.Gen.Desc}
    (hd : s.desc = some D) (hm : MRun k (stem ++ s.rows) Q) :
    ∃ s' : Tr, s'.desc = some D ∧ Q = stem ++ s'.rows := by
  generalize eP : stem ++ s.rows = P at hm
  induction hm generalizing s with
  | refl _ => exact ⟨s, hd, eP.symm⟩
  | step c e _ ih =>
    subst eP
    obtain ⟨s₁, hd₁, g⟩ := Tr.five s hd
    have e' := g c
    rw [e'] at e
    obtain rfl := Option.some.inj e
    exact ih hd₁ rfl

/-- **Exact `TreeBase` first-limit theorem**: every `s : Tr` with `s.desc = some D`
runs by rule 5 to a unique `s' : Tr` with the **exact same `Desc` `D`**, whose tape is
always a **`.limit`** tape (never `.del`, `.zero`, or `.successor`). -/
theorem tr_firstLimit_same_desc (s : Tr) {D : RoadCrossRoot.Calc.Gen.Desc}
    (hd : s.desc = some D) :
    ∃ (s' : Tr) (k : ℕ),
      s'.desc = some D ∧
      FirstLimit (stem ++ s.rows) (stem ++ s'.rows) k ∧
      Raw.case (stem ++ s'.rows) = .limit := by
  have rd := Tr.reads s hd
  obtain ⟨L, k, fl⟩ := firstLimit_exists ⟨_, rd.block.rank⟩
  obtain ⟨s', hd', rfl⟩ := tr_mrun_same_desc hd fl.1
  have ne : s.rows ≠ [] := List.length_pos_iff.mp rd.len
  obtain ⟨W, eqW, _, _, hlim⟩ := block_firstLimit_is_limit rd.block ne fl
  obtain rfl := List.append_cancel_left eqW
  exact ⟨s', k, hd', fl, hlim⟩

/-- Every `TreeBase` block runs by rule 5 to a `.limit` tape in `TreeBase`. -/
theorem treeBase_firstLimit_is_limit (h : TreeBase U) :
    ∃ V k, TreeBase V ∧ FirstLimit (stem ++ U) (stem ++ V) k ∧
      Raw.case (stem ++ V) = .limit := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨D, hd⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨s', k, hd', fl, hlim⟩ := tr_firstLimit_same_desc s hd
  exact ⟨s'.rows, k, ⟨s', rfl, by rw [hd']; rfl⟩, fl, hlim⟩

/-- `MRun` preserves `Wide.Bl`, its exact `Wide.Tm` exponent `e`, and the `Bn`
part-counterpart invariant. -/
theorem bl_mrun_same_ex {B : Wide.Bl} {e : Wide.Tm}
    (he : B.ex = some e) (hm : MRun k (stem ++ B.rows) Q) :
    ∃ B' : Wide.Bl, B'.ex = some e ∧ Q = stem ++ B'.rows ∧
      ∀ (X : Wide.Bl) (c : Wide.Tm), X.ex = some c → B.has X.rows = true →
        ∃ X' : Wide.Bl, X'.ex = some c ∧ B'.has X'.rows = true := by
  generalize eP : stem ++ B.rows = P at hm
  induction hm generalizing B with
  | refl _ => exact ⟨B, he, eP.symm, fun X _ hx hhas => ⟨X, hx, hhas⟩⟩
  | step cm em _ ih =>
    subst eP
    obtain ⟨B₁, hex₁, g₁, hparts₁⟩ := Bl.five B he
    have em' := g₁ cm
    rw [em'] at em
    obtain rfl := Option.some.inj em
    obtain ⟨B', hex', eqQ, hparts₂⟩ := ih (hex₁.trans he) rfl
    refine ⟨B', hex', eqQ, fun X c hx hhas => ?_⟩
    obtain ⟨X₁, hx₁, hhas₁⟩ := hparts₁ X c hx hhas
    exact hparts₂ X₁ c hx₁ hhas₁

/-- **Exact `WideT` first-limit theorem**: every `B : Wide.Bl` with `B.ex = some e`
runs by rule 5 to a unique `B' : Wide.Bl` with the **exact same `Wide.Tm` exponent `e`**
(and counterpart parts of the same exponent), landing on `.limit` whenever `B.rows ≠ []`. -/
theorem bl_firstLimit_same_ex (B : Wide.Bl) {e : Wide.Tm} (he : B.ex = some e) :
    ∃ (B' : Wide.Bl) (k : ℕ),
      B'.ex = some e ∧
      FirstLimit (stem ++ B.rows) (stem ++ B'.rows) k ∧
      (B.rows ≠ [] → Raw.case (stem ++ B'.rows) = .limit) ∧
      ∀ (X : Wide.Bl) (c : Wide.Tm), X.ex = some c → B.has X.rows = true →
        ∃ X' : Wide.Bl, X'.ex = some c ∧ B'.has X'.rows = true := by
  obtain ⟨_, bB⟩ := Wide.Bl.reads B he
  obtain ⟨L, k, fl⟩ := firstLimit_exists ⟨_, bB.rank⟩
  obtain ⟨B', he', rfl, hparts⟩ := bl_mrun_same_ex he fl.1
  refine ⟨B', k, he', fl, fun ne => ?_, hparts⟩
  obtain ⟨W, eqW, _, _, hlim⟩ := block_firstLimit_is_limit bB ne fl
  obtain rfl := List.append_cancel_left eqW
  exact hlim

/-! ## 4. Exact call-count and row-growth laws for `BlkG`, `GapB`, and `LE` constructors of `Tr` -/

/-- `product U [] = U`, so its rule-5 run is identical to `U`. -/
theorem firstLimit_product_nil (fl : FirstLimit (stem ++ U) (stem ++ U') k) :
    FirstLimit (stem ++ product U []) (stem ++ U') k := by
  simpa [product, liftAt] using fl

/-- For nonempty `V`, `product U V = layer 0 U V` has the exact same rule-5 call count
and added rows as `V` alone. -/
theorem firstLimit_product_ne (hU : Block U x) (hV : Block V y) (neV : V ≠ [])
    (fl : FirstLimit (stem ++ V) (stem ++ V') k) :
    FirstLimit (stem ++ product U V) (stem ++ product U V') k ∧
    (product U V').length - (product U V).length = V'.length - V.length := by
  rw [← layer_mul, ← layer_mul]
  exact ⟨firstLimit_layer hU hV neV fl, layer_added_rows 0 U V V'⟩

/-- `layer 1 U [] = U`, so its rule-5 run is identical to `U`. -/
theorem firstLimit_pow_nil (fl : FirstLimit (stem ++ U) (stem ++ U') k) :
    FirstLimit (stem ++ layer 1 U []) (stem ++ U') k := by
  simpa [layer, relabel] using fl

/-- **`GapB.zero` (`rootZero`) exact rule-5 run**: `rootZero` (length 3) takes **1**
rule-5 call, adds **0** net rows (replaces in place), and lands on `zeroR` (length 3,
`GapB.leaf zeroR_low`, `Raw.case = .limit`). -/
theorem firstLimit_rootZero :
    GapB RoadCrossRoot.Calc.rootZero ∧
    GapB zeroR ∧
    FirstLimit (stem ++ RoadCrossRoot.Calc.rootZero) (stem ++ zeroR) 1 ∧
    Raw.case (stem ++ zeroR) = .limit ∧
    RoadCrossRoot.Calc.rootZero.length = 3 ∧ zeroR.length = 3 ∧
    zeroR.length - RoadCrossRoot.Calc.rootZero.length = 0 := by
  have cM : Raw.case (stem ++ RoadCrossRoot.Calc.rootZero) = .M := by decide
  have cLim : Raw.case (stem ++ zeroR) = .limit := by decide
  refine ⟨.zero, .leaf zeroR_low, ⟨.step cM zeroR_call (.refl _), by rw [cLim]; decide⟩,
    cLim, by decide, by decide, by decide⟩

/-- `LE` constructors of `Tr` (`.src`, `.stub`, and closed/inner `.row`/`.big`) take
**0** rule-5 calls and are already at their first limit tape. -/
theorem tr_src_zero_calls (p : RoadCrossRoot.Calc.Src) :
    FirstLimit (stem ++ (Tr.src p).rows) (stem ++ (Tr.src p).rows) 0 :=
  ⟨.refl _, (im4_le p).not_m stem⟩

theorem tr_stub_zero_calls (U : Tr) :
    FirstLimit (stem ++ (Tr.stub U).rows) (stem ++ (Tr.stub U).rows) 0 := by
  have hle : Count.LE (Tr.stub U).rows := by
    change Count.LE (innRows U.rows)
    rw [innRows, closeAt]; exact le_node _ (slot_ne _)
  exact ⟨.refl _, hle.not_m stem⟩

theorem tr_row_cls_zero_calls (U : Tr) (s : Sp) (w : Wd) :
    FirstLimit (stem ++ (Tr.row .cls U s w).rows) (stem ++ (Tr.row .cls U s w).rows) 0 := by
  have hle : Count.LE (Tr.row .cls U s w).rows := by
    change Count.LE (opRows .cls U.rows (w.den (slot U.rows)))
    rw [opRows, closeAt]; exact le_node _ (slot_ne _)
  exact ⟨.refl _, hle.not_m stem⟩

theorem tr_row_inn_zero_calls (U : Tr) (s : Sp) (w : Wd) :
    FirstLimit (stem ++ (Tr.row .inn U s w).rows) (stem ++ (Tr.row .inn U s w).rows) 0 := by
  have hle : Count.LE (Tr.row .inn U s w).rows := by
    change Count.LE (opRows .inn U.rows (w.den (slot U.rows)))
    rw [opRows, closeAt]; exact le_node _ (slot_ne _)
  exact ⟨.refl _, hle.not_m stem⟩

/-! ## 5. Non-dependence on `Tr`/`Desc` and `Wide.Bl`/`Bl.ex`, and 7-class incompleteness -/

/-- Two assembled blocks of the same rank yield `Wide.Bl.leaf` blocks with the exact
same `Wide.Tm` exponent `e`. -/
theorem assembled_same_rank_same_bl_ex (hU : RoadCrossRoot.Calc.Assembled U x)
    (hV : RoadCrossRoot.Calc.Assembled V x) :
    ∃ e : Wide.Tm, (Wide.Bl.leaf U).ex = some e ∧ (Wide.Bl.leaf V).ex = some e := by
  have is₁ : (Wide.Bl.leaf U).ex.isSome = true := by
    rw [Wide.Bl.ex, Option.isSome_map]; exact expQ_iff.mpr (.asm hU)
  have is₂ : (Wide.Bl.leaf V).ex.isSome = true := by
    rw [Wide.Bl.ex, Option.isSome_map]; exact expQ_iff.mpr (.asm hV)
  obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.mp is₁
  obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.mp is₂
  obtain ⟨u₁, b₁⟩ := Wide.Bl.reads (Wide.Bl.leaf U) he₁
  obtain ⟨u₂, b₂⟩ := Wide.Bl.reads (Wide.Bl.leaf V) he₂
  have eqv : e₁.val = e₂.val :=
    (Order.IsNormal.strictMono (isNormal_opow one_lt_omega0)).injective
      ((hasRankRaw_unique b₁.rank hU.block.rank).trans (hasRankRaw_unique hV.block.rank b₂.rank))
  have eqTm : e₁ = e₂ := Wide.Tm.inj _ _ u₁ u₂ eqv
  exact ⟨e₁, he₁, eqTm ▸ he₂⟩

/-- **Non-dependence on `Wide.Bl.ex` (`WideT`)**: for every `n : ℕ`, there are wide
blocks `B₁, B₂ : Wide.Bl` with the exact same `Wide.Tm` exponent `e`, taking `n` vs `0`
rule-5 calls and adding `n + n * (n - 1) / 2` vs `0` rows. -/
theorem bl_ex_not_determine_calls (n : ℕ) :
    ∃ (B₁ B₂ : Wide.Bl) (e : Wide.Tm),
      B₁.ex = some e ∧ B₂.ex = some e ∧
      Wide.WideT B₁.rows ∧ Wide.WideT B₂.rows ∧
      FirstLimit (stem ++ B₁.rows) (stem ++ B₂.rows) n ∧
      FirstLimit (stem ++ B₂.rows) (stem ++ B₂.rows) 0 ∧
      B₂.rows.length - B₁.rows.length = n + n * (n - 1) / 2 := by
  have h₁ := readyIter_assembled atom2_assembled atom2_ne n
  have h₂ := readyLimit_assembled atom2_assembled atom2_ne n
  obtain ⟨e, he₁, he₂⟩ := assembled_same_rank_same_bl_ex h₁ h₂
  refine ⟨Wide.Bl.leaf (readyIter n atom2), Wide.Bl.leaf (readyLimit n atom2), e, he₁, he₂,
    ⟨Wide.Bl.leaf _, rfl, by rw [he₁]; rfl⟩,
    ⟨Wide.Bl.leaf _, rfl, by rw [he₂]; rfl⟩,
    firstLimit_readyIter atom2_assembled atom2_ne atom2_le n,
    le_firstLimit (readyLimit_le atom2_le n), ?_⟩
  rw [Wide.Bl.rows, Wide.Bl.rows, readyIter_added_rows n atom2_ne, atom2_len]
  omega

/-- **Same `Wide.Bl.ex` exponent, both calling for rule 5, distinct first limit tapes**. -/
theorem bl_same_ex_diff_firstLimit :
    ∃ (B₁ B₂ : Wide.Bl) (e : Wide.Tm) (L₁ L₂ : Pat),
      B₁.ex = some e ∧ B₂.ex = some e ∧
      Raw.case (stem ++ B₁.rows) = .M ∧ Raw.case (stem ++ B₂.rows) = .M ∧
      FirstLimit (stem ++ B₁.rows) L₁ 2 ∧
      FirstLimit (stem ++ B₂.rows) L₂ 1 ∧
      L₁ ≠ L₂ := by
  have h := same_rank_diff_firstLimit
  obtain ⟨e, he₁, he₂⟩ := assembled_same_rank_same_bl_ex h.1 h.2.1
  exact ⟨Wide.Bl.leaf _, Wide.Bl.leaf _, e, _, _, he₁, he₂,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### `Tr` / `Desc` non-dependence (upgrading the hand proof to Lean-checked) -/

/-- Any `Compose.Tm` of value `< ε₀` converts to a `NONote` via `toNote`. -/
theorem toNote_of_lt_eps0 : ∀ (A : RoadCrossRoot.Compose.Tm), A.val < ε₀ →
    ∃ f : NONote, toNote A = some f
  | .z, _ => ⟨0, rfl⟩
  | .pw e r, h => by
    have he : e.val < ε₀ := lt_of_le_of_lt
      ((Ordinal.right_le_opow e.val one_lt_omega0).trans le_self_add) h
    have hr : r.val < ε₀ := lt_of_le_of_lt le_add_self h
    obtain ⟨a, ha⟩ := toNote_of_lt_eps0 e he
    obtain ⟨b, hb⟩ := toNote_of_lt_eps0 r hr
    exact ⟨RoadCrossRoot.Calc.powN a + b, by simp [toNote, ha, hb]⟩
  | .ep f r, h => by
    exfalso
    have hge : ε₀ ≤ (RoadCrossRoot.Compose.Tm.ep f r).val := by
      have h0 : ε₀ ≤ ε_ f.repr :=
        epsilon_jump.normal.monotone (Ordinal.zero_le _)
      exact h0.trans le_self_add
    exact not_lt_of_ge hge h

/-- `ε₀` is closed under ordinal exponentiation (`a < ε₀ → b < ε₀ → a ^ b < ε₀`). -/
theorem opow_lt_eps0 {a b : O} (ha : a < ε₀) (hb : b < ε₀) : a ^ b < ε₀ := by
  have h1 : a ≤ (ω : O) ^ a := Ordinal.right_le_opow a one_lt_omega0
  have h2 : a ^ b ≤ ((ω : O) ^ a) ^ b := Ordinal.opow_le_opow_left b h1
  rw [← Ordinal.opow_mul] at h2
  have hadd : a + b < ε₀ := by
    have hpa : Ordinal.IsPrincipal (· + ·) ((ω : O) ^ (ε_ (0 : O))) :=
      Ordinal.isPrincipal_add_omega0_opow (ε_ (0 : O))
    rw [omega0_opow_epsilon 0] at hpa
    exact hpa ha hb
  have hmul : a * b < ε₀ := by
    have hm1 : a * b ≤ (ω : O) ^ a * (ω : O) ^ b :=
      mul_le_mul' (Ordinal.right_le_opow a one_lt_omega0) (Ordinal.right_le_opow b one_lt_omega0)
    rw [← Ordinal.opow_add] at hm1
    have hpow_add : (ω : O) ^ (a + b) < ε₀ := by
      calc (ω : O) ^ (a + b) < (ω : O) ^ (ε_ (0 : O)) :=
            (isNormal_opow one_lt_omega0).strictMono hadd
        _ = ε_ (0 : O) := omega0_opow_epsilon 0
    exact lt_of_le_of_lt hm1 hpow_add
  have hpow : (ω : O) ^ (a * b) < ε₀ := by
    calc (ω : O) ^ (a * b) < (ω : O) ^ (ε_ (0 : O)) :=
          (isNormal_opow one_lt_omega0).strictMono hmul
      _ = ε_ (0 : O) := omega0_opow_epsilon 0
  exact lt_of_le_of_lt h2 hpow

/-- Every `selfPow n (ω ^ ω)` lies strictly below `ε₀` and strictly above `1`. -/
theorem selfPow_bounds : ∀ n : ℕ, (1 : O) < selfPow n (ω ^ ω) ∧ selfPow n (ω ^ ω) < ε₀
  | 0 => by
    refine ⟨?_, ?_⟩
    · calc (1 : O) = (ω : O) ^ (0 : O) := (opow_zero _).symm
        _ < (ω : O) ^ (ω : O) := (isNormal_opow one_lt_omega0).strictMono omega0_pos
    · calc (ω : O) ^ (ω : O) < (ω : O) ^ (ε_ (0 : O)) :=
            (isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon 0)
        _ = ε_ (0 : O) := omega0_opow_epsilon 0
  | n + 1 => by
    obtain ⟨hgt, hlt⟩ := selfPow_bounds n
    have hpow : selfPow n (ω ^ ω) < selfPow (n + 1) (ω ^ ω) := by
      change selfPow n (ω ^ ω) < (selfPow n (ω ^ ω)) ^ (selfPow n (ω ^ ω))
      calc selfPow n (ω ^ ω) = (selfPow n (ω ^ ω)) ^ (1 : O) := (opow_one _).symm
        _ < (selfPow n (ω ^ ω)) ^ (selfPow n (ω ^ ω)) :=
          (isNormal_opow hgt).strictMono hgt
    exact ⟨lt_trans hgt hpow, opow_lt_eps0 hlt hlt⟩

/-- Every `Assembled` block of rank `x < ε₀` is recognized by `smallG` at some `n`. -/
theorem smallG_of_assembled_lt_eps0 (h : RoadCrossRoot.Calc.Assembled X x) (hx : x < ε₀) :
    ∃ (n : ℕ) (f : NONote), smallG n X = some f ∧ (ω : O) ^ f.repr = x := by
  obtain ⟨ij, hb, hv⟩ := h
  obtain ⟨N, hN⟩ := RoadCrossRoot.Compose.Tm.builds_ex hb
  have sd : ∀ m {U A}, RoadCrossRoot.Compose.Tm.pathLeaf epsStep m U = some A →
      RoadCrossRoot.Compose.Tm.Reads U A :=
    fun m _ _ hm => RoadCrossRoot.Compose.Tm.pathLeaf_sound epsilon_jump m hm
  obtain ⟨A, hA, rd⟩ := (hN N le_rfl).get (sd N) (Nat.lt_succ_self _)
  have hval_eq : (ω : O) ^ A.val = x := hasRankRaw_unique rd.2.rank (show RoadCrossRoot.Calc.Assembled X x from ⟨ij, hb, hv⟩).block.rank
  have hAlt : A.val < ε₀ := lt_of_le_of_lt (Ordinal.right_le_opow A.val one_lt_omega0) (hval_eq ▸ hx)
  obtain ⟨f, hf⟩ := toNote_of_lt_eps0 A hAlt
  refine ⟨N, f, by rw [smallG, hA, Option.bind_some, hf], ?_⟩
  rw [← toNote_repr hf, hval_eq]

/-- Helper: `Raw.case` of `layer p W X` equals `Raw.case (stem ++ X)` whenever
`Valid (stem ++ W)` and `Block X x` with `X ≠ []`. -/
theorem lay_case_eq {p : ℕ} (vW : Valid (stem ++ W)) (hX : Block X x) (neX : X ≠ []) :
    Raw.case (stem ++ layer p W X) = Raw.case (stem ++ X) := by
  obtain ⟨D, t, rfl⟩ := (RawTransientClosure.nil_or_last X).resolve_left neX
  have vx := hX.root.valid
  rw [← List.append_assoc] at vx
  rw [as_layer]
  rcases Form.view (RawAffineTransient.rowAt_last vx) (hX.linked t (by simp)) with hi | ⟨q, lo, _, rfl⟩
  · obtain ⟨a, b⟩ := active_tags (pivot := p) vW vx hi
    rw [← List.append_assoc, a, b]
  · have big : 4 ≤ (stem ++ D).length + 1 := by
      have : stem.length = 3 := rfl
      rw [List.length_append, this]; omega
    obtain ⟨e1, e2⟩ := node_tags (pivot := p) (U := W) (D := D) lo big
    rw [← List.append_assoc, e1, e2]

/-- Helper: `FirstLimit` transports across `layer p W X` using only `Valid (stem ++ W)`
and `Stable (stem ++ W)`. -/
theorem firstLimit_lay {p : ℕ} (vW : Valid (stem ++ W)) (sW : Stable (stem ++ W))
    (hX : Block X x) (neX : X ≠ []) (fl : FirstLimit (stem ++ X) (stem ++ X') k) :
    FirstLimit (stem ++ layer p W X) (stem ++ layer p W X') k := by
  obtain ⟨hm, nc⟩ := fl
  generalize eP : stem ++ X = P at hm
  generalize eQ : stem ++ X' = Q at hm
  induction hm generalizing X with
  | refl _ =>
    subst eP
    obtain rfl := List.append_cancel_left eQ
    refine ⟨.refl _, ?_⟩
    rwa [lay_case_eq vW hX neX]
  | step c e _ ih =>
    subst eP
    obtain ⟨Y, rfl, hY, hrest⟩ := block_mrun hX (.step c e (.refl _))
    have neY : Y ≠ [] := (hrest neX).1
    have g : Goes X Y := fun _ => e
    have c' : Raw.case (stem ++ layer p W X) = .M := by
      rwa [lay_case_eq vW hX neX]
    have e' : M (stem ++ layer p W X) = some (stem ++ layer p W Y) := by
      rw [as_layer, as_layer]
      rw [as_layer] at c'
      exact lay_goes hX neX vW sW g c'
    have ⟨hm', nc'⟩ := ih hY neY rfl eQ
    exact ⟨.step c' e' hm', nc'⟩

/-- Wrapping an `Assembled` block `X` of rank `1 < x < ε₀` into a `Tr` tree block
`Tr.row .opn (.src .seed) .eps (.sm .eps X n)`. -/
def wrapTr (X : Pat) (n : ℕ) : Tr :=
  Tr.row .opn (.src .seed) .eps (.sm .eps X n)

def wrapBase : Pat :=
  RoadCrossRoot.Calc.Src.im4 epsStep .seed ++ epsStep (slot (RoadCrossRoot.Calc.Src.im4 epsStep .seed))

theorem wrapTr_rows (X : Pat) (n : ℕ) :
    (wrapTr X n).rows =
      layer (slot (RoadCrossRoot.Calc.Src.im4 epsStep .seed) - 3) wrapBase X := by
  simp [wrapTr, wrapBase, Tr.rows, opRows, Wd.den, Sp.step, place_at]

theorem wrapTr_desc_eq {X₁ X₂ : Pat} {n₁ n₂ : ℕ} {f : NONote}
    (h₁ : smallG n₁ X₁ = some f) (h₂ : smallG n₂ X₂ = some f) (hf : 0 < f) :
    ∃ D : RoadCrossRoot.Calc.Gen.Desc,
      (wrapTr X₁ n₁).desc = some D ∧ (wrapTr X₂ n₂).desc = some D := by
  have hseed : (Tr.src .seed).desc.isSome = true := by decide
  obtain ⟨D₀, hD₀⟩ := Option.isSome_iff_exists.mp hseed
  have heps : Sp.eps.key = some none := rfl
  have hinc : ∀ X n, smallG n X = some f →
      (Wd.sm .eps X n).inc D₀ none = some [(none, f)] := by
    intro X n hsm
    simp [Wd.inc, Sp.key, hsm, absorbS]
  have hfin : (Wd.sm .eps X₁ n₁).fin none = true ∧ (Wd.sm .eps X₂ n₂).fin none = true := by
    simp [Wd.fin, Sp.key, sameS]
  have hop : finS .opn none D₀ [(none, f)] = some (D₀.add [(none, f)]) := by
    simp [finS, opAmt, hf]
  refine ⟨D₀.add [(none, f)], ?_, ?_⟩
  · rw [wrapTr, Tr.desc, hD₀, heps]
    simp [hinc X₁ n₁ h₁, hfin.1, hop]
  · rw [wrapTr, Tr.desc, hD₀, heps]
    simp [hinc X₂ n₂ h₂, hfin.2, hop]

/-- **Lean-checked non-dependence on `Tr`/`Desc`**: for every `n : ℕ`, there exist
two `Tr` tree blocks `s₁, s₂ : Tr` with the **exact same `Desc` `D`** (both in
`TreeBase`), such that `s₁` takes `n` rule-5 calls (adding `n + n * (n - 1) / 2` rows)
to reach `s₂` (which is a `.limit` tape taking `0` calls). -/
theorem tr_desc_not_determine_calls (n : ℕ) :
    ∃ (s₁ s₂ : Tr) (D : RoadCrossRoot.Calc.Gen.Desc),
      s₁.desc = some D ∧ s₂.desc = some D ∧
      TreeBase s₁.rows ∧ TreeBase s₂.rows ∧
      FirstLimit (stem ++ s₁.rows) (stem ++ s₂.rows) n ∧
      FirstLimit (stem ++ s₂.rows) (stem ++ s₂.rows) 0 ∧
      Raw.case (stem ++ s₂.rows) = .limit ∧
      s₂.rows.length - s₁.rows.length = n + n * (n - 1) / 2 := by
  have h₁ := readyIter_assembled atom2_assembled atom2_ne n
  have h₂ := readyLimit_assembled atom2_assembled atom2_ne n
  obtain ⟨hgt, hlt⟩ := selfPow_bounds n
  obtain ⟨m₁, f₁, hsm₁, hrep₁⟩ := smallG_of_assembled_lt_eps0 h₁ hlt
  obtain ⟨m₂, f₂, hsm₂, hrep₂⟩ := smallG_of_assembled_lt_eps0 h₂ hlt
  have eqf : f₁ = f₂ := RoadCrossRoot.Calc.note_inj
    ((Order.IsNormal.strictMono (isNormal_opow one_lt_omega0)).injective (hrep₁.trans hrep₂.symm))
  subst eqf
  have hfpos : (0 : NONote) < f₁ := by
    change (0 : NONote).repr < f₁.repr
    have h0 : (0 : NONote).repr = 0 := rfl
    rw [h0]
    exact Ordinal.pos_iff_ne_zero.mpr fun hz => by
      rw [hz, opow_zero] at hrep₁
      exact ne_of_gt hgt hrep₁.symm
  obtain ⟨D, hd₁, hd₂⟩ := wrapTr_desc_eq hsm₁ hsm₂ hfpos
  have rd₁ := Tr.reads _ hd₁
  have rd₂ := Tr.reads _ hd₂
  have vW : Valid (stem ++ wrapBase) := by
    have v1 := rd₁.block.root.valid
    rw [wrapTr_rows] at v1
    exact valid_left v1
  have sW : Stable (stem ++ wrapBase) := by
    have v1 := rd₁.block.root.valid
    have s1 := rd₁.block.root.stable
    rw [wrapTr_rows] at v1 s1
    exact stable_left v1 s1
  have fl_inner := firstLimit_readyIter atom2_assembled atom2_ne atom2_le n
  have fl₁ : FirstLimit (stem ++ (wrapTr (readyIter n atom2) m₁).rows)
      (stem ++ (wrapTr (readyLimit n atom2) m₂).rows) n := by
    rw [wrapTr_rows, wrapTr_rows]
    exact firstLimit_lay vW sW h₁.block (readyIter_ne n atom2_ne) fl_inner
  have fl₂ : FirstLimit (stem ++ (wrapTr (readyLimit n atom2) m₂).rows)
      (stem ++ (wrapTr (readyLimit n atom2) m₂).rows) 0 :=
    firstLimit_idempotent fl₁
  have hlim : Raw.case (stem ++ (wrapTr (readyLimit n atom2) m₂).rows) = .limit := by
    obtain ⟨W, eqW, _, _, hl⟩ := block_firstLimit_is_limit rd₂.block (List.length_pos_iff.mp rd₂.len) fl₂
    rwa [← eqW] at hl
  refine ⟨wrapTr (readyIter n atom2) m₁, wrapTr (readyLimit n atom2) m₂, D, hd₁, hd₂,
    ⟨_, rfl, by rw [hd₁]; rfl⟩, ⟨_, rfl, by rw [hd₂]; rfl⟩,
    fl₁, fl₂, hlim, ?_⟩
  rw [wrapTr_rows, wrapTr_rows, layer_added_rows, readyIter_added_rows n atom2_ne, atom2_len]
  omega

/-- **Lean-checked same `Desc`, both calling for rule 5, distinct `.limit` tapes**:
two `M`-calling `Tr` tree blocks with the **exact same `Desc` `D`** and same rank
reach distinct `.limit` tapes in `TreeBase` (2 vs 1 rule-5 calls). -/
theorem tr_same_desc_diff_firstLimit :
    ∃ (s₁ s₂ : Tr) (D : RoadCrossRoot.Calc.Gen.Desc) (L₁ L₂ : Pat) (r : O),
      s₁.desc = some D ∧ s₂.desc = some D ∧
      HasRankRaw (stem ++ s₁.rows) r ∧ HasRankRaw (stem ++ s₂.rows) r ∧
      Raw.case (stem ++ s₁.rows) = .M ∧ Raw.case (stem ++ s₂.rows) = .M ∧
      FirstLimit (stem ++ s₁.rows) L₁ 2 ∧
      FirstLimit (stem ++ s₂.rows) L₂ 1 ∧
      Raw.case L₁ = .limit ∧ Raw.case L₂ = .limit ∧
      L₁ ≠ L₂ := by
  have h := same_rank_diff_firstLimit
  let U₁ := readyIter 2 atom2
  let U₂ := layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2)
  let K₁ := readyLimit 2 atom2
  let K₂ := layer 1 (layer 1 atom2 atom2) (layer 1 atom2 atom2)
  obtain ⟨hgt, hlt⟩ := selfPow_bounds 2
  obtain ⟨m₁, f₁, hsm₁, hrep₁⟩ := smallG_of_assembled_lt_eps0 h.1 hlt
  obtain ⟨m₂, f₂, hsm₂, hrep₂⟩ := smallG_of_assembled_lt_eps0 h.2.1 hlt
  have eqf : f₁ = f₂ := RoadCrossRoot.Calc.note_inj
    ((Order.IsNormal.strictMono (isNormal_opow one_lt_omega0)).injective (hrep₁.trans hrep₂.symm))
  subst eqf
  have hfpos : (0 : NONote) < f₁ := by
    change (0 : NONote).repr < f₁.repr
    have h0 : (0 : NONote).repr = 0 := rfl
    rw [h0]
    exact Ordinal.pos_iff_ne_zero.mpr fun hz => by
      rw [hz, opow_zero] at hrep₁
      exact ne_of_gt hgt hrep₁.symm
  obtain ⟨D, hd₁, hd₂⟩ := wrapTr_desc_eq hsm₁ hsm₂ hfpos
  have rd₁ := Tr.reads _ hd₁
  have rd₂ := Tr.reads _ hd₂
  have vW : Valid (stem ++ wrapBase) := by
    have v1 := rd₁.block.root.valid
    rw [wrapTr_rows] at v1
    exact valid_left v1
  have sW : Stable (stem ++ wrapBase) := by
    have v1 := rd₁.block.root.valid
    have s1 := rd₁.block.root.stable
    rw [wrapTr_rows] at v1 s1
    exact stable_left v1 s1
  have ne₁ : U₁ ≠ [] := readyIter_ne 2 atom2_ne
  have ne₂ : U₂ ≠ [] := by
    intro heq
    have hlen : U₂.length = 0 := by simp [heq]
    simp [U₂, layer_length, readyIter_length, atom2_len] at hlen
  let p := slot (RoadCrossRoot.Calc.Src.im4 epsStep .seed) - 3
  have fl₁ : FirstLimit (stem ++ (wrapTr U₁ m₁).rows) (stem ++ layer p wrapBase K₁) 2 := by
    rw [wrapTr_rows]
    exact firstLimit_lay vW sW h.1.block ne₁ h.2.2.2.2.2.2.2.2.2.1
  have fl₂ : FirstLimit (stem ++ (wrapTr U₂ m₂).rows) (stem ++ layer p wrapBase K₂) 1 := by
    rw [wrapTr_rows]
    exact firstLimit_lay vW sW h.2.1.block ne₂ h.2.2.2.2.2.2.2.2.2.2.1
  have c₁ : Raw.case (stem ++ (wrapTr U₁ m₁).rows) = .M := by
    rw [wrapTr_rows, lay_case_eq vW h.1.block ne₁]
    exact h.2.2.2.2.2.2.2.1
  have c₂ : Raw.case (stem ++ (wrapTr U₂ m₂).rows) = .M := by
    rw [wrapTr_rows, lay_case_eq vW h.2.1.block ne₂]
    exact h.2.2.2.2.2.2.2.2.1
  have hlim₁ : Raw.case (stem ++ layer p wrapBase K₁) = .limit := by
    obtain ⟨W, eqW, _, _, hl⟩ := block_firstLimit_is_limit rd₁.block (List.length_pos_iff.mp rd₁.len) fl₁
    rwa [← eqW] at hl
  have hlim₂ : Raw.case (stem ++ layer p wrapBase K₂) = .limit := by
    obtain ⟨W, eqW, _, _, hl⟩ := block_firstLimit_is_limit rd₂.block (List.length_pos_iff.mp rd₂.len) fl₂
    rwa [← eqW] at hl
  have hne : stem ++ layer p wrapBase K₁ ≠ stem ++ layer p wrapBase K₂ := by
    intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_append, layer_length, K₁, K₂, readyLimit_length, atom2_len] at hlen
    omega
  exact ⟨wrapTr U₁ m₁, wrapTr U₂ m₂, D, _, _, D.rank, hd₁, hd₂,
    rd₁.block.rank, rd₂.block.rank, c₁, c₂, fl₁, fl₂, hlim₁, hlim₂, hne⟩

/-- **`eqByFirstLimit` is incomplete in ALL SEVEN CLASSES `c : Cla`**: for every
`c : Cla`, there exist two `M`-calling tapes `P₁, P₂` in `c.In` of the exact same rank
for which `eqByFirstLimit n P₁ P₂ = false` for every fuel `n : ℕ`. -/
theorem eqByFirstLimit_incomplete_all_classes (c : Cla) :
    ∃ P₁ P₂ : Pat, ∃ r : O,
      c.In P₁ ∧ c.In P₂ ∧
      HasRankRaw P₁ r ∧ HasRankRaw P₂ r ∧
      Raw.case P₁ = .M ∧ Raw.case P₂ = .M ∧
      ∀ n : ℕ, eqByFirstLimit n P₁ P₂ = false := by
  obtain ⟨s₁, s₂, D, L₁, L₂, r, hd₁, hd₂, hr₁, hr₂, c₁, c₂, fl₁, fl₂, _, _, hne⟩ :=
    tr_same_desc_diff_firstLimit
  have ht₁ : TreeIn (stem ++ s₁.rows) := ⟨s₁.rows, rfl, ⟨s₁, rfl, by rw [hd₁]; rfl⟩⟩
  have ht₂ : TreeIn (stem ++ s₂.rows) := ⟨s₂.rows, rfl, ⟨s₂, rfl, by rw [hd₂]; rfl⟩⟩
  refine ⟨stem ++ s₁.rows, stem ++ s₂.rows, r,
    sub_in .tree c rfl ht₁, sub_in .tree c rfl ht₂, hr₁, hr₂, c₁, c₂, fun n => ?_⟩
  unfold eqByFirstLimit
  cases h₁ : firstLimitFuel n (stem ++ s₁.rows) with
  | none => rfl
  | some R₁ =>
    cases h₂ : firstLimitFuel n (stem ++ s₂.rows) with
    | none => rfl
    | some R₂ =>
      obtain ⟨k₁, _, fk₁⟩ := firstLimitFuel_sound h₁
      obtain ⟨k₂, _, fk₂⟩ := firstLimitFuel_sound h₂
      obtain ⟨rfl, _⟩ := firstLimit_unique fk₁ fl₁
      obtain ⟨rfl, _⟩ := firstLimit_unique fk₂ fl₂
      simp [hne]

#print axioms block_not_del
#print axioms block_case_dichotomy
#print axioms block_firstLimit_is_limit
#print axioms cl5_mrun
#print axioms cl5_firstLimit
#print axioms blo_firstLimit
#print axioms class_in_mrun
#print axioms class_in_firstLimit
#print axioms class_in_firstLimitFuel
#print axioms tr_mrun_same_desc
#print axioms tr_firstLimit_same_desc
#print axioms treeBase_firstLimit_is_limit
#print axioms bl_mrun_same_ex
#print axioms bl_firstLimit_same_ex
#print axioms firstLimit_product_nil
#print axioms firstLimit_product_ne
#print axioms firstLimit_pow_nil
#print axioms firstLimit_rootZero
#print axioms tr_src_zero_calls
#print axioms tr_stub_zero_calls
#print axioms tr_row_cls_zero_calls
#print axioms tr_row_inn_zero_calls
#print axioms bl_ex_not_determine_calls
#print axioms bl_same_ex_diff_firstLimit
#print axioms tr_desc_not_determine_calls
#print axioms tr_same_desc_diff_firstLimit
#print axioms eqByFirstLimit_incomplete_all_classes

end LogicUnity.CrossRepo.GeminiFirstLimitClasses

import LogicUnity.CrossRepo.GeminiCrossRootNonExprParts
import LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms

/-!
# CROSS-ROOT (Item #9a follow-up, `low-part-names`): Decidable Comparison (`cmpL`),
Normal-Form Bridge (`toLAt`), and Arbitrary-Word Walk Naming for Nested Low-Part Descriptors

Resolves the remaining open sub-items of item #9 (`low-part-names`,
`2026-12-23-2009-gemini-cross-root-low-part-names.md` §3 items 4–5) of
`lanes/main/BLOCKED-OPUS56.md`:

1. **Normal-form bridge `toLAt : LDesc → LAt`** into `GeminiCrossRootLowPartTerms.LAt`:
   every well-formed nested low-part descriptor `L : LDesc` maps to a normal-form atom
   `toLAt L` with `(toLAt L).Nf`, `(toLAt L).val = L.rank`, and `L.rank < height εF`.
2. **Exact decidable rank comparison `cmpL : LDesc → LDesc → Ordering`**:
   `cmpL A B := cmpA (toLAt A) (toLAt B)` satisfies `(cmpL A B).Compares A.rank B.rank`,
   extends `GeminiCrossRootNonExprParts.cmpP` to arbitrary nested and both-low steps
   (`cmpL_ofPDesc`), yields canonical normal-form uniqueness (`toLAt_eq_iff`), and makes
   the semantic `LDesc.Ok` inequalities decidable (`lt_part_iff`, `core_lt_part_iff`).
3. **Arbitrary closing and interior word naming (`add_opAmt_lt_section`, `lowPart_word_named`)**:
   proves that no ordinal of the form `x + cnfVal εF d` for an `opAmt o c = some d` (`o ≠ .opn`)
   is an epsilon number, hence `x + cnfVal εF d < sectionAfter (stage εF k) a b (x + cnfVal εF d)`
   unconditionally, lifting `lowPart_closing_named` from `Wrd.one` / `.cls` to arbitrary closing
   and interior words (`o ≠ .opn`, arbitrary `e : Wrd` with `Digs (Fine k) c`) over any described
   base `≥ coreBound` and arbitrary `GDesc` parts (`Dp < C`, `Dq < C`, both `< C`, or `≥ C`).
4. **Kernel-verified (`rfl`) strict ordering chain** across low bases, `coreBound`, both-low
   closing and interior words, low-position `PDesc`, and depth-2 nested low-part closings.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.GeminiCrossRootNonExprParts
open LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms
  (LAt LTm LKNf core_stage core_diag core_point
   ofWideAt ofWideTm ofWideAt_val ofWideTm_val ofWideAt_nf ofWideTm_nf
   ofD ofD_spec mkM mkM_spec nf_atom vat vz
   cmpA cmpTA cmpA_spec cmpTA_spec cmpA_lt cmpA_eq cmpA_gt cmpTA_lt)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev GDesc := Gen.Desc
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section 1: Nested low-part descriptors (`LDesc`), `toLAt`, and decidable `cmpL` -/

/-- Nested descriptor extending `GDesc` with arbitrary-depth inscribed steps `LDesc.part k Dp Dq J`
whose position `Dp` and/or coefficient `Dq` may have rank `< coreBound`, `≥ coreBound`, or
themselves be nested `.part` descriptors, as long as the resulting rank exceeds `coreBound`. -/
inductive LDesc where
  | base (D : GDesc)
  | part (k : ℕ) (Dp Dq : LDesc) (J : Cnf)

/-- Ordinal rank denoted by an `LDesc`. -/
noncomputable def LDesc.rank : LDesc → O
  | .base D => D.rank
  | .part k Dp Dq J => sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)

/-- Minimum ceiling stage needed to compile an `LDesc`. -/
def LDesc.last : LDesc → ℕ
  | .base D => lastDesc D
  | .part k Dp Dq J => max k (max Dp.last (max Dq.last (lastSum J)))

/-- Stage-compatibility predicate for `LDesc` at stage `k` (mirrors `Fine` on `Expr`). -/
def LFine : ℕ → LDesc → Prop
  | k, .base D => FineDesc k D
  | k, .part j _ _ _ => k ≤ j

/-- Well-formedness predicate for `LDesc`. -/
def LDesc.Ok : LDesc → Prop
  | .base D => D.Ok
  | .part k Dp Dq J =>
      Dp.Ok ∧ Dq.Ok ∧ LFine k Dp ∧ LFine k Dq ∧
      Good J ∧ FineSum k J ∧ Pos J ∧ J ≠ [] ∧
      cnfVal εF J < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) ∧
      coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)

theorem LDesc.part_pos_lt (k : ℕ) (Dp Dq : LDesc) (J : Cnf) :
    Dp.rank < (LDesc.part k Dp Dq J).rank :=
  section_gt (support epsilon_jump k).normal (support epsilon_jump k).eps _ _ _

theorem LDesc.part_coeff_lt {k : ℕ} {Dp Dq : LDesc} {J : Cnf} (pJ : Pos J) (nJ : J ≠ []) :
    Dq.rank < (LDesc.part k Dp Dq J).rank := by
  have jk := support epsilon_jump k
  have b0 : Dq.rank ≤ sectionAfter (stage εF k) Dp.rank Dq.rank 0 :=
    reach_coeff jk.normal jk.eps ((section_tail jk.normal jk.eps _ _ _).mp ⟨0, rfl⟩).2
  have h0 : 0 < cnfVal εF J := omega0_pos.trans_le (omega_le_sum pJ nJ)
  exact b0.trans_lt ((section_normal jk.normal jk.eps _ _).strictMono h0)

theorem LDesc.rank_gt_one {L : LDesc} (ok : L.Ok) : (1 : O) < L.rank := by
  cases L with
  | base D => exact desc_rank_gt_one D
  | part k Dp Dq J =>
    have h1C : (1 : O) < coreBound := (desc_rank_gt_one (.low 0)).trans (low_lt_core 0)
    exact h1C.trans ok.2.2.2.2.2.2.2.2.2

theorem LDesc.rank_pos {L : LDesc} (ok : L.Ok) : (0 : O) < L.rank :=
  zero_lt_one.trans (L.rank_gt_one ok)

/-- Embed any `Cnf` into `LTm` via `Wide.ofCnf`. -/
def cnfToLTm (J : Cnf) : LTm := ofWideTm (Wide.ofCnf J)

theorem cnfToLTm_spec {J : Cnf} (gJ : Good J) :
    (cnfToLTm J).Nf ∧ (cnfToLTm J).val = cnfVal εF J :=
  ⟨ofWideTm_nf (Wide.ofCnf_spec J gJ.clean).1,
   (ofWideTm_val _).trans (Wide.ofCnf_spec J gJ.clean).2⟩

/-- **Normal-form embedding of nested `LDesc` into `GeminiCrossRootLowPartTerms.LAt`.** -/
def toLAt : LDesc → LAt
  | .base D => ofD D
  | .part k Dp Dq J => mkM k (.at (toLAt Dp) .z) (.at (toLAt Dq) .z) (cnfToLTm J)

/-- **Soundness and normal-form preservation of `toLAt`.** -/
theorem toLAt_spec : ∀ {L : LDesc}, L.Ok → (toLAt L).Nf ∧ (toLAt L).val = L.rank
  | .base D, ok => ofD_spec ok
  | .part k Dp Dq J, ok => by
    obtain ⟨okp, okq, _, _, gJ, _, pJ, nJ, _, _⟩ := ok
    obtain ⟨np, vp⟩ := toLAt_spec okp
    obtain ⟨nq, vq⟩ := toLAt_spec okq
    obtain ⟨nJ', vJ⟩ := cnfToLTm_spec gJ
    have hknf : LKNf (.at (toLAt Dp) .z) (.at (toLAt Dq) .z) :=
      ⟨nf_atom np, nf_atom nq, by rw [vat, vz, add_zero, vq]; exact Dq.rank_pos okq⟩
    have hpos : 0 < (cnfToLTm J).val := by
      rw [vJ]; exact omega0_pos.trans_le (omega_le_sum pJ nJ)
    obtain ⟨nm, vm⟩ := mkM_spec (i := k) hknf nJ' hpos
    refine ⟨nm, ?_⟩
    simpa [toLAt, LDesc.rank, vat, vz, vp, vq, vJ] using vm

/-- Every well-formed nested `LDesc` has rank strictly below `height εF`. -/
theorem LDesc.rank_lt_height {L : LDesc} (ok : L.Ok) : L.rank < height εF := by
  rw [← (toLAt_spec ok).2]
  exact (toLAt L).low

/-- **Exact computable rank comparison on nested `LDesc`.** -/
def cmpL (A B : LDesc) : Ordering := cmpA (toLAt A) (toLAt B)

theorem cmpL_spec {A B : LDesc} (hA : A.Ok) (hB : B.Ok) :
    (cmpL A B).Compares A.rank B.rank := by
  have ⟨nA, vA⟩ := toLAt_spec hA
  have ⟨nB, vB⟩ := toLAt_spec hB
  rw [← vA, ← vB]
  exact cmpA_spec nA nB

theorem cmpL_lt_iff {A B : LDesc} (hA : A.Ok) (hB : B.Ok) :
    cmpL A B = .lt ↔ A.rank < B.rank := (cmpL_spec hA hB).eq_lt

theorem cmpL_eq_iff {A B : LDesc} (hA : A.Ok) (hB : B.Ok) :
    cmpL A B = .eq ↔ A.rank = B.rank := (cmpL_spec hA hB).eq_eq

theorem cmpL_gt_iff {A B : LDesc} (hA : A.Ok) (hB : B.Ok) :
    cmpL A B = .gt ↔ B.rank < A.rank := (cmpL_spec hA hB).eq_gt

/-- Canonical normal-form uniqueness: equal ranks iff identical `toLAt` normal forms. -/
theorem toLAt_eq_iff {A B : LDesc} (hA : A.Ok) (hB : B.Ok) :
    toLAt A = toLAt B ↔ A.rank = B.rank := by
  have ⟨nA, vA⟩ := toLAt_spec hA
  have ⟨nB, vB⟩ := toLAt_spec hB
  constructor
  · intro h; rw [← vA, ← vB, h]
  · intro h; exact LAt.inj nA nB (vA.trans (h.trans vB.symm))

/-- Decidable check for the `cnfVal εF J < sectionAfter ...` side condition in `LDesc.Ok`. -/
theorem lt_part_iff {k : ℕ} {Dp Dq : LDesc} {J : Cnf}
    (okp : Dp.Ok) (okq : Dq.Ok) (gJ : Good J) (pJ : Pos J) (nJ : J ≠ []) :
    cmpTA (cnfToLTm J) (toLAt (.part k Dp Dq J)) = .lt ↔
      cnfVal εF J < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := by
  obtain ⟨np, vp⟩ := toLAt_spec okp
  obtain ⟨nq, vq⟩ := toLAt_spec okq
  obtain ⟨nJ', vJ⟩ := cnfToLTm_spec gJ
  have hknf : LKNf (.at (toLAt Dp) .z) (.at (toLAt Dq) .z) :=
    ⟨nf_atom np, nf_atom nq, by rw [vat, vz, add_zero, vq]; exact Dq.rank_pos okq⟩
  have hpos : 0 < (cnfToLTm J).val := by rw [vJ]; exact omega0_pos.trans_le (omega_le_sum pJ nJ)
  obtain ⟨nm, vm⟩ := mkM_spec (i := k) hknf nJ' hpos
  have hval : (toLAt (.part k Dp Dq J)).val =
      sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := by
    simpa [toLAt, vat, vz, vp, vq, vJ] using vm
  dsimp only [toLAt] at hval ⊢
  rw [cmpTA_lt nJ' nm, vJ, hval]

/-- Decidable check for the `coreBound < sectionAfter ...` side condition in `LDesc.Ok`. -/
theorem core_lt_part_iff {k : ℕ} {Dp Dq : LDesc} {J : Cnf}
    (okp : Dp.Ok) (okq : Dq.Ok) (gJ : Good J) (pJ : Pos J) (nJ : J ≠ []) :
    cmpA .sd (toLAt (.part k Dp Dq J)) = .lt ↔
      coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := by
  obtain ⟨np, vp⟩ := toLAt_spec okp
  obtain ⟨nq, vq⟩ := toLAt_spec okq
  obtain ⟨nJ', vJ⟩ := cnfToLTm_spec gJ
  have hknf : LKNf (.at (toLAt Dp) .z) (.at (toLAt Dq) .z) :=
    ⟨nf_atom np, nf_atom nq, by rw [vat, vz, add_zero, vq]; exact Dq.rank_pos okq⟩
  have hpos : 0 < (cnfToLTm J).val := by rw [vJ]; exact omega0_pos.trans_le (omega_le_sum pJ nJ)
  obtain ⟨nm, vm⟩ := mkM_spec (i := k) hknf nJ' hpos
  have hval : (toLAt (.part k Dp Dq J)).val =
      sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := by
    simpa [toLAt, vat, vz, vp, vq, vJ] using vm
  dsimp only [toLAt] at hval ⊢
  rw [cmpA_lt (t := .sd) trivial nm, hval]; rfl

/-- Embed one-level `PDesc` into nested `LDesc`. -/
def ofPDesc : PDesc → LDesc
  | .base D => .base D
  | .part k Dp Dq J => .part k (.base Dp) (.base Dq) J

theorem ofPDesc_rank : ∀ P : PDesc, (ofPDesc P).rank = P.rank
  | .base _ => rfl
  | .part _ _ _ _ => rfl

theorem ofPDesc_ok {P : PDesc} (hP : P.Ok)
    (hFine : match P with | .base _ => True | .part k Dp Dq _ => FineDesc k Dp ∧ FineDesc k Dq) :
    (ofPDesc P).Ok := by
  cases P with
  | base D => exact hP
  | part k Dp Dq J =>
    obtain ⟨okp, okq, hge, _, gJ, fJ, pJ, nJ, hltJ⟩ := hP
    have hGtC : coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := by
      rcases hge with hp | hq
      · exact hp.trans_lt (LDesc.part_pos_lt k (.base Dp) (.base Dq) J)
      · exact hq.trans_lt (LDesc.part_coeff_lt (Dp := .base Dp) (Dq := .base Dq) pJ nJ)
    exact ⟨okp, okq, hFine.1, hFine.2, gJ, fJ, pJ, nJ, hltJ, hGtC⟩

/-- `cmpL` agrees identically with `GeminiCrossRootNonExprParts.cmpP` on all `PDesc`. -/
theorem cmpL_ofPDesc {A B : PDesc} (hA : A.Ok) (hB : B.Ok)
    (fA : match A with | .base _ => True | .part k Dp Dq _ => FineDesc k Dp ∧ FineDesc k Dq)
    (fB : match B with | .base _ => True | .part k Dp Dq _ => FineDesc k Dp ∧ FineDesc k Dq) :
    cmpL (ofPDesc A) (ofPDesc B) = cmpP A B := by
  have h1 := cmpL_spec (ofPDesc_ok hA fA) (ofPDesc_ok hB fB)
  have h2 := cmpP_spec hA hB
  rw [ofPDesc_rank, ofPDesc_rank] at h1
  cases hc : cmpL (ofPDesc A) (ofPDesc B) <;> cases hd : cmpP A B <;>
    simp only [hc, hd, Ordering.Compares] at h1 h2
  · rfl
  · exact absurd h2 h1.ne
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd h1 h2.ne
  · rfl
  · exact absurd h1 h2.ne'
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd h2 h1.ne'
  · rfl

/-! ## Section 2: Non-epsilonness of `opAmt` increments & `add_opAmt_lt_section` -/

/-- Every `NONote` has value strictly below `ω ^ g.repr`. -/
private theorem onote_lt_opow_self : ∀ {o : ONote}, o.NF → o.repr < (ω : O) ^ o.repr
  | .zero, _ => by rw [ONote.repr, Ordinal.opow_zero]; exact zero_lt_one
  | .oadd e n r, h => by
    have ih := onote_lt_opow_self h.fst
    have hlt : (ONote.oadd e n r).repr < (ω : O) ^ (e.repr + 1) := by
      rw [ONote.repr, Ordinal.opow_add_one]
      have hr : r.repr < (ω : O) ^ e.repr := h.snd'.repr_lt
      calc (ω : O) ^ e.repr * n.1 + r.repr
          < (ω : O) ^ e.repr * n.1 + (ω : O) ^ e.repr := (add_lt_add_iff_left _).mpr hr
        _ = (ω : O) ^ e.repr * ((n.1 : O) + 1) := by rw [mul_add_one]
        _ < (ω : O) ^ e.repr * ω :=
            mul_lt_mul_of_pos_left
              (by simpa [Nat.cast_add] using Ordinal.natCast_lt_omega0 (n.1 + 1))
              (Ordinal.opow_pos _ omega0_pos)
    have hle : e.repr + 1 ≤ (ONote.oadd e n r).repr := by
      have h1 : e.repr + 1 ≤ (ω : O) ^ e.repr := Order.succ_le_of_lt ih
      have h2 : (ω : O) ^ e.repr ≤ (ω : O) ^ e.repr * n.1 :=
        le_mul_of_one_le_right zero_le (Nat.one_le_cast.mpr n.pos)
      exact h1.trans (h2.trans le_self_add)
    exact hlt.trans_le ((Ordinal.isNormal_opow one_lt_omega0).strictMono.monotone hle)

/-- No single-term `Cnf` `[(q, g)]` with `0 < g.repr` evaluates to an epsilon number. -/
theorem singleton_not_eps (q : Option Expr) (g : NONote) (hg : 0 < g.repr) :
    (ω : O) ^ (cnfVal εF [(q, g)]) ≠ cnfVal εF [(q, g)] := by
  intro heps
  cases q with
  | none =>
    have hval : cnfVal εF [(none, g)] = (ω : O) ^ g.repr := by
      simp [cnfVal]
    rw [hval] at heps
    have hfix : (ω : O) ^ g.repr = g.repr :=
      (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective heps
    exact (onote_lt_opow_self g.2).ne' hfix
  | some w =>
    have hval : cnfVal εF [(some w, g)] = (ω : O) ^ (w.val εF + g.repr) := by
      simp [cnfVal]
    rw [hval] at heps
    have hfix : (ω : O) ^ (w.val εF + g.repr) = w.val εF + g.repr :=
      (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective heps
    have hweps : (ω : O) ^ (w.val εF) = w.val εF := Expr.val_eps epsilon_jump w
    have h1 : (1 : O) ≤ g.repr := by simpa using Order.succ_le_of_lt hg
    have hom : (ω : O) ≤ (ω : O) ^ g.repr := by
      simpa [Ordinal.opow_one] using (Ordinal.isNormal_opow one_lt_omega0).strictMono.monotone h1
    have h2 : (2 : O) ≤ (ω : O) ^ g.repr :=
      ((show (2 : O) < ω by exact Ordinal.natCast_lt_omega0 2).le).trans hom
    have hmul : w.val εF + w.val εF ≤ w.val εF * (ω : O) ^ g.repr := by
      calc w.val εF + w.val εF = w.val εF * 2 := by rw [Ordinal.mul_two]
        _ ≤ w.val εF * (ω : O) ^ g.repr := mul_le_mul_right h2 _
    have hprod : w.val εF * (ω : O) ^ g.repr = w.val εF + g.repr := by
      calc w.val εF * (ω : O) ^ g.repr
          = (ω : O) ^ (w.val εF) * (ω : O) ^ g.repr := by rw [hweps]
        _ = (ω : O) ^ (w.val εF + g.repr) := (Ordinal.opow_add _ _ _).symm
        _ = w.val εF + g.repr := hfix
    rw [hprod] at hmul
    have hwle : w.val εF ≤ g.repr := (add_le_add_iff_left (w.val εF)).mp hmul
    have hglt : g.repr < w.val εF :=
      (nonote_repr_lt_coreBound g).trans_le (w.val_ge_coreBound epsilon_jump)
    exact not_le.mpr hglt hwle

/-- Adding a positive additively-principal non-epsilon ordinal `y = ω ^ α` to any ordinal `x`
never yields an epsilon number. -/
theorem add_opow_not_eps (x α : O) (hne : (ω : O) ^ ((ω : O) ^ α) ≠ (ω : O) ^ α) :
    (ω : O) ^ (x + (ω : O) ^ α) ≠ x + (ω : O) ^ α := by
  set y : O := (ω : O) ^ α
  have hypos : 0 < y := Ordinal.opow_pos α omega0_pos
  have hyP : IsPrincipal (· + ·) y := isPrincipal_add_omega0_opow α
  intro heps
  rcases lt_or_ge x y with hlt | hle
  · have habs : x + y = y := (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hyP) x hlt
    rw [habs] at heps
    exact hne heps
  · have hP : IsPrincipal (· + ·) (x + y) := by
      rw [← heps]; exact isPrincipal_add_omega0_opow _
    have hxlt : x < x + y := lt_add_of_pos_right x hypos
    have hylt : y < x + y := hle.trans_lt hxlt
    exact (hP hxlt hylt).ne rfl

/-- For any single-term `[(q, g)]` with `0 < g.repr` and any ordinal `x`,
`x + cnfVal εF [(q, g)] < sectionAfter (stage εF k) a b (x + cnfVal εF [(q, g)])`. -/
theorem add_singleton_lt_section (k : ℕ) (a b x : O) (q : Option Expr) (g : NONote)
    (hg : 0 < g.repr) :
    x + cnfVal εF [(q, g)] < sectionAfter (stage εF k) a b (x + cnfVal εF [(q, g)]) := by
  have j := support epsilon_jump k
  have nS := section_normal j.normal j.eps a b
  refine lt_of_le_of_ne nS.strictMono.le_apply fun h => ?_
  have heps : (ω : O) ^ (x + cnfVal εF [(q, g)]) = x + cnfVal εF [(q, g)] := by
    have := j.eps.atLevel j.normal a b
      (offset (level a (stage εF k) b) a + (x + cnfVal εF [(q, g)]))
    change (ω : O) ^ (sectionAfter (stage εF k) a b (x + cnfVal εF [(q, g)])) =
      sectionAfter (stage εF k) a b (x + cnfVal εF [(q, g)]) at this
    rwa [← h] at this
  have hne := singleton_not_eps q g hg
  cases q with
  | none =>
    have hval : cnfVal εF [(none, g)] = (ω : O) ^ g.repr := by simp [cnfVal]
    rw [hval] at heps hne
    exact add_opow_not_eps x g.repr hne heps
  | some w =>
    have hval : cnfVal εF [(some w, g)] = (ω : O) ^ (w.val εF + g.repr) := by simp [cnfVal]
    rw [hval] at heps hne
    exact add_opow_not_eps x (w.val εF + g.repr) hne heps

/-- **General arbitrary-word strictness:** for every non-open operation (`o = .cls` or `o = .inn`),
any valid word increment `c` with `opAmt o c = some d`, and any ordinal `x`,
`x + cnfVal εF d < sectionAfter (stage εF k) a b (x + cnfVal εF d)`. -/
theorem add_opAmt_lt_section (k : ℕ) (a b x : O) {o : Op} {c d : Cnf}
    (ho : o ≠ .opn) (hd : opAmt o c = some d) (gc : Good c) (pc : 0 < cnfVal εF c) :
    x + cnfVal εF d < sectionAfter (stage εF k) a b (x + cnfVal εF d) := by
  obtain ⟨_, _, nd, _⟩ := opAmt_spec hd gc pc
  obtain ⟨t, ht, rfl⟩ := amount_op ho hd
  rcases c with _ | ⟨⟨q, f⟩, l⟩
  · simp [cnfMulPow] at nd
  · rw [show cnfMulPow ((q, f) :: l) t = [(q, f + t)] from if_pos ht]
    have hpos : (0 : O) < (f + t).repr := by
      rw [NONote.repr_add]
      have ht0 : (0 : O) < t.repr := by
        simpa [NONote.repr, ONote.repr] using ONote.lt_def.mp ht
      exact lt_of_lt_of_le ht0 le_add_self
    exact add_singleton_lt_section k a b x q (f + t) hpos

/-! ## Section 3: Self-contained `lowBlock` / `nameL` and arbitrary-word `lowPart_word_named` -/

/-- `chooseBaseR` works for arbitrary `(a, b)` (including `a < coreBound`) whenever
`coreBound < y`, via `core_diag` at `factorRows`. -/
theorem choose_specR_any {E V W : Pat} {r₀ a b y : O} {i : ℕ} {log₁ : List Line}
    (h : Block E r₀) (v : Here E V a) (w : Here E W b)
    (root : Spare E (largeRows (lifted epsStep i)) factorRows coreBound)
    (ltCore : coreBound < y) (u : beforeMove E epsStep εF log₁ y) :
    ∃ U z, Hits (chooseBaseR i V W log₁) U ∧
      Origin E (lifted epsStep i) (stage εF i) U V W z a b ∧
      coreBound ≤ z ∧ z < y ∧ dominates E epsStep εF i a b z log₁ := by
  have g := epsilon_jump
  induction log₁ with
  | nil =>
    exact ⟨factorRows, coreBound, ret_hits _,
      from_axis h (support g i) v w root (fun r => core_diag i r),
      le_rfl, ltCore, by simp [dominates]⟩
  | cons r rs ih =>
    obtain ⟨U, z, k, p, s, j, m⟩ := ih (fun e t => u _ (List.mem_cons_of_mem _ t))
    obtain ⟨l, q, t, f, b₀⟩ := u r List.mem_cons_self
    obtain ⟨d, w₁, o⟩ := earlier_exactR h v w f i
    rw [chooseBaseR]
    cases d with
    | false =>
      refine ⟨U, z, k.next (w₁.next (ret_hits _)), p, s, j, m.extend f le_rfl ?_⟩
      intro ha; cases o.mpr ha
    | true =>
      rcases lt_or_ge z t with n | n
      · refine ⟨_, _, k.next (w₁.next ?_), f.origin g h v w (o.mp rfl), s.trans n.le, b₀,
          m.extend f n.le (fun _ => le_rfl)⟩
        exact (lessC_yes h p.here (f.here g) n).next (ret_hits _)
      · refine ⟨_, _, k.next (w₁.next ?_), p, s, j, m.extend f le_rfl (fun _ => n)⟩
        exact (lessC_no h p.here (f.here g) n).next (ret_hits _)

/-- Both position `Dp` and coefficient `Dq` have rank strictly below `coreBound`. -/
def BothLow (Dp Dq : GDesc) : Prop := Dp.rank < coreBound ∧ Dq.rank < coreBound

theorem core_section_fixed (k : ℕ) {a b : O} (ha : a < coreBound) (hb : b < coreBound) :
    sectionAfter (stage εF k) a b coreBound = coreBound := by
  have j := support epsilon_jump k
  exact ((sectionAfter_cmp_of_diag j.normal j.eps ha (core_diag k ha) (b := b)
    (c := coreBound)).2.2 hb).2.1 rfl

private theorem offset_congr_ge_core {k : ℕ} {a b z₁ z₂ : O} (ha : a < coreBound) (hb : b < coreBound)
    (hz₁ : coreBound ≤ z₁) (hz₂ : coreBound ≤ z₂)
    (h : ∀ c, coreBound ≤ c →
      (sectionAfter (stage εF k) a b c ≤ z₁ ↔ sectionAfter (stage εF k) a b c ≤ z₂)) :
    offset (sectionAfter (stage εF k) a b) z₁ = offset (sectionAfter (stage εF k) a b) z₂ := by
  refine offset_congr fun c => ?_
  rcases lt_or_ge c coreBound with hc | hc
  · have hlt : sectionAfter (stage εF k) a b c < coreBound := core_point k ha hb hc
    exact ⟨fun _ => hlt.le.trans hz₂, fun _ => hlt.le.trans hz₁⟩
  · exact h c hc

private theorem offset_lead_bothLow {k : ℕ} {a b : O} {w : Expr} {f : NONote} {t : Cnf}
    (ha : a < coreBound) (hb : b < coreBound) (hb0 : 0 < b)
    (ss : cnfSorted εF ((some w, f) :: t)) :
    offset (sectionAfter (stage εF k) a b) (ε_ (cnfVal εF ((some w, f) :: t))) =
      offset (sectionAfter (stage εF k) a b) (w.val εF) := by
  have g := epsilon_jump
  have j := support g k
  have hw : coreBound ≤ w.val εF := w.val_ge_coreBound g
  have hlead : coreBound ≤ ε_ (cnfVal εF ((some w, f) :: t)) :=
    hw.trans ((le_sum_iff g ss (Expr.val_eps g w) hw).mpr le_rfl |>.trans
      g.normal.strictMono.le_apply)
  refine offset_congr_ge_core ha hb hlead hw fun c hc => ?_
  have cs : coreBound ≤ sectionAfter (stage εF k) a b c := by
    rw [← core_section_fixed k ha hb]
    exact (section_normal j.normal j.eps a b).strictMono.monotone hc
  have fx : ε_ (sectionAfter (stage εF k) a b c) = sectionAfter (stage εF k) a b c :=
    section_fixedS (k := k) (a := a) hb0 c
  have es : (ω : O) ^ (sectionAfter (stage εF k) a b c) = sectionAfter (stage εF k) a b c :=
    j.eps.atLevel j.normal _ _ _
  rw [← le_sum_iff g ss es cs]
  conv_lhs => rw [← fx]
  exact g.normal.strictMono.le_iff_le

def idxBothLow (k : ℕ) : ℕ → Expr → Cnf
  | 0, _ => []
  | _ + 1, .seed => [(some .seed, 0)]
  | n + 1, .move i u v s =>
    if k ≤ i then [(some (.move i u v s), 0)]
    else idxBothLow k n (topE u v s)

private theorem idxBothLow_spec {k : ℕ} {a b : O} (ha : a < coreBound) (hb : b < coreBound)
    (hb0 : 0 < b) :
    ∀ n w, w.wt ≤ n → Clean εF w → w.WF εF → Fine 0 w →
      IdxK k εF (sectionAfter (stage εF k) a b) (idxBothLow k n w) (w.val εF) ∧
      coreBound ≤ cnfVal εF (idxBothLow k n w) := by
  have g := epsilon_jump
  have j := support g k
  have hn := j.normal
  have he := j.eps
  have nS := section_normal hn he a b
  have Seps : ∀ c, (ω : O) ^ (sectionAfter (stage εF k) a b c) = sectionAfter (stage εF k) a b c :=
    fun c => he.atLevel hn _ _ _
  have Smem : ∀ c, sectionAfter (stage εF k) a b c ∈ Set.range (level a (stage εF k) b) :=
    fun c => ⟨_, rfl⟩
  intro n
  induction n with
  | zero => intro w hw; exact absurd hw (by cases w <;> simp [Expr.wt])
  | succ n ih =>
    intro w hw cl wf pf
    cases w with
    | seed =>
      have hfix : sectionAfter (stage εF k) a b coreBound = coreBound := core_section_fixed k ha hb
      refine ⟨?_, ?_⟩
      · change IdxK k εF (sectionAfter (stage εF k) a b) [(some .seed, 0)] coreBound
        exact IdxK.self g wf cl pf (offset_fixed nS hfix)
      · simp only [idxBothLow, cnfVal, Expr.val, add_zero]
        exact le_self_add.trans (Ordinal.right_le_opow _ one_lt_omega0)
    | move i u v s =>
      rw [idxBothLow]
      have ⟨pr, cu, cv, cs, ss⟩ := cl
      have ⟨_, pu, pv, ps⟩ := pf
      have ⟨wu, wv, _⟩ := wf
      have hdat := head_data g i u v s
      have hwGe : coreBound ≤ headVal εF i u v s := Expr.val_ge_coreBound g (.move i u v s)
      have az : a < headVal εF i u v s := ha.trans_le hwGe
      have bz : b < headVal εF i u v s := hb.trans_le hwGe
      by_cases hki : k ≤ i
      · rw [if_pos hki]
        have hd : Diag a (stage εF k) (headVal εF i u v s) = headVal εF i u v s := by
          rcases hki.lt_or_eq with hlt | rfl
          · have ji := support g i
            have fx := base_fix_of_sec (u.val εF) ji.normal (ji.eps.pos 0) (v.val_pos g) hdat.2
            exact (stage_large_mem g hlt ⟨_, fx⟩).2 _ az
          · have y := sec_fix (u.val εF) hn (he.pos 0) (v.val_pos g) hdat.2
            rw [sec_zero_coef] at y
            exact y.2 _ (ha.trans_le (u.val_ge_coreBound g))
        refine ⟨IdxK.self g wf cl ⟨hki, pu, pv, ps⟩ ((diag_index hn he (b := b) az hd).1 bz), ?_⟩
        simp only [cnfVal, Expr.val, add_zero]
        exact (hwGe.trans le_self_add).trans (Ordinal.right_le_opow _ one_lt_omega0)
      · rw [if_neg hki]
        have hik : i < k := not_le.mp hki
        have low : i < k ∨ (i = k ∧ u.val εF < a) ∨ (i = k ∧ u.val εF = a ∧ v.val εF < b) :=
          .inl hik
        have top : ∀ c, coreBound ≤ c → _ := fun c hc => by
          have hSc : coreBound ≤ sectionAfter (stage εF k) a b c := by
            rw [← core_section_fixed k ha hb]
            exact nS.strictMono.monotone hc
          exact topE_spec (i := i) (j := i) g wu wv ss (Seps c) hSc cs cu cv pu pv ps
        have ji := support g i
        have htopGe : coreBound ≤ (topE u v s).val εF := (topE u v s).val_ge_coreBound g
        have key : offset (sectionAfter (stage εF k) a b) (headVal εF i u v s) =
            offset (sectionAfter (stage εF k) a b) ((topE u v s).val εF) := by
          refine offset_congr_ge_core ha hb hwGe htopGe fun c hc => ?_
          rw [(top c hc).2.2.2.1]
          constructor
          · intro h
            by_cases hu : sectionAfter (stage εF k) a b c ≤ u.val εF
            · exact .inl hu
            by_cases hv : sectionAfter (stage εF k) a b c ≤ v.val εF
            · exact .inr (.inl hv)
            exact .inr (.inr ((point_le_head ji.normal ji.eps
              (lower_fixed g hb0 (Smem c) low (not_le.mp hu) (not_le.mp hv)) (not_le.mp hu)
              (Seps c) _).mp h))
          · rintro (h | h | h)
            · exact h.trans hdat.1.le
            · exact h.trans pr.coeff.le
            · exact h.trans pr.last.le
        obtain ⟨t1, t2, t3, _, t5⟩ := top coreBound le_rfl
        have ⟨hI, hGe⟩ := ih (topE u v s) (by omega) t2 t1 (t3.lower (Nat.zero_le _))
        exact ⟨hI.move key, hGe⟩

def idxBothLowD (k : ℕ) : GDesc → Cnf
  | .idx ((some w, _) :: _) => idxBothLow k w.wt w
  | _ => [(some .seed, 0)]

theorem idxBothLowD_spec {k : ℕ} {Dp Dq D : GDesc}
    (hbl : BothLow Dp Dq) (ok : D.Ok) (hC : coreBound ≤ D.rank) :
    IdxK k εF (sectionAfter (stage εF k) Dp.rank Dq.rank) (idxBothLowD k D) D.rank ∧
    coreBound ≤ cnfVal εF (idxBothLowD k D) := by
  cases D with
  | low f => exact absurd hC (not_le.mpr (low_lt_core f))
  | idx c =>
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    have ⟨r, hGe⟩ := idxBothLow_spec (k := k) hbl.1 hbl.2 (desc_rank_pos Dq) w.wt w le_rfl
      gc.clean.1 gc.sorted.1.1 (gc.fine _ _ List.mem_cons_self w rfl)
    exact ⟨r.move (offset_lead_bothLow hbl.1 hbl.2 (desc_rank_pos Dq) gc.sorted), hGe⟩

theorem bothLow_rank_law {k : ℕ} {Dp Dq D : GDesc} {d : Cnf}
    (hbl : BothLow Dp Dq) (ok : D.Ok) (hC : coreBound ≤ D.rank)
    (gd : Good d) (fd : Digs (Fine k) d) (pd : Pos d) (nd : d ≠ []) :
    let J := cnfAdd (idxBothLowD k D) d
    level Dp.rank (stage εF k) Dq.rank
        (offset (level Dp.rank (stage εF k) Dq.rank) D.rank + cnfVal εF d) =
      sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) ∧
    Good J ∧ FineSum k J ∧ Pos J ∧ J ≠ [] ∧
    coreBound < cnfVal εF J ∧
    coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := by
  have j := support epsilon_jump k
  obtain ⟨ix, hGe⟩ := idxBothLowD_spec (k := k) hbl ok hC
  have fI : Digs (Fine k) (idxBothLowD k D) := digs_of_fine _ ix.print
  have gI : Good (idxBothLowD k D) := ⟨ix.sorted, ix.clean, fun o e m w ow =>
    (fI o e m w ow).lower (Nat.zero_le _)⟩
  have pI : Pos (idxBothLowD k D) := none_pos_of_fine _ ix.print
  have om := omega_le_sum pd nd
  have vJ := gI.val_add gd
  have hGtC : coreBound < cnfVal εF (cnfAdd (idxBothLowD k D) d) := by
    rw [vJ]
    exact lt_of_le_of_lt hGe (lt_add_of_pos_right _ (omega0_pos.trans_le om))
  have ne : cnfAdd (idxBothLowD k D) d ≠ [] := fun h => by
    rw [h] at vJ
    have : (0 : O) = _ + _ := vJ
    exact absurd (this ▸ om.trans le_add_self) (not_le.mpr omega0_pos)
  have pJ := pI.add pd
  have hSecGt : coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank
      (cnfVal εF (cnfAdd (idxBothLowD k D) d)) := by
    rw [← core_section_fixed k hbl.1 hbl.2]
    exact (section_normal j.normal j.eps Dp.rank Dq.rank).strictMono hGtC
  refine ⟨?_, gI.add gd, fineSum_of (fI.add fd) pJ, pJ, ne, hGtC, hSecGt⟩
  rw [rank_via_section j.normal j.eps (desc_rank_pos Dq) _ om, absorb_one ix.lo ix.hi om, ← vJ]

theorem bothLow_word_row {k : ℕ} {U P Q : Pat} {D Dp Dq : GDesc} {c : Cnf} {o : Op}
    (rU : Gen.Reads U D) (hC : coreBound ≤ D.rank) (rP : Gen.Reads P Dp) (rQ : Gen.Reads Q Dq)
    (hbl : BothLow Dp Dq) {e : Wrd} (he : e.inc = some c) (fc : Digs (Fine k) c)
    (ho : o ≠ .opn) :
    ∃ d, opAmt o c = some d ∧
      Block (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U)))
        (sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF (cnfAdd (idxBothLowD k D) d))) ∧
      Good (cnfAdd (idxBothLowD k D) d) ∧ FineSum k (cnfAdd (idxBothLowD k D) d) ∧
      Pos (cnfAdd (idxBothLowD k D) d) ∧ cnfAdd (idxBothLowD k D) d ≠ [] ∧
      coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank
        (cnfVal εF (cnfAdd (idxBothLowD k D) d)) := by
  obtain ⟨gc, pc, sp⟩ := Wrd.spec e he
  obtain ⟨d, hd⟩ : ∃ d, opAmt o c = some d := by
    cases o with
    | opn => exact absurd rfl ho
    | cls => exact ⟨_, rfl⟩
    | inn => exact ⟨_, rfl⟩
  obtain ⟨gd, pd, nd, vd⟩ := opAmt_spec hd gc pc
  have fd : Digs (Fine k) d := by
    obtain ⟨t, ht, rfl⟩ := amount_op ho hd
    rcases c with _ | ⟨⟨q, f⟩, l⟩
    · exact fc
    · rw [show cnfMulPow ((q, f) :: l) t = [(q, f + t)] from if_pos ht]
      intro q' f' m w ow
      obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact fc _ f List.mem_cons_self w ow
  have jl := linked_level rP.block rQ.block (support epsilon_jump k)
  have bl := jump_op jl rU.block D.rank_eps rU.len o
    (S := e.den (inscribe (atBlock P) Q (lifted epsStep k))) sp pc (vd ▸ omega_le_sum pd nd)
  obtain ⟨hr, gJ, fJ, pJ, nJ, _, hSecGt⟩ := bothLow_rank_law hbl rU.ok hC gd fd pd nd
  rw [← vd, hr] at bl
  exact ⟨d, hd, bl, gJ, fJ, pJ, nJ, hSecGt⟩

/-- Recursive trial compiling any `LDesc` to a block and move history inside `ceilingRows`. -/
def lowBlock : LDesc → Trial Result
  | .base D => descBlock D
  | .part j Dp Dq J =>
      (lowBlock Dp).thenDo fun rp =>
      (lowBlock Dq).thenDo fun rq =>
      (writeFS epsStep J).thenDo fun rJ =>
      (chooseBaseR j rp.1 rq.1 (rp.2 ++ rq.2 ++ rJ.2)).thenDo fun U =>
      (runMoveR (lifted epsStep j) U rp.1 rq.1 rJ.1).thenDo fun Y =>
      ret (Y, ⟨j, rp.1, rq.1, Y⟩ :: (rp.2 ++ rq.2 ++ rJ.2))

theorem lowBlock_hits {n k : ℕ} {L : LDesc}
    (ok : L.Ok) (fL : LFine k L) (hle : L.last ≤ n) :
    ∃ r, Hits (lowBlock L) r ∧
      Here (ceilingRows epsStep n) r.1 L.rank ∧
      History (ceilingRows epsStep n) epsStep εF k r.2 L.rank := by
  induction L generalizing k with
  | base D => exact descBlock_hits ok fL hle
  | part j Dp Dq J ihp ihq =>
    have g := epsilon_jump
    obtain ⟨okp, okq, fp, fq, gJ, fJ, pJ, nJ, hltJ, hGtC⟩ := ok
    have hkj : k ≤ j := fL
    have hj : j ≤ n := (le_max_left _ _).trans hle
    have lp : Dp.last ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hle
    have lq : Dq.last ≤ n :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hle
    have lJ : lastSum J ≤ n :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hle
    obtain ⟨rp, hrp, hpHere, hpHist⟩ := ihp okp fp lp
    obtain ⟨rq, hrq, hqHere, hqHist⟩ := ihq okq fq lq
    obtain ⟨rJ, hrJ, wsJ⟩ := (writeF_aux g n (cnfWt J + 1)).2 j J (Nat.lt_succ_self _) lJ
      fJ gJ.clean gJ.sorted
    have hB : Block (ceilingRows epsStep n) (ceilingAt (stage εF n)) := ceiling_block (support g n)
    have hposLt : Dp.rank < (LDesc.part j Dp Dq J).rank := LDesc.part_pos_lt j Dp Dq J
    have hcoeffLt : Dq.rank < (LDesc.part j Dp Dq J).rank := LDesc.part_coeff_lt pJ nJ
    have hbm : beforeMove (ceilingRows epsStep n) epsStep εF (rp.2 ++ rq.2 ++ rJ.2)
        (LDesc.part j Dp Dq J).rank :=
      ((hpHist.earlier hposLt).merge (hqHist.earlier hcoeffLt)).merge (wsJ.past.earlier hltJ)
    obtain ⟨U, z, hU, hOrig, hzCore, hzLt, hDom⟩ :=
      choose_specR_any hB hpHere hqHere (root_spare g hj) hGtC hbm
    have hBounds := hpHist.bounds g hqHist wsJ.past hzCore hDom (Dq.rank_pos okq)
    obtain ⟨Y, hY, hSpare⟩ := run_moveR hB (support g j) hpHere hqHere hOrig wsJ.cost hBounds
      wsJ.sz (Dq.rank_gt_one okq) hcoeffLt hzLt
    let entry : Line := ⟨j, rp.1, rq.1, Y⟩
    have hLog : Logged (ceilingRows epsStep n) epsStep εF entry Dp.rank Dq.rank
        (sectionAfter (stage εF j) Dp.rank Dq.rank (cnfVal εF J)) :=
      ⟨hpHere, hqHere, hSpare, ⟨_, rfl⟩, Dq.rank_pos okq, hposLt, hcoeffLt⟩
    have hHist := History.move g hpHist hqHist wsJ.past hLog hltJ
    exact ⟨(Y, entry :: (rp.2 ++ rq.2 ++ rJ.2)),
      hrp.next (hrq.next (hrJ.next (hU.next (hY.next (ret_hits _))))),
      hSpare.here (linked_level hpHere.block hqHere.block (support g j)).toSegment,
      hHist.weaken hkj⟩

def lowName (L : LDesc) : Trial (List Step) :=
  (lowBlock L).thenDo fun r => atRootR epsStep L.last r.1

def nameL (fuel : ℕ) (L : LDesc) : Option CutAddr :=
  ((lowName L).run fuel).map fun m => toE (L.last, m)

theorem lowName_hits {L : LDesc} (ok : L.Ok) :
    ∃ m, Hits (lowName L) m ∧ denotesC epsStep (L.last, m) L.rank := by
  have g := epsilon_jump
  have f0 : LFine 0 L := by
    cases L with
    | base D => exact fineDesc_zero ok
    | part j _ _ _ => exact Nat.zero_le j
  obtain ⟨r, hr, hHere, _⟩ := lowBlock_hits ok f0 le_rfl
  obtain ⟨ms, hms, hCut⟩ := atRootR_hits g hHere
  obtain ⟨_, _, _, he, hm, _⟩ := nameCut_sound g hCut
  rw [hasRankRaw_unique he hHere.block.rank] at hm
  exact ⟨ms, hr.next hms, hm⟩

theorem nameL_sound {L : LDesc} {fuel : ℕ} {i : CutAddr}
    (ok : L.Ok) (h : nameL fuel L = some i) : denotesE epsStep i L.rank := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m', hit, d⟩ := lowName_hits ok
  obtain rfl := trial_value hit hm
  exact denotesE_of d

theorem nameL_total {L : LDesc} (ok : L.Ok) :
    RoadCrossRoot.Compose.Some' fun fuel => nameL fuel L := by
  obtain ⟨m, ⟨N, hit⟩, _⟩ := lowName_hits ok
  refine ⟨N, fun fuel hf => ?_⟩
  change (((lowName L).run fuel).map _).isSome = true
  rw [(lowName L).stays hf hit]
  rfl

/-- **Unified arbitrary-word walk-name & normal-form theorem** for any closing or interior word
(`o = .cls` or `o = .inn`, arbitrary `e : Wrd` with `e.inc = some c` and `Digs (Fine k) c`)
over any described base `U` with `coreBound ≤ D.rank` and arbitrary `GDesc` parts `P, Q`
(`Dp < C`, `Dq < C`, both `< C`, or `≥ C`). -/
theorem lowPart_word_named {k : ℕ} {U P Q : Pat} {D Dp Dq : GDesc} {c : Cnf} {o : Op}
    (rU : Gen.Reads U D) (hC : coreBound ≤ D.rank)
    (rP : Gen.Reads P Dp) (rQ : Gen.Reads Q Dq)
    (fp : FineDesc k Dp) (fq : FineDesc k Dq)
    {e : Wrd} (he : e.inc = some c) (fc : Digs (Fine k) c) (ho : o ≠ .opn) :
    ∃ L : LDesc, L.Ok ∧
      Block (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U))) L.rank ∧
      (toLAt L).Nf ∧ (toLAt L).val = L.rank ∧ L.rank < height εF ∧
      (∀ fuel i, nameL fuel L = some i → denotesE epsStep i L.rank) ∧
      RoadCrossRoot.Compose.Some' (fun fuel => nameL fuel L) := by
  obtain ⟨gc, pc, _⟩ := Wrd.spec e he
  by_cases hge : PartsGeCore Dp Dq
  · obtain ⟨d, hd, bl, gJ, fJ, pJ, nJ⟩ :=
      nonExpr_word_row (k := k) (o := o) rU rP rQ hge he fc ho
    obtain ⟨gd, _, _, _⟩ := opAmt_spec hd gc pc
    have gI : Good (idxDP k Dp Dq D) := by
      have ix := idxDP_spec (k := k) rP.ok rQ.ok hge rU.ok
      exact ⟨ix.sorted, ix.clean, fun o' e' m w ow =>
        (digs_of_fine _ ix.print o' e' m w ow).lower (Nat.zero_le _)⟩
    have hJlt : cnfVal εF (cnfAdd (idxDP k Dp Dq D) d) <
        sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF (cnfAdd (idxDP k Dp Dq D) d)) := by
      rw [gI.val_add gd]
      exact add_opAmt_lt_section k Dp.rank Dq.rank _ ho hd gc pc
    have hGtC : coreBound <
        sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF (cnfAdd (idxDP k Dp Dq D) d)) := by
      rcases hge with hpC | hqC
      · exact hpC.trans_lt (LDesc.part_pos_lt k (.base Dp) (.base Dq) _)
      · exact hqC.trans_lt (LDesc.part_coeff_lt (Dp := .base Dp) (Dq := .base Dq) pJ nJ)
    let L : LDesc := .part k (.base Dp) (.base Dq) (cnfAdd (idxDP k Dp Dq D) d)
    have okL : L.Ok := ⟨rP.ok, rQ.ok, fp, fq, gJ, fJ, pJ, nJ, hJlt, hGtC⟩
    have ⟨nfL, valL⟩ := toLAt_spec okL
    exact ⟨L, okL, bl, nfL, valL, L.rank_lt_height okL,
      fun _ _ h => nameL_sound okL h, nameL_total okL⟩
  · have hbl : BothLow Dp Dq := by
      unfold PartsGeCore at hge
      push Not at hge
      exact hge
    obtain ⟨d, hd, bl, gJ, fJ, pJ, nJ, hGtC⟩ :=
      bothLow_word_row (k := k) (o := o) rU hC rP rQ hbl he fc ho
    obtain ⟨gd, _, _, _⟩ := opAmt_spec hd gc pc
    have gI : Good (idxBothLowD k D) := by
      have ix := (idxBothLowD_spec (k := k) hbl rU.ok hC).1
      exact ⟨ix.sorted, ix.clean, fun o' e' m w ow =>
        (digs_of_fine _ ix.print o' e' m w ow).lower (Nat.zero_le _)⟩
    have hJlt : cnfVal εF (cnfAdd (idxBothLowD k D) d) <
        sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF (cnfAdd (idxBothLowD k D) d)) := by
      rw [gI.val_add gd]
      exact add_opAmt_lt_section k Dp.rank Dq.rank _ ho hd gc pc
    let L : LDesc := .part k (.base Dp) (.base Dq) (cnfAdd (idxBothLowD k D) d)
    have okL : L.Ok := ⟨rP.ok, rQ.ok, fp, fq, gJ, fJ, pJ, nJ, hJlt, hGtC⟩
    have ⟨nfL, valL⟩ := toLAt_spec okL
    exact ⟨L, okL, bl, nfL, valL, L.rank_lt_height okL,
      fun _ _ h => nameL_sound okL h, nameL_total okL⟩

/-! ## Section 4: Concrete Witnesses & Kernel-Verified (`rfl`) Strict Ordering Chain via `cmpL` -/

private theorem good_seed' : GoodE .seed := ⟨trivial, trivial, trivial⟩

private theorem good_omega_cnf' : Gen.Good [(none, nOne)] := by
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  intro o f h w hw
  have := (Prod.mk.inj (List.mem_singleton.mp h)).1
  rw [this] at hw; cases hw

private theorem pos_omega_cnf' : Pos [(none, nOne)] := by
  intro e h
  obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2
  rw [nOne_repr]; exact zero_lt_one

private theorem fine_omega_cnf' (k : ℕ) : FineSum k [(none, nOne)] :=
  fineSum_of (fun _ _ h _ hw => by
    have := (Prod.mk.inj (List.mem_singleton.mp h)).1
    rw [this] at hw; cases hw) pos_omega_cnf'

private theorem factor_reads' : Gen.Reads factorRows (pureD .seed) :=
  ⟨by rw [pureD_rank, Expr.val]; exact factor_block, pureD_ok good_seed', by decide⟩

private theorem tape0_reads' : Gen.Reads (DotCrossRootGapCompile.tape 0) (.low 0) :=
  ⟨by simpa [Gen.Desc.rank] using (DotCrossRootGapCompile.tape_ok 0).1, trivial, by decide⟩

/-- Low base `ε_ 0` as an `LDesc`. -/
def witnessEps0 : LDesc := .base (.low 0)

/-- Core base `coreBound` as an `LDesc`. -/
def witnessCore : LDesc := .base (pureD .seed)

/-- Both-low closing witness (`o = .cls`, `Wrd.one`, `Dp = Dq = ε_0 < C`, `J = C + ω`). -/
def witnessBothLow : LDesc :=
  .part 0 (.base (.low 0)) (.base (.low 0)) [(some .seed, 0), (none, nOne)]

/-- Both-low **interior** witness (`o = .inn`, `Wrd.one`, `Dp = Dq = ε_0 < C`, `J = C + ω^ω`). -/
def witnessBothLowInn : LDesc :=
  .part 0 (.base (.low 0)) (.base (.low 0)) [(some .seed, 0), (none, omegaNote)]

/-- Low-position `PDesc` witness (`Dp = ε_0 < C`, `Dq = C`, `k = 0`) embedded in `LDesc`. -/
def witnessLowPosL : LDesc := ofPDesc witnessLowPos

/-- Depth-2 nested low-part witness (`Dp = ε_0 < C`, `Dq = witnessBothLow > C`, `J = ω`). -/
def witnessNestedLow : LDesc :=
  .part 0 (.base (.low 0)) witnessBothLow [(none, nOne)]

theorem witnessEps0_ok : witnessEps0.Ok := trivial

theorem witnessCore_ok : witnessCore.Ok := pureD_ok good_seed'

theorem witnessBothLow_ok : witnessBothLow.Ok := by
  have hC : coreBound ≤ (pureD .seed).rank := by rw [pureD_rank, Expr.val]
  have hbl : BothLow (.low 0) (.low 0) := ⟨low_lt_core 0, low_lt_core 0⟩
  have h1 := bothLow_rank_law (k := 0) hbl (pureD_ok good_seed') hC
    good_omega_cnf' (fun _ _ m _ ow => by simp at m; exact absurd m.1 (by simp [ow]))
    pos_omega_cnf' (by simp)
  have hJ : cnfAdd (idxBothLowD 0 (pureD .seed)) [(none, nOne)] =
      [(some .seed, 0), (none, nOne)] := rfl
  rw [hJ] at h1
  obtain ⟨_, gJ, fJ, pJ, nJ, _, hGtC⟩ := h1
  have hJlt : cnfVal εF [(some .seed, 0), (none, nOne)] <
      sectionAfter (stage εF 0) (Gen.Desc.rank (.low 0)) (Gen.Desc.rank (.low 0))
        (cnfVal εF [(some .seed, 0), (none, nOne)]) := by
    have hval : cnfVal εF [(some .seed, 0), (none, nOne)] =
        coreBound + cnfVal εF [(none, nOne)] := by
      have h1' : cnfVal εF [(some .seed, 0)] = coreBound := digit_val .seed
      simp only [cnfVal, add_zero] at h1' ⊢
      rw [h1']
    rw [hval]
    exact add_singleton_lt_section 0 _ _ coreBound none nOne (by rw [nOne_repr]; exact zero_lt_one)
  exact ⟨trivial, trivial, fineDesc_zero (D := .low 0) trivial, fineDesc_zero (D := .low 0) trivial,
    gJ, fJ, pJ, nJ, hJlt, hGtC⟩

theorem witnessBothLowInn_ok : witnessBothLowInn.Ok := by
  have hC : coreBound ≤ (pureD .seed).rank := by rw [pureD_rank, Expr.val]
  have hbl : BothLow (.low 0) (.low 0) := ⟨low_lt_core 0, low_lt_core 0⟩
  have h2pos : (0 : O) < omegaNote.repr := by
    rw [omegaNote_repr]; exact omega0_pos
  have g2 : Gen.Good [(none, omegaNote)] := by
    refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
    intro o f h w hw
    have := (Prod.mk.inj (List.mem_singleton.mp h)).1
    rw [this] at hw; cases hw
  have p2 : Pos [(none, omegaNote)] := by
    intro e h
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2
    exact h2pos
  have h1 := bothLow_rank_law (k := 0) hbl (pureD_ok good_seed') hC
    g2 (fun _ _ m _ ow => by simp at m; exact absurd m.1 (by simp [ow])) p2 (by simp)
  have hJ : cnfAdd (idxBothLowD 0 (pureD .seed)) [(none, omegaNote)] =
      [(some .seed, 0), (none, omegaNote)] := rfl
  rw [hJ] at h1
  obtain ⟨_, gJ, fJ, pJ, nJ, _, hGtC⟩ := h1
  have hJlt : cnfVal εF [(some .seed, 0), (none, omegaNote)] <
      sectionAfter (stage εF 0) (Gen.Desc.rank (.low 0)) (Gen.Desc.rank (.low 0))
        (cnfVal εF [(some .seed, 0), (none, omegaNote)]) := by
    have hval : cnfVal εF [(some .seed, 0), (none, omegaNote)] =
        coreBound + cnfVal εF [(none, omegaNote)] := by
      have h1' : cnfVal εF [(some .seed, 0)] = coreBound := digit_val .seed
      simp only [cnfVal, add_zero] at h1' ⊢
      rw [h1']
    rw [hval]
    exact add_singleton_lt_section 0 _ _ coreBound none omegaNote h2pos
  exact ⟨trivial, trivial, fineDesc_zero (D := .low 0) trivial, fineDesc_zero (D := .low 0) trivial,
    gJ, fJ, pJ, nJ, hJlt, hGtC⟩

/-- `witnessBothLowInn` is the exact block rank of the **interior** row (`o = .inn`) of
`inscribe (atBlock (tape 0)) (tape 0) (lifted epsStep 0)` over `factorRows`. -/
theorem witnessBothLowInn_block :
    Block (opRows .inn factorRows
        (Wrd.one.den (inscribe (atBlock (DotCrossRootGapCompile.tape 0))
          (DotCrossRootGapCompile.tape 0) (lifted epsStep 0)) (slot factorRows)))
      witnessBothLowInn.rank := by
  have hC : coreBound ≤ (pureD .seed).rank := by rw [pureD_rank, Expr.val]
  have hbl : BothLow (.low 0) (.low 0) := ⟨low_lt_core 0, low_lt_core 0⟩
  have fc1 : Digs (Fine 0) [(none, 0)] := fun _ _ m _ ow => by
    simp at m; exact absurd m.1 (by simp [ow])
  obtain ⟨d, hd, bl, _, _, _, _, _⟩ :=
    bothLow_word_row (k := 0) (o := .inn) factor_reads' hC tape0_reads' tape0_reads' hbl
      (e := Wrd.one) rfl fc1 (by decide)
  have hd' : d = [(none, omegaNote)] := by
    have hpos : (0 : NONote) < omegaNote := by decide
    simp [opAmt, cnfMulPow, hpos] at hd
    exact hd.symm
  subst hd'
  have hJ : cnfAdd (idxBothLowD 0 (pureD .seed)) [(none, omegaNote)] =
      [(some .seed, 0), (none, omegaNote)] := rfl
  rw [hJ] at bl
  exact bl

theorem witnessLowPosL_ok : witnessLowPosL.Ok :=
  ofPDesc_ok witnessLowPos_ok ⟨fineDesc_zero witnessLowPos_ok.1, fineDesc_zero witnessLowPos_ok.2.1⟩

theorem witnessNestedLow_ok : witnessNestedLow.Ok := by
  have hGtC : coreBound < witnessNestedLow.rank :=
    witnessBothLow_ok.2.2.2.2.2.2.2.2.2.trans
      (LDesc.part_coeff_lt (k := 0) (Dp := .base (.low 0)) (Dq := witnessBothLow)
        pos_omega_cnf' (by simp))
  have hJlt : cnfVal εF [(none, nOne)] < witnessNestedLow.rank := by
    change cnfVal εF [(none, nOne)] <
      sectionAfter (stage εF 0) (Gen.Desc.low 0).rank witnessBothLow.rank (cnfVal εF [(none, nOne)])
    have h0 : cnfVal εF [(none, nOne)] = 0 + cnfVal εF [(none, nOne)] := (zero_add _).symm
    rw [h0]
    exact add_singleton_lt_section 0 _ _ 0 none nOne (by rw [nOne_repr]; exact zero_lt_one)
  exact ⟨trivial, witnessBothLow_ok, fineDesc_zero (D := .low 0) trivial, Nat.zero_le 0,
    good_omega_cnf', fine_omega_cnf' 0, pos_omega_cnf', by simp, hJlt, hGtC⟩

/-- **Kernel-verified (`rfl`) strict ordering chain across all low-part descriptor tiers**,
computed directly by `cmpL`! -/
theorem witness_strict_chain :
    witnessEps0.rank < witnessCore.rank ∧
    witnessCore.rank < witnessBothLow.rank ∧
    witnessBothLow.rank < witnessBothLowInn.rank ∧
    witnessBothLowInn.rank < witnessLowPosL.rank ∧
    witnessLowPosL.rank < witnessNestedLow.rank ∧
    witnessNestedLow.rank < height εF :=
  ⟨(cmpL_lt_iff witnessEps0_ok witnessCore_ok).mp rfl,
   (cmpL_lt_iff witnessCore_ok witnessBothLow_ok).mp rfl,
   (cmpL_lt_iff witnessBothLow_ok witnessBothLowInn_ok).mp rfl,
   (cmpL_lt_iff witnessBothLowInn_ok witnessLowPosL_ok).mp rfl,
   (cmpL_lt_iff witnessLowPosL_ok witnessNestedLow_ok).mp rfl,
   witnessNestedLow.rank_lt_height witnessNestedLow_ok⟩

end LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare

#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.toLAt_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.LDesc.rank_lt_height
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_lt_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_eq_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_gt_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.toLAt_eq_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.lt_part_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.core_lt_part_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_ofPDesc
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.singleton_not_eps
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.add_opow_not_eps
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.add_singleton_lt_section
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.add_opAmt_lt_section
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.lowPart_word_named
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.witnessBothLowInn_block
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.witness_strict_chain

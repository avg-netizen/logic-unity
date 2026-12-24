import LogicUnity.CrossRepo.GeminiCrossRootNonExprParts
import LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms

/-!
# CROSS-ROOT (Item #9a follow-up, `low-part-names`): Full Recursive Closure of
Low-Part Naming (`MDesc` / `MCnf`) Under Arbitrary Closing and Interior Words

Resolves the remaining open sub-item of `BLOCKED-OPUS56.md` item #9 (`low-part-names`,
`2026-12-24-0208-gemini-cross-root-low-part-compare.md` §2 item 3):

1. **Mutually recursive nested low-part descriptors & CNF sums (`MDesc`, `MCnf`)**:
   extends `LDesc` so that the index `J` of an inscribed-step closing `.part k Dp Dq J`
   may itself contain arbitrary nested `MDesc` atoms (`≥ coreBound`) as summands.
2. **Normal-form embedding `(toLAt, toLTm)` & exact decidable comparison `(cmpM, cmpMC)`**:
   embeds every valid `(MDesc, MCnf)` into normal-form `(LAt, LTm)` of
   `GeminiCrossRootLowPartTerms`, yielding `M.rank_eps`, `M.rank < height εF`,
   canonical uniqueness `toLAt_eq_iff`, exact decidable `cmpM` / `cmpMC`, and
   exact CNF addition `MCnf.add`.
3. **Exact relative index `(idM, idMC)` via `idA_spec`**:
   mirrors `GeminiCrossRootLowPartTerms.(idA, idT)` directly on `(MDesc, MCnf)`,
   proving `toLTm (idM k Mp Mq M₀) = idA k p q (toLAt M₀)` and inheriting `LNear`,
   `MCnf.Ok`, and `MFineSum k` automatically without case-splitting on `PartsGeCore` vs `BothLow`.
4. **Mutual runnable block & chain-name compiler (`mBlock`, `mWrite`, `nameM`)**:
   proves `mBlock` yields full `Recorded` whenever `coreBound ≤ M.rank` (both for
   `descBlock (.idx c)` and for `MDesc.part`), `mWrite` yields `Written` for arbitrary
   nested `MCnf`, and `nameM : ℕ → MDesc → Option CutAddr` is sound and total on all `M.Ok`.
5. **Full recursive closure (`mPart_word_named`) & nested-index witness**:
   proves that applying any closing or interior word (`o ≠ .opn`, arbitrary `e : Wrd`)
   over **any** `MReads`-realized `MDesc` base (`≥ coreBound`) and **any** `MReads`-realized
   `MDesc` parts `Mp, Mq` yields an `MReads`-realized `MDesc` (ready to be fed back in at
   arbitrary depth), together with a concrete stage-0-over-stage-1 nested-index witness
   (unrepresentable in `LDesc`) and a kernel-verified (`rfl`) strict ordering chain.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure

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
  (LAt LTm LKNf LKLe lkltB lklt_iff
   core_stage core_diag core_point
   ofWideAt ofWideTm ofWideAt_val ofWideTm_val ofWideAt_nf ofWideTm_nf
   ofD ofD_spec noteO noteO_spec mkM mkM_spec nf_atom vat vz vpw nz_z
   cmpA cmpTA cmpT cmpA_spec cmpTA_spec cmpT_spec
   cmpA_lt cmpA_eq cmpA_gt cmpTA_lt cmpTA_eq cmpT_lt cmpT_eq cmpT_gt
   idA idT idA_spec idT_spec LNear tmax)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev GDesc := Gen.Desc
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section 1: Mutual `MDesc` and `MCnf` -/

mutual
  /-- Full nested low-part descriptors closed under arbitrary closing/interior words. -/
  inductive MDesc : Type where
    | base (D : GDesc) : MDesc
    | part (k : ℕ) (Dp Dq : MDesc) (J : MCnf) : MDesc

  /-- Cantor-normal-form sums whose atoms may be arbitrary nested `MDesc`s (`≥ coreBound`). -/
  inductive MCnf : Type where
    | nil : MCnf
    | cons (q : Option MDesc) (f : NONote) (r : MCnf) : MCnf
end

mutual
  noncomputable def MDesc.rank : MDesc → O
    | .base D => D.rank
    | .part k Dp Dq J => sectionAfter (stage εF k) Dp.rank Dq.rank J.val

  noncomputable def MCnf.val : MCnf → O
    | .nil => 0
    | .cons none f r => (ω : O) ^ f.repr + r.val
    | .cons (some u) f r => (ω : O) ^ (u.rank + f.repr) + r.val
end

noncomputable def mExp : Option MDesc → NONote → O
  | none, f => f.repr
  | some u, f => u.rank + f.repr

theorem MCnf.val_cons (q : Option MDesc) (f : NONote) (r : MCnf) :
    (MCnf.cons q f r).val = (ω : O) ^ mExp q f + r.val := by
  cases q <;> rfl

mutual
  def MDesc.last : MDesc → ℕ
    | .base D => lastDesc D
    | .part k Dp Dq J => max k (max Dp.last (max Dq.last J.last))

  def MCnf.last : MCnf → ℕ
    | .nil => 0
    | .cons none _ r => r.last
    | .cons (some u) _ r => max u.last r.last
end

mutual
  def MFine : ℕ → MDesc → Prop
    | k, .base D => FineDesc k D
    | k, .part j _ _ _ => k ≤ j

  def MFineSum : ℕ → MCnf → Prop
    | _, .nil => True
    | k, .cons none f r => 0 < f.repr ∧ MFineSum k r
    | k, .cons (some u) _ r => MFine k u ∧ coreBound ≤ u.rank ∧ MFineSum k r
end

mutual
  def MDesc.Ok : MDesc → Prop
    | .base D => D.Ok
    | .part k Dp Dq J =>
        Dp.Ok ∧ Dq.Ok ∧ MFine k Dp ∧ MFine k Dq ∧
        J.Ok ∧ MFineSum k J ∧
        Dq.rank < sectionAfter (stage εF k) Dp.rank Dq.rank J.val ∧
        J.val < sectionAfter (stage εF k) Dp.rank Dq.rank J.val ∧
        coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank J.val

  def MCnf.Ok : MCnf → Prop
    | .nil => True
    | .cons none f r => r.Ok ∧ 0 < f.repr ∧ r.val < (ω : O) ^ (f.repr + 1)
    | .cons (some u) f r =>
        u.Ok ∧ coreBound ≤ u.rank ∧ MFine 0 u ∧ r.Ok ∧
        r.val < (ω : O) ^ (u.rank + f.repr + 1)
end

theorem MFine.lower {k j : ℕ} {M : MDesc} (h : MFine j M) (hk : k ≤ j) : MFine k M := by
  cases M with
  | base D =>
    cases D with
    | low _ => trivial
    | idx c =>
      exact fineSum_of (fun o e m w ow => (digs_of_fine _ h o e m w ow).lower hk)
        (none_pos_of_fine _ h)
  | part i _ _ _ => exact hk.trans h

theorem MFineSum.lower {k j : ℕ} : ∀ {J : MCnf}, MFineSum j J → k ≤ j → MFineSum k J
  | .nil, _, _ => trivial
  | .cons none _ _, h, hk => ⟨h.1, MFineSum.lower h.2 hk⟩
  | .cons (some _) _ _, h, hk => ⟨h.1.lower hk, h.2.1, MFineSum.lower h.2.2 hk⟩

theorem mfine_zero {M : MDesc} (ok : M.Ok) : MFine 0 M := by
  cases M with
  | base D => exact fineDesc_zero ok
  | part j _ _ _ => exact Nat.zero_le j

theorem MCnf.omega_le_val {J : MCnf} (ok : J.Ok) (ne : J ≠ .nil) : ω ≤ J.val := by
  cases J with
  | nil => exact absurd rfl ne
  | cons q f r =>
    cases q with
    | none =>
      rw [MCnf.val]
      have h1 : (1 : O) ≤ f.repr := by simpa using Order.succ_le_of_lt ok.2.1
      exact ((opow_one (ω : O)).symm.trans_le (opow_le_opow_right omega0_pos h1)).trans le_self_add
    | some u =>
      rw [MCnf.val]
      have h1 : (1 : O) ≤ u.rank + f.repr :=
        ((desc_rank_gt_one (.low 0)).trans (low_lt_core 0)).le.trans (ok.2.1.trans le_self_add)
      exact ((opow_one (ω : O)).symm.trans_le (opow_le_opow_right omega0_pos h1)).trans le_self_add

theorem MDesc.part_pos_lt (k : ℕ) (Dp Dq : MDesc) (J : MCnf) :
    Dp.rank < (MDesc.part k Dp Dq J).rank :=
  section_gt (support epsilon_jump k).normal (support epsilon_jump k).eps _ _ _

theorem MDesc.part_coeff_lt {k : ℕ} {Dp Dq : MDesc} {J : MCnf} (okJ : J.Ok) (nJ : J ≠ .nil) :
    Dq.rank < (MDesc.part k Dp Dq J).rank := by
  have jk := support epsilon_jump k
  have b0 : Dq.rank ≤ sectionAfter (stage εF k) Dp.rank Dq.rank 0 :=
    reach_coeff jk.normal jk.eps ((section_tail jk.normal jk.eps _ _ _).mp ⟨0, rfl⟩).2
  have h0 : 0 < J.val := omega0_pos.trans_le (J.omega_le_val okJ nJ)
  exact b0.trans_lt ((section_normal jk.normal jk.eps _ _).strictMono h0)

theorem MDesc.rank_gt_one {M : MDesc} (ok : M.Ok) : (1 : O) < M.rank := by
  cases M with
  | base D => exact desc_rank_gt_one D
  | part k Dp Dq J =>
    have h1C : (1 : O) < coreBound := (desc_rank_gt_one (.low 0)).trans (low_lt_core 0)
    exact h1C.trans ok.2.2.2.2.2.2.2.2

theorem MDesc.rank_pos {M : MDesc} (ok : M.Ok) : (0 : O) < M.rank :=
  zero_lt_one.trans (M.rank_gt_one ok)

/-- Embed any `Cnf` into `MCnf`. -/
def MCnf.ofCnf : Cnf → MCnf
  | [] => .nil
  | (none, f) :: t => .cons none f (MCnf.ofCnf t)
  | (some w, f) :: t => .cons (some (.base (pureD w))) f (MCnf.ofCnf t)

theorem MCnf.ofCnf_val (c : Cnf) : (MCnf.ofCnf c).val = cnfVal εF c := by
  induction c with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨_ | w, f⟩
    · simp only [MCnf.ofCnf, MCnf.val, cnfVal, ih]
    · simp only [MCnf.ofCnf, MCnf.val, MDesc.rank, pureD_rank, cnfVal, ih]

theorem MCnf.ofCnf_last (c : Cnf) : (MCnf.ofCnf c).last = lastSum c := by
  induction c with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨_ | w, f⟩
    · simp only [MCnf.ofCnf, MCnf.last, lastSum, ih]
    · simp only [MCnf.ofCnf, MCnf.last, MDesc.last, lastDesc, pureD, lastSum, Nat.max_zero, ih]

theorem MCnf.ofCnf_ok {c : Cnf} (gc : Good c) (pc : Pos c) : (MCnf.ofCnf c).Ok := by
  induction c with
  | nil => trivial
  | cons p t ih =>
    have pt : Pos t := fun f m => pc f (List.mem_cons_of_mem _ m)
    have hlt := cnfVal_lt_opow_succ εF (α := optExp εF p.1 p.2) gc.sorted le_rfl
    rw [cnfVal_cons] at hlt
    rcases p with ⟨_ | w, f⟩
    · have gt : Good t := ⟨cnfSorted_tail gc.sorted, gc.clean, fun o f' m w' ow =>
        gc.fine o f' (List.mem_cons_of_mem _ m) w' ow⟩
      refine ⟨ih gt pt, pc f List.mem_cons_self, ?_⟩
      rw [MCnf.ofCnf_val]
      have h1 : (ω : O) ^ f.repr + cnfVal εF t < (ω : O) ^ (f.repr + 1) := by
        simpa [optExp, opow_add_one] using hlt
      exact (le_add_self.trans_lt h1)
    · have gt : Good t := ⟨cnfSorted_tail gc.sorted, gc.clean.2, fun o f' m w' ow =>
        gc.fine o f' (List.mem_cons_of_mem _ m) w' ow⟩
      have gw : GoodE w := ⟨gc.sorted.1.1, gc.clean.1,
        gc.fine (some w) f List.mem_cons_self w rfl⟩
      refine ⟨pureD_ok gw, ?_, mfine_zero (pureD_ok gw), ih gt pt, ?_⟩
      · rw [MDesc.rank, pureD_rank]; exact w.val_ge_coreBound epsilon_jump
      · rw [MCnf.ofCnf_val, MDesc.rank, pureD_rank]
        have h1 : (ω : O) ^ (w.val εF + f.repr) + cnfVal εF t < (ω : O) ^ (w.val εF + f.repr + 1) := by
          simpa [optExp, opow_add_one] using hlt
        exact (le_add_self.trans_lt h1)

theorem MCnf.ofCnf_fine {k : ℕ} {c : Cnf} (gc : Good c) (fc : Digs (Fine k) c) (pc : Pos c) :
    MFineSum k (MCnf.ofCnf c) := by
  induction c with
  | nil => trivial
  | cons p t ih =>
    have ft : Digs (Fine k) t := fun o f m w ow => fc o f (List.mem_cons_of_mem _ m) w ow
    have pt : Pos t := fun f m => pc f (List.mem_cons_of_mem _ m)
    rcases p with ⟨_ | w, f⟩
    · have gt : Good t := ⟨cnfSorted_tail gc.sorted, gc.clean, fun o f' m w' ow =>
        gc.fine o f' (List.mem_cons_of_mem _ m) w' ow⟩
      exact ⟨pc f List.mem_cons_self, ih gt ft pt⟩
    · have gt : Good t := ⟨cnfSorted_tail gc.sorted, gc.clean.2, fun o f' m w' ow =>
        gc.fine o f' (List.mem_cons_of_mem _ m) w' ow⟩
      refine ⟨?_, ?_, ih gt ft pt⟩
      · show FineDesc k (pureD w)
        exact fineSum_of (fun o e m u ou => by
          obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp m)
          cases ou
          exact fc (some w) f List.mem_cons_self w rfl)
          (fun e m => by
            have := (Prod.mk.inj (List.mem_singleton.mp m)).1
            cases this)
      · rw [MDesc.rank, pureD_rank]; exact w.val_ge_coreBound epsilon_jump

theorem MCnf.ofCnf_ne_nil {c : Cnf} (ne : c ≠ []) : MCnf.ofCnf c ≠ .nil := by
  cases c with
  | nil => exact absurd rfl ne
  | cons p t => rcases p with ⟨_ | w, f⟩ <;> simp [MCnf.ofCnf]

/-- Embed any `Expr` into `MDesc`. -/
def MDesc.ofExpr : Expr → MDesc
  | .seed => .base (pureD .seed)
  | .move k u v s => .part k (ofExpr u) (ofExpr v) (MCnf.ofCnf s)

theorem MDesc.ofExpr_rank : ∀ w : Expr, (MDesc.ofExpr w).rank = w.val εF
  | .seed => by rw [MDesc.ofExpr, MDesc.rank, pureD_rank]
  | .move k u v s => by
    rw [MDesc.ofExpr, MDesc.rank, MDesc.ofExpr_rank u, MDesc.ofExpr_rank v, MCnf.ofCnf_val]; rfl

theorem MDesc.ofExpr_ok : ∀ {w : Expr}, GoodE w → (MDesc.ofExpr w).Ok
  | .seed, gw => pureD_ok gw
  | .move k u v s, gw => by
    obtain ⟨⟨wu, wv, _⟩, ⟨pr, cu, cv, cs, ss⟩, ⟨_, fu, fv, fs⟩⟩ := gw
    have gu : GoodE u := ⟨wu, cu, fu.lower (Nat.zero_le _)⟩
    have gv : GoodE v := ⟨wv, cv, fv.lower (Nat.zero_le _)⟩
    have gs : Good s := ⟨ss, cs, fun o e m x ox =>
      (digs_of_fine _ fs o e m x ox).lower (Nat.zero_le _)⟩
    have ps : Pos s := none_pos_of_fine _ fs
    have hmfu : MFine k (MDesc.ofExpr u) := by
      cases u with
      | seed =>
        exact fineSum_of (fun _ _ m _ ow => by
          obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp m); cases ow; trivial)
          (fun _ m => by cases (Prod.mk.inj (List.mem_singleton.mp m)).1)
      | move j _ _ _ => exact fu.1
    have hmfv : MFine k (MDesc.ofExpr v) := by
      cases v with
      | seed =>
        exact fineSum_of (fun _ _ m _ ow => by
          obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp m); cases ow; trivial)
          (fun _ m => by cases (Prod.mk.inj (List.mem_singleton.mp m)).1)
      | move j _ _ _ => exact fv.1
    have hGtC : coreBound < sectionAfter (stage εF k) (u.val εF) (v.val εF) (cnfVal εF s) :=
      (u.val_ge_coreBound epsilon_jump).trans_lt
        (section_gt (support epsilon_jump k).normal (support epsilon_jump k).eps _ _ _)
    refine ⟨MDesc.ofExpr_ok gu, MDesc.ofExpr_ok gv, hmfu, hmfv, MCnf.ofCnf_ok gs ps,
      MCnf.ofCnf_fine gs (digs_of_fine _ fs) ps, ?_, ?_, ?_⟩
    · rw [MDesc.ofExpr_rank, MDesc.ofExpr_rank, MCnf.ofCnf_val]; exact pr.coeff
    · rw [MDesc.ofExpr_rank, MDesc.ofExpr_rank, MCnf.ofCnf_val]; exact pr.last
    · rw [MDesc.ofExpr_rank, MDesc.ofExpr_rank, MCnf.ofCnf_val]; exact hGtC

theorem MDesc.ofExpr_fine {k : ℕ} {w : Expr} (fw : Fine k w) : MFine k (MDesc.ofExpr w) := by
  cases w with
  | seed =>
    exact fineSum_of (fun _ _ m _ ow => by
      obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp m); cases ow; trivial)
      (fun _ m => by cases (Prod.mk.inj (List.mem_singleton.mp m)).1)
  | move j _ _ _ => exact fw.1

/-! ## Section 2: Normal-form embedding `(toLAt, toLTm)`, decidable `cmpM`, and `MCnf.add` -/

private theorem nonote_pos_of_ne_zero (f : NONote) (h : f.1 ≠ .zero) : (0 : O) < f.repr := by
  rcases f with ⟨o, ho⟩
  cases o with
  | zero => exact absurd rfl h
  | oadd e n a =>
    change 0 < (ONote.oadd e n a).repr
    rw [ONote.repr]
    have hn : (0 : O) < (n.1 : O) := by exact_mod_cast n.pos
    exact lt_of_lt_of_le (mul_pos (opow_pos _ omega0_pos) hn) le_self_add

private theorem nonote_repr_zero_of_eq (f : NONote) (h : f.1 = .zero) : f.repr = 0 := by
  change f.1.repr = 0; rw [h]; rfl

/-- Every ordinal `< ε₀` (in `ONote` normal form) satisfies `a < ω ^ a`. -/
private theorem onote_lt_opow_self : ∀ {a : ONote}, a.NF → a.repr < (ω : O) ^ a.repr
  | .zero, _ => by simp [ONote.repr]
  | .oadd e n a, nf => by
    have ih : e.repr < (ω : O) ^ e.repr := onote_lt_opow_self nf.fst
    have hlt : (ONote.oadd e n a).repr < (ω : O) ^ (e.repr + 1) := by
      rw [ONote.repr, Ordinal.opow_add_one]
      have ha : a.repr < (ω : O) ^ e.repr := nf.snd'.repr_lt
      have h1 : (ω : O) ^ e.repr * n.1 + a.repr < (ω : O) ^ e.repr * n.1 + (ω : O) ^ e.repr :=
        add_lt_add_right ha _
      have h2 : (ω : O) ^ e.repr * n.1 + (ω : O) ^ e.repr = (ω : O) ^ e.repr * ((n.1 + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [h2] at h1
      exact h1.trans (mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (n.1 + 1))
        (Ordinal.opow_pos _ omega0_pos))
    have hle : e.repr + 1 ≤ (ONote.oadd e n a).repr := by
      rw [ONote.repr]
      have h1 : e.repr + 1 ≤ (ω : O) ^ e.repr := Order.succ_le_of_lt ih
      have h2 : (ω : O) ^ e.repr ≤ (ω : O) ^ e.repr * n.1 :=
        le_mul_of_one_le_right zero_le (Nat.one_le_cast.mpr n.pos)
      exact h1.trans (h2.trans le_self_add)
    exact hlt.trans_le ((Ordinal.isNormal_opow one_lt_omega0).strictMono.monotone hle)

private theorem nonote_not_eps (f : NONote) : (ω : O) ^ f.repr ≠ f.repr :=
  (onote_lt_opow_self f.2).ne'

private theorem eps_add_nonote_not_eps {x : O} (heps : (ω : O) ^ x = x) (hC : coreBound ≤ x)
    {f : NONote} (hf : 0 < f.repr) : (ω : O) ^ (x + f.repr) ≠ x + f.repr := by
  have hfc : f.repr < x := (nonote_repr_lt_coreBound f).trans_le hC
  have h2 : (2 : O) ≤ (ω : O) ^ f.repr := by
    have h1 : (1 : O) ≤ f.repr := by simpa using Order.succ_le_of_lt hf
    have hω : (ω : O) ≤ (ω : O) ^ f.repr := by
      simpa [opow_one] using opow_le_opow_right omega0_pos h1
    exact (Ordinal.natCast_lt_omega0 2).le.trans hω
  have hlt : x + f.repr < (ω : O) ^ (x + f.repr) := by
    rw [opow_add, heps]
    calc x + f.repr < x + x := add_lt_add_right hfc x
      _ = x * 2 := by rw [Ordinal.mul_two]
      _ ≤ x * (ω : O) ^ f.repr := mul_le_mul_right h2 x
  exact hlt.ne'

mutual
  /-- Embed any `MDesc` into `GeminiCrossRootLowPartTerms.LAt`. -/
  def toLAt : MDesc → LAt
    | .base D => ofD D
    | .part k Dp Dq J => .mv k (.at (toLAt Dp) .z) (.at (toLAt Dq) .z) (toLTm J)

  /-- Embed any `MCnf` into `GeminiCrossRootLowPartTerms.LTm`. -/
  def toLTm : MCnf → LTm
    | .nil => .z
    | .cons none f r => .pw (noteO f.1) (toLTm r)
    | .cons (some u) f r =>
        if f.1 = .zero then .at (toLAt u) (toLTm r)
        else .pw (.at (toLAt u) (noteO f.1)) (toLTm r)
end

/- Mutual normal-form and semantic-value correctness for `(toLAt, toLTm)`. -/
mutual
  theorem toLAt_spec : ∀ {M : MDesc}, M.Ok → (toLAt M).Nf ∧ (toLAt M).val = M.rank
    | .base _, ok => ofD_spec ok
    | .part k Dp Dq J, ok => by
      obtain ⟨okp, okq, _, _, okJ, _, hcoeff, hltJ, _⟩ := ok
      obtain ⟨nfp, vp⟩ := toLAt_spec okp
      obtain ⟨nfq, vq⟩ := toLAt_spec okq
      obtain ⟨nfJ, vJ⟩ := toLTm_spec okJ
      have hqpos : 0 < Dq.rank := Dq.rank_pos okq
      refine ⟨?_, ?_⟩
      · refine ⟨nf_atom nfp, nf_atom nfq, nfJ, ?_, ?_, ?_⟩
        · rw [vat, vz, add_zero, vq]; exact hqpos
        · rw [vat, vz, add_zero, vat, vz, add_zero, vp, vq, vJ]; exact hcoeff
        · rw [vat, vz, add_zero, vat, vz, add_zero, vp, vq, vJ]; exact hltJ
      · rw [toLAt, LAt.val, vat, vz, add_zero, vat, vz, add_zero, vp, vq, vJ, MDesc.rank]

  theorem toLTm_spec : ∀ {J : MCnf}, J.Ok → (toLTm J).Nf ∧ (toLTm J).val = J.val
    | .nil, _ => ⟨nz_z, rfl⟩
    | .cons none f r, ok => by
      obtain ⟨okr, _, hrlt⟩ := ok
      obtain ⟨nfr, vr⟩ := toLTm_spec okr
      obtain ⟨nff, vf⟩ := noteO_spec f.2
      refine ⟨?_, ?_⟩
      · refine ⟨nff, nfr, ?_, ?_⟩
        · rw [vr, vf]; exact hrlt
        · rw [vf]; exact nonote_not_eps f
      · rw [toLTm, vpw, vf, vr, MCnf.val]; rfl
    | .cons (some u) f r, ok => by
      obtain ⟨oku, hC, _, okr, hrlt⟩ := ok
      obtain ⟨nfu, vu⟩ := toLAt_spec oku
      obtain ⟨nfr, vr⟩ := toLTm_spec okr
      have hepsu : (ω : O) ^ u.rank = u.rank := by rw [← vu]; exact (toLAt u).val_eps
      by_cases hfz : f.1 = .zero
      · have hfr0 : f.repr = 0 := nonote_repr_zero_of_eq f hfz
        refine ⟨?_, ?_⟩
        · rw [toLTm, if_pos hfz]
          refine ⟨nfu, nfr, ?_⟩
          rw [vu, vr]; simpa [hfr0] using hrlt
        · rw [toLTm, if_pos hfz, vat, vu, vr, MCnf.val, hfr0, add_zero, hepsu]
      · have hfpos : 0 < f.repr := nonote_pos_of_ne_zero f hfz
        obtain ⟨nff, vf⟩ := noteO_spec f.2
        have hflt : (noteO f.1).val < (ω : O) ^ ((toLAt u).val + 1) := by
          rw [vf, vu]
          have h1 : f.repr < u.rank := (nonote_repr_lt_coreBound f).trans_le hC
          exact h1.trans_le (hepsu.symm.trans_le (opow_le_opow_right omega0_pos le_self_add))
        have nfexp : (LTm.at (toLAt u) (noteO f.1)).Nf := ⟨nfu, nff, hflt⟩
        have vexp : (LTm.at (toLAt u) (noteO f.1)).val = u.rank + f.repr := by
          rw [vat, vu, vf]; rfl
        refine ⟨?_, ?_⟩
        · rw [toLTm, if_neg hfz]
          refine ⟨nfexp, nfr, ?_, ?_⟩
          · rw [vexp, vr]; exact hrlt
          · rw [vexp]; exact eps_add_nonote_not_eps hepsu hC hfpos
        · rw [toLTm, if_neg hfz, vpw, vexp, vr, MCnf.val]
end

theorem MDesc.rank_eps {M : MDesc} (ok : M.Ok) : (ω : O) ^ M.rank = M.rank := by
  rw [← (toLAt_spec ok).2]; exact (toLAt M).val_eps

theorem MDesc.rank_lt_height {M : MDesc} (ok : M.Ok) : M.rank < height εF := by
  rw [← (toLAt_spec ok).2]; exact (toLAt M).low

/-- Exact decidable rank comparison on `MDesc`. -/
def cmpM (A B : MDesc) : Ordering := cmpA (toLAt A) (toLAt B)

/-- Exact decidable value comparison on `MCnf`. -/
def cmpMC (I J : MCnf) : Ordering := cmpT (toLTm I) (toLTm J)

theorem cmpM_spec {A B : MDesc} (okA : A.Ok) (okB : B.Ok) :
    (cmpM A B).Compares A.rank B.rank := by
  have ⟨nfA, vA⟩ := toLAt_spec okA
  have ⟨nfB, vB⟩ := toLAt_spec okB
  rw [← vA, ← vB]
  exact cmpA_spec nfA nfB

theorem cmpM_lt_iff {A B : MDesc} (okA : A.Ok) (okB : B.Ok) :
    cmpM A B = .lt ↔ A.rank < B.rank := (cmpM_spec okA okB).eq_lt

theorem cmpM_eq_iff {A B : MDesc} (okA : A.Ok) (okB : B.Ok) :
    cmpM A B = .eq ↔ A.rank = B.rank := (cmpM_spec okA okB).eq_eq

theorem cmpM_gt_iff {A B : MDesc} (okA : A.Ok) (okB : B.Ok) :
    cmpM A B = .gt ↔ B.rank < A.rank := (cmpM_spec okA okB).eq_gt

theorem cmpMC_spec {I J : MCnf} (okI : I.Ok) (okJ : J.Ok) :
    (cmpMC I J).Compares I.val J.val := by
  have ⟨nfI, vI⟩ := toLTm_spec okI
  have ⟨nfJ, vJ⟩ := toLTm_spec okJ
  rw [← vI, ← vJ]
  exact cmpT_spec nfI nfJ

theorem toLAt_eq_iff {A B : MDesc} (okA : A.Ok) (okB : B.Ok) :
    toLAt A = toLAt B ↔ A.rank = B.rank := by
  have ⟨nfA, vA⟩ := toLAt_spec okA
  have ⟨nfB, vB⟩ := toLAt_spec okB
  constructor
  · intro h; rw [← vA, ← vB, h]
  · intro h; exact LAt.inj nfA nfB (by rw [vA, vB, h])

/-- Embed an exponent `(Option MDesc, NONote)` into `LTm` for decidable exponent comparison. -/
def mExpToLTm : Option MDesc → NONote → LTm
  | none, f => noteO f.1
  | some u, f => .at (toLAt u) (noteO f.1)

theorem mExpToLTm_spec {q : Option MDesc} {f : NONote}
    (hq : ∀ u, q = some u → u.Ok ∧ coreBound ≤ u.rank) :
    (mExpToLTm q f).Nf ∧ (mExpToLTm q f).val = mExp q f := by
  cases q with
  | none => exact noteO_spec f.2
  | some u =>
    obtain ⟨oku, hC⟩ := hq u rfl
    obtain ⟨nfu, vu⟩ := toLAt_spec oku
    obtain ⟨nff, vf⟩ := noteO_spec f.2
    have hlt : (noteO f.1).val < (ω : O) ^ ((toLAt u).val + 1) := by
      rw [vf, vu]
      have h1 : f.repr < u.rank := (nonote_repr_lt_coreBound f).trans_le hC
      exact h1.trans_le ((u.rank_eps oku).symm.trans_le (opow_le_opow_right omega0_pos le_self_add))
    exact ⟨⟨nfu, nff, hlt⟩, by rw [mExpToLTm, vat, vu, vf, mExp]; rfl⟩

/-- Decidable comparison of two `MCnf` term exponents. -/
def cmpMExp (q1 : Option MDesc) (f1 : NONote) (q2 : Option MDesc) (f2 : NONote) : Ordering :=
  cmpT (mExpToLTm q1 f1) (mExpToLTm q2 f2)

theorem cmpMExp_spec {q1 q2 : Option MDesc} {f1 f2 : NONote}
    (h1 : ∀ u, q1 = some u → u.Ok ∧ coreBound ≤ u.rank)
    (h2 : ∀ u, q2 = some u → u.Ok ∧ coreBound ≤ u.rank) :
    (cmpMExp q1 f1 q2 f2).Compares (mExp q1 f1) (mExp q2 f2) := by
  have ⟨nf1, v1⟩ := mExpToLTm_spec (f := f1) h1
  have ⟨nf2, v2⟩ := mExpToLTm_spec (f := f2) h2
  rw [← v1, ← v2]
  exact cmpT_spec nf1 nf2

/-- Exact Cantor-normal-form addition on `MCnf`. -/
def MCnf.add : MCnf → MCnf → MCnf
  | I, .nil => I
  | .nil, J => J
  | .cons q1 f1 r1, .cons q2 f2 r2 =>
      if cmpMExp q1 f1 q2 f2 == .lt then .cons q2 f2 r2
      else .cons q1 f1 (MCnf.add r1 (.cons q2 f2 r2))

private theorem mc_head_ok {q : Option MDesc} {f : NONote} {r : MCnf}
    (ok : (MCnf.cons q f r).Ok) :
    (∀ u, q = some u → u.Ok ∧ coreBound ≤ u.rank) ∧ r.Ok ∧ r.val < (ω : O) ^ (mExp q f + 1) := by
  cases q with
  | none => exact ⟨fun _ h => (by cases h), ok.1, ok.2.2⟩
  | some u =>
      exact ⟨fun _ h => (by injection h with hu; subst hu; exact ⟨ok.1, ok.2.1⟩),
        ok.2.2.2.1, ok.2.2.2.2⟩

private theorem mc_val_lt_succ {q : Option MDesc} {f : NONote} {r : MCnf}
    (ok : (MCnf.cons q f r).Ok) :
    (MCnf.cons q f r).val < (ω : O) ^ (mExp q f + 1) := by
  have ⟨_, _, hlt⟩ := mc_head_ok ok
  rw [MCnf.val_cons]
  have h1 : (ω : O) ^ mExp q f < (ω : O) ^ (mExp q f + 1) :=
    (isNormal_opow one_lt_omega0).strictMono (Order.lt_succ _)
  exact isPrincipal_add_omega0_opow _ h1 hlt

theorem MCnf.add_spec : ∀ {I J : MCnf}, I.Ok → J.Ok →
    (MCnf.add I J).Ok ∧ (MCnf.add I J).val = I.val + J.val
  | .nil, .nil, _, _ => ⟨trivial, by simp [MCnf.add, MCnf.val]⟩
  | .nil, .cons q2 f2 r2, _, okJ => ⟨okJ, by simp [MCnf.add, MCnf.val]⟩
  | .cons q1 f1 r1, .nil, okI, _ => ⟨okI, by simp [MCnf.add, MCnf.val]⟩
  | .cons q1 f1 r1, .cons q2 f2 r2, okI, okJ => by
      have ⟨h1, okr1, hlt1⟩ := mc_head_ok okI
      have ⟨h2, _, _⟩ := mc_head_ok okJ
      have hcmp := cmpMExp_spec (f1 := f1) (f2 := f2) h1 h2
      rw [MCnf.add]
      split_ifs with hc
      · have hltE : mExp q1 f1 < mExp q2 f2 := hcmp.eq_lt.mp (beq_iff_eq.mp hc)
        have hIlt : (MCnf.cons q1 f1 r1).val < (ω : O) ^ mExp q2 f2 :=
          (mc_val_lt_succ okI).trans_le
            (opow_le_opow_right omega0_pos (Order.succ_le_of_lt hltE))
        have habs : (MCnf.cons q1 f1 r1).val + (ω : O) ^ mExp q2 f2 = (ω : O) ^ mExp q2 f2 :=
          (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp
            (isPrincipal_add_omega0_opow (mExp q2 f2))) _ hIlt
        refine ⟨okJ, ?_⟩
        rw [MCnf.val_cons q2 f2 r2, ← add_assoc, habs]
      · have hgeE : mExp q2 f2 ≤ mExp q1 f1 :=
          not_lt.mp fun hlt => hc (beq_iff_eq.mpr (hcmp.eq_lt.mpr hlt))
        obtain ⟨okAdd, vAdd⟩ := MCnf.add_spec okr1 okJ
        have hJlt : (MCnf.cons q2 f2 r2).val < (ω : O) ^ (mExp q1 f1 + 1) :=
          (mc_val_lt_succ okJ).trans_le
            (opow_le_opow_right omega0_pos (add_le_add_left hgeE 1))
        have hNewLt : (MCnf.add r1 (.cons q2 f2 r2)).val < (ω : O) ^ (mExp q1 f1 + 1) := by
          rw [vAdd]
          exact isPrincipal_add_omega0_opow _ hlt1 hJlt
        refine ⟨?_, ?_⟩
        · cases q1 with
          | none => exact ⟨okAdd, okI.2.1, hNewLt⟩
          | some u1 => exact ⟨okI.1, okI.2.1, okI.2.2.1, okAdd, hNewLt⟩
        · rw [MCnf.val_cons, MCnf.val_cons, vAdd, add_assoc]

theorem MCnf.add_fine {k : ℕ} : ∀ {I J : MCnf}, MFineSum k I → MFineSum k J →
    MFineSum k (MCnf.add I J)
  | .nil, .nil, _, fJ => fJ
  | .nil, .cons _ _ _, _, fJ => fJ
  | .cons _ _ _, .nil, fI, _ => fI
  | .cons q1 f1 r1, .cons q2 f2 r2, fI, fJ => by
      rw [MCnf.add]
      split_ifs
      · exact fJ
      · cases q1 with
        | none => exact ⟨fI.1, MCnf.add_fine fI.2 fJ⟩
        | some u1 => exact ⟨fI.1, fI.2.1, MCnf.add_fine fI.2.2 fJ⟩

theorem MCnf.add_ne_nil_right {I J : MCnf} (hJ : J ≠ .nil) : MCnf.add I J ≠ .nil := by
  cases I with
  | nil => cases J with
    | nil => exact absurd rfl hJ
    | cons _ _ _ => simp [MCnf.add]
  | cons q1 f1 r1 => cases J with
    | nil => exact absurd rfl hJ
    | cons q2 f2 r2 =>
      rw [MCnf.add]; split_ifs <;> simp

theorem MCnf.add_last_le {n : ℕ} : ∀ {I J : MCnf}, I.last ≤ n → J.last ≤ n →
    (MCnf.add I J).last ≤ n
  | .nil, .nil, _, hJ => hJ
  | .nil, .cons _ _ _, _, hJ => hJ
  | .cons _ _ _, .nil, hI, _ => hI
  | .cons q1 f1 r1, .cons q2 f2 r2, hI, hJ => by
      rw [MCnf.add]
      split_ifs
      · exact hJ
      · cases q1 with
        | none => exact MCnf.add_last_le hI hJ
        | some u1 =>
          simp only [MCnf.last, max_le_iff] at hI ⊢
          exact ⟨hI.1, MCnf.add_last_le hI.2 hJ⟩

/-! ## Section 3: Exact relative index `(idM, idMC)` mirroring `(idA, idT)` -/

/-- Maximum of two `MCnf` sums under `cmpMC`. -/
def mcMax (I J : MCnf) : MCnf := if cmpMC I J == .lt then J else I

theorem mcMax_toLTm (I J : MCnf) :
    toLTm (mcMax I J) = tmax (toLTm I) (toLTm J) := by
  unfold mcMax tmax cmpMC
  cases cmpT (toLTm I) (toLTm J) <;> rfl

theorem mcMax_ok {I J : MCnf} (hI : I.Ok) (hJ : J.Ok) : (mcMax I J).Ok := by
  unfold mcMax; split_ifs <;> assumption

theorem mcMax_fine {k : ℕ} {I J : MCnf} (hI : MFineSum k I) (hJ : MFineSum k J) :
    MFineSum k (mcMax I J) := by
  unfold mcMax; split_ifs <;> assumption

/-- `idT` vanishes on every `noteO o` (no atoms occur in `noteO o`). -/
private theorem idT_rp (k : ℕ) (p q e r : LTm) (he : idT k p q e = .z) (hr : idT k p q r = .z) :
    ∀ n : ℕ, idT k p q (GeminiCrossRootLowPartTerms.rp n e r) = .z
  | 0 => hr
  | n + 1 => by
    change idT k p q (GeminiCrossRootLowPartTerms.cons e (GeminiCrossRootLowPartTerms.rp n e r)) = .z
    unfold GeminiCrossRootLowPartTerms.cons
    cases e with
    | z => rw [idT]; exact he
    | pw e' r' => rw [idT]; exact he
    | «at» a r' =>
      cases r' with
      | z => rw [idT]; simpa [idT] using he
      | pw _ _ => rw [idT]; exact he
      | «at» _ _ => rw [idT]; exact he

private theorem idT_noteO (k : ℕ) (p q : LTm) : ∀ o : ONote, idT k p q (noteO o) = .z
  | .zero => rfl
  | .oadd e n a => by
    rw [noteO]
    exact idT_rp k p q (noteO e) (noteO a) (idT_noteO k p q e) (idT_noteO k p q a) n.1

/-- Relative index on `Expr` (structurally recursive on `Expr`, avoiding `.idx` cycles). -/
def idExpr (k : ℕ) (Mp Mq : MDesc) : Expr → MCnf
  | .seed =>
      if cmpM Mp (.base (pureD .seed)) == .lt && cmpM Mq (.base (pureD .seed)) == .lt then
        .cons (some (.base (pureD .seed))) 0 .nil
      else .nil
  | .move j u v s =>
      let a := MDesc.ofExpr (.move j u v s)
      let p := LTm.at (toLAt Mp) .z
      let q := LTm.at (toLAt Mq) .z
      let p' := LTm.at (toLAt (MDesc.ofExpr u)) .z
      let q' := LTm.at (toLAt (MDesc.ofExpr v)) .z
      if cmpM Mp a != .lt then .nil
      else if k = j ∧ cmpM Mp (MDesc.ofExpr u) = .eq ∧ cmpM Mq (MDesc.ofExpr v) = .eq then
        MCnf.ofCnf s
      else if lkltB k p q j p' q' = true then
        if cmpM Mq a == .lt then .cons (some a) 0 .nil else .nil
      else
        mcMax (mcMax (idExpr k Mp Mq u) (idExpr k Mp Mq v))
          (match s with
           | (some w, _) :: _ => idExpr k Mp Mq w
           | _ => .nil)

mutual
  /-- Relative index on arbitrary nested `MDesc`. -/
  def idM (k : ℕ) (Mp Mq : MDesc) : MDesc → MCnf
    | .base (.low _) => .nil
    | .base (.idx ((some w, _) :: _)) => idExpr k Mp Mq w
    | .base (.idx _) => .nil
    | .part j Lp Lq J =>
        let a := MDesc.part j Lp Lq J
        let p := LTm.at (toLAt Mp) .z
        let q := LTm.at (toLAt Mq) .z
        let p' := LTm.at (toLAt Lp) .z
        let q' := LTm.at (toLAt Lq) .z
        if cmpM Mp a != .lt then .nil
        else if k = j ∧ cmpM Mp Lp = .eq ∧ cmpM Mq Lq = .eq then J
        else if lkltB k p q j p' q' = true then
          if cmpM Mq a == .lt then .cons (some a) 0 .nil else .nil
        else mcMax (mcMax (idM k Mp Mq Lp) (idM k Mp Mq Lq)) (idMC k Mp Mq J)

  /-- Relative index on arbitrary nested `MCnf`. -/
  def idMC (k : ℕ) (Mp Mq : MDesc) : MCnf → MCnf
    | .nil => .nil
    | .cons none _ _ => .nil
    | .cons (some u) _ _ => idM k Mp Mq u
end

private theorem cmpTA_at_z_of_nf {a b : LAt} (ha : a.Nf) (hb : b.Nf) :
    cmpTA (.at a .z) b = cmpA a b := by
  have h1 := cmpTA_spec (nf_atom ha) hb
  have h2 := cmpA_spec ha hb
  rw [vat, vz, add_zero] at h1
  cases hc1 : cmpTA (.at a .z) b <;> cases hc2 : cmpA a b <;>
    rw [hc1] at h1 <;> rw [hc2] at h2 <;> simp only [Ordering.Compares] at h1 h2
  all_goals first | rfl | exact absurd h1 (not_lt.mpr h2.le) | exact absurd h1 (not_lt.mpr h2.ge) |
    exact absurd h2 (not_lt.mpr h1.le) | exact absurd h2 (not_lt.mpr h1.ge)

private theorem cmpM_eq_iff_at {A B : MDesc} (okA : A.Ok) (okB : B.Ok) :
    cmpM A B = .eq ↔ LTm.at (toLAt A) .z = LTm.at (toLAt B) .z := by
  rw [cmpM_eq_iff okA okB, ← toLAt_eq_iff okA okB]
  exact ⟨fun h => by rw [h], fun h => by injection h⟩

private theorem toLAt_pureD_seed : toLAt (.base (pureD .seed)) = .sd := by
  have h1 := toLAt_spec (M := .base (pureD .seed)) (pureD_ok ⟨trivial, trivial, trivial⟩)
  exact LAt.inj h1.1 trivial (by rw [h1.2, MDesc.rank, pureD_rank, Expr.val, LAt.val])

private theorem toLAt_pureD_eq_ofExpr {w : Expr} (gw : GoodE w) :
    toLAt (.base (pureD w)) = toLAt (MDesc.ofExpr w) := by
  have h1 := toLAt_spec (M := .base (pureD w)) (pureD_ok gw)
  have h2 := toLAt_spec (M := MDesc.ofExpr w) (MDesc.ofExpr_ok gw)
  exact LAt.inj h1.1 h2.1 (by rw [h1.2, h2.2, MDesc.rank, pureD_rank, MDesc.ofExpr_rank])

private theorem idT_ofCnf (k : ℕ) (Mp Mq : MDesc) {s : Cnf} (gs : Good s) (_ps : Pos s) :
    idT k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) (toLTm (MCnf.ofCnf s)) =
      match s with
      | (some w, _) :: _ => idA k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) (toLAt (MDesc.ofExpr w))
      | _ => .z := by
  rcases s with _ | ⟨⟨_ | w, f⟩, t⟩
  · rfl
  · simp only [MCnf.ofCnf, toLTm, idT]
    exact idT_noteO k _ _ f.1
  · have gw : GoodE w := ⟨gs.sorted.1.1, gs.clean.1, gs.fine (some w) f List.mem_cons_self w rfl⟩
    simp only [MCnf.ofCnf, toLTm]
    split_ifs
    · simp only [idT, toLAt_pureD_eq_ofExpr gw]
    · simp only [idT, toLAt_pureD_eq_ofExpr gw]

private theorem idExpr_toLTm_eq {k : ℕ} {Mp Mq : MDesc} (okp : Mp.Ok) (okq : Mq.Ok) :
    ∀ {w : Expr}, GoodE w →
      toLTm (idExpr k Mp Mq w) =
        idA k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) (toLAt (MDesc.ofExpr w))
  | .seed, _ => by
    have ⟨nfp, _⟩ := toLAt_spec okp
    have ⟨nfq, _⟩ := toLAt_spec okq
    have nfsd : LAt.sd.Nf := trivial
    simp only [idExpr, MDesc.ofExpr, toLAt_pureD_seed, idA, cmpM]
    rw [cmpTA_at_z_of_nf nfp nfsd, cmpTA_at_z_of_nf nfq nfsd]
    split_ifs
    · simp [toLTm, toLAt_pureD_seed]; rfl
    · rfl
  | .move j u v s, gw => by
    have ⟨nfp, _⟩ := toLAt_spec okp
    have ⟨nfq, _⟩ := toLAt_spec okq
    have okw := MDesc.ofExpr_ok gw
    have ⟨nfa, _⟩ := toLAt_spec okw
    obtain ⟨⟨wu, wv, _⟩, ⟨_, cu, cv, cs, ss⟩, ⟨_, fu, fv, fs⟩⟩ := gw
    have gu : GoodE u := ⟨wu, cu, fu.lower (Nat.zero_le _)⟩
    have gv : GoodE v := ⟨wv, cv, fv.lower (Nat.zero_le _)⟩
    have gs : Good s := ⟨ss, cs, fun o e m x ox =>
      (digs_of_fine _ fs o e m x ox).lower (Nat.zero_le _)⟩
    have ps : Pos s := none_pos_of_fine _ fs
    have oku := MDesc.ofExpr_ok gu
    have okv := MDesc.ofExpr_ok gv
    unfold idExpr
    dsimp only
    rw [MDesc.ofExpr, toLAt, idA]
    have nfa' : (LAt.mv j (.at (toLAt (MDesc.ofExpr u)) .z) (.at (toLAt (MDesc.ofExpr v)) .z)
        (toLTm (MCnf.ofCnf s))).Nf := nfa
    simp only [cmpM_eq_iff_at okp oku, cmpM_eq_iff_at okq okv]
    rw [cmpM, toLAt, cmpTA_at_z_of_nf nfp nfa', cmpM, toLAt, cmpTA_at_z_of_nf nfq nfa']
    split_ifs
    · rfl
    · rfl
    · simp [toLTm, toLAt]; rfl
    · rfl
    · rw [mcMax_toLTm, mcMax_toLTm, idExpr_toLTm_eq okp okq gu, idExpr_toLTm_eq okp okq gv]
      simp only [idT]
      rw [idT_ofCnf k Mp Mq gs ps]
      rcases s with _ | ⟨⟨_ | w', f⟩, t⟩
      · rfl
      · rfl
      · have gw' : GoodE w' := ⟨gs.sorted.1.1, gs.clean.1, gs.fine (some w') f List.mem_cons_self w' rfl⟩
        rw [idExpr_toLTm_eq okp okq gw']

private theorem idA_ofD_idx {k : ℕ} {Mp Mq : MDesc} {w : Expr} {f : NONote} {t : Cnf}
    (ok : (Gen.Desc.idx ((some w, f) :: t)).Ok) :
    idA k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) (ofD (.idx ((some w, f) :: t))) =
      idA k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) (toLAt (MDesc.ofExpr w)) := by
  set cs : Cnf := (some w, f) :: t
  have gc := ok.1
  have gw : GoodE w := ⟨gc.sorted.1.1, gc.clean.1, gc.fine (some w) f List.mem_cons_self w rfl⟩
  have pc : Pos cs := ok.2.1
  have ⟨nfD, vD⟩ := ofD_spec ok
  by_cases hfix : ε_ (cnfVal εF cs) = cnfVal εF cs
  · have hle : cnfVal εF cs ≤ w.val εF := by
      have es : (ω : O) ^ (cnfVal εF cs) = cnfVal εF cs := by
        have h : (ω : O) ^ (ε_ (cnfVal εF cs)) = ε_ (cnfVal εF cs) := eps_range _
        rwa [hfix] at h
      have hge : w.val εF ≤ cnfVal εF cs :=
        (le_sum_iff epsilon_jump gc.sorted (Expr.val_eps epsilon_jump w)
          (w.val_ge_coreBound epsilon_jump)).mpr le_rfl
      exact (le_sum_iff epsilon_jump gc.sorted es ((w.val_ge_coreBound epsilon_jump).trans hge)).mp le_rfl
    have hge : w.val εF ≤ cnfVal εF cs :=
      (le_sum_iff epsilon_jump gc.sorted (Expr.val_eps epsilon_jump w)
        (w.val_ge_coreBound epsilon_jump)).mpr le_rfl
    have heq : cnfVal εF cs = w.val εF := le_antisymm hle hge
    have ⟨nfw, vw⟩ := toLAt_spec (MDesc.ofExpr_ok gw)
    have hEqAt : ofD (.idx cs) = toLAt (MDesc.ofExpr w) :=
      LAt.inj nfD nfw (by rw [vD, vw, Gen.Desc.rank, hfix, heq, MDesc.ofExpr_rank])
    rw [hEqAt]
  · have ⟨nft, vt⟩ := toLTm_spec (MCnf.ofCnf_ok gc pc)
    have hnfIx : (LAt.ix (toLTm (MCnf.ofCnf cs))).Nf := ⟨nft, by rw [vt, MCnf.ofCnf_val]; exact hfix⟩
    have hEqAt : ofD (.idx cs) = LAt.ix (toLTm (MCnf.ofCnf cs)) :=
      LAt.inj nfD hnfIx (by rw [vD, LAt.val, vt, MCnf.ofCnf_val]; rfl)
    rw [hEqAt, idA, idT_ofCnf k Mp Mq gc pc]

mutual
  theorem idM_toLTm_eq {k : ℕ} {Mp Mq : MDesc} (okp : Mp.Ok) (okq : Mq.Ok) :
      ∀ {M : MDesc}, M.Ok →
        toLTm (idM k Mp Mq M) = idA k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) (toLAt M)
    | .base (.low f), ok => by
      simp only [idM, toLTm, toLAt]
      have ⟨nfD, vD⟩ := ofD_spec (D := .low f) ok
      have ⟨nff, vf⟩ := noteO_spec f.2
      have hne : ε_ f.repr ≠ f.repr := fun heq => by
        have h1 : (ω : O) ^ f.repr = f.repr := by
          have := eps_range f.repr
          dsimp only at this
          rwa [heq] at this
        exact nonote_not_eps f h1
      have hEq : ofD (.low f) = .ix (noteO f.1) :=
        LAt.inj nfD ⟨nff, by rw [vf]; exact hne⟩ (by rw [vD, LAt.val, vf]; rfl)
      rw [hEq, idA]
      exact (idT_noteO k _ _ f.1).symm
    | .base (.idx c), ok => by
      obtain ⟨gc, pc, w, f, t, rfl⟩ := ok
      have hok : (Gen.Desc.idx ((some w, f) :: t)).Ok := ⟨gc, pc, w, f, t, rfl⟩
      have gw : GoodE w := ⟨gc.sorted.1.1, gc.clean.1, gc.fine (some w) f List.mem_cons_self w rfl⟩
      simp only [idM, toLAt]
      rw [idExpr_toLTm_eq okp okq gw, idA_ofD_idx hok]
    | .part j Lp Lq J, ok => by
      have ⟨nfp, _⟩ := toLAt_spec okp
      have ⟨nfq, _⟩ := toLAt_spec okq
      have ⟨okLp, okLq, _, _, okJ, _, _, _, _⟩ := ok
      have ⟨nfa, _⟩ := toLAt_spec ok
      rw [idM]
      rw [toLAt, idA]
      have nfa' : (LAt.mv j (.at (toLAt Lp) .z) (.at (toLAt Lq) .z) (toLTm J)).Nf := nfa
      simp only [cmpM_eq_iff_at okp okLp, cmpM_eq_iff_at okq okLq]
      rw [cmpM, toLAt, cmpTA_at_z_of_nf nfp nfa', cmpM, toLAt, cmpTA_at_z_of_nf nfq nfa']
      split_ifs
      · rfl
      · rfl
      · simp [toLTm, toLAt]; rfl
      · rfl
      · rw [mcMax_toLTm, mcMax_toLTm, idM_toLTm_eq okp okq okLp, idM_toLTm_eq okp okq okLq,
          idMC_toLTm_eq okp okq okJ]
        rfl

  theorem idMC_toLTm_eq {k : ℕ} {Mp Mq : MDesc} (okp : Mp.Ok) (okq : Mq.Ok) :
      ∀ {J : MCnf}, J.Ok →
        toLTm (idMC k Mp Mq J) = idT k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) (toLTm J)
    | .nil, _ => rfl
    | .cons none f _, _ => by
      simp only [idMC, toLTm, idT]
      exact (idT_noteO k _ _ f.1).symm
    | .cons (some u) f _, ok => by
      simp only [idMC, toLTm]
      split_ifs
      · simp only [idT, idM_toLTm_eq okp okq ok.1]
      · simp only [idT, idM_toLTm_eq okp okq ok.1]
end

/-- `idM` satisfies `LNear` for `sectionAfter (stage εF k) Mp.rank Mq.rank` at `M₀.rank`. -/
theorem idM_near {k : ℕ} {Mp Mq M₀ : MDesc} (okp : Mp.Ok) (okq : Mq.Ok) (ok0 : M₀.Ok) :
    LNear (sectionAfter (stage εF k) Mp.rank Mq.rank) M₀.rank (toLTm (idM k Mp Mq M₀)) := by
  have ⟨nfp, vp⟩ := toLAt_spec okp
  have ⟨nfq, vq⟩ := toLAt_spec okq
  have ⟨nf0, v0⟩ := toLAt_spec ok0
  have kn : LKNf (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) :=
    ⟨nf_atom nfp, nf_atom nfq, by rw [vat, vz, add_zero, vq]; exact Mq.rank_pos okq⟩
  have h := idA_spec (i := k) kn (toLAt M₀) nf0
  rw [vat, vz, add_zero, vat, vz, add_zero, vp, vq, v0] at h
  rwa [idM_toLTm_eq okp okq ok0]

private theorem idExpr_ok_fine {k : ℕ} {Mp Mq : MDesc} (okp : Mp.Ok) (okq : Mq.Ok) :
    ∀ {w : Expr}, GoodE w → (idExpr k Mp Mq w).Ok ∧ MFineSum k (idExpr k Mp Mq w)
  | .seed, _ => by
    have okSeed : (MDesc.base (pureD .seed)).Ok := pureD_ok ⟨trivial, trivial, trivial⟩
    have hC : coreBound ≤ (MDesc.base (pureD .seed)).rank := by
      rw [MDesc.rank, pureD_rank, Expr.val]
    have hlt0 : (0 : O) < (ω : O) ^ ((MDesc.base (pureD .seed)).rank + (0 : NONote).repr + 1) :=
      opow_pos _ omega0_pos
    have hfine : MFine k (.base (pureD .seed)) := MDesc.ofExpr_fine (w := .seed) trivial
    rw [idExpr]
    split_ifs
    · exact ⟨⟨okSeed, hC, mfine_zero okSeed, trivial, hlt0⟩, ⟨hfine, hC, trivial⟩⟩
    · exact ⟨trivial, trivial⟩
  | .move j u v s, gw => by
    have ⟨nfp, _⟩ := toLAt_spec okp
    have ⟨nfq, _⟩ := toLAt_spec okq
    have okw := MDesc.ofExpr_ok gw
    obtain ⟨⟨wu, wv, _⟩, ⟨_, cu, cv, cs, ss⟩, ⟨_, fu, fv, fs⟩⟩ := gw
    have gu : GoodE u := ⟨wu, cu, fu.lower (Nat.zero_le _)⟩
    have gv : GoodE v := ⟨wv, cv, fv.lower (Nat.zero_le _)⟩
    have gs : Good s := ⟨ss, cs, fun o e m x ox =>
      (digs_of_fine _ fs o e m x ox).lower (Nat.zero_le _)⟩
    have ps : Pos s := none_pos_of_fine _ fs
    have oku := MDesc.ofExpr_ok gu
    have okv := MDesc.ofExpr_ok gv
    have ⟨nfu, _⟩ := toLAt_spec oku
    have ⟨nfv, _⟩ := toLAt_spec okv
    unfold idExpr
    dsimp only
    split_ifs with h1 h2 h3 h4
    · exact ⟨trivial, trivial⟩
    · rcases h2 with ⟨rfl, _, _⟩
      exact ⟨MCnf.ofCnf_ok gs ps, MCnf.ofCnf_fine gs (digs_of_fine _ fs) ps⟩
    · have hlk : LKLe k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) j
          (.at (toLAt (MDesc.ofExpr u)) .z) (.at (toLAt (MDesc.ofExpr v)) .z) :=
        (lklt_iff (nf_atom nfp) (nf_atom nfq) (nf_atom nfu) (nf_atom nfv)).mp h3
      have hkj : k ≤ j := by
        rcases hlk with h | ⟨rfl, _⟩ | ⟨rfl, _, _⟩
        · exact h.le
        · exact le_rfl
        · exact le_rfl
      have hC : coreBound ≤ (MDesc.ofExpr (.move j u v s)).rank := okw.2.2.2.2.2.2.2.2.le
      refine ⟨⟨okw, hC, mfine_zero okw, trivial, opow_pos _ omega0_pos⟩, ⟨hkj, hC, trivial⟩⟩
    · exact ⟨trivial, trivial⟩
    · have hu := idExpr_ok_fine (k := k) okp okq gu
      have hv := idExpr_ok_fine (k := k) okp okq gv
      rcases s with _ | ⟨⟨_ | w', f⟩, t⟩
      · exact ⟨mcMax_ok (mcMax_ok hu.1 hv.1) trivial, mcMax_fine (mcMax_fine hu.2 hv.2) trivial⟩
      · exact ⟨mcMax_ok (mcMax_ok hu.1 hv.1) trivial, mcMax_fine (mcMax_fine hu.2 hv.2) trivial⟩
      · have hw' := idExpr_ok_fine (k := k) okp okq
          ⟨gs.sorted.1.1, gs.clean.1, gs.fine (some w') f List.mem_cons_self w' rfl⟩
        exact ⟨mcMax_ok (mcMax_ok hu.1 hv.1) hw'.1, mcMax_fine (mcMax_fine hu.2 hv.2) hw'.2⟩

mutual
  theorem idM_ok_fine {k : ℕ} {Mp Mq : MDesc} (okp : Mp.Ok) (okq : Mq.Ok) :
      ∀ {M : MDesc}, M.Ok → (idM k Mp Mq M).Ok ∧ MFineSum k (idM k Mp Mq M)
    | .base (.low _), _ => ⟨trivial, trivial⟩
    | .base (.idx c), ok => by
      obtain ⟨gc, _, w, f, t, rfl⟩ := ok
      exact idExpr_ok_fine okp okq
        ⟨gc.sorted.1.1, gc.clean.1, gc.fine (some w) f List.mem_cons_self w rfl⟩
    | .part j Lp Lq J, ok => by
      have ⟨nfp, _⟩ := toLAt_spec okp
      have ⟨nfq, _⟩ := toLAt_spec okq
      have ⟨okLp, okLq, _, _, okJ, fJ, _, _, hGtC⟩ := ok
      have ⟨nfLp, _⟩ := toLAt_spec okLp
      have ⟨nfLq, _⟩ := toLAt_spec okLq
      rw [idM]
      split_ifs with h1 h2 h3 h4
      · exact ⟨trivial, trivial⟩
      · rcases h2 with ⟨rfl, _, _⟩
        exact ⟨okJ, fJ⟩
      · have hlk : LKLe k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) j
            (.at (toLAt Lp) .z) (.at (toLAt Lq) .z) :=
          (lklt_iff (nf_atom nfp) (nf_atom nfq) (nf_atom nfLp) (nf_atom nfLq)).mp h3
        have hkj : k ≤ j := by
          rcases hlk with h | ⟨rfl, _⟩ | ⟨rfl, _, _⟩
          · exact h.le
          · exact le_rfl
          · exact le_rfl
        refine ⟨⟨ok, hGtC.le, mfine_zero ok, trivial, opow_pos _ omega0_pos⟩, ⟨hkj, hGtC.le, trivial⟩⟩
      · exact ⟨trivial, trivial⟩
      · have hp := idM_ok_fine (k := k) okp okq okLp
        have hq := idM_ok_fine (k := k) okp okq okLq
        have hJ := idMC_ok_fine (k := k) okp okq okJ
        exact ⟨mcMax_ok (mcMax_ok hp.1 hq.1) hJ.1, mcMax_fine (mcMax_fine hp.2 hq.2) hJ.2⟩

  theorem idMC_ok_fine {k : ℕ} {Mp Mq : MDesc} (okp : Mp.Ok) (okq : Mq.Ok) :
      ∀ {J : MCnf}, J.Ok → (idMC k Mp Mq J).Ok ∧ MFineSum k (idMC k Mp Mq J)
    | .nil, _ => ⟨trivial, trivial⟩
    | .cons none _ _, _ => ⟨trivial, trivial⟩
    | .cons (some _) _ _, ok => idM_ok_fine okp okq ok.1
end


/-! ## Section 4: Runnable Mutual Block & Name Compiler (`mBlock`, `mWrite`, `mName`, `nameM`) -/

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

/-- Any `Spare` together with a `Segment` and `History` yields full `Recorded` (upgrading
`InPlace E (U ++ T (slot U))` to `InPlace E (ready U)` via `ready_prefix`). -/
private theorem spare_recorded {E : Pat} {T : ℕ → Pat} {U : Pat} {z : O} {k : ℕ} {log : List Line}
    (p : Spare E T U z) (s : Segment T) (hist : History E epsStep εF k log z) :
    Recorded E epsStep εF k (U, log) z :=
  ⟨p.toBase, p.free.trans (.pre (ready_prefix s p.len) (.refl _)), hist⟩

/-- Upgrade `descBlock_hits` to additionally provide `Recorded` whenever `coreBound ≤ D.rank`. -/
theorem descBlock_recorded {n k : ℕ} {D : GDesc}
    (ok : D.Ok) (fD : FineDesc k D) (ln : lastDesc D ≤ n) :
    ∃ r, Hits (descBlock D) r ∧
      Here (ceilingRows epsStep n) r.1 D.rank ∧
      History (ceilingRows epsStep n) epsStep εF k r.2 D.rank ∧
      (coreBound ≤ D.rank → Recorded (ceilingRows epsStep n) epsStep εF k r D.rank) := by
  cases D with
  | low f =>
    obtain ⟨r, hr, hHere, hHist⟩ := descBlock_hits ok fD ln
    exact ⟨r, hr, hHere, hHist, fun hC => absurd hC (not_le.mpr (low_lt_core f))⟩
  | idx c =>
    have g := epsilon_jump
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    set cs := (some w, f) :: t
    have lw : lastStage w ≤ n := (le_max_left _ _).trans ln
    obtain ⟨r, hr, sp⟩ := writeF_spareAt g (gc.fine _ _ List.mem_cons_self w rfl) gc.clean.1 lw
    obtain ⟨s, hs, ws⟩ := (writeF_aux g n (cnfWt cs + 1)).2 k cs (Nat.lt_succ_self _) ln
      fD gc.clean gc.sorted
    have hB : Block (ceilingRows epsStep n) (ceilingAt (stage εF n)) :=
      ceiling_block (support g n)
    have wc : w.val εF ≤ cnfVal εF cs :=
      (le_sum_iff g gc.sorted (Expr.val_eps g w) (w.val_ge_coreBound g)).mpr le_rfl
    obtain ⟨Y, hY, sy⟩ := spend_fixedR hB g.advances g.eps sp ws.cost (expr_fixed w) wc
      (fun x lt fx => by
        have fx : ε_ x = x := fx
        have es : (ω : O) ^ x = x := by
          have h : (ω : O) ^ (ε_ x) = ε_ x := eps_range x
          rwa [fx] at h
        refine lt_of_not_ge fun h => ?_
        exact absurd ((le_sum_iff g gc.sorted es ((w.val_ge_coreBound g).trans lt.le)).mp h)
          (not_le.mpr lt))
    exact ⟨(Y, s.2), hr.next (hs.next (hY.next (ret_hits _))),
      sy.here g.toSegment, history_eps ws.past,
      fun _ => spare_recorded sy g.toSegment (history_eps ws.past)⟩

private theorem written_cons_none {E Y : Pat} {k fuel : ℕ} {f : NONote} {v₁ : Letters} {y : O}
    (hpref : factorRows <+: E) (hk : pickQ f fuel = some Y)
    (q : Written E epsStep εF k v₁ y)
    (hlt : y < (ω : O) ^ (f.repr + 1)) (hpos : 0 < f.repr) :
    Written E epsStep εF k (Y :: v₁.1, v₁.2) ((ω : O) ^ f.repr + y) := by
  obtain ⟨b, d⟩ := pickQ_sound hk
  have hHere : Here E Y ((ω : O) ^ f.repr) := ⟨b, .pre hpref d⟩
  have hlt' : (ω : O) ^ f.repr + y < (ω : O) ^ f.repr * ω := by
    rw [← Ordinal.opow_add_one]
    exact isPrincipal_add_omega0_opow (f.repr + 1)
      ((Ordinal.isNormal_opow one_lt_omega0).strictMono (Order.lt_succ f.repr)) hlt
  have hsz : ω ≤ (ω : O) ^ f.repr + y := by
    have h1 : (1 : O) ≤ f.repr := by simpa using Order.succ_le_of_lt hpos
    exact ((opow_one (ω : O)).symm.trans_le (opow_le_opow_right omega0_pos h1)).trans le_self_add
  refine ⟨.cons hHere q.cost hlt', .inr hsz, ?_⟩
  constructor
  · intro r hr
    obtain ⟨a, b', z, t, hle⟩ := q.past.bounded r hr
    exact ⟨a, b', z, t, hle.trans le_add_self⟩
  · intro j a b' z t hl hc hu hv hw
    have hm := q.past.closed hl hc hu hv hw
    have hf : (ω : O) ^ f.repr < t := by
      have h1 : f.repr < t := ((nonote_repr_lt_coreBound f).trans_le hc).trans hu
      exact ((Ordinal.isNormal_opow one_lt_omega0).strictMono h1).trans_eq hv.eps
    rw [← hv.eps] at hf hm ⊢
    exact isPrincipal_add_omega0_opow _ hf hm

private theorem written_cons_some {E Y : Pat} {k fuel : ℕ} {f : NONote}
    {u₁ : Result} {v₁ : Letters} {x y : O}
    (p : Recorded E epsStep εF k u₁ x) (hk : pickQ f fuel = some Y)
    (q : Written E epsStep εF k v₁ y) (hlt : y < (ω : O) ^ (x + f.repr + 1)) :
    Written E epsStep εF k (putLetter u₁ Y v₁) ((ω : O) ^ (x + f.repr) + y) := by
  have hlt' : (ω : O) ^ (x + f.repr) + y < (ω : O) ^ (x + f.repr) * ω := by
    rw [← Ordinal.opow_add_one]
    exact isPrincipal_add_omega0_opow (x + f.repr + 1)
      ((Ordinal.isNormal_opow one_lt_omega0).strictMono (Order.lt_succ _)) hlt
  have hsz : ω ≤ (ω : O) ^ (x + f.repr) + y :=
    (p.large.trans (p.eps.symm.trans_le (opow_le_opow_right omega0_pos le_self_add))).trans
      le_self_add
  exact ⟨.cons (letterQ p hk) q.cost hlt', .inr hsz, p.past.digit q.past p.eps f⟩

/- Mutual runnable compiler for nested low-part descriptors `MDesc` and nested CNF sums `MCnf`. -/
mutual
  def mBlock : MDesc → Trial Result
    | .base D => descBlock D
    | .part j Dp Dq J =>
        (mBlock Dp).thenDo fun rp =>
        (mBlock Dq).thenDo fun rq =>
        (mWrite J).thenDo fun rJ =>
        (chooseBaseR j rp.1 rq.1 (rp.2 ++ rq.2 ++ rJ.2)).thenDo fun U =>
        (runMoveR (lifted epsStep j) U rp.1 rq.1 rJ.1).thenDo fun Y =>
        ret (Y, ⟨j, rp.1, rq.1, Y⟩ :: (rp.2 ++ rq.2 ++ rJ.2))

  def mWrite : MCnf → Trial Letters
    | .nil => ret ([], [])
    | .cons none f r =>
        (smallTrialQ f).thenDo fun Y =>
        (mWrite r).thenDo fun t =>
        ret (Y :: t.1, t.2)
    | .cons (some u) f r =>
        (mBlock u).thenDo fun a =>
        (smallTrialQ f).thenDo fun Y =>
        (mWrite r).thenDo fun t =>
        ret (putLetter a Y t)
end

/- Mutual soundness & totality of `(mBlock, mWrite)`. -/
mutual
  theorem mBlock_hits {n : ℕ} :
      ∀ {M : MDesc} {k : ℕ}, M.Ok → MFine k M → M.last ≤ n →
        ∃ r, Hits (mBlock M) r ∧
          Here (ceilingRows epsStep n) r.1 M.rank ∧
          History (ceilingRows epsStep n) epsStep εF k r.2 M.rank ∧
          (coreBound ≤ M.rank → Recorded (ceilingRows epsStep n) epsStep εF k r M.rank)
    | .base _, _, ok, fD, ln => by
      rw [mBlock]
      exact descBlock_recorded ok fD ln
    | .part j Dp Dq J, k, ok, fM, ln => by
      have g := epsilon_jump
      obtain ⟨okp, okq, fp, fq, okJ, fJ, hcoeffLt, hltJ, hGtC⟩ := ok
      have hkj : k ≤ j := fM
      have hj : j ≤ n := (le_max_left _ _).trans ln
      have lp : Dp.last ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans ln
      have lq : Dq.last ≤ n :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ln
      have lJ : J.last ≤ n :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ln
      obtain ⟨rp, hrp, hpHere, hpHist, _⟩ := mBlock_hits okp fp lp
      obtain ⟨rq, hrq, hqHere, hqHist, _⟩ := mBlock_hits okq fq lq
      obtain ⟨rJ, hrJ, wsJ⟩ := mWrite_hits okJ fJ lJ
      have hB : Block (ceilingRows epsStep n) (ceilingAt (stage εF n)) := ceiling_block (support g n)
      have hposLt : Dp.rank < (MDesc.part j Dp Dq J).rank := MDesc.part_pos_lt j Dp Dq J
      have hbm : beforeMove (ceilingRows epsStep n) epsStep εF (rp.2 ++ rq.2 ++ rJ.2)
          (MDesc.part j Dp Dq J).rank :=
        ((hpHist.earlier hposLt).merge (hqHist.earlier hcoeffLt)).merge (wsJ.past.earlier hltJ)
      obtain ⟨U, z, hU, hOrig, hzCore, hzLt, hDom⟩ :=
        choose_specR_any hB hpHere hqHere (root_spare g hj) hGtC hbm
      have hBounds := hpHist.bounds g hqHist wsJ.past hzCore hDom (Dq.rank_pos okq)
      obtain ⟨Y, hY, hSpare⟩ := run_moveR hB (support g j) hpHere hqHere hOrig wsJ.cost hBounds
        wsJ.sz (Dq.rank_gt_one okq) hcoeffLt hzLt
      let entry : Line := ⟨j, rp.1, rq.1, Y⟩
      have hLog : Logged (ceilingRows epsStep n) epsStep εF entry Dp.rank Dq.rank
          (sectionAfter (stage εF j) Dp.rank Dq.rank J.val) :=
        ⟨hpHere, hqHere, hSpare, ⟨_, rfl⟩, Dq.rank_pos okq, hposLt, hcoeffLt⟩
      have hHist := (History.move g hpHist hqHist wsJ.past hLog hltJ).weaken hkj
      have hSeg := (linked_level hpHere.block hqHere.block (support g j)).toSegment
      rw [mBlock]
      exact ⟨(Y, entry :: (rp.2 ++ rq.2 ++ rJ.2)),
        hrp.next (hrq.next (hrJ.next (hU.next (hY.next (ret_hits _))))),
        hSpare.here hSeg, hHist, fun _ => spare_recorded hSpare hSeg hHist⟩

  theorem mWrite_hits {n : ℕ} :
      ∀ {J : MCnf} {k : ℕ}, J.Ok → MFineSum k J → J.last ≤ n →
        ∃ r, Hits (mWrite J) r ∧ Written (ceilingRows epsStep n) epsStep εF k r J.val
    | .nil, _, _, _, _ => by
      rw [mWrite]
      exact ⟨([], []), ret_hits _, Written.nil⟩
    | .cons none f r, k, ok, fS, ln => by
      obtain ⟨okr, hpos, hlt⟩ := ok
      obtain ⟨_, fSr⟩ := fS
      obtain ⟨fuel, Y, hk⟩ := pickQ_total f
      have hY : Hits (smallTrialQ f) Y := ⟨fuel, hk⟩
      obtain ⟨t, ht, wt⟩ := mWrite_hits okr fSr ln
      rw [mWrite]
      exact ⟨(Y :: t.1, t.2), hY.next (ht.next (ret_hits _)),
        written_cons_none (List.prefix_append _ _) hk wt hlt hpos⟩
    | .cons (some u) f r, k, ok, fS, ln => by
      obtain ⟨oku, huC, _, okr, hlt⟩ := ok
      obtain ⟨fu, _, fSr⟩ := fS
      have lu : u.last ≤ n := (le_max_left _ _).trans ln
      have lr : r.last ≤ n := (le_max_right _ _).trans ln
      obtain ⟨a, ha, _, _, hRec⟩ := mBlock_hits oku fu lu
      obtain ⟨fuel, Y, hk⟩ := pickQ_total f
      have hY : Hits (smallTrialQ f) Y := ⟨fuel, hk⟩
      obtain ⟨t, ht, wt⟩ := mWrite_hits okr fSr lr
      rw [mWrite]
      exact ⟨putLetter a Y t, ha.next (hY.next (ht.next (ret_hits _))),
        written_cons_some (hRec huC) hk wt hlt⟩
end

def mName (M : MDesc) : Trial (List Step) :=
  (mBlock M).thenDo fun r => atRootR epsStep M.last r.1

def nameM (fuel : ℕ) (M : MDesc) : Option CutAddr :=
  ((mName M).run fuel).map fun m => toE (M.last, m)

theorem mName_hits {M : MDesc} (ok : M.Ok) :
    ∃ m, Hits (mName M) m ∧ denotesC epsStep (M.last, m) M.rank := by
  have g := epsilon_jump
  obtain ⟨r, hr, hHere, _, _⟩ := mBlock_hits ok (mfine_zero ok) le_rfl
  obtain ⟨ms, hms, hCut⟩ := atRootR_hits g hHere
  obtain ⟨_, _, _, he, hm, _⟩ := nameCut_sound g hCut
  rw [hasRankRaw_unique he hHere.block.rank] at hm
  exact ⟨ms, hr.next hms, hm⟩

theorem nameM_sound {M : MDesc} {fuel : ℕ} {i : CutAddr}
    (ok : M.Ok) (h : nameM fuel M = some i) : denotesE epsStep i M.rank := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m', hit, d⟩ := mName_hits ok
  obtain rfl := trial_value hit hm
  exact denotesE_of d

theorem nameM_total {M : MDesc} (ok : M.Ok) :
    RoadCrossRoot.Compose.Some' fun fuel => nameM fuel M := by
  obtain ⟨m, ⟨N, hit⟩, _⟩ := mName_hits ok
  refine ⟨N, fun fuel hf => ?_⟩
  change (((mName M).run fuel).map _).isSome = true
  rw [(mName M).stays hf hit]
  rfl

/-! ## Section 5: Full Recursive Closure (`mPart_word_named`) & Concrete Nested-Index Witness -/

/-- No single-term `Cnf` `[(q, g)]` with `0 < g.repr` evaluates to an epsilon number. -/
theorem singleton_not_eps (q : Option Expr) (g : NONote) (hg : 0 < g.repr) :
    (ω : O) ^ (cnfVal εF [(q, g)]) ≠ cnfVal εF [(q, g)] := by
  intro heps
  cases q with
  | none =>
    have hval : cnfVal εF [(none, g)] = (ω : O) ^ g.repr := by simp [cnfVal]
    rw [hval] at heps
    have hfix : (ω : O) ^ g.repr = g.repr :=
      (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective heps
    exact (onote_lt_opow_self g.2).ne' hfix
  | some w =>
    have hval : cnfVal εF [(some w, g)] = (ω : O) ^ (w.val εF + g.repr) := by simp [cnfVal]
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

/-- A block `U` realizes a nested descriptor `M : MDesc` when `Block U M.rank`, `M.Ok`, and
`0 < U.length`. -/
structure MReads (U : Pat) (M : MDesc) : Prop where
  block : Block U M.rank
  ok : M.Ok
  len : 0 < U.length

/-- Lift any `Gen.Reads U D` into `MReads U (.base D)`. -/
theorem MReads.ofGen {U : Pat} {D : GDesc} (r : Gen.Reads U D) : MReads U (.base D) :=
  ⟨r.block, r.ok, r.len⟩

private theorem opRows_prefix (o : Op) (U S : Pat) : U <+: opRows o U S := by
  cases o with
  | opn => exact List.prefix_append U S
  | cls =>
    change U <+: U ++ S ++ _
    exact (List.prefix_append U S).trans (List.prefix_append (U ++ S) _)
  | inn =>
    change U <+: U ++ S ++ _ ++ _
    exact ((List.prefix_append U S).trans (List.prefix_append (U ++ S) _)).trans
      (List.prefix_append _ _)

/-- **Full recursive closure of low-part naming (`mPart_word_named`)**:
For ANY closing or interior word (`o = .cls` or `o = .inn`, arbitrary `e : Wrd` with
`e.inc = some c` and `Digs (Fine k) c`) over ANY `MReads`-realized nested descriptor base `M₀`
with `coreBound ≤ M₀.rank` and ANY `MReads`-realized nested parts `Mp, Mq` (arbitrary nesting
depth, `< C` or `≥ C`), the resulting block is realized by a concrete nested descriptor
`M' := MDesc.part k Mp Mq (MCnf.add (idM k Mp Mq M₀) (MCnf.ofCnf d))` with:
- `MReads (opRows o U (...)) M'` (so `M'` feeds directly into further steps as base OR part!),
- `coreBound < M'.rank` and `M'.rank < height εF`,
- normal-form `(toLAt M').Nf ∧ (toLAt M').val = M'.rank` (hence decidable `cmpM` agrees with `<`),
- constructive walk-name soundness (`nameM_sound`) and totality (`nameM_total`). -/
theorem mPart_word_named {k : ℕ} {U P Q : Pat} {M₀ Mp Mq : MDesc} {c : Cnf} {o : Op}
    (rU : MReads U M₀) (hC : coreBound ≤ M₀.rank)
    (rP : MReads P Mp) (rQ : MReads Q Mq)
    (fp : MFine k Mp) (fq : MFine k Mq)
    {e : Wrd} (he : e.inc = some c) (fc : Digs (Fine k) c) (ho : o ≠ .opn) :
    ∃ d, opAmt o c = some d ∧
      let M' := MDesc.part k Mp Mq (MCnf.add (idM k Mp Mq M₀) (MCnf.ofCnf d))
      MReads (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U))) M' ∧
      coreBound < M'.rank ∧
      (toLAt M').Nf ∧ (toLAt M').val = M'.rank ∧ M'.rank < height εF ∧
      (∀ fuel i, nameM fuel M' = some i → denotesE epsStep i M'.rank) ∧
      RoadCrossRoot.Compose.Some' (fun fuel => nameM fuel M') := by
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
  have fMd : MFineSum k (MCnf.ofCnf d) := MCnf.ofCnf_fine gd fd pd
  have okMd : (MCnf.ofCnf d).Ok := MCnf.ofCnf_ok gd pd
  have neMd : MCnf.ofCnf d ≠ .nil := by
    cases d with
    | nil => exact absurd rfl nd
    | cons p _ => rcases p with ⟨_ | w, f⟩ <;> simp [MCnf.ofCnf]
  have ⟨okI, fI⟩ := idM_ok_fine (k := k) rP.ok rQ.ok rU.ok
  set I := idM k Mp Mq M₀
  set J := MCnf.add I (MCnf.ofCnf d)
  have ⟨okJ, valJ⟩ := MCnf.add_spec okI okMd
  rw [MCnf.ofCnf_val] at valJ
  have fJ : MFineSum k J := MCnf.add_fine fI fMd
  have neJ : J ≠ .nil := MCnf.add_ne_nil_right neMd
  have om : ω ≤ cnfVal εF d := omega_le_sum pd nd
  have hnear := idM_near (k := k) rP.ok rQ.ok rU.ok
  have hIval : (toLTm I).val = I.val := (toLTm_spec okI).2
  have hlo : I.val ≤ offset (sectionAfter (stage εF k) Mp.rank Mq.rank) M₀.rank := by
    rw [← hIval]; exact hnear.lo
  have hhi : offset (sectionAfter (stage εF k) Mp.rank Mq.rank) M₀.rank ≤ I.val + 1 := by
    rw [← hIval]; exact hnear.hi
  have j := support epsilon_jump k
  have nS := section_normal j.normal j.eps Mp.rank Mq.rank
  have hr : level Mp.rank (stage εF k) Mq.rank
      (offset (level Mp.rank (stage εF k) Mq.rank) M₀.rank + cnfVal εF d) =
      sectionAfter (stage εF k) Mp.rank Mq.rank J.val := by
    rw [rank_via_section j.normal j.eps (Mq.rank_pos rQ.ok) _ om,
      absorb_one hlo hhi om, ← valJ]
  have hJlt : J.val < sectionAfter (stage εF k) Mp.rank Mq.rank J.val := by
    rw [valJ]
    exact add_opAmt_lt_section k Mp.rank Mq.rank I.val ho hd gc pc
  have hGtC : coreBound < sectionAfter (stage εF k) Mp.rank Mq.rank J.val := by
    have hMlt : M₀.rank < sectionAfter (stage εF k) Mp.rank Mq.rank
        (offset (sectionAfter (stage εF k) Mp.rank Mq.rank) M₀.rank + 1) := by
      by_contra hle
      have h1 := offset_mono nS (not_lt.mp hle)
      rw [offset_point nS] at h1
      exact not_lt.mpr h1 ((Order.lt_succ _).trans (Order.lt_succ _))
    have h2 : (2 : O) ≤ cnfVal εF d := (Ordinal.natCast_lt_omega0 2).le.trans om
    have hle : offset (sectionAfter (stage εF k) Mp.rank Mq.rank) M₀.rank + 1 ≤ J.val := by
      rw [valJ]
      calc offset (sectionAfter (stage εF k) Mp.rank Mq.rank) M₀.rank + 1
          ≤ (I.val + 1) + 1 := add_le_add_left hhi 1
        _ = I.val + 2 := by rw [add_assoc, show (1 : O) + 1 = 2 by norm_num]
        _ ≤ I.val + cnfVal εF d := add_le_add_right h2 I.val
    exact (hC.trans_lt hMlt).trans_le (nS.strictMono.monotone hle)
  have jl := linked_level rP.block rQ.block j
  have bl := jump_op jl rU.block (M₀.rank_eps rU.ok) rU.len o
    (S := e.den (inscribe (atBlock P) Q (lifted epsStep k))) sp pc (vd ▸ om)
  rw [← vd, hr] at bl
  let M' : MDesc := .part k Mp Mq J
  have okM' : M'.Ok := ⟨rP.ok, rQ.ok, fp, fq, okJ, fJ, MDesc.part_coeff_lt okJ neJ, hJlt, hGtC⟩
  have hlen : 0 < (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U))).length :=
    lt_of_lt_of_le rU.len (opRows_prefix o U _).length_le
  have rM' : MReads (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U))) M' :=
    ⟨bl, okM', hlen⟩
  have ⟨nfM', valM'⟩ := toLAt_spec okM'
  exact ⟨d, hd, rM', hGtC, nfM', valM', M'.rank_lt_height okM',
    fun _ _ h => nameM_sound okM' h, nameM_total okM'⟩

/-! ### Concrete Nested-Index Witness (Unrepresentable in `LDesc`) & Kernel-Verified Order Chain -/

private theorem good_seed_m : GoodE .seed := ⟨trivial, trivial, trivial⟩

private theorem factor_mreads : MReads factorRows (.base (pureD .seed)) :=
  MReads.ofGen ⟨by rw [pureD_rank, Expr.val]; exact factor_block, pureD_ok good_seed_m, by decide⟩

private theorem tape0_mreads : MReads (DotCrossRootGapCompile.tape 0) (.base (.low 0)) :=
  MReads.ofGen ⟨by simpa [Gen.Desc.rank] using (DotCrossRootGapCompile.tape_ok 0).1, trivial, by decide⟩

/-- Low base `ε_ 0` as an `MDesc`. -/
def witnessEps0 : MDesc := .base (.low 0)

/-- Core base `coreBound` as an `MDesc`. -/
def witnessCore : MDesc := .base (pureD .seed)

/-- Stage-1 both-low closing witness:
`M₁ = sectionAfter (stage εF 1) ε_0 ε_0 (C + ω)`, produced by `mPart_word_named` at `k = 1`,
`o = .cls`, `e = Wrd.one`. -/
def witnessStage1 : MDesc :=
  .part 1 witnessEps0 witnessEps0 (.cons (some witnessCore) 0 (.cons none nOne .nil))

/-- **Genuinely nested-index witness (unrepresentable in `LDesc`)**:
Feeding `witnessStage1` (a stage-1 both-low closing, `> C`) as the base `M₀` into a stage-0
both-low closing (`k = 0`, `Dp = Dq = ε_0 < C`, `o = .cls`, `e = Wrd.one`) yields
`M₂ = sectionAfter (stage εF 0) ε_0 ε_0 (ω ^ M₁ + ω)`, whose index summand `some M₁` is itself
a non-expression both-low closing descriptor! -/
def witnessNestedIdx : MDesc :=
  .part 0 witnessEps0 witnessEps0 (.cons (some witnessStage1) 0 (.cons none nOne .nil))

theorem witnessNestedIdx_realized :
    let P := DotCrossRootGapCompile.tape 0
    let U₁ := opRows .cls factorRows (Wrd.one.den (inscribe (atBlock P) P (lifted epsStep 1)) (slot factorRows))
    let U₂ := opRows .cls U₁ (Wrd.one.den (inscribe (atBlock P) P (lifted epsStep 0)) (slot U₁))
    MReads U₁ witnessStage1 ∧ MReads U₂ witnessNestedIdx ∧
    (∀ fuel i, nameM fuel witnessNestedIdx = some i → denotesE epsStep i witnessNestedIdx.rank) ∧
    RoadCrossRoot.Compose.Some' (fun fuel => nameM fuel witnessNestedIdx) := by
  have he : Wrd.one.inc = some [(none, 0)] := rfl
  have fc : ∀ k, Digs (Fine k) [(none, 0)] := fun _ _ _ m _ hw => by
    have := (Prod.mk.inj (List.mem_singleton.mp m)).1
    rw [this] at hw; cases hw
  have h1 := mPart_word_named (k := 1) (o := .cls) factor_mreads
    (by simp [MDesc.rank, pureD_rank, Expr.val]) tape0_mreads tape0_mreads trivial trivial
    he (fc 1) (by decide)
  obtain ⟨d₁, hd₁, rU₁, hC₁, _, _, _, _, _⟩ := h1
  have hcls : opAmt .cls [(none, 0)] = some [(none, nOne)] := by
    have h0 : (0 : NONote) < wDigit 0 := by
      show (0 : O) < (wDigit 0).repr
      simp [wDigit, NONote.ofNat, NONote.repr]
    simp only [opAmt, cnfMulPow, nOne]
    rw [if_pos h0]; rfl
  have hd₁_eq : d₁ = [(none, nOne)] := Option.some.inj (hd₁.symm.trans hcls)
  have hM₁_eq : MDesc.part 1 (.base (.low 0)) (.base (.low 0))
      (MCnf.add (idM 1 (.base (.low 0)) (.base (.low 0)) (.base (pureD .seed))) (MCnf.ofCnf d₁)) =
      witnessStage1 := by
    subst hd₁_eq; rfl
  rw [hM₁_eq] at rU₁ hC₁
  have h2 := mPart_word_named (k := 0) (o := .cls) rU₁ hC₁.le tape0_mreads tape0_mreads
    trivial trivial he (fc 0) (by decide)
  obtain ⟨d₂, hd₂, rU₂, _, _, _, _, hsound, htotal⟩ := h2
  have hd₂_eq : d₂ = [(none, nOne)] := Option.some.inj (hd₂.symm.trans hcls)
  have hM₂_eq : MDesc.part 0 (.base (.low 0)) (.base (.low 0))
      (MCnf.add (idM 0 (.base (.low 0)) (.base (.low 0)) witnessStage1) (MCnf.ofCnf d₂)) =
      witnessNestedIdx := by
    subst hd₂_eq; rfl
  rw [hM₂_eq] at rU₂ hsound htotal
  exact ⟨rU₁, rU₂, hsound, htotal⟩

/-- Kernel-verified (`rfl`) strict ordering chain via `cmpM`:
`ε_0 < C < witnessStage1 < witnessNestedIdx`. -/
theorem witness_chain_cmpM :
    cmpM witnessEps0 witnessCore = .lt ∧
    cmpM witnessCore witnessStage1 = .lt ∧
    cmpM witnessStage1 witnessNestedIdx = .lt :=
  ⟨rfl, rfl, rfl⟩

/-- The corresponding genuine ordinal inequalities `ε_0 < C < M₁.rank < M₂.rank` follow directly
from `cmpM_spec` and `witness_chain_cmpM`. -/
theorem witness_chain_ranks :
    witnessEps0.rank < witnessCore.rank ∧
    witnessCore.rank < witnessStage1.rank ∧
    witnessStage1.rank < witnessNestedIdx.rank := by
  have ⟨r₁, r₂, _, _⟩ := witnessNestedIdx_realized
  have ok0 : witnessEps0.Ok := tape0_mreads.ok
  have okC : witnessCore.Ok := factor_mreads.ok
  exact ⟨cmpM_spec ok0 okC, cmpM_spec okC r₁.ok, cmpM_spec r₁.ok r₂.ok⟩

end LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure

#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.toLAt_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.cmpM_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.cmpMC_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.idM_near
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.mBlock_hits
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.mWrite_hits
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.nameM_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.nameM_total
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.mPart_word_named
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.witnessNestedIdx_realized
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.witness_chain_cmpM
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.witness_chain_ranks

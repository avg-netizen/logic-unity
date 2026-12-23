import LogicUnity.CrossRepo.RoadCrossRootWqoTb
import LogicUnity.CrossRepo.RoadCrossRootWqoMk2
/-!
# CROSS-ROOT: the tree and the description of a tape, with a bound on all literal tests

`tbsOf U`: the tables of `WqoTb` for a tape, with the literal tests `blockE`, `leafE` at the computed budgets.
* **`tbsOf_calls`**: at most `4*(rows+1)^3` calls of the two tests. **`litAll_calls`**: with the calls inside them at most `216*(rows+3)^10`.
* **`treeB_spec`, `treeB_iff`**: `treeB U` is a described tree with the rows `U`, exactly on the recursive class. The builder `bldT` gets the tables only.
* `rdB_eq`, `cmpB_eq`, `covB_eq`, `canonB_eq`: the reader, the comparison, the covering and the canonical tape from the tables.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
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
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {U V X : Pat} {D : Desc}

/-! ## The literal tests -/

/-- The test for small blocks and the test for literal leaves, with the computed budgets, in the form with a bound on their calls. -/
def smE (X : Pat) : Option NONote := blockE (rowsFuel X.length) X
def lfE (U : Pat) : Option Desc := leafE (rowsFuel U.length) U
theorem smE_eq : smE = smM0 := by funext X; rw [smE,smM0,blockE_eq]
theorem lfE_eq : lfE = lfM0 := by funext X; rw [lfE,lfM0,leafE_eq]
theorem smE_iff (X : Pat) (f : NONote) : smE X = some f ↔ ∃ n, smallG n X = some f := by rw [smE_eq]; exact smM0_iff X f
theorem lfE_iff (U : Pat) (D : Desc) : lfE U = some D ↔ ∃ n, leafG n U = some D := by rw [lfE_eq]; exact lfM0_iff U D
theorem clE_readD (U : Pat) : cl smE lfE U = readD U := by rw [smE_eq,lfE_eq]; exact cl_readD U

/-- The calls inside one literal test (`expoP`), and one for the test. -/
def litCost (X : Pat) : ℕ := leafCost (rowsFuel X.length) X
theorem litCost_le (l : X.length ≤ U.length) : litCost X ≤ 54*(U.length+3)^7 := by
  have a := expoP_calls (rowsFuel X.length) X
  have b := Nat.pow_le_pow_left (Nat.add_le_add_right l 3) 7
  have c := Nat.pow_pos (n:=7) (show 0 < U.length+3 by omega)
  unfold litCost leafCost
  omega

/-! ## The tables of a tape -/

/-- The tables of a tape. -/
def tbsOf (U : Pat) : Tbs := fillB smE lfE (U.length+1) U .start
/-- All calls of the literal tests, with the calls inside them. -/
def litAll (U : Pat) : ℕ := (tbsOf U).sm.cost litCost + (tbsOf U).lf.cost litCost

theorem tbsOf_spec (U : Pat) : TbsOk smE lfE litCost (54*(U.length+3)^7) (tbsOf U) ∧ (tbsOf U).tp.look U = some (readD U) ∧
    (tbsOf U).tk ≤ 4*(U.length+1)^3 := by
  obtain ⟨F,h⟩ := fillB_spec smE_iff lfE_iff U (f:=litCost) (C:=54*(U.length+3)^7) (fun X h => litCost_le h.len) (U.length+1) U .start (Nat.lt_succ_self _)
    (fam_iff.mp (self_fam U)) Tbs.start_ok
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  refine ⟨F.ok,?_,?_⟩
  · change (fillB smE lfE (U.length+1) U .start).tp.look U = _
    rw [e,(F.ok.tp U r e).1,clE_readD]
  · have a := F.cnt
    have b := (miss_le (famOf U) (Tab.nil : Tab Pat (Option NONote))).trans (fam_card U)
    have c := (miss_le (famOf U) (Tab.nil : Tab Pat (Option Desc))).trans (fam_card U)
    change (fillB smE lfE (U.length+1) U .start).tk ≤ _
    change _ + _ + _ ≤ 0 + miss (famOf U) (Tab.nil : Tab Pat (Option NONote)) + miss (famOf U) (Tab.nil : Tab Pat (Option Desc)) at a
    omega

/-- **The two literal tests are called at most `4*(rows+1)^3` times**, on every tape, in the class or not. -/
theorem tbsOf_calls (U : Pat) : (tbsOf U).tk ≤ 4*(U.length+1)^3 := (tbsOf_spec U).2.2

/-- **With the calls inside the literal tests: a polynomial bound.** -/
theorem litAll_calls (U : Pat) : litAll U ≤ 216*(U.length+3)^10 := by
  have a := (tbsOf_spec U).1.cost
  have b := Nat.mul_le_mul_left (54*(U.length+3)^7) ((tbsOf_calls U).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show U.length+1 ≤ U.length+3 by omega) 3)))
  refine (a.trans b).trans (le_of_eq ?_)
  ring

/-! ## The tree -/

theorem lev_tbs {f : Pat → ℕ} {C : ℕ} {s : Tbs} (o : TbsOk smE lfE f C s) (U : Pat) (D : Desc) (h : s.rOf.tp U = some D) :
    levE s.bOf (shortR s.rOf U.length) (nfT U) = some D := by
  change (s.tp.look U).getD none = _ at h
  cases e : s.tp.look U with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    obtain ⟨a,b,q⟩ := o.tp U r e
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp b
    have eB : botT s.bOf U = botT lfE U := by unfold botT; rw [Tbs.bOf,hy,Option.getD_some,o.lf _ _ hy]
    replace h : r = some D := h
    rw [levE_eq,← lev_agree (shortR_agree _ U.length)]
    have e2 : lev s.bOf s.rOf (nfT U) = lev lfE s.rOf (nfT U) := by unfold lev; rw [nf_rows,eB]
    rw [e2,← h,a]
    cases hb : botT lfE U with
    | some D' => rw [cl_bot smE_iff lfE_iff hb]; unfold lev; rw [nf_rows,hb]; rfl
    | none => obtain ⟨q1,q2⟩ := q hb; exact o.lev smE_iff lfE_iff q1 q2

/-- **The tree from the tables.** The builder gets the tables only: no literal test is an argument, and none is called. -/
def bldT {f : Pat → ℕ} {C : ℕ} (s : Tbs) (o : TbsOk smE lfE f C s) (U : Pat) (D : Desc) (h : s.rOf.tp U = some D) : TreeW U D :=
  bldW2 (g:=s.rOf) (B:=s.bOf)
    (fun X f h => ⟨rowsFuel X.length,by
      change (s.sm.look X).getD none = _ at h
      cases e : s.sm.look X with
      | none => rw [e] at h; cases h
      | some r => rw [e] at h; have a := o.sm _ _ e; rw [smE_eq,smM0_eq] at a; exact a.symm.trans h⟩)
    (fun U D h => ⟨rowsFuel U.length,by
      change (s.lf.look U).getD none = _ at h
      cases e : s.lf.look U with
      | none => rw [e] at h; cases h
      | some r => rw [e] at h; have a := o.lf _ _ e; rw [lfE_eq,lfM0_eq] at a; exact a.symm.trans h⟩)
    (lev_tbs o) (U.length+1) U D (Nat.lt_succ_self _) h

def treePB (U : Pat) : Option {s : Tr // s.rows = U ∧ s.desc = readD U} :=
  let s := tbsOf U
  match e : s.tp.look U with
  | some (some D) =>
    let r := bldT s (tbsOf_spec U).1 U D (show (s.tp.look U).getD none = _ by rw [e]; rfl)
    some ⟨r.1,r.2.1,by rw [r.2.2]; exact Option.some.inj (e.symm.trans (tbsOf_spec U).2.1)⟩
  | _ => none

/-- **The tree of a tape**; all literal tests are those of `tbsOf U`. -/
def treeB (U : Pat) : Option Tr := (treePB U).map Subtype.val

theorem treeB_desc {s : Tr} (h : treeB U = some s) : s.rows = U ∧ s.desc = readD U := by
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp h; exact t.2
theorem treeB_isSome (U : Pat) : (treeB U).isSome = (readD U).isSome := by
  have o := (tbsOf_spec U).2.1
  rw [treeB,Option.isSome_map]
  unfold treePB
  dsimp only
  split
  next D e =>
    have q : (readD U).isSome = true := by rw [Option.some.inj (o.symm.trans e)]; rfl
    exact q.symm
  next ne =>
    cases q : readD U with
    | none => rfl
    | some D => rw [q] at o; exact absurd o (ne D)
/-- The tree has the rows of the tape, and it is described. -/
theorem treeB_spec {s : Tr} (h : treeB U = some s) : s.rows = U ∧ s.desc.isSome = true := by
  refine ⟨(treeB_desc h).1,?_⟩
  rw [(treeB_desc h).2,← treeB_isSome,h]; rfl
/-- **There is an answer exactly on the recursive class.** -/
theorem treeB_iff (U : Pat) : (treeB U).isSome = true ↔ TreeBase U := by rw [treeB_isSome,readD_class]

/-! ## The tools over the tables -/

/-- The reader over the tables. -/
def rdB (U : Pat) : Option Desc := ((tbsOf U).tp.look U).getD none
theorem rdB_eq (U : Pat) : rdB U = readD U := by rw [rdB,(tbsOf_spec U).2.1]; rfl
theorem rdB_iff (U : Pat) (D : Desc) : rdB U = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D := by rw [rdB_eq,readD_iff]
theorem rdB_class (U : Pat) : (rdB U).isSome = true ↔ TreeBase U := by rw [rdB_eq,readD_class]
theorem rdB_fun : rdB = descT := funext fun U => (rdB_eq U).trans (readD_eq U)

/-- Compare two tapes by their descriptions. -/
def cmpB (U V : Pat) : Option Ordering := (rdB U).bind fun D => (rdB V).map fun E => cmpG D E
theorem cmpB_eq (U V : Pat) : cmpB U V = cmpT U V := by rw [cmpB,rdB_eq,rdB_eq]; exact cmpFast_eq U V

/-- The covering of tapes. -/
def covB (U V : Pat) : Bool := match rdB U, rdB V with
  | some D, some E => (treeW D).le (treeW E)
  | _, _ => false
theorem covB_eq (U V : Pat) : covB U V = cov U V := by
  have h : ∀ f : Pat → Option Desc, f = descT → (match f U, f V with
      | some D, some E => (treeW D).le (treeW E)
      | _, _ => false) = cov U V := by
    rintro _ rfl; rfl
  exact h _ rdB_fun

/-- The canonical tape. -/
def canonB (P : Pat) : Option Pat := if P = stem ++ P.drop 3 then (rdB (P.drop 3)).map fun D => stem ++ tapeW D else none
theorem canonB_eq (P : Pat) : canonB P = canonF P := by
  have h : ∀ f : Pat → Option Desc, f = descT → (if P = stem ++ P.drop 3 then (f (P.drop 3)).map fun D => stem ++ tapeW D else none) = canonF P := by
    rintro _ rfl; rfl
  exact h _ rdB_fun

/-- The class, decided from the tables. -/
def inB (U : Pat) : Bool := (rdB U).isSome
theorem inB_iff (U : Pat) : inB U = true ↔ TreeBase U := rdB_class U

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

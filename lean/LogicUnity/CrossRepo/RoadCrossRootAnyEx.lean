import LogicUnity.CrossRepo.RoadCrossRootHighEx

/-!
# CROSS-ROOT: a pointer to any cut, examples

`every_cut`: `w` any described word and `p` a way to a cut inside at least one of its closed words; the word
followed by any number of rows to that cut, over any described base, is in the recursive class.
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
theorem every_cut {B : Tr} {D : Desc} (hB : B.desc = some D) (w : Wd) (p : List Dir) (v : ℕ)
    (h : (w.dS p).isSome = true) (hw : w.FineW) : TreeBase (B.rows ++ (w.den (slot B.rows) ++
      rowsTo (w.mkpos p (slot B.rows)) (slot B.rows+(w.den (slot B.rows)).length) (v+1))) := by
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
  have t := every_row (o:=.opn) hB (.mk .eps w p v) (.inr rfl) ⟨h,hw⟩
  rwa [Wd.mk_den hm,opRows] at t

/-- The amount: only the amount of the word and the number of enclosing starts matter. -/
theorem mk_amount {s : Sp} {w : Wd} {p : List Dir} {D : Desc} {k k' : SKey} {c : Cnf} {m : ℕ × ℕ} {v : ℕ}
    (hm : w.dS p = some m) (hk : s.key = some k') (hc : w.inc D k' = some c) (ne : c.isEmpty ≠ true) :
    (Wd.mk s w p v).inc D k = absorbS D k k' (cnfMulPow c (rpN m.1 (m.2+v))) := by
  rw [Wd.inc,hm,Option.bind_some,hk,Option.bind_some,hc,Option.bind_some,if_neg ne]

abbrev w1 : Wd := .one ins1
abbrev w0 : Wd := .one ins0
/-- A closed word inside a closed word, with a word between the two closing rows. -/
def betW : Wd := .cap ins1 (.cat w1 (.cat (.cap ins1 (.cat w1 w0)) w1))
def betT : Tr := .row .opn sd ins1 (.mk ins1 betW [.c,.r,.l,.c] 0)
/-- A word closed twice and followed by another word. -/
def twcW : Wd := .cat (.cap ins1 (.cap ins1 (.cat w1 w0))) w1
def twcT : Tr := .row .opn sd ins1 (.mk ins1 twcW [.l,.c,.c] 0)
/-- The outer cut of the first word, after the inner closing. -/
def outT : Tr := .row .opn sd ins1 (.mk ins1 betW [.c] 0)

theorem cut_desc : betT.desc.isSome = true ∧ twcT.desc.isSome = true ∧ outT.desc.isSome = true := by
  decide +kernel
/-- One enclosing start against two. -/
theorem cut_lt : (outT.desc.bind fun D => betT.desc.map (cmpG D)) = some .lt := by decide +kernel
/-- The two closings of one start count once. -/
theorem cut_depth : twcW.depT [.l,.c,.c] = some 0 ∧ betW.depT [.c,.r,.l,.c] = some 1 := by decide

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

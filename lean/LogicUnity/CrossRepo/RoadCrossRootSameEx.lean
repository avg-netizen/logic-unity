import LogicUnity.CrossRepo.RoadCrossRootRepEx

/-!
# CROSS-ROOT: words and closings between rows to one cut, examples

`same_eq`: a word or a closing between two rows to a cut does not change the order type here; the first row
does (`same_lt`). `mk_mk`: with nothing between, the old constructor gives the same rows.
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
/-- A closed word with one row to the cut inside. -/
def sameW : Wd := .mk ins1 (.cap ins1 (.cat w1 w0)) [.c] 0
/-- A word between two rows to the cut. -/
def sameT : Tr := .row .opn sd ins1 (.mk ins1 (.cat sameW w1) [.l,.s] 0)
/-- A closing of the whole between them. -/
def sameC : Tr := .row .opn sd ins1 (.mk ins1 (.cap ins1 sameW) [.c,.s] 0)
/-- Word, row, word, closing, row, and a third row after one more word. -/
def sameL : Tr := .row .opn sd ins1
  (.mk ins1 (.cat (.mk ins1 (.cap ins1 (.cat sameW w1)) [.c,.l,.s] 0) w0) [.l,.s] 0)
/-- One row to the cut after the same word. -/
def sameO : Tr := .row .opn sd ins1 (.mk ins1 (.cat (.cap ins1 (.cat w1 w0)) w1) [.l,.c] 0)

theorem same_desc : sameT.desc.isSome = true ∧ sameC.desc.isSome = true ∧ sameL.desc.isSome = true ∧
    sameO.desc.isSome = true := by decide +kernel
theorem same_lt : (sameO.desc.bind fun D => sameT.desc.map (cmpG D)) = some .lt ∧
    (sameT.desc.bind fun D => sameL.desc.map (cmpG D)) = some .lt := by decide +kernel
theorem same_eq : ((repT 1).desc.bind fun D => sameT.desc.map (cmpG D)) = some .eq ∧
    ((repT 1).desc.bind fun D => sameC.desc.map (cmpG D)) = some .eq ∧
    ((repT 2).desc.bind fun D => sameL.desc.map (cmpG D)) = some .eq := by decide +kernel

theorem rowsTo_add (a : ℕ) : ∀ (m p n : ℕ), rowsTo a p (m+n) = rowsTo a p m ++ rowsTo a (p+m) n
  | 0, p, n => by rw [Nat.zero_add]; rfl
  | m+1, p, n => by
    rw [show m+1+n = (m+n)+1 by omega,rowsTo,rowsTo,rowsTo_add a m,List.cons_append,
      show p+1+m = p+(m+1) by omega]

/-- With nothing between, the rows are those of one `mk`. -/
theorem mk_mk (s t : Sp) (w : Wd) (p : List Dir) (u v j : ℕ) (h : (w.dS p).isSome = true) :
    (Wd.mk s (.mk t w p u) [.s] v).den j = (Wd.mk s w p (u+v+1)).den j := by
  obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp h
  rw [Wd.mk_den (m:=(m.1,m.2+u+1)) (by rw [Wd.dS,h]; rfl),Wd.mk_den h,Wd.mk_den h,Wd.mkpos,
    show u+v+1+1 = (u+1)+(v+1) by omega,rowsTo_add _ (u+1),List.append_assoc,List.length_append,
    rowsTo_length,Nat.add_assoc]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

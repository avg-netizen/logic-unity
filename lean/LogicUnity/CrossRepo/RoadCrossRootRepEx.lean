import LogicUnity.CrossRepo.RoadCrossRootAnyEx

/-!
# CROSS-ROOT: several rows to one cut, examples

`rep_lt`: two rows to a cut give more than one; `rep_order`: with one enclosing start the exponent is
`ω^m` for `m` rows, with two enclosing starts and one row it is already `ω^ω`.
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
/-- One closed word, a cut inside, `v+1` rows to the cut. -/
def repT (v : ℕ) : Tr := .row .opn sd ins1 (.mk ins1 (.cap ins1 (.cat w1 w0)) [.c] v)
/-- Two rows to a cut at depth two. -/
def repD : Tr := .row .opn sd ins1 (.mk ins1 betW [.c,.r,.l,.c] 1)
/-- Closed again after the rows to the cut, with one more word. -/
def repC : Tr := .row .opn sd ins1 (.cap ins1 (.cat (.mk ins1 (.cap ins1 (.cat w1 w0)) [.c] 1) w1))

theorem rep_desc : (repT 1).desc.isSome = true ∧ (repT 2).desc.isSome = true ∧
    repD.desc.isSome = true ∧ repC.desc.isSome = true := by decide +kernel
theorem rep_lt : ((repT 0).desc.bind fun D => (repT 1).desc.map (cmpG D)) = some .lt ∧
    ((repT 1).desc.bind fun D => (repT 2).desc.map (cmpG D)) = some .lt := by decide +kernel
theorem rep_order : ((repT 2).desc.bind fun D => betT.desc.map (cmpG D)) = some .lt ∧
    (betT.desc.bind fun D => repD.desc.map (cmpG D)) = some .lt := by decide +kernel

/-- One row is the constructor `ptr`. -/
theorem rep_ptr (s : Sp) (a b : Wd) (j : ℕ) : (Wd.mk s (.cap s (.cat a b)) [.c] 0).den j =
    (Wd.cap s (.cat a b)).den j ++ [nodeRow (j+(a.den j).length) (j+((Wd.cap s (.cat a b)).den j).length)] := by
  rw [Wd.mk_den (m:=(0,0)) (by simp [Wd.dS,Wd.dep])]
  simp only [Wd.mkpos,rowsTo]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

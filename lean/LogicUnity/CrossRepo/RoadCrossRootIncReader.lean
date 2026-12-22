import LogicUnity.CrossRepo.RoadCrossRootIncFixed

/-!
# CROSS-ROOT: reading closing rows over the chain's self-position bases are chain endpoints

The limit lane's `ReaderClosing` class had no known member, and its twin (the step at a raised
position) is not known to be in any cone. Over a self-position base no twin is needed: by
Codex's `Spare.axis_to_scan` the closing row over the reading segment is itself in place
below the next self-position base.

* `reader_chain`: the in-place statement.
* `reader_composite`: at the epsilon base these tapes are composite inputs, so `transFirst`
  names them and they are not in the residue.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {V : Pat} {a : O}

/-- **The reading closing row over a self-position base is in place below the next one.** -/
theorem reader_chain (g : Jumps T F) (n : ℕ) (hV : Block V a)
    (dV : InPlace (pb T n) (initial V)) :
    InPlace (pb T (n+1))
      (closeAt (pb T n) (Product.withReader (atBlock V) T (slot (pb T n)))) := by
  have sp : Spare (pb T (n+1)) (movePosition T) (pb T n) (zr F (n+1)) := by
    refine ⟨⟨pb_block g n,List.prefix_append _ _,zr_eps g (n+1)⟩,?_⟩
    rw [pb_succ g]
    exact .refl _
  have d := (sp.axis_to_scan g hV dV).free
  rwa [scanAt,cap_eq] at d

/-- At the epsilon base: for a source of level at most `n`, the reading closing row over
`pb epsStep n` is a composite input. -/
theorem reader_composite {p : Src} {m n : ℕ} (hp : p.lv4 = some m) (mn : m ≤ n) :
    CompositeInput (stem ++ closeAt (pb epsStep n)
      (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep n)))) := by
  have g := epsilon_jump
  obtain ⟨hV,_,_,d,_⟩ := Src.spec4 g p m hp
  exact .old (Covered.path (reached_of_inplace g (n+1) (reader_chain g n hV (pb_keep g mn d))))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_composite

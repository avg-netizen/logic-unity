import LogicUnity.CrossRepo.RoadCrossRootLimitLetter

/-!
# CROSS-ROOT: the index twin over a chain reading base is a composite input

* `index_twin_composite`: for chain data, the index step with the letter
  `im4 r ++ [nodeRow 3 (slot (im4 r))]` over a reading base of the chain is the endpoint of a
  walk from the first chain root, hence a composite input.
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

theorem index_twin_composite {p q r : Src} {m mr n j : ℕ} (hp : p.lv4 = some m) (mn : m ≤ n)
    (lq : q.lv4.isSome = true)
    (dW : InPlace (seqB epsStep (Src.im4 epsStep p) n j)
      (Src.im4 epsStep q ++ [nodeRow 3 (slot (Src.im4 epsStep q))]))
    (ha : p.term.rank (fun a => ε_ a) < zr (fun a => ε_ a) (n+1))
    (hi : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) n j <
      nextOf (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
        (q.term.rank (fun a => ε_ a))) (p.term.rank (fun a => ε_ a)))
    (hr : r.lv4 = some mr) (rn : mr ≤ n) :
    CompositeInput (stem ++ (gBase p n j ++ Product.placed (gStep p q)
      (Src.im4 epsStep r ++ [nodeRow 3 (slot (Src.im4 epsStep r))]) (slot (gBase p n j)))) := by
  have g := epsilon_jump
  obtain ⟨hV,_,_,d,_⟩ := Src.spec4 g p m hp
  have dV := pb_keep g mn d
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨_,_,_,dr,_⟩ := Src.spec4 g r mr hr
  have pre : pb epsStep n <+: seqB epsStep (Src.im4 epsStep p) n j := by
    unfold seqB Product.sequence
    exact List.prefix_append _ _
  have dZ : InPlace (seqB epsStep (Src.im4 epsStep p) n j)
      (Src.im4 epsStep r ++ [nodeRow 3 (slot (Src.im4 epsStep r))]) :=
    .pre pre (pb_keep g rn dr)
  exact .old (Covered.path (reached_of_inplace g (n+1)
    (letter_inplace g hV dV hW dW ha hi dZ)))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_twin_composite

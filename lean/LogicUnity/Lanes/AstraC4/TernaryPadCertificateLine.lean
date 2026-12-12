import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! Exact degree-zero moment balance for a binary zero followed by two trits. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e0 : PadEdge := ⟨⟨[true,false],[2,0],[true]⟩,⟨[false,false],[0,2],[true,true]⟩,1,[
  (.f2,2),(.f0,3),(.t1,1),(.f0,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.tR,6),(.f2,5),(.f1,4),(.t0,3),
  (.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),
  (.f2,6),(.f1,5),(.t0,4),(.f1,3),(.fR,7),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e1 : PadEdge := ⟨⟨[false,false],[2,1],[true,true]⟩,⟨[true,false],[0,1],[true,false,true]⟩,1,[
  (.f2,2),(.f1,1),(.f1,3),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),
  (.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.fR,8)]⟩
private def e2 : PadEdge := ⟨⟨[true,false],[2,2],[]⟩,⟨[false,false],[1,1],[false,true]⟩,1,[
  (.f2,2),(.f2,3),(.t1,1),(.f1,2),(.l2,0),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),
  (.tR,6),(.t2,5),(.f2,4)]⟩
private def e3 : PadEdge := ⟨⟨[false,false],[2,2],[true,true]⟩,⟨[false,false],[0,2],[false,false]⟩,1,[
  (.f2,2),(.f1,1),(.f2,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.tR,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),
  (.t1,2),(.f2,1),(.l1,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.fR,8),(.fR,7),(.tR,6),
  (.f2,5),(.t1,4)]⟩
private def e4 : PadEdge := ⟨⟨[false,false],[0,2],[]⟩,⟨[false,false],[2,2],[]⟩,1,[
  (.f0,2),(.f0,1),(.f2,3),(.f1,2),(.l0,0),(.t0,1),(.l1,0),(.fR,5),(.tR,4),(.t2,3),(.tR,4)]⟩
private def e5 : PadEdge := ⟨⟨[true,false],[0,1],[true,false,true]⟩,⟨[false,false],[1,2],[true,true,false]⟩,1,[
  (.f0,2),(.t0,1),(.l1,0),(.f1,4),(.t0,3),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.fR,8)]⟩
private def e6 : PadEdge := ⟨⟨[true,false],[1,1],[false,true]⟩,⟨[false,false],[2,1],[true,true,false]⟩,1,[
  (.f1,2),(.t0,1),(.l1,0),(.t1,4),(.t2,3),(.tR,7),(.f2,6),(.f1,5),(.t0,4)]⟩
private def e7 : PadEdge := ⟨⟨[false,false],[1,1],[false,true]⟩,⟨[true,false],[2,0],[true,false]⟩,1,[
  (.f1,2),(.f0,1),(.l0,0),(.t1,3),(.tR,6),(.f2,5),(.f1,4)]⟩
private def e8 : PadEdge := ⟨⟨[false,false],[0,2],[true,true]⟩,⟨[true,false],[1,1],[false,true]⟩,1,[
  (.f0,2),(.f0,1),(.l0,0),(.f2,3),(.tR,6),(.t2,5),(.f2,4)]⟩
private def e9 : PadEdge := ⟨⟨[false,false],[1,2],[true,true]⟩,⟨[true,false],[2,2],[true,true]⟩,1,[
  (.f1,2),(.f0,1),(.l0,0),(.t2,3),(.tR,6),(.t2,5),(.t2,4)]⟩
private def e10 : PadEdge := ⟨⟨[false,false],[0,2],[false]⟩,⟨[false,false],[0,2],[]⟩,1,[
  (.fR,5)]⟩
private def e11 : PadEdge := ⟨⟨[false,false],[0,2],[false,false]⟩,⟨[false,false],[0,2],[false]⟩,1,[
  (.fR,6)]⟩
private def e12 : PadEdge := ⟨⟨[false,false],[2,0],[true,false]⟩,⟨[false,false],[2,0],[true]⟩,1,[
  (.fR,6)]⟩
private def e13 : PadEdge := ⟨⟨[false,false],[1,2],[true,true,false]⟩,⟨[false,false],[1,2],[true,true]⟩,1,[
  (.fR,7)]⟩
private def e14 : PadEdge := ⟨⟨[false,false],[2,1],[true,true,false]⟩,⟨[false,false],[2,1],[true,true]⟩,1,[
  (.fR,7)]⟩
private def others := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14]
private def keys : List PadKey := [
  .offset [false,false] [0,2],
  .offset [false,false] [1,1],
  .offset [false,false] [1,2],
  .offset [false,false] [2,0],
  .offset [false,false] [2,1],
  .offset [false,false] [2,2],
  .offset [true,false] [0,1],
  .offset [true,false] [1,1],
  .offset [true,false] [2,0],
  .offset [true,false] [2,2],
  .term [0,1] [true,false,true] 0,
  .term [0,2] [] 0,
  .term [0,2] [false] 0,
  .term [0,2] [false,false] 0,
  .term [0,2] [true,true] 0,
  .term [1,1] [false,true] 0,
  .term [1,2] [true,true] 0,
  .term [1,2] [true,true,false] 0,
  .term [2,0] [true] 0,
  .term [2,0] [true,false] 0,
  .term [2,1] [true,true] 0,
  .term [2,1] [true,true,false] 0,
  .term [2,2] [] 0,
  .term [2,2] [true,true] 0]
private def pos : Rule → ℕ
  | .fR => 7
  | .tR => 6
  | .f0 => 3
  | .f1 => 1
  | .f2 => 2
  | .t0 => 2
  | .t1 => 1
  | .t2 => 1
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem uses (r : Rule) : (r,pos r) ∈ e0.path := by cases r <;> decide
private theorem valid : (e0::others).all goodPadEdge = true := by decide
private theorem shape : (e0::others).all (goodShape 2 2) = true := by decide
private theorem endsFalse : (e0::others).all (fun e => e.src.endsInFalse && e.dst.endsInFalse) = true := by decide
private theorem allKeys : (e0::others).all (usesKeys 0 keys) = true := by decide
private theorem bal0 : (keys.drop 0 |>.take 10).all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal10 : (keys.drop 10 |>.take 10).all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal20 : (keys.drop 20 |>.take 10).all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by decide
private theorem balances : keys.all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by
  change ((keys.drop 0 |>.take 10) ++ (keys.drop 10 |>.take 10) ++ (keys.drop 20 |>.take 10)).all _ = true
  simp only [List.all_append,bal0,bal10,bal20,Bool.and_self]

/-- The 15 unit-weight derivations balance the degree-zero model, with all
eleven rules occurring in the first derivation. -/
theorem no_strict_of_binary_two_trit_moments (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (m : PadModelWhere I 2 2 0 PadPoint.endsInFalse) : ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad_point_where I hw h00 PadPoint.endsInFalse m keys e0 others valid shape endsFalse allKeys balances pos uses (by decide)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_binary_two_trit_moments

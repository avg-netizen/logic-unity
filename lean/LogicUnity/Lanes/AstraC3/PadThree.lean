import LogicUnity.Lanes.AstraC3.PaddedMoment

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def e0 : PadEdge := ⟨⟨[false,false,false],[2,2,2],[]⟩,⟨[false,false,false],[1,2,2],[]⟩,2,[
  (.f2,3),(.f1,2),(.f0,1),(.f2,4),(.f2,5),(.t1,3),(.f1,4),(.f2,2),(.f0,3),(.l0,0),(.t1,1),(.f0,2),
  (.l2,0),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),
  (.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),
  (.fR,7),(.tR,6),(.t2,5),(.tR,6)]⟩
private def e1 : PadEdge := ⟨⟨[false,false,true],[0,2,1],[]⟩,⟨[false,false,false],[2,2,2],[]⟩,1,[
  (.t0,3),(.f1,2),(.f0,1),(.t2,4),(.t1,5),(.t2,3),(.f2,2),(.t2,4),(.f2,3),(.l0,0),(.t1,1),(.f1,2),
  (.l2,0),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),
  (.fR,7),(.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.tR,6),
  (.t2,5),(.tR,6)]⟩
private def e2 : PadEdge := ⟨⟨[true,false,true],[2,2,2],[true,true]⟩,⟨[true,true,false],[2,2,1],[true,true]⟩,1,[
  (.t2,3),(.f2,2),(.t1,1),(.t2,4),(.f2,3),(.f1,2),(.t2,5),(.f2,4),(.t1,3),(.l2,0),(.t0,2),(.f1,1),
  (.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.t1,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.f1,9),(.t0,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,12),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.t2,5),
  (.t2,4),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.fR,11),(.fR,10),(.tR,9),(.f2,8),
  (.f1,7),(.t0,6),(.fR,9)]⟩
private def e3 : PadEdge := ⟨⟨[true,true,false],[1,2,1],[true,true]⟩,⟨[true,false,false],[1,0,0],[false,true]⟩,1,[
  (.f1,3),(.t0,2),(.t1,1),(.t2,4),(.t1,5),(.t2,3),(.f2,2),(.t2,4),(.f2,3),(.l2,0),(.t1,2),(.f1,3),
  (.f2,1),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.t1,7),(.f2,6),(.t1,5),
  (.f2,4),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),
  (.fR,9)]⟩
private def e4 : PadEdge := ⟨⟨[true,true,false],[2,2,1],[true,true]⟩,⟨[true,true,false],[0,1,2],[true,false]⟩,1,[
  (.f2,3),(.f2,4),(.f1,5),(.t1,2),(.f1,3),(.t0,4),(.t2,1),(.t0,2),(.t1,3),(.l2,0),(.t1,2),(.f2,1),
  (.f2,3),(.f1,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.t2,8),(.t2,7),(.f2,6),(.f1,5),
  (.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.t2,10),(.t2,9),(.f2,8),(.t1,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.t0,7),(.t1,6),(.f2,5),
  (.f1,4),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.f2,7),(.f1,6),(.t0,5),(.fR,11),(.fR,10),(.tR,9),(.f2,8),
  (.t1,7),(.t2,6),(.fR,9)]⟩
private def e5 : PadEdge := ⟨⟨[true,false,false],[2,2,2],[true,true]⟩,⟨[true,true,false],[1,2,1],[true,true]⟩,1,[
  (.f2,3),(.f1,2),(.f2,4),(.t0,1),(.t1,3),(.t2,2),(.l1,0),(.f2,2),(.f1,1),(.l0,0),(.f2,6),(.f1,5),
  (.t0,4),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.tR,9),(.f2,8),(.f1,7),(.t0,6),(.fR,9)]⟩
private def e6 : PadEdge := ⟨⟨[true,false,false],[1,0,1],[]⟩,⟨[false,false,true],[0,2,2],[]⟩,1,[
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.t0,5),(.f1,4),(.t1,6),(.t2,5),(.fR,7),(.tR,6)]⟩
private def e7 : PadEdge := ⟨⟨[true,false,false],[1,0,0],[false,true]⟩,⟨[false,false,true],[0,2,1],[false,false]⟩,1,[
  (.f1,3),(.f0,2),(.t0,1),(.l1,0),(.t0,5),(.f1,4),(.t0,6),(.t1,5),(.tR,9),(.f2,8),(.t1,7),(.f2,6),
  (.fR,9)]⟩
private def e8 : PadEdge := ⟨⟨[true,false,false],[2,2,2],[]⟩,⟨[false,false,true],[2,0,2],[]⟩,1,[
  (.f2,3),(.f1,2),(.t0,1),(.l1,0),(.f2,5),(.t1,4),(.f2,6),(.f1,5),(.fR,7),(.tR,6)]⟩
private def e9 : PadEdge := ⟨⟨[true,true,false],[0,1,2],[true]⟩,⟨[false,true,false],[1,2,2],[true,true]⟩,1,[
  (.f0,3),(.t0,2),(.t1,1),(.l2,0),(.f1,5),(.t0,4),(.t2,6),(.t2,5),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e10 : PadEdge := ⟨⟨[false,false,true],[0,2,2],[]⟩,⟨[true,false,true],[2,2,2],[]⟩,1,[
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.t2,4),(.t2,5),(.tR,6)]⟩
private def e11 : PadEdge := ⟨⟨[false,false,true],[2,0,2],[]⟩,⟨[true,true,false],[1,2,2],[]⟩,1,[
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.t0,4),(.t2,5),(.tR,6)]⟩
private def e12 : PadEdge := ⟨⟨[true,true,false],[1,2,2],[]⟩,⟨[false,true,false],[2,2,2],[true]⟩,1,[
  (.f1,3),(.t0,2),(.t1,1),(.l2,0),(.t2,5),(.t2,4),(.t2,6),(.t2,5),(.tR,7),(.t2,6)]⟩
private def e13 : PadEdge := ⟨⟨[false,false,false],[1,2,2],[]⟩,⟨[true,false,false],[2,2,2],[]⟩,2,[
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.t2,4),(.t2,5),(.tR,6)]⟩
private def e14 : PadEdge := ⟨⟨[false,true,false],[2,2,2],[true]⟩,⟨[false,false,false],[0,2,0],[true,false]⟩,1,[
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.f2,5),(.f1,4),(.f2,6),(.t1,5),(.tR,8),(.f2,7),(.f1,6)]⟩
private def e15 : PadEdge := ⟨⟨[false,true,false],[1,2,2],[true,true]⟩,⟨[true,true,true],[2,2,2],[true,true]⟩,1,[
  (.f1,3),(.t0,2),(.f1,1),(.l0,0),(.t2,4),(.t2,5),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e16 : PadEdge := ⟨⟨[false,true,true],[2,2,2],[]⟩,⟨[false,false,false],[2,2,2],[true]⟩,1,[
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.t2,5),(.t2,4),(.t2,6),(.t2,5),(.tR,7),(.t2,6)]⟩
private def e17 : PadEdge := ⟨⟨[false,false,false],[0,2,0],[true]⟩,⟨[true,false,false],[1,0,1],[false]⟩,1,[
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.f2,4),(.f0,5),(.tR,7),(.f2,6)]⟩
private def e18 : PadEdge := ⟨⟨[true,true,true],[2,2,2],[true]⟩,⟨[false,true,true],[2,2,2],[true,true]⟩,1,[
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.t2,5),(.t2,4),(.t2,6),(.t2,5),(.tR,8),(.t2,7),(.t2,6)]⟩
private def e19 : PadEdge := ⟨⟨[false,false,false],[0,2,1],[false]⟩,⟨[false,false,false],[0,2,1],[]⟩,1,[
  (.fR,7)]⟩
private def e20 : PadEdge := ⟨⟨[false,false,false],[1,0,1],[false]⟩,⟨[false,false,false],[1,0,1],[]⟩,1,[
  (.fR,7)]⟩
private def e21 : PadEdge := ⟨⟨[false,false,false],[0,1,2],[true,false]⟩,⟨[false,false,false],[0,1,2],[true]⟩,1,[
  (.fR,8)]⟩
private def e22 : PadEdge := ⟨⟨[false,false,false],[0,2,0],[true,false]⟩,⟨[false,false,false],[0,2,0],[true]⟩,1,[
  (.fR,8)]⟩
private def e23 : PadEdge := ⟨⟨[false,false,false],[0,2,1],[false,false]⟩,⟨[false,false,false],[0,2,1],[false]⟩,1,[
  (.fR,8)]⟩
private def others := [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23]
private def keys : List PadKey := [
  .offset [false,false,false] [0,1,2],
  .offset [false,false,false] [0,2,0],
  .offset [false,false,false] [0,2,1],
  .offset [false,false,false] [1,0,1],
  .offset [false,false,false] [1,2,2],
  .offset [false,false,false] [2,2,2],
  .offset [false,false,true] [0,2,1],
  .offset [false,false,true] [0,2,2],
  .offset [false,false,true] [2,0,2],
  .offset [false,true,false] [1,2,2],
  .offset [false,true,false] [2,2,2],
  .offset [false,true,true] [2,2,2],
  .offset [true,false,false] [1,0,0],
  .offset [true,false,false] [1,0,1],
  .offset [true,false,false] [2,2,2],
  .offset [true,false,true] [2,2,2],
  .offset [true,true,false] [0,1,2],
  .offset [true,true,false] [1,2,1],
  .offset [true,true,false] [1,2,2],
  .offset [true,true,false] [2,2,1],
  .offset [true,true,true] [2,2,2],
  .term [0,1,2] [true] 0,
  .term [0,1,2] [true,false] 0,
  .term [0,2,0] [true] 0,
  .term [0,2,0] [true,false] 0,
  .term [0,2,1] [] 0,
  .term [0,2,1] [false] 0,
  .term [0,2,1] [false,false] 0,
  .term [0,2,2] [] 0,
  .term [1,0,0] [false,true] 0,
  .term [1,0,1] [] 0,
  .term [1,0,1] [false] 0,
  .term [1,2,1] [true,true] 0,
  .term [1,2,2] [] 0,
  .term [1,2,2] [true,true] 0,
  .term [2,0,2] [] 0,
  .term [2,2,1] [true,true] 0,
  .term [2,2,2] [] 0,
  .term [2,2,2] [true] 0,
  .term [2,2,2] [true,true] 0]
private def pos : Rule → ℕ
  | .fR => 7
  | .tR => 6
  | .f0 => 1
  | .f1 => 2
  | .f2 => 3
  | .t0 => 2
  | .t1 => 3
  | .t2 => 1
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem uses (r : Rule) : (r,pos r) ∈ e0.path := by cases r <;> decide
private theorem valid : (e0::others).all goodPadEdge = true := by decide
private theorem shape : (e0::others).all (goodShape 3 3) = true := by decide
private theorem allKeys : (e0::others).all (usesKeys 0 keys) = true := by decide
private theorem bal0 : (keys.drop 0 |>.take 10).all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal10 : (keys.drop 10 |>.take 10).all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal20 : (keys.drop 20 |>.take 10).all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by decide
private theorem bal30 : (keys.drop 30 |>.take 10).all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by decide
private theorem balances : keys.all (fun j => tally 0 (e0::others) PadEdge.src j == tally 0 (e0::others) PadEdge.dst j) = true := by
  change ((keys.drop 0 |>.take 10) ++ (keys.drop 10 |>.take 10) ++ (keys.drop 20 |>.take 10) ++ (keys.drop 30 |>.take 10)).all _ = true
  simp only [List.all_append,bal0,bal10,bal20,bal30,Bool.and_self]

theorem no_strict_pad3 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (m : PadModel I 3 3 0) : ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad I hw h00 m keys e0 others valid shape allKeys balances pos uses (by decide)

end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_pad3

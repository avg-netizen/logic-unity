#!/bin/bash
# all four-row tapes at depth 2^i: yes / no / not finished
(echo "import LeafLong"; cat hdr.txt; echo "def tapes : List Pat := $(cat four.txt)
#eval (let r := tapes.map (askF $1); (r.length, r.countP (fun a => match a with | some (some _) => true | _ => false), r.countP (fun a => match a with | some none => true | _ => false), (tapes.filter fun P => match askF $1 P with | some none => true | _ => false)))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen") > LeafFour.lean
time ../../tools/check.sh LeafFour 60

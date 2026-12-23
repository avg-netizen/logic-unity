#!/bin/bash
# one.sh <timeout> <label> <expression of type Bool/String>: time one evaluation
(echo "import LeafLong
import TreeEx

"; cat hdr.txt; echo "open RawIsolatedProduct RawFrozenSuffixCopy
def tm (s : String) (f : Unit → String) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); IO.eprint s!\"{s} {b}\"; let u ← IO.monoMsNow; IO.eprintln s!\" {u-t} ms\"
#eval tm \"$2\" fun _ => toString ($3)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen") > LeafOne.lean
../../tools/check.sh LeafOne $1 | sed "s/^LeafOne EXIT 124.*/$2: stopped after $1 s/" | grep -v "EXIT 0"

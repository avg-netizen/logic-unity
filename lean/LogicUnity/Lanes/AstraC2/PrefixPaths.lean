import LogicUnity.TrackC.ProofsReal

namespace LogicUnity.Lanes.AstraC2

open LogicUnity.TrackC

set_option maxRecDepth 100000

def withTail (p : List Sym) (long : Bool) : List Sym :=
  [.lmark] ++ p ++ (if long then [.t, .t, .rmark] else [.rmark])

def prefix40 : List Sym := [.f, .t, .f, .f, .f]
def route40 : List (Rule × ℕ) := [
  (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
  (.tR, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.t2, 1), (.l2, 0),
  (.fR, 8), (.fR, 7), (.fR, 6), (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.f2, 1),
  (.l1, 0), (.tR, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 5),
  (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 6)]
theorem run40 : runDerivation route40 (withTail prefix40 true) =
    some (withTail prefix40 false) := by decide

def prefix41 : List Sym := [.f, .t, .f, .f, .t]
def route41 : List (Rule × ℕ) := [
  (.tR, 5), (.f2, 4), (.f1, 3), (.t0, 2), (.f1, 1), (.l0, 0), (.fR, 5), (.tR, 4),
  (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4), (.t2, 3), (.t2, 2),
  (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1),
  (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2), (.t1, 1), (.l2, 0),
  (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2), (.f1, 1), (.l0, 0),
  (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.t2, 1), (.l2, 0),
  (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2), (.f2, 1), (.l1, 0),
  (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2), (.f0, 1), (.l0, 0),
  (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2), (.t0, 1), (.l1, 0),
  (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2), (.f1, 1), (.l0, 0),
  (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2), (.t1, 1), (.l2, 0),
  (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.t1, 2), (.f2, 1),
  (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.f0, 3), (.f0, 2),
  (.f0, 1), (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5), (.f2, 4), (.f1, 3),
  (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7), (.f0, 6), (.t0, 5),
  (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 9), (.tR, 8), (.f2, 7),
  (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1), (.l2, 0), (.fR, 9),
  (.fR, 8)]
theorem run41 : runDerivation route41 (withTail prefix41 false) =
    some (withTail prefix41 true) := by decide

def prefix44 : List Sym := [.f, .t, .t, .f, .f]
def route44 : List (Rule × ℕ) := [
  (.tR, 7), (.t2, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2), (.f2, 1), (.l1, 0),
  (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.f2, 4), (.f1, 3), (.f0, 2), (.f0, 1),
  (.l0, 0), (.fR, 8), (.fR, 7), (.tR, 6), (.f2, 5), (.t1, 4), (.f2, 3), (.f1, 2),
  (.t0, 1), (.l1, 0), (.fR, 7), (.fR, 6), (.fR, 5), (.tR, 4), (.t2, 3), (.f2, 2),
  (.f1, 1), (.l0, 0), (.tR, 4), (.f2, 3), (.t1, 2), (.t2, 1), (.l2, 0)]
theorem run44 : runDerivation route44 (withTail prefix44 true) =
    some (withTail prefix44 false) := by decide

def prefix62 : List Sym := [.t, .t, .t, .t, .f]
def route62 : List (Rule × ℕ) := [
  (.fR, 5), (.tR, 4), (.t2, 3), (.t2, 2), (.t2, 1), (.l2, 0), (.tR, 5), (.t2, 4),
  (.t2, 3), (.t2, 2), (.f2, 1), (.l1, 0), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3),
  (.f1, 2), (.f0, 1), (.l0, 0), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.f2, 2),
  (.t1, 1), (.l2, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.f0, 4), (.f0, 3), (.t0, 2),
  (.f1, 1), (.l0, 0), (.fR, 7), (.tR, 6), (.f2, 5), (.f1, 4), (.t0, 3), (.t1, 2),
  (.t2, 1), (.l2, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.f2, 4), (.t1, 3), (.t2, 2),
  (.f2, 1), (.l1, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.f0, 2),
  (.f0, 1), (.l0, 0), (.fR, 7), (.tR, 6), (.t2, 5), (.t2, 4), (.f2, 3), (.f1, 2),
  (.t0, 1), (.l1, 0), (.tR, 7), (.t2, 6), (.f2, 5), (.t1, 4), (.t2, 3), (.f2, 2),
  (.f1, 1), (.l0, 0), (.tR, 7), (.f2, 6), (.f1, 5), (.t0, 4), (.f1, 3), (.t0, 2),
  (.t1, 1), (.l2, 0), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.t2, 4), (.f2, 3),
  (.t1, 2), (.f2, 1), (.l1, 0), (.tR, 8), (.t2, 7), (.t2, 6), (.f2, 5), (.f1, 4),
  (.f0, 3), (.f0, 2), (.f0, 1), (.l0, 0), (.tR, 8), (.t2, 7), (.f2, 6), (.t1, 5),
  (.f2, 4), (.f1, 3), (.f0, 2), (.t0, 1), (.l1, 0), (.tR, 9), (.f2, 8), (.f1, 7),
  (.f0, 6), (.t0, 5), (.f1, 4), (.t0, 3), (.f1, 2), (.f0, 1), (.l0, 0), (.fR, 9),
  (.tR, 8), (.f2, 7), (.t1, 6), (.t2, 5), (.t2, 4), (.t2, 3), (.f2, 2), (.t1, 1),
  (.l2, 0), (.fR, 9), (.fR, 8), (.tR, 7), (.t2, 6), (.t2, 5), (.f2, 4), (.f1, 3),
  (.t0, 2), (.f1, 1), (.l0, 0)]
theorem run62 : runDerivation route62 (withTail prefix62 false) =
    some (withTail prefix62 true) := by decide

def position62 : Rule → ℕ
  | .fR => 5
  | .tR => 4
  | .f0 => 1
  | .f1 => 2
  | .f2 => 1
  | .t0 => 2
  | .t1 => 3
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
theorem uses62 (r : Rule) : (r, position62 r) ∈ route62 := by cases r <;> decide

end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.run40
#print axioms LogicUnity.Lanes.AstraC2.run41
#print axioms LogicUnity.Lanes.AstraC2.run44
#print axioms LogicUnity.Lanes.AstraC2.run62
#print axioms LogicUnity.Lanes.AstraC2.uses62

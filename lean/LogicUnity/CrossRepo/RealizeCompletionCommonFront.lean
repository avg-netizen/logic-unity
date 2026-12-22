import LogicUnity.CrossRepo.RealizeCompletionCommonTest

/-!
# All the requested comparisons are actual forward tests

A counterexample to any one comparison below gives a particular
tape index and a particular minimal input witnessing failure of F.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace DyadicTests
variable {Q : Pat} {i j m n b e p y : ℕ} {r : Row × ℕ}

variable (a : MinimalChart (prior m i k) (levels m k)) (l : 1 < i) (h : i < mark m)
  {v : (initial H).A}

include a l h in
theorem min_iff (s : Step (tape m i k) (index m k))
    (d : Admitted (tape m i k) (levels m k ++ [p])) :
    s.MinReply H (levels m k ++ [p]) (chosen H (tape m i k) (index m k) (levels m k ++ [p])) ↔
    Wins H (anchor m) (high k) p (read (values m) i) := by
  let A := initial H
  let f := winner H (anchor m) (high k) p
  have e := (winner_row a l h H d).2
  have t := s.chosen_ok H d
  rw [e] at t ⊢
  constructor
  · intro m' w b
    have j := (feasible (p:=p) a l h s).mpr ⟨w,b,rfl⟩
    rcases le_total (A.act f (read (values m) i)) (A.act w (read (values m) i)) with g|g
    · exact g
    exact (List.cons.inj (m'.2 _ j (one_le.mpr g))).1.ge
  intro w
  refine ⟨t,fun vs g c => ?_⟩
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (g.len.trans t.len.symm)
  obtain ⟨y,j,rfl⟩ := (feasible a l h s).mp g
  rw [le_antisymm (one_le.mp c) (w y j)]

include a l h in
theorem front (L : 0 < n) (d : high k < Force.start n)
    (r : RowActs (initial H) v [0,1,anchor m,high k,Force.start n] 2) :
    let Q := family m i k n
    let xs := input m k n
    let j := index m k
    Step Q j ∧ xs ∈ RoadmapFront.front H Q ∧
      (forward H Q j xs ∈ RoadmapFront.front H (target Q j) ↔
        Wins H (anchor m) (high k) (Force.start n) (read (values m) i)) := by
  have s := (active k l h).1
  have b := admit a l h d r
  have q : MinimalChart (family m i k n) (input m k n) :=
    force_snoc a (first m k) b L
  have g := Force.original (tape m i k) n
  have y := (exact_front H).mpr q
  exact ⟨s.on_extension g q.1.valid,y,
    (s.prefix_test b g (Force.chart_prefix _ n) y).trans (min_iff a l h s b)⟩

theorem common_large (a : ∀ i < mark m, MinimalChart (prior m i k) (levels m k)) :
    1 < anchor m ∧ anchor m < high k := by
  have t : 0 < mark m := by rw [mark_eq];omega
  have d := (a 0 t).1
  have j : mark m ≤ (prior m 0 k).length := by
    rw [prior_length];have := Nat.two_pow_pos k;omega
  have y := RealizeTapePointwise.earlier d j
  rw [middle,owner] at y
  exact ⟨Nat.one_lt_two_pow (by omega : 2+m ≠ 0),y⟩

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.min_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.front

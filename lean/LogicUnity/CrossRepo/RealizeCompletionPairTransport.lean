import LogicUnity.CrossRepo.RealizeCompletionPairEndpoint

/-!
# Exact transport tests at the least final point

For a single request, reverse transport above the common prefix
is precisely a synchronization of two minima. Asking for both
directions specifies the required map, namely the original
numerical choice at the least final point.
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

variable {f : (initial H).A} {x t q : ℕ}
variable (a : MinimalChart (prior m i k) (levels m k)) (l : 1 < i) (h : i < mark m)
    (d : LeastEnd H (anchor m) (high k) p)

def Together (H : Leveled) (b e x : ℕ) :=
  ∃ f, Pair H b e f ∧ Lowest H b e f b ∧ Lowest H b e f x

def Both (H : Leveled) (m i k p : ℕ) :=
  let P := tape m i k
  let xs := levels m k ++ [p]
  let j := index m k
  forward H P j xs ∈ RoadmapFront.front H (target P j) ∧ Stays H P j xs

include a l h d in
theorem reverse_iff :
    Stays H (tape m i k) (index m k) (levels m k ++ [p]) ↔
      Together H (anchor m) (high k) (read (values m) i) := by
  have b := least_chart a l h d
  obtain ⟨s,u⟩ := active k l h
  have t : Force.Fixed (tape m i k) (levels m k ++ [p]) := fixed_snoc a _ _
  rw [s.stays_one b t H (terminal ..) (by rw [u];rfl)]
  constructor
  · intro v
    obtain ⟨f,r,e,_,w⟩ := (floor_pair a l h s).mp v
    exact ⟨f,r,fun g c => e.trans_le (d.2 g c),w⟩
  rintro ⟨f,r,e,w⟩
  obtain ⟨g,c⟩ := d.1
  obtain ⟨y,v⟩ := pair_iff.mp c
  have eq := le_antisymm ((e g y).trans_eq v) (d.2 f r)
  have o : s.FloorAt H (levels m k ++ [p]) ((initial H).act f (read (values m) i)) :=
    (floor_pair a l h s).mpr ⟨f,r,eq,rfl,w⟩
  rwa [o.cost_eq b.1]

include a l h d in
theorem both_iff :
    Both H m i k p ↔
      Lowest H (anchor m) (high k) (winner H (anchor m) (high k) p) (read (values m) i) := by
  have b := least_chart a l h d
  obtain ⟨s,u⟩ := active k l h
  have t : Force.Fixed (tape m i k) (levels m k ++ [p]) := fixed_snoc a _ _
  obtain ⟨g,e⟩ := winner_row a l h H b.1
  obtain ⟨v,y⟩ := pair_iff.mp g
  unfold Both
  dsimp only
  rw [s.both_one b t H (terminal ..) (by rw [u];rfl),e]
  constructor
  · rintro ⟨x,r,w⟩ f c
    obtain ⟨j,_,_,m',z⟩ := (floor_pair a l h s).mp w
    exact (List.cons.inj r).1.trans_le (m'.symm.trans_le (z _ c))
  exact fun w => ⟨_,rfl,(floor_pair a l h s).mpr ⟨_,v,y,rfl,w⟩⟩

theorem LeastEnd.solver (H : Leveled) (d : LeastEnd H b e p) :
    Pair H b e (winner H b e p) ∧ Lowest H b e (winner H b e p) b := by
  obtain ⟨f,c⟩ := d.1
  have r := (allowed_change H (θ:=read [0,1,b,e,p]) ([0,1,2,3,4],2)).mpr ⟨f,c⟩
  change (RealizeRowSolver.witness [0,1,b,e,p] 2).isSome = true at r
  obtain ⟨x,t⟩ := Option.isSome_iff_exists.mp r
  have j : test [0,1,b,e,p] ([0,1,2,3,4],2) = some x := t
  have b' : RowActs (initial H) (winner H b e p) [0,1,b,e,p] 2 := by
    rw [winner,t,Option.getD_some]
    exact tested_word H j
  obtain ⟨z,l⟩ := pair_iff.mp b'
  exact ⟨z,fun v q => l.trans_le (d.2 v q)⟩

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.reverse_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.both_iff

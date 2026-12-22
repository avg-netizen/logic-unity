import LogicUnity.CrossRepo.RealizeCompletionTowerTest

/-!
# Keeping a minimal prefix while varying one earlier triple

A tape may be extended past a minimal chart by a new terminal
row. Whenever that row is solvable, the extended chart meets the
prefix hypothesis for another use of the tower construction.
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

theorem fixed_snoc (m : MinimalChart P xs) (r : Row × ℕ) (p : ℕ) :
    Force.Fixed (P ++ [r]) (xs ++ [p]) := by
  intro ys b w
  have a := m.1
  have h := take_admitted b a.valid (show P <+: P ++ [r] from List.prefix_append ..)
  have t := h.length
  have d := a.length
  have l : (P ++ [r]).length = P.length+1 := by simp
  have eq := m.2 _ h ((pointwise_iff (t.trans d.symm)).mpr (by
    intro i v
    rw [read_prefix (List.take_prefix ..) v,← read_attach (y:=p) (by omega : i < xs.length)]
    exact w i (by omega)))
  intro i v
  have e := read_prefix (List.take_prefix (P.length+2) ys) (by omega : i < (ys.take (P.length+2)).length)
  rw [eq] at e
  rw [read_attach (by omega : i < xs.length)]
  exact e.symm

theorem admitted_snoc (a : Admitted P xs) (v : RowAt (P.length+1) r) (d : last xs < p)
    (h : (test (xs ++ [p]) r).isSome = true) : Admitted (P ++ [r]) (xs ++ [p]) := by
  refine ⟨valid_snoc a.valid v,by simp [a.length],?_,?_⟩
  · refine List.pairwise_append.mpr ⟨a.sorted,by simp,?_⟩
    intro i m j k
    obtain rfl := List.mem_singleton.mp k
    exact (le_last a m).trans_lt d
  intro t m
  rcases List.mem_append.mp m with g|g
  · have u : t.1.map (read (xs ++ [p])) = t.1.map (read xs) :=
      List.map_congr_left (fun _ z => read_attach (by
        rw [a.length];exact Nat.lt_succ_of_le (valid_bounded a.valid _ g _ z)) _)
    unfold test
    rw [u]
    exact a.rows t g
  rwa [List.mem_singleton.mp g]

/-- If the new row passes for every sufficiently high value, we may
use the identical appended values on every such tape. -/
theorem force_snoc (m : MinimalChart P xs) (z : read xs 0 = 0)
    (a : Admitted (P ++ [r]) (xs ++ [Force.start k])) (l : 0 < k) :
    MinimalChart (Force.suffix (P ++ [r]) k) (Force.chart (xs ++ [Force.start k]) k) := by
  have y : read (xs ++ [Force.start k]) 0 = 0 := by
    rw [read_attach (by rw [m.1.length];omega : 0 < xs.length),z]
  exact Force.chart_minimal a y (last_attach ..) (fixed_snoc m r _) l

def row (b n : ℕ) : Row × ℕ := ([0,1,b,n+1,n+2],2)

def put (P : Pat) (b : ℕ) : Pat := P ++ [row b P.length]

theorem row_ok (h : 1 < b) (u : b ≤ n) : RowAt (n+1) (row b n) := by
  refine ⟨?_,(by decide : 3 ≤ 5),rfl,rfl,?_⟩
  · change [0,1,b,n+1,n+2].Pairwise (· < ·)
    simp;omega
  exact (by unfold StepAllowed;decide : StepAllowed 5 2)

theorem put_valid (a : Valid P) (h : 1 < b) (u : b ≤ P.length) :
    Valid (put P b) := valid_snoc a (row_ok h u)

theorem end_row (P : Pat) (b : ℕ) (v : P.length < (put P b).length) :
    (put P b)[P.length] = row b P.length := by
  simp [put]

theorem step (a : Valid P) (h : 1 < b) (u : b ≤ P.length) (t : inserted P 1 b = [i]) :
    Step (put P b) P.length ∧ ask (put P b) P.length = [i] := by
  have v : P.length < (put P b).length := by simp [put]
  have j : requests (put P b) P.length = [i] := by
    rw [requests,List.getD_eq_getElem _ _ v,end_row]
    change inserted (put P b) 1 b = [i]
    exact (inserted_prefix a (List.prefix_append ..) u).symm.trans t
  refine ⟨⟨put_valid a h u,v,?_,by rw [j];simp⟩,?_⟩
  · rw [end_row];simp [row,suitable]
  rw [ask,j];rfl

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.fixed_snoc
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.force_snoc
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.step

import LogicUnity.CrossRepo.RealizeCompletionDyadicRoute

/-!
# The terminal active step actually attains the full interval bound

All tapes with the indicated request sets share the same input
and the same terminal row. This construction of admitted charts
uses only finite actions, independently of the front tests.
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

namespace DyadicRows
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}

def index (q d : ℕ) := q+d+1

def row (q d : ℕ) : Row × ℕ :=
  ([q+1,q+2,addr q d,index q d+1,index q d+2],2)

def tape (q d : ℕ) (L : List ℕ) := initialRows q (prev L) (d+1) ++ [row q d]

def input (q d : ℕ) := entries (index q d) ++ [2^(q+q)]

theorem Band.pre_size (h : Band q d) (F : ℕ → ℕ) :
    (initialRows q F (d+1)).length = index q d :=
  prefix_size (by have := h.twice;have := h.room;omega) F _

theorem Band.size (h : Band q d) (L : List ℕ) :
    (tape q d L).length = index q d+1 := by
  rw [tape,List.length_append,h.pre_size];rfl

theorem Band.row_at (h : Band q d) (L : List ℕ) (v : index q d < (tape q d L).length) :
    (tape q d L)[index q d] = row q d := by
  unfold tape
  rw [List.getElem_append_right (h.pre_size _).le]
  simp only [h.pre_size,Nat.sub_self,List.getElem_cons_zero]

theorem Band.terminal (h : Band q d) : RowAt (index q d+1) (row q d) := by
  refine ⟨?_,(by decide : 3 ≤ 5),rfl,rfl,(by unfold StepAllowed;decide : StepAllowed 5 2)⟩
  change List.Pairwise (· < ·) [q+1,q+2,addr q d,index q d+1,index q d+2]
  have := h.room
  simp [addr,index];omega

theorem Band.realized (h : Band q d) (L : List ℕ) :
    Admitted (tape q d L) (input q d) := by
  have t := h.room
  have z := h.twice
  have v : 2 ≤ index q d := by unfold index;omega
  have g : index q d < q+q := by unfold index;omega
  have a : Admitted (initialRows q (prev L) (d+1)) (entries (index q d)) :=
    h.admitted _ le_rfl
  have e : (entries (index q d)).length = index q d+2 := a.length.trans (by rw [h.pre_size])
  refine admitted_snoc a (by rw [h.pre_size];exact h.terminal)
    (by rw [last_entries v];exact pow_lt g) ?_
  have u (i) (b : i ≤ index q d) : read (input q d) (i+1) = 2^i :=
    (read_attach (by rw [e];omega) _).trans (entries_read v b)
  have last : read (input q d) (index q d+2) = 2^(q+q) := by
    rw [←e,input,read_end]
  change (test (input q d) (row q d)).isSome = true
  simp only [test,row,List.map_cons,List.map_nil,last,u q (by unfold index;omega),
    u (q+1) (by unfold index;omega),show addr q d = q+d+1 from rfl,
    u (q+d) (by unfold index;omega),u (index q d) le_rfl]
  exact h.two

theorem Band.requests_eq (h : Band q d) (p : Picks d L) :
    requests (tape q d L) (index q d) = L.map (addr q) := by
  have fit : index q d < (tape q d L).length := by rw [h.size];omega
  rw [requests,List.getD_eq_getElem _ _ fit,h.row_at]
  change inserted (tape q d L) (q+2) (addr q d) = _
  exact (inserted_prefix (h.admitted _ le_rfl).valid (List.prefix_append ..)
    (by rw [h.pre_size];exact le_rfl : addr q d ≤
      (initialRows q (prev L) (d+1)).length)).symm.trans (h.inserted_eq p)

theorem Band.active (h : Band q d) (p : Picks d L) (w : L ≠ []) :
    Step (tape q d L) (index q d) := by
  refine ⟨(h.realized L).valid,by rw [h.size];omega,?_,?_⟩
  · rw [h.row_at];simp [row,suitable]
  rw [h.requests_eq p];simpa using w

theorem Band.at_floor (h : Band q d) (s : Step (tape q d L) (index q d)) :
    s.AtFloor (input q d) := by
  have a := h.realized L
  have e : (entries (index q d)).length = index q d+2 := by
    have v := a.length
    rw [h.size,input,List.length_append,List.length_singleton] at v
    omega
  refine ⟨a,?_,?_⟩
  · unfold Step.starts
    rw [h.row_at]
    exact Nat.succ_ne_zero q
  have x : s.lo = q+2 := by unfold Step.lo;rw [h.row_at];rfl
  have y : s.hi = q+d+1 := by unfold Step.hi;rw [h.row_at];rfl
  rw [Step.dyadic,y,x,←e,input,read_end]
  exact pow_le (by have := h.twice;have := h.room;unfold index;omega)

end DyadicRows
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.Band.realized
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.Band.at_floor

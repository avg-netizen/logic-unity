import LogicUnity.CrossRepo.RealizeCompletionDyadicWords

/-!
# A common chart with programmable predecessors

Use powers from 1 through 2^q as a fixed prefix. For each j
from 0 through d, supply the next power either by a triple at zero
or by a row whose last four entries are the images of a translated
copy of its first four. The choice determines the predecessor of
the entry at exponent q+j.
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

def addr (q j : ℕ) := q+j+1

def entries (m : ℕ) := values (m-2)

theorem last_entries (v : 2 ≤ m) : last (entries m) = 2^m := by
  rw [entries,last_values,Nat.add_sub_of_le v]

theorem entries_read (v : 2 ≤ m) (l : i ≤ m) : read (entries m) (i+1) = 2^i :=
  values_pow _ (by rw [mark_eq];omega)

theorem entries_zero (m : ℕ) : read (entries m) 0 = 0 :=
  (RealizeTapePointwise.pure_doubling _).zero

theorem entries_step (v : 2 ≤ m) :
    entries (m+1) = entries m ++ [2^(m+1)] := by
  simp only [entries,values,show m+1-2 = (m-2)+1 by omega,powers,Nat.add_sub_of_le v]

def wide (q i j : ℕ) : Row × ℕ :=
  ([1,i+1,j+1,j+2,q+1,addr q i,addr q j,addr q j+1],4)

def one (q j : ℕ) : Row × ℕ := ([0,addr q j,addr q j+1],1)

def supply (q : ℕ) (F : ℕ → ℕ) (j : ℕ) :=
  if 0 < F j ∧ F j < j then wide q (F j) j else one q j

def initialRows (q : ℕ) (F : ℕ → ℕ) : ℕ → Pat
  | 0 => beginTape (q-2)
  | j+1 => initialRows q F j ++ [supply q F j]

theorem prefix_size (v : 2 ≤ q) (F : ℕ → ℕ) (n : ℕ) :
    (initialRows q F n).length = q+n := by
  induction n with
  | zero => rw [initialRows,begin_length,Nat.add_sub_of_le v,Nat.add_zero]
  | succ n ih => simp only [initialRows,List.length_append,List.length_singleton,ih,Nat.add_succ]

theorem Band.issued (h : Band q d) (F : ℕ → ℕ) (u : j ≤ d) :
    RowAt (q+j+1) (supply q F j) ∧
    (test (entries (q+j+1)) (supply q F j)).isSome = true := by
  have t := h.room
  have e := h.twice
  have v : 2 ≤ q+j+1 := by omega
  unfold supply
  split
  · next a =>
    constructor
    · refine ⟨?_,(by decide : 3 ≤ 8),rfl,rfl,(by unfold StepAllowed;decide : StepAllowed 8 4)⟩
      change List.Pairwise (· < ·) [1,F j+1,j+1,j+2,q+1,addr q (F j),addr q j,addr q j+1]
      simp [addr]
      omega
    have m := entries_read (i:=0) v (Nat.zero_le _)
    simp only [Nat.zero_add,pow_zero] at m
    simp only [test,wide,addr,List.map_cons,List.map_nil,m,
      entries_read v (show F j ≤ q+j+1 by omega),entries_read v (show j ≤ q+j+1 by omega),
      entries_read v (show j+1 ≤ q+j+1 by omega),entries_read v (show q ≤ q+j+1 by omega),
      entries_read v (show q+F j ≤ q+j+1 by omega),entries_read v (show q+j ≤ q+j+1 by omega),
      entries_read v le_rfl]
    exact h.four a.2 u
  constructor
  · refine ⟨?_,le_rfl,rfl,rfl,(by unfold StepAllowed;decide : StepAllowed 3 1)⟩
    change List.Pairwise (· < ·) [0,addr q j,addr q j+1]
    simp [addr]
  simp only [test,one,addr,List.map_cons,List.map_nil,entries_zero,
    entries_read v (show q+j ≤ q+j+1 by omega),entries_read v le_rfl]
  exact jump_pow (q+j)

theorem Band.admitted (h : Band q d) (F : ℕ → ℕ) (l : n ≤ d+1) :
    Admitted (initialRows q F n) (entries (q+n)) := by
  have t := h.room
  have w := h.twice
  induction n with
  | zero => exact (values_min _).1
  | succ n ih =>
    have a := ih (by omega)
    obtain ⟨r,b⟩ := h.issued F (show n ≤ d by omega)
    have v : 2 ≤ q+n := by omega
    rw [entries_step v] at b
    rw [initialRows,Nat.add_succ,entries_step v]
    apply admitted_snoc a _ _ b
    · rw [prefix_size (by omega)];exact r
    rw [last_entries v]
    exact pow_lt (Nat.lt_succ_self _)

end DyadicRows
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.Band.issued
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.Band.admitted

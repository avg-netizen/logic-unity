import LogicUnity.CrossRepo.RealizeCompletionCommonLevels
import LogicUnity.CrossRepo.RealizeCompletionCommonPair
import LogicUnity.CrossRepo.RealizeCompletionSingle

/-!
# The same word faces every singleton comparison

The tape varies only in the address used in the earlier triple.
Neither the minimal input chart nor the actual last-row word
depends on this address.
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

def anchor (m : ℕ) := 2^(2+m)
def high (k : ℕ) := tower (k+2)
def family (m i k n : ℕ) := Force.suffix (tape m i k) n
def beforeLast (m k n : ℕ) := levels m k ++ [Force.start n]
def input (m k n : ℕ) := Force.chart (beforeLast m k n) n

def Wins (H : Leveled) (b e p x : ℕ) :=
  ∀ v, RowActs (initial H) v [0,1,b,e,p] 2 →
    (initial H).act (winner H b e p) x ≤ (initial H).act v x

theorem endpoint (v : index m k < (tape m i k).length) :
    (tape m i k)[index m k] = row (mark m) (prior m i k).length := by
  have eq : index m k = (prior m i k).length := (prior_length ..).symm
  generalize index m k = y at eq v ⊢
  subst y
  exact end_row _ _ v

variable (a : MinimalChart (prior m i k) (levels m k)) (l : 1 < i) (h : i < mark m)

include a in
theorem points (p : ℕ) :
    (row (mark m) (prior m i k).length).1.map (read (levels m k ++ [p])) =
      [0,1,anchor m,high k,p] := by
  have u := a.1.length
  have v : mark m ≤ (prior m i k).length := by
    rw [prior_length];have := Nat.two_pow_pos k;omega
  simp only [row,List.map_cons,List.map_nil]
  rw [read_attach (by omega : 0 < (levels m k).length),
    read_attach (by omega : 1 < (levels m k).length),
    read_attach (by omega : mark m < (levels m k).length),
    read_attach (by omega : (prior m i k).length+1 < (levels m k).length),
    ←u,read_end,first,second,middle,read_last a.1,owner]
  rfl

include a l h in
theorem admit (d : high k < p) {v : (initial H).A}
    (r : RowActs (initial H) v [0,1,anchor m,high k,p] 2) :
    Admitted (tape m i k) (levels m k ++ [p]) := by
  have w : mark m ≤ (prior m i k).length := by
    rw [prior_length];have := Nat.two_pow_pos k;omega
  apply admitted_snoc a.1 (row_ok (l.trans h) w) ((owner m k).trans_lt d)
  apply (test_iff H _).mpr
  rw [points a]
  exact ⟨v,r⟩

include a l h in
theorem winner_row (H : Leveled) (b : Admitted (tape m i k) (levels m k ++ [p])) :
    RowActs (initial H) (winner H (anchor m) (high k) p) [0,1,anchor m,high k,p] 2 ∧
    chosen H (tape m i k) (index m k) (levels m k ++ [p]) =
      [(initial H).act (winner H (anchor m) (high k) p) (read (values m) i)] := by
  obtain ⟨s,t⟩ := active k l h
  have test := choice_at b s.fit
  have e : (tape m i k)[index m k]'s.fit = row (mark m) (prior m i k).length := endpoint s.fit
  rw [e] at test
  have g := tested_word H test
  rw [points a] at g
  unfold RealizeTapeRecognition.test at test
  rw [points a] at test
  change RealizeRowSolver.witness [0,1,anchor m,high k,p] 2 = _ at test
  rw [winner,test,Option.getD_some]
  have r : i < (levels m k).length := by
    rw [a.1.length,prior_length];have := Nat.two_pow_pos k;omega
  refine ⟨g,?_⟩
  simp only [chosen,t,List.map_cons,List.map_nil,read_attach r,early m k h.le]
  rw [←image_eq,build,eval_pure]

include a l h in
theorem feasible (s : Step (tape m i k) (index m k)) {x : ℕ} :
    s.Feasible H (levels m k ++ [p]) [x] ↔
    ∃ v, RowActs (initial H) v [0,1,anchor m,high k,p] 2 ∧
      (initial H).act v (read (values m) i) = x := by
  have e : (tape m i k)[index m k]'s.fit = row (mark m) (prior m i k).length := endpoint s.fit
  have r : i < (levels m k).length := by
    rw [a.1.length,prior_length];have := Nat.two_pow_pos k;omega
  rw [Step.Feasible,e,points a,(active k l h).2]
  simp only [List.map_cons,List.map_nil,read_attach r,early m k h.le,List.cons.injEq,
    and_true]
  rfl

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.winner_row
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.feasible

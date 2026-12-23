import LogicUnity.CrossRepo.RealizeCompletionReverseStem

/-!
# The actual request and the strict comparison of the old charts

At address 38 the stride-four producer points to 36. The row
producing 36 has predecessor zero, so there is exactly one
interior request. The last two choices of input differ only at
addresses 34 and 35.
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

namespace ReverseExample
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}

open RealizeTapePointwise (Scale minimum_position zero_gap)
open DyadicRows (scaling)

set_option maxRecDepth 4096

theorem top_row (v : 38 < tape.length) : tape[38] = activeRow := by
  unfold tape
  simp only [List.getElem_append_right prior_size.le,prior_size,Nat.sub_self,List.getElem_cons_zero]

theorem requested : requests tape 38 = [36] := by
  rw [requests,List.getD_eq_getElem _ _ (by rw [tape_size];decide),top_row]
  change inserted tape 35 38 = [36]
  have h : predecessor tape 38 = 36 := rfl
  have g : predecessor tape 36 = 0 := rfl
  unfold inserted
  rw [chainXs,if_pos (by decide : 35 < 38)]
  change ((38 :: chainXs tape 35 37 (predecessor tape 38)).drop 1).dropLast = _
  rw [h,chainXs,if_pos (by decide : 35 < 36)]
  change ((38 :: 36 :: chainXs tape 35 36 (predecessor tape 36)).drop 1).dropLast = _
  rw [g,chainXs,if_neg (by decide : ¬35 < 0)]
  rfl

theorem asks : ask tape 38 = [36] := by rw [ask,requested];rfl

theorem step : Step tape 38 := by
  have a := prior_ok (p:=48) (by decide) (by decide)
  refine ⟨valid_snoc a.valid active_ok,by rw [tape_size];decide,?_,by rw [requested];decide⟩
  rw [top_row]
  rfl

theorem input_le (y : ℕ) : input 48 y ⊑ input 56 y := by
  rewrite [input_split,input_split]
  exact Force.append_below (reflexive _) (.cons (by decide) (.cons (by decide) (reflexive _)))

theorem input_ne (y : ℕ) : input 48 y ≠ input 56 y := by
  intro e
  have r : read (input 48 y) 34 = read (input 56 y) 34 := congrArg (fun xs => read xs 34) e
  exact (by decide : (2:ℕ)^48 ≠ 2^56) (((data 48 y).at34.symm.trans r).trans (data 56 y).at34)

theorem active_values (s : Step tape 38) (xs : List ℕ) :
    (tape[38]'s.fit).1.map (read xs) =
      [read xs 34,read xs 35,read xs 38,read xs 39,read xs 40] ∧ (tape[38]'s.fit).2 = 2 := by
  rw [top_row]
  exact ⟨rfl,rfl⟩

theorem feasible {f : (initial H).A} (r : Acts H 56 y f) (w : (initial H).act f (2^58) = 2^62) :
    step.Feasible H (input 56 y) [2^62] := by
  refine ⟨f,?_,?_⟩
  · rewrite [top_row,at_active];exact r
  simp only [asks,List.map_cons,List.map_nil,(data 56 y).at36,w]

end ReverseExample
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.requested
#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.feasible

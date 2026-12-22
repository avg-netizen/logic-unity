import LogicUnity.CrossRepo.RealizeCompletionDyadicVerdict

/-!
# Concrete least charts without evaluating any large finite table

A stride-three row leaves a missing crossing at 64 even though
the positive predecessor is 16. At the first nontrivial stage of
the general construction a singleton request skips an address.
The old chart ends at 65536. The numerical chooser returns 16384.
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

open RealizeTapePointwise (PosCross Window minimum_position)
def shortTape := beginTape 4 ++ [([1,3,4,5,7,8],3)]

theorem short_admitted : Admitted shortTape (values 5) := by
  have a := (values_min 4).1
  change Admitted (beginTape 4 ++ [([1,3,4,5,7,8],3)]) (values 4 ++ [128])
  refine admitted_snoc a ?_ ?_ ?_
  · exact ⟨by change List.Pairwise (· < ·) [1,3,4,5,7,8];decide,
      (by decide : 3 ≤ 6),rfl,rfl,(by unfold StepAllowed;decide : StepAllowed 6 3)⟩
  · rw [last_values];decide
  change (witness [1,4,8,16,64,128] 3).isSome = true
  obtain ⟨f,c,t⟩ := scaling (q:=4) (N:=257) ⟨2,rfl⟩ (by decide)
  apply (witness_at (N:=257) (by simp) 3).mpr
  refine ⟨f,⟨by decide,c⟩,?_⟩
  intro i v
  change i+3 < 6 at v
  have b : i ≤ 2 := by omega
  interval_cases i
  · exact t 0 (by decide)
  · exact t 2 (by decide)
  · exact t 3 (by decide)

theorem short_least : Least shortTape (values 5) := by
  refine ⟨short_admitted,fun ys a =>
    (pointwise_iff (short_admitted.length.trans a.length.symm)).mpr ?_⟩
  intro i l
  rcases i with _|i
  · exact Nat.zero_le _
  have u := a.length
  have w := short_admitted.length
  rw [values_pow 5 (by rw [values_size] at l;omega)]
  exact (Nat.le_add_left _ _).trans (minimum_position a (by omega))

theorem short_obstruction :
    read (values 5) (predecessor shortTape 7) = 16 ∧
    read (values 5) 7 = 64 ∧ read (values 5) 8 = 128 ∧ ¬PosCross 64 128 := by
  exact ⟨rfl,rfl,rfl,Window.no_cross ⟨4,0,by decide,rfl,by decide⟩⟩

theorem stage_two (H : Leveled) :
    let P := tape 8 4 [2]
    let xs := input 8 4
    Step P 13 ∧ ask P 13 = [11] ∧ read xs 11 = 1024 ∧
      read xs 15 = 65536 ∧ chosen H P 13 xs = [16384] ∧
      Least P xs ∧ Least (target P 13) (forward H P 13 xs) ∧ Descends H P 13 := by
  have h : Band 8 4 := ⟨by decide,rfl,2,rfl⟩
  obtain ⟨s,t,a,b,_,d⟩ := h.both H (L:=[2]) (by simp [Picks]) (by decide)
  have e : ask (tape 8 4 [2]) (index 8 4) = [11] := by rw [ask,t];rfl
  have r := h.chosen_eq H s
  rw [e] at r
  exact ⟨s,e,rfl,rfl,r,a,b,d⟩

end DyadicRows
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.short_least
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.stage_two

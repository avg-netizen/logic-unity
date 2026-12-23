import LogicUnity.CrossRepo.RealizeCompletionReverseProof
import LogicUnity.CrossRepo.RealizeCompletionVerdict

/-!
# Loss on every complete schedule

A single indispensable projection is also indispensable after any
legal schedule that reaches settlement. Already after one step there
are more distinct minimal charts, even with just one request.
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


theorem every_settled (s : Step P k) (m : Seen H P k xs)
    {ks : List ℕ} (a : allowed P ks) (d : Settled (endTape P ks)) :
    occurs H P ks xs := by
  obtain ⟨ys,t,w⟩ := m
  refine occurs_later s.valid (ks:=[k]) ⟨⟨s.fit,s.suit⟩,trivial⟩ a d ⟨ys,t,?_⟩
  simpa only [projectAll,if_neg s.active] using w

theorem whole_failure (s : Step P k) (m : Seen H P k xs) (u : xs ∉ front H P) :
    ∃ ys ∈ reverseFailures H P, projectAll P (schedule P) ys = xs := by
  obtain ⟨ys,t,w⟩ := every_settled s m (schedule_allowed s.valid) (schedule_settled s.valid)
  exact ⟨ys,List.mem_filter.mpr ⟨t,decide_eq_true (by rw [w];exact u)⟩,w⟩

theorem consequences (H : Leveled) :
    ∃ N, ∀ n > N,
      let P := Force.suffix tape n
      let xs := Force.chart (input 56 (Force.start n)) n
      Step P 38 ∧ ask P 38 = [36] ∧
      (front H P).toFinset.card < (front H (target P 38)).toFinset.card ∧
      reverseCheck H P 38 = false ∧ ¬ Common H P ∧
      xs ∉ front H P ∧ (∃ ys ∈ reverseFailures H P, projectAll P (schedule P) ys = xs) ∧
      ∀ ks, allowed P ks → Settled (endTape P ks) → occurs H P ks xs := by
  obtain ⟨N,h⟩ := obstruction H
  refine ⟨N,?_⟩
  intro n l
  obtain ⟨s,m,u,b⟩ := h n l
  exact ⟨s,(step.ask_eq (Force.original tape n)).trans asks,
    lt_of_not_ge (fun v => b (s.descends_of_card H v)),
    Bool.eq_false_iff.mpr (fun v => b (reverseCheck_iff.mp v)),
    fun v => b (sweepReverse_step s ((common_iff H s.valid).mp v)),u,
    whole_failure s m u,fun _ a d => every_settled s m a d⟩

end ReverseExample
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.consequences

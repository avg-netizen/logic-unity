import LogicUnity.CrossRepo.RealizeQiProcess
import LogicUnity.CrossRepo.RealizeQiCompletion

/-!
# Evaluating a whole Qi trace in the limit

Transporting its generator transports the interpretation of every code,
including every code introduced by copy or completion. The example
uses a literal path with three transient calls and a limit call.
-/

namespace LogicUnity.CrossRepo.RealizeQiLimit

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy AppMixedSuffix AppDyadicCritical
open RealizeClosedShifts RealizeQiSource RealizeQiTrace RealizeOrbitSchedule
open RealizeQiProcess RealizeSeedAnswer SubtleOmega TriplesMeasureSeeds

universe u
variable (S : Scheme) {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)
variable (fast : S.Fast) (n : ℕ)

local notation "C" => compSystem S.H U
local notation "L" => S.leg U fast n
local notation "prom" => S.promote fast n

theorem eval_limit (j : Active S.H) (w : Code) :
    eval C (prom j) w = prom (eval C j w) := by
  induction w with
  | gen => rfl
  | app a b ha hb =>
    rw [eval,eval,ha,hb]
    exact (S.promote_app fast n _ _).symm
  | comp a b ha hb =>
    rw [eval,eval,ha,hb]
    exact (S.promote_comp fast n _ _).symm

theorem pin_limit (j : Active S.H) (w : Code) :
    pin C (prom j) w = L (pin C j w) := by
  rw [pin,pin,eval_limit]
  exact (actionSystem S.H U).crit_app (S.into fast n) (eval C j w)

theorem square (j : Active S.H) (w : Code) (x : IterUlt U) :
    S.act U (eval C (prom j) w) (L x) = L (S.act U (eval C j w) x) := by
  rw [eval_limit]
  exact S.act_leg U fast n _ _

/-- This applies to the *same* computed syntax at each intermediate step. -/
theorem natural (j : Active S.H) (D : Deck) :
    (interpret C (prom j) D).1 = L ∘ (interpret C j D).1 ∧
    (interpret C (prom j) D).2 = (interpret C j D).2.map prom := by
  constructor
  · exact funext fun i => pin_limit S U fast n j (D.1 i)
  · have e : eval C (prom j) = prom ∘ eval C j := funext (eval_limit S U fast n j)
    exact (congrArg (fun f => D.2.map f) e).trans
      (List.map_map (l:=D.2) (f:=eval C j) (g:=prom)).symm

theorem copy_commutes (j : Active S.H) (P : Pat) (D : Deck) :
    let out := AppPartialCopy.copyData (actionSystem S.H U).app (actionSystem S.H U).act
      P (interpret C (prom j) D).1 (interpret C (prom j) D).2
    out.1 = L ∘ (interpret C j (copy P D)).1 ∧
    out.2 = (interpret C j (copy P D)).2.map prom := by
  rw [←copy_eq]
  exact natural S U fast n j _

theorem completion_commutes (j : Active S.H) (D : Deck) (i : ℕ) (T : Row) :
    let out := AppSemanticCompletion.compData (actionSystem S.H U).act
      (interpret C (prom j) D).1 (interpret C (prom j) D).2 i T
    out.1 = L ∘ (interpret C j (fill D i T)).1 ∧
    out.2 = (interpret C j (fill D i T)).2.map prom := by
  rw [←fill_eq]
  exact natural S U fast n j _

theorem limit_walk {P Q : Pat} (v : Valid P) {ms : List ℕ}
    (run : walk rawStep P ms = some Q) :
    let D := trace P (source P) ms
    Realized C (prom (gen S.H)) Q D ∧
      (interpret C (prom (gen S.H)) D).1 = L ∘ points S.H U D ∧
      ReflectionCertificates.Cert (imageSystem (IterUlt U)).toSys Q (L ∘ points S.H U D) := by
  intro D
  have r := lifted_walk S.H U v run
  refine ⟨walk_all _ _ v run,?_,?_,?_⟩
  · rw [(natural S U fast n _ _).1,points_eq]
  · intro i k h b
    exact (S.movers U fast n).2.mono (r.2.mono i k h b)
  · intro a ha
    rw [←List.map_map]
    exact (S.leg_fact U fast n _ _).mpr (r.2.rows a ha)

section Example

open RealizeQiCompletion (input middle output raw_step)

def middleDeck := copy input (source input)
def outputDeck := trace input (source input) [0]
def finalTape : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),
  ([0,1,2,3,5,6],3),([0,1,2,3,6,7],3),([0,1,2,3,7,8],3)]
def inherited : Code := .app (orbitWord 2) (power 1)

theorem exact_path :
    walk rawStep input [0] = some output ∧
    walk rawStep output [0,0,1] = some finalTape ∧
    walk rawStep input [0,0,0,1] = some finalTape ∧
    requests middle 3 = [2] ∧
    rowCode middleDeck 3 = inherited ∧
    rowCode outputDeck 3 = inherited ∧ rowCode outputDeck 4 = inherited ∧
    outputDeck.1 5 = .app inherited (orbitWord 2) ∧
    trace input (source input) [0,0,0,1] = trace output outputDeck [0,0,1] := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact trace_append (P:=input) (Q:=output) (ms:=[0]) rfl _ _

variable (H : Leveled)

noncomputable def exampleScheme := process H middleDeck 3

theorem read_from_row :
    (exampleScheme H).base =
      applyActive (wordAt H (orbitWord 2)) (compose (gen H) (gen H)) ∧
    (exampleScheme H).Fast := ⟨rfl,speed H _ _⟩

theorem literal_completion :
    let B := (exampleScheme H).bond U 0
    let θ := points H U middleDeck
    let xs := [0,1,3,4,5].map θ
    ReqAt xs 2 [θ 2] ∧ Answered B (θ 5) xs 2 [θ 2] ∧
      B (θ 2) = points H U outputDeck 5 ∧
      seed (M:=U) ((exampleScheme H).point 2) = θ 5 := by
  have v := ((initial (compSystem H U) (gen H) raw_step.1).copied raw_step.2.2.1).1
  have idx : 3 < middle.length := by decide
  have st : suitable (middle[3]'(by decide)).1 = true := by decide
  have ne : requests middle 3 ≠ [] := by decide
  refine ⟨request v idx st ne,answer v idx st ne,?_,matches_roof v idx st⟩
  change RealizeDyadicLift.lift U (system H) (wordAt H inherited)
    (seed (M:=U) (slotOf H (orbitWord 2))) = seed (M:=U) (slotOf H (.app inherited (orbitWord 2)))
  rw [RealizeDyadicLift.lift_seed]
  exact congrArg (seed (M:=U)) ((system H).crit_app (wordAt H inherited)
    (wordAt H (orbitWord 2))).symm

theorem example_limit :
    let T := exampleScheme H
    let l := T.leg U (read_from_row H).2 0
    let b := T.act U (T.promote (read_from_row H).2 0 T.base)
    let θ := points H U middleDeck
    Answered b (l (θ 5)) (([0,1,3,4,5].map θ).map l) 2 [l (θ 2)] ∧
      b (l (θ 2)) = l (points H U outputDeck 5) ∧
      Realized (compSystem H U) (T.promote (read_from_row H).2 0 (gen H)) finalTape
        (trace output outputDeck [0,0,1]) := by
  have v := ((initial (compSystem H U) (gen H) raw_step.1).copied raw_step.2.2.1).1
  refine ⟨limit_answer v (k:=3) (by decide) (by decide) (by decide),?_,?_⟩
  · exact ((exampleScheme H).act_leg U (read_from_row H).2 0 (exampleScheme H).base _).trans
      (congrArg ((exampleScheme H).leg U (read_from_row H).2 0) (literal_completion U H).2.2.1)
  · exact (limit_walk (exampleScheme H) U (read_from_row H).2 0 raw_step.1 exact_path.2.2.1).1

end Example

end LogicUnity.CrossRepo.RealizeQiLimit

#print axioms LogicUnity.CrossRepo.RealizeQiLimit.eval_limit
#print axioms LogicUnity.CrossRepo.RealizeQiLimit.natural
#print axioms LogicUnity.CrossRepo.RealizeQiLimit.copy_commutes
#print axioms LogicUnity.CrossRepo.RealizeQiLimit.completion_commutes
#print axioms LogicUnity.CrossRepo.RealizeQiLimit.limit_walk
#print axioms LogicUnity.CrossRepo.RealizeQiLimit.exact_path
#print axioms LogicUnity.CrossRepo.RealizeQiLimit.literal_completion
#print axioms LogicUnity.CrossRepo.RealizeQiLimit.example_limit

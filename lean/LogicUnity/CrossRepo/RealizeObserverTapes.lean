import LogicUnity.CrossRepo.RealizeObserverSolver
import LogicUnity.CrossRepo.RealizeTapeSupply
import LogicUnity.CrossRepo.RealizeOrbitSeparation

/-!
# The same solver, least tops and evaluator bounds on ultrafilter names

Each index may be given any idempotent with that profile. No global
choice of actor is required for an unlabelled tape. The extra common
orbit test has a different strength from a fixed-level row test.
-/

namespace LogicUnity.CrossRepo.RealizeObservers

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)

variable {P Q R : Ultrafilter Stack} {x y z : Y}


open RealizeTapeRecognition (Admitted read test)
open RealizeTapeMinimum (last)
open RealizeTapeSupply (Admission Supply)
open LaverDoughertyJech QiEvaluator

def SystemOfNames (θ : ℕ → Ultrafilter Stack) := ∀ i, AtMark (θ i) i

theorem system_exists : ∃ θ, SystemOfNames θ := by
  choose θ h using attainable
  exact ⟨θ,h⟩

def Realizes (θ : ℕ → Ultrafilter Stack) (G : Pat) (xs : List ℕ) :=
  Valid G ∧ xs.length = G.length+2 ∧ (xs.map θ).Pairwise Before ∧
    ∀ r ∈ G, ∃ c, RowTest c (r.1.map (θ ∘ read xs)) r.2

def Common (θ : ℕ → Ultrafilter Stack) (G : Pat) (xs : List ℕ) :=
  Realizes θ G xs ∧ ∃ c, RowTest c (xs.map θ) 1

variable {θ : ℕ → Ultrafilter Stack} (u : SystemOfNames θ)
  {G : Pat} {xs : List ℕ}

include u

theorem increasing : (xs.map θ).Pairwise Before ↔ xs.Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact ⟨fun h => h.imp fun {i j} => (atmark_before (u i) (u j)).mp,
    fun h => h.imp fun {i j} => (atmark_before (u i) (u j)).mpr⟩

theorem admit : Realizes θ G xs ↔ Admitted G xs := by
  rw [Realizes,increasing u]
  have e (r : Row × ℕ) : (∃ c, RowTest c (r.1.map (θ ∘ read xs)) r.2) ↔
      (test xs r).isSome = true := by
    rw [←List.map_map,←one_row u];rfl
  simp only [e]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.valid,h.length,h.sorted,h.rows⟩⟩

theorem recognize (G : Pat) (xs : List ℕ) :
    RealizeTapeRecognition.check G xs = true ↔ Realizes θ G xs := by
  rw [RealizeTapeRecognition.check_iff,admit u]

theorem least_names {ws : List LTerm} (e : RealizeTapeMinimum.solve H G = some (xs,ws)) :
    Realizes θ G xs ∧
    (∀ ys, Realizes θ G ys → xs.reverse ≤ ys.reverse) ∧
    (∀ ys, Realizes θ G ys → List.Forall₂ (· ≤ ·) ys xs → ys = xs) ∧
    IsLeast {k | ∃ ys, Realizes θ G ys ∧ last ys = k} (last xs) := by
  obtain ⟨a,_,l,t,m⟩ := RealizeTapeMinimum.specification H e
  simp only [admit u]
  exact ⟨a,l,t,m⟩

theorem ordinary :
    (∀ G, Valid G → ∃ xs, Realizes θ G xs) ↔ Supply := by
  rw [←RealizeTapeSupply.admission_iff,Admission]
  simp only [admit u]

theorem budget {i m : ℕ} (v : Valid G)
    (a : Realizes θ (RealizeTapeSupply.prepare i G) xs)
    (p : 0 < m) (l : m ≤ RealizeTapeSupply.capacity i) :
    ∃ w, QiEvaluator.eval (2^(last xs+1)) G m = some w ∧ Computes G m w ∧
      read xs 0 + 2^w ≤ last xs ∧ Acc (AppSingleLevelPathBudget.Move m) G :=
  RealizeTapeSupply.prepared_budget v ((admit u).mp a) p l

theorem common_iff : Common θ G xs ↔ RealizeOrbitTapes.OrbitTape G xs := by
  rw [Common,admit u,←one_row u];rfl

theorem common_all :
    (∀ G, Valid G → ∃ xs, Common θ G xs) ↔ FTotal := by
  simp only [common_iff u,RealizeOrbitTapes.all_valid]

theorem separated :
    Realizes θ RealizeOrbitSeparation.tape RealizeOrbitSeparation.pins ∧
      ∀ ys, (∀ k ∈ ys, k < 9) → ¬Common θ RealizeOrbitSeparation.tape ys := by
  simp only [admit u,common_iff u]
  exact ⟨RealizeOrbitSeparation.admitted,fun _ h => RealizeOrbitSeparation.no_orbit h⟩

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.system_exists
#print axioms LogicUnity.CrossRepo.RealizeObservers.increasing
#print axioms LogicUnity.CrossRepo.RealizeObservers.admit
#print axioms LogicUnity.CrossRepo.RealizeObservers.recognize
#print axioms LogicUnity.CrossRepo.RealizeObservers.least_names
#print axioms LogicUnity.CrossRepo.RealizeObservers.ordinary
#print axioms LogicUnity.CrossRepo.RealizeObservers.budget
#print axioms LogicUnity.CrossRepo.RealizeObservers.common_iff
#print axioms LogicUnity.CrossRepo.RealizeObservers.common_all
#print axioms LogicUnity.CrossRepo.RealizeObservers.separated

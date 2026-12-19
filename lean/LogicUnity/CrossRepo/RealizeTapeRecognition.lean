import LogicUnity.CrossRepo.RealizeRowSolver
import LogicUnity.CrossRepo.RealizeQiLeast
import LogicUnity.CrossRepo.RawValidCallOrder

/-!
# Recognition of unlabelled tapes on a given finite dyadic chart

Each row may choose a different word. The check returns the same answer
in all models. It also recovers pure witnesses for the entire tape.
-/

namespace LogicUnity.CrossRepo.RealizeTapeRecognition
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppDyadicCritical AppRibbonCopy AppMixedSuffix RealizeQiSource RealizeQiTrace
open RealizeQiComparison RealizeQiUniversality RealizeQiLeast RealizeLaverLists
open RealizeAbstractTables RealizeRowSolver OmegaLinedSeeds

def read (xs : List ℕ) (i : ℕ) := xs.getD i 0

def test (xs : List ℕ) (r : Row × ℕ) := witness (r.1.map (read xs)) r.2

def check (P : Pat) (xs : List ℕ) :=
  patternSyntax P && decide (xs.length = P.length + 2) &&
    decide (xs.Pairwise (· < ·)) && P.all (fun r => (test xs r).isSome)

def output (P : Pat) (xs : List ℕ) :=
  P.map (fun r => (test xs r).getD LTerm.gen)

structure Admitted (P : Pat) (xs : List ℕ) : Prop where
  valid : Valid P
  length : xs.length = P.length + 2
  sorted : xs.Pairwise (· < ·)
  rows : ∀ r ∈ P, (test xs r).isSome = true

theorem check_iff (P : Pat) (xs : List ℕ) : check P xs = true ↔ Admitted P xs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,←valid_iff_syntax]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,
    fun h => ⟨⟨⟨h.valid,h.length⟩,h.sorted⟩,h.rows⟩⟩

variable {P : Pat} {xs : List ℕ}
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

theorem sound (h : Admitted P xs) :
    Rows E (gamma E j ∘ read xs) P ((output P xs).map (term E j)) := by
  have q := h.rows
  clear h
  induction P with
  | nil => exact .nil
  | cons r rs ih =>
    refine List.Forall₂.cons ?_ (ih (fun s m => q _ (by simp [m])))
    have t := q r (by simp)
    change RowActs E (term E j ((test xs r).getD .gen)) (r.1.map (gamma E j ∘ read xs)) r.2
    cases e : test xs r with
    | none => simp [e] at t
    | some w =>
      have u := result E j (T:=[⟨r.1.map (read xs),r.2,true⟩]) (w:=w) e
      simpa only [Option.getD_some,Satisfies,List.mem_singleton,forall_eq,List.map_map,iff_true]
        using u

theorem named (P : Pat) (xs : List ℕ) :
    Admitted P xs ↔ Valid P ∧ xs.length = P.length + 2 ∧ xs.Pairwise (· < ·) ∧
      ∀ r ∈ P, ∃ w, RowActs E (term E j w) (r.1.map (gamma E j ∘ read xs)) r.2 := by
  simp only [← List.map_map,← witness_iff j]
  exact ⟨fun h => ⟨h.valid,h.length,h.sorted,h.rows⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

variable {E} {C : ComposeLaws E} (L : Laver E C)

include L in
theorem generated (P : Pat) (xs : List ℕ) :
    Admitted P xs ↔ Valid P ∧ xs.length = P.length + 2 ∧ xs.Pairwise (· < ·) ∧
      ∀ r ∈ P, ∃ a, RowActs E (eval C j a) (r.1.map (gamma E j ∘ read xs)) r.2 := by
  simp only [← List.map_map,← witness_code_iff j L]
  exact ⟨fun h => ⟨h.valid,h.length,h.sorted,h.rows⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

variable (H : Leveled)

def initialChart (P : Pat) := (List.range (P.length+2)).map (numbers H (source P))

def cap (P : Pat) := numbers H (source P) (P.length+1)

theorem orbit (P : Pat) : numbers H (source P) = kappa (initial H) (root H) :=
  (attained H _).symm.trans (source_eq _ _ _)

theorem read_initial (P : Pat) (i : ℕ) (l : i ≤ P.length+1) :
    read (initialChart H P) i = kappa (initial H) (root H) i := by
  rw [read,initialChart,orbit,List.getD_eq_getElem _ _ (by simp;omega),
    List.getElem_map,List.getElem_range]

theorem initial_fits (v : Valid P) : Admitted P (initialChart H P) := by
  have L₀ : Laver (initial H) (ops H) := laver _
  rw [generated (root H) L₀]
  refine ⟨v,by simp [initialChart],?_,?_⟩
  · rw [initialChart,orbit,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun l => kappa_strictMono _ _ l)
  · intro r h
    refine ⟨compile r,?_⟩
    have e : r.1.map (gamma (initial H) (root H) ∘ read (initialChart H P)) =
        r.1.map (kappa (initial H) (root H)) := by
      apply List.map_congr_left
      intro i m
      rw [Function.comp_apply,initial_gamma,read_initial H P _ (valid_bounded v r h i m)]
    rw [e]
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    have row := v.rows i hi
    exact compile_spec _ _ _ row.step_pos (by have := row.nontrivial;omega) row.increasing

theorem cap_spec (P : Pat) : cap H P = sig H (uL (P.length+1)) := by
  rw [cap,orbit,← crit_uWord,← u_eval,identifies _ _ H,initial_gamma]

theorem in_cap (P : Pat) : ∀ i ∈ initialChart H P, i ≤ cap H P := by
  rw [initialChart,cap,orbit]
  intro i h
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp h
  exact (kappa_strictMono _ _).monotone (by rw [List.mem_range] at m;omega)

end LogicUnity.CrossRepo.RealizeTapeRecognition

#print axioms LogicUnity.CrossRepo.RealizeTapeRecognition.sound
#print axioms LogicUnity.CrossRepo.RealizeTapeRecognition.named
#print axioms LogicUnity.CrossRepo.RealizeTapeRecognition.generated
#print axioms LogicUnity.CrossRepo.RealizeTapeRecognition.initial_fits
#print axioms LogicUnity.CrossRepo.RealizeTapeRecognition.cap_spec

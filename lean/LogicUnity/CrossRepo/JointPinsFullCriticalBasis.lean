import LogicUnity.CrossRepo.JointPinsFullCriticalPath

/-!
# Every realized deck supplies its own initial row for all future calls

A change of origin affects only the auxiliary words in expansions.
Nothing in an existing deck needs to be expressed in the new generator.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open AppMixedSuffix RawTransientClosure RawCallOrder RealizeQiTrace
open RealizeQiProcess (rowCode)
open RealizeQiSource
variable {α : Type v} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra.{v,w} α}
variable {C : ComposeLaws E} {j : E.A} {P Q : Pat} {D : Deck}
  {W : ℕ → Code} {b : ℕ → α}

def usingWord (x : Code) : Code → Code
  | .gen => x
  | .app a b => .app (usingWord x a) (usingWord x b)
  | .comp a b => .comp (usingWord x a) (usingWord x b)

theorem evaluated (C : ComposeLaws E) (j : E.A) (x y : Code) :
    eval C j (usingWord x y) = eval C (eval C j x) y := by
  induction y with
  | gen => rfl
  | app a b l r | comp a b l r => simp only [usingWord,eval,l,r]

def auxiliary (x : Code) := usingWord x ∘ lining

theorem from_word (C : ComposeLaws E) (j : E.A) (x : Code) :
    Ready C j (auxiliary x) (kappa E (eval C j x)) := by
  intro n
  rw [auxiliary,Function.comp_apply,evaluated,eval_lining]
  exact wit_spec E _ _

theorem acts_at (h : Realized C j P D) (n : ℕ) (hn : n < P.length) :
    RowActs E (eval C j (rowCode D n)) (P[n].1.map (interpret C j D).1) P[n].2 := by
  have t : n < D.2.length := by rw [h.length];exact hn
  have l : n < (interpret C j D).2.length := by simp [interpret,t]
  have r := h.rows.get hn l
  change RowActs E ((D.2.map (eval C j))[n]'l) _ _ at r
  rw [List.getElem_map] at r
  rw [rowCode,List.getD_eq_getElem _ _ t]
  exact r

theorem basis (h : Realized C j P D) (i : ℕ) (l : i ≤ 2) :
    (interpret C j D).1 i = kappa E (eval C j (rowCode D 0)) i := by
  let θ := (interpret C j D).1
  let a := eval C j (rowCode D 0)
  have v : 0 < P.length := by have := h.valid.base_len;omega
  have t := acts_at h 0 v
  have e : P[0] = ([0,1,2],1) := by
    obtain ⟨p,rfl⟩ := h.valid.starts
    rfl
  rw [e] at t
  have c : E.crit a = θ 0 := t.1.choose_spec
  have d : E.act a (θ 0) = θ 1 := t.2 0 (by simp)
  have u : E.act a (θ 1) = θ 2 := t.2 1 (by simp)
  change θ i = kappa E a i
  interval_cases i
  · exact c.symm
  · rw [kappa,kappa,c,d]
  · rw [kappa,kappa,kappa,c,d,u]

def inheritDeck (P : Pat) (D : Deck) := path (auxiliary (rowCode D 0)) P D

theorem inherits (h : Realized C j P D) {ms : List ℕ} (r : walk rawStep P ms = some Q) :
    Realized C j Q (inheritDeck P D ms) ∧
    (∀ i ≤ 2, (interpret C j (inheritDeck P D ms)).1 i = (interpret C j D).1 i) ∧
    ((∀ m ∈ ms, m = 0) → top C j Q (inheritDeck P D ms) ≤ top C j P D) := by
  obtain ⟨a,t,v⟩ := follows (from_word C j (rowCode D 0)) h
    (fun i l => basis h i (by omega)) r
  refine ⟨a,t,fun m => v ?_⟩
  intro k u
  rw [m k u,basis h 2 le_rfl]

theorem limit_effect (h : Realized C j P D) {m : ℕ}
    (r : rawStep P m = some Q) (t : Raw.case P = .limit) :
    let d := newDeck (auxiliary (rowCode D 0)) P D m
    top C j P D ≤ top C j Q d ∧ (top C j Q d = top C j P D ↔ m = 0) := by
  have e := (next_row (from_word C j (rowCode D 0)) h (fun i l => basis h i (by omega)) r).2.2
  unfold Effect at e
  rw [t,basis h 2 le_rfl] at e
  simp only [(kappa_strictMono E _).lt_iff_lt,(kappa_strictMono E _).injective.eq_iff] at e
  exact ⟨le_of_not_gt fun u => by have := e.1.mp u; omega, e.2.trans (by omega)⟩


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.evaluated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.from_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.acts_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.basis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.inherits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.limit_effect

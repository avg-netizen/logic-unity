import LogicUnity.CrossRepo.JointPinsFullCriticalExpansion

/-!
# Exact top changes for a freely lined path

The limit rule compares two points on the auxiliary sequence before the
final row acts. This gives all three comparisons at once.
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

def newDeck (W : ℕ → Code) (P : Pat) (D : Deck) (m : ℕ) : Deck :=
  match Raw.case P with
  | .limit => splitLast W P D m
  | .M => transient P D
  | _ => truncate D

def path (W : ℕ → Code) (P : Pat) (D : Deck) : List ℕ → Deck
  | [] => D
  | m :: ms =>
    match rawStep P m with
    | none => D
    | some R => path W R (newDeck W P D m) ms

theorem path_append {ms : List ℕ} (e : walk rawStep P ms = some Q)
    (D : Deck) (ks : List ℕ) :
    path W P D (ms ++ ks) = path W Q (path W P D ms) ks := by
  induction ms generalizing P D with
  | nil =>
    have : P=Q := Option.some.inj e
    subst Q
    rfl
  | cons m ms ih =>
    rw [walk] at e
    obtain ⟨R,h,g⟩ := Option.bind_eq_some_iff.mp e
    simp only [List.cons_append,path,h]
    exact ih g _

def BaseFit (C : ComposeLaws E) (j : E.A) (D : Deck) (b : ℕ → α) :=
  ∀ i ≤ 1, (interpret C j D).1 i = b i

def Effect (P : Pat) (x y before after : α) : Prop :=
  match Raw.case P with
  | .limit => (after < before ↔ x < y) ∧ (after = before ↔ x = y)
  | .M => after = before
  | _ => after < before

variable (s : Ready C j W b)
include s

theorem Ready.increasing : StrictMono b := by
  have e (n : ℕ) : b 0 < b (n+1) := by
    rw [←(s n).2.1,←(s n).1]
    exact E.crit_lt _
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => exact e 0
  | succ n =>
    have t := E.act_strictMono (eval C j (W n)) (e n)
    rwa [(s n).2.1,(s n).2.2] at t

theorem next_row (h : Realized C j P D) (lo : BaseFit C j D b)
    {m : ℕ} (run : rawStep P m = some Q) :
    Realized C j Q (newDeck W P D m) ∧
      (∀ i ≤ 2, (interpret C j (newDeck W P D m)).1 i = (interpret C j D).1 i) ∧
      Effect P (b (m+2)) ((interpret C j D).1 2)
        (top C j P D) (top C j Q (newDeck W P D m)) := by
  have nz : Raw.case P ≠ .zero := fun e => by simp [rawStep,e] at run
  have l := case_nonzero_size h.valid nz
  have trim : top C j P.dropLast (RealizeQiTrace.truncate D) < top C j P D := by
    apply h.mono
    rw [List.length_dropLast]
    omega
  unfold rawStep at run
  unfold newDeck Effect
  cases e : Raw.case P with
  | zero => contradiction
  | del | successor =>
    rw [e] at run
    by_cases v : m=0
    · have eq : P.dropLast = Q := by simpa [v] using run
      subst Q
      exact ⟨h.truncate l,fun _ _ => rfl,trim⟩
    · simp [v] at run
  | M =>
    rw [e] at run
    by_cases v : m=0
    · have eq : M P = some Q := by simpa [v] using run
      obtain ⟨g,t,small⟩ := h.transient eq
      exact ⟨g,small,t⟩
    · simp [v] at run
  | limit =>
    rw [e] at run
    obtain ⟨g,small,J,_,t,u⟩ := splitLast_ok s h (m:=m) e run lo
    refine ⟨g,small,?_⟩
    unfold top
    rw [t,u]
    exact ⟨(E.act_strictMono _).lt_iff_lt,(E.act_strictMono _).injective.eq_iff⟩

omit s in
theorem effect_le {a d x y : α} (e : Effect P x y a d)
    (l : Raw.case P = .limit → x ≤ y) : d ≤ a := by
  unfold Effect at e
  cases h : Raw.case P <;> rw [h] at e
  all_goals try exact e.le
  exact (l h).lt_or_eq.elim (fun t => (e.1.mpr t).le) (fun t => (e.2.mpr t).le)

theorem follows (h : Realized C j P D) (lo : BaseFit C j D b)
    {ms : List ℕ} (run : walk rawStep P ms = some Q) :
    Realized C j Q (path W P D ms) ∧
      (∀ i ≤ 2, (interpret C j (path W P D ms)).1 i = (interpret C j D).1 i) ∧
      ((∀ m ∈ ms, b (m+2) ≤ (interpret C j D).1 2) →
        top C j Q (path W P D ms) ≤ top C j P D) := by
  induction ms generalizing P D with
  | nil =>
    have : P=Q := Option.some.inj run
    subst Q
    exact ⟨h,fun _ _ => rfl,fun _ => le_rfl⟩
  | cons m ms ih =>
    rw [walk] at run
    obtain ⟨R,e,r⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨g,l,t⟩ := next_row s h lo e
    have low : BaseFit C j (newDeck W P D m) b :=
      fun i hi => (l i (by omega)).trans (lo i hi)
    obtain ⟨f,l',t'⟩ := ih g low r
    rw [path,e]
    refine ⟨f,fun i hi => (l' i hi).trans (l i hi),?_⟩
    intro u
    exact (t' (fun k hk => (u k (by simp [hk])).trans_eq (l 2 le_rfl).symm)).trans
      (effect_le t (fun _ => u m (by simp)))


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.path_append
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Ready.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.next_row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.effect_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.follows

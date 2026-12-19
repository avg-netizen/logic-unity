import LogicUnity.CrossRepo.RealizeLaverUniversal
import LogicUnity.CrossRepo.RealizeAbstractUniversality
import LogicUnity.CrossRepo.RealizeQiComparison

/-!
# A single pure test for equality of arbitrary compiler expressions

Dougherty–Jech, Lemma 2.11 and Proposition 2.12. Factor a code as a
composition of application words. Read off the composition again from
the right branch of its application to the generator.
-/

namespace LogicUnity.CrossRepo.RealizeQiFactors
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppRibbonCopy
open RealizeQiSource RealizeAbstractTables RealizeLaverLists LaverDoughertyJech

def nest : List LTerm → LTerm → LTerm
  | [], t => t
  | a :: xs, t => .dot a (nest xs t)

def factors : Code → List LTerm
  | .gen => [.gen]
  | .app a b => (factors b).map (nest (factors a))
  | .comp a b => factors a ++ factors b

theorem nonempty (w : Code) : factors w ≠ [] := by
  induction w with
  | gen => simp [factors]
  | app _ _ _ ib => simp [factors,ib]
  | comp _ _ ia _ => simp [factors,ia]

def probe (w : Code) := nest (factors w) .gen

def spine : LTerm → List LTerm
  | .gen => []
  | .dot a b => a :: spine b

theorem spine_nest (xs : List LTerm) : spine (nest xs .gen) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [nest,spine,ih]

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

theorem term_nest (xs : List LTerm) (t : LTerm) :
    term E j (nest xs t) = push E (xs.map (term E j)) (term E j t) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [nest,term,ih]; rfl

theorem reassemble (w : Code) :
    eval (composition E) (single E j) w =
      wrap E ((factors w).map (term E j)) (by simp [nonempty w]) := by
  induction w with
  | gen => rfl
  | app x y ix iy =>
    rw [eval,ix,iy]
    apply equal E (xs:=applySeq E
      ⟨_,show (factors x).map (term E j) ≠ [] by simp [nonempty]⟩
      ⟨_,show (factors y).map (term E j) ≠ [] by simp [nonempty]⟩)
      (ys:=⟨_,show (factors (.app x y)).map (term E j) ≠ [] by simp [nonempty]⟩)
    simp only [applySeq,prod,factors,List.map_map]
    exact List.map_congr_left fun t _ => (term_nest E j _ t).symm
  | comp x y ix iy =>
    rw [eval,ix,iy]
    exact equal E (xs:=concat E
      ⟨_,show (factors x).map (term E j) ≠ [] by simp [nonempty]⟩
      ⟨_,show (factors y).map (term E j) ≠ [] by simp [nonempty]⟩)
      (ys:=⟨_,show (factors (.comp x y)).map (term E j) ≠ [] by simp [nonempty]⟩)
      List.map_append.symm

theorem step_spine {a b : LTerm} (e : LDStep a b) :
    Eqv E ((spine a).map (term E j)) ((spine b).map (term E j)) := by
  induction e with
  | dist a b c => exact .swap _ _ _
  | left b e _ =>
    simp only [spine,List.map_cons,rewrite_step E j e]
    exact .refl _
  | right a _ ih => exact .cons _ ih

theorem eq_spine {a b : LTerm} (e : LDEq a b) :
    Eqv E ((spine a).map (term E j)) ((spine b).map (term E j)) := by
  induction e with
  | rel _ _ r => exact step_spine E j r
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ia ib => exact ia.trans ib

theorem test_sound {a b : Code} (e : LDEq (probe a) (probe b)) :
    eval (composition E) (single E j) a = eval (composition E) (single E j) b := by
  have l := eq_spine E j e
  rw [probe,probe,spine_nest,spine_nest] at l
  rw [reassemble,reassemble]
  exact @Quotient.sound _ (link E)
    ⟨_,show (factors a).map (term E j) ≠ [] by simp [nonempty]⟩
    ⟨_,show (factors b).map (term E j) ≠ [] by simp [nonempty]⟩ l

theorem test_apply (w : Code) :
    dot E (eval (composition E) (single E j) w) (single E j) =
      single E (term E j (probe w)) := by
  rw [reassemble,probe,term_nest]
  rfl

variable {E} {C : ComposeLaws E} (L : Laver E C)

theorem project (w : Code) :
    extend L (id : E.A → E.A) (fun _ _ => rfl) (eval (composition E) (single E j) w) =
      eval C j w := by
  induction w with
  | gen => exact extend_single L id _ j
  | app x y ix iy =>
    rw [eval,eval]
    exact (extend_dot L id (fun _ _ => rfl) _ _).trans (congrArg₂ E.app ix iy)
  | comp x y ix iy =>
    rw [eval,eval]
    exact (extend_comp L id (fun _ _ => rfl) _ _).trans (congrArg₂ C.comp ix iy)

include L in
theorem application (w : Code) : E.app (eval C j w) j = term E j (probe w) := by
  have e := congrArg (extend L (id : E.A → E.A) (fun _ _ => rfl)) (test_apply E j w)
  rw [extend_dot,project,extend_single,extend_single] at e
  exact e

include L in
theorem sound {a b : Code} (e : LDEq (probe a) (probe b)) : eval C j a = eval C j b := by
  rw [← project j L,← project j L,test_sound E j e]

variable (H : Leveled)

include H L in
theorem complete (a b : Code) :
    eval C j a = eval C j b ↔ LDEq (probe a) (probe b) := by
  refine ⟨fun e => (free E j H _ _).mp ?_,sound j L⟩
  rw [← application j L,← application j L,e]

end LogicUnity.CrossRepo.RealizeQiFactors

#print axioms LogicUnity.CrossRepo.RealizeQiFactors.reassemble
#print axioms LogicUnity.CrossRepo.RealizeQiFactors.sound
#print axioms LogicUnity.CrossRepo.RealizeQiFactors.application
#print axioms LogicUnity.CrossRepo.RealizeQiFactors.complete

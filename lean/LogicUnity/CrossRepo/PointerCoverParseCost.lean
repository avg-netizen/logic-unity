import LogicUnity.CrossRepo.PointerCoverParseCompare

/-!
# The grade locates the first attainable change-of-base depth
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
variable {s v : Events} {e : Event} {kids : Fin d → Mixed} {xs : List ℕ}
variable {B D : Pat} {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
open Script
variable {a b c : Four}

theorem grade_mono (g : Jumps T F) (u : p.rank F ≤ q.rank F) : p.grade ≤ q.grade :=
  le_of_not_gt fun h => (separated g q p h).not_ge u

theorem grade_eq (h : p.cmp q = .eq) : p.grade = q.grade := by
  have v := (cmp_eq_iff epsilon_jump p q).mp h
  exact le_antisymm (grade_mono epsilon_jump v.le) (grade_mono epsilon_jump v.ge)

theorem first_bound (g : Jumps T F) (p : Mixed) (n : ℕ) :
    p.rank F < ceilingAt (stage F n) ↔ p.grade ≤ n+1 :=
  ⟨fun h => le_of_not_gt fun v => h.not_ge (above g p v).le,Four.upper g p.shape⟩

theorem cost_lower (p : Mixed) : p.grade-1 ≤ p.depth := by
  have v := (first_bound epsilon_jump p p.depth).mp (bound epsilon_jump p le_rfl)
  omega

def Efficient (t : Four) := t.depth ≤ t.grade - 1

theorem joint (i : Fin 4) (u : i ≠ 3) (v : Efficient a) (w : Efficient b)
    (l : Efficient c) : Efficient (.branch i a b c) := by
  unfold Efficient at *
  simp only [Four.depth,Four.grade,if_neg u]
  omega

theorem expand_efficient {m : ℕ → Leaf Four}
    (u : Efficient a) (v : ∀ i, Efficient (m i).2) (s : Script) :
    Efficient (Four.plug (expand a m s)) := by
  induction s generalizing m with
  | nil => exact le_rfl
  | say i =>
    rw [expand]
    have p := v i
    generalize m i = w at *
    obtain ⟨j,y⟩ := w
    rw [Four.plug]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    exact p
  | seq s t p q => exact joint 0 (by decide) (p v) (q v) (c := .atom 0) le_rfl
  | loop s t p q =>
    rw [expand]
    split
    · exact joint 1 (by decide) (p v) (q (m:=fun _ => (1,a)) (fun _ => u))
        (c := .atom 0) le_rfl
    exact le_rfl

theorem weighted_efficient {η : ℕ → Four} (v : ∀ i, Efficient (η i)) (d : ℕ) (w : Word) :
    Efficient (Four.plug (weighted d η w)) := by
  apply expand_efficient (v 0)
  intro i
  rw [symbols]
  split <;> exact v _

theorem move_efficient (a : Efficient p.shape) (b : Efficient q.shape)
    (c : ∀ i, Efficient (kids i).shape) (w : Word) :
    Efficient (Mixed.shape (.move p q d kids w)) := by
  apply joint 2 (by decide) a b
  apply weighted_efficient
  intro i
  rw [fill]
  split
  · exact c _
  exact le_rfl

theorem raise_efficient (u : p.grade ≠ 0) (h : Efficient p.shape) :
    Efficient (Mixed.shape (.raise p)) := by
  unfold Efficient at *
  unfold Mixed.grade at u
  simp only [Mixed.shape,Four.grade,Four.depth,if_neg u,if_true,if_neg (by decide : (3:Fin 4) ≠ 2)]
  omega

#print axioms grade_eq
#print axioms first_bound
#print axioms cost_lower
#print axioms move_efficient
#print axioms raise_efficient

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

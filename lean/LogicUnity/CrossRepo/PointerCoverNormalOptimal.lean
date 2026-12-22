import LogicUnity.CrossRepo.PointerCoverNormalImage
import LogicUnity.CrossRepo.PointerCoverParseMinimum

/-!
# Canonical printing attains the minimum depth on the entire syntax tree
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}

open Parse (Efficient Bounded)

def Optimal (p : Mixed) :=
  Efficient p.shape ∧ ∀ n, p.depth ≤ n → Bounded n p

theorem optimal_seed : Optimal .seed := ⟨le_rfl,fun _ _ => True.intro⟩

theorem optimal_raises (h : Optimal p) (l : p.grade ≠ 0) (n : ℕ) :
    Optimal (raises p n) ∧ (raises p n).grade ≠ 0 := by
  induction n with
  | zero => exact ⟨h,l⟩
  | succ n a =>
    rw [raises]
    refine ⟨⟨Parse.raise_efficient a.2 a.1.1,?_⟩,?_⟩
    · intro j w
      rw [Parse.cap_raise] at w
      exact ⟨by omega,a.1.2 _ (by omega)⟩
    have b := a.2
    unfold Mixed.grade at b ⊢
    simp [Mixed.shape,Four.grade,b]

theorem digits_used (l : i + s.length ≤ d) (r : i ≤ j) (u : j < i + s.length) :
    j ∈ digits d i s := by
  induction s generalizing i with
  | nil => simp at u; omega
  | cons hd s a =>
    obtain ⟨z,f⟩ := hd
    rw [List.length_cons] at l u
    rw [digits,plus,List.mem_append]
    rcases r.eq_or_lt with e|e
    · left; subst j; exact List.mem_cons_self
    right
    exact List.mem_map.mpr ⟨j,a (i := i+1) (by omega) (by omega) (by omega),
      by unfold sh; split <;> omega⟩

theorem optimal_move {k : Fin s.length → Mixed} (u : Optimal p) (v : Optimal q)
    (l : ∀ i, Optimal (k i)) :
    Optimal (.move p q s.length k (digits s.length 0 s)) := by
  refine ⟨Parse.move_efficient u.1 v.1 (fun i => (l i).1) _,?_⟩
  intro n h
  obtain ⟨f,g,t⟩ := (Parse.cap_move ..).mp h
  exact ⟨u.2 _ f,v.2 _ g,fun i => (l i).2 _ (t i
    (digits_used (by simp) (by omega) (by simp)))⟩

theorem optimal_pair (n : ℕ) :
    (∀ i u, Expr.wt u < n → Optimal (realize i u)) ∧
    (∀ i s, cnfWt s < n → ∀ k, Optimal (realizeKid i s k)) := by
  induction n with
  | zero => exact ⟨fun _ _ l => (Nat.not_lt_zero _ l).elim,fun _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro i u l
      cases u with
      | seed => exact optimal_seed
      | move j a b s =>
        rw [Expr.wt] at l
        have v := optimal_move (s := s) (k := fun k => realizeKid j s k.val)
          (p j a (by omega)) (p j b (by omega)) (fun k => q j s (by omega) k)
        exact (optimal_raises v (by simp [Mixed.grade,Mixed.shape,Four.grade]) (j-i)).1
    intro i s l k
    cases s with
    | nil => exact optimal_seed
    | cons hd s =>
      obtain ⟨z,f⟩ := hd
      cases k with
      | zero =>
        cases z with
        | none => exact optimal_seed
        | some u => rw [cnfWt] at l;exact p i u (by omega)
      | succ k =>
        cases z <;> rw [cnfWt] at l <;> exact q i s (by omega) k

theorem canonical_optimal (p : Mixed) : Optimal (canonical p) :=
  (optimal_pair ((form p).wt+1)).1 0 _ (Nat.lt_succ_self _)

theorem canonical_depth (l : p.legal) : (canonical p).depth = p.grade - 1 := by
  rw [← Parse.grade_eq (form_cmp.mp (canonical_form l))]
  exact le_antisymm (canonical_optimal p).1 (Parse.cost_lower _)

theorem canonical_minimum (h : Jumps T F) (l : p.legal) (v : p.rank F ≤ q.rank F) :
    Bounded q.depth (canonical p) := by
  apply (canonical_optimal p).2
  rw [canonical_depth l]
  exact (Nat.sub_le_sub_right (Parse.grade_mono h v) 1).trans (Parse.cost_lower q)

#print axioms digits_used
#print axioms canonical_optimal
#print axioms canonical_depth
#print axioms canonical_minimum

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

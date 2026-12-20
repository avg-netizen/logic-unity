import LogicUnity.CrossRepo.HeightWilkenTraceScale
import LogicUnity.CrossRepo.HeightWilkenTraceDescriptorBound

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal
open HeightWilkenPattern (O)
open scoped Ordinal

variable {a b c d x y : O}

open ConeBuchholzNCardinal hiding O
open O6Gain2 (E ep big plus)
variable {N i j k : ℕ}

/-!
# Bounding a word constructor by one additional countable interval

Fix the preceding upper-rank argument and vary the countable
summand. Below the previous ceiling these arguments are visible to
each later call, so the collapse enumerates a strictly increasing
family of epsilon numbers. All fit below the next ceiling.
-/

theorem epsilon_enum {f : O → O} (e : ∀ x, ω ^ f x = f x)
    (m : ∀ x y, x < y → y < b → f x < f y) (l : a < b) : ε_ a ≤ f a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    obtain ⟨y,hy⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr (e a)
    rw [← epsilon_eq_deriv] at hy
    refine ((veblen_right_strictMono 1).monotone ?_).trans_eq hy
    exact le_of_not_gt fun p => (ih _ p (p.trans l)).not_gt ((m _ _ p l).trans_eq hy.symm)

theorem ceiling_index_mono (N : ℕ) (h : i ≤ j) (k : ℕ) : ceiling N i k ≤ ceiling N j k :=
  (strictMono_nat_of_lt_succ (f := fun n => ceiling N n k)
    (fun n => ceiling_step N n k)).monotone h

theorem epsilon_ceiling (hn : 0 < N) (l : a < ceiling N i 0) :
    ε_ a < ceiling N (i+1) 0 := by
  let f := fun x => psiN (N+1) 0 (ceiling N i 1 + x)
  have m (x y : O) (xy : x < y) (hy : y < ceiling N i 0) : f x < f y :=
    psiN_lt_of_hull ((add_lt_add_iff_left _).mpr xy)
      (.add (ceiling_visible N i le_rfl _) (.old ((xy.trans hy).trans_le
        (ceiling_le_psi N i 0 le_self_add))))
  apply lt_of_le_of_lt (epsilon_enum (f := f) (fun _ => psiN_E ..) m l)
  rw [ceiling_eq (Nat.zero_le N) (i+1)]
  apply psiN_lt_of_hull
  · exact plus (ceiling_E hn _) (ceiling_step N i 1)
      ((l.trans (ceiling_step ..)).trans_le (ceiling_mono _ (Nat.zero_le 1) hn))
  · refine .add (ceiling_visible N i le_rfl _) (.old ?_)
    rw [← ceiling_eq (Nat.zero_le N)]
    exact l.trans (ceiling_step ..)

theorem word_ceiling (hn : 0 < N) (l : a < ceiling N i 0) :
    wordSize a < ceiling N (i+1) 0 :=
  epsilon_ceiling hn (plus (ceiling_E (Nat.zero_le N) _) l (big (ceiling_E (Nat.zero_le N) _)))

theorem product_ceiling (l : a < ceiling N i 0) (m : b < ceiling N i 0) :
    productSize a b < ceiling N i 0 :=
  product_below_eps (ceiling_E (Nat.zero_le N) _) l m

theorem rank_ceiling (hn : 0 < N) (l : a < ceiling N i 0) (k : ℕ) :
    rankSize a k < ceiling N (i+k) 0 := by
  induction k with
  | zero => exact big (ceiling_E (Nat.zero_le N) _)
  | succ k ih =>
    have h := l.trans_le (ceiling_index_mono N (Nat.le_add_right i k) 0)
    exact product_ceiling (ih.trans (ceiling_step ..)) (word_ceiling hn (product_ceiling h ih))

theorem tuple_ceiling (l : a < ceiling N i 0) (k : ℕ) :
    tupleSize a k < ceiling N i 0 := by
  induction k with
  | zero => exact big (ceiling_E (Nat.zero_le N) _)
  | succ k ih => exact product_ceiling l ih

theorem tail_ceiling (hn : 0 < N) (l : a < ceiling N i 0) (k : ℕ) :
    tailSize k a < ceiling N (i+k) 0 :=
  product_ceiling (l.trans_le (ceiling_index_mono N (Nat.le_add_right i k) 0)) (rank_ceiling hn l k)

theorem diagram_ceiling (hn : 0 < N) (l : a < ceiling N i 0) (k : ℕ) :
    diagramSize k a < ceiling N (i+k+k) 0 := by
  have z := tuple_ceiling l (k+1)
  have h := z.trans_le (ceiling_index_mono N (Nat.le_add_right i k) 0)
  exact tail_ceiling hn (product_ceiling h (tail_ceiling hn z k)) k

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.epsilon_enum
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.epsilon_ceiling
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.diagram_ceiling


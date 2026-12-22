import LogicUnity.CrossRepo.PointerCoverParseOccurs

/-!
# Depth of the expanded expression counts exactly the used children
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

def demand (z : Leaf Four) := (Four.plug (.atom z)).depth

theorem cap_pair (i : Fin 2) (x y : Term (Leaf Four)) :
    (Four.plug (.pair i x y)).depth ≤ n ↔
      (Four.plug x).depth ≤ n ∧ (Four.plug y).depth ≤ n := by
  have l : i.castSucc.castSucc ≠ 3 := by fin_cases i <;> decide
  simp [Four.plug,Four.depth,l]

theorem cap_expand (s : Script) (m : ℕ → Leaf Four) :
    (Four.plug (expand a m s)).depth ≤ n ↔
      ∀ i, occurs i s → demand (m i) ≤ n := by
  induction s generalizing m with
  | nil => exact iff_of_true (Nat.zero_le n) (fun _ h => h.elim)
  | say i =>
    rw [expand]
    simp only [occurs,demand]
    exact ⟨fun h j e => e ▸ h,fun h => h i rfl⟩
  | seq s t p q =>
    rw [expand,cap_pair,p,q]
    exact ⟨fun ⟨l,r⟩ i v => Or.elim v (l i) (r i),
      fun h => ⟨fun i b => h i (.inl b),fun i b => h i (.inr b)⟩⟩
  | loop s t p q =>
    rw [expand]
    split
    · rw [cap_pair,p,q]
      exact ⟨And.left,fun h => ⟨h,fun _ _ => Nat.zero_le n⟩⟩
    rename_i v
    exact iff_of_true (Nat.zero_le n) (fun _ h => (v (occurs_live (t := s) h)).elim)

theorem cap_word (d : ℕ) (η : ℕ → Four) (w : Word) :
    (Four.plug (weighted d η w)).depth ≤ n ↔
      ∀ i, i < d → i ∈ w → (η i).depth ≤ n := by
  rw [weighted,cap_expand]
  constructor
  · intro h i l m
    have u := h i ((occurs_read l w).mpr m)
    rw [symbols,if_pos l] at u
    exact u
  intro h i v
  rw [symbols]
  split
  · rename_i l
    exact h i l ((occurs_read l w).mp v)
  exact Nat.zero_le _

theorem cap_move (p q : Mixed) (kids : Fin d → Mixed) (w : Word) :
    Mixed.depth (.move p q d kids w) ≤ n ↔
    p.depth ≤ n ∧ q.depth ≤ n ∧ ∀ i, i.val ∈ w → (kids i).depth ≤ n := by
  simp only [Mixed.depth,Mixed.shape,Four.depth,if_neg (by decide : (2:Fin 4) ≠ 3),
    max_le_iff,cap_word,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i a
    simpa only [fill,dif_pos i.isLt] using h i i.isLt a
  intro h i l v
  rw [fill,dif_pos l]
  exact h ⟨i,l⟩ v

theorem cap_raise (p : Mixed) : Mixed.depth (.raise p) = p.depth + 1 := by
  simp [Mixed.depth,Mixed.shape,Four.depth]

#print axioms cap_expand
#print axioms cap_word
#print axioms cap_move
#print axioms cap_raise

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

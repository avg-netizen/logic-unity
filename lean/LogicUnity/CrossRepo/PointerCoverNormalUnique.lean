import LogicUnity.CrossRepo.PointerCoverNormalDigits

/-!
# Proper sorted expressions are canonical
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

mutual
  def Clean (F : K → K) : Expr → Prop
    | .seed => True
    | .move i a b s =>
      Proper F i a b s ∧ Clean F a ∧ Clean F b ∧ CleanSum F s ∧ cnfSorted F s

  def CleanSum (F : K → K) : Cnf → Prop
    | [] => True
    | (none,_)::t => CleanSum F t
    | (some e,_)::t => Clean F e ∧ CleanSum F t
end

theorem seed_lt (h : Jumps T F) (i : ℕ) (a b : Expr) (s : Cnf) :
    Expr.seed.val F < headVal F i a b s :=
  (a.val_ge_coreBound h).trans_lt (head_data h i a b s).1

theorem unique_pair (h : Jumps T F) (k : ℕ) :
    (∀ u v : Expr, u.wt < k → Clean F u → Clean F v → u.val F = v.val F → u = v) ∧
    (∀ s t : Cnf, cnfWt s < k → CleanSum F s → CleanSum F t →
      cnfSorted F s → cnfSorted F t → cnfVal F s = cnfVal F t → s = t) := by
  induction k with
  | zero => exact ⟨fun _ _ l => (Nat.not_lt_zero _ l).elim,fun _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro u v l a b e
      cases u <;> cases v
      · rfl
      · exact ((seed_lt h ..).ne e).elim
      · exact ((seed_lt h ..).ne e.symm).elim
      rename_i i x y s j x' y' t
      obtain ⟨r,sx,sy,sc,ss⟩ := a
      obtain ⟨w,tx,ty,tc,ts⟩ := b
      obtain ⟨ij,u,v,f⟩ := head_unique h r w e
      rw [Expr.wt] at l
      rw [ij,p _ _ (by omega) sx tx u,p _ _ (by omega) sy ty v,q _ _ (by omega) sc tc ss ts f]
    intro s t l a b m n e
    cases s with
    | nil => exact (nil_zero e.symm).symm
    | cons hd s =>
      cases t with
      | nil => exact nil_zero e
      | cons hd' t =>
        obtain ⟨z,u⟩ := hd
        obtain ⟨z',v⟩ := hd'
        obtain ⟨r,d⟩ := digit_inj m n e
        have M := cnfSorted_tail m
        have N := cnfSorted_tail n
        cases z <;> cases z'
        · rw [cnfWt] at l
          have f : u = v := note_inj r
          rw [f,q s t (by omega) a b M N d]
        · exact ((small_lt h ..).ne r).elim
        · exact ((small_lt h ..).ne r.symm).elim
        rw [cnfWt] at l
        obtain ⟨x,y⟩ := some_inj h r
        obtain ⟨a₁,a₂⟩ := a
        obtain ⟨b₁,b₂⟩ := b
        rw [p _ _ (by omega) a₁ b₁ x,y,q s t (by omega) a₂ b₂ M N d]

theorem unique (h : Jumps T F) (a : Clean F u) (b : Clean F v) (l : u.val F = v.val F) :
    u = v := (unique_pair h (u.wt+1)).1 _ _ (Nat.lt_succ_self _) a b l

#print axioms seed_lt
#print axioms unique_pair
#print axioms unique

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

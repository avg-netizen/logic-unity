import LogicUnity.CrossRepo.PointerCoverNormalAmounts

/-!
# Printing a legal Mixed source from the expression alone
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

def raises (p : Mixed) : ℕ → Mixed
  | 0 => p
  | n+1 => .raise (raises p n)

theorem raises_legal (v : p.legal) (n : ℕ) : (raises p n).legal := by
  induction n with
  | zero => exact v
  | succ n a => exact a

theorem raises_rank (p : Mixed) (F : K → K) (i n : ℕ) :
    (raises p n).rank (stage F i) = p.rank (stage F (i+n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n a =>
    rw [raises,rank_raise,← stage_succ,a,show i+1+n=i+(n+1) by omega]

mutual
  def realize (i : ℕ) : Expr → Mixed
    | .seed => .seed
    | .move j a b s =>
      raises (.move (realize j a) (realize j b) s.length
        (fun k => realizeKid j s k.val) (digits s.length 0 s)) (j-i)

  def realizeKid (i : ℕ) : Cnf → ℕ → Mixed
    | [], _ => .seed
    | (none,_)::_, 0 => .seed
    | (some u,_)::_, 0 => realize i u
    | _::t, k+1 => realizeKid i t k
end

theorem realize_pair (h : Jumps T F) (n : ℕ) :
    (∀ i u, Expr.wt u < n → Printable i u →
      (realize i u).legal ∧ (realize i u).rank (stage F i) = u.val F) ∧
    (∀ i s, cnfWt s < n → PrintableSum i s → ∀ k (l : k < s.length),
      (realizeKid i s k).legal ∧ At F s[k] ((realizeKid i s k).rank (stage F i))) := by
  induction n with
  | zero => exact ⟨fun _ _ l => (Nat.not_lt_zero _ l).elim,fun _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro i u l d
      cases u with
      | seed => exact ⟨trivial,rfl⟩
      | move j a b s =>
        rw [Expr.wt] at l
        obtain ⟨r,x,y,z⟩ := d
        obtain ⟨m,A⟩ := p j a (by omega) x
        obtain ⟨f,B⟩ := p j b (by omega) y
        have K := q j s (by omega) z
        rw [realize,raises_rank,Nat.add_sub_of_le r]
        constructor
        · apply raises_legal
          exact ⟨m,f,fun k => (K k k.isLt).1,scoped_iff.mp (digits_scope (by simp))⟩
        rw [move_rank h f (k := fun k : Fin s.length => realizeKid j s k)
          (fun k => K k k.isLt),A,B,Expr.val]
    intro i s l d k v
    cases s with
    | nil => contradiction
    | cons hd s =>
      obtain ⟨z,f⟩ := hd
      cases z with
      | none => contradiction
      | some u =>
        rw [cnfWt] at l
        cases k with
        | zero => exact p i u (by omega) d.1
        | succ k => exact q i s (by omega) d.2 k (by simpa using v)

theorem realize_spec (h : Jumps T F) (v : Printable i u) :
    (realize i u).legal ∧ (realize i u).rank (stage F i) = u.val F :=
  (realize_pair h (u.wt+1)).1 _ _ (Nat.lt_succ_self _) v

#print axioms raises_rank
#print axioms realize_pair
#print axioms realize_spec

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

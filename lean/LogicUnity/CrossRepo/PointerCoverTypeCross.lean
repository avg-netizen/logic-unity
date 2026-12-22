import LogicUnity.CrossRepo.PointerCoverTypeScale

/-!
# A sum against a single move before and after compression
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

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
open TransfiniteVeblenCodeSem (Sec mem_range_sec)
variable {t' δ α β γ : K}
variable {A B C D H : QiCode}
variable {xs ys : List QiCode}
open TransfiniteVeblenCodeSem (sec_normal sec_pos diag_normal range_sec_base)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
variable {X Y Z x' y' z z' : K}
variable {f' : NONote}
noncomputable section

def Ready (i : ℕ) (a : Expr) := Printable i a ∧ Clean E a

def GoodSum (i : ℕ) (s : Cnf) :=
  PrintableSum i s ∧ CleanSum E s ∧ cnfSorted E s

def Preserves (n : ℕ) := ∀ i, ∀ u v : Expr, u.wt + v.wt < n →
  Ready i u → Ready i v → (u.val E < v.val E ↔ small i u < small i v)

theorem GoodSum.left (l : GoodSum i ((some u,f)::s)) : Ready i u := ⟨l.1.1,l.2.1.1⟩

theorem GoodSum.right (l : GoodSum i ((some u,f)::s)) : GoodSum i s :=
  ⟨l.1.2,l.2.1.2,cnfSorted_tail l.2.2⟩

theorem Eps.cons (e : Eps x) (h : Eps y) (z : K) (f : NONote) :
    (ω:K)^(x+f.repr) + z < y ↔ x < y ∧ z < y := by
  constructor
  · intro a
    have k : x ≤ (ω:K)^(x+f.repr) := e.symm.trans_le (root_normal.monotone le_self_add)
    exact ⟨(k.trans le_self_add).trans_lt a,le_add_self.trans_lt a⟩
  rintro ⟨u,v⟩
  exact h.add (h.pow (h.add u (h.small f))) v

theorem val_eps (a : Expr) : Eps (a.val E) := a.val_eps epsilon_jump

/-- A relabelling of the children by epsilon numbers,
with the corresponding relabelling of the exponents of a sum. -/
structure Score where
  mark : Expr → K
  addUp : Cnf → K
  mark_eps : ∀ a, Eps (mark a)
  nil : addUp [] = 0
  cons : ∀ a f s, addUp ((some a,f)::s) = (ω:K)^(mark a + f.repr) + addUp s

def Score.preserves (R : Score) (i n : ℕ) := ∀ u v : Expr, u.wt + v.wt < n →
  Ready i u → Ready i v → (u.val E < v.val E ↔ R.mark u < R.mark v)

def scaleScore (i : ℕ) : Score :=
  ⟨small i,total i,small_eps i,by rw [total],fun _ _ _ => by rw [total]⟩

theorem scaleScore_ok (h : Preserves n) (i : ℕ) : (scaleScore i).preserves i n := h i

namespace Score

variable {R : Score}

theorem sum_expr (h : R.preserves i n) (l : GoodSum i s) (r : Ready i v)
    (b : cnfWt s + v.wt < n) :
    cnfVal E s < v.val E ↔ R.addUp s < R.mark v := by
  induction s with
  | nil =>
    rw [R.nil]
    exact iff_of_true (zero_lt_one.trans (val_eps v).high)
      (zero_lt_one.trans (R.mark_eps v).high)
  | cons hd s ih =>
    obtain ⟨p,f⟩ := hd
    cases p with
    | none => exact l.1.elim
    | some u =>
      rw [cnfWt] at b
      rw [cnfVal,R.cons,(val_eps u).cons (val_eps v),
        (R.mark_eps u).cons (R.mark_eps v),h u v (by omega) l.left r,
        ih l.right (by omega)]

theorem exp_transfer (h : R.preserves i n) (l : Ready i u) (r : Ready i v)
    (b : u.wt + v.wt < n) (e : u.val E + f.repr < v.val E + g.repr) :
    R.mark u + f.repr < R.mark v + g.repr := by
  rcases lt_trichotomy (u.val E) (v.val E) with d|d|d
  · exact ((R.mark_eps v).add ((h u v b l r).mp d)
      ((R.mark_eps v).small f)).trans_le le_self_add
  · have t := unique epsilon_jump l.2 r.2 d
    subst v
    exact (isNormal_add_right _).strictMono ((isNormal_add_right _).strictMono.lt_iff_lt.mp e)
  exact (lt_asymm e (((val_eps u).add d ((val_eps u).small g)).trans_le le_self_add)).elim

theorem sum_power (h : R.preserves i n) (l : GoodSum i s) (r : Ready i v)
    (b : cnfWt s + v.wt < n) (e : cnfVal E s < (ω:K)^(v.val E + g.repr)) :
    R.addUp s < (ω:K)^(R.mark v + g.repr) := by
  induction s with
  | nil => rw [R.nil]; exact opow_pos _ omega0_pos
  | cons hd s ih =>
    obtain ⟨p,f⟩ := hd
    cases p with
    | none => exact l.1.elim
    | some u =>
      rw [cnfWt] at b
      rw [cnfVal] at e
      have m := root_normal.strictMono.lt_iff_lt.mp (le_self_add.trans_lt e)
      rw [R.cons]
      exact isPrincipal_add_omega0_opow _
        (root_normal.strictMono (exp_transfer h l.left r (by omega) m))
        (ih l.right (by omega) (le_add_self.trans_lt e))

end Score

theorem sum_expr (h : Preserves n) (l : GoodSum i s) (r : Ready i v)
    (b : cnfWt s + v.wt < n) :
    cnfVal E s < v.val E ↔ total i s < small i v :=
  Score.sum_expr (scaleScore_ok h i) l r b

theorem exp_transfer (h : Preserves n) (l : Ready i u) (r : Ready i v)
    (b : u.wt + v.wt < n) (e : u.val E + f.repr < v.val E + g.repr) :
    small i u + f.repr < small i v + g.repr :=
  Score.exp_transfer (scaleScore_ok h i) l r b e

theorem sum_power (h : Preserves n) (l : GoodSum i s) (r : Ready i v)
    (b : cnfWt s + v.wt < n) (e : cnfVal E s < (ω:K)^(v.val E + g.repr)) :
    total i s < (ω:K)^(small i v + g.repr) :=
  Score.sum_power (scaleScore_ok h i) l r b e

#print axioms sum_expr
#print axioms exp_transfer
#print axioms sum_power

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

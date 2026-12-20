import LogicUnity.CrossRepo.BOPathSuccessorPadding

/-!
# Primitive recursive comparison on all natural numbers

A common selector is used for both arguments. Its cutoff may be
zero for every nonzero limit rank.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open Primrec
open Notation (pathOf number path_number number_path)

variable {d : ℕ}

def less (P : Pat) (i j : ℕ) :=
  if i=0 then decide (0<j) else if j=0 then false else earlierAt P (i-1) (j-1)

def before (P : Pat) (d i j : ℕ) :=
  less P (select P d i) (select P d j) ||
    (decide (select P d i=select P d j) && decide (i<j))

def rel (P : Pat) (d i j : ℕ) := before P d i j=true

instance (P : Pat) (d : ℕ) : DecidableRel (rel P d) :=
  fun i j=>inferInstanceAs (Decidable (before P d i j=true))

theorem Ready.less_iff (h : Ready P) :
    less P (select P d i) (select P d j)=true ↔ h.value d i<h.value d j := by
  cases p : select P d i <;> cases q : select P d j
  · simp [less,h.at_zero p,h.at_zero q]
  · exact iff_of_true (by simp [less]) ((h.at_zero p).trans_lt (h.at_positive q))
  · exact iff_of_false (by simp [less])
      ((h.at_zero q).le.trans (h.at_positive p).le).not_gt
  rw [h.at_code p,h.at_code q,(isNormal_add_right _).strictMono.lt_iff_lt]
  simpa [less] using h.lt (h.rep ⟨_,(select_spec p).1⟩).1 (h.rep ⟨_,(select_spec q).1⟩).1

theorem Ready.breaks (h : Ready P) (d : ℕ) : Breaks (rel P d) (h.value d) := by
  intro i j
  rw [rel,before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    h.less_iff,h.key_eq]

variable {X : Type} [Primcodable X] {p : X → Pat} {u v w : X → ℕ}

theorem less_pr (s : Primrec p) (t : Primrec u) (b : Primrec v) :
    Primrec fun x=>less (p x) (u x) (v x) :=
  Primrec.ite (Primrec.eq.comp t (const 0)) (nat_lt.decide.comp (const 0) b)
    (Primrec.ite (Primrec.eq.comp b (const 0)) (const false)
      (earlier_pr s (nat_sub.comp t (const 1)) (nat_sub.comp b (const 1))))

theorem before_pr (s : Primrec p) (t : Primrec u) (b : Primrec v) (c : Primrec w) :
    Primrec fun x=>before (p x) (u x) (v x) (w x) :=
  Primrec.or.comp (less_pr s (select_pr s t b) (select_pr s t c))
    (Primrec.and.comp (Primrec.eq.comp (select_pr s t b) (select_pr s t c)).decide
      (nat_lt.decide.comp b c))

theorem rel_pr (P : Pat) (d : ℕ) : PrimrecRel (rel P d) :=
  Primrec.eq.comp (before_pr (const P) (const d) fst snd) (const true)

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.less_iff
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.breaks
#print axioms LogicUnity.CrossRepo.BOPath.Successor.less_pr
#print axioms LogicUnity.CrossRepo.BOPath.Successor.before_pr
#print axioms LogicUnity.CrossRepo.BOPath.Successor.rel_pr

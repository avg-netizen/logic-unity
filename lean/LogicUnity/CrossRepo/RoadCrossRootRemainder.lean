import LogicUnity.CrossRepo.RoadCrossRootOpen

/-!
# Subtracting a feedback step from a list of principal terms
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

inductive Amount (E : Pat) : List Pat → O → Prop
  | nil : Amount E [] 0
  | cons {X : Pat} {x : O} {xs : List Pat} {y : O} : Here E X x → Amount E xs y → x+y<x*ω → Amount E (X::xs) (x+y)

def collectDigits : List Pat → Digits
  | [] => []
  | X::xs => countIn X (collectDigits xs)

theorem collect_pos (xs : List Pat) : NonemptyDigits (collectDigits xs) := by
  induction xs with
  | nil => simp [NonemptyDigits,collectDigits]
  | cons X xs ih => exact nonempty_count X ih

theorem Amount.fits (d : Amount E xs x) (h : Block E z) (p : Here E U a) (l : x<a) :
    Fits U (collectDigits xs) x := by
  induction d with
  | nil => exact .nil _
  | @cons X x xs y v r w ih =>
    exact (ih (le_add_self.trans_lt l)).count (collect_pos _) p.block v.block
      (v.below h p (le_self_add.trans_lt l)) (le_add_self.trans_lt w)

def debit (U : Pat) : List Pat → Trial (Option (List Pat))
  | [] => ret none
  | X::xs => if U=X then ret (some xs) else
    (lessTrial X U).thenDo fun done=>ret (if done then none else some (X::xs))

theorem block_omega (p : Block X x) (q : Block U a) (l : x<a) : x*ω ≤ a := by
  obtain ⟨ξ,rfl⟩ := (RankLinked.ofBlock p).power
  obtain ⟨η,rfl⟩ := (RankLinked.ofBlock q).power
  have t := (isNormal_opow one_lt_omega0).strictMono
  rw [←opow_add_one]
  exact t.monotone (Order.succ_le_iff.mpr (t.lt_iff_lt.mp l))

theorem Amount.debit_stop (d : Amount E xs x) (h : Block E z) (p : Here E U a) (l : x<a) :
    Hits (debit U xs) none := by
  cases d with
  | nil => exact ret_hits _
  | @cons X x xs y v r w =>
    have b : x<a := le_self_add.trans_lt l
    have ne : U≠X := by rintro rfl; exact b.ne (hasRankRaw_unique v.block.rank p.block.rank)
    rw [debit,if_neg ne]
    exact (less_yes h v p b).next (ret_hits _)

theorem Amount.debit_step (d : Amount E xs x) (h : Block E z) (p : Here E U a) (l : a≤x) :
    ∃ ys y, Hits (debit U xs) (some ys) ∧ Amount E ys y ∧ a+y=x := by
  cases d with
  | nil => exact (p.block.positive.not_ge l).elim
  | @cons X x xs y v r w =>
    have b : a≤x := le_of_not_gt fun c=>l.not_gt (w.trans_le (block_omega v.block p.block c))
    rcases b.eq_or_lt with rfl|k
    · rw [debit,if_pos (p.same h v)]
      exact ⟨_,_,ret_hits _,r,rfl⟩
    have ne : U≠X := by rintro rfl; exact k.ne (hasRankRaw_unique p.block.rank v.block.rank)
    rw [debit,if_neg ne]
    refine ⟨_,_,(less_no h v p k.le).next (ret_hits _),.cons v r w,?_⟩
    obtain ⟨ξ,rfl⟩ := (RankLinked.ofBlock v.block).power
    rw [←add_assoc,add_omega0_opow k]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.collect_pos
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Amount.fits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.block_omega
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Amount.debit_stop
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Amount.debit_step

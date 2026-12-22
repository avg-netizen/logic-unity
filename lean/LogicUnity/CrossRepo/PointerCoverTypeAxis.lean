import LogicUnity.CrossRepo.PointerCoverTypeCut

/-!
# A ternary Veblen family for measuring the order type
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
noncomputable section

def root (x : K) := (ω:K)^x
def tier (x : K) := Sec 1 root x
def tri (x y : K) := Sec 0 (tier x) y
def gate := Sec 2 root 1
def target := Ordinal.deriv gate 0

theorem root_normal : Order.IsNormal root := isNormal_opow one_lt_omega0
theorem root_pos : 0 < root 0 := opow_pos _ omega0_pos
theorem tier_normal (x : K) : Order.IsNormal (tier x) := sec_normal _ root_normal root_pos _
theorem tier_pos (x : K) : 0 < tier x 0 := sec_pos _ root_normal root_pos _
theorem tri_normal (x y : K) : Order.IsNormal (tri x y) :=
  sec_normal _ (tier_normal x) (tier_pos x) _
theorem gate_normal : Order.IsNormal gate := sec_normal _ root_normal root_pos _

theorem tier_zero : tier 0 = root := sec_zero_coef ..
theorem tri_zero (x : K) : tri x 0 = tier x := sec_zero_coef ..
theorem tri_base : tri 0 0 = root := (tri_zero _).trans tier_zero

theorem ternary (x y : K) : tri x y = FiniteArityVeblen.V root [x,y] := by
  rw [FiniteArityVeblen.V_cons,FiniteArityVeblen.V_cons,FiniteArityVeblen.V_nil]
  change tri x y = FiniteArityVeblen.Sec 0 (FiniteArityVeblen.Sec 1 root x) y
  rw [fin_sec_eq 1 root_normal root_pos,Nat.cast_one]
  change tri x y = FiniteArityVeblen.Sec 0 (tier x) y
  rw [fin_sec_eq 0 (tier_normal x) (tier_pos x),
    Nat.cast_zero]
  rfl

theorem quaternary : gate = FiniteArityVeblen.V root [1,0,0] := by
  simp only [FiniteArityVeblen.V_cons,FiniteArityVeblen.V_nil,List.length_cons,List.length_nil]
  rw [fin_sec_eq 2 root_normal root_pos,Nat.cast_ofNat]
  change gate = FiniteArityVeblen.Sec 0 (FiniteArityVeblen.Sec 1 gate 0) 0
  have gp : 0 < gate 0 := sec_pos 2 root_normal root_pos 1
  rw [FiniteArityVeblen.sec_zero 1 gate_normal gp,
    FiniteArityVeblen.sec_zero 0 gate_normal gp]

theorem closed_limit {f : K → K} (v : Order.IsNormal f) (l : Order.IsSuccLimit x)
    (h : ∀ y, y < x → f y < x) : f x = x :=
  le_antisymm ((v.le_iff_forall_le l).mpr (fun a u => (h a u).le)) v.strictMono.le_apply

theorem tier_closed (l : Order.IsSuccLimit x)
    (w : ∀ b < x, ∀ c < x, tri α b c < x) : FixAll 1 (tier α) x := by
  constructor
  · apply closed_limit (tier_normal α) l
    intro c h
    rw [← tri_zero]
    exact w _ l.bot_lt _ h
  intro q v
  rw [Order.lt_one_iff.mp v]
  exact closed_limit (diag_normal _ (tier_normal α) (tier_pos α)) l
    (fun b h => w _ h _ l.bot_lt)

theorem gate_closed (l : Order.IsSuccLimit x)
    (w : ∀ a < x, ∀ b < x, ∀ c < x, tri a b c < x) : x ∈ Set.range gate := by
  apply (first_mem root_normal root_pos).mpr
  have t := tier_closed l (w 0 l.bot_lt)
  rw [tier_zero] at t
  refine ⟨t.1,?_⟩
  intro q v
  rw [show (2:K) = 1+1 by norm_num] at v
  rcases (Order.lt_succ_iff.mp (show q < Order.succ 1 from v)).lt_or_eq with h|h
  · exact t.2 q h
  subst q
  apply closed_limit (diag_normal 1 root_normal root_pos) l
  intro a h
  change tier a 0 < x
  rw [← tri_zero]
  exact w _ h _ l.bot_lt _ l.bot_lt

#print axioms ternary
#print axioms quaternary
#print axioms tier_closed
#print axioms gate_closed

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

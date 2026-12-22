import LogicUnity.CrossRepo.RoadCrossRootPowerWitness

/-!
# What is needed from below a proposed exponent

To compute a label of exponent x it suffices to know powers no larger
than x. Their exponents are strictly smaller unless x is an epsilon number.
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
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}
open RawFrozenSuffixCopy RawIsolatedProduct
variable {ds₁ ds₂ ds₃ : Digits} {ij kl mn : ℕ × ℕ}
open OmegaLinedSeeds
variable {Q : Pat} {h₁ h₂ : Trial (ℕ×ℕ)} {ys₁ : List ℕ}
variable {K₁ K₂ : ℕ×ℕ} {j₀ j₁ j₂ j₃ : ℕ×ℕ}
variable {s₁ s₂ s₃ s₄ : Trial Label} {catalog : Alphabet} {flag : Bool}

def Supplied (T : ℕ → Pat) (A : Alphabet) (x : O) :=
  ∀ ⦃a : O⦄, (ω:O)^a≤x → LocatedPower T A a

theorem Supplied.down (v : Supplied T catalog y) (h : x≤y) : Supplied T catalog x :=
  fun _ l=>v (l.trans h)

structure Formula (T : ℕ → Pat) (A : Alphabet) (X : Pat) (x : O) : Prop where
  block : Block X ((ω:O)^x)
  result : ∀ ⦃F : O → O⦄, Jumps T F → Supplied T A x → Explained T A X x

theorem Explained.formula (p : Explained T catalog X x) : Formula T catalog X x :=
  ⟨p.block,fun _ _ _=>p⟩

theorem Formula.mul (p : Formula T catalog X x) (q : Formula T catalog Y y) :
    Formula T catalog (product X Y) (x+y) := by
  refine ⟨by rw [opow_add];exact p.block.mul q.block,?_⟩
  intro F g h
  exact (p.result g (h.down le_self_add)).product (q.result g (h.down le_add_self)) g

theorem Formula.power (p : Formula T catalog X x) (q : Formula T catalog Y y)
    (l : 0<X.length) (r : 0<Y.length) (d : flag=true → X=Y) :
    Formula T catalog (powerBody flag X Y) (x*(ω:O)^y) := by
  refine ⟨powerBody_block p.block q.block l d,?_⟩
  intro F g h
  have t := positive_exponent p.block l
  have u := positive_exponent q.block r
  have e := Ordinal.le_mul_left x (opow_pos y omega0_pos)
  have k := (right_le_opow y one_lt_omega0).trans (Ordinal.le_mul_right _ t)
  exact (p.result g (h.down e)).power (q.result g (h.down k)) g l r d
    (h ((opow_log_le_self ω t.ne').trans e))
    (h (mul_power_of_first (first_power t) u).ge)

theorem Formula.opow (p : Formula T catalog X x) (q : Formula T catalog Y y)
    (l : 0<X.length) : Formula T catalog (layer 1 X Y) (x*(ω:O)^y) := by
  rcases Nat.eq_zero_or_pos Y.length with e|r
  · obtain rfl := List.length_eq_zero_iff.mp e
    rw [hasRankRaw_unique q.block.rank unit.rank,mul_one]
    simpa [layer,relabel] using p
  exact p.power (flag:=false) q l r (by simp)

theorem Formula.diag (p : Formula T catalog X x) (l : 0<X.length) :
    Formula T catalog (ready X) (x*(ω:O)^x) :=
  p.power (flag:=true) p l l (fun _=>rfl)

theorem supplied_at (ih : ∀ a<x, LocatedPower T catalog a)
    (eps : (ω:O)^x=x → LocatedPower T catalog x) : Supplied T catalog x := by
  intro a l
  rcases ((right_le_opow a one_lt_omega0).trans l).eq_or_lt with rfl|k
  · exact eps (le_antisymm l (right_le_opow a one_lt_omega0))
  exact ih a k

structure Library (T : ℕ → Pat) (A : Alphabet) (U : Pat) (x : O) : Prop where
  code : Formula T A U x
  cuts : ∀ ⦃y⦄, y<x → ∃ V, Formula T A V y ∧ InPlace U (initial V)

theorem Library.block (h : Library T catalog U x) : Block U ((ω:O)^x) := h.code.block

theorem Library.below (h : Library T catalog U x) (l : y<x) :
    ∃ V, Library T catalog V y ∧ InPlace U (initial V) := by
  obtain ⟨V,k,d⟩ := h.cuts l
  refine ⟨V,⟨k,?_⟩,d⟩
  intro z m
  obtain ⟨W,v,i⟩ := h.cuts (m.trans l)
  exact ⟨W,v,initial_below h.block k.block v.block d.forget i
    ((isNormal_opow one_lt_omega0).strictMono m)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Supplied.down
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Explained.formula
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Formula.mul
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Formula.power
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Formula.opow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Formula.diag
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.supplied_at
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.below

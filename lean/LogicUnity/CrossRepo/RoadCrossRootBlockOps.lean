import LogicUnity.CrossRepo.RoadCrossRootNextEpsilon

/-!
# Naming actual linked products, powers and next epsilon blocks

Each operation emits the literal output block paired with a name of
its rank. The source blocks need only have names in the bounded interval.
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

structure ValueBlock (U : Pat) (i : ℕ×ℕ) (x : O) : Prop where
  block : Block U x
  name : denotes epsStep i x
  bound : x<powerLimit

def Generates (s : Trial Label) (U : Pat) (x : O) : Prop :=
  ∃ k, Hits s (U,k) ∧ ValueBlock U k x

def Trust (s : Trial Label) : Prop :=
  ∀ ⦃U i⦄, Hits s (U,i) → ∃ x, ValueBlock U i x

theorem Generates.trust (w : Generates s₁ U x) : Trust s₁ := by
  obtain ⟨k,h,r⟩ := w
  intro V j v
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h.unique v)
  exact ⟨_,r⟩

def emitMul (u v : Label) : Trial Label :=
  (mulTrialWith epsStep qiTerm u.2 v.2).thenDo fun k=>ret (product u.1 v.1,k)

def emitPow (d : Bool) (u v : Label) : Trial Label :=
  (logarithm epsStep qiLetters u.2).thenDo fun a=>
    (mulTrialWith epsStep qiTerm a v.2).thenDo fun b=>
      (powerTrial epsStep qiLetters b).thenDo fun k=>ret (powerBody d u.1 v.1,k)

def emitNext (u : Label) : Trial Label :=
  (nextTrial epsStep u.2).thenDo fun k=>ret (Product.advance u.1,k)

theorem ValueBlock.mul (p : ValueBlock U ij x) (q : ValueBlock V kl y) :
    Generates (emitMul (U,ij) (V,kl)) (product U V) (x*y) := by
  obtain ⟨k,h,r⟩ := mulTrial_hits epsilon_jump p.name q.name p.bound q.bound
  exact ⟨k,h.next (ret_hits _),p.block.mul q.block,r,powerLimit_mul p.bound q.bound⟩

theorem ValueBlock.pow (p : ValueBlock U ij x) (q : ValueBlock V kl y)
    (l : 0<U.length) (d : Bool) (e : d=true → U=V) :
    Generates (emitPow d (U,ij) (V,kl)) (powerBody d U V) (x^y) := by
  obtain ⟨a,rfl⟩ := (RankLinked.ofBlock p.block).power
  obtain ⟨b,rfl⟩ := (RankLinked.ofBlock q.block).power
  obtain ⟨_,h,t⟩ := log_hits epsilon_jump p.name p.bound
  rw [Ordinal.log_opow one_lt_omega0] at t
  have r := (right_le_opow a one_lt_omega0).trans_lt p.bound
  obtain ⟨_,s,f⟩ := mulTrial_hits epsilon_jump t q.name r q.bound
  have m := powerLimit_mul r q.bound
  obtain ⟨k,w,z⟩ := exp_hits epsilon_jump f m
  rw [←opow_mul]
  exact ⟨k,h.next (s.next (w.next (ret_hits _))),powerBody_block p.block q.block l e,
    z,powerLimit_omega m⟩

theorem ValueBlock.next (p : ValueBlock U ij x) (l : 0<U.length) :
    Generates (emitNext (U,ij)) (Product.advance U) (endHeight x) := by
  have m : ω≤x := by
    obtain ⟨a,rfl⟩ := (RankLinked.ofBlock p.block).power
    simpa using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr
      (positive_exponent p.block l))
  obtain ⟨k,h,r⟩ := nextTrial_hits epsilon_jump p.name m p.bound
  exact ⟨k,h.next (ret_hits _),p.block.advance m,r,next_inside m p.bound⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Generates.trust
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ValueBlock.mul
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ValueBlock.pow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ValueBlock.next

import LogicUnity.CrossRepo.RoadCrossRootPowerRules

/-!
# Building logarithm certificates from lower certificates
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

structure Explained (T : ℕ → Pat) (A : Alphabet) (X : Pat) (x : O) : Prop where
  block : Block X ((ω:O)^x)
  program : ∃ c k ij, denotes T ij x ∧ ∀ n≥k, Hits (buildLog T A n c) (X,ij)

def LocatedPower (T : ℕ → Pat) (A : Alphabet) (x : O) :=
  ∃ X, Explained T A X x ∧ ∃ ij, nameChild T ij=some (stem++X)

theorem Explained.leaf (b : Block X ((ω:O)^x)) (e : Hits (catalog n) (X,ij))
    (p : denotes T ij x) : Explained T catalog X x := by
  refine ⟨b,Nat.pair 0 n,1,ij,p,?_⟩
  rintro (_|m) l
  · omega
  simpa only [buildLog,Nat.unpair_pair] using e

theorem Explained.locate (p : Explained T catalog X x) (g : Jumps T F)
    (d : InPlace (ceilingRows T n) (initial X)) : LocatedPower T catalog x := by
  obtain ⟨c,_,e⟩ := atRoot_hits g (n:=n) ⟨p.block,d⟩
  exact ⟨X,p,(n,c),e⟩

theorem Explained.product (p : Explained T catalog X x) (q : Explained T catalog Y y)
    (g : Jumps T F) : Explained T catalog (Product.product X Y) (x+y) := by
  obtain ⟨a,k,i,r,h⟩ := p.program
  obtain ⟨b,l,j,s,u⟩ := q.program
  obtain ⟨w,t,_,d⟩ := addTrial_hits g r s
  refine ⟨by rw [opow_add];exact p.block.mul q.block,Nat.pair 1 (Nat.pair a b),max k l+1,w,d,?_⟩
  rintro (_|n) e
  · omega
  simp only [buildLog,Nat.unpair_pair]
  exact (h n (by omega)).next ((u n (by omega)).next (t.next (ret_hits _)))

def assemblePower (d : Bool) (a b c e : ℕ) :=
  Nat.pair (if d then 3 else 2) (Nat.pair (Nat.pair a b) (Nat.pair c e))

theorem assemblePower_eq (T : ℕ → Pat) (A : Alphabet) (d : Bool) (a b c e n : ℕ) :
    buildLog T A (n+1) (assemblePower d a b c e) =
    makePower T d (buildLog T A n a) (buildLog T A n b)
      (buildLog T A n c) (buildLog T A n e) := by
  cases d <;> simp [buildLog,assemblePower,Nat.unpair_pair]

theorem Explained.power (p : Explained T catalog X x) (q : Explained T catalog Y y)
    (g : Jumps T F) (l : 0<X.length) (r : 0<Y.length) (d : flag=true → X=Y)
    (low : LocatedPower T catalog (Ordinal.log ω x))
    (high : LocatedPower T catalog (Ordinal.log ω x + y)) :
    Explained T catalog (powerBody flag X Y) (x*(ω:O)^y) := by
  obtain ⟨W,s,i₀,w⟩ := low
  obtain ⟨R,t,i₁,z⟩ := high
  obtain ⟨a,k,i,p₀,f⟩ := p.program
  obtain ⟨b,m,j,q₀,h⟩ := q.program
  obtain ⟨c,n,o,s₀,u⟩ := s.program
  obtain ⟨e,v,o',t₀,u'⟩ := t.program
  have eq := first_power (positive_exponent p.block l)
  obtain ⟨K,k',r'⟩ := confirmPower_hits g p₀ q₀ s₀ t₀ s.block w t.block z eq
  rw [←mul_power_of_first eq (positive_exponent q.block r)] at r'
  refine ⟨powerBody_block p.block q.block l d,assemblePower flag a b c e,k+m+n+v+1,K,r',?_⟩
  rintro (_|j') le
  · omega
  rw [assemblePower_eq]
  refine (f j' (by omega)).next ((h j' (by omega)).next ?_)
  simp only [if_pos (show 0<X.length ∧ 0<Y.length ∧ (flag=true → X=Y) from ⟨l,r,d⟩)]
  exact (u j' (by omega)).next ((u' j' (by omega)).next (k'.next (ret_hits _)))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Explained.leaf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Explained.locate
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Explained.product
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.assemblePower_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Explained.power

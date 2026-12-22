import LogicUnity.CrossRepo.RoadCrossRootRelocate

/-!
# A computable least representative of every accepted value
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

def leastName (g : Jumps T F) (i : Name T) : ℕ×ℕ :=
  let n := minimumRoot g i
  (n,Nat.find (path_exists g i n (Nat.find_spec (canLocate_some g i))))

theorem leastName_first (g : Jumps T F) (i : Name T) (p : denotes T i.val x) :
    FirstName T (leastName g i) x := by
  have h : relocate g i (minimumRoot g i)=some (leastName g i) := by
    rw [relocate,dif_pos (show canLocate g i.val (minimumRoot g i)=true from Nat.find_spec (canLocate_some g i))]
    rfl
  obtain ⟨_,t,q⟩ := (relocate_spec g i p _).mp h
  refine ⟨t,?_⟩
  rintro ⟨m,k⟩ v
  refine ⟨(minimumRoot_iff g i p m).mpr ⟨_,v⟩,?_⟩
  change minimumRoot g i=m → _
  rintro rfl
  exact q k v

theorem leastName_eq (g : Jumps T F) (i j : Name T) (p : denotes T i.val x)
    (q : denotes T j.val y) : leastName g i=leastName g j ↔ x=y := by
  constructor
  · intro h
    have a := (leastName_first g i p).1
    have b := (leastName_first g j q).1
    rw [h] at a
    exact (equal_names g a b).mp ((equal_names g b b).mpr rfl)
  rintro rfl
  exact (leastName_first g i p).unique (leastName_first g j q)

theorem leastName_accepted (g : Jumps T F) (i : Name T) :
    accepts T (leastName g i)=true := by
  obtain ⟨x,p⟩ := (domain g _).mp i.property
  exact (domain g _).mpr ⟨x,(leastName_first g i p).1⟩

theorem leastName_idem (g : Jumps T F) (i : Name T) :
    leastName g ⟨leastName g i,leastName_accepted g i⟩=leastName g i := by
  obtain ⟨_,p⟩ := (domain g _).mp i.property
  exact (leastName_eq g ⟨leastName g i,leastName_accepted g i⟩ i (leastName_first g i p).1 p).mpr rfl

def qiBoundary (n : ℕ) := finishTrial (endpoint epsStep (family epsStep n))
  (boundary_live epsilon_jump n)

def qiCanLocate (i : ℕ×ℕ) (n : ℕ) := ltName epsStep i (qiBoundary n)

def qiRebase (i : Name epsStep) (n : ℕ) :=
  if h : qiCanLocate i.val n=true then
    some (n,Nat.find (path_exists epsilon_jump i n h))
  else none

def qiLeast (i : Name epsStep) : ℕ×ℕ :=
  let n := Nat.find (show ∃ n, qiCanLocate i.val n=true from canLocate_some epsilon_jump i)
  (n,Nat.find (path_exists epsilon_jump i n (Nat.find_spec (canLocate_some epsilon_jump i))))

theorem qiLeast_impl : qiRebase=relocate epsilon_jump ∧ qiLeast=leastName epsilon_jump :=
  ⟨rfl,rfl⟩

def qiNormalize (i : ℕ×ℕ) : Option (ℕ×ℕ) :=
  if h : accepts epsStep i=true then some (qiLeast ⟨i,h⟩) else none

theorem qiNormalize_domain (ij : ℕ×ℕ) : (qiNormalize ij).isSome=accepts epsStep ij := by
  rw [qiNormalize]
  split <;> simp_all

theorem qiNormalize_spec (p : denotes epsStep ij x) :
    qiNormalize ij=some kl ↔ FirstName epsStep kl x := by
  have h := (domain epsilon_jump _).mpr ⟨_,p⟩
  have r := leastName_first epsilon_jump ⟨ij,h⟩ p
  rw [qiNormalize,dif_pos h,Option.some.injEq]
  exact ⟨fun e=>e ▸ (show FirstName epsStep (qiLeast ⟨ij,h⟩) x from r),fun t=>r.unique t⟩

theorem qiNormalize_eq (p : denotes epsStep ij x) (q : denotes epsStep kl y) :
    qiNormalize ij=qiNormalize kl ↔ x=y := by
  rw [qiNormalize,qiNormalize,dif_pos ((domain epsilon_jump _).mpr ⟨_,p⟩),
    dif_pos ((domain epsilon_jump _).mpr ⟨_,q⟩),Option.some.injEq]
  exact leastName_eq epsilon_jump _ _ p q

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.leastName_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.leastName_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.leastName_accepted
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.leastName_idem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiLeast_impl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiNormalize_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiNormalize_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiNormalize_eq

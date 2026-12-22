import LogicUnity.CrossRepo.RoadCrossRootComposite

/-!
# Testing exactly which roots can carry a given name

Finding a name for the boundary tape itself makes every root cut
decidable, including on paths which start at a higher root.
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

theorem boundary_live (g : Jumps T F) (n : ℕ) :
    ∃ k, ((endpoint T (family T n)).run k).isSome=true := by
  obtain ⟨_,h⟩ := (endpoint_iff g).mpr ⟨n,.refl _⟩
  exact h.live

def boundaryName (g : Jumps T F) (n : ℕ) :=
  finishTrial (endpoint T (family T n)) (boundary_live g n)

theorem boundaryName_spec (g : Jumps T F) (n : ℕ) :
    denotes T (boundaryName g n) (ceilingAt (stage F n)) := by
  obtain ⟨_,h⟩ := (endpoint_iff g).mpr ⟨n,.refl _⟩
  obtain ⟨_,_,_,r,p⟩ := endpoint_sound g h
  rw [boundaryName,h.done,hasRankRaw_unique (rootAt g n).2 r]
  exact p

def canLocate (g : Jumps T F) (i : ℕ×ℕ) (n : ℕ) : Bool :=
  ltName T i (boundaryName g n)

theorem canLocate_iff (g : Jumps T F) (p : denotes T ij x) (n : ℕ) :
    canLocate g ij n=true ↔ ∃ k, denotes T (n,k) x :=
  (comparison g p (boundaryName_spec g n)).trans (named (dataAt g n).2).symm

theorem canLocate_some (g : Jumps T F) (i : Name T) : ∃ n, canLocate g i.val n=true := by
  obtain ⟨_,p⟩ := (domain g _).mp i.property
  exact ⟨i.val.1,(canLocate_iff g p _).mpr ⟨_,p⟩⟩

def minimumRoot (g : Jumps T F) (i : Name T) := Nat.find (canLocate_some g i)

theorem minimumRoot_iff (g : Jumps T F) (i : Name T) (p : denotes T i.val x) (n : ℕ) :
    minimumRoot g i≤n ↔ ∃ k, denotes T (n,k) x := by
  constructor
  · intro l
    obtain ⟨k,t⟩ := (canLocate_iff g p _).mp (Nat.find_spec (canLocate_some g i))
    exact (named (dataAt g n).2).mpr (at_higher g t l)
  intro h
  exact Nat.find_min' (canLocate_some g i) ((canLocate_iff g p n).mpr h)

def matchAtRoot (T : ℕ → Pat) (ij : ℕ×ℕ) (n k : ℕ) :=
  accepts T (n,k) && decide (cmpName T (n,k) ij=.eq)

theorem matchAtRoot_iff (g : Jumps T F) (p : denotes T ij x) :
    matchAtRoot T ij n k=true ↔ denotes T (n,k) x := by
  rw [matchAtRoot,Bool.and_eq_true,decide_eq_true_eq,domain g]
  constructor
  · rintro ⟨⟨y,q⟩,e⟩
    rwa [←(equal_names g q p).mp e]
  intro q
  exact ⟨⟨_,q⟩,(equal_names g q p).mpr rfl⟩

theorem path_exists (g : Jumps T F) (i : Name T) (n : ℕ) (h : canLocate g i.val n=true) :
    ∃ k, matchAtRoot T i.val n k=true := by
  obtain ⟨_,p⟩ := (domain g _).mp i.property
  obtain ⟨k,v⟩ := (canLocate_iff g p n).mp h
  exact ⟨k,(matchAtRoot_iff g p).mpr v⟩

def relocate (g : Jumps T F) (i : Name T) (n : ℕ) :=
  if h : canLocate g i.val n=true then some (n,Nat.find (path_exists g i n h)) else none

theorem relocate_spec (g : Jumps T F) (i : Name T) (p : denotes T i.val x) (n : ℕ) :
    relocate g i n=some ij ↔ ij.1=n ∧ denotes T ij x ∧ ∀ k, denotes T (n,k) x → ij.2≤k := by
  rcases ij with ⟨m,c⟩
  change _ ↔ m=n ∧ denotes T (m,c) x ∧ ∀ k, denotes T (n,k) x → c≤k
  rw [relocate]
  split
  next h =>
    let v := path_exists g i n h
    constructor
    · intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨rfl,(matchAtRoot_iff g p).mp (Nat.find_spec v),
        fun _ u=>Nat.find_min' v ((matchAtRoot_iff g p).mpr u)⟩
    rintro ⟨rfl,t,q⟩
    exact congrArg (fun k=>some (m,k)) (le_antisymm (Nat.find_min' v
      ((matchAtRoot_iff g p).mpr t)) (q _ ((matchAtRoot_iff g p).mp (Nat.find_spec v))))
  next h =>
    refine iff_of_false (by simp) ?_
    rintro ⟨rfl,t,_⟩
    exact h ((canLocate_iff g p _).mpr ⟨_,t⟩)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.boundary_live
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.boundaryName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.canLocate_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.canLocate_some
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.minimumRoot_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.matchAtRoot_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.path_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.relocate_spec

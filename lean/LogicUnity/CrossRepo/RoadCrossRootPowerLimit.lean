import LogicUnity.CrossRepo.RoadCrossRootPowerRange

/-!
# A literal boundary for the power interval

Opening the last row of the seven-call endpoint repeats the second row
of the epsilon step alone. The exponents of its epsilon indices are the
numbers one less than successive positive powers of two.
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

theorem indices_sup :
    (⨆ n : ℕ, (ε_ ((ω:O)^(((2^(n+1)-1:ℕ)):O)))) = powerLimit := by
  have z := base_step.normal
  have u := isNormal_opow (a:=(ω:O)) one_lt_omega0
  have h := z.comp u
  change (⨆ n : ℕ,((fun x : O=>ε_ x) ∘ fun y : O=>(ω:O)^y) ((2^(n+1)-1:ℕ):O))=
    ((fun x : O=>ε_ x) ∘ fun y : O=>(ω:O)^y) ω
  apply le_antisymm
  · exact Ordinal.iSup_le fun _=>h.monotone (natCast_lt_omega0 _).le
  by_contra! l
  obtain ⟨a,q,k⟩ := (h.lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp q
  have t : (n:O)≤((2^(n+1)-1:ℕ):O) := by
    exact_mod_cast (show n≤2^(n+1)-1 from by have := Nat.lt_two_pow_self (n:=n+1);omega)
  exact k.not_ge ((h.monotone t).trans (Ordinal.le_iSup _ n))

theorem fixedPair_block : Block fixedPair powerLimit := by
  rw [←indices_sup]
  apply Block.close (U:=ready rootZero) (V:=[nodeRow 7 8]) rootZero_block.next (by decide)
  intro m
  have s := epsilon_add rootZero_block (finitePowerBlocks_rank (2^(m+1)-1))
  rw [zero_add,power_copies,Nat.sub_add_cancel (Nat.one_le_two_pow)] at s
  exact s

theorem powerLimit_hits (g : Jumps T F) :
    ∃ ij, Hits (endpoint T (stem++fixedPair)) ij ∧ denotes T ij powerLimit := by
  have d : InPlace (ceilingRows T 0) fixedPair :=
    .pre (List.prefix_append ..) fixedPair_place
  exact endpoint_hits g (n:=0) (d.reaches (ceiling_block (support g 0))) fixedPair_block.rank

def powerLimitName (g : Jumps T F) :=
  finishTrial (endpoint T (stem++fixedPair)) (by
    obtain ⟨_,p,_⟩ := powerLimit_hits g
    exact p.live)

theorem powerLimitName_spec (g : Jumps T F) : denotes T (powerLimitName g) powerLimit := by
  obtain ⟨_,p,v⟩ := powerLimit_hits g
  rw [powerLimitName,p.done];exact v

def inRange (g : Jumps T F) (ij : ℕ×ℕ) := ltName T ij (powerLimitName g)

theorem inRange_iff (g : Jumps T F) (p : denotes T ij x) :
    inRange g ij=true ↔ x<powerLimit :=
  comparison g p (powerLimitName_spec g)

theorem powerLimit_fixed : (ω:O)^powerLimit=powerLimit := eps_range _

theorem powerLimit_add (p : x<powerLimit) (q : y<powerLimit) : x+y<powerLimit :=
  (isPrincipal_add_omega0_opow powerLimit (p.trans_eq powerLimit_fixed.symm)
    (q.trans_eq powerLimit_fixed.symm)).trans_eq powerLimit_fixed

theorem powerLimit_omega (p : x<powerLimit) : (ω:O)^x<powerLimit :=
  ((isNormal_opow one_lt_omega0).strictMono p).trans_eq powerLimit_fixed

theorem powerLimit_mul (p : x<powerLimit) (q : y<powerLimit) : x*y<powerLimit := by
  have h := isPrincipal_mul_omega0_opow_opow powerLimit
  rw [powerLimit_fixed,powerLimit_fixed] at h
  exact h p q

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indices_sup
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixedPair_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerLimit_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerLimitName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inRange_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerLimit_fixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerLimit_add
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerLimit_omega
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerLimit_mul

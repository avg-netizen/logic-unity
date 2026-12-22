import LogicUnity.CrossRepo.RoadCrossRootLocalEquivalence

/-!
# A finite prefix of an arbitrary cofinal sequence cannot identify its supremum

This concerns general sequences of names. A limit rule may exploit the
parent tape and restrictions on actual E expansions.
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

def tailJump (k j : ℕ) : O := if j<k then j else ω+(j:O)

theorem tailJump_strict (k : ℕ) : StrictMono (tailJump k) := by
  intro i j h
  have l : (i:O)<j := by exact_mod_cast h
  simp only [tailJump]
  split
  · split
    · exact l
    · exact (natCast_lt_omega0 _).trans_le le_self_add
  next b =>
    rw [if_neg (by omega : ¬j<k)]
    exact (add_lt_add_iff_left _).mpr l

theorem tailJump_sup (k : ℕ) : (⨆ j, tailJump k j)=(ω:O)+ω := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro j
    rw [tailJump]
    split
    · exact (natCast_lt_omega0 _).le.trans le_self_add
    exact ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 j)).le
  by_contra! h
  obtain ⟨b,l,t⟩ := ((isNormal_add_right (ω:O)).lt_iff_exists_lt isSuccLimit_omega0).mp h
  obtain ⟨m,rfl⟩ := lt_omega0.mp l
  have d : (m:O)≤((max k m:ℕ):O) := by exact_mod_cast le_max_right k m
  have a : (ω:O)+(m:O)≤tailJump k (max k m) := by
    rw [tailJump,if_neg (not_lt_of_ge (le_max_left _ _))]
    exact (isNormal_add_right (ω:O)).monotone d
  exact t.not_ge (a.trans (Ordinal.le_iSup _ _))

theorem small_sup : (⨆ j : ℕ, (j:O))=ω := by
  refine le_antisymm (Ordinal.iSup_le fun j=>(natCast_lt_omega0 j).le) ?_
  by_contra! h
  obtain ⟨j,r⟩ := lt_omega0.mp h
  have t := Ordinal.le_iSup (fun n : ℕ=>(n:O)) (j+1)
  rw [r] at t
  exact (show (j:O)<(↑(j+1:ℕ):O) from by exact_mod_cast Nat.lt_succ_self j).not_ge t

theorem omega_double_small : (ω:O)+ω<ε₀ := by
  have a := isPrincipal_add_omega0_opow (ε₀:O)
  rw [omega0_opow_epsilon] at a
  exact a (omega0_lt_epsilon 0) (omega0_lt_epsilon 0)

theorem first_small (l : x<ε₀) : ∃ i, FirstName epsStep i x := by
  have r := (spectrum epsilon_jump _).mp ⟨_,powerLimitName_spec epsilon_jump⟩
  have m : ε₀<powerLimit := base_step.normal.strictMono indexLimit.pos
  obtain ⟨i,p⟩ := (spectrum epsilon_jump _).mpr (l.trans (m.trans r))
  exact ⟨_,leastName_first epsilon_jump ⟨i,(domain epsilon_jump _).mpr ⟨_,p⟩⟩ p⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tailJump_strict
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tailJump_sup
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.small_sup
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_double_small
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.first_small

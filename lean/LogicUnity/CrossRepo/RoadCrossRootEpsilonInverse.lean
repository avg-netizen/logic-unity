import LogicUnity.CrossRepo.RoadCrossRootEpsilonGraph

/-!
# Exact executable tests for the index window and its image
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

def indexBound := PointerCover.Stack.pow (PointerCover.Stack.pow (NONote.ofNat 1))

theorem indexBound_repr : indexBound.repr=(ω:O)^ω := by
  rw [indexBound,repr_pow,repr_pow]
  change (ω:O)^(ω^ONote.repr (ONote.ofNat 1))=_
  simp

def indexGuard (g : Jumps T F) (i : ℕ×ℕ) :=
  accepts T i && ltName T i (noteName g 0 indexBound)

theorem indexGuard_iff (g : Jumps T F) :
    indexGuard g ij=true ↔ ∃ x, denotes T ij x ∧ x<(ω:O)^ω := by
  have v := (noteName_spec g 0 indexBound).2
  rw [indexBound_repr] at v
  rw [indexGuard,Bool.and_eq_true,domain g]
  exact ⟨fun ⟨⟨x,p⟩,t⟩=>⟨_,p,(comparison g p v).mp t⟩,
    fun ⟨x,p,t⟩=>⟨⟨_,p⟩,(comparison g p v).mpr t⟩⟩

def fixedGuard (g : Jumps T F) (i : ℕ×ℕ) :=
  (expName g i).any fun j=>decide (cmpName T j i=.eq)

theorem fixedGuard_iff (g : Jumps T F) :
    fixedGuard g ij=true ↔ ∃ x, denotes T ij (ε_ x) ∧ x<(ω:O)^ω := by
  rw [fixedGuard,Option.any_eq_true]
  constructor
  · rintro ⟨j,h,e⟩
    obtain ⟨x,p,l⟩ := (limitGuard_iff g (ij:=ij)).mp (by
      rw [←(arithmetic_domain g ij ij).1,h];rfl)
    obtain ⟨k,q,r⟩ := expName_spec g p l
    obtain rfl := Option.some.inj (h.symm.trans q)
    have a := (equal_names g r p).mp (of_decide_eq_true e)
    obtain ⟨b,t⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr a
    have w : ε_ b=x := (epsilon_eq_deriv _).trans t
    exact ⟨b,w.symm ▸ p,base_step.normal.strictMono.lt_iff_lt.mp (w.trans_lt l)⟩
  rintro ⟨x,p,l⟩
  obtain ⟨j,t,r⟩ := expName_spec g p (base_step.normal.strictMono l)
  rw [omega0_opow_epsilon] at r
  exact ⟨j,t,decide_eq_true ((equal_names g r p).mpr rfl)⟩

def qiEpsilon (i : ℕ×ℕ) :=
  checked (accepts epsStep i && ltName epsStep i (qiNote 0 indexBound)) (epsilonTrial epsStep i)
    (by
      intro h
      obtain ⟨_,p,l⟩ := (indexGuard_iff epsilon_jump (ij:=i)).mp h
      obtain ⟨_,t,_⟩ := epsilonTrial_hits epsilon_jump p l
      exact t.live)

def qiEpsilonIndex (i : ℕ×ℕ) :=
  checked ((qiExp i).any fun j=>decide (cmpName epsStep j i=.eq)) (indexTrial epsStep i)
    (by
      intro h
      obtain ⟨_,p,l⟩ := (fixedGuard_iff epsilon_jump (ij:=i)).mp h
      obtain ⟨_,t,_⟩ := indexTrial_hits epsilon_jump p l
      exact t.live)

theorem qiEpsilon_domain :
    ((qiEpsilon ij).isSome=true ↔ ∃ x, denotes epsStep ij x ∧ x<(ω:O)^ω) ∧
    ((qiEpsilonIndex ij).isSome=true ↔ ∃ x, denotes epsStep ij (ε_ x) ∧ x<(ω:O)^ω) := by
  rw [qiEpsilon,qiEpsilonIndex,checked_domain,checked_domain]
  exact ⟨indexGuard_iff epsilon_jump,fixedGuard_iff epsilon_jump⟩

theorem qiEpsilon_spec (u : denotes epsStep ij x) (v : denotes epsStep kl (ε_ x))
    (l : x<(ω:O)^ω) :
    (∃ i, qiEpsilon ij=some i ∧ denotes epsStep i (ε_ x)) ∧
    (∃ j, qiEpsilonIndex kl=some j ∧ denotes epsStep j x) := by
  obtain ⟨i,p,r⟩ := epsilonTrial_hits epsilon_jump u l
  obtain ⟨j,q,s⟩ := indexTrial_hits epsilon_jump v l
  exact ⟨⟨_,checked_value ((indexGuard_iff epsilon_jump).mpr ⟨_,u,l⟩) p,r⟩,
    ⟨_,checked_value ((fixedGuard_iff epsilon_jump).mpr ⟨_,v,l⟩) q,s⟩⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexBound_repr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexGuard_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixedGuard_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiEpsilon_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiEpsilon_spec

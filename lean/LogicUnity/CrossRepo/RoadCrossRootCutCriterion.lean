import LogicUnity.CrossRepo.RoadCrossRootMinimalLimit

/-!
# An exact arithmetical test for an answer at a first missing tape

The equality of two strict cuts is tested over all accepted root/path
pairs. The quantifier over names still has to be discharged for a
computable answer.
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

def fires (P : Pat) (ij : Address) (n : ℕ) : Bool := ((lowerCut P ij).run n).isSome

theorem fires_iff : (∃ n, fires P ij n=true) ↔ ∃ a, Hits (lowerCut P ij) a := by
  simp only [fires,Option.isSome_iff_exists,Hits]
  exact exists_comm

def AgreesBelow (P : Pat) (i : Address) : Prop :=
  ∀ j n, ∃ k, accepts epsStep j=true →
    (fires P j n=true → ltName epsStep j i=true) ∧
    (ltName epsStep j i=true → fires P j k=true)

theorem MissingLimit.agrees (m : MissingLimit P x) (p : denotes epsStep ij y) :
    AgreesBelow P ij ↔ x=y := by
  constructor
  · intro a
    apply le_antisymm
    · by_contra! h
      obtain ⟨n,t⟩ := fires_iff.mpr ((m.lower_iff p).mpr h)
      obtain ⟨_,r⟩ := a ij n
      exact lt_irrefl _ ((comparison epsilon_jump p p).mp
        ((r ((domain epsilon_jump _).mpr ⟨_,p⟩)).1 t))
    by_contra! h
    obtain ⟨j,q⟩ := (spectrum epsilon_jump _).mpr m.target.2.2
    obtain ⟨k,r⟩ := a j 0
    have t := (r ((domain epsilon_jump _).mpr ⟨_,q⟩)).2 ((comparison epsilon_jump q p).mpr h)
    exact lt_irrefl _ ((m.lower_iff q).mp (fires_iff.mp ⟨k,t⟩))
  rintro rfl j n
  by_cases e : accepts epsStep j=true
  · obtain ⟨z,q⟩ := (domain epsilon_jump _).mp e
    have w := fires_iff.trans ((m.lower_iff q).trans (comparison epsilon_jump q p).symm)
    by_cases t : ltName epsStep j ij=true
    · obtain ⟨k,u⟩ := w.mpr t
      exact ⟨k,fun _=>⟨fun _=>t,fun _=>u⟩⟩
    exact ⟨0,fun _=>⟨fun h=>w.mp ⟨n,h⟩,fun v=>(t v).elim⟩⟩
  exact ⟨0,fun h=>(e h).elim⟩

theorem MissingLimit.first_iff (m : MissingLimit P x) :
    FirstName epsStep ij x ↔ qiNormalize ij=some ij ∧ AgreesBelow P ij := by
  constructor
  · intro p
    exact ⟨(qiNormalize_spec p.1).mpr p,(m.agrees p.1).mpr rfl⟩
  rintro ⟨q,t⟩
  have h : accepts epsStep ij=true := by rw [←qiNormalize_domain,q];rfl
  obtain ⟨_,p⟩ := (domain epsilon_jump _).mp h
  rw [(m.agrees p).mp t]
  exact (qiNormalize_spec p).mp q

theorem MissingLimit.unique_graph (m : MissingLimit P x) :
    ∃! i, qiNormalize i=some i ∧ AgreesBelow P i := by
  obtain ⟨j,q⟩ := (spectrum epsilon_jump _).mpr m.target.2.2
  have h := leastName_first epsilon_jump ⟨j,(domain epsilon_jump _).mpr ⟨_,q⟩⟩ q
  exact ⟨_,m.first_iff.mp h,fun _ t=>(m.first_iff.mpr t).unique h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fires_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.MissingLimit.agrees
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.MissingLimit.first_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.MissingLimit.unique_graph

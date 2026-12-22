import LogicUnity.CrossRepo.RoadCrossRootLocalLimit

/-!
# Correctness and coherence of every finite approximation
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

variable {code : LimitCode}

theorem localRun_first (v : LimitLaw code) (p : Target P x) (h : localRun code n P=some ij) :
    FirstName epsStep ij x := by
  induction n generalizing P x ij with
  | zero => simp [localRun] at h
  | succ n ih =>
    rw [localRun] at h
    split at h
    next i w =>
      obtain rfl := Option.some.inj h
      obtain ⟨_,_,_,r,q,_⟩ := transFirst_sound w
      rwa [hasRankRaw_unique p.2.1 r]
    rw [continueAt] at h
    split at h
    next c =>
      obtain ⟨i,a,b⟩ := Option.bind_eq_some_iff.mp h
      have u := p.table (call:=localRun code n) (n:=n) fun _ _ _ t k=>ih t k
      exact (qiNormalize_spec (v.safe p c u a)).mp b
    next c =>
      obtain ⟨Q,e,w⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨i,r,w⟩ := Option.bind_eq_some_iff.mp w
      obtain ⟨j,t,d⟩ := Option.bind_eq_some_iff.mp w
      obtain ⟨y,q⟩ := p.child e
      obtain ⟨k,u,b⟩ := p.rewind_hits e c q (ih q r)
      obtain rfl := u.unique ⟨n,t⟩
      exact (qiNormalize_spec b).mp d

theorem localRun_unique (v : LimitLaw code) (p : Target P x) (h : localRun code n P=some ij)
    (t : localRun code m P=some kl) : ij=kl :=
  (localRun_first v p h).unique (localRun_first v p t)

theorem localRun_table (v : LimitLaw code) (p : Target P x) (n : ℕ) :
    TrueTable P (tableAt P n (localRun code n)) :=
  p.table fun _ _ _ t e=>localRun_first v t e

theorem zero_composite (v : Valid P) (c : Raw.case P=.zero) : CompositeInput P := by
  have l : P.length=2 := by
    by_contra ne
    simp only [Raw.case,if_neg ne] at c
    split at c
    · contradiction
    unfold Raw.kind at c
    rw [if_neg ne] at c
    split at c
    · contradiction
    · split at c <;> try contradiction
      split at c <;> contradiction
  have h : P=base := by
    obtain ⟨D,rfl⟩ := v.starts
    simp [base] at l
    rw [l,List.append_nil]
  subst P
  exact .pure v (by unfold RawNodeProjection.Pure;decide)

theorem Target.unary_exists (p : Target P x) (q : ¬CompositeInput P) (c : Raw.case P≠.limit) :
    ∃ Q, rawStep P 0=some Q := by
  have t : Raw.case P≠.zero := fun h=>q (zero_composite p.1 h)
  cases b : Raw.case P with
  | zero => contradiction
  | limit => contradiction
  | del => exact ⟨P.dropLast,by simp [rawStep,b]⟩
  | successor => exact ⟨P.dropLast,by simp [rawStep,b]⟩
  | M =>
    obtain ⟨Q,e⟩ := M_exists b
    exact ⟨Q,by simpa [rawStep,b] using e⟩

theorem localRun_progress (h : (continueAt code n (localRun code n) P).isSome=true) :
    (localRun code (n+1) P).isSome=true := by
  rw [localRun]
  split
  · rfl
  exact h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.localRun_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.localRun_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.localRun_table
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.zero_composite
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Target.unary_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.localRun_progress

import LogicUnity.CrossRepo.RoadCrossRootLocalSound

/-!
# Finite synchronization and totality of the local evaluator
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

def Settles (f : LimitCode) (P : Pat) : Prop :=
  ∃ k, ∀ n≥k, (localRun f n P).isSome=true

theorem CompositeInput.settles (h : CompositeInput P) : Settles code P := by
  obtain ⟨n,i,t⟩ := transFirst_domain.mpr h
  refine ⟨n+1,?_⟩
  rintro (_|m) l
  · omega
  rw [localRun,transFirst_mono (by omega : n≤m) t]
  rfl

theorem settles_unary (v : LimitLaw code) (p : Target P x) (c : Raw.case P≠.limit)
    (e : rawStep P 0=some Q) (s : Settles code Q) : Settles code P := by
  obtain ⟨k,a⟩ := s
  obtain ⟨y,q⟩ := p.child e
  obtain ⟨i,t⟩ := Option.isSome_iff_exists.mp (a k le_rfl)
  obtain ⟨j,⟨m,r⟩,b⟩ := p.rewind_hits e c q (localRun_first v q t)
  refine ⟨max k m+1,?_⟩
  rintro (_|n) l
  · omega
  obtain ⟨i',t'⟩ := Option.isSome_iff_exists.mp (a n (by omega))
  obtain rfl := localRun_unique v q t t'
  have g := (rewind epsStep P (ret i)).stays (by omega : m≤n) r
  apply localRun_progress
  simp only [continueAt,if_neg c,e,Option.bind_some,t',g,qiNormalize_domain]
  exact (domain epsilon_jump _).mpr ⟨_,b⟩

theorem fill_finitely (p : Target P x) (c : Raw.case P=.limit)
    (h : ∀ Q, StepR rawStep Q P → Settles code Q) (k : ℕ) :
    ∃ m, ∀ n≥m, Filled (tableAt P n (localRun code n)) k := by
  induction k with
  | zero => exact ⟨0,fun _ _ j l=>by omega⟩
  | succ k ih =>
    obtain ⟨m,t⟩ := ih
    obtain ⟨Q,q,_⟩ := limit_E_total p.1 c (k+1)
    have e : rawStep P k=some Q := by simpa only [rawStep,c] using q
    obtain ⟨r,a⟩ := h Q ⟨k,e⟩
    refine ⟨m+r+k+1,?_⟩
    intro n l j w
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with d|rfl
    · exact t n (by omega) j d
    simp only [tableAt,if_pos (by omega : j<n),e,Option.bind_some]
    exact a n (by omega)

theorem settles_limit (v : LimitLaw code) (p : Target P x) (c : Raw.case P=.limit)
    (b : ¬CompositeInput P) (h : ∀ Q, StepR rawStep Q P → Settles code Q) : Settles code P := by
  obtain ⟨k,a⟩ := v.solves p c b
  obtain ⟨m,t⟩ := fill_finitely p c h k
  refine ⟨max k m+1,?_⟩
  rintro (_|n) l
  · omega
  have u := localRun_table v p n
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n (by omega) _ u (t n (by omega)))
  apply localRun_progress
  simp only [continueAt,if_pos c,e,Option.bind_some,qiNormalize_domain]
  exact (domain epsilon_jump _).mpr ⟨_,v.safe p c u e⟩

theorem localRun_total (v : LimitLaw code) (p : Target P x) : Settles code P := by
  have a := raw_calls_accessible p.2.1
  induction a generalizing x with
  | intro P _ ih =>
    by_cases b : CompositeInput P
    · exact b.settles
    by_cases c : Raw.case P=.limit
    · apply settles_limit v p c b
      rintro Q ⟨j,e⟩
      obtain ⟨y,q⟩ := p.child e
      exact ih Q ⟨_,e⟩ q
    obtain ⟨Q,e⟩ := p.unary_exists b c
    obtain ⟨y,q⟩ := p.child e
    exact settles_unary v p c e (ih Q ⟨_,e⟩ q)

theorem localRun_spec (v : LimitLaw code) (p : Target P x) :
    (∃ n, localRun code n P=some ij) ↔ FirstName epsStep ij x := by
  refine ⟨fun ⟨_,h⟩=>localRun_first v p h,?_⟩
  intro f
  obtain ⟨n,h⟩ := localRun_total v p
  obtain ⟨j,t⟩ := Option.isSome_iff_exists.mp (h n le_rfl)
  exact ⟨_,t.trans (congrArg some ((localRun_first v p t).unique f))⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.CompositeInput.settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.settles_unary
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fill_finitely
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.settles_limit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.localRun_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.localRun_spec

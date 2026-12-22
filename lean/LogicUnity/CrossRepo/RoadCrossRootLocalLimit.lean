import LogicUnity.CrossRepo.RoadCrossRootCompositeCanonical

/-!
# A finite-information interface for the remaining limit clause

The local code sees the actual limit tape, fuel and a partial table of
canonical names for its children. The evaluator below supplies only a
finite prefix of the table on any single run.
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

abbrev Address := ℕ×ℕ
abbrev Answers := ℕ → Option Address
abbrev LimitCode := Pat → ℕ → Answers → Option Address

def Target (P : Pat) (x : O) : Prop :=
  Valid P ∧ HasRankRaw P x ∧ x<height (fun a=>ε_ a)

def CorrectAt (P : Pat) (j : ℕ) (i : Address) : Prop :=
  ∃ Q y, rawStep P j=some Q ∧ HasRankRaw Q y ∧ FirstName epsStep i y

def TrueTable (P : Pat) (s : Answers) :=
  ∀ j i, s j=some i → CorrectAt P j i

def Filled (s : Answers) (n : ℕ) := ∀ j<n, (s j).isSome=true

structure LimitLaw (f : LimitCode) : Prop where
  safe : ∀ ⦃P x⦄, Target P x → Raw.case P=.limit →
    ∀ ⦃n s i⦄, TrueTable P s → f P n s=some i → denotes epsStep i x
  solves : ∀ ⦃P x⦄, Target P x → Raw.case P=.limit → ¬CompositeInput P →
    ∃ k, ∀ n≥k, ∀ s, TrueTable P s → Filled s k → (f P n s).isSome=true

def tableAt (P : Pat) (n : ℕ) (call : Pat → Option Address) : Answers :=
  fun j=>if j<n then (rawStep P j).bind call else none

def continueAt (f : LimitCode) (n : ℕ) (call : Pat → Option Address)
    (P : Pat) : Option Address :=
  if Raw.case P=.limit then (f P n (tableAt P n call)).bind qiNormalize
  else (rawStep P 0).bind fun Q=>(call Q).bind fun i=>
    ((rewind epsStep P (ret i)).run n).bind qiNormalize

def localRun (f : LimitCode) : ℕ → Pat → Option Address
  | 0,_ => none
  | n+1,P =>
    match transFirst n P with
    | some i => some i
    | none => continueAt f n (localRun f n) P

variable {code : LimitCode} {call : Pat → Option Address}

theorem Target.child (p : Target P x) (e : rawStep P j=some Q) : ∃ y, Target Q y := by
  obtain ⟨y,t,r⟩ := rank_below_call p.2.1 ⟨_,e⟩
  exact ⟨y,raw_call_valid p.1 e,r,t.trans_lt p.2.2⟩

theorem Target.table (p : Target P x)
    (u : ∀ ⦃Q y i⦄, Target Q y → call Q=some i → FirstName epsStep i y) :
    TrueTable P (tableAt P n call) := by
  intro j i h
  rw [tableAt] at h
  split at h
  · obtain ⟨Q,e,t⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,b⟩ := p.child e
    exact ⟨_,_,e,b.2.1,u b t⟩
  contradiction

theorem Target.unary (e : rawStep P 0=some Q) (l : Raw.case P≠.limit) : Unary P Q := by
  cases c : Raw.case P with
  | zero => simp [rawStep,c] at e
  | del => exact .inl ⟨c,by simpa [rawStep,c] using e⟩
  | successor => exact .inr (.inr ⟨c,by simpa [rawStep,c] using e⟩)
  | M => exact .inr (.inl ⟨c,by simpa [rawStep,c] using e⟩)
  | limit => exact (l c).elim

theorem Target.rewind_hits (p : Target P x) (e : rawStep P 0=some Q) (l : Raw.case P≠.limit)
    (q : Target Q y) (h : FirstName epsStep ij y) :
    ∃ k, Hits (rewind epsStep P (ret ij)) k ∧ denotes epsStep k x := by
  have a : Translated epsStep Q (ret ij) := ⟨q.1,_,_,q.2.1,ret_hits _,h.1⟩
  obtain ⟨_,_,k,r,t,w⟩ := Translated.back epsilon_jump a p.1 (Target.unary e l)
  rw [hasRankRaw_unique p.2.1 r]
  exact ⟨_,t,w⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Target.child
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Target.table
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Target.unary
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Target.rewind_hits

import LogicUnity.CrossRepo.RoadCrossRootTimesOmega
import LogicUnity.CrossRepo.RawNodeProjection

/-!
# Finite guards for raw rank arithmetic

On valid tapes the local stability test is necessary as well as sufficient.
Isolation is read directly from the rows.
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

def stableOK (P : Pat) : Bool := decide (∀ r∈P, suitable r.1=true → Local P r)

theorem stableOK_iff (v : Valid P) : stableOK P=true ↔ Stable P := by
  rw [stableOK,decide_eq_true_eq]
  refine ⟨stable_of_local,?_⟩
  intro s
  obtain ⟨D,e⟩ := v.starts
  rw [←e] at s v ⊢
  apply locally_of_stable s
  intro r m t
  obtain ⟨k,h,w⟩ := List.getElem_of_mem m
  have u := v.rows k h
  rw [w] at u
  exact (gap_bounds u t).2.1.le.trans h

def highOK (s : Row) : Bool := decide (∀ x∈s, 3≤x)

theorem highOK_iff {s : Row} : highOK s=true ↔ High s := by simp [highOK,High]

def shellOK (t : Row×ℕ) : Bool :=
  let z := t.1.drop 3
  highOK t.1 || (decide (t.1=[0,1,2]++z) && highOK z &&
    decide ((z.length=2 ∧ t.2=2) ∨ (z.length=3 ∧ t.2=3) ∨ 3≤t.2 ∧ t.2+2≤z.length))

theorem shellOK_iff : shellOK t=true ↔ Shell t := by
  simp only [shellOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,highOK_iff]
  constructor
  · rintro (h|⟨⟨e,h⟩,l⟩)
    · exact .high h
    have eq : t=([0,1,2]++t.1.drop 3,t.2) := Prod.ext e rfl
    rw [eq]
    rcases l with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
    · rw [r];exact .root l h
    · rw [r];exact .node l h
    · exact .mixed l r h
  · intro h
    cases h with
    | high a => exact .inl a
    | root l a => exact .inr ⟨⟨rfl,a⟩,.inl ⟨l,rfl⟩⟩
    | node l a => exact .inr ⟨⟨rfl,a⟩,.inr (.inl ⟨l,rfl⟩)⟩
    | mixed l r a => exact .inr ⟨⟨rfl,a⟩,.inr (.inr ⟨l,r⟩)⟩

def isolatedOK (D : Pat) : Bool := D.all shellOK

theorem isolatedOK_iff : isolatedOK D=true ↔ Isolated D := by
  simp only [isolatedOK,List.all_eq_true,shellOK_iff,Isolated]

theorem peel (v : Valid P) : base++P.drop 2=P := by
  obtain ⟨D,rfl⟩ := v.starts
  rfl

theorem omega_valid (v : Valid (base++D)) (l : 0<D.length) :
    Valid (omegaPointer D) := by
  have h : 3<(base++D).length+1 := by simp [base];omega
  exact valid_snoc v (RawNodeProjection.node_row h.le (.inr ⟨le_rfl,h⟩))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.stableOK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.highOK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.shellOK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.isolatedOK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.peel
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_valid

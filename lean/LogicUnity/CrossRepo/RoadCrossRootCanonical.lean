import LogicUnity.CrossRepo.RoadCrossRootTotal
import LogicUnity.CrossRepo.PointerCoverNormalIso
import LogicUnity.CrossRepo.BOPathSuccessorCanonical

/-!
# The least root and least path code for every Mixed rank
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

theorem stage_grade (g : Jumps T F) (l : p.legal) : lastStage (form p)=p.grade-1 := by
  have r (n : ℕ) := lastStage_iff g (form_printable l) (form_data g p).1 n
  simp only [(form_data g p).2.2] at r
  have a := (r (p.grade-1)).mpr (Four.upper g p.shape
    (show p.grade≤p.grade-1+1 by omega))
  have t := (r _).mp (le_refl _)
  have v := le_of_not_gt fun h=>t.not_gt (Mixed.above g p h)
  omega

theorem stage_depth (g : Jumps T F) (l : p.legal) :
    lastStage (form p)=(Mixed.Normal.canonical p).depth :=
  (stage_grade g l).trans (canonical_depth l).symm

def reducePath (T : ℕ → Pat) (ij : ℕ×ℕ) :=
  (ij.1,Successor.canon (family T ij.1) ij.2)

def FirstName (T : ℕ → Pat) (ij : ℕ×ℕ) (x : O) :=
  denotes T ij x ∧ ∀ kl, denotes T kl x → ij.1≤kl.1 ∧ (ij.1=kl.1 → ij.2≤kl.2)

variable {ij kl : ℕ×ℕ}

theorem FirstName.unique (p : FirstName T ij x) (q : FirstName T kl x) : ij=kl := by
  obtain ⟨a,b⟩ := p.2 _ q.1
  obtain ⟨c,d⟩ := q.2 _ p.1
  have e := le_antisymm a c
  exact Prod.ext e (le_antisymm (b e) (d e.symm))

theorem reducePath_first (g : Jumps T F) (p : denotes T ij x)
    (l : ∀ n, (∃ c, denotes T (n,c) x) ↔ ij.1≤n) :
    FirstName T (reducePath T ij) x := by
  have h := (dataAt g ij.1).1.least_canon p
  refine ⟨h.1,?_⟩
  rintro ⟨n,c⟩ k
  refine ⟨(l n).mp ⟨c,k⟩,?_⟩
  change ij.1=n → _
  rintro rfl
  exact h.2 _ k

def canonicalName (g : Jumps T F) (P : Pat) :=
  (mixedName g P).map (reducePath T)

theorem canonicalName_total (g : Jumps T F) (l : p.legal) :
    ∃ ij, canonicalName g (p.tape T)=some ij ∧ FirstName T ij (p.rank F) ∧
      ij.1=(Mixed.Normal.canonical p).depth := by
  obtain ⟨ij,k,s,d⟩ := mixedName_total g l
  obtain ⟨n,e⟩ := (mixedName_iff g).mp k
  exact ⟨_,by rw [canonicalName,k];rfl,
    reducePath_first g d (transMixed_first g e (Mixed.literal g p l).2),
    s.trans (stage_depth g l)⟩

theorem canonicalName_spec (g : Jumps T F) (e : canonicalName g P=some ij) :
    Valid P ∧ accepts T ij=true ∧ ∃ x, HasRankRaw P x ∧ FirstName T ij x ∧ x<height F := by
  obtain ⟨j,r,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨v,_,x,t,d,h,l,_⟩ := mixedName_spec g r
  have w := reducePath_first g d l
  exact ⟨v,(domain g _).mpr ⟨_,w.1⟩,_,t,w,h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.stage_grade
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.stage_depth
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.FirstName.unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reducePath_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.canonicalName_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.canonicalName_spec

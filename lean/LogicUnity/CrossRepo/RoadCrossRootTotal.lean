import LogicUnity.CrossRepo.RoadCrossRootLeastRoot

/-!
# A total tape-to-name function and a decision procedure at the epsilon base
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

variable {ij kl : ℕ×ℕ}

def recognized (T : ℕ → Pat) (P : Pat) := (Mixed.Normal.describe (T 5) P).isSome

theorem can_finish (g : Jumps T F) (k : recognized T P=true) :
    ∃ n, (transMixed T n P).isSome=true := by
  obtain ⟨n,j,s⟩ := (transMixed_domain g).mpr k
  exact ⟨n,Option.isSome_iff_exists.mpr ⟨j,s⟩⟩

/-- The termination proof is erased and no ordinal function is an input. -/
def finishWith (T : ℕ → Pat) (P : Pat)
    (term : recognized T P=true → ∃ n, (transMixed T n P).isSome=true) : Option (ℕ×ℕ) :=
  if k : recognized T P=true then transMixed T (Nat.find (term k)) P else none

def mixedName (g : Jumps T F) (P : Pat) := finishWith T P (can_finish g)

theorem mixedName_iff (g : Jumps T F) : mixedName g P=some ij ↔
    ∃ k, transMixed T k P=some ij := by
  unfold mixedName finishWith
  split
  next h =>
    refine ⟨fun e=>⟨_,e⟩,?_⟩
    rintro ⟨k,e⟩
    let n := Nat.find (can_finish g h)
    obtain ⟨j,c⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (can_finish g h))
    have eq : some j = some ij := (transMixed_mono (le_max_left n k) c).symm.trans
      (transMixed_mono (le_max_right n k) e)
    exact c.trans eq
  next h =>
    exact ⟨fun e=>(by cases e),fun ⟨k,e⟩=>(h ((transMixed_domain g).mp ⟨k,ij,e⟩)).elim⟩

theorem mixedName_domain (g : Jumps T F) :
    (mixedName g P).isSome=true ↔ recognized T P=true := by
  rw [Option.isSome_iff_exists]
  simp only [mixedName_iff]
  exact exists_comm.trans (transMixed_domain g)

theorem mixedName_spec (g : Jumps T F) (e : mixedName g P=some ij) :
    Valid P ∧ accepts T ij=true ∧ ∃ x, HasRankRaw P x ∧ denotes T ij x ∧ x<height F ∧
      (∀ n, (∃ c, denotes T (n,c) x) ↔ ij.1≤n) ∧
      ∀ kl y, denotes T kl y → (cmpName T kl ij).Compares y x := by
  obtain ⟨k,w⟩ := (mixedName_iff g).mp e
  obtain ⟨a,v,x,r,t,l⟩ := transMixed_sound g w
  exact ⟨v,a,x,r,t,l,transMixed_first g w r,fun kl y p=>transMixed_cmp g w r p⟩

theorem mixedName_total (g : Jumps T F) (p₀ : p.legal) :
    ∃ ij, mixedName g (p.tape T)=some ij ∧ ij.1=lastStage (form p) ∧ denotes T ij (p.rank F) := by
  obtain ⟨k,ij,r,a,v⟩ := transMixed_total g p₀
  exact ⟨ij,(mixedName_iff g).mpr ⟨k,r⟩,a,v⟩

theorem mixedName_rank (g : Jumps T F) (e : mixedName g P=some ij) (r : HasRankRaw P x) :
    denotes T ij x := by
  obtain ⟨_,_,_,t,d,_⟩ := mixedName_spec g e
  rwa [hasRankRaw_unique t r] at d

theorem mixedName_eq (g : Jumps T F) (e : mixedName g P=some ij) (f : mixedName g X=some kl)
    (r : HasRankRaw P x) (s : HasRankRaw X y) : ij=kl ↔ x=y := by
  have a := mixedName_rank g e r
  have b := mixedName_rank g f s
  constructor
  · rintro rfl
    exact le_antisymm (le_of_not_gt fun h=>lt_irrefl x ((comparison g a a).mp
      ((comparison g b a).mpr h))) (le_of_not_gt fun h=>lt_irrefl x ((comparison g a a).mp
      ((comparison g a b).mpr h)))
  intro d
  obtain ⟨k,p⟩ := (mixedName_iff g).mp e
  obtain ⟨l,q⟩ := (mixedName_iff g).mp f
  obtain ⟨u,w,c⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨v,z,t⟩ := Option.bind_eq_some_iff.mp q
  obtain rfl := (Mixed.Normal.describe_iff g g w z r s).mpr d
  exact Trial.Hits.unique (p:=translateExpr T u) ⟨k,c⟩ ⟨l,t⟩

def qiName (P : Pat) := finishWith epsStep P (can_finish epsilon_jump)

theorem qiName_iff : qiName P=some ij ↔ ∃ k, transMixed epsStep k P=some ij :=
  mixedName_iff epsilon_jump

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.can_finish
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixedName_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiName_iff

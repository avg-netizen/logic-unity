import LogicUnity.CrossRepo.RoadCrossRootCanonical

/-!
# A cofinal order embedding, cofinal even at each exact first root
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

def codeName (g : Jumps T F) (p : Mixed.Normal.Code (T 5)) : ℕ×ℕ :=
  (canonicalName g p.val).getD (0,0)

theorem codeName_spec (g : Jumps T F) (p : Mixed.Normal.Code (T 5)) :
    FirstName T (codeName g p) (Mixed.Normal.value F p) ∧
      (codeName g p).1=(unpack p).depth := by
  obtain ⟨l,k,f⟩ := unpack_data g p
  obtain ⟨ij,u,v,t⟩ := canonicalName_total g l
  rw [k] at u
  rw [f] at t
  rw [codeName,u]
  exact ⟨v,t⟩

theorem codeName_before (g : Jumps T F) (p q : Mixed.Normal.Code (T 5)) :
    ltName T (codeName g p) (codeName g q)=true ↔ Mixed.Normal.before p q :=
  (comparison g (codeName_spec g p).1.1 (codeName_spec g q).1.1).trans (before_iff g p q).symm

theorem codeName_injective (g : Jumps T F) : Function.Injective (codeName g) := by
  intro p q e
  have t := (codeName_spec g p).1.1
  rw [e] at t
  exact value_injective g (Successor.Names.unique t (codeName_spec g q).1.1)

def codeEmbedding (g : Jumps T F) :
    Mixed.Normal.before (B:=T 5) ↪r (fun i j=>ltName T i j=true) where
  toFun := codeName g
  inj' := codeName_injective g
  map_rel_iff' := codeName_before g _ _

theorem codeName_cofinal_at (g : Jumps T F) (l : x < ceilingAt (stage F n)) :
    ∃ p : Mixed.Normal.Code (T 5), (codeName g p).1=n ∧ x<Mixed.Normal.value F p := by
  rcases n with _|n
  · obtain ⟨p,b,w⟩ := (cofinal_bound g x 0).mp l
    exact ⟨p,(codeName_spec g p).2.trans (Nat.eq_zero_of_le_zero b.depth),w⟩
  have h := max_lt l (ceiling_strict g (Nat.lt_succ_self n))
  obtain ⟨p,b,w⟩ := (cofinal_bound g _ (n+1)).mp h
  obtain ⟨t,d⟩ := codeName_spec g p
  refine ⟨p,le_antisymm (d.trans_le b.depth) ?_,(le_max_left ..).trans_lt w⟩
  by_contra! u
  have m := (ceiling_strict g).monotone (Nat.le_of_lt_succ u)
  have v := (named (dataAt g (codeName g p).1).2).mp
    (show ∃ j, Successor.names (family T (codeName g p).1) j (Mixed.Normal.value F p)
      from ⟨_,t.1⟩)
  exact ((le_max_right ..).trans_lt w).not_ge (v.le.trans m)

theorem exact_root_cofinal (g : Jumps T F) {ij : ℕ×ℕ} (h : accepts T ij=true) :
    ∃ p : Mixed.Normal.Code (T 5), (codeName g p).1=ij.1 ∧ ltName T ij (codeName g p)=true := by
  obtain ⟨x,d⟩ := (domain g ij).mp h
  obtain ⟨p,u,l⟩ := codeName_cofinal_at g (Successor.Names.lt d (dataAt g ij.1).2)
  exact ⟨_,u,(comparison g d (codeName_spec g p).1.1).mpr l⟩

def qiCodeName (p : QiCode) : ℕ×ℕ :=
  ((qiName p.val).map (reducePath epsStep)).getD (0,0)

theorem qiCodeName_spec (p : QiCode) :
    accepts epsStep (qiCodeName p)=true ∧ (qiCodeName p).1=(unpack p).depth :=
  ⟨(domain epsilon_jump _).mpr ⟨_,(codeName_spec epsilon_jump p).1.1⟩,
    (codeName_spec epsilon_jump p).2⟩

theorem qiCodeName_order (p q : QiCode) :
    ltName epsStep (qiCodeName p) (qiCodeName q)=true ↔ Mixed.Normal.before p q :=
  codeName_before epsilon_jump _ _

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.codeName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.codeName_before
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.codeName_injective
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.codeName_cofinal_at
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exact_root_cofinal
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiCodeName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiCodeName_order

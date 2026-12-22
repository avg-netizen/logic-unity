import LogicUnity.CrossRepo.RoadCrossRootBlockOps

/-!
# Indexed epsilon iteration on two named linked blocks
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

def blockFixed (i : ℕ×ℕ) := (qiExp i).any fun j=>decide (cmpName epsStep j i=.eq)

def blockSmall (i : ℕ×ℕ) :=
  accepts epsStep i && ltName epsStep i (qiNote 0 indexBound)

def emitIndex (u v : Label) : Trial Label :=
  if blockFixed u.2 && blockSmall v.2 then
    (indexTrial epsStep u.2).thenDo fun i=>
      (addTrial epsStep i v.2).thenDo fun j=>
        (epsilonTrial epsStep j).thenDo fun k=>
          ret (u.1++placed epsStep v.1 (slot u.1),k)
  else Trial.fail _

theorem ValueBlock.index (p : ValueBlock U ij (ε_ a)) (q : ValueBlock V kl y) (r : y<(ω:O)^ω) :
    Generates (emitIndex (U,ij) (V,kl)) (U++placed epsStep V (slot U)) (ε_ (a+y)) := by
  have l := index_inside le_rfl p.bound
  have h : blockFixed ij=true := (fixedGuard_iff epsilon_jump).mpr ⟨_,p.name,l⟩
  have t : blockSmall kl=true := (indexGuard_iff epsilon_jump).mpr ⟨_,q.name,r⟩
  obtain ⟨_,s,b⟩ := indexTrial_hits epsilon_jump p.name l
  obtain ⟨_,w,_,d⟩ := addTrial_hits epsilon_jump b q.name
  have m := isPrincipal_add_omega0_opow _ l r
  obtain ⟨k,e,u⟩ := epsilonTrial_hits epsilon_jump d m
  refine ⟨k,?_,epsilon_add p.block q.block,u,base_step.normal.strictMono m⟩
  rw [emitIndex,if_pos (Bool.and_eq_true_iff.mpr ⟨h,t⟩)]
  exact s.next (w.next (e.next (ret_hits _)))

theorem qi_same (p : denotes epsStep ij x) (q : denotes epsStep ij y) : x=y :=
  (equal_names epsilon_jump p q).mp ((equal_names epsilon_jump p p).mpr rfl)

theorem emitIndex_ok (p : ValueBlock U ij x) (q : ValueBlock V kl y) :
    Trust (emitIndex (U,ij) (V,kl)) := by
  by_cases e : (blockFixed ij && blockSmall kl)=true
  · obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨a,h,_⟩ := (fixedGuard_iff epsilon_jump (ij:=ij)).mp s
    obtain ⟨b,k,m⟩ := (indexGuard_iff epsilon_jump (ij:=kl)).mp t
    obtain rfl := qi_same p.name h
    obtain rfl := qi_same q.name k
    exact (p.index q m).trust
  intro W j h
  rw [emitIndex,if_neg e] at h
  exact h.impossible.elim

def joinBlocks (n : ℕ) (u v : Label) : Trial Label :=
  match n with
  | 0 => emitMul u v
  | 1 => if 0<u.1.length then emitPow false u v else Trial.fail _
  | 2 => if 0<u.1.length then emitPow true u u else Trial.fail _
  | 3 => if 0<u.1.length then emitNext u else Trial.fail _
  | _ => emitIndex u v

theorem trust_fail : Trust (Trial.fail _) := fun _ _ h=>h.impossible.elim

theorem joinBlocks_ok (p : ValueBlock U ij x) (q : ValueBlock V kl y) (n : ℕ) :
    Trust (joinBlocks n (U,ij) (V,kl)) := by
  match n with
  | 0 => exact (p.mul q).trust
  | 1 =>
    rw [joinBlocks]
    split
    · exact (p.pow q (by assumption) false (by simp)).trust
    · exact trust_fail
  | 2 =>
    rw [joinBlocks]
    split
    · exact (p.pow p (by assumption) true (fun _=>rfl)).trust
    · exact trust_fail
  | 3 =>
    rw [joinBlocks]
    split
    · exact (p.next (by assumption)).trust
    · exact trust_fail
  | _+4 => exact emitIndex_ok p q

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ValueBlock.index
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qi_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.emitIndex_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.trust_fail
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.joinBlocks_ok

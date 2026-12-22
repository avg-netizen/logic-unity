import LogicUnity.CrossRepo.RoadCrossRootAssemblyRules

/-!
# The domain of the composite search as a closure on raw tapes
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

inductive CompositeInput : Pat → Prop
  | old {P : Pat} (c : Covered epsStep P) : CompositeInput P
  | pure {P : Pat} (v : Valid P) (q : RawNodeProjection.Pure P) : CompositeInput P
  | block {U : Pat} {x : O} (p : Assembled U x) : CompositeInput (stem++U)
  | add {U D : Pat} (u : CompositeInput U) (v : CompositeInput (base++D))
      (s : Stable U) (h : Isolated D) : CompositeInput (inflate U D)
  | times {D : Pat} (u : CompositeInput (base++D)) (s : Stable (base++D))
      (h : Isolated D) (l : 0<D.length) : CompositeInput (omegaPointer D)
  | back {P Q : Pat} (q : CompositeInput Q) (v : Valid P) (w : Unary P Q) : CompositeInput P

theorem Labels.start (p : Labels (rawStart i) P) : ∃ j, composite.Builds (P,j) := by
  obtain ⟨j,h,_⟩ := p
  exact ⟨j,.leaf (i:=i) h⟩

theorem Labels.join (u : composite.Builds (U,ij)) (v : composite.Builds (V,kl))
    (h : Labels (rawJoin n (U,ij) (V,kl)) P) : ∃ j, composite.Builds (P,j) := by
  obtain ⟨j,t,_⟩ := h
  exact ⟨j,.join (i:=n) u v t⟩

theorem CompositeInput.complete (h : CompositeInput P) : ∃ j, composite.Builds (P,j) := by
  induction h with
  | old c => exact (rawStart_old c).start
  | pure v q => exact (rawStart_pure v q).start
  | block p => exact (rawStart_assembled p).start
  | add _ _ s h p q =>
    obtain ⟨i,u⟩ := p
    obtain ⟨j,v⟩ := q
    exact Labels.join u v ((composite_ok u).add (composite_ok v) s h)
  | times _ s h l p =>
    obtain ⟨i,u⟩ := p
    exact Labels.join u u ((composite_ok u).times s h l _)
  | back _ v w p =>
    obtain ⟨i,u⟩ := p
    exact Labels.join u u ((composite_ok u).back v w _)

theorem rawStart_inv {l : Label} (h : Hits (rawStart i) l) : CompositeInput l.1 := by
  rw [rawStart] at h
  split at h
  · obtain ⟨k,⟨n,t⟩,w⟩ := h.split
    obtain rfl := (ret_hits _).unique w
    exact .old (transPlus_covered (fuel:=n) t)
  · split at h
    next e =>
      obtain rfl := (ret_hits _).unique h
      obtain ⟨v,p⟩ := pureOK_iff.mp e
      exact .pure v p
    exact h.impossible.elim
  obtain ⟨k,t,w⟩ := h.split
  obtain rfl := (ret_hits _).unique w
  obtain ⟨x,p⟩ := blocks_domain.mp ⟨_,t⟩
  exact .block p

theorem attachTape_inv {l : Label} (h : Hits (attachTape P h₁) l) : l.1=P := by
  obtain ⟨_,_,t⟩ := h.split
  obtain rfl := (ret_hits _).unique t
  rfl

theorem rawJoin_inv {u v w : Label} (a : Valid u.1) (b : Valid v.1)
    (p : CompositeInput u.1) (q : CompositeInput v.1)
    (h : Hits (rawJoin i u v) w) : CompositeInput w.1 := by
  rw [rawJoin.eq_def] at h
  split at h
  · split at h
    next t =>
      obtain ⟨s,d⟩ := Bool.and_eq_true_iff.mp t
      rw [attachTape_inv h]
      exact .add p (by rwa [peel b]) ((stableOK_iff a).mp s) (isolatedOK_iff.mp d)
    exact h.impossible.elim
  · split at h
    next t =>
      obtain ⟨r,l⟩ := Bool.and_eq_true_iff.mp t
      obtain ⟨s,d⟩ := Bool.and_eq_true_iff.mp r
      rw [attachTape_inv h]
      exact .times (by rwa [peel b]) (by rw [peel b];exact (stableOK_iff b).mp s)
        (isolatedOK_iff.mp d) (of_decide_eq_true l)
    exact h.impossible.elim
  dsimp only at h
  split at h
  next t =>
    obtain ⟨r,k⟩ := Bool.and_eq_true_iff.mp t
    rw [attachTape_inv h]
    exact .back q (valid_iff_syntax.mpr r) (of_decide_eq_true k)
  exact h.impossible.elim

theorem composite_inv {l : Label} (h : composite.Builds l) : CompositeInput l.1 := by
  induction h with
  | @leaf i v p => exact rawStart_inv (i:=i) p
  | @join i u v w a b t p q =>
    exact rawJoin_inv (i:=i) (composite_ok a).valid (composite_ok b).valid p q t

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Labels.start
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Labels.join
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.CompositeInput.complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rawStart_inv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.attachTape_inv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rawJoin_inv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.composite_inv

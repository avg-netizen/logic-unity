import LogicUnity.CrossRepo.RoadCrossRootAssembly

/-!
# A common input language for the raw translator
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

structure Stamped (P : Pat) (i : ℕ×ℕ) : Prop where
  valid : Valid P
  value : ∃ x, HasRankRaw P x ∧ denotes epsStep i x

def Labels (s : Trial Label) (P : Pat) := ∃ i, Hits s (P,i) ∧ Stamped P i

def SafeLabels (s : Trial Label) := ∀ ⦃P i⦄, Hits s (P,i) → Stamped P i

theorem Labels.safe (p : Labels s₁ P) : SafeLabels s₁ := by
  obtain ⟨i,h,w⟩ := p
  intro Q j e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h.unique e)
  exact w

theorem safe_fail : SafeLabels (Trial.fail _) := fun _ _ h=>h.impossible.elim

def attachTape (P : Pat) (s : Trial (ℕ×ℕ)) : Trial Label :=
  s.thenDo fun i=>ret (P,i)

theorem Translated.attach (p : Translated epsStep P h₁) : Labels (attachTape P h₁) P := by
  obtain ⟨v,x,i,r,t,q⟩ := p
  exact ⟨_,t.next (ret_hits _),v,x,r,q⟩

theorem Stamped.translated (p : Stamped P ij) : Translated epsStep P (ret ij) := by
  obtain ⟨x,r,q⟩ := p.value
  exact ⟨p.valid,x,ij,r,ret_hits _,q⟩

def rawStart (i : ℕ) : Trial Label :=
  let P := tapeAt i.unpair.2
  match i.unpair.1 with
  | 0 => attachTape P (rawTrial epsStep P)
  | 1 => if pureOK P then ret (P,qiPure P) else Trial.fail _
  | _ => attachTape (stem++P) (blocks.fromTape P)

theorem rawStart_ok (i : ℕ) : SafeLabels (rawStart i) := by
  rw [rawStart]
  split
  · intro P j h
    obtain ⟨k,s,t⟩ := h.split
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((ret_hits _).unique t)
    obtain ⟨n,w⟩ := s
    obtain ⟨_,v,x,p,q,_⟩ := transPlus_sound epsilon_jump (fuel:=n) w
    exact ⟨v,x,p,q⟩
  · split
    next t =>
      obtain ⟨v,q⟩ := pureOK_iff.mp t
      have r := PointerCover.Stack.score_exact v q
      exact Labels.safe ⟨_,ret_hits _,v,_,r,(pureName_spec epsilon_jump 0 v q r).2⟩
    exact safe_fail
  intro P j h
  obtain ⟨k,s,t⟩ := h.split
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((ret_hits _).unique t)
  obtain ⟨x,b⟩ := blocks_sound s
  exact ⟨b.block.root.valid,x,b.block.rank,b.name⟩

theorem rawStart_old (p : Covered epsStep P) :
    Labels (rawStart (Nat.pair 0 (Encodable.encode P))) P := by
  simpa [rawStart,Nat.unpair_pair,tapeAt] using (p.total epsilon_jump).attach

theorem rawStart_pure (v : Valid P) (q : RawNodeProjection.Pure P) :
    Labels (rawStart (Nat.pair 1 (Encodable.encode P))) P := by
  have r := PointerCover.Stack.score_exact v q
  simp only [rawStart,Nat.unpair_pair,tapeAt,Encodable.encodek,Option.getD_some,
    if_pos (pureOK_iff.mpr ⟨v,q⟩)]
  exact ⟨_,ret_hits _,v,_,r,(pureName_spec epsilon_jump 0 v q r).2⟩

theorem rawStart_assembled (p : Assembled U x) :
    Labels (rawStart (Nat.pair 2 (Encodable.encode U))) (stem++U) := by
  obtain ⟨j,t⟩ := blocks_domain.mpr ⟨_,p⟩
  obtain ⟨_,b⟩ := blocks_sound t
  simp only [rawStart,Nat.unpair_pair,tapeAt,Encodable.encodek,Option.getD_some]
  exact ⟨_,t.next (ret_hits _),b.block.root.valid,_,b.block.rank,b.name⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Labels.safe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.safe_fail
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Translated.attach
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Stamped.translated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rawStart_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rawStart_old
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rawStart_pure
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rawStart_assembled

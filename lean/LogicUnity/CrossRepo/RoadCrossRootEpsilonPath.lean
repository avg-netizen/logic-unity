import LogicUnity.CrossRepo.RoadCrossRootPowerStep

/-!
# A repeated epsilon instruction inside the fixed prefix

The rank epsilon zero occurs at a literal prefix before a transient
step. Keeping that prefix allows the next epsilon instruction to repeat.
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

def rootZero : Pat := ready atomRows++[BOGainLimit.rooted 6]

theorem rootZero_front : fronted rootZero := ⟨_,rfl⟩

theorem blockOfPrefix (q : Block B b) (p : U<+:B) : ∃ z, Block U z := by
  obtain ⟨V,rfl⟩ := p
  have h := q.root.reached (reach_pre q.root ((List.prefix_append_right_inj _).mpr
    (List.prefix_append U V)) (by simp;omega))
  obtain ⟨z,t⟩ := h.ranked
  exact ⟨_,(Linked.cat.mp q.linked).1,h,t⟩

theorem rootZero_block : Block rootZero ε₀ := by
  obtain ⟨x,h⟩ := blockOfPrefix (U:=rootZero) factor_block ⟨[([5,6,7,8],1),nodeRow 6 8],rfl⟩
  have r : HasRankRaw (stem++rootZero) ε₀ :=
    .trans (by decide) (by decide) firstEpsilon_block.rank
  rw [hasRankRaw_unique h.rank r] at h
  exact h

def clips : Pat → List ℕ → Option Pat
  | P,[] => some P
  | P,k::ks => if 2≤k then (rawStep (P.take k) 0).bind fun Q=>clips Q ks else none

theorem clips_reach {ks : List ℕ} (p : Root P) (h : clips P ks=some Q) :
    Reaches P Q := by
  induction ks generalizing P with
  | nil =>
    obtain rfl : P=Q := Option.some.inj h
    exact .refl _
  | cons k ks ih =>
    rw [clips] at h
    split at h
    next t =>
      obtain ⟨R,e,q⟩ := Option.bind_eq_some_iff.mp h
      have v := reach_pre p (List.take_prefix k P) (by rw [List.length_take];exact le_min t p.valid.base_len)
      have w := v.trans (Reaches.call ⟨0,e⟩)
      exact w.trans (ih (p.reached w) q)
    contradiction

def fixedPair : Pat := rootZero++[stub 7,nodeRow 7 8,nodeRow 8 9]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem fixedPair_walk : clips (stem++factorRows) [7,7,7,7,7,8,9]=some (stem++fixedPair) := by
  decide

theorem fixedPair_place : InPlace factorRows fixedPair := by
  have w := clips_reach factor_block.root fixedPair_walk
  have h : Linked fixedPair := by
    intro r m
    exact formOK_iff.mp (List.all_eq_true.mp (show fixedPair.all formOK=true by decide) r m)
  exact inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _) h w

def finitePowerBlocks (k : ℕ) := RawTransientClosure.copies 4 atomRows k

theorem finitePowerBlocks_rank (k : ℕ) :
    Block (finitePowerBlocks k) ((ω:O)^(k:O)) := by
  have p := (full_atom.repeated k).block
  rwa [one_mul] at p

theorem power_copies (k : ℕ) :
    rootZero++placed epsStep (finitePowerBlocks k) (slot rootZero)=
    Product.sequence (ready rootZero) [nodeRow 7 8] (k+1) := by
  rw [place_at]
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : finitePowerBlocks (k+1) = finitePowerBlocks k ++ [nodeRow 3 (slot (finitePowerBlocks k))] := by
      have b : slot (finitePowerBlocks k)=4+k := by
        simp [slot_eq,finitePowerBlocks,copies_len,atomRows]
      rw [b,finitePowerBlocks,finitePowerBlocks,RawTransientClosure.copies]
      change _ ++ Above.liftAt 4 (1*k) [nodeRow 3 4]=_
      rw [one_mul,lift_row (by decide) (by decide) (by decide)]
      rfl
    rw [a,show slot (finitePowerBlocks k)=(stem++finitePowerBlocks k).length+1 from rfl,layer_node (by simp) le_rfl,ih]
    have b : slot (Product.sequence (ready rootZero) [nodeRow 7 8] (k+1))=8+(k+1) := by
      rw [sequence_slot];simp; rfl
    rw [show (stem++Product.sequence (ready rootZero) [nodeRow 7 8] (k+1)).length+1=8+(k+1) from b,sequence_step _ _ (k+1)]
    change _ ++ [nodeRow 7 _]=_ ++ Above.liftAt 8 (1*(k+1)) [nodeRow 7 8]
    rw [one_mul,lift_row (by decide) (by decide) (by decide)]
    rfl

theorem fixedPair_covers (k : ℕ) :
    InPlace factorRows (rootZero++placed epsStep (finitePowerBlocks k) (slot rootZero)) := by
  rw [power_copies]
  refine fixedPair_place.trans (inplace_close (U:=ready rootZero) (V:=[nodeRow 7 8])
    rootZero_block.next (by decide) (by decide) k ?_)
  exact .pre (sequence_mono (Nat.lt_two_pow_self (n:=k+1)).le) (.refl _)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rootZero_front
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.blockOfPrefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rootZero_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.clips_reach
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixedPair_walk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixedPair_place
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.finitePowerBlocks_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.power_copies
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixedPair_covers

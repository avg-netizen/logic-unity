import LogicUnity.CrossRepo.RoadCrossRootTreeSearch

/-!
# Finite block assemblies have a single verified translator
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

def blockStart (i : ℕ) : Trial Label :=
  let U := tapeAt i.unpair.2
  if i.unpair.1=0 then pureBlock U else pathBlock U

def blocks : Machine := ⟨blockStart,joinBlocks⟩

def Assembled (U : Pat) (x : O) :=
  ∃ ij, blocks.Builds (U,ij) ∧ ValueBlock U ij x

theorem blocks_ok {l : Label} (h : blocks.Builds l) : ∃ x, ValueBlock l.1 l.2 x := by
  induction h with
  | @leaf i v p =>
    obtain ⟨U,j⟩ := v
    change Hits (blockStart i) _ at p
    rw [blockStart] at p
    split at p
    · exact pureBlock_ok _ p
    · exact pathBlock_ok _ p
  | @join i u v w _ _ h p q =>
    obtain ⟨x,b⟩ := p
    obtain ⟨y,c⟩ := q
    exact joinBlocks_ok b c i h

theorem Assembled.block (p : Assembled U x) : Block U x := by
  obtain ⟨_,_,a⟩ := p
  exact a.block

theorem Assembled.bound (p : Assembled U x) : x<powerLimit := by
  obtain ⟨_,_,a⟩ := p
  exact a.bound

theorem Assembled.pure (u : Linked U) (v : Valid (stem++U))
    (q : RawNodeProjection.Pure (stem++U)) (r : HasRankRaw (stem++U) x) : Assembled U x := by
  obtain ⟨i,h,w⟩ := pureBlock_hits u v q r
  refine ⟨i,.leaf (i:=Nat.pair 0 (Encodable.encode U)) ?_,w⟩
  simpa [blocks,blockStart,Nat.unpair_pair,tapeAt] using h

theorem Assembled.path (u : Linked U) (v : Reaches (family epsStep n) (stem++U))
    (r : HasRankRaw (stem++U) x) (l : x<powerLimit) : Assembled U x := by
  obtain ⟨i,h,w⟩ := pathBlock_hits u v r l
  refine ⟨i,.leaf (i:=Nat.pair 1 (Encodable.encode U)) ?_,w⟩
  simpa [blocks,blockStart,Nat.unpair_pair,tapeAt] using h

theorem Assembled.join (p : Assembled U x) (q : Assembled V y) (n : ℕ)
    (h : ∀ ⦃i j⦄, ValueBlock U i x → ValueBlock V j y →
      Generates (joinBlocks n (U,i) (V,j)) W z) : Assembled W z := by
  obtain ⟨i,u,b⟩ := p
  obtain ⟨j,v,c⟩ := q
  obtain ⟨k,e,f⟩ := h b c
  exact ⟨k,.join (i:=n) u v e,f⟩

theorem Assembled.mul (p : Assembled U x) (q : Assembled V y) : Assembled (product U V) (x*y) :=
  p.join q 0 fun _ _ u v=>u.mul v

theorem Assembled.pow (p : Assembled U x) (q : Assembled V y) (l : 0<U.length) :
    Assembled (layer 1 U V) (x^y) := by
  refine p.join q 1 ?_
  intro i j u v
  rw [joinBlocks,if_pos l]
  exact u.pow v l false (by simp)

theorem Assembled.diag (p : Assembled U x) (l : 0<U.length) :
    Assembled (ready U) (x^x) := by
  refine p.join p 2 ?_
  intro i j u _
  rw [joinBlocks,if_pos l]
  exact u.pow u l true (fun _=>rfl)

theorem Assembled.next (p : Assembled U x) (l : 0<U.length) :
    Assembled (Product.advance U) (endHeight x) := by
  refine p.join p 3 ?_
  intro i j u _
  rw [joinBlocks,if_pos l]
  exact u.next l

theorem Assembled.index (p : Assembled U (ε_ a)) (q : Assembled V y) (r : y<(ω:O)^ω) :
    Assembled (U++placed epsStep V (slot U)) (ε_ (a+y)) :=
  p.join q 4 fun _ _ u v=>u.index v r

theorem blocks_domain : (∃ j, Hits (blocks.fromTape U) j) ↔ ∃ x, Assembled U x := by
  rw [Machine.fromTape_iff]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨x,p⟩ := blocks_ok h
    exact ⟨x,j,h,p⟩
  rintro ⟨_,j,h,_⟩
  exact ⟨_,h⟩

theorem blocks_sound (h : Hits (blocks.fromTape U) ij) : ∃ x, ValueBlock U ij x :=
  blocks_ok (Machine.fromTape_ok h)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.blocks_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.bound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.pure
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.path
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.join
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.mul
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.pow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.diag
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.index
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.blocks_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.blocks_sound

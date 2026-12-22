import LogicUnity.CrossRepo.RoadCrossRootEpsilonPath

/-!
# A computable supply of small and epsilon labels

The second branch inscribes an epsilon index at the original epsilon-zero
prefix. It issues a label only if the resulting block is itself named.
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

def epsilonBody (ds : Digits) := emitDigits epsStep rootZero ds

theorem epsilonBody_front (ds : Digits) : fronted (epsilonBody ds) :=
  List.IsPrefix.trans rootZero_front (digit_prefix ..)

theorem epsilonBody_block (d : Fits B ds x) (h : Block B b) :
    Block (epsilonBody ds) (ε_ x) ∧
    InPlace (rootZero++placed epsStep B (slot rootZero)) (Product.advance (epsilonBody ds)) := by
  obtain ⟨q,r⟩ := d.spare base_step rootZero_block (by decide) h
  rw [zero_add] at q
  refine ⟨q,?_⟩
  have e (U : Pat) : Product.advance U=U++epsStep (slot U) := by
    simp only [Product.advance,closeAt,slot_add,List.length_singleton,epsStep,
      List.append_assoc,List.cons_append,List.nil_append]
  rw [e];exact r

def standardLetters (g : Jumps T F) (c : ℕ) : Trial Label :=
  let i := c.unpair.2
  if c.unpair.1=0 then
    ret ((smallAt i).1,noteName g 0 (smallAt i).2)
  else
    let rs := unpackTerms i
    if checkTerms factorRows rs then
      let U := epsilonBody (parseTerms rs)
      (childTrial T U).thenDo fun j=>ret (U,j)
    else Trial.fail _

theorem standardLetters_ok (g : Jumps T F) : CorrectLetters T (standardLetters g) := by
  intro c v p
  unfold standardLetters at p
  dsimp only at p
  split at p
  · obtain rfl := (ret_hits _).unique p
    exact ⟨_,small_desc _,(noteName_spec g _ _).2⟩
  split at p
  next h =>
    obtain ⟨_,q,p⟩ := p.split
    obtain rfl := (ret_hits _).unique p
    obtain ⟨x,d,_⟩ := terms_ok factor_block h
    have b := (epsilonBody_block d factor_block).1
    exact ⟨ε_ x,by rw [eps_range];exact b,childTrial_ok g b q⟩
  exact p.impossible.elim

theorem small_explained (g : Jumps T F) (i : ℕ) :
    Explained T (standardLetters g) (smallAt i).1 (smallAt i).2.repr := by
  exact Explained.leaf (n:=Nat.pair 0 i) (small_desc i)
    (by simp only [standardLetters,Nat.unpair_pair,if_true];exact ret_hits _) (noteName_spec g 0 _).2

theorem unit_formula (g : Jumps T F) : Formula T (standardLetters g) [] 0 :=
  (small_explained g (Nat.pair 0 0)).formula

theorem first_range (g : Jumps T F) : PowerRange T (standardLetters g) factorRows ε₀ := by
  intro x l
  obtain ⟨P,v,p,r⟩ := pure_spectrum.mpr l
  obtain ⟨c,k,d⟩ := small_available (PointerCover.Stack.score P)
  have q := small_explained g c
  rw [k,hasRankRaw_unique (PointerCover.Stack.score_exact v p) r] at q
  exact ⟨_,q,d⟩

theorem epsilon_explained (g : Jumps T F) (d : Fits factorRows ds x)
    (p : NonemptyDigits ds) (h : InPlace factorRows (Product.advance (epsilonBody ds))) :
    Explained T (standardLetters g) (epsilonBody ds) (ε_ x) := by
  have b := (epsilonBody_block d factor_block).1
  have e : InPlace (ceilingRows T 0) (initial (epsilonBody ds)) :=
    .pre (List.prefix_append ..) (h.trans (.pre (List.prefix_append ..)
      (ready_initial b (epsilonBody_front ds))))
  obtain ⟨j,_,k⟩ := atRoot_hits g (n:=0) ⟨b,e⟩
  obtain ⟨_,w⟩ := childTrial_hits k
  obtain ⟨rs,a,rfl⟩ := terms_complete factor_block d p
  refine Explained.leaf (n:=Nat.pair 1 (Encodable.encode rs))
    (by rw [eps_range];exact b) ?_ (childTrial_ok g b w)
  simp only [standardLetters,Nat.unpair_pair,unpackTerms_encode,a,if_true,
    show ¬ (1:ℕ)=0 by decide,if_false]
  exact w.next (ret_hits _)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsilonBody_front
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsilonBody_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.standardLetters_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.small_explained
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.unit_formula
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.first_range
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsilon_explained

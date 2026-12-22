import LogicUnity.CrossRepo.RoadCrossRootRecipeSearch

/-!
# Ordinary Cantor normal forms in every chain root

Transfer each exponent below epsilon zero by the small block converter.
There is no need to recover a descending walk between two such blocks.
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

theorem Fits.liftTo (d : Fits X ds a) (p : InPlace B X) : Fits B ds a := by
  cases d with
  | nil => exact .nil _
  | cons h q v => exact .cons h (p.trans q) v

theorem Fits.restrictTo (h : Block B b) (v : Block X x) (u : InPlace B X)
    (d : Fits B ds y) (r : NonemptyDigits ds) (l : y<x) : Fits X ds y := by
  cases d with
  | nil => exact .nil _
  | @cons _ Y z t k ds p q a =>
    have m := r (Y,k) List.mem_cons_self
    have j := Ordinal.le_mul_left z (show (0:O)<k from by exact_mod_cast m)
    exact .cons p (initial_below h v p u q (j.trans_lt (le_self_add.trans_lt l))) a

def ordinary : (o : ONote) → o.NF → Trial Digits
  | .zero,_ => ret []
  | .oadd e k t,h => (smallTrial ⟨e,h.fst⟩).thenDo fun X=>
      (ordinary t h.snd).thenDo fun ds=>ret ((X,k.val)::ds)

theorem ordinary_hits (o : ONote) (h : o.NF) :
    ∃ ds, Hits (ordinary o h) ds ∧ Fits factorRows ds o.repr ∧ NonemptyDigits ds := by
  induction o with
  | zero => exact ⟨[],ret_hits _,.nil _,by simp [NonemptyDigits]⟩
  | oadd e k t _ ih =>
    obtain ⟨ds,q,z,d⟩ := ih h.snd
    obtain ⟨m,X,w⟩ := pick_total ⟨e,h.fst⟩
    have l : Hits (smallTrial ⟨e,h.fst⟩) X := ⟨m,w⟩
    obtain ⟨p,s⟩ := pick_sound w
    have a := z.restrictTo factor_block p s.forget d h.snd'.repr_lt
    refine ⟨(X,k.val)::ds,l.next (q.next (ret_hits _)),.cons p s a,?_⟩
    intro r u
    rcases List.mem_cons.mp u with rfl|u
    · exact k.pos
    · exact d _ u

def noteTrial (T : ℕ → Pat) (n : ℕ) (f : NONote) : Trial (ℕ×ℕ) :=
  (ordinary f.val f.property).thenDo (readSum T n)

theorem noteTrial_hits (g : Jumps T F) (n : ℕ) (f : NONote) :
    ∃ ij, Hits (noteTrial T n f) ij ∧ ij.1=n ∧ denotes T ij f.repr := by
  obtain ⟨ds,k,d,_⟩ := ordinary_hits f.val f.property
  have e : InPlace (ceilingRows T n) factorRows := .pre (List.prefix_append ..) (.refl _)
  obtain ⟨i,p,r,q⟩ := readSum_hits g (d.liftTo e)
  exact ⟨i,k.next p,r,q⟩

def noteName (g : Jumps T F) (n : ℕ) (f : NONote) : ℕ×ℕ :=
  finishTrial (noteTrial T n f) (by
    obtain ⟨_,h,_⟩ := noteTrial_hits g n f
    exact h.live)

theorem noteName_spec (g : Jumps T F) (n : ℕ) (f : NONote) :
    (noteName g n f).1=n ∧ denotes T (noteName g n f) f.repr := by
  obtain ⟨_,k,q,r⟩ := noteTrial_hits g n f
  rw [noteName,k.done]
  exact ⟨q,r⟩

def pureName (g : Jumps T F) (n : ℕ) (P : Pat) := noteName g n (PointerCover.Stack.score P)

theorem pureName_spec (g : Jumps T F) (n : ℕ) (v : Valid P) (p : RawNodeProjection.Pure P)
    (r : HasRankRaw P x) : (pureName g n P).1=n ∧ denotes T (pureName g n P) x := by
  rw [←hasRankRaw_unique (PointerCover.Stack.score_exact v p) r]
  exact noteName_spec g n _

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.liftTo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.restrictTo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ordinary_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.noteTrial_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.noteName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pureName_spec

import LogicUnity.CrossRepo.RoadCrossRootPowerLimit

/-!
# Searching the graph of base-omega exponentiation

The same finite certificates can be searched in either direction. No
enumeration assumes a proof that the tested entry eventually succeeds.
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

def dovetail {ι : Type} (s : ℕ → Trial ι) : Trial ι :=
  let test := fun c : ℕ×ℕ=>((s c.1).run c.2).isSome
  (⟨search test,fun l h=>search_mono l h⟩ : Trial (ℕ×ℕ)).thenDo fun c=>s c.1

theorem dovetail_sound {ι : Type} {s : ℕ → Trial ι} {v : ι} (h : Hits (dovetail s) v) :
    ∃ c, Hits (s c) v := by
  obtain ⟨i,_,p⟩ := h.split
  exact ⟨i.1,p⟩

theorem dovetail_hits {ι : Type} {s : ℕ → Trial ι} {v : ι} (h : Hits (s n) v) :
    ∃ w, Hits (dovetail s) w := by
  obtain ⟨m,r⟩ := h
  let test := fun c : ℕ×ℕ=>((s c.1).run c.2).isSome
  have k : test (n,m)=true := Option.isSome_iff_exists.mpr ⟨_,r⟩
  obtain ⟨j,c,q⟩ := search_halts k
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp (show ((s c.1).run c.2).isSome=true from search_some q)
  exact ⟨w,Trial.Hits.next (v:=c) ⟨j,q⟩ ⟨c.2,e⟩⟩

abbrev PairName := (ℕ×ℕ) × (ℕ×ℕ)

def powerPair (T : ℕ → Pat) (A : Alphabet) (i : ℕ) : Trial PairName :=
  (buildLog T A i.unpair.1 i.unpair.2).thenDo fun u=>
    (childTrial T u.1).thenDo fun k=>ret (u.2,k)

theorem powerPair_ok (g : Jumps T F) (s : CorrectLetters T catalog) {l : PairName}
    (h : Hits (powerPair T catalog n) l) :
    ∃ x, denotes T l.1 x ∧ denotes T l.2 ((ω:O)^x) := by
  obtain ⟨u,p,h⟩ := h.split
  obtain ⟨i,t,h⟩ := h.split
  obtain rfl := (ret_hits _).unique h
  obtain ⟨x,b,r⟩ := buildLog_ok g s _ _ _ p
  exact ⟨_,r,childTrial_ok g b t⟩

theorem LocatedPower.pair (g : Jumps T F) (p : LocatedPower T catalog x) :
    ∃ n ij kl, Hits (powerPair T catalog n) (ij,kl) ∧ denotes T ij x ∧ denotes T kl ((ω:O)^x) := by
  obtain ⟨X,q,_,r⟩ := p
  obtain ⟨c,n,i,b,w⟩ := q.program
  obtain ⟨k,t⟩ := childTrial_hits r
  refine ⟨Nat.pair n c,i,k,?_,b,childTrial_ok g q.block t⟩
  simp only [powerPair,Nat.unpair_pair]
  exact (w n le_rfl).next (t.next (ret_hits _))

def powerTrial (T : ℕ → Pat) (A : Alphabet) (i : ℕ×ℕ) : Trial (ℕ×ℕ) :=
  dovetail fun n=>(powerPair T A n).thenDo fun p=>
    if cmpName T i p.1=.eq then ret p.2 else Trial.fail _

theorem powerTrial_ok (g : Jumps T F) (s : CorrectLetters T catalog) (p : denotes T ij x)
    (h : Hits (powerTrial T catalog ij) kl) : denotes T kl ((ω:O)^x) := by
  obtain ⟨n,h⟩ := dovetail_sound h
  obtain ⟨l,q,h⟩ := h.split
  obtain ⟨_,r,t⟩ := powerPair_ok g s q
  split at h
  next e =>
    obtain rfl := (ret_hits _).unique h
    rw [(equal_names g p r).mp e]
    exact t
  exact h.impossible.elim

theorem powerTrial_hits (g : Jumps T F) (s : CorrectLetters T catalog) (p : denotes T ij x)
    (q : LocatedPower T catalog x) :
    ∃ kl, Hits (powerTrial T catalog ij) kl ∧ denotes T kl ((ω:O)^x) := by
  obtain ⟨n,i,j,h,k,_⟩ := q.pair g
  have v : ∃ kl, Hits (powerTrial T catalog ij) kl := by
    apply dovetail_hits (n:=n) (v:=j)
    refine h.next ?_
    rw [if_pos ((equal_names g p k).mpr rfl)]
    exact ret_hits _
  obtain ⟨_,w⟩ := v
  exact ⟨_,w,powerTrial_ok g s p w⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.dovetail_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.dovetail_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerPair_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.LocatedPower.pair
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerTrial_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerTrial_hits

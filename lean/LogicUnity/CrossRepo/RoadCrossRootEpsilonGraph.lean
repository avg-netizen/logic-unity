import LogicUnity.CrossRepo.RoadCrossRootArithmeticQi

/-!
# Between an epsilon index and its fixed point in the same chain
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

def epsilonGraph (T : ℕ → Pat) (c : ℕ) : Trial PairName :=
  let rs := unpackTerms c
  if checkTerms factorRows rs then
    let ds := parseTerms rs
    (readSum T 0 ds).thenDo fun i=>
      (childTrial T (epsilonBody ds)).thenDo fun j=>ret (i,j)
  else Trial.fail _

theorem epsilonGraph_ok (g : Jumps T F) {v : PairName} (h : Hits (epsilonGraph T n) v) :
    ∃ x, denotes T v.1 x ∧ denotes T v.2 (ε_ x) := by
  unfold epsilonGraph at h
  dsimp only at h
  split at h
  next k =>
    obtain ⟨x,d,_⟩ := terms_ok factor_block k
    obtain ⟨_,u,h⟩ := h.split
    obtain ⟨_,p,h⟩ := h.split
    obtain rfl := (ret_hits _).unique h
    obtain ⟨_,t,_,q⟩ := readSum_hits g (n:=0) (d.liftTo (.pre (List.prefix_append ..) (.refl _)))
    obtain rfl := t.unique u
    exact ⟨x,q,childTrial_ok g (epsilonBody_block d factor_block).1 p⟩
  exact h.impossible.elim

theorem epsilonGraph_hits (g : Jumps T F) (l : x<(ω:O)^ω) :
    ∃ n ij kl, Hits (epsilonGraph T n) (ij,kl) ∧ denotes T ij x ∧ denotes T kl (ε_ x) := by
  obtain ⟨ds,d,p,h⟩ := epsilon_index l
  obtain ⟨rs,k,rfl⟩ := terms_complete factor_block d p
  have b := (epsilonBody_block d factor_block).1
  have f : InPlace (ceilingRows T 0) (initial (epsilonBody (parseTerms rs))) :=
    .pre (List.prefix_append ..) (h.trans (.pre (List.prefix_append ..)
      (ready_initial b (epsilonBody_front _))))
  obtain ⟨i,s,_,v⟩ := readSum_hits g (n:=0) (d.liftTo (.pre (List.prefix_append ..) (.refl _)))
  obtain ⟨_,_,w⟩ := atRoot_hits g (n:=0) ⟨b,f⟩
  obtain ⟨j,t⟩ := childTrial_hits w
  refine ⟨Encodable.encode rs,i,j,?_,v,childTrial_ok g b t⟩
  simp only [epsilonGraph,unpackTerms_encode,k,if_true]
  exact s.next (t.next (ret_hits _))

def traverse (T : ℕ → Pat) (s : ℕ → Trial PairName) (i : ℕ×ℕ) : Trial (ℕ×ℕ) :=
  dovetail fun c=>(s c).thenDo fun r=>
    if cmpName T i r.1=.eq then ret r.2 else Trial.fail _

def inverseGraph (s : ℕ → Trial PairName) (c : ℕ) : Trial PairName :=
  (s c).thenDo fun r=>ret r.swap

theorem traverse_hits (g : Jumps T F) {s : ℕ → Trial PairName} (p : denotes T ij x)
    (w : Hits (s n) (kl,mn)) (k : denotes T kl x)
    (e : ∀ i (r : PairName), Hits (s i) r → ∃ a, denotes T r.1 a ∧ (x=a → denotes T r.2 y)) :
    ∃ j, Hits (traverse T s ij) j ∧ denotes T j y := by
  have t : ∃ j, Hits (traverse T s ij) j := by
    apply dovetail_hits (n:=n) (v:=mn)
    refine w.next ?_
    rw [if_pos ((equal_names g p k).mpr rfl)]
    exact ret_hits _
  obtain ⟨j,h⟩ := t
  refine ⟨j,h,?_⟩
  obtain ⟨c,a⟩ := dovetail_sound h
  obtain ⟨r,b,m⟩ := a.split
  obtain ⟨z,q,u⟩ := e c r b
  split at m
  next l =>
    obtain rfl := (ret_hits _).unique m
    exact u ((equal_names g p q).mp l)
  exact m.impossible.elim

def epsilonTrial (T : ℕ → Pat) := traverse T (epsilonGraph T)
def indexTrial (T : ℕ → Pat) := traverse T (inverseGraph (epsilonGraph T))

theorem epsilonTrial_hits (g : Jumps T F) (p : denotes T ij x) (l : x<(ω:O)^ω) :
    ∃ j, Hits (epsilonTrial T ij) j ∧ denotes T j (ε_ x) := by
  obtain ⟨_,_,_,r,u,_⟩ := epsilonGraph_hits g l
  apply traverse_hits g p r u
  intro i t c
  obtain ⟨a,h,q⟩ := epsilonGraph_ok g c
  exact ⟨a,h,fun e=>by rwa [e]⟩

theorem indexTrial_hits (g : Jumps T F) (p : denotes T ij (ε_ x)) (l : x<(ω:O)^ω) :
    ∃ j, Hits (indexTrial T ij) j ∧ denotes T j x := by
  obtain ⟨n,k,j,r,_,v⟩ := epsilonGraph_hits g l
  have s : Hits (inverseGraph (epsilonGraph T) n) (j,k) := r.next (ret_hits _)
  apply traverse_hits g p s v
  intro i t c
  obtain ⟨_,h,q⟩ := c.split
  obtain rfl := (ret_hits _).unique q
  obtain ⟨a,b,d⟩ := epsilonGraph_ok g h
  exact ⟨_,d,fun e=>by rw [show x=a from base_step.normal.strictMono.injective e];exact b⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsilonGraph_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsilonGraph_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.traverse_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsilonTrial_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexTrial_hits

import LogicUnity.CrossRepo.RoadCrossRootRecipe

/-!
# Dovetailing through raw translation certificates

Search requires just the input tape. It commits to the first valid
certificate because every successful replay has a terminating computation.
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

def tapeAt (i : ℕ) : Pat := (Encodable.decode i).getD []

def readRecipe : ℕ → ℕ → Recipe
  | 0,_ => .mixed []
  | k+1,c =>
    let d := c.unpair.2
    match c.unpair.1 with
    | 0 => .mixed (tapeAt d)
    | 1 => .path d.unpair.1 (pathOf d.unpair.2)
    | 2 => .add (readRecipe k d.unpair.1) (readRecipe k d.unpair.2)
    | 3 => .times (readRecipe k d)
    | _ => .back (tapeAt d.unpair.1) (readRecipe k d.unpair.2)

theorem readRecipe_onto (a : Recipe) : ∃ k c, ∀ n≥k, readRecipe n c=a := by
  induction a with
  | mixed P =>
    refine ⟨1,Nat.pair 0 (Encodable.encode P),?_⟩
    rintro (_|n) l
    · omega
    simp [readRecipe,Nat.unpair_pair,tapeAt]
  | path n ys =>
    refine ⟨1,Nat.pair 1 (Nat.pair n (number ys)),?_⟩
    rintro (_|m) l
    · omega
    simp [readRecipe,Nat.unpair_pair,path_number]
  | add a b ha hb =>
    obtain ⟨i,u,f⟩ := ha
    obtain ⟨j,v,g⟩ := hb
    refine ⟨max i j+1,Nat.pair 2 (Nat.pair u v),?_⟩
    rintro (_|n) l
    · omega
    simp [readRecipe,Nat.unpair_pair,f n (by omega),g n (by omega)]
  | times a ha =>
    obtain ⟨i,u,f⟩ := ha
    refine ⟨i+1,Nat.pair 3 u,?_⟩
    rintro (_|n) l
    · omega
    simp [readRecipe,Nat.unpair_pair,f n (by omega)]
  | back P a ha =>
    obtain ⟨i,u,f⟩ := ha
    refine ⟨i+1,Nat.pair 4 (Nat.pair (Encodable.encode P) u),?_⟩
    rintro (_|n) l
    · omega
    simp [readRecipe,Nat.unpair_pair,tapeAt,f n (by omega)]

def matchesRecipe (T : ℕ → Pat) (P : Pat) (i : ℕ×ℕ) :=
  decide ((readRecipe i.1 i.2).replay T=some P)

def certificate (T : ℕ → Pat) (P : Pat) : Trial (ℕ×ℕ) :=
  ⟨search (matchesRecipe T P),fun l h=>search_mono l h⟩

theorem certificate_valid (h : Hits (certificate T P) ij) :
    (readRecipe ij.1 ij.2).replay T=some P := by
  obtain ⟨_,k⟩ := h
  exact of_decide_eq_true (search_some (p:=matchesRecipe T P) k)

theorem certificate_hits (h : Covered T P) : ∃ ij, Hits (certificate T P) ij := by
  obtain ⟨a,e⟩ := h
  obtain ⟨n,c,t⟩ := readRecipe_onto a
  have q : matchesRecipe T P (n,c)=true := by simp [matchesRecipe,t n le_rfl,e]
  obtain ⟨m,i,l⟩ := search_halts q
  exact ⟨i,m,l⟩

def rawTrial (T : ℕ → Pat) (P : Pat) : Trial (ℕ×ℕ) :=
  (certificate T P).thenDo fun i=>(readRecipe i.1 i.2).compute T

def transPlus (T : ℕ → Pat) (fuel : ℕ) (P : Pat) := (rawTrial T P).run fuel

theorem transPlus_mono (l : fuel≤fuel') (e : transPlus T fuel P=some ij) :
    transPlus T fuel' P=some ij := (rawTrial T P).stays l e

theorem Covered.total (g : Jumps T F) (h : Covered T P) : Translated T P (rawTrial T P) := by
  obtain ⟨i,q⟩ := certificate_hits h
  obtain ⟨v,x,j,r,p,t⟩ := Recipe.correct g (certificate_valid q)
  exact ⟨v,x,j,r,q.next p,t⟩

theorem transPlus_covered (k : transPlus T fuel P=some ij) : Covered T P := by
  obtain ⟨i,h,_⟩ := Option.bind_eq_some_iff.mp k
  exact ⟨_,certificate_valid (ij:=i) ⟨fuel,h⟩⟩

theorem transPlus_domain (g : Jumps T F) :
    (∃ n ij, transPlus T n P=some ij) ↔ Covered T P := by
  refine ⟨fun ⟨_,_,e⟩=>transPlus_covered e,?_⟩
  intro h
  obtain ⟨_,_,i,_,⟨k,u⟩,_⟩ := h.total g
  exact ⟨k,i,u⟩

theorem transPlus_sound (g : Jumps T F) (t : transPlus T fuel P=some ij) :
    accepts T ij=true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotes T ij x ∧ x<height F := by
  obtain ⟨v,x,j,r,p,q⟩ := (transPlus_covered t).total g
  obtain rfl := p.unique ⟨fuel,t⟩
  exact ⟨(domain g _).mpr ⟨_,q⟩,v,x,r,q,(spectrum g _).mp ⟨_,q⟩⟩

theorem transPlus_cmp (g : Jumps T F) (t : transPlus T fuel P=some ij)
    (r : HasRankRaw P x) (k : denotes T kl y) : (cmpName T kl ij).Compares y x := by
  obtain ⟨_,_,_,s,q,_⟩ := transPlus_sound g t
  rw [←hasRankRaw_unique r s] at q
  exact cmpName_spec g q kl y k

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.readRecipe_onto
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.certificate_valid
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.certificate_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transPlus_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Covered.total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transPlus_covered
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transPlus_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transPlus_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transPlus_cmp

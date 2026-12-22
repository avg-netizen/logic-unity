import LogicUnity.CrossRepo.RoadCrossRootPowerCheck

/-!
# A checked arithmetic for principal terms

A label consists of the actual linked block together with an accepted
name of its exponent. The auxiliary blocks in the power rule are checked
against literal successor children.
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

abbrev Label := Pat × ℕ × ℕ
abbrev Alphabet := ℕ → Trial Label

def DescentLabel (T : ℕ → Pat) (u : Label) :=
  ∃ x, Block u.1 ((ω:O)^x) ∧ denotes T u.2 x

def Honest (T : ℕ → Pat) (s : Trial Label) := ∀ l, Hits s l → DescentLabel T l

def CorrectLetters (T : ℕ → Pat) (A : Alphabet) := ∀ c, Honest T (A c)

variable {s₁ s₂ s₃ s₄ : Trial Label} {catalog : Alphabet}

def makeProduct (T : ℕ → Pat) (s t : Trial Label) : Trial Label :=
  s.thenDo fun u=>t.thenDo fun v=>
    (addTrial T u.2 v.2).thenDo fun k=>ret (product u.1 v.1,k)

theorem makeProduct_ok (g : Jumps T F) (s : Honest T s₁) (t : Honest T s₂) :
    Honest T (makeProduct T s₁ s₂) := by
  intro l h
  obtain ⟨u,p,h⟩ := h.split
  obtain ⟨v,q,h⟩ := h.split
  obtain ⟨_,r,h⟩ := h.split
  obtain ⟨x,b,i⟩ := s _ p
  obtain ⟨y,c,j⟩ := t _ q
  obtain ⟨_,e,_,o⟩ := addTrial_hits g i j
  obtain rfl := e.unique r
  obtain rfl := (ret_hits _).unique h
  exact ⟨x+y,by rw [opow_add];exact b.mul c,o⟩

def powerBody (d : Bool) (X Y : Pat) : Pat := if d then ready X else layer 1 X Y

def makePower (T : ℕ → Pat) (d : Bool) (s t a b : Trial Label) : Trial Label :=
  s.thenDo fun u=>t.thenDo fun v=>
    if 0<u.1.length ∧ 0<v.1.length ∧ (d=true → u.1=v.1) then
      a.thenDo fun w=>b.thenDo fun r=>
        (confirmPower T u.2 v.2 w.2 r.2 w.1 r.1).thenDo fun k=>ret (powerBody d u.1 v.1,k)
    else Trial.fail _

theorem powerBody_block (p : Block X ((ω:O)^x)) (q : Block Y ((ω:O)^y))
    {d : Bool} (l : 0<X.length) (r : d=true → X=Y) :
    Block (powerBody d X Y) ((ω:O)^(x*(ω:O)^y)) := by
  rw [powerBody,opow_mul]
  split
  next t =>
    have b := hasRankRaw_unique ((r t) ▸ p : Block Y ((ω:O)^x)).rank q.rank
    rw [←b]
    exact p.diagonal_rank l
  exact p.opow q l

theorem positive_exponent (p : Block X ((ω:O)^x)) (l : 0<X.length) : 0<x := by
  by_contra! z
  have h := p.large l
  rw [le_antisymm z zero_le,opow_zero] at h
  exact (lt_irrefl _ h)

theorem makePower_ok (g : Jumps T F) (d : Bool)
    (s : Honest T s₁) (t : Honest T s₂) (f : Honest T s₃) (h : Honest T s₄) :
    Honest T (makePower T d s₁ s₂ s₃ s₄) := by
  intro l k
  obtain ⟨u,p,k⟩ := k.split
  obtain ⟨v,q,k⟩ := k.split
  split at k
  next w =>
    obtain ⟨_,r,k⟩ := k.split
    obtain ⟨_,m,k⟩ := k.split
    obtain ⟨_,e,k⟩ := k.split
    obtain rfl := (ret_hits _).unique k
    obtain ⟨x,b,i⟩ := s _ p
    obtain ⟨y,c,j⟩ := t _ q
    obtain ⟨_,z,a⟩ := f _ r
    obtain ⟨_,z',a'⟩ := h _ m
    exact ⟨_,powerBody_block b c w.1 w.2.2,confirmPower_ok g i j a a' z z'
      (positive_exponent c w.2.1) e⟩
  exact k.impossible.elim

def buildLog (T : ℕ → Pat) (A : Alphabet) : ℕ → ℕ → Trial Label
  | 0,c => A c
  | k+1,c =>
    let run := buildLog T A k
    let p := c.unpair.2
    let x := p.unpair.1
    let y := p.unpair.2
    match c.unpair.1 with
    | 0 => A p
    | 1 => makeProduct T (run x) (run y)
    | d => makePower T (d==3) (run x.unpair.1) (run x.unpair.2) (run y.unpair.1) (run y.unpair.2)

theorem buildLog_ok (g : Jumps T F) (v : CorrectLetters T catalog) (n c : ℕ) :
    Honest T (buildLog T catalog n c) := by
  induction n generalizing c with
  | zero => exact v _
  | succ n ih =>
    rw [buildLog]
    split
    · exact v _
    · exact makeProduct_ok g (ih _) (ih _)
    · exact makePower_ok g _ (ih _) (ih _) (ih _) (ih _)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.makeProduct_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.powerBody_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.positive_exponent
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.makePower_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.buildLog_ok

import LogicUnity.CrossRepo.RoadCrossRootCantor

/-!
# Recognizing the initial segment of pure ranks and computing the inverse

A literal advance reaches epsilon zero in the fixed part of every root.
Ordinary notation therefore has a decidable image among the accepted names.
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

theorem firstEpsilon : InPlace factorRows (Product.advance atomRows) := by
  have u : Upper (BOGainLimit.rooted 6) :=
    ⟨by simp [RawFrozenSuffixCopy.High,BOGainLimit.rooted],by decide⟩
  have m : M (stem++(ready atomRows++[BOGainLimit.rooted 6])) =
      some (stem++Product.advance atomRows) := by decide
  exact .pre ⟨[([5,6,7,8],1),nodeRow 6 8],rfl⟩ (.upper u m (.refl _))

theorem firstEpsilon_block : Block (Product.advance atomRows) ε₀ := by
  rw [←RankWidth.end_omega]
  exact atom_block.advance le_rfl

theorem firstEpsilon_hits (g : Jumps T F) :
    ∃ i, Hits (endpoint T (stem++Product.advance atomRows)) i ∧ denotes T i ε₀ := by
  have d : InPlace (ceilingRows T 0) (Product.advance atomRows) :=
    .pre (List.prefix_append ..) firstEpsilon
  exact endpoint_hits g (n:=0) (d.reaches (ceiling_block (support g 0))) firstEpsilon_block.rank

def epsilonZeroName (g : Jumps T F) : ℕ×ℕ :=
  finishTrial (endpoint T (stem++Product.advance atomRows)) (by
    obtain ⟨_,p,_⟩ := firstEpsilon_hits g
    exact p.live)

theorem epsilonZeroName_spec (g : Jumps T F) : denotes T (epsilonZeroName g) ε₀ := by
  obtain ⟨_,p,r⟩ := firstEpsilon_hits g
  rw [epsilonZeroName,p.done]
  exact r

def smallRank (g : Jumps T F) (i : ℕ×ℕ) := ltName T i (epsilonZeroName g)

theorem smallRank_iff (g : Jumps T F) (p : denotes T ij x) :
    smallRank g ij=true ↔ x<ε₀ := comparison g p (epsilonZeroName_spec g)

def pureMatch (g : Jumps T F) (ij k : ℕ×ℕ) : Bool :=
  let P := tapeAt k.1
  patternSyntax P && decide (RawNodeProjection.skeleton P=P) &&
    decide (cmpName T ij (pureName g 0 P)=.eq)

theorem pureMatch_iff (g : Jumps T F) (p : denotes T ij x) :
    pureMatch g ij kl=true ↔ Valid (tapeAt kl.1) ∧ RawNodeProjection.Pure (tapeAt kl.1) ∧
      HasRankRaw (tapeAt kl.1) x := by
  simp only [pureMatch,Bool.and_eq_true,decide_eq_true_eq,←valid_iff_syntax]
  constructor
  · rintro ⟨⟨v,h⟩,k⟩
    have r := PointerCover.Stack.score_exact v h
    rw [(equal_names g p (pureName_spec g 0 v h r).2).mp k]
    exact ⟨v,h,r⟩
  rintro ⟨v,h,r⟩
  exact ⟨⟨v,h⟩,(equal_names g p (pureName_spec g 0 v h r).2).mpr rfl⟩

theorem small_exists (g : Jumps T F) (p : denotes T ij x) (q : smallRank g ij=true) :
    ∃ n, (search (pureMatch g ij) n).isSome=true := by
  obtain ⟨P,v,u,r⟩ := BOPath.Above.Words.pure_spectrum.mpr ((smallRank_iff g p).mp q)
  have e : pureMatch g ij (Encodable.encode P,0)=true := by
    rw [pureMatch_iff g p]
    simpa [tapeAt] using (show Valid P ∧ RawNodeProjection.Pure P ∧ HasRankRaw P x from ⟨v,u,r⟩)
  obtain ⟨n,i,h⟩ := search_halts e
  exact ⟨n,Option.isSome_iff_exists.mpr ⟨i,h⟩⟩

def toPure (g : Jumps T F) (i : Name T) : Option Pat :=
  if q : smallRank g i.val=true then
    let h : ∃ n, (search (pureMatch g i.val) n).isSome=true := by
      obtain ⟨_,p⟩ := (domain g _).mp i.property
      exact small_exists g p q
    (search (pureMatch g i.val) (Nat.find h)).map fun k=>tapeAt k.1
  else none

theorem toPure_spec (g : Jumps T F) (i : Name T) (p : denotes T i.val x) :
    ((toPure g i).isSome=true ↔ x<ε₀) ∧
    ∀ P, toPure g i=some P → Valid P ∧ RawNodeProjection.Pure P ∧ HasRankRaw P x := by
  rw [←smallRank_iff g p]
  unfold toPure
  split
  next h =>
    have l := small_exists g p h
    refine ⟨by simp only [Option.isSome_map,Nat.find_spec l,h],?_⟩
    intro P e
    obtain ⟨k,t,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (pureMatch_iff g p).mp (search_some t)
  next h => simp [h]

def toNote (g : Jumps T F) (i : Name T) : Option NONote :=
  (toPure g i).map PointerCover.Stack.score

theorem toNote_iff (g : Jumps T F) (i : Name T) (p : denotes T i.val x) :
    toNote g i=some f ↔ f.repr=x := by
  obtain ⟨h,q⟩ := toPure_spec g i p
  constructor
  · intro m
    obtain ⟨P,u,rfl⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨v,d,r⟩ := q P u
    exact hasRankRaw_unique (PointerCover.Stack.score_exact v d) r
  rintro rfl
  obtain ⟨P,u⟩ := Option.isSome_iff_exists.mp (h.mpr (note_small f.val))
  obtain ⟨v,d,r⟩ := q P u
  have e := hasRankRaw_unique (PointerCover.Stack.score_exact v d) r
  exact Option.map_eq_some_iff.mpr ⟨P,u,le_antisymm e.le e.ge⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.firstEpsilon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.firstEpsilon_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.firstEpsilon_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsilonZeroName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.smallRank_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pureMatch_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.small_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.toPure_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.toNote_iff

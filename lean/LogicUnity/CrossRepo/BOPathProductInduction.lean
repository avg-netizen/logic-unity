import LogicUnity.CrossRepo.BOPathProductCalls

/-!
# Induction along literal calls

An M call preserves rank. Accessibility also gives induction at
nonempty paths ending in a proper complete prefix.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


theorem assemble (h : Block U a) (k : Block V b)
    (f : NoDel (lay pivot U V)) (r : HasRankRaw (lay pivot U V) x) : Block (layer pivot U V) x := by
  have l := Linked.cat.mpr ⟨h.linked,k.linked.place pivot U.length⟩
  refine ⟨l,?_,?_⟩
  · rw [as_layer]
    exact ⟨lay_valid h.root.valid k.root.valid,
      lay_stable k.root.valid k.root.stable k.linked h.root.stable,f,_,r⟩
  · rwa [as_layer]

variable {φ : O → O}

structure Law (pivot : ℕ) (U : Pat) (a : O) (φ : O → O) : Prop where
  unit : φ 1 = a
  continuous : ∀ g : ℕ → O, φ (⨆ n,g n)=⨆ n,φ (g n)
  first : ∀ ⦃W c⦄, Block W c → Block (layer pivot U W) (φ c) →
    Block (layer pivot U W ++ [nodeRow (jump pivot U.length 3)
      ((stem++layer pivot U W).length+1)]) (φ (c*ω))

def Prev (pivot : ℕ) (U : Pat) (φ : O → O) (P : Pat) :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c →
    ∀ ⦃X⦄, StepR rawStep X P → Reaches X (stem++W) → Block (layer pivot U W) (φ c)

theorem Prev.short (ih : Prev pivot U φ P) (k : Block W x)
    (e : Reaches P (stem++W)) (ne : P≠stem++W) : Block (layer pivot U W) (φ x) := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih k r w

theorem Prev.call {G : Option Pat} (ih : Prev pivot U φ P) (v : Root P) (r : HasRankRaw Q b)
    (e : rawStep P m=some Q) (g : G=some R) (s : Same pivot U (some Q) G) :
    NoDel R ∧ HasRankRaw R (φ b) := by
  obtain ⟨W,rfl,j,l⟩ := s Q rfl
  rw [j] at g
  obtain rfl := Option.some.inj g
  have f := ih ⟨l,v.child e,r⟩ ⟨m,e⟩ (.refl _)
  rw [←as_layer]
  exact ⟨f.root.free,f.rank⟩

theorem Prev.matched {F G : Option Pat} (ih : Prev pivot U φ P) (v : Root P) (r : HasRankRaw Q b)
    (e : rawStep P m=some Q) (p : F=some Q) (s : Same pivot U F G) :
    ∃ R, G=some R ∧ NoDel R ∧ HasRankRaw R (φ b) := by
  rw [p] at s
  obtain ⟨W,_,j,_⟩ := s Q rfl
  exact ⟨_,j,ih.call v r e j s⟩

theorem rank_m (c : Raw.case P=.M) (r : HasRankRaw P b) :
    ∃ Q, M P=some Q ∧ HasRankRaw Q b := by
  cases r with
  | trans _ e f => exact ⟨_,e,f⟩
  | _ => simp [c] at *

theorem rank_lim (c : Raw.case P=.limit) (r : HasRankRaw P b) :
    ∃ (f : ℕ → O) (q : ℕ → Pat), b=⨆ m,f m ∧
      (∀ m,E P (m+1)=some (q m)) ∧ ∀ m,HasRankRaw (q m) (f m) := by
  cases r with
  | lim f q _ e h => exact ⟨f,q,rfl,e,h⟩
  | _ => simp [c] at *


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.assemble
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Prev.short
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Prev.matched
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.rank_m
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.rank_lim


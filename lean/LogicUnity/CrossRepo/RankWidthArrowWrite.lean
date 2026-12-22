import LogicUnity.CrossRepo.RankWidthArrowCopy

/-!
# Projection laws for instructions with a linked suffix

An instruction ending in a first link projects to every corresponding
dyadic bundle. Other last rows transport a step of the original tape.
-/

namespace LogicUnity.CrossRepo.RankWidth
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix
open RawNormalizationReduction RawCompletionConfluence RawStableSweep
variable {A B C : Pat}
variable {w : O}
variable {S : ℕ → ℕ → Pat} {g : O}
variable {L B₁ : ℕ → ℕ → Pat}

theorem AtRank.step (h : AtRank P y) (t : rawStep P m = some Q) :
    ∃ z, AtRank Q z ∧ z≤y := by
  obtain ⟨z,l,r⟩ := rank_below_call h.rank ⟨_,t⟩
  exact ⟨_,h.child t r,l⟩

theorem write_placement (S : ℕ → ℕ → Pat) (V : Pat) (U : Pat) (p : ℕ) :
    stem++(U++writeAt S V p (slot U)) = raise U (S p (slot U)) V := by
  rw [piece_eq,List.append_assoc,write_eq]

theorem Projects.of_move
    (h : ∀ ⦃U : Pat⦄ ⦃a⦄, AtRank (stem++U) a → ∀ pivot,
      rawStep (Product.lay pivot U V) m = some (Product.lay pivot U W)) :
    Projects (writeAt S V) (writeAt S W) := by
  intro p U y e l q
  rw [write_placement,raise] at q ⊢
  have v := q
  unfold Product.lay at v
  obtain ⟨_,x,_⟩ := v.prefix (by simp;omega)
  exact q.step (h x _)

theorem Projects.bundle (s : Template S) (V : Pat) (m : ℕ) :
    Projects (writeAt S (V++[nodeRow 3 (slot V)])) (RankWidth.bundle (writeAt S V) (2^(m+1))) := by
  intro p U y e l q
  rw [write_placement] at q
  have t : Mark U (S p (slot U)) := s.head e l
  unfold RankWidth.bundle
  rw [write_eq]
  exact q.step (first_step t q.valid m)

theorem Arrow.first_link (s : Template S) (pos : 1<g) (nz : 0<b)
    (r : Arrow n (writeAt S V) (g^b)) :
    Arrow n (writeAt S (V++[nodeRow 3 (slot V)])) (g^(b*ω)) := by
  have p := one_lt_opow.mpr ⟨pos,nz.ne'⟩
  have eq : (g^b)^(ω:O) = ⨆ m : ℕ, (g^b)^((2^(m+1):ℕ):O) := by
    simpa using (Above.dyadic p 1).symm
  rw [opow_mul,eq]
  exact Arrow.limit (s.write _) (fun m=>Projects.bundle s V m)
    (fun m=>r.copies (s.write _) p _)

theorem nil_at : AtRank (stem++[]) 1 :=
  ⟨leaf_solid.ok,leaf_solid.st,leaf_solid.rank⟩

theorem active_project (k : Tape (D++[t]) b) (hi : Upper t)
    (m : M (stem++(D++[t])) = some (stem++W)) (j : ¬(Product.body D t).isNone) :
    Projects (writeAt S (D++[t])) (writeAt S W) := by
  apply Projects.of_move (m:=0)
  intro U a h pivot
  have v := k.valid
  rw [←List.append_assoc] at v
  obtain ⟨_,d⟩ := active_tags (pivot:=pivot) h.valid v hi
  rw [if_neg j] at d
  obtain ⟨W',e,f,_⟩ := move_at (pivot:=pivot) h k hi _ m
  obtain rfl := List.append_cancel_left e
  simpa [rawStep,d] using f

theorem later_project (k : Tape D b) (lo : 4 ≤ p)
    (fit : p < (stem++D).length+1) (big : 4 ≤ i)
    (e : E (stem++(D++[nodeRow p i])) (m+1)=some (stem++W)) :
    Projects (writeAt S (D++[nodeRow p i])) (writeAt S W) := by
  apply Projects.of_move (m:=m)
  intro U a h pivot
  obtain ⟨_,t⟩ := node_tags (pivot:=pivot) (U:=U) (D:=D) (by omega : 3≤p) big
  obtain ⟨W',z,r,_⟩ := expand_at (pivot:=pivot) h k lo fit big (m+1) _ e
  obtain rfl := List.append_cancel_left z
  simp only [rawStep,t]
  exact r

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.AtRank.step
#print axioms LogicUnity.CrossRepo.RankWidth.write_placement
#print axioms LogicUnity.CrossRepo.RankWidth.Projects.of_move
#print axioms LogicUnity.CrossRepo.RankWidth.Projects.bundle
#print axioms LogicUnity.CrossRepo.RankWidth.Arrow.first_link
#print axioms LogicUnity.CrossRepo.RankWidth.nil_at
#print axioms LogicUnity.CrossRepo.RankWidth.active_project
#print axioms LogicUnity.CrossRepo.RankWidth.later_project

import LogicUnity.CrossRepo.RankWidthArrowWrite

/-!
# Linked exponentiation at every finite level

The control flow depends only on the source tape. Projections supply the
comparison uniformly over the outer instructions.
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

def PriorArrow (n : ℕ) (S : ℕ → ℕ → Pat) (g : O) (P : Pat) :=
  ∀ ⦃W : Pat⦄ ⦃b : O⦄, Tape W b → ∀ ⦃X⦄, StepR rawStep X P → Reaches X (stem++W) →
    Arrow n (writeAt S W) (g^b)

theorem PriorArrow.short (u : PriorArrow n S g (stem++(D++[t]))) (k : Tape D b)
    (e : Reaches (stem++(D++[t])) (stem++D)) : Arrow n (writeAt S D) (g^b) := by
  obtain ⟨_,r,j⟩ := OpusRankWidthMove.reach_split e
    (by intro eq;have := congrArg List.length eq;simp at this)
  exact u k r j

theorem PriorArrow.upper (u : PriorArrow n S g (stem++(D++[t]))) (s : Template S)
    (k : Tape (D++[t]) b) (hi : Upper t) : Arrow n (writeAt S (D++[t])) (g^b) := by
  have v := k.valid
  rw [←List.append_assoc] at v
  have a := (active_tags (pivot:=0) nil_at.valid v hi).1
  rw [List.append_assoc] at a
  by_cases j : (Product.body D t).isNone
  · rw [if_pos j] at a
    obtain ⟨c,h,e⟩ := k.init
    rw [hasRankRaw_unique (RankLinked.rank_del a k.rank) h.rank]
    apply Arrow.pull (s.write _) _ (u.short h e)
    apply Projects.of_move (m:=0)
    intro U x p pivot
    have d := (active_tags (pivot:=pivot) p.valid v hi).2
    rw [if_pos j] at d
    rw [rawStep,d,lay_snoc,List.dropLast_concat]
    rfl
  rw [if_neg j] at a
  obtain ⟨X,m,r⟩ := rank_m a k.rank
  obtain ⟨W,rfl,_,l⟩ := move_at (pivot:=0) nil_at k hi _ m
  have step : rawStep (stem++(D++[t])) 0 = some (stem++W) := by simpa [rawStep,a] using m
  exact Arrow.pull (s.write _) (active_project k hi m j)
    (u (k.child l step r) ⟨_,step⟩ (.refl _))

theorem PriorArrow.later (u : PriorArrow n S g (stem++(D++[nodeRow p i]))) (s : Template S)
    (pos : 1<g) (k : Tape (D++[nodeRow p i]) b) (lo : 4 ≤ p)
    (fit : p < (stem++D).length+1) (big : 4 ≤ i) :
    Arrow n (writeAt S (D++[nodeRow p i])) (g^b) := by
  obtain ⟨_,d,_⟩ := k.init
  have t := (node_tags (pivot:=0) (U:=[]) (D:=D) (by omega : 3≤p) big).1
  obtain ⟨f,X,rfl,e,r⟩ := rank_lim t k.rank
  have point (m : ℕ) : ∃ W, Projects (writeAt S (D++[nodeRow p i])) (writeAt S W) ∧
      Arrow n (writeAt S W) (g^(f m)) := by
    obtain ⟨W,L,_,l⟩ := expand_at (pivot:=0) nil_at d lo fit big (m+1) _ (e m)
    have step : rawStep (stem++(D++[nodeRow p i])) m=some (stem++W) := by
      simp only [rawStep,t];rw [e m,L]
    exact ⟨_,later_project d lo fit big ((e m).trans (congrArg some L)),
      u (k.child l step (L ▸ r m)) ⟨_,step⟩ (.refl _)⟩
  choose W a z using point
  rw [(isNormal_opow pos).map_iSup bddAbove_of_small]
  exact Arrow.limit (s.write _) a z

theorem PriorArrow.build (s : Template S) (pos : 1<g) (u₀ : Arrow n S g)
    (u : PriorArrow n S g (stem++V)) (k : Tape V b) :
    Arrow n (writeAt S V) (g^b) := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · rw [hasRankRaw_unique k.rank RankLinked.empty.rank,opow_one,
      show writeAt S []=S from by funext p j;simp [writeAt,Product.placed,relabel]]
    exact u₀
  have v := k.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,l,fit,rfl⟩
  · exact u.upper s k z
  rcases l.eq_or_lt with rfl|l
  · obtain ⟨a,h,e⟩ := k.init
    rw [hasRankRaw_unique k.rank h.first.rank]
    exact (u.short h e).first_link s pos h.positive
  exact u.later s pos k l fit (by simp)

theorem arrow_acc (s : Template S) (pos : 1<g) (u₀ : Arrow n S g)
    (w : Acc (StepR rawStep) P) : ∀ ⦃V : Pat⦄ ⦃b : O⦄, Tape V b → Reaches P (stem++V) →
      Arrow n (writeAt S V) (g^b) := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl => exact PriorArrow.build s pos u₀ (fun W c t X s j => ih X s t j) k
    | tail w e => exact ih _ e k w

theorem Arrow.write (u : Arrow n S g) (s : Template S) (pos : 1<g) (k : Tape V b) :
    Arrow n (writeAt S V) (g^b) := arrow_acc s pos u (raw_calls_accessible k.rank) k (.refl _)

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.PriorArrow.short
#print axioms LogicUnity.CrossRepo.RankWidth.PriorArrow.upper
#print axioms LogicUnity.CrossRepo.RankWidth.PriorArrow.later
#print axioms LogicUnity.CrossRepo.RankWidth.PriorArrow.build
#print axioms LogicUnity.CrossRepo.RankWidth.arrow_acc
#print axioms LogicUnity.CrossRepo.RankWidth.Arrow.write

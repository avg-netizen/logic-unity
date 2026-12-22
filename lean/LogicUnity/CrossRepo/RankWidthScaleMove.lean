import LogicUnity.CrossRepo.RankWidthScaleCopy

/-!
# Exponentiation by arbitrary linked ranks

Induct on the call order of the linked tape. The scale can refer to
positions before the start of the tape being replicated.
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

def PriorScale (S : ℕ → ℕ → Pat) (g : O) (P : Pat) := ∀ ⦃W : Pat⦄ ⦃b : O⦄, Tape W b →
    ∀ ⦃X⦄, StepR rawStep X P → Reaches X (stem++W) → Raises S g W b

theorem PriorScale.short (u : PriorScale S g (stem++(D++[t]))) (k : Tape D b)
    (e : Reaches (stem++(D++[t])) (stem++D)) : Raises S g D b := by
  obtain ⟨_,r,j⟩ := OpusRankWidthMove.reach_split e
    (by intro eq;have := congrArg List.length eq;simp at this)
  exact u k r j

theorem PriorScale.upper (u : PriorScale S g (stem++(D++[t]))) (k : Tape (D++[t]) b)
    (hi : Upper t) : Raises S g (D++[t]) b := by
  intro Q A w a y val head q
  let U := Q++A
  let B := S (slot Q) (slot U)
  change AtRank (raise U B (D++[t])) y at q
  have r₀ := q
  unfold raise Product.lay at r₀
  obtain ⟨_,p,_⟩ := r₀.prefix (by simp;omega)
  have v := k.valid
  rw [←List.append_assoc] at v
  obtain ⟨s,d⟩ := active_tags (pivot:=slot U-3) p.valid v hi
  rw [List.append_assoc] at s
  by_cases j : (Product.body D t).isNone
  · rw [if_pos j] at s d
    obtain ⟨c,h,e⟩ := k.init
    have eq := hasRankRaw_unique (RankLinked.rank_del s k.rank) h.rank
    rw [eq]
    have step : rawStep (raise U B (D++[t])) 0=some (raise U B D) := by
      rw [raise,rawStep,d,lay_snoc,List.dropLast_concat]
      rfl
    have qr : HasRankRaw (raise U B D) y := by
      have r := q.rank
      unfold raise at r ⊢
      cases r with
      | del _ j => rwa [lay_snoc,List.dropLast_concat] at j
      | _ => simp [d] at *
    exact u.short h e val head (q.child step qr)
  rw [if_neg j] at s d
  obtain ⟨X,m,r⟩ := rank_m s k.rank
  obtain ⟨W,rfl,f,l⟩ := move_at (pivot:=slot U-3) p k hi _ m
  have step : rawStep (stem++(D++[t])) 0 = some (stem++W) := by simpa [rawStep,s] using m
  obtain ⟨Y,op,v⟩ := rank_m d q.rank
  obtain rfl := Option.some.inj (op.symm.trans f)
  have act : rawStep (raise U B (D++[t])) 0 = some (raise U B W) := by
    simpa [raise,rawStep,d] using f
  exact u (k.child l step r) ⟨_,step⟩ (.refl _) val head (q.child act v)

theorem PriorScale.later (pos : 1<g) (u : PriorScale S g (stem++(D++[nodeRow p i])))
    (k : Tape (D++[nodeRow p i]) b) (lo : 4 ≤ p)
    (fit : p < (stem++D).length+1) (big : 4 ≤ i) : Raises S g (D++[nodeRow p i]) b := by
  intro Q A c a y val head v
  let U := Q++A
  let B := S (slot Q) (slot U)
  change AtRank (raise U B (D++[nodeRow p i])) y at v
  have r₀ := v
  unfold raise Product.lay at r₀
  obtain ⟨_,h,_⟩ := r₀.prefix (by simp;omega)
  obtain ⟨_,d,_⟩ := k.init
  obtain ⟨s,t⟩ := node_tags (pivot:=slot U-3) (U:=U++B) (D:=D) (by omega : 3≤p) big
  obtain ⟨f,X,rfl,e,r⟩ := rank_lim s k.rank
  obtain ⟨w,Y,rfl,j,z⟩ := rank_lim t v.rank
  rw [(isNormal_opow pos).map_iSup bddAbove_of_small,Ordinal.mul_iSup,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro m
  refine le_trans ?_ (Ordinal.le_iSup w m)
  obtain ⟨W,L,R,l⟩ := expand_at (pivot:=slot U-3) h d lo fit big (m+1) _ (e m)
  have step : rawStep (stem++(D++[nodeRow p i])) m=some (stem++W) := by
    simp only [rawStep,s];rw [e m,L]
  have act : rawStep (raise U B (D++[nodeRow p i])) m=some (raise U B W) := by
    simp only [raise,rawStep,t]
    exact R
  have eq := Option.some.inj ((j m).symm.trans R)
  exact u (k.child l step (L ▸ r m)) ⟨_,step⟩ (.refl _) val head (v.child act (by rw [raise,←eq];exact z m))

theorem PriorScale.build (s : Template S) (pos : 1<g) (u₀ : Scales S g)
    (u : PriorScale S g (stem++V)) (k : Tape V b) : Raises S g V b := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · intro Q D w a y g p q
    rw [hasRankRaw_unique k.rank RankLinked.empty.rank,opow_one]
    apply (u₀ g).here p
    simpa [raise,Product.lay,relabel,List.append_assoc] using q
  have v := k.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,l,fit,rfl⟩
  · exact u.upper k z
  rcases l.eq_or_lt with rfl|l
  · obtain ⟨a,h,e⟩ := k.init
    rw [hasRankRaw_unique k.rank h.first.rank]
    exact (u.short h e).first_link s pos h.positive
  exact u.later pos k l fit (by simp)

theorem raises_acc (s : Template S) (pos : 1<g) (u₀ : Scales S g) (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Tape V b → Reaches P (stem++V) → Raises S g V b := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl => exact PriorScale.build s pos u₀ (fun W c t X s j => ih X s t j) k
    | tail w e => exact ih _ e k w

theorem raises (s : Template S) (pos : 1<g) (u : Scales S g) (k : Tape V b) :
    Raises S g V b := raises_acc s pos u (raw_calls_accessible k.rank) k (.refl _)

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.PriorScale.short
#print axioms LogicUnity.CrossRepo.RankWidth.PriorScale.upper
#print axioms LogicUnity.CrossRepo.RankWidth.PriorScale.later
#print axioms LogicUnity.CrossRepo.RankWidth.PriorScale.build
#print axioms LogicUnity.CrossRepo.RankWidth.raises_acc
#print axioms LogicUnity.CrossRepo.RankWidth.raises

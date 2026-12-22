import LogicUnity.CrossRepo.RankWidthFirstLink

/-!
# A linked tape adds at least its own infinite rank above any marked successor

The earlier prefix need only be valid, stable and ranked. Its rows
can have arbitrary kinds. The conclusion compares ranks whenever
the placed tape also has a rank.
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

def Earlier (P : Pat) := ∀ ⦃W : Pat⦄ ⦃b : O⦄, Tape W b →
    ∀ ⦃X⦄, StepR rawStep X P → Reaches X (stem++W) → Adds W b

theorem Earlier.short (u : Earlier (stem++(D++[t]))) (k : Tape D b)
    (e : Reaches (stem++(D++[t])) (stem++D)) : Adds D b := by
  obtain ⟨_,r,j⟩ := OpusRankWidthMove.reach_split e
    (by intro eq;have := congrArg List.length eq;simp at this)
  exact u k r j

theorem move_at (h : AtRank (stem++U) a) (k : Tape (D++[t]) b) (hi : Upper t) :
    Same pivot U (M (stem++(D++[t]))) (M (lay pivot U (D++[t]))) := by
  have v := k.valid
  rw [←List.append_assoc] at v
  obtain ⟨out,l,r,f⟩ := active_moves_at_cut (pivot:=pivot) h.valid h.stable v
    (Linked.cat.mp k.linked).1 hi
  rw [←List.append_assoc]
  exact same_of_map l r f

theorem expand_at (h : AtRank (stem++U) a) (k : Tape D b) (lo : 4 ≤ p)
    (fit : p < (stem++D).length+1) (big : 4 ≤ i) (m : ℕ) :
    Same pivot U (E (stem++(D++[nodeRow p i])) m) (E (lay pivot U (D++[nodeRow p i])) m) := by
  rw [←List.append_assoc,lay_node _ _ (by omega) big,raised _ _ lo,
    expand_node (by omega),expand_node (by omega)]
  obtain ⟨out,l,r,f⟩ := iterate_at_cut (pivot:=pivot) h.valid k.valid k.linked lo fit m
  exact same_of_map l r f


theorem Earlier.upper (u : Earlier (stem++(D++[t]))) (k : Tape (D++[t]) b)
    (hi : Upper t) : Adds (D++[t]) b := by
  intro Q A a y g p q
  have v := k.valid
  rw [←List.append_assoc] at v
  obtain ⟨s,d⟩ := active_tags (pivot:=slot Q-3) p.valid v hi
  rw [List.append_assoc] at s
  by_cases j : (Product.body D t).isNone
  · rw [if_pos j] at s d
    obtain ⟨c,h,e⟩ := k.init
    have eq := hasRankRaw_unique (RankLinked.rank_del s k.rank) h.rank
    rw [eq]
    have step : rawStep (raise Q A (D++[t])) 0=some (raise Q A D) := by
      rw [raise,rawStep,d,lay_snoc,List.dropLast_concat]
      rfl
    have qr : HasRankRaw (raise Q A D) y := by
      have r := q.rank
      unfold raise at r ⊢
      cases r with
      | del _ j => rwa [lay_snoc,List.dropLast_concat] at j
      | _ => simp [d] at *
    exact u.short h e g p (q.child step qr)
  rw [if_neg j] at s d
  obtain ⟨X,m,r⟩ := rank_m s k.rank
  obtain ⟨W,rfl,f,l⟩ := move_at (pivot:=slot Q-3) p k hi _ m
  have step : rawStep (stem++(D++[t])) 0 = some (stem++W) := by simpa [rawStep,s] using m
  obtain ⟨Y,op,v⟩ := rank_m d q.rank
  obtain rfl := Option.some.inj (op.symm.trans f)
  have act : rawStep (raise Q A (D++[t])) 0 = some (raise Q A W) := by
    simpa [raise,rawStep,d] using f
  exact u (k.child l step r) ⟨_,step⟩ (.refl _) g p (q.child act v)

theorem Earlier.later (u : Earlier (stem++(D++[nodeRow p i])))
    (k : Tape (D++[nodeRow p i]) b) (lo : 4 ≤ p)
    (fit : p < (stem++D).length+1) (big : 4 ≤ i) : Adds (D++[nodeRow p i]) b := by
  intro Q A a y g h v
  obtain ⟨_,d,_⟩ := k.init
  obtain ⟨s,t⟩ := node_tags (pivot:=slot Q-3) (U:=Q++A) (D:=D) (by omega : 3≤p) big
  obtain ⟨f,X,rfl,e,r⟩ := rank_lim s k.rank
  obtain ⟨w,Y,rfl,j,z⟩ := rank_lim t v.rank
  apply Gain.limit
  intro m
  obtain ⟨W,L,R,l⟩ := expand_at (pivot:=slot Q-3) h d lo fit big (m+1) _ (e m)
  have step : rawStep (stem++(D++[nodeRow p i])) m=some (stem++W) := by
    simp only [rawStep,s];rw [e m,L]
  have act : rawStep (raise Q A (D++[nodeRow p i])) m=some (raise Q A W) := by
    simp only [raise,rawStep,t]
    exact R
  have eq := Option.some.inj ((j m).symm.trans R)
  exact u (k.child l step (L ▸ r m)) ⟨_,step⟩ (.refl _) g h (v.child act (by rw [raise,←eq];exact z m))

theorem Earlier.build (u : Earlier (stem++V)) (k : Tape V b) : Adds V b := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · intro Q D a y _ p q
    have e : raise Q D []=stem++(Q++D) := by simp [raise,Product.lay,relabel]
    rw [e] at q
    rw [hasRankRaw_unique k.rank RankLinked.empty.rank,hasRankRaw_unique p.rank q.rank]
    exact ⟨le_rfl,fun h=>(lt_irrefl _ h).elim⟩
  have v := k.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,l,fit,rfl⟩
  · exact u.upper k z
  rcases l.eq_or_lt with rfl|l
  · obtain ⟨a,h,e⟩ := k.init
    rw [hasRankRaw_unique k.rank h.first.rank]
    exact (u.short h e).first_link
  exact u.later k l fit (by simp)

theorem adds_acc (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Tape V b → Reaches P (stem++V) → Adds V b := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl => exact Earlier.build (fun W c t X s j => ih X s t j) k
    | tail w e => exact ih _ e k w

theorem adds (k : Tape V b) : Adds V b := adds_acc (raw_calls_accessible k.rank) k (.refl _)

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Earlier.short
#print axioms LogicUnity.CrossRepo.RankWidth.move_at
#print axioms LogicUnity.CrossRepo.RankWidth.expand_at
#print axioms LogicUnity.CrossRepo.RankWidth.Earlier.upper
#print axioms LogicUnity.CrossRepo.RankWidth.Earlier.later
#print axioms LogicUnity.CrossRepo.RankWidth.Earlier.build
#print axioms LogicUnity.CrossRepo.RankWidth.adds_acc
#print axioms LogicUnity.CrossRepo.RankWidth.adds

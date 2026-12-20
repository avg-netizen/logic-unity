import LogicUnity.CrossRepo.BOPathPositionFrames

/-!
# Induction on the literal calls of a linked block

Only a final node pointing at label three needs a problem-specific
iteration argument. In the other cases, strict cofinal continuity and
induction on prior calls suffice.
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
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

variable {T : ℕ → Pat} {F G : O → O}

open Order (IsNormal)

open FiniteArityVeblen (Sec sec_zero sec_props range_sec)
open LogicUnity.Lanes.AstraA6 (higherDerivative higherDerivative_step rangeHierarchy
  rangeHierarchy_zero rangeHierarchy_succ rangeHierarchy_limit rangeHierarchy_stages
  rangeHierarchy_diag_normal finiteVeblen_eq_rangeHierarchy)
variable {z : O} {rnk : ℕ}

open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef diag_normal mem_range_sec sec_fix
  base_fix_of_sec range_sec_mono range_sec_base diag_eq_self_iff)
open TransfiniteVeblenCodeFinite (fin_sec_eq fixAll_succ_iff)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

def InitialNode (V : Pat) := ∃ W : Pat, V=W++[nodeRow 3 (slot W)]
def Subcalls (C : Pat → O → Prop) (P : Pat) :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem++W) → C W c

variable {C : Pat → O → Prop} {φ : O → O} {pivot : ℕ}

theorem lift_other (k : Block V b) (w : ¬InitialNode V) (h : Block U (φ 1))
    (c : ∀ {f : ℕ → O}, (∀ i,f i<b) → b=⨆ i,f i → φ b=⨆ i,φ (f i))
    (ih : Prev pivot U φ (stem++V)) : Block (layer pivot U V) (φ b) := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · rw [hasRankRaw_unique k.rank unit.rank]
    simpa only [layer,relabel,List.map_nil,List.append_nil] using h
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · exact transfer_m h k z ih
  rcases lo.eq_or_lt with rfl|lo
  · exact False.elim (w ⟨_,rfl⟩)
  obtain ⟨_,j,_⟩ := k.prefix
  have big : 4 ≤ slot D := by rw [slot_eq];omega
  obtain ⟨z,g⟩ := node_tags (pivot:=pivot) (U:=U) (D:=D) (by omega : 3≤p) big
  obtain ⟨f,q,u,d,r⟩ := rank_lim z k.rank
  have strict (m : ℕ) : f m < b :=
    (lt_add_of_pos_right _ omega0_pos).trans_le
      (limit_gap k.root.valid k.root.stable k.root.free k.rank (r m) z (d m))
  choose y step safe ranked using fun m=>ih.matched (m:=m) k.root (r m)
    (by change rawStep (stem++(D++[nodeRow p (slot D)])) m=some (q m);rw [rawStep,z];exact d m) (d m)
    (later_calls h j.root.valid j.linked lo fit big (m+1))
  rw [c strict u]
  exact assemble h k (limit_free g fun m=>⟨_,step m,safe m⟩) (.lim _ y g step ranked)

theorem linked_induction
    (first : ∀ ⦃D a⦄, Block D a → C D a → C (D++[nodeRow 3 (slot D)]) (a*ω))
    (other : ∀ ⦃V b⦄, Block V b → ¬InitialNode V → Subcalls C (stem++V) → C V b)
    (k : Block V b) : C V b := by
  suffices all : ∀ P : Pat, Acc (StepR rawStep) P →
      ∀ ⦃W : Pat⦄ ⦃a : O⦄, Block W a → Reaches P (stem++W) → C W a from
    all _ (raw_calls_accessible k.rank) k (.refl _)
  intro P l
  induction l with
  | intro P _ ih =>
    intro W a h r
    cases r with
    | tail w e => exact ih _ e h w
    | refl =>
      have y : Subcalls C (stem++W) := fun _ _ k _ e z=>ih _ e k z
      by_cases p : InitialNode W
      · obtain ⟨D,rfl⟩ := p
        obtain ⟨x,j,w⟩ := h.prefix
        rw [hasRankRaw_unique h.rank j.first.rank]
        apply first j
        have ne : stem++(D++[nodeRow 3 (slot D)])≠stem++D := by
          intro e
          have := congrArg List.length e
          simp at this
        generalize eq : stem++D=Q at w
        cases w with
        | refl => exact False.elim (ne eq.symm)
        | tail u t => exact y j t (eq.symm ▸ u)
      exact other h p y

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.lift_other
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.linked_induction

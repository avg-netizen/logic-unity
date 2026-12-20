import LogicUnity.CrossRepo.BOPathPositionCritical

/-!
# A moving ordinal position

At a jump based on F, read the entire input into the position slot of
the first section. The coefficient remains one.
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

def movePosition (T : ℕ → Pat) (j : ℕ) :=
  attach (atBlock []) T j ++ [readAt j (j+(attach pairAt T j).length)
    (j+(attach (atBlock []) T j).length)]

theorem Segment.movePosition (s : Segment T) : Segment (Product.movePosition T) := by
  have p := (pair_frame.extend []).attach s
  have q := pair_frame.attach s
  change Segment (attach (atBlock []) T) at p
  constructor
  · intro j g
    obtain ⟨R,r⟩ := p.head _ g
    unfold Product.movePosition
    rw [r]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := p.shift j g c e l d
  have len : (attach (atBlock []) T (j+d)).length=(attach (atBlock []) T j).length :=
    by rw [←w,lift_len]
  have y : (attach pairAt T (j+d)).length=(attach pairAt T j).length :=
    by rw [←q.shift _ g _ e l,lift_len]
  rw [Product.movePosition,Product.movePosition,lift_append,w,len,y]
  congr 1
  simp [liftAt,mapRow,readAt,sh,show 3<c by omega,e,show ¬ j<c by omega,
    show ¬j+(attach pairAt T j).length<c by omega,
    show ¬j+(attach (atBlock []) T j).length<c by omega,
    show ¬j+(attach (atBlock []) T j).length+1<c by omega]
  omega

theorem Jumps.self_position (s : Jumps T F)
    (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length) :
    Block (U++movePosition T (slot U)) (Decreasing.ascend (firstLevel F) z) := by
  have g := slot_gt l
  have p : slot U < slot (U++attach pairAt T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right ((pair_frame.attach s.toSegment).pos g)
  have q : slot (U++attach pairAt T (slot U)) < slot (U++attach (atBlock []) T (slot U)) := by
    rw [atBlock,extend_open,slot_add (_++_)]
    exact Nat.lt_add_of_pos_right (show 0<2 by decide)
  have b := (unit.position.atOne s).step h e l
  have w := (h.position.atOne s).step h e l
  unfold atBlock at w
  rw [extend_layer] at w
  have cp := copy_readAt h.root.valid b.root.valid l p q
  rw [←as_layer] at cp
  rw [movePosition,←List.append_assoc,←slot_add,←slot_add]
  exact transient_rank b (readAt_upper g p q) (readAt_at g p q)
    (stable_append_unsuitable b.root.stable (by simp [suitable,readAt])) cp w.root w.rank

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.movePosition
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.self_position

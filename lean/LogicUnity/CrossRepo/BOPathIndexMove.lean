import LogicUnity.CrossRepo.BOPathIndexLevelCopy

/-!
# The moving level as a fixed segment of three additional rows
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


def moving (T : ℕ → Pat) (j : ℕ) :=
  upgrade T j ++ [readLevel j (j+(upgrade T j).length)]

theorem moving_len (T : ℕ → Pat) (j : ℕ) :
    (moving T j).length=(T j).length+3 := by
  rw [moving,List.length_append,upgrade_len];rfl

theorem Segment.moving (s : Segment T) : Segment (Product.moving T) := by
  have p := s.feed.cap
  change Segment (upgrade T) at p
  constructor
  · intro j g
    obtain ⟨R,e⟩ := p.head _ g
    unfold Product.moving
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := p.shift j g c e l d
  have len : (upgrade T (j+d)).length=(upgrade T j).length := by rw [←w,lift_len]
  have v : 2 < (upgrade T j).length := by rw [upgrade_len];have := s.pos g;omega
  rw [Product.moving,Product.moving,lift_append,w,len]
  congr 1
  simp [liftAt,mapRow,readLevel,sh,show 3<c by omega,e,show ¬ j<c by omega,
    show ¬j+(upgrade T j).length-2<c by omega,show ¬j+(upgrade T j).length<c by omega,
    show ¬j+(upgrade T j).length+1<c by omega]
  omega

theorem Advances.moving_rank (s : Advances T F) (e : EpsilonRange F)
    (h : Block U (F a)) (l : 0<U.length) :
    Block (U++moving T (slot U)) (diagonalStep F (F a)) := by
  have g := slot_gt l
  have n : 2 < (Product.upgrade T (slot U)).length := by rw [upgrade_len];have := s.pos g;omega
  have k : ∃ b, Block (U++Product.upgrade T (slot U)) b := by
    have v := s.after a
    exact ⟨_,(v.derivative (fun _=>e _) (e _)).enter h l⟩
  obtain ⟨_,q⟩ := k
  have b : slot U+2<slot (U++Product.upgrade T (slot U)) := by rw [slot_add];omega
  have w := s.self_level e h l
  rw [higher_at] at w
  have cp := copy_readLevel h.root.valid q.root.valid l n
  have j : slot (U++Product.upgrade T (slot U))-2=slot (U++T (slot U)) := by
    rw [slot_add,slot_add U (T _),upgrade_len];omega
  rw [j,←as_layer] at cp
  rw [moving,←List.append_assoc,←slot_add]
  exact transient_rank q (readLevel_upper g b) (readLevel_at g b)
    (stable_append_unsuitable q.root.stable (by simp [suitable,readLevel])) cp w.root w.rank


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.moving_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.moving
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.moving_rank

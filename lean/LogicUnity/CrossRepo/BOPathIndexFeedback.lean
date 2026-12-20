import LogicUnity.CrossRepo.BOPathIndexRead

/-!
# From an index step to the index x + F(x)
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


def feed (T : ℕ → Pat) (j : ℕ) := T j ++ [back j (j+(T j).length)]

theorem Segment.feed (s : Segment T) : Segment (Product.feed T) := by
  constructor
  · intro j g
    obtain ⟨R,e⟩ := s.head _ g
    unfold Product.feed
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := s.shift j g c e l d
  have len : (T (j+d)).length=(T j).length := by rw [←w,lift_len]
  rw [Product.feed,Product.feed,lift_append,w,len]
  congr 1
  simp [liftAt,mapRow,back,sh,show 3<c by omega,e,show ¬ j<c by omega,
    show ¬j+(T j).length<c by omega,show ¬j+(T j).length+1<c by omega]
  omega

theorem Advances.feed_rank (s : Advances T F) (h : Block U (F a)) (l : 0<U.length) :
    Block (U++feed T (slot U)) (F (a+F a)) := by
  have g := slot_gt l
  have n := s.pos g
  have k := s.step h l
  have e : slot U < slot (U++T (slot U)) := by rw [slot_add];omega
  have w := s.index h h l
  rw [place_at] at w
  have cp := copy_back h.root.valid k.root.valid l n
  rw [←as_layer] at cp
  rw [feed,←List.append_assoc,←slot_add]
  exact transient_rank k (back_upper g e) (back_at g e)
    (back_stable l k.root.stable (s.head _ g) _) cp w.root w.rank

def capStep (T : ℕ → Pat) (j : ℕ) :=
  T j ++ [nodeRow j (j+(T j).length)]

theorem Segment.cap (s : Segment T) : Segment (capStep T) := by
  constructor
  · intro j g
    obtain ⟨R,e⟩ := s.head _ g
    unfold capStep
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := s.shift j g c e l d
  have len : (T (j+d)).length=(T j).length := by rw [←w,lift_len]
  rw [capStep,capStep,lift_append,w,len]
  congr 1
  rw [lift_row (by omega : 3≤c)
    (by omega : 3≤j) (by omega : c≤j+(T j).length),sh,if_neg (by omega : ¬j<c)]
  rw [show j+(T j).length+d=j+d+(T j).length by omega]

theorem cap_eq (T : ℕ → Pat) (U : Pat) :
    U++capStep T (slot U)=closeAt U (T (slot U)) := by
  rw [capStep,closeAt,slot_add,List.append_assoc]


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.feed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.feed_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.cap
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.cap_eq

import LogicUnity.CrossRepo.BOPathIndexCofinal

/-!
# Attaching an index above the two rows of a derivative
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


def pairAt (j k : ℕ) : Pat := [back j k,nodeRow j (k+1)]

def higher (V : Pat) (T : ℕ → Pat) (j : ℕ) :=
  T j ++ placed (pairAt j) V (j+(T j).length)

theorem higher_len (V : Pat) (T : ℕ → Pat) (j : ℕ) :
    (higher V T j).length=(T j).length+2+V.length := by
  simp [higher,placed,relabel,pairAt]
  omega

theorem higher_unit (T : ℕ → Pat) : higher [] T = upgrade T := by
  funext j
  rw [upgrade_eq]
  simp [higher,placed,pairAt,relabel]

theorem higher_at (T : ℕ → Pat) (U V : Pat) :
    U++higher V T (slot U)=
      layer (slot (U++T (slot U))-3) (U++upgrade T (slot U)) V := by
  rw [higher,←List.append_assoc,←slot_add,place_at,upgrade_eq,slot_add U (T _),List.append_assoc]
  rfl

theorem pair_shift (g : 4 < j) (_p : j < k) (e : 4 < c) (h : c ≤ k) (d : ℕ) :
    liftAt c d (pairAt j k)=pairAt (sh c d j) (k+d) := by
  change liftAt c d ([back j k] ++ [nodeRow j (k+1)]) =
    [back (sh c d j) (k+d)] ++ [nodeRow (sh c d j) (k+d+1)]
  rw [lift_append,lift_row (by omega) (by omega) (by omega),show k+1+d=k+d+1 by omega]
  congr 1
  simp [liftAt,mapRow,back,sh,show 3<c by omega,e,show ¬ k<c by omega,
    show ¬ k+1<c by omega]
  omega

theorem placed_pair_shift (g : 4 < j) (p : j < k) (V : Pat)
    (e : 4 < c) (h : c ≤ k) (d : ℕ) :
    liftAt c d (placed (pairAt j) V k)=placed (pairAt (sh c d j)) V (k+d) := by
  have eq := pair_shift g p e h d
  have sz : (pairAt (sh c d j) (k+d)).length=(pairAt j k).length := by rw [←eq,lift_len]
  simp only [placed,lift_append,eq,sz]
  congr 1
  simp only [liftAt,relabel,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun x _=>shift_jump (g.trans p) e h (by simp [pairAt]) _ _

theorem Segment.higher (s : Segment T) (V : Pat) : Segment (Product.higher V T) := by
  constructor
  · intro j g
    obtain ⟨R,e⟩ := s.head _ g
    unfold Product.higher
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := s.shift j g c e l d
  have len : (T (j+d)).length=(T j).length := by rw [←w,lift_len]
  have p := s.pos g
  rw [Product.higher,Product.higher,lift_append,w,len,placed_pair_shift g (by omega) V e
    (by omega),sh,if_neg (by omega : ¬ j < c)]
  rw [show j+(T j).length+d=j+d+(T j).length by omega]


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.higher_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.higher_unit
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.higher_at
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.pair_shift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.placed_pair_shift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.higher

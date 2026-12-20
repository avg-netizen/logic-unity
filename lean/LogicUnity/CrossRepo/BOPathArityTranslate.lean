import LogicUnity.CrossRepo.BOPathArityFrame

/-!
# Repeating the same input coordinate without changing its earlier anchor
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


theorem placed_frame_shift (r : ℕ) (g : 4 < j) (p : j < k) (V : Pat)
    (e : 4 < c) (h : c ≤ k) (d : ℕ) :
    liftAt c d (placed (frame r j) V k)=placed (frame r (sh c d j)) V (k+d) := by
  have eq := frame_shift r g p e h d
  have sz : (frame r (sh c d j) (k+d)).length=(frame r j k).length := by rw [←eq,lift_len]
  simp only [placed,lift_append,eq,sz]
  congr 1
  simp only [liftAt,relabel,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun x _=>shift_jump (g.trans p) e h (by rw [frame_len];exact width_pos _) _ _

theorem Segment.embedAt (r : ℕ) (s : Segment T) (V : Pat) : Segment (Product.embedAt r V T) := by
  constructor
  · intro j g
    obtain ⟨R,e⟩ := s.head _ g
    unfold Product.embedAt
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := s.shift j g c e l d
  have len : (T (j+d)).length=(T j).length := by rw [←w,lift_len]
  have p := s.pos g
  rw [Product.embedAt,Product.embedAt,lift_append,w,len,placed_frame_shift r g (by omega) V e
    (by omega),sh,if_neg (by omega : ¬ j < c)]
  rw [show j+(T j).length+d=j+d+(T j).length by omega]

theorem embedAt_at (r : ℕ) (T : ℕ → Pat) (U V : Pat) :
    U++embedAt r V T (slot U)=
      layer (slot (U++T (slot U))-3) (U++grow r T (slot U)) V := by
  rw [embedAt,←List.append_assoc,←slot_add,place_at,grow,slot_add U (T _),List.append_assoc]

theorem frame_first (r : ℕ) (j : ℕ) (U V : Pat) :
    U++placed (frame r j) (V++[nodeRow 3 (slot V)]) (slot U)=
      closeAt U (placed (frame r j) V (slot U)) := by
  have e : jump (slot U-3) (U++frame r j (slot U)).length 3=slot U := by
    rw [jump,if_pos rfl,List.length_append,slot_eq]
    rw [frame_len]
    have := width_pos r
    omega
  rw [place_at,closeAt,place_at]
  unfold slot
  rw [layer_node (by simp) le_rfl]
  exact congrArg (fun x=>_++[nodeRow x _]) e

theorem embedAt_open (r : ℕ) (T : ℕ → Pat) (U V : Pat) :
    U++embedAt r V T (slot U)=U++T (slot U) ++
      placed (frame r (slot U)) V (slot (U++T (slot U))) := by
  rw [embedAt,slot_add,List.append_assoc]

theorem embedAt_first (r : ℕ) (T : ℕ → Pat) (U V : Pat) :
    U++embedAt r (V++[nodeRow 3 (slot V)]) T (slot U)=
      closeAt (U++T (slot U)) (placed (frame r (slot U)) V (slot (U++T (slot U)))) := by
  rw [embedAt_open,frame_first]

theorem frame_iter (r : ℕ) (s : Segment T) (l : 0<U.length) (V : Pat) (n : ℕ) :
    sequence (U++T (slot U)) (placed (frame r (slot U)) V (slot (U++T (slot U)))) n=
    U++((embedAt r V)^[n] T) (slot U) := by
  have g := slot_gt l
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (s.pos g)
  induction n with
  | zero => rw [sequence_zero];rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',embedAt_open,←ih,sequence_step,sequence_slot,
      placed_frame_shift r g p V (g.trans p) le_rfl,sh,if_pos p]

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.placed_frame_shift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.embedAt
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.embedAt_at
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.frame_first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.embedAt_open
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.embedAt_first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.frame_iter

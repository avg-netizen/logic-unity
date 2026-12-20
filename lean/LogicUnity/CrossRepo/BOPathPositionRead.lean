import LogicUnity.CrossRepo.BOPathPositionCoefficient

/-!
# A literal reader taking the current rank as coefficient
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

def withReader (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (j : ℕ) := attach A T j++
  [readAt j (j+(T j).length) (j+(attach A T j).length)]

theorem Frames.reader (t : Frames A) (s : Segment T) : Segment (withReader A T) := by
  have p := t.attach s
  constructor
  · intro j g
    obtain ⟨R,e⟩ := p.head _ g
    unfold withReader
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := p.shift j g c e l d
  have len : (Product.attach A T (j+d)).length=(Product.attach A T j).length := by rw [←w,lift_len]
  have h : (T (j+d)).length=(T j).length := by rw [←s.shift _ g _ e l,lift_len]
  rw [withReader,withReader,lift_append,w,len,h]
  congr 1
  simp [liftAt,mapRow,readAt,sh,show 3<c by omega,e,show ¬ j<c by omega,
    show ¬j+(T j).length<c by omega,show ¬j+(Product.attach A T j).length<c by omega,
    show ¬j+(Product.attach A T j).length+1<c by omega]
  omega

theorem Position.read (t : Position A π) (s : Jumps T F)
    (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length) :
    Block (U++withReader A T (slot U)) (sliding π F z) := by
  have g := slot_gt l
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (s.pos g)
  have q : slot (U++T (slot U)) < slot (U++attach A T (slot U)) := by
    rw [slot_add,slot_add,attach,List.length_append,←Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (t.pos _ _)
  have b := (t.atOne s).step h e l
  have w := (t.coefficient h s).step h e l
  rw [inscribe_layer] at w
  have cp := copy_readAt h.root.valid b.root.valid l p q
  rw [←as_layer] at cp
  rw [withReader,←List.append_assoc,←slot_add,←slot_add]
  exact transient_rank b (readAt_upper g p q) (readAt_at g p q)
    (stable_append_unsuitable b.root.stable (by simp [suitable,readAt])) cp w.root w.rank

theorem Position.copies (t : Position A π) (s : Jumps T F)
    (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length) (n : ℕ) :
    Block (sequence U (withReader A T (slot U)) n) ((sliding π F)^[n] z) := by
  induction n with
  | zero => rw [sequence_zero];exact h
  | succ n ih =>
    have r : (ω:O)^((sliding π F)^[n] z)=(sliding π F)^[n] z := by
      cases n with
      | zero => exact e
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact sliding_eps s.normal s.eps _ _
    rw [(t.toFrames.reader s.toSegment).repeat_step l,Function.iterate_succ_apply']
    exact t.read s ih r (by simp only [sequence,List.length_append];omega)

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Frames.reader
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Position.read
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Position.copies

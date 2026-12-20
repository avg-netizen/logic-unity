import LogicUnity.CrossRepo.BOPathPositionDiagonal

/-!
# Two labels retained while a position is written

An admissible frame must be nonempty and translate both parameters
correctly under every relevant shift. Its length can depend on them.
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

structure Frames (A : ℕ → ℕ → Pat) : Prop where
  pos : ∀ j k, 0<(A j k).length
  shift : ∀ ⦃j k⦄, 4<j → j<k → ∀ ⦃c⦄, 4<c → c≤k → ∀ d,
    liftAt c d (A j k)=A (sh c d j) (k+d)

def attach (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (j : ℕ) := T j ++ A j (j+(T j).length)
def writeAt (A : ℕ → ℕ → Pat) (V : Pat) (j : ℕ) := placed (A j) V
def inscribe (A : ℕ → ℕ → Pat) (V : Pat) := attach (writeAt A V)
def ReachesLevel (A : ℕ → ℕ → Pat) (π : O) :=
  ∀ ⦃T F⦄, Jumps T F → Jumps (attach A T) (firstLevel F π)
structure Position (A : ℕ → ℕ → Pat) (π : O) : Prop extends Frames A where
  atOne : ReachesLevel A π

theorem pair_frame : Frames pairAt := by
  exact ⟨fun _ _=>show 0<2 by decide,fun _ _ g p _ e l d=>pair_shift g p e l d⟩

theorem position_zero : Position pairAt 0 := by
  refine ⟨pair_frame,?_⟩
  intro T F s
  have h := all_rungs 0 s
  rw [fin_sec_eq _ s.normal (s.eps.pos 0),Nat.cast_zero] at h
  exact h

theorem write_shift {R S : ℕ → Pat} (g : 4<k) (e : 4<c) (l : c≤k)
    (w : liftAt c d (R k)=S (k+d)) (h : 0<(R k).length) (V : Pat) :
    liftAt c d (placed R V k)=placed S V (k+d) := by
  have sz : (S (k+d)).length=(R k).length := by rw [←w,lift_len]
  simp only [placed,lift_append,w,sz]
  congr 1
  simp only [liftAt,relabel,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun x _=>shift_jump g e l h _ _

theorem Frames.write (h : Frames A) (V : Pat) : Frames (writeAt A V) := by
  constructor
  · intro j k
    have := h.pos j k
    rw [writeAt,placed,List.length_append]
    omega
  intro j k g p c e l d
  exact write_shift (g.trans p) e l (h.shift g p e l d) (h.pos _ _) _

theorem Frames.attach (h : Frames A) (s : Segment T) : Segment (Product.attach A T) := by
  constructor
  · intro j g
    obtain ⟨R,e⟩ := s.head _ g
    unfold Product.attach
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have w := s.shift j g c e l d
  have len : (T (j+d)).length=(T j).length := by rw [←w,lift_len]
  have p := s.pos g
  rw [Product.attach,Product.attach,lift_append,w,len,h.shift g (by omega) e
    (by omega),sh,if_neg (by omega : ¬ j < c)]
  rw [show j+(T j).length+d=j+d+(T j).length by omega]

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.pair_frame
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.position_zero
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.write_shift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Frames.write
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Frames.attach

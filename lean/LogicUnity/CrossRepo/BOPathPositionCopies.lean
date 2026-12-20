import LogicUnity.CrossRepo.BOPathPositionInduction

/-!
# Iterating a literal coordinate at an arbitrary position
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

theorem placed_first (T : ℕ → Pat) (U V : Pat) (s : 0<(T (slot U)).length) :
    U++placed T (V++[nodeRow 3 (slot V)]) (slot U)=closeAt U (placed T V (slot U)) := by
  have e : jump (slot U-3) (U++T (slot U)).length 3=slot U := by
    rw [jump,if_pos rfl,List.length_append,slot_eq]
    rw [slot_eq] at s
    omega
  rw [place_at,closeAt,place_at]
  unfold slot
  rw [layer_node (by simp) le_rfl]
  exact congrArg (fun x=>_++[nodeRow x _]) e

theorem inscribe_empty (A : ℕ → ℕ → Pat) : inscribe A [] T=attach A T := by
  funext j
  simp [inscribe,attach,writeAt,placed,relabel]

theorem inscribe_open (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (U V : Pat) :
    U++inscribe A V T (slot U)=U++T (slot U)++
      placed (A (slot U)) V (slot (U++T (slot U))) := by
  rw [inscribe,attach,writeAt,slot_add,List.append_assoc]

theorem inscribe_layer (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (U V : Pat) :
    U++inscribe A V T (slot U)=
      layer (slot (U++T (slot U))-3) (U++attach A T (slot U)) V := by
  rw [inscribe_open,place_at,attach,slot_add,List.append_assoc]

theorem inscribe_iter (t : Frames A) (s : Segment T) (l : 0<U.length) (V : Pat) (n : ℕ) :
    sequence (U++T (slot U)) (placed (A (slot U)) V (slot (U++T (slot U)))) n=
    U++((inscribe A V)^[n] T) (slot U) := by
  have g := slot_gt l
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (s.pos g)
  induction n with
  | zero => rw [sequence_zero];rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',inscribe_open,←ih,sequence_step,sequence_slot]
    have u := (t.write V).shift g p (g.trans p) le_rfl
    unfold writeAt at u
    simp only [sh,if_pos p] at u
    rw [u]

theorem dyadic_cofinal (p : 0<b) :
    (∀ m : ℕ,b*((2^(m+1) : ℕ) : O)<b*ω) ∧ b*ω=⨆ m : ℕ,b*((2^(m+1) : ℕ) : O) := by
  refine ⟨fun m=>(isNormal_mul_right p).strictMono (natCast_lt_omega0 _),?_⟩
  rw [dyadic_subseq (f:=fun n : ℕ=>b*(n : O)) (by
    intro i j v
    exact mul_le_mul_right (by exact_mod_cast v) _),←Ordinal.mul_iSup,iSup_natCast]

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.placed_first
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.inscribe_empty
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.inscribe_open
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.inscribe_layer
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.inscribe_iter
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.dyadic_cofinal

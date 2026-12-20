import LogicUnity.CrossRepo.BOPathArityAll

/-!
# Composing coordinates and skipping zero entries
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
variable {W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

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


open FiniteArityVeblen (V V_cons)

inductive Vector : List (Option Pat) → List O → Prop
  | nil : Vector [] []
  | zero {p l} : Vector p l → Vector (none::p) (0::l)
  | entry {p l B c} : Block B c → Vector p l → Vector (some B::p) (c::l)

def compile : List (Option Pat) → (ℕ → Pat) → (ℕ → Pat)
  | [],T => T
  | none::p,T => compile p T
  | some W::p,T => compile p (embedAt p.length W T)

def cost : List (Option Pat) → ℕ
  | [] => 0
  | none::p => cost p
  | some W::p => width p.length + W.length + cost p

variable {ps : List (Option Pat)} {bs : List O}

theorem compile_len (ps : List (Option Pat)) (T : ℕ → Pat) (j : ℕ) :
    (compile ps T j).length=(T j).length+cost ps := by
  induction ps generalizing T with
  | nil => rfl
  | cons t ps ih =>
    cases t with
    | none => exact ih T
    | some W => rw [compile,cost,ih,embed_len];omega

theorem Vector.len (k : Vector ps bs) : ps.length=bs.length := by
  induction k <;>simp_all

theorem Vector.jumps (k : Vector ps bs) (s : Jumps T F) :
    Jumps (compile ps T) (V F bs) := by
  induction k generalizing T F with
  | nil => exact s
  | zero _ ih =>
    rw [compile,V_cons,sec_zero _ s.normal (s.eps.pos 0)]
    exact ih s
  | @entry p l B c h w ih =>
    rw [compile,V_cons,w.len]
    exact ih (s.coordinate _ h)

theorem Vector.next (k : Vector ps bs) (s : Jumps T F) (h : Block U z) (e : (ω:O)^z=z)
    (l : 0<U.length) :
    Block (U++compile ps T (slot U)) (nextOf (V F bs) z) :=
  (k.jumps s).step h e l

theorem Vector.index (k : Vector ps bs) (s : Jumps T F) (h : Block U (V F bs a))
    (l : 0<U.length) (q : Block W b) :
    Block (U++placed (compile ps T) W (slot U)) (V F bs (a+b)) :=
  (k.jumps s).advances.index q h l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.compile_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Vector.len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Vector.jumps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Vector.next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Vector.index

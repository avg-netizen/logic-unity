import LogicUnity.CrossRepo.RealizeProductColour

/-!
# The elementary action of a finite product

The list representation is literal. Its interpretation in any model
of Laver's laws has the given composition, application and critical
actions. A product of increasing terms has the first selected cut.
-/

namespace LogicUnity.CrossRepo.RealizeProducts

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)

open Filter Topology Hindman RealizeObservers
attribute [local instance] Ultrafilter.semigroup

variable {A B : Stream' Stack} {P Q : Ultrafilter Stack} {p q : Point} {t r : Stack}


def assemble : LTerm → List LTerm → Code
  | a, [] => RealizeQiComparison.pure a
  | a, b::xs => .comp (RealizeQiComparison.pure a) (assemble b xs)

def expression (t : Stack) := assemble t.1 t.2

theorem interpret_list (a : LTerm) (xs : List LTerm) :
    codePoint (assemble a xs) = combine (a::xs) := by
  induction xs generalizing a with
  | nil => rw [assemble,code_pure,combine,combine,comp_top]
  | cons _ _ ih => rw [assemble,codePoint,code_pure,ih,combine,combine,combine]

theorem expression_point (t : Stack) : codePoint (expression t) = profile t :=
  interpret_list _ _

theorem expression_index (t : Stack) : At (profile t) (index H (expression t)) := by
  intro n
  rw [←expression_point,read_point,zero_iff H]

theorem equal_points (a b : Code) :
    codePoint a = codePoint b ↔ ∀ n, residue n a = residue n b := by
  simp only [←read_point]
  exact ⟨fun h n => by rw [h],RealizeLaverLimit.ext _ _⟩

theorem Block.first {f : ℕ → Code} (h : Block (packets f) n i t)
    : ∃ k, i ≤ k ∧ k < n ∧ index H (expression t) = index H (f k) := by
  obtain ⟨k,b,d,q⟩ := h.read
  exact ⟨k,b,d,(expression_index H _).unique fun r => (q r).trans (record H f k r)⟩

theorem Block.lower {f : ℕ → Code} (h : Block (packets f) n i t)
    (l : StrictMono (index H ∘ f)) : index H (f i) ≤ index H (expression t) := by
  obtain ⟨k,b,_,q⟩ := h.first H
  exact (l.monotone b).trans_eq q.symm

include L

theorem evaluates (a b : Code) : W a = W b ↔ codePoint a = codePoint b := by
  rw [equality (RealizeHull.levels E j) j L,equal_points]

theorem packet_eval (c : Code) : W (expression (packet c)) = W c := by
  rw [evaluates j L,expression_point,profile_packet]

theorem product_eval (t r : Stack) :
    W (expression (t*r)) = C.comp (W (expression t)) (W (expression r)) := by
  change _ = W (.comp (expression t) (expression r))
  rw [evaluates j L,codePoint,expression_point,expression_point,expression_point,profile_mul]

theorem image_eval (c : Code) (t : Stack) :
    W (expression (actList c t)) = E.app (W c) (W (expression t)) := by
  change _ = W (.app c (expression t))
  rw [evaluates j L,codePoint,expression_point,expression_point,on_profile]

def mover (C : ComposeLaws E) (j : E.A) (t : Stack) := D.onMap E (eval C j (expression t))

theorem product_action (t r : Stack) (y : Y) :
    mover D C j (t*r) y = mover D C j t (mover D C j r y) := by
  rw [mover,product_eval j L]
  exact (D.onComposition E C).act_comp _ _ _

theorem image_action (c : Code) (t : Stack) (y : Y) :
    mover D C j (actList c t) (D.onMap E (W c) y) = D.onMap E (W c) (mover D C j t y) := by
  rw [mover,image_eval j L]
  exact (D.onAlgebra E).act_app (W c) (W (expression t)) y

include H

theorem mover_fixed (t : Stack) (y : Y) :
    mover D C j t y = y ↔ y < mark D j (index H (expression t)) := by
  rw [mover,fixed_all,cut_mark D j L H]

theorem tail_fixes {f : ℕ → Code} (l : StrictMono (index H ∘ f)) (i : ℕ)
    {y : Y} (b : y < mark D j (index H (f i))) (a : t ∈ FP ((packets f).drop i)) :
    mover D C j t y = y := by
  obtain ⟨_,h⟩ := block_of_fp a
  exact (mover_fixed D j L H _ _).mpr (b.trans_le ((mark_mono D j).monotone (h.lower H l)))

end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.expression_point
#print axioms LogicUnity.CrossRepo.RealizeProducts.expression_index
#print axioms LogicUnity.CrossRepo.RealizeProducts.Block.first
#print axioms LogicUnity.CrossRepo.RealizeProducts.Block.lower
#print axioms LogicUnity.CrossRepo.RealizeProducts.packet_eval
#print axioms LogicUnity.CrossRepo.RealizeProducts.product_eval
#print axioms LogicUnity.CrossRepo.RealizeProducts.image_eval
#print axioms LogicUnity.CrossRepo.RealizeProducts.product_action
#print axioms LogicUnity.CrossRepo.RealizeProducts.image_action
#print axioms LogicUnity.CrossRepo.RealizeProducts.mover_fixed
#print axioms LogicUnity.CrossRepo.RealizeProducts.tail_fixes

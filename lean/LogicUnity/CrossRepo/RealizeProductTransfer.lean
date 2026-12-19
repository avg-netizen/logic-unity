import LogicUnity.CrossRepo.RealizeProductSeparation

/-!
# The exact precision of all products on a tail

A single generator detects whether a product acts trivially on
all contextual experiments below a mark. This gives the sharp
uniform bound, including all transports in the sufficient direction.
The actual free idempotents and all their transported copies recover
equality of arbitrary compiler actions.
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

variable {f : ℕ → Code}

include L

theorem precision (t : Stack) (n : ℕ) :
    Tests D (Set.Iio (mark D j n)) C j (run t .gen) .gen ↔ (profile t).val n = 2^n := by
  rw [classification D j L,cut_prefix,kernel_edge,←read_point,←read_point,run_at]
  have e := congrArg (fun z : Point => z.val n) (top_app (codePoint .gen))
  change (app top (codePoint .gen)).val n = (codePoint .gen).val n at e
  rw [←e,app_at,app_at]
  refine ⟨fun h => ?_,fun h => by rw [h];rfl⟩
  change value (2^n) (profile t |>.val n) 1 = value (2^n) (top.val n) 1 at h
  rw [← prev_first (RealizeLaverLimit.range (profile t) n),h,
    prev_first (RealizeLaverLimit.range top n)]
  rfl

theorem uniform (e : (profile t).val n = 2^n) (a : Code) :
    Tests D (Set.Iio (mark D j n)) C j (run t a) a := by
  rw [classification D j L,cut_prefix,kernel_edge,←read_point,←read_point,run_at]
  calc
    _ = (app top (codePoint a)).val n := by rw [app_at,app_at,e];rfl
    _ = _ := by rw [top_app]

include H

theorem exact_tail (l : StrictMono (index H ∘ f)) (n i : ℕ) :
    (∀ t ∈ FP ((packets f).drop i), ∀ a,
      Tests D (Set.Iio (mark D j n)) C j (run t a) a) ↔ n ≤ index H (f i) := by
  constructor
  · intro h
    have m : (packets f).get i ∈ FP ((packets f).drop i) := by
      rw [←Stream'.head_drop]; exact FP.head _
    exact (record H f i n).mp ((precision D j L _ _).mp (h _ m .gen))
  intro d t m a
  obtain ⟨_,b⟩ := block_of_fp m
  exact uniform D j L ((expression_index H _ _).mpr (d.trans (b.lower H l))) a

theorem all_images (l : StrictMono (index H ∘ f)) (d : n ≤ index H (f i))
    (e : t ∈ FP ((packets f).drop i)) (c a : Code) :
    Tests D (Set.Iio (mark D j n)) C j (run (actList c t) a) a := by
  have z := (precision D j L _ _).mp ((exact_tail D j L H l n i).mpr d _ e .gen)
  apply uniform D j L
  rw [on_profile,app_at,z]
  exact dyadic_top n _ (RealizeLaverLimit.range (codePoint c) n).1
    (RealizeLaverLimit.range (codePoint c) n).2

theorem transfer (l : StrictMono (index H ∘ f)) :
    ∃ P, FreeIdem P ∧ Tails (packets f) P ∧
      (∀ a b, Experiments D C j P a b ↔ W a = W b) ∧
      ∀ c, FreeIdem (liftList c P) ∧ Tails ((packets f).map (actList c)) (liftList c P) ∧
        liftList c P ≠ P ∧ ∀ a b, Experiments D C j (liftList c P) a b ↔ W a = W b := by
  obtain ⟨P,e,h,v⟩ := at_infinity H l
  refine ⟨P,e,h,fun a b => ?_,fun c => ⟨lift_idempotent c e,h.map c,no_fixed P c,?_⟩⟩
  · rw [observation D j L,v,kernel_top,equality H j L]
  intro a b
  rw [observation D j L,lift_profile,v,app_top,kernel_top,equality H j L]

open RealizeBranches (AtLimit pointCode)

theorem limit_transfer {G : Pat} {T : Deck} (h : AtLimit C j G T) :
    ∃ P, FreeIdem P ∧ Tails (packets (pointCode G T)) P ∧
      (∀ a b, Experiments D C j P a b ↔ W a = W b) ∧
      ∀ c, FreeIdem (liftList c P) ∧
        Tails ((packets (pointCode G T)).map (actList c)) (liftList c P) ∧
        liftList c P ≠ P ∧ ∀ a b, Experiments D C j (liftList c P) a b ↔ W a = W b :=
  transfer D j L H (ind_mono j L H h)


end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.precision
#print axioms LogicUnity.CrossRepo.RealizeProducts.uniform
#print axioms LogicUnity.CrossRepo.RealizeProducts.exact_tail
#print axioms LogicUnity.CrossRepo.RealizeProducts.all_images
#print axioms LogicUnity.CrossRepo.RealizeProducts.transfer
#print axioms LogicUnity.CrossRepo.RealizeProducts.limit_transfer

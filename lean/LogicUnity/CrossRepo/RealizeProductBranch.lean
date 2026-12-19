import LogicUnity.CrossRepo.RealizeProductAction

/-!
# Products on a literal limit branch

The first selected point is the exact critical point. The sequence
of finite iterates to be fixed by successive tails can be prescribed
arbitrarily. Arbitrary compiler actions preserve this conclusion on
the respective images.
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

open ImageMover
open RealizeBranches (AtLimit pointCode Stage leg leg_range)
variable {G : Pat} {T : Deck} (h : AtLimit C j G T)
local notation "X" => D.includeOld h.mono ∘ seed (M:=U)
local notation "F" => pointCode G T
local notation "d" => RealizeBranches.width G

include h L H

theorem ind_mono : StrictMono (index H ∘ pointCode G T) := by
  intro i k l
  exact (RealizeQiUniversality.pin_order H j L _ _).mp (h.mono l)

theorem on_point (i : ℕ) : mark D j (index H ((F) i)) = (X) i := by
  rw [Function.comp_apply,D.axis,mark,←critical H j L];rfl

theorem first_move (e : t ∈ FP ((packets (F)).drop i)) :
    Elementary (mover D C j t) ∧ ∃ k, i ≤ k ∧ MoverI (mover D C j t) ((X) k) := by
  obtain ⟨_,b⟩ := block_of_fp e
  obtain ⟨k,l,_,a⟩ := b.first H
  refine ⟨D.el (E.act_strictMono _),k,l,?_⟩
  rw [←on_point D j L H h,←a,←cut_mark D j L H]
  exact D.movers E _

theorem bound (e : t ∈ FP ((packets (F)).drop i)) {y : Y} (b : y < (X) i) :
    mover D C j t y = y := by
  rw [←on_point D j L H h] at b
  exact tail_fixes D j L H (ind_mono j L H h) _ b e

theorem stage_fixed (e : t ∈ FP ((packets (F)).drop ((d) n + 2)))
    (x : Stage U (d) n) : mover D C j t (h.charts.finite D n x) = h.charts.finite D n x := by
  apply bound D j L H h e
  rw [←h.charts.triangle,Function.comp_apply]
  exact (D.chart_el h.mono).mono ((leg_range U _ _ _).mp ⟨x,rfl⟩)

variable {Z : Type*} [_root_.Finite Z]

theorem protected_products (paint : Stack → Z) (stage : ℕ → ℕ) :
    ∃ z B f, Regroup (packets (F)) B f ∧ (∀ t ∈ FP B, paint t = z) ∧
      ∀ n, ∀ t ∈ FP (B.drop n),
        (Elementary (mover D C j t) ∧ ∃ k, (d) (stage n) + 2 ≤ k ∧
          MoverI (mover D C j t) ((X) k)) ∧
        ∀ x : Stage U (d) (stage n),
          let y := h.charts.finite D (stage n) x
          mover D C j t y = y ∧
          ∀ c, mover D C j (actList c t) (D.onMap E (W c) y) = D.onMap E (W c) y := by
  obtain ⟨P,e,a,_⟩ := at_infinity H (ind_mono j L H h)
  obtain ⟨z,B,f,g,l,b⟩ := colour e a paint (fun n => (d) (stage n) + 2)
  refine ⟨z,B,f,g,b,?_⟩
  intro n t r
  have q := fp_drop (l n) (g.tail n r)
  refine ⟨first_move D j L H h q,?_⟩
  intro x
  have u := stage_fixed D j L H h q x
  exact ⟨u,fun c => (image_action D j L c t _).trans (congrArg (D.onMap E (W c)) u)⟩

end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.ind_mono
#print axioms LogicUnity.CrossRepo.RealizeProducts.on_point
#print axioms LogicUnity.CrossRepo.RealizeProducts.first_move
#print axioms LogicUnity.CrossRepo.RealizeProducts.bound
#print axioms LogicUnity.CrossRepo.RealizeProducts.stage_fixed
#print axioms LogicUnity.CrossRepo.RealizeProducts.protected_products

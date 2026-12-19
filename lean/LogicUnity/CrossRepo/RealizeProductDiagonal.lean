import LogicUnity.CrossRepo.RealizeProductBranch

/-!
# One sequence for countably many observations

The i-th large set controls all products from position i onwards.
This allows a different finite palette and compiler action at each
position. Already settled requirements persist on subsequent tails.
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


theorem diagonal (e : FreeIdem P) (h : Tails A P) (S : ℕ → Large P) (rate : ℕ → ℕ) :
    ∃ B f, Regroup A B f ∧ (∀ n, rate n ≤ f n) ∧ ∀ n, FP (B.drop n) ⊆ (S n).val := by
  choose t m R step using choose_step e h
  let st : ℕ → ℕ × Large P :=
    Nat.rec (rate 0,S 0) (fun n g => (max (rate (n+1)) (m g.2 g.1),
      ⟨(R g.2 g.1).val ∩ (S (n+1)).val,inter_mem (R g.2 g.1).prop (S (n+1)).prop⟩))
  let B : Stream' Stack := fun i => t (st i).2 (st i).1
  let f := fun i => (st i).1
  have z (i) := step (st i).2 (st i).1
  have incl (n) : (st n).2.val ⊆ (S n).val := by
    cases n with
    | zero => exact Set.Subset.rfl
    | succ _ => exact fun _ b => b.2
  refine ⟨B,f,⟨fun i => (z i).1.later (le_max_right _ _)⟩,?_,?_⟩
  · rintro (_|n)
    · exact le_rfl
    exact le_max_left _ _
  intro n x b
  exact incl n (all_products (S:=fun i => (st i).2.val) (B:=B)
    (fun i => (z i).2.1) (fun i _ a => (z i).2.2.1 a.1)
    (fun i _ a => (z i).2.2.2 _ a.1) b)

variable {Z : ℕ → Type*} [∀ i, _root_.Finite (Z i)]

theorem many (e : FreeIdem P) (h : Tails A P) (paint : ∀ i, Stack → Z i)
    (rate : ℕ → ℕ) :
    ∃ z : ∀ i, Z i, ∃ B f, Regroup A B f ∧ (∀ n, rate n ≤ f n) ∧
      ∀ i, ∀ t ∈ FP (B.drop i), paint i t = z i := by
  choose z eq using fun i => Ultrafilter.eq_pure_of_finite (P.map (paint i))
  have l (i) : ∀ᶠ x in (↑(P.map (paint i)) : Filter (Z i)), x = z i := by
    rw [eq,Ultrafilter.coe_pure];simp
  obtain ⟨B,f,g,u,b⟩ := diagonal e h (fun i => ⟨{t | paint i t = z i},l i⟩) rate
  exact ⟨z,B,f,g,u,fun i _ m => b i m⟩

open ImageMover
open RealizeBranches (AtLimit pointCode Stage leg leg_range)
variable {G : Pat} {T : Deck} (h : AtLimit C j G T)
local notation "X" => D.includeOld h.mono ∘ seed (M:=U)
local notation "F" => pointCode G T
local notation "d" => RealizeBranches.width G

include h L H

theorem branch_many (paint : ∀ i, Stack → Z i) (stage : ℕ → ℕ) (cs : ℕ → Code) :
    ∃ z : ∀ i, Z i, ∃ B f, Regroup (packets (F)) B f ∧
      (∀ c, Regroup ((packets (F)).map (actList c)) (B.map (actList c)) f) ∧
      ∀ n, ∀ t ∈ FP (B.drop n),
        paint n (actList (cs n) t) = z n ∧
        (Elementary (mover D C j t) ∧ ∃ k, (d) (stage n) + 2 ≤ k ∧
          MoverI (mover D C j t) ((X) k)) ∧
        ∀ x : Stage U (d) (stage n),
          let y := h.charts.finite D (stage n) x
          mover D C j t y = y ∧
          ∀ c, mover D C j (actList c t) (D.onMap E (W c) y) = D.onMap E (W c) y := by
  obtain ⟨P,e,a,_⟩ := at_infinity H (ind_mono j L H h)
  obtain ⟨z,B,f,g,l,b⟩ := many (Z:=Z) e a (fun i => paint i ∘ actList (cs i))
    (fun n => (d) (stage n) + 2)
  refine ⟨z,B,f,g,g.applies,?_⟩
  intro n t r
  have q := fp_drop (l n) (g.tail n r)
  refine ⟨b n t r,first_move D j L H h q,?_⟩
  intro x
  have u := stage_fixed D j L H h q x
  exact ⟨u,fun c => (image_action D j L c t _).trans (congrArg (D.onMap E (W c)) u)⟩

end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.diagonal
#print axioms LogicUnity.CrossRepo.RealizeProducts.many
#print axioms LogicUnity.CrossRepo.RealizeProducts.branch_many

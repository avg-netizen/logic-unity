import LogicUnity.CrossRepo.RealizeProductSpectrum

/-!
# Ordered disjoint blocks with prescribed lower bounds

Select from a stream using an idempotent which sees every tail.
Every ordered product has one colour. At step i the original indices
can all be required to exceed any previously specified bound for i.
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


theorem Block.later (a : Block A n i t) (l : n ≤ m) : Block A m i t := by
  induction a with
  | last b u => exact .last b (u.trans_le l)
  | cons b _ ih => exact .cons b ih

structure Regroup (A B : Stream' Stack) (f : ℕ → ℕ) : Prop where
  blocks : ∀ i, Block A (f (i+1)) (f i) (B.get i)

namespace Regroup
variable {f : ℕ → ℕ} (g : Regroup A B f)

include g

theorem mono : StrictMono f := strictMono_nat_of_lt_succ fun i => (g.blocks i).lt

theorem applies (c : Code) : Regroup (A.map (actList c)) (B.map (actList c)) f :=
  ⟨fun i => (g.blocks i).mapped c⟩

theorem blocks_of (h : Block B n i t) : Block A (f n) (f i) t := by
  induction h with
  | @last i k l u =>
    exact ((g.blocks k).earlier (g.mono.monotone l)).later
      (g.mono.monotone (Nat.succ_le_of_lt u))
  | @cons i k r l _ ih => exact ((g.blocks k).earlier (g.mono.monotone l)).append ih

theorem tail (i : ℕ) : FP (B.drop i) ⊆ FP (A.drop (f i)) := by
  intro t h
  obtain ⟨_,e⟩ := block_of_fp h
  exact (g.blocks_of e).fp

end Regroup

def Large (P : Ultrafilter Stack) := {S : Set Stack // S ∈ P}

theorem choose_step (e : FreeIdem P) (h : Tails A P) (S : Large P) (n : ℕ) :
    ∃ t m, ∃ R : Large P, Block A m n t ∧ t ∈ S.val ∧ R.val ⊆ S.val ∧
      ∀ x ∈ R.val, t*x ∈ S.val := by
  have u : ∀ᶠ t in (P : Filter Stack), t ∈ S.val := S.prop
  have d : ∀ᶠ t in (P : Filter Stack), ∀ᶠ x in (P : Filter Stack), t*x ∈ S.val :=
    (Ultrafilter.eventually_mul _ _ (· ∈ S.val)).mp (by rw [e.2];exact u)
  obtain ⟨t,a,b,r⟩ := ((h n).and (u.and d)).exists
  obtain ⟨m,z⟩ := block_of_fp a
  exact ⟨t,m,⟨{x | x ∈ S.val ∧ t*x ∈ S.val},u.and r⟩,z,b,fun _ y => y.1,fun _ y => y.2⟩

theorem all_products {S : ℕ → Set Stack} (a : ∀ i, B.get i ∈ S i)
    (d : ∀ i, S (i+1) ⊆ S i) (u : ∀ i, ∀ x ∈ S (i+1), B.get i * x ∈ S i)
    (h : t ∈ FP (B.drop i)) : t ∈ S i := by
  generalize e : B.drop i = T at h
  induction h generalizing i with
  | head' b => subst b;rw [Stream'.head_drop];exact a _
  | tail' b t _ ih =>
    subst b
    exact d i (ih (i:=i+1) (by rw [Stream'.tail_eq_drop,Stream'.drop_drop]))
  | cons' b t _ ih =>
    subst b
    rw [Stream'.head_drop]
    exact u i t (ih (i:=i+1) (by rw [Stream'.tail_eq_drop,Stream'.drop_drop]))

theorem extract (e : FreeIdem P) (h : Tails A P) (S : Large P) (rate : ℕ → ℕ) :
    ∃ B f, Regroup A B f ∧ (∀ n, rate n ≤ f n) ∧ FP B ⊆ S.val := by
  choose t m R step using choose_step e h
  let st : ℕ → ℕ × Large P :=
    Nat.rec (rate 0,S) (fun n g => (max (rate (n+1)) (m g.2 g.1),R g.2 g.1))
  let B : Stream' Stack := fun i => t (st i).2 (st i).1
  let f := fun i => (st i).1
  have z (i) := step (st i).2 (st i).1
  refine ⟨B,f,⟨fun i => (z i).1.later (le_max_right _ _)⟩,?_,?_⟩
  · rintro (_|n)
    · exact le_rfl
    exact le_max_left _ _
  intro x b
  exact all_products (S:=fun i => (st i).2.val) (B:=B) (i:=0)
    (fun i => (z i).2.1) (fun i => (z i).2.2.1) (fun i => (z i).2.2.2) b

variable {Z : Type*} [_root_.Finite Z]

theorem colour (e : FreeIdem P) (h : Tails A P) (paint : Stack → Z) (rate : ℕ → ℕ) :
    ∃ z B f, Regroup A B f ∧ (∀ n, rate n ≤ f n) ∧ ∀ t ∈ FP B, paint t = z := by
  obtain ⟨z,eq⟩ := Ultrafilter.eq_pure_of_finite (P.map paint)
  have l : ∀ᶠ i in (↑(P.map paint) : Filter Z), i = z := by
    rw [eq,Ultrafilter.coe_pure];simp
  obtain ⟨B,f,g,u,d⟩ := extract e h ⟨{t | paint t = z},l⟩ rate
  exact ⟨z,B,f,g,u,fun _ m => d m⟩

end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.Regroup.mono
#print axioms LogicUnity.CrossRepo.RealizeProducts.Regroup.applies
#print axioms LogicUnity.CrossRepo.RealizeProducts.Regroup.blocks_of
#print axioms LogicUnity.CrossRepo.RealizeProducts.Regroup.tail
#print axioms LogicUnity.CrossRepo.RealizeProducts.choose_step
#print axioms LogicUnity.CrossRepo.RealizeProducts.all_products
#print axioms LogicUnity.CrossRepo.RealizeProducts.extract
#print axioms LogicUnity.CrossRepo.RealizeProducts.colour

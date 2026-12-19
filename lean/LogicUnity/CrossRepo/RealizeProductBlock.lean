import LogicUnity.CrossRepo.RealizeObserverBranch

/-!
# Ordered blocks in the actual semigroup of compiler lists

Membership in the Hindman finite products of a tail means use
of a nonempty ordered selection in a finite interval. We keep
both endpoints so later selections can be required to be disjoint.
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


inductive Block (A : Stream' Stack) (n : ℕ) : ℕ → Stack → Prop
  | last {i k : ℕ} (l : i ≤ k) (b : k < n) : Block A n i (A.get k)
  | cons {i k : ℕ} {r : Stack} (l : i ≤ k) (u : Block A n (k+1) r) : Block A n i (A.get k * r)

theorem Block.lt (a : Block A n i t) : i < n := by
  induction a with
  | last => omega
  | cons => omega

theorem Block.earlier (a : Block A n i t) (l : k ≤ i) : Block A n k t := by
  cases a with
  | last b u => exact .last (l.trans b) u
  | cons b u => exact .cons (l.trans b) u

theorem Block.append (a : Block A n i t) (b : Block A m n r) : Block A m i (t*r) := by
  induction a with
  | last l e => exact .cons l (b.earlier e)
  | cons l _ h => rw [mul_assoc];exact .cons l h

theorem block_of_fp (h : t ∈ FP (A.drop i)) : ∃ n, Block A n i t := by
  generalize x : A.drop i = B at h
  induction h generalizing i with
  | head' a =>
    subst a
    rw [Stream'.head_drop]
    exact ⟨_,.last le_rfl (Nat.lt_succ_self _)⟩
  | tail' a _ _ ih =>
    subst a
    obtain ⟨n,l⟩ := ih (i:=i+1) (by rw [Stream'.tail_eq_drop,Stream'.drop_drop])
    exact ⟨_,l.earlier (Nat.le_succ i)⟩
  | cons' a _ _ ih =>
    subst a
    obtain ⟨n,l⟩ := ih (i:=i+1) (by rw [Stream'.tail_eq_drop,Stream'.drop_drop])
    rw [Stream'.head_drop]
    exact ⟨_,.cons le_rfl l⟩

theorem fp_drop (l : i ≤ k) : FP (A.drop k) ⊆ FP (A.drop i) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [←Stream'.drop_drop]
  exact FP_drop_subset_FP _ _

theorem Block.fp (h : Block A n i t) : t ∈ FP (A.drop i) := by
  induction h with
  | @last i k l _ =>
    apply fp_drop (A:=A) l
    rw [←Stream'.head_drop]
    exact FP.head _
  | @cons i k r l _ ih =>
    apply fp_drop (A:=A) l
    rw [←Stream'.head_drop A k]
    apply FP.cons
    rwa [Stream'.tail_eq_drop,Stream'.drop_drop]

theorem Block.mapped (a : Block A n i t) (c : Code) :
    Block (A.map (actList c)) n i (actList c t) := by
  induction a with
  | last l b => exact .last l b
  | cons l _ ih => rw [map_mul];exact .cons l ih

def Tails (A : Stream' Stack) (P : Ultrafilter Stack) :=
  ∀ i, ∀ᶠ t in (P : Filter Stack), t ∈ FP (A.drop i)

theorem Tails.mul (a : Tails A P) (b : Tails A Q) : Tails A (P*Q) := by
  intro i
  rw [Ultrafilter.eventually_mul]
  filter_upwards [a i] with t e
  obtain ⟨n,x⟩ := block_of_fp e
  filter_upwards [b n] with r d
  obtain ⟨m,y⟩ := block_of_fp d
  exact (x.append y).fp

theorem Tails.map (a : Tails A P) (c : Code) :
    Tails (A.map (actList c)) (liftList c P) := by
  intro i
  change ∀ᶠ t in (P : Filter Stack), actList c t ∈ _
  filter_upwards [a i] with t e
  obtain ⟨_,x⟩ := block_of_fp e
  exact (x.mapped _).fp

end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.Block.append
#print axioms LogicUnity.CrossRepo.RealizeProducts.block_of_fp
#print axioms LogicUnity.CrossRepo.RealizeProducts.fp_drop
#print axioms LogicUnity.CrossRepo.RealizeProducts.Block.fp
#print axioms LogicUnity.CrossRepo.RealizeProducts.Block.mapped
#print axioms LogicUnity.CrossRepo.RealizeProducts.Tails.mul
#print axioms LogicUnity.CrossRepo.RealizeProducts.Tails.map

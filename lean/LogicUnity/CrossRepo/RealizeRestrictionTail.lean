import LogicUnity.CrossRepo.RealizeHullCompiler

/-!
# Every compiler word eventually translates the original critical orbit

The right child of application determines the translation length. Its
onset may need to be delayed while undoing the left action. No assumption
of total Laver F or the four composition identities enters here.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

def weight : Code → ℕ
  | .gen => 1
  | .app _ b => weight b
  | .comp a b => weight a + weight b

def cutoff : Code → ℕ
  | .gen => 0
  | .app a b => max (cutoff a) (cutoff b) + weight a
  | .comp a b => max (cutoff a - weight b) (cutoff b)

theorem positive (w : Code) : 0 < weight w := by
  induction w with
  | gen => exact Nat.one_pos
  | app _ _ _ h => exact h
  | comp a b x y => rw [weight];omega

theorem exact_tail (w : Code) (h : cutoff w ≤ i) :
    E.act (eval C j w) (κ i) = κ (i + weight w) := by
  induction w generalizing i with
  | gen => rfl
  | comp a b ha hb =>
    rw [cutoff] at h
    rw [eval,C.act_comp,hb (by omega),ha (by omega),weight]
    congr 1
    omega
  | app a b ha hb =>
    rw [cutoff] at h
    let t := i - weight a
    have p : cutoff a ≤ t := by unfold t;omega
    have q : cutoff b ≤ t := by unfold t;omega
    have u : κ i = E.act (eval C j a) (κ t) := by
      rw [ha p,show t+weight a=i by unfold t;omega]
    rw [eval,u,E.act_app,hb q,ha (i:=t+weight b) (by omega),weight]
    congr 1
    unfold t
    omega

theorem exact_weight (w : Code) :
    (∃ b, ∀ i ≥ b, E.act (eval C j w) (κ i) = κ (i+n)) ↔ n = weight w := by
  constructor
  · rintro ⟨b,r⟩
    have e := r (max b (cutoff w)) (le_max_left _ _)
    rw [exact_tail C j w (le_max_right _ _),(kappa_strictMono E j).injective.eq_iff] at e
    omega
  rintro rfl
  exact ⟨_,fun _ l => exact_tail C j _ l⟩

theorem tail_hit (w : Code) (h : cutoff w ≤ i) : Hit E j (eval C j w) i :=
  ⟨_,(exact_tail C j w h).symm⟩

theorem short (w : Code) (h : i < cutoff w) :
    E.act (eval C j w) (κ i) < κ (cutoff w + weight w) :=
  (E.act_strictMono _ (kappa_strictMono E j h)).trans_eq (exact_tail C j w le_rfl)

theorem length_pure (a : LTerm) : weight (RealizeQiComparison.pure a) = 1 := by
  induction a with
  | gen => rfl
  | dot a b _ ih => exact ih

theorem length_power (n : ℕ) : weight (power n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,weight,weight,ih];omega

theorem length_insert (p : ℕ) (w : Code) (n : ℕ) :
    weight (insertGap p w n) = weight w := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem length_place (xs : Row) (p : ℕ) (w : Code) :
    weight (place xs p w) = weight w := by
  induction xs generalizing p w with
  | nil => rfl
  | cons a xs ih => rw [place,ih,length_insert]

theorem length_compile (xs : Row) (h : 0 < n) : weight (compile (xs,n)) = n := by
  unfold compile
  rw [length_place,length_power]
  exact Nat.sub_add_cancel h

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.positive
#print axioms LogicUnity.CrossRepo.RealizeRestriction.exact_tail
#print axioms LogicUnity.CrossRepo.RealizeRestriction.exact_weight
#print axioms LogicUnity.CrossRepo.RealizeRestriction.tail_hit
#print axioms LogicUnity.CrossRepo.RealizeRestriction.short
#print axioms LogicUnity.CrossRepo.RealizeRestriction.length_pure
#print axioms LogicUnity.CrossRepo.RealizeRestriction.length_compile

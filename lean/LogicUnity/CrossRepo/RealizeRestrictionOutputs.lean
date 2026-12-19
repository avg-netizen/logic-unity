import LogicUnity.CrossRepo.RealizeRestrictionCompare

/-!
# Comparing outputs even when they lie outside the old copy

Each old input seed receives either a new old-orbit address or the
absolute dyadic index of its fresh output. Two successful certificates
can have different levels. No larger table is needed to compare them.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

inductive Address where
  | orbit (k : ℕ)
  | fresh (k : ℕ)
  deriving DecidableEq, Repr

def output (n : ℕ) (a : Code) (i : ℕ) :=
  match entry n a i with
  | some k => Address.orbit k
  | none => Address.fresh (read n (atOrbit a i))

def Address.value : Address → α
  | .orbit k => κ k
  | .fresh k => gamma E j k

def same (n : ℕ) (a : Code) (m : ℕ) (b : Code) : Bool :=
  decide (weight a = weight b) &&
    (List.range (max (cutoff a) (cutoff b))).all fun i =>
      decide (output n a i = output m b i)

variable {C} (L : Laver E C)

theorem after (l : cutoff a ≤ i) :
    output n a i = .orbit (i+weight a) := by
  simp [output,entry,if_neg (not_lt_of_ge l)]

include L

theorem evaluates (c : accepts n a = true) (i : ℕ) :
    (output n a i).value j = E.act (eval C j a) (κ i) := by
  unfold output
  cases e : entry n a i with
  | some k => exact ((entry_eq j L c i k).mp e).symm
  | none =>
    have b : i < cutoff a := lt_of_not_ge fun l => (none_iff j L c i).mp e (tail_hit C j a l)
    exact (read_new j L c b).symm

theorem same_output (c : accepts n a = true) (d : accepts m b = true) (i k : ℕ) :
    output n a i = output m b k ↔ E.act (eval C j a) (κ i) = E.act (eval C j b) (κ k) := by
  refine ⟨fun h => ((evaluates j L c i).symm.trans (congrArg (Address.value j) h)).trans
    (evaluates j L d k),fun g => ?_⟩
  have p := evaluates j L c i
  have q := evaluates j L d k
  unfold output at p q ⊢
  cases x : entry n a i with
  | some u =>
    have y := (entry_eq j L d k u).mpr (g.symm.trans ((entry_eq j L c i u).mp x))
    rw [y]
  | none =>
    cases y : entry m b k with
    | some v =>
      exact ((none_iff j L c i).mp x ⟨v,((entry_eq j L d k v).mp y).symm.trans g.symm⟩).elim
    | none =>
      rw [x] at p
      rw [y] at q
      exact congrArg Address.fresh ((strict E j).injective (p.trans (g.trans q.symm)))

theorem same_iff (c : accepts n a = true) (d : accepts m b = true) :
    same n a m b = true ↔ ∀ i, E.act (eval C j a) (κ i) = E.act (eval C j b) (κ i) := by
  simp only [same,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    same_output j L c d]
  constructor
  · rintro ⟨h,g⟩ i
    by_cases l : i < max (cutoff a) (cutoff b)
    · exact g i l
    rw [exact_tail C j a (by omega),exact_tail C j b (by omega),h]
  intro h
  have t := h (max (cutoff a) (cutoff b))
  rw [exact_tail C j a (le_max_left _ _),exact_tail C j b (le_max_right _ _),
    (kappa_strictMono E j).injective.eq_iff,Nat.add_right_inj] at t
  exact ⟨t,fun i _ => h i⟩

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.after
#print axioms LogicUnity.CrossRepo.RealizeRestriction.evaluates
#print axioms LogicUnity.CrossRepo.RealizeRestriction.same_output
#print axioms LogicUnity.CrossRepo.RealizeRestriction.same_iff

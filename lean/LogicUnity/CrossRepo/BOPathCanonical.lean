import LogicUnity.CrossRepo.BOPathCodes

/-!
# The least code of a rank

The test at n uses n as its own witness. No enumeration of ordinals or
oracle for the rank of a path occurs in the search.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


theorem witness (n : ℕ) (h : live n = true) : ∃ m, same m n = true := by
  obtain ⟨_,r⟩ := live_iff.mp h
  exact ⟨n,r.same.mpr r⟩

def reduce (n : ℕ) (h : live n = true) := Nat.find (witness n h)
def canonical (n : ℕ) := if h : live n = true then decide (reduce n h = n) else false
def valid (n : ℕ) := canonical n && proper n

def Least (n : ℕ) (a : O) := Holds n a ∧ ∀ m, Holds m a → n ≤ m

theorem Holds.least (t : Holds n a) : Least (reduce n t.live) a := by
  refine ⟨t.same.mp (Nat.find_spec (witness n t.live)),?_⟩
  exact fun _ h => Nat.find_min' (witness n t.live) (t.same.mpr h)

theorem reduce_le (h : live n = true) : reduce n h ≤ n := by
  obtain ⟨_,t⟩ := live_iff.mp h
  exact t.least.2 _ t

theorem Least.unique (t : Least n a) (s : Least m a) : n = m :=
  le_antisymm (t.2 m s.1) (s.2 n t.1)

theorem Least.canonical (t : Least n a) : Notation.canonical n = true := by
  rw [Notation.canonical,dif_pos t.1.live,decide_eq_true_eq]
  exact t.1.least.unique t

theorem Holds.is_least (r : Holds n a) : canonical n = true ↔ Least n a := by
  constructor
  · rw [canonical,dif_pos r.live,decide_eq_true_eq]
    exact fun h => h ▸ r.least
  exact Least.canonical

theorem canonical_iff : canonical n = true ↔ ∃ a, Least n a := by
  constructor
  · intro h
    by_cases l : live n = true
    · obtain ⟨a,t⟩ := live_iff.mp l
      exact ⟨a,t.is_least.mp h⟩
    simp [canonical,l] at h
  rintro ⟨a,t⟩
  exact t.canonical

theorem valid_iff : valid n = true ↔ ∃ a < coreBound, Least n a := by
  rw [valid,Bool.and_eq_true]
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨a,r⟩ := canonical_iff.mp h
    exact ⟨a,r.1.proper.mp t,r⟩
  rintro ⟨a,l,r⟩
  exact ⟨r.canonical,r.1.proper.mpr l⟩

theorem exact_coverage : (∃! n, valid n = true ∧ Holds n a) ↔ a < coreBound := by
  constructor
  · rintro ⟨n,⟨v,t⟩,_⟩
    rw [valid,Bool.and_eq_true] at v
    exact t.proper.mp v.2
  intro h
  obtain ⟨n,t⟩ := covers.mpr h.le
  refine ⟨reduce n t.live,⟨valid_iff.mpr ⟨a,h,t.least⟩,t.least.1⟩,?_⟩
  rintro m ⟨v,u⟩
  rw [valid,Bool.and_eq_true] at v
  exact (u.is_least.mp v.1).unique t.least


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.Holds.least
#print axioms LogicUnity.CrossRepo.BOPath.Notation.reduce_le
#print axioms LogicUnity.CrossRepo.BOPath.Notation.valid_iff
#print axioms LogicUnity.CrossRepo.BOPath.Notation.exact_coverage

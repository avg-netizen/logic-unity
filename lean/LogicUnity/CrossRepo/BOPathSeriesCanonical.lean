import LogicUnity.CrossRepo.BOPathSeriesScan

/-!
# Bounded duplicate removal across different roots

The least matching number is at most the starting number, including
when it comes from a different root.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

variable {p : ℕ → Pat} {f : ℕ → O}

def canon (p : ℕ → Pat) (n : ℕ) :=
  (List.range (n+1)).findIdx fun m => matchAt p m n

def good (p : ℕ → Pat) (n : ℕ) := live p n && decide (canon p n = n)

def least (p : ℕ → Pat) (n : ℕ) (a : O) :=
  names p n a ∧ ∀ m, names p m a → n ≤ m

theorem least_unique (u : least p n a) (v : least p m a) : n = m :=
  le_antisymm (u.2 _ v.1) (v.2 _ u.1)

theorem Chain.least_canon (h : Chain p f) (t : names p n a) :
    least p (canon p n) a := by
  classical
  have e : ∃ m,names p m a := ⟨_,t⟩
  have v : Nat.find e < (List.range (n+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' e t)
  have s : canon p n = Nat.find e := by
    apply (List.findIdx_eq v).mpr
    simp only [List.getElem_range]
    exact ⟨(h.match_iff t).mpr (Nat.find_spec e),fun j l =>
      Bool.eq_false_iff.mpr fun d => Nat.find_min e l ((h.match_iff t).mp d)⟩
  rw [s]
  exact ⟨Nat.find_spec e,fun _ w => Nat.find_min' e w⟩

theorem Chain.good_iff (h : Chain p f) : good p n = true ↔ ∃ a,least p n a := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq,h.live_iff]
  constructor
  · rintro ⟨⟨a,t⟩,e⟩
    exact ⟨a,e ▸ h.least_canon t⟩
  rintro ⟨a,t⟩
  exact ⟨⟨_,t.1⟩,least_unique (h.least_canon t.1) t⟩

theorem Chain.least_of_good (h : Chain p f) (v : good p n = true) (t : names p n a) :
    least p n a := by
  obtain ⟨b,u⟩ := h.good_iff.mp v
  exact unique u.1 t ▸ u


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.least_unique
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.least_canon
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.good_iff
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.least_of_good

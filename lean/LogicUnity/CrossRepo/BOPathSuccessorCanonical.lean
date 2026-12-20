import LogicUnity.CrossRepo.BOPathSuccessorSearch

/-!
# Canonical successor names use a bounded search

For every ordinal below the rank the least natural number that
names it is accepted. This includes all finite and successor ranks.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open Primrec
open Notation (pathOf number path_number number_path)

def canon (P : Pat) (n : ℕ) :=
  (List.range (n+1)).findIdx fun m => matchAt P m n

def good (P : Pat) (n : ℕ) := live P n && decide (canon P n = n)

def least (P : Pat) (n : ℕ) (a : O) :=
  names P n a ∧ ∀ m, names P m a → n ≤ m

theorem least_unique (u : least P n a) (v : least P m a) : n = m :=
  le_antisymm (u.2 _ v.1) (v.2 _ u.1)

theorem Ready.least_canon (h : Ready P) (t : names P n a) :
    least P (canon P n) a := by
  classical
  have e : ∃ m,names P m a := ⟨_,t⟩
  have v : Nat.find e < (List.range (n+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' e t)
  have s : canon P n = Nat.find e := by
    apply (List.findIdx_eq v).mpr
    simp only [List.getElem_range]
    exact ⟨(h.match_iff t).mpr (Nat.find_spec e),fun j l =>
      Bool.eq_false_iff.mpr fun d => Nat.find_min e l ((h.match_iff t).mp d)⟩
  rw [s]
  exact ⟨Nat.find_spec e,fun _ w => Nat.find_min' e w⟩

theorem Ready.good_iff (h : Ready P) : good P n = true ↔ ∃ a,least P n a := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq,h.live_iff]
  constructor
  · rintro ⟨⟨a,t⟩,e⟩
    exact ⟨a,e ▸ h.least_canon t⟩
  rintro ⟨a,t⟩
  exact ⟨⟨_,t.1⟩,least_unique (h.least_canon t.1) t⟩

theorem Ready.least_of_good (h : Ready P) (v : good P n = true) (t : names P n a) :
    least P n a := by
  obtain ⟨b,u⟩ := h.good_iff.mp v
  exact Names.unique u.1 t ▸ u

theorem Ready.exact (h : Ready P) (r : HasRankRaw P a) :
    (∃! n,good P n=true ∧ names P n b) ↔ b<a := by
  constructor
  · rintro ⟨n,⟨_,t⟩,_⟩
    exact Names.lt t r
  intro l
  obtain ⟨n,u⟩ := (named r).mpr l
  have t := h.least_canon u
  exact ⟨_,⟨h.good_iff.mpr ⟨_,t⟩,t.1⟩,fun _ v=>least_unique (h.least_of_good v.1 v.2) t⟩

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.least_unique
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.least_canon
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.good_iff
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.least_of_good
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.exact

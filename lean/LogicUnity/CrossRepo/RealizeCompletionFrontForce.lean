import LogicUnity.CrossRepo.RealizeCompletionForce
import LogicUnity.CrossRepo.RealizeCompletionConverse
import LogicUnity.CrossRepo.RealizeTapePointwiseTight

/-!
# Arbitrarily large terminal values on minimal extensions

The coordinates through the old penultimate point can be held
fixed if they are pointwise minimal among extendible prefixes.
This applies to every valid tape.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


namespace Force

open RealizeTapePointwise (read_prefix take_admitted tower tower_lt raise_last)
open RealizeAdmittedChart (read_last)

def Fixed (P : Pat) (xs : List ℕ) : Prop :=
  ∀ ys, Admitted P ys → (∀ i ≤ P.length, read ys i ≤ read xs i) →
    ∀ i ≤ P.length, read ys i = read xs i

theorem exists_fixed (H : Leveled) (v : Valid P) :
    ∃ xs, Admitted P xs ∧ read xs 0 = 0 ∧ Fixed P xs := by
  classical
  let total (u : List ℕ) := ∑ i ∈ Finset.range (P.length+1), read u i
  have z : read (initialChart H P) 0 = 0 := by
    rw [read_initial H P _ (Nat.zero_le _)]
    exact initial_gamma H 0
  have j : ∃ n, ∃ xs, Admitted P xs ∧ read xs 0 = 0 ∧ total xs = n :=
    ⟨_,_,initial_fits H v,z,rfl⟩
  obtain ⟨xs,a,w,d⟩ := Nat.find_spec j
  refine ⟨xs,a,w,?_⟩
  intro ys b m i h
  have r : read ys 0 = 0 := le_antisymm ((m 0 (Nat.zero_le _)).trans_eq w) (Nat.zero_le _)
  have t : Nat.find j ≤ total ys := Nat.find_min' j ⟨ys,b,r,rfl⟩
  apply (m i h).eq_of_not_lt
  intro g
  have l : total ys < total xs := Finset.sum_lt_sum
    (fun i b => m i (Nat.le_of_lt_succ (Finset.mem_range.mp b)))
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le h),g⟩
  exact l.not_ge (d.trans_le t)

theorem fixed_transfer (u : Fixed P xs) (r : ∀ i ≤ P.length, read ys i = read xs i) :
    Fixed P ys := by
  intro zs a m i b
  exact (u zs a (fun i l => (m i l).trans_eq (r i l)) i b).trans (r i b).symm

theorem minimal (H : Leveled) (a : Admitted P xs) (z : read xs 0 = 0)
    (u : Fixed P xs) (h : last xs < tower k) :
    ∃ ys ∈ front H (suffix P k), (∀ i ≤ P.length, read ys i = read xs i) ∧
      tower k ≤ read ys (P.length+1) ∧ read ys (P.length+1) ≤ tower (k+1) := by
  obtain ⟨vs,b,t,r⟩ := raise_last a (h.trans (tower_lt k))
  obtain ⟨ws,c,p,d⟩ := extend b ((r _ (Nat.zero_le _)).trans z) t
  obtain ⟨ys,m,l⟩ := front_below H c
  have f := ((exact_front H).mp m).1
  have g := original P k
  have n := f.length
  have le := g.length_le
  have s := (pointwise_iff l.length_eq).mp l
  have q (i : ℕ) (k : i ≤ P.length+1) : read ys i ≤ read vs i :=
    (s i (by omega)).trans_eq (read_prefix p (by rw [b.length];omega)).symm
  have o : read ys 0 = 0 := Nat.eq_zero_of_le_zero
    (((q 0 (Nat.zero_le _)).trans_eq (r 0 (Nat.zero_le _))).trans_eq z)
  have cap : last ys ≤ tower (k+2) := by
    rw [←read_last f,←d,←read_last c]
    exact s _ (by omega)
  refine ⟨ys,m,?_,budget a.valid f o cap,(q _ le_rfl).trans_eq ((read_last b).trans t)⟩
  have j := take_admitted f a.valid g
  have e (i : ℕ) (w : i ≤ P.length) :
      read (ys.take (P.length+2)) i = read ys i :=
    read_prefix (List.take_prefix ..) (by rw [j.length];omega)
  intro i w
  exact (e i w).symm.trans (u _ j
    (fun i l => (e i l).trans_le ((q i (by omega)).trans_eq (r i l))) i w)

theorem cofinal (H : Leveled) (a : Admitted P xs) (z : read xs 0 = 0)
    (u : Fixed P xs) (N : ℕ) :
    ∃ Q, P <+: Q ∧ ∃ ys ∈ front H Q, (∀ i ≤ P.length, read ys i = read xs i) ∧
      N < read ys (P.length+1) := by
  let k := max (last xs) N
  have b : k < tower k := (Nat.lt_two_pow_self (n:=k)).trans
    (Nat.lt_two_pow_self (n:=2^k))
  obtain ⟨ys,m,e,r,_⟩ := minimal H a z u ((le_max_left _ _).trans_lt b)
  exact ⟨_,original P k,ys,m,e,((le_max_right _ _).trans_lt b).trans_le r⟩

end Force
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.exists_fixed
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.minimal
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.cofinal

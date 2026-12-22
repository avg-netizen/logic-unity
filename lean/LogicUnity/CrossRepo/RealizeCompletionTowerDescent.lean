import LogicUnity.CrossRepo.RealizeCompletionFixedDescent

/-!
# A comparison across all forced heights detects reverse failure

The cost at the minimal roof equals every forced cost iff projection
preserves minimality above this prefix. Replacing the first cost
by the original chosen reply tests forward transport there as well.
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

open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted)

variable {us vs : List ℕ} {p q : ℕ}

theorem force_high (t : ℕ) : t < Force.start t :=
  ((Nat.lt_two_pow_self (n:=t)).trans (Nat.lt_two_pow_self (n:=2^t))).trans_le
    (Force.start_bounds t).1

variable (s : Step P k) (m : MinimalChart P xs) (u : Force.Fixed P xs)
  (j : k+1 = P.length) (l : (ask P k).length = 1)

include s j l in
theorem Step.tower_cost (H : Leveled) (a : Admitted P xs) (n : ℕ)
    (v : last xs < Force.start n) : cost H P k (Force.input xs n) ≤ cost H P k xs := by
  have b := Force.input_ok a v.le
  apply one_le.mp
  apply s.cheapest l b
  apply s.retain_extension s List.prefix_rfl a b _ _ (s.cost_ok l H a)
  · rw [j]
    exact Force.prior a n
  · rw [show k+2 = P.length+1 by omega,read_last a,read_last b,Force.input,last_attach]
    exact v

include s j l in
theorem Step.floor_iff_tower (H : Leveled) (a : Admitted P xs) :
    s.FloorAt H xs q ↔ s.Feasible H xs [q] ∧
      ∀ n, 0 < n → last xs < Force.start n → q = cost H P k (Force.input xs n) := by
  constructor
  · intro d
    exact ⟨d.1,fun _ _ h => ((d.at_tower a j h).cost_eq (Force.input_ok a h.le)).symm⟩
  rintro ⟨b,w⟩
  refine ⟨b,fun ys c e t f => ?_⟩
  let n := max (last xs) (last ys) + 1
  have u₁ : last xs < Force.start n :=
    ((le_max_left _ _).trans_lt (Nat.lt_succ_self _)).trans (force_high n)
  have u₂ : last ys < Force.start n :=
    ((le_max_right _ _).trans_lt (Nat.lt_succ_self _)).trans (force_high n)
  have d := Force.input_ok a u₁.le
  rw [w n (Nat.succ_pos _) u₁]
  have h : ∀ i ≤ k+1, read (Force.input xs n) i = read ys i :=
    fun i v => (Force.prior a n i (v.trans_eq j)).trans (e i v).symm
  have p : read ys (k+2) < read (Force.input xs n) (k+2) := by
    rw [show k+2 = P.length+1 by omega,read_last c,read_last d,Force.input,last_attach]
    exact u₂
  exact one_le.mp (s.cheapest l d (s.retain_extension s List.prefix_rfl c d h p f))

include s m u j l in
theorem Step.reverse_towers (H : Leveled) :
    Stays H P k xs ↔ ∀ n, 0 < n → last xs < Force.start n →
      cost H P k xs = cost H P k (Force.input xs n) := by
  rw [s.stays_one m u H j l,s.floor_iff_tower j l H m.1]
  exact and_iff_right (s.cost_ok l H m.1)

include s m u j l in
theorem Step.both_towers (H : Leveled) :
    forward H P k xs ∈ front H (target P k) ∧ Stays H P k xs ↔
      ∀ n, 0 < n → last xs < Force.start n →
        chosen H P k xs = [cost H P k (Force.input xs n)] := by
  rw [s.both_one m u H j l]
  constructor
  · rintro ⟨q,e,f⟩ n v t
    rw [e,((s.floor_iff_tower j l H m.1).mp f).2 n v t]
  intro g
  have c := s.chosen_ok H m.1
  obtain ⟨q,h⟩ := List.length_eq_one_iff.mp (c.len.trans l)
  rw [h] at c
  refine ⟨_,h,(s.floor_iff_tower j l H m.1).mpr ⟨c,fun n y e => ?_⟩⟩
  exact (List.cons.inj (h.symm.trans (g n y e))).1

include s m u j l in
theorem Step.invariant
    (f : forward H P k xs ∈ front H (target P k)) (r : Descends H P k)
    (n : ℕ) (z : read xs 0 = 0) (v : 0 < n) (t : last xs < Force.start n) :
    let ys := Force.chart (Force.input xs n) n
    let Q := Force.suffix P n
    ys ∈ front H Q ∧ Step Q k ∧
    (forward H Q k ys ∈ front H (target Q k) ↔
      chosen H P k (Force.input xs n) = chosen H P k xs) := by
  have b := s.tower_test H m.1 z u v t.le
  obtain ⟨q,e,w⟩ := (s.both_one m u H j l).mp ⟨f,r.stays xs⟩
  rw [e]
  exact ⟨b.1,b.2.1,w.forward_iff m.1 j z u v t⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.reverse_towers
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.both_towers
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.invariant

import LogicUnity.CrossRepo.RealizeCompletionFrontForce
import LogicUnity.CrossRepo.RealizeCompletionTransfer
import LogicUnity.CrossRepo.RealizeCompletionMultiplicity

/-!
# Unbounded multiplicity on pointwise-minimal Qi charts

Take any valid tape ending in an active row. An extension by
three-entry rows alone admits a minimal input with arbitrarily many
strictly ordered feasible replies on that very row.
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

variable (s : Step P k) {us : List ℕ}

theorem Step.high_front (H : Leveled) (lastRow : k+1 = P.length)
    (a : Admitted P xs) (z : read xs 0 = 0) (f : Force.Fixed P xs) (N : ℕ) :
    ∃ n ys, ys ∈ front H (Force.suffix P n) ∧
      (∀ i ≤ k+1, read ys i = read xs i) ∧
      N < read ys (k+2) ∧ read xs (k+2) < read ys (k+2) ∧
      ∀ vs, s.Feasible H xs vs →
        (s.on_extension (Force.original P n) (Force.valid a.valid n)).Feasible H ys vs := by
  let n := max (last xs) N
  have h : n < RealizeTapePointwise.tower n :=
    (Nat.lt_two_pow_self (n:=n)).trans (Nat.lt_two_pow_self (n:=2^n))
  have j := ((le_max_left _ _).trans_lt h)
  obtain ⟨ys,m,e,r,_⟩ := Force.minimal H a z f j
  have eq : k+2 = P.length+1 := by omega
  rw [←eq] at r
  have g : read xs (k+2) < read ys (k+2) := by
    rw [eq,read_last a,←eq]
    exact j.trans_le r
  have t : ∀ i ≤ k+1, read ys i = read xs i := by rwa [lastRow]
  exact ⟨n,ys,m,t,((le_max_right _ _).trans_lt h).trans_le r,g,
    fun _ v => s.retain_extension _ (Force.original P n) a ((exact_front H).mp m).1 t g v⟩

theorem Step.front_chain_at (lastRow : k+1 = P.length)
    (a : Admitted P xs) (z : read xs 0 = 0) (f : Force.Fixed P xs)
    (c : s.Feasible H xs us) (L N : ℕ) :
    ∃ n ys R, ys ∈ front H (Force.suffix P n) ∧
      (∀ i ≤ k+1, read ys i = read xs i) ∧ N < read ys (k+2) ∧
      (us :: R).Pairwise Smaller ∧ R.length = L+1 ∧
      ∀ vs ∈ us :: R,
        (s.on_extension (Force.original P n) (Force.valid s.valid n)).Feasible H ys vs := by
  obtain ⟨zs,R,b,_,e,_,p,l,w⟩ := s.long_chain a c L
  have u := Force.fixed_transfer f (ys:=zs) (by rwa [←lastRow])
  obtain ⟨n,ys,m,t,d,_,h⟩ := s.high_front H lastRow b ((e _ (Nat.zero_le _)).trans z) u N
  exact ⟨n,ys,R,m,fun i r => (t i r).trans (e i r),d,p,l,fun v j => h v (w v j)⟩

theorem Step.front_chain (H : Leveled) (lastRow : k+1 = P.length) (L N : ℕ) :
    ∃ n ys us R, ys ∈ front H (Force.suffix P n) ∧
      N < read ys (k+2) ∧ (us :: R).Pairwise Smaller ∧ R.length = L+1 ∧
      ∀ vs ∈ us :: R,
        (s.on_extension (Force.original P n) (Force.valid s.valid n)).Feasible H ys vs := by
  obtain ⟨xs,a,z,f⟩ := Force.exists_fixed H s.valid
  obtain ⟨n,ys,R,m,_,d,p,l,w⟩ := s.front_chain_at lastRow a z f (s.chosen_ok H a) L N
  exact ⟨n,ys,_,R,m,d,p,l,w⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.high_front
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.front_chain_at
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.front_chain

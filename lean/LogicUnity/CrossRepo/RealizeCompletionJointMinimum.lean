import LogicUnity.CrossRepo.RealizeCompletionCommonFront

/-!
# A necessary simultaneous minimization law for F

For any finite initial run of positive dyadic points 2,4,...,2^(m+1)
and all sufficiently high owners e of the indicated form, F would
force the same word to minimize every one of these observations
among all maps 0 ↦ 2^(m+2), 1 ↦ e with no further pin prescribed.
The word is specified for every sufficiently high stage.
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
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace DyadicTests
variable {Q : Pat} {i j m n b e p y : ℕ} {r : Row × ℕ}

/-- The forward law (F). **False under `Leveled`**: `Raised.not_universal` in `CodexForwardCounter` (25 December 2026).
Theorems with the hypothesis `Universal H` are therefore true but say nothing. -/
def Universal (H : Leveled) :=
  ∀ (P : Pat) (k : ℕ), Step P k → ∀ xs ∈ RoadmapFront.front H P,
    forward H P k xs ∈ RoadmapFront.front H (target P k)

def Lowest (H : Leveled) (b e : ℕ) (w : (initial H).A) (x : ℕ) :=
  ∀ f, Pair H b e f → (initial H).act w x ≤ (initial H).act f x

def Joint (H : Leveled) (m e : ℕ) (w : (initial H).A) :=
  Pair H (anchor m) e w ∧ ∀ j, 1 ≤ j → j < 2+m →
    Lowest H (anchor m) e w (2^j)

theorem stages (n : ℕ) : n < Force.start n :=
  ((Nat.lt_two_pow_self (n:=n)).trans (Nat.lt_two_pow_self (n:=2^n))).trans_le
    (Force.start_bounds n).1

theorem high_windows (H : Leveled) (l : 1 < b) (u : b < e) :
    ∃ N, ∀ n > N, 0 < n ∧ e < Force.start n ∧
      (∃ v, RowActs (initial H) v [0,1,b,e,Force.start n] 2) ∧
      ∀ x < b, Wins H b e (Force.start n) x ↔
        Lowest H b e (winner H b e (Force.start n)) x := by
  let A := initial H
  obtain ⟨v,d⟩ := exists_pair H (by omega) u
  have single (x : ℕ) (h : x < b) :
      ∃ N, ∀ n > N, Wins H b e (Force.start n) x ↔
        Lowest H b e (winner H b e (Force.start n)) x := by
    obtain ⟨w,t,g⟩ := exists_low H (by omega) u x
    refine ⟨A.act w b,fun n j => ?_⟩
    constructor
    · intro r f a
      obtain ⟨y,c,q⟩ := t.raise l (j.trans (stages n))
      exact ((r y c).trans_eq (q _ h)).trans (g _ a)
    exact fun r f a => r _ (pair_iff.mp a).1
  obtain ⟨N,r⟩ := eventually_all b single
  refine ⟨max N (A.act v b),fun n j => ?_⟩
  have y := (le_max_right _ _).trans_lt j
  have w := y.trans (stages n)
  obtain ⟨g,c,_⟩ := d.raise l w
  exact ⟨(Nat.zero_le _).trans_lt y,d.at_one.symm.trans_lt ((A.act_strictMono v l).trans w),
    ⟨g,c⟩,r n ((le_max_left _ _).trans_lt j)⟩

/-- Each single-coordinate requirement is equivalent to preserving
minimality on its own tape, with one common minimal input. -/
theorem at_stage (H : Leveled)
    (a : ∀ i, 1 < i → i < mark m → MinimalChart (prior m i k) (levels m k)) :
    ∃ N, ∀ n > N,
      let f := winner H (anchor m) (high k) (Force.start n)
      Pair H (anchor m) (high k) f ∧ (initial H).act f (anchor m) = Force.start n ∧
      ∀ j, 1 ≤ j → j < 2+m →
        let P := family m (j+1) k n
        let xs := input m k n
        let a := index m k
        Step P a ∧ xs ∈ RoadmapFront.front H P ∧
          (forward H P a xs ∈ RoadmapFront.front H (target P a) ↔
            Lowest H (anchor m) (high k) f (2^j)) := by
  have h : 2 < mark m := by rw [mark_eq];omega
  have q := a 2 (by decide) h
  have l : 1 < anchor m := Nat.one_lt_two_pow (by omega : 2+m ≠ 0)
  have b : anchor m < high k := by
    have t : mark m ≤ (prior m 2 k).length := by
      rw [prior_length];have := Nat.two_pow_pos k;omega
    have y := RealizeTapePointwise.earlier q.1 t
    rw [middle,owner] at y
    exact y
  obtain ⟨N,u⟩ := high_windows H l b
  refine ⟨N,fun n v => ?_⟩
  obtain ⟨L,w,⟨f,r⟩,e⟩ := u n v
  have j := pair_iff.mp (winner_row q (by decide) h H (admit q (by decide) h w r)).1
  refine ⟨j.1,j.2,fun i t s => ?_⟩
  have h' : i+1 < mark m := by rw [mark_eq];omega
  obtain ⟨z,x,y⟩ := DyadicTests.front (a (i+1) (by omega) h') (by omega) h' L w r
  rw [values_pow m (by omega : i < mark m)] at y
  exact ⟨z,x,y.trans (e _ (RealizeTapePointwise.pow_lt s))⟩

theorem comparisons (H : Leveled) (m : ℕ) :
    ∃ K, ∀ k > K, ∃ N, ∀ n > N,
      let f := winner H (anchor m) (high k) (Force.start n)
      Pair H (anchor m) (high k) f ∧ (initial H).act f (anchor m) = Force.start n ∧
      ∀ j, 1 ≤ j → j < 2+m →
        let P := family m (j+1) k n
        let xs := input m k n
        let a := index m k
        Step P a ∧ xs ∈ RoadmapFront.front H P ∧
          (forward H P a xs ∈ RoadmapFront.front H (target P a) ↔
            Lowest H (anchor m) (high k) f (2^j)) := by
  obtain ⟨K,t⟩ := common H m
  exact ⟨K,fun k d => at_stage H (fun i _ => t k d i)⟩

/-- The hypothesis `Universal H` is false (`Raised.not_universal` in `CodexForwardCounter`), so this says nothing about `Joint`.
Without it `comparisons` still holds: at each single request the solver's reply is minimal exactly if the word is `Lowest` there. -/
theorem joint_of_universal (h : Universal H) (m : ℕ) :
    ∃ K, ∀ k > K, ∃ N, ∀ n > N,
      Joint H m (high k) (winner H (anchor m) (high k) (Force.start n)) := by
  obtain ⟨K,w⟩ := comparisons H m
  refine ⟨K,fun k d => ?_⟩
  obtain ⟨N,z⟩ := w k d
  refine ⟨N,fun n t => ⟨(z n t).1,fun i v l => ?_⟩⟩
  obtain ⟨s,a,r⟩ := (z n t).2.2 i v l
  exact r.mp (h _ _ s _ a)

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.high_windows
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.comparisons
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.joint_of_universal

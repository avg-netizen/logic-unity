import LogicUnity.CrossRepo.RealizeCompletionJointOrbit

/-!
# A choice-free obstruction to F

Two earlier triples suffice to make the same four-point problem
necessary for the two choices of request. A failure would give
a counterexample on one of the two specified minimal charts.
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

variable {f : (initial H).A} {x t : ℕ}

def LeastQuad (b e x t : ℕ) : Prop :=
  Quad b e x t ∧ (∀ s, Triple b e s → x ≤ s) ∧ (∀ s u, Quad b e s u → t ≤ u)

def Simultaneous (b e : ℕ) : Prop := ∃ x t, LeastQuad b e x t

theorem Pair.pos (a : Pair H b e f) : 0 < b := by
  have h := (initial H).crit_lt f
  rwa [a.crit,a.at_zero] at h

theorem Pair.least_iff (a : Pair H b e f) :
    LeastQuad b e ((initial H).act f 2) ((initial H).act f 4) ↔
      Lowest H b e f 2 ∧ Lowest H b e f 4 := by
  constructor
  · rintro ⟨_,r,s⟩
    exact ⟨fun _ g => r _ (g.quad.triple H),fun _ g => s _ _ g.quad⟩
  rintro ⟨r,s⟩
  refine ⟨a.quad,fun z u => ?_,fun z w q => ?_⟩
  · obtain ⟨w,q⟩ := (triple_iff_quad H).mp u
    obtain ⟨g,v,c,_⟩ := q.lift H a.pos
    exact (r g v).trans_eq c
  obtain ⟨g,v,_,d⟩ := q.lift H a.pos
  exact (s g v).trans_eq d

theorem Joint.least (a : Joint H (m+1) e f) :
    LeastQuad (anchor (m+1)) e ((initial H).act f 2) ((initial H).act f 4) :=
  a.1.least_iff.mpr ⟨a.2 1 (by decide) (by omega),a.2 2 (by decide) (by omega)⟩

/-- The hypothesis `Universal H` is false (`Raised.not_universal` in `CodexForwardCounter`), so this says nothing about `Simultaneous`.
Whether `Simultaneous` holds is not decided by the failure of `Universal H`. -/
theorem simultaneous_of_universal (h : Universal H) (m : ℕ) :
    ∃ K, ∀ k > K, Simultaneous (anchor (m+1)) (high k) := by
  obtain ⟨K,d⟩ := joint_of_universal h (m+1)
  refine ⟨K,fun k u => ?_⟩
  obtain ⟨N,t⟩ := d k u
  exact ⟨_,_,(t (N+1) (by omega)).least⟩

/-- A finite sufficient condition for the earlier minimal input. -/
theorem initial_stage (d : 0 < k) (l : anchor m < Force.start k)
    (h : i < mark m) (u : Triple (read (values m) i) (anchor m) (Force.start k)) :
    MinimalChart (prior m i k) (levels m k) := by
  have a := (values_min m).1
  have t : Admitted (stem m i) (values m ++ [Force.start k]) := by
    apply (attach_iff a.valid (Nat.le_of_lt_succ h)).mpr
    rw [last_values]
    exact ⟨a,l,u⟩
  exact force_snoc (values_min m) (RealizeTapePointwise.pure_doubling m).zero t d

def FailsAt (H : Leveled) (m i k n : ℕ) :=
  let P := family m i k n
  let a := index m k
  let xs := input m k n
  Step P a ∧ xs ∈ RoadmapFront.front H P ∧
    forward H P a xs ∉ RoadmapFront.front H (target P a)

/-- There are just two candidate tapes at each sufficiently high roof.
No comparison of residues is required in this criterion. -/
theorem fork (H : Leveled) (w : 0 < m) (d : 0 < k) (l : anchor m < Force.start k)
    (x : Triple 2 (anchor m) (Force.start k))
    (t : Triple 4 (anchor m) (Force.start k))
    (u : ¬Simultaneous (anchor m) (high k)) :
    ∃ N, ∀ n > N, FailsAt H m 2 k n ∨ FailsAt H m 3 k n := by
  have p : 2 < mark m := by rw [mark_eq];omega
  have q : 3 < mark m := by rw [mark_eq];omega
  have a := initial_stage d l p (by rw [values_pow m (by omega : 1 < mark m)];exact x)
  have c := initial_stage d l q (by rw [values_pow m p];exact t)
  have v : 1 < anchor m := Nat.one_lt_two_pow (by omega : 2+m ≠ 0)
  have g : anchor m < high k := by
    have j : mark m ≤ (prior m 2 k).length := by
      rw [prior_length];have := Nat.two_pow_pos k;omega
    have y := RealizeTapePointwise.earlier a.1 j
    rw [middle,owner] at y
    exact y
  obtain ⟨N,h⟩ := high_windows H v g
  refine ⟨N,fun n r => ?_⟩
  obtain ⟨j,b,⟨f,i⟩,z⟩ := h n r
  obtain ⟨s,y,o⟩ := DyadicTests.front a (by decide) p j b i
  obtain ⟨s',y',o'⟩ := DyadicTests.front c (by decide) q j b i
  rw [values_pow m (by omega : 1 < mark m)] at o
  rw [values_pow m p] at o'
  have h' := (pair_iff.mp (winner_row a (by decide) p H
    (admit a (by decide) p b i)).1).1
  by_cases h₁ : Wins H (anchor m) (high k) (Force.start n) 2
  · refine Or.inr ⟨s',y',fun B => u ⟨_,_,h'.least_iff.mpr ⟨?_,?_⟩⟩⟩
    · exact (z _ (RealizeTapePointwise.pow_lt (by omega : 1 < 2+m))).mp h₁
    · exact (z _ (RealizeTapePointwise.pow_lt (by omega : 2 < 2+m))).mp (o'.mp B)
  exact Or.inl ⟨s,y,fun B => h₁ (o.mp B)⟩

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.Pair.least_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.simultaneous_of_universal
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.fork

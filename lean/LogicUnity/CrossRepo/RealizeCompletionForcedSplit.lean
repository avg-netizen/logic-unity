import LogicUnity.CrossRepo.RealizeCompletionForcedChain
import LogicUnity.CrossRepo.RealizeCompletionMiddleChain
import LogicUnity.CrossRepo.RealizeCompletionSplitOrder

/-!
# The two transports and their strict numerical comparison occur on the front

The old reply and one that increases it are both available. The
solver strictly beats every lift first moving the lower roof.
This includes the lift by the square of the splitting word.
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


open RealizeTapePointwise (Triple)
open AppFiniteCriticalAction

variable {us : List ℕ} {q r : ℕ} {Q : Pat} (s : Step P k)

theorem Step.pure_feasible (a : Admitted P xs) (c : s.Feasible H xs us) :
    ∃ f : LTerm, let w := term (initial H) (root H) f
      RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2 ∧
      answerAt H P k xs w = us := by
  obtain ⟨f,e⟩ := Option.isSome_iff_exists.mp ((s.try_iff H a c.len).mpr c)
  have t : RealizeRowSolver.solve (tests (splice P k xs us) (lastRow P k)) = some f := e
  exact ⟨f,s.final_witness a.length c.len ((test_at H).mp (List.find?_some t))⟩

theorem triple_above (H : Leveled) (l : r < q) :
    ∃ N, ∀ p, N < p → Triple r q p := by
  let A := initial H
  obtain ⟨v,h,f⟩ := jump H l
  let g := term A (root H) v
  have j : q < A.act g q := f.symm.trans_lt (A.act_strictMono g l)
  have t : Triple r q (A.act g q) := by
    refine (actual_triple H).mpr ⟨g,⟨by simp,h⟩,fun i b => ?_⟩
    simp only [List.length_cons,List.length_nil] at b
    have d : i ≤ 1 := by omega
    interval_cases i
    · exact f
    · rfl
  exact ⟨_,fun p u => t.raise l j u.le⟩

/-- On any sufficiently high extension, the old answer is retained.
There is also a strictly larger answer containing the old roof. -/
theorem Step.above_split (a : Admitted P xs) (c : s.Feasible H xs us) (m : r ∈ us) :
    ∃ N, ∀ {Q ys} (w : Step Q k), P <+: Q → Admitted Q ys →
      (∀ i ≤ k+1, read ys i = read xs i) → N < read ys (k+2) →
      let q := read xs (k+2)
      let p := read ys (k+2)
      w.Feasible H ys us ∧ (∃ vs, w.Feasible H ys vs ∧ Smaller us vs ∧ q ∈ vs) ∧
      Triple r q p ∧ evalL (p+1) (choice Q k ys) + 2^q < 2^p ∧
      ∀ g v, sigN (p+1) g = q → actN (p+1) g q = p →
        evalL (p+1) (choice Q k ys) < evalL (p+1) (.dot g v) := by
  let A := initial H
  let q := read xs (k+2)
  obtain ⟨lo,hi⟩ := in_gap.mp ((s.interval a c).subset m)
  obtain ⟨b,t⟩ := triple_above H hi
  obtain ⟨f,v,e⟩ := s.pure_feasible a c
  refine ⟨max q b,?_⟩
  intro Q ys w l u i z
  have d : q < read ys (k+2) := (le_max_left _ _).trans_lt z
  have j := t _ ((le_max_right _ _).trans_lt z)
  obtain ⟨D,Y⟩ := s.lower_extension w l a i d v
  have h := Y.trans e
  have M := D.early_choice u (h.symm ▸ m : r ∈ answerAt H Q k ys (term A (root H) f)) j
  obtain ⟨g,p⟩ := (actual_triple H).mp j
  have gr : A.crit g = r := p.1.choose_spec
  have gq : A.act g r = q := p.2 0 (by simp)
  have gp : A.act g q = read ys (k+2) := p.2 1 (by simp)
  have L := D.undercut u (h:=g)
    (by rw [i _ le_rfl,gr];exact lo) gp ⟨r,by rw [h];exact m,gr.le⟩
  dsimp only at L
  rw [h] at L
  exact ⟨L.1,⟨_,L.2.1,L.2.2,List.mem_map.mpr ⟨r,m,gq⟩⟩,j,M⟩

/-- This holds for each supplied solution at a fixed prefix, even
if the supplied solution already has the least possible reply. -/
theorem Step.front_split (lastRow : k+1 = P.length)
    (a : Admitted P xs) (z : read xs 0 = 0) (f : Force.Fixed P xs)
    (c : s.Feasible H xs us) (m : r ∈ us) (B : ℕ) :
    ∃ n ys, let Q := Force.suffix P n
      let w := s.on_extension (Force.original P n) (Force.valid s.valid n)
      let q := read xs (k+2)
      let p := read ys (k+2)
      ys ∈ front H Q ∧ (∀ i ≤ k+1, read ys i = read xs i) ∧ B < p ∧
      w.Feasible H ys us ∧ (∃ vs, w.Feasible H ys vs ∧ Smaller us vs ∧ q ∈ vs) ∧
      Triple r q p ∧ evalL (p+1) (choice Q k ys) + 2^q < 2^p ∧
      ∀ g v, sigN (p+1) g = q → actN (p+1) g q = p →
        evalL (p+1) (choice Q k ys) < evalL (p+1) (.dot g v) := by
  obtain ⟨N,t⟩ := s.above_split a c m
  obtain ⟨n,ys,l,i,d,_⟩ := s.high_front H lastRow a z f (max B N)
  exact ⟨n,ys,l,i,(le_max_left _ _).trans_lt d,
    t _ (Force.original P n) ((exact_front H).mp l).1 i ((le_max_right _ _).trans_lt d)⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.pure_feasible
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.above_split
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.front_split

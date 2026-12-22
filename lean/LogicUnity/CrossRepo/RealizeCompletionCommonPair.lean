import LogicUnity.CrossRepo.RealizeCompletionForcedSplit
import LogicUnity.CrossRepo.RealizeCompletionCommonSetup

/-!
# The local optimization problem for a pair of images

A full last pin p can be appended to 0 ↦ b, 1 ↦ e. Each specified
witness becomes available, with all its images below b unchanged,
at every sufficiently large p.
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

open AppFiniteCriticalAction RoadWitnessRigid
variable {f g : (initial H).A} {x : ℕ}

structure Pair (H : Leveled) (b e : ℕ) (f : (initial H).A) : Prop where
  crit : (initial H).crit f = 0
  at_zero : (initial H).act f 0 = b
  at_one : (initial H).act f 1 = e

theorem exists_pair (H : Leveled) (l : 0 < b) (u : b < e) :
    ∃ f, Pair H b e f := by
  let N := e+9
  have en : e < N := by unfold N;omega
  have bn := u.trans en
  obtain ⟨d,a,_⟩ := RealizeTapePointwise.generator_small (N:=N) (by unfold N;omega)
  obtain ⟨c,r⟩ := RealizeTapePointwise.pair_actions u en
  obtain ⟨v,h,_,z⟩ := pred_word (by omega) (l.trans_eq c.symm)
  obtain ⟨j,t⟩ := same_residue h
  have v0 : actN N v 0 = b := by rw [←d,←sigN_app,j,c]
  have v1 : actN N v 1 = e := by
    have k := actN_app N v .gen 0
    rwa [v0,a,t b,r,eq_comm] at k
  exact ⟨term (initial H) (root H) v,(finite_critical H (by omega : 0 < N)).mp z,
    (finite_image H (Nat.zero_le _) bn).mp v0,(finite_image H (by omega) en).mp v1⟩

theorem Pair.row (d : Pair H b e f) (h : (initial H).act f b = p) :
    RowActs (initial H) f [0,1,b,e,p] 2 := by
  refine ⟨⟨by simp,d.crit⟩,fun i l => ?_⟩
  simp only [List.length_cons,List.length_nil] at l
  have j : i ≤ 2 := by omega
  interval_cases i
  · exact d.at_zero
  · exact d.at_one
  · exact h

theorem pair_iff :
    RowActs (initial H) f [0,1,b,e,p] 2 ↔ Pair H b e f ∧ (initial H).act f b = p := by
  exact ⟨fun h => ⟨⟨h.1.choose_spec,h.2 0 (by simp),h.2 1 (by simp)⟩,h.2 2 (by simp)⟩,
    fun h => h.1.row h.2⟩

theorem Pair.raise (d : Pair H b e f) (l : 1 < b) (u : (initial H).act f b < p) :
    ∃ g, RowActs (initial H) g [0,1,b,e,p] 2 ∧
      ∀ x < b, (initial H).act g x = (initial H).act f x := by
  let A := initial H
  have be : b < e := d.at_zero.symm.trans_lt ((A.act_strictMono f (by decide : 0 < 1)).trans_eq d.at_one)
  have eq : e < A.act f b := d.at_one.symm.trans_lt (A.act_strictMono f l)
  obtain ⟨v,c,t⟩ := jump H u
  let w := term A (root H) v
  have y : b < A.crit w := (be.trans eq).trans_eq c.symm
  have h (x) (j : x < b) : A.act (A.app w f) x = A.act f x :=
    (app_fixed (j.trans y) f).trans (A.crit_fix w _ ((A.act_strictMono f j).trans_eq c.symm))
  have g : Pair H b e (A.app w f) :=
    ⟨by rw [A.crit_app,d.crit];exact A.crit_fix _ _ (by omega),
      (h _ (by omega)).trans d.at_zero,(h _ l).trans d.at_one⟩
  exact ⟨_,g.row ((app_fixed y f).trans t),h⟩

noncomputable def winner (H : Leveled) (b e p : ℕ) :=
  term (initial H) (root H) ((RealizeRowSolver.witness [0,1,b,e,p] 2).getD .gen)

/-- The minimum is over the first two pins alone. -/
theorem exists_low (H : Leveled) (l : 0 < b) (u : b < e) (x : ℕ) :
    ∃ f, Pair H b e f ∧ ∀ g, Pair H b e g →
      (initial H).act f x ≤ (initial H).act g x := by
  classical
  obtain ⟨g,h⟩ := exists_pair H l u
  have w : ∃ n, ∃ f, Pair H b e f ∧ (initial H).act f x = n := ⟨_,_,h,rfl⟩
  obtain ⟨f,d,v⟩ := Nat.find_spec w
  exact ⟨f,d,fun g a => v.trans_le (Nat.find_min' w ⟨g,a,rfl⟩)⟩

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.exists_pair
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.Pair.raise
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.exists_low

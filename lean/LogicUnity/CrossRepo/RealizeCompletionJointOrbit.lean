import LogicUnity.CrossRepo.RealizeCompletionJointMinimum
import LogicUnity.CrossRepo.RealizeCompletionOrbitCharts
import LogicUnity.CrossRepo.RealizeCompletionMiddleChain

/-!
# Simultaneous minima on the first two requests

The two observations at 2 and 4 are the next two entries of a
stride-one row starting b,e. This is an exact description of the
range, including words originally built using composition.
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

variable {f : (initial H).A} {x z t : ℕ}

def Quad (b e x t : ℕ) : Prop :=
  (RealizeRowSolver.witness [b,e,x,t] 1).isSome = true

theorem actual_quad (H : Leveled) :
    Quad b e x t ↔ ∃ g, RowActs (initial H) g [b,e,x,t] 1 :=
  allowed_change H (θ:=read [b,e,x,t]) ([0,1,2,3],1)

theorem Quad.triple (H : Leveled) (q : Quad b e x t) : Triple b e x := by
  obtain ⟨g,w⟩ := (actual_quad H).mp q
  refine (actual_triple H).mpr ⟨g,⟨by simp,w.1.choose_spec⟩,fun i l => ?_⟩
  change i+1 < 3 at l
  have : i < 2 := by omega
  interval_cases i
  · exact w.2 0 (by simp)
  · exact w.2 1 (by simp)

theorem triple_iff_quad (H : Leveled) : Triple b e x ↔ ∃ t, Quad b e x t := by
  refine ⟨fun u => ?_,fun ⟨_,q⟩ => q.triple H⟩
  obtain ⟨g,w⟩ := (actual_triple H).mp u
  refine ⟨(initial H).act g x,(actual_quad H).mpr
    ⟨g,⟨by simp,w.1.choose_spec⟩,fun i l => ?_⟩⟩
  change i+1 < 4 at l
  have : i < 3 := by omega
  interval_cases i
  · exact w.2 0 (by simp)
  · exact w.2 1 (by simp)
  · rfl

theorem Pair.quad (a : Pair H b e f) :
    Quad b e ((initial H).act f 2) ((initial H).act f 4) := by
  obtain ⟨g,w⟩ := (actual_quad H (b:=0) (e:=1) (x:=2) (t:=4)).mp
    (base_sharp.least.1.rows ([0,1,2,3],1) (by decide))
  rw [←a.at_zero,←a.at_one]
  exact (actual_quad H).mpr ⟨_,rowActs_app _ w f⟩

theorem Quad.lift (H : Leveled) (l : 0 < b) (q : Quad b e x t) :
    ∃ f, Pair H b e f ∧ (initial H).act f 2 = x ∧ (initial H).act f 4 = t := by
  let N := b+e+x+t+9
  let ys := [0,1,2,4,b,e,x,t]
  have h : OrbitRows.Ground [0,1,2,4] := fun _ _ => rfl
  have n : 9 ≤ N := by unfold N;omega
  have u : ∀ j ∈ ys, j < N := by
    intro j v
    simp only [ys,List.mem_cons,List.not_mem_nil,or_false] at v
    unfold N;omega
  have v := RealizeFiniteOrbits.witness_at (N:=N)
    (xs:=[b,e,x,t]) (fun _ r => u _ (by simp [ys] at r ⊢;tauto)) 1
  obtain ⟨g,w⟩ := v.mp q
  have pos : 1 ≤ AppFiniteCriticalAction.sigN N g := l.trans_eq w.1.choose_spec.symm
  obtain ⟨f,d,_⟩ := RealizeRowSolver.drop_pred (n:=4) (k:=4) (xs:=ys) (by rfl)
    (h.source n (Or.inr rfl)) (RealizeTapePointwise.generator_small n).1 pos w
  have a := allowed_change H (θ:=id) (ys,4)
  simp only [List.map_id] at a
  obtain ⟨r,j⟩ := a.mp ((RealizeFiniteOrbits.witness_at u _).mpr ⟨f,d⟩)
  exact ⟨r,⟨j.1.choose_spec,j.2 0 (by simp [ys]),j.2 1 (by simp [ys])⟩,
    j.2 2 (by simp [ys]),j.2 3 (by simp [ys])⟩

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.Pair.quad
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.Quad.lift

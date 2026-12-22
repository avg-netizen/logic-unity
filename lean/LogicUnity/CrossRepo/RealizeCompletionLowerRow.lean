import LogicUnity.CrossRepo.RealizeCompletionLabels
import LogicUnity.CrossRepo.RealizeCompletionRaise
import LogicUnity.CrossRepo.RealizeRowSolverOrder

/-!
# Lowering one roof locally

Work on the coordinates of one suitable row. The old chart is
unchanged. A lower roof for this row need not fit any later row.
Transport back to the prescribed roof always works. If a transport
moves a request, there is a strictly better completion in its fiber.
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

variable {q : ℕ} {f g h : (initial H).A} {w : LTerm}

theorem choice_le (H : Leveled) (a : Admitted P xs) (t : k < P.length)
    (e : RowActs (initial H) (term (initial H) (root H) w)
      (P[k].1.map (read xs)) P[k].2) :
    evalL (read xs (k+2)+1) (choice P k xs) ≤ evalL (read xs (k+2)+1) w := by
  have d : RealizeRowSolver.solve (tests xs P[k]) = some (choice P k xs) := choice_at a t
  have b := (RealizeRowSolver.solve_first d).2 w ((test_at H).mpr e)
  rwa [cut_eq a (a.valid.rows k t) (by omega)] at b

noncomputable def answerAt (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) (f : (initial H).A) :=
  ((ask P k).map (read xs)).map ((initial H).act f)

def setRoof (xs : List ℕ) (k q i : ℕ) : ℕ :=
  if i = k+2 then q else read xs i

variable (s : Step P k)

/-- A witness at a lower roof. No extension through the suffix is required. -/
structure Step.LowerRow (H : Leveled) (xs : List ℕ) (q : ℕ) (f : (initial H).A) : Prop where
  low : read xs (k+1) < q
  high : q < read xs (k+2)
  acts : RowActs (initial H) f ((P[k]'s.fit).1.map (setRoof xs k q)) (P[k]'s.fit).2

variable {s} (d : s.LowerRow H xs q f)

include d in
theorem Step.LowerRow.pin :
    (initial H).act f (read xs (gapHi (P[k]'s.fit))) = q := by
  have row := s.valid.rows k s.fit
  obtain ⟨sz,_⟩ := suitable_size row s.suit
  have e := AppPartialCopy.row_image d.acts (P[k]'s.fit).2 (by omega)
  have t := row.next
  unfold fromEnd at t
  have z := (gap_bounds row s.suit).2.1
  change (initial H).act f (setRoof xs k q (gapHi (P[k]'s.fit))) = _ at e
  rw [← two_mul,show 2*(P[k]'s.fit).2 = (P[k]'s.fit).1.length-1 by omega,t,
    setRoof,if_neg (by omega),setRoof,if_pos rfl] at e
  exact e

include d in
theorem Step.LowerRow.lift (a : Admitted P xs)
    (above : read xs (k+1) < (initial H).crit h)
    (roof : (initial H).act h q = read xs (k+2)) :
    RowActs (initial H) ((initial H).app h f) ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2 ∧
    s.Feasible H xs ((answerAt H P k xs f).map ((initial H).act h)) := by
  let A := initial H
  have n := a.length
  have t := s.fit
  have fix (i : ℕ) (l : i ≤ k+1) : A.act h (read xs i) = read xs i := by
    apply A.crit_fix
    rcases l.eq_or_lt with rfl|u
    · exact above
    exact (RealizeTapePointwise.read_lt a.sorted u (by omega)).trans above
  have v := rowActs_app _ d.acts h
  have e : (((P[k]'s.fit).1.map (setRoof xs k q)).map (A.act h)) =
      (P[k]'s.fit).1.map (read xs) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i m
    change A.act h (setRoof xs k q i) = _
    unfold setRoof
    split
    · subst i; exact roof
    · have := (s.valid.rows k t).entry_le m
      exact fix _ (by omega)
  rw [e] at v
  refine ⟨v,_,v,?_⟩
  simp only [answerAt,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i m
  have j := (s.gap.2 i m).2
  have z := (gap_bounds (s.valid.rows k t) s.suit).2.1
  have u := A.act_app h f (read xs i)
  rwa [fix _ (by omega)] at u

include d in
theorem Step.LowerRow.retain (a : Admitted P xs) :
    s.Feasible H xs (answerAt H P k xs f) := by
  obtain ⟨v,c,b⟩ := jump H d.high
  let A := initial H
  let g := term A (root H) v
  obtain ⟨u,j⟩ := d.lift a (d.low.trans_eq c.symm) b
  refine ⟨A.app g f,u,?_⟩
  have tr : answerAt H P k xs (A.app g f) = (answerAt H P k xs f).map (A.act g) := by
    simp only [answerAt,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i m
    have t := s.fit
    have n := a.length
    have l := (s.gap.2 i m).2
    have z := (gap_bounds (s.valid.rows k t) s.suit).2.1
    exact app_fixed (((RealizeTapePointwise.read_lt a.sorted (by omega : i < k+1)
      (by omega)).trans d.low).trans_eq c.symm) _
  change answerAt H P k xs (A.app g f) = _
  rw [tr]
  apply (List.map_congr_left (g:=id) (fun x m => ?_)).trans (List.map_id _)
  obtain ⟨_,l,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp l
  have t := s.fit
  have n := a.length
  have z := (gap_bounds (s.valid.rows k t) s.suit).2.1
  have lt := RealizeTapePointwise.read_lt a.sorted (s.gap.2 _ mi).2 (by omega)
  exact A.crit_fix g _ (((A.act_strictMono f lt).trans_eq d.pin).trans_eq c.symm)

include d in
theorem Step.LowerRow.undercut (a : Admitted P xs)
    (above : read xs (k+1) < (initial H).crit h)
    (roof : (initial H).act h q = read xs (k+2))
    (move : ∃ z ∈ answerAt H P k xs f, (initial H).crit h ≤ z) :
    let us := answerAt H P k xs f
    s.Feasible H xs us ∧ s.Feasible H xs (us.map ((initial H).act h)) ∧
      us ⊑ us.map ((initial H).act h) ∧ us ≠ us.map ((initial H).act h) := by
  let A := initial H
  refine ⟨d.retain a,(d.lift a above roof).2,le_map _ h,?_⟩
  obtain ⟨z,m,u⟩ := move
  intro eq
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  have y := congrArg (fun l => read l i) eq
  rw [read_map hi,read_pos hi] at y
  have go (z : ℕ) (l : A.crit h ≤ z) : z < A.act h z := by
    induction z, l using Nat.le_induction with
    | base => exact A.crit_lt h
    | succ z _ ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (A.act_strictMono h (Nat.lt_succ_self z)))
  exact (go _ u).ne y

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.choice_le
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.LowerRow.undercut

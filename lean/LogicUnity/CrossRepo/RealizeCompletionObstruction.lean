import LogicUnity.CrossRepo.RealizeCompletionLowerRow
import LogicUnity.CrossRepo.RealizeTapePointwiseBackward

/-!
# How a later row can enforce a higher roof

A lower solution on a minimal input has a later obstruction that
mentions the changed coordinate. For triples, one can sharpen this
to a specific earlier anchor or to a missing triple at the new anchor.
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
variable {i j q : ℕ} {s : Step P k} {f : (initial H).A}

theorem lower_order (a : Admitted P xs) (t : k < P.length)
    (lo : read xs (k+1) < q) (hi : q < read xs (k+2)) :
    ∀ i j, i < j → j < P.length+2 → setRoof xs k q i < setRoof xs k q j := by
  intro i j d b
  have n := a.length
  have inc := RealizeTapePointwise.read_lt a.sorted d (by omega)
  unfold setRoof
  split
  · subst i; rw [if_neg (by omega)];exact hi.trans inc
  split
  · subst j
    rcases (show i ≤ k+1 by omega).eq_or_lt with rfl|l
    · exact lo
    exact (RealizeTapePointwise.read_lt a.sorted l (by omega)).trans lo
  exact inc

theorem allowed_change (H : Leveled) {θ : ℕ → ℕ} (r : Row × ℕ) :
    (RealizeRowSolver.witness (r.1.map θ) r.2).isSome = true ↔
      ∃ w, RowActs (initial H) w (r.1.map θ) r.2 := by
  have lh : Laver (initial H) (ops H) := laver _
  rw [RealizeRowSolver.witness_code_iff (root H) lh]
  have g : gamma (initial H) (root H) = id := funext (initial_gamma H)
  rw [g,List.map_id]
  constructor
  · rintro ⟨v,h⟩; exact ⟨build H v,h⟩
  · rintro ⟨v,h⟩
    obtain ⟨w,rfl⟩ := RealizeQiUniversality.generated H v
    exact ⟨w,h⟩

variable (d : s.LowerRow H xs q f)
include d in
theorem Step.LowerRow.obstruction (m : MinimalChart P xs) :
    ∃ i, ∃ t : i < P.length, k < i ∧ k+2 ∈ P[i].1 ∧
      ¬ (RealizeRowSolver.witness (P[i].1.map (setRoof xs k q)) P[i].2).isSome = true := by
  have l := s.fit
  have n := m.1.length
  by_contra! fail
  have b : Supported (initial H) P (setRoof xs k q) := by
    intro r mem
    obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp mem
    by_cases use : k+2 ∈ P[i].1
    · have u : k ≤ i := by have := (s.valid.rows i t).entry_le use;omega
      rcases u.eq_or_lt with rfl|v
      · exact ⟨f,d.acts⟩
      · apply (allowed_change H _).mp
        exact fail i t v use
    have e : P[i].1.map (setRoof xs k q) = P[i].1.map (read xs) := by
      apply List.map_congr_left
      intro j hj
      exact if_neg (fun h : j = k+2 => use (h ▸ hj))
    rw [e]
    exact ((supported_iff H).mp m.1).2.2.2 _ mem
  have a := sampled s.valid (lower_order m.1 l d.low d.high) b
  have eq := m.2 _ a ((pointwise_iff (a.length.trans n.symm)).mpr (by
    intro i h
    rw [read_sample (h.trans_eq a.length),setRoof]
    split
    · subst i; exact d.high.le
    exact le_rfl))
  have t := read_sample (θ:=setRoof xs k q) (by omega : k+2 < P.length+2)
  rw [eq,setRoof,if_pos rfl] at t
  exact d.high.ne t.symm

include d in
theorem Step.LowerRow.terminal (m : MinimalChart P xs) (e : k+1 = P.length) : False := by
  obtain ⟨i,t,b,_⟩ := d.obstruction m
  omega

theorem triple_form {r : Row × ℕ} (a : RowAt (i+1) r) (l : r.1.length < 4) :
    ∃ j ≤ i, r = ([j,i+1,i+2],1) := by
  obtain ⟨u,t⟩ := r
  have n := a.nontrivial
  have p := a.step_pos
  have b := a.step_fits
  change u.length < 4 at l
  change 3 ≤ u.length at n
  change 0 < t at p
  change t+2 ≤ u.length at b
  obtain rfl : t = 1 := by omega
  match u with
  | [j,x,y] =>
    have e : x = i+1 := a.own
    have g : y = i+2 := a.next
    have c : j < x := (List.pairwise_cons.mp a.increasing).1 x (by simp)
    exact ⟨j,by omega,by rw [e,g]⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at n l <;> omega

/- Every owner test is inherited. A remaining triple obstruction
must use the roof as its first position and occur strictly later. -/
include d in
theorem Step.LowerRow.later_anchor (m : MinimalChart P xs)
    (chain : ∀ j ≤ k+1, Triple (read xs j) q (read xs (k+2))) :
    ∃ i, ∃ t : i < P.length, k < i ∧ k+2 ∈ P[i].1 ∧
      ¬ (RealizeRowSolver.witness (P[i].1.map (setRoof xs k q)) P[i].2).isSome = true ∧
      (4 ≤ P[i].1.length ∨
        (k+2 ≤ i ∧ P[i] = ([k+2,i+1,i+2],1) ∧
          ¬ Triple q (read xs (k+2)) (read xs (i+1)))) := by
  obtain ⟨i,t,b,u,z⟩ := d.obstruction m
  refine ⟨i,t,b,u,fun h => z h,?_⟩
  by_cases l : 4 ≤ P[i].1.length
  · exact .inl l
  obtain ⟨j,ji,e⟩ := triple_form (s.valid.rows i t) (lt_of_not_ge l)
  have n := m.1.length
  have o := RealizeTapePointwise.read_lt m.1.sorted (Nat.lt_succ_self (i+1)) (by omega)
  change read xs (i+1) < read xs (i+2) at o
  have inc := lower_order m.1 s.fit d.low d.high j (i+1) (by omega) (by omega)
  have v : Triple (read xs j) (read xs (i+1)) (read xs (i+2)) :=
    m.1.rows _ (e ▸ List.getElem_mem t : ([j,i+1,i+2],1) ∈ P)
  rw [e] at z u
  change ¬ Triple (setRoof xs k q j) (setRoof xs k q (i+1)) (setRoof xs k q (i+2)) at z
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases (show k+1 ≤ i from b).eq_or_lt with rfl|g
  · have a : read xs j < q := by
      simpa [setRoof,show j ≠ k+2 by omega] using inc
    have w := (chain j (by omega)).raise a d.high o.le
    exact False.elim (z (by simpa [setRoof,show j ≠ k+2 by omega] using w))
  have jk : j = k+2 := by omega
  subst j
  refine .inr ⟨by omega,e,fun tri => ?_⟩
  have h := RealizeTapePointwise.read_lt m.1.sorted (by omega : k+2 < i+1) (by omega)
  have w := v.back o tri d.high h le_rfl
  exact z (by simpa only [setRoof,if_true,if_neg (show i+1 ≠ k+2 by omega),if_neg (show i+2 ≠ k+2 by omega)] using w)

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.LowerRow.obstruction
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.LowerRow.later_anchor

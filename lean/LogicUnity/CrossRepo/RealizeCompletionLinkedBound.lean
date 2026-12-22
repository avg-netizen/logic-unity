import LogicUnity.CrossRepo.RealizeCompletionMiddleSuccessor
import LogicUnity.CrossRepo.BOPathProductRows

/-!
# Reply bounds on minimal inputs extending the first active prefix

For the next row of linked form all three possibilities pass.
Consequently every feasible reply is strictly below every feasible
local roof, unless the changed coordinate is used again later.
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

open RealizeTapePointwise (Triple read_lt Pass)
open RealizeQiCompletion (middle)

namespace Middle

variable {q z : ℕ} {s : Step P 3} {f : (initial H).A}
open BOPath.Above.Product (Form)
open RawFrozenSuffixCopy (High)

theorem next_form {r : Row × ℕ} (a : RowAt 5 r) (h : Form r) :
    r = ([3,4,5,6],1) ∨ r = ([0,1,2,3,5,6],3) ∨ r = ([0,1,2,4,5,6],3) := by
  cases h with
  | upper h =>
    obtain ⟨u,t⟩ := r
    obtain ⟨hu,l⟩ := h
    have p : 0 < t := a.step_pos
    change t+3 ≤ u.length at l
    have o : u.Pairwise (· < ·) := a.increasing
    have b : u.length ≤ 4 := by
      by_contra! g
      have eq (i j : ℕ) (x : i < j) (y : j < u.length) :
          (u[i]'(by omega)) < u[j] := List.pairwise_iff_getElem.mp o _ _ _ _ x
      have a₀ := hu _ (List.getElem_mem (by omega : 0 < u.length))
      have a₁ := eq 0 1 (by decide) (by omega)
      have a₂ := eq 1 2 (by decide) (by omega)
      have a₃ := eq 2 3 (by decide) (by omega)
      have a₄ := eq 3 4 (by decide) (by omega)
      have a₅ : (u[4]'(by omega)) ≤ 6 := a.entry_le (List.getElem_mem (by omega : 4 < u.length))
      omega
    have ht : t = 1 := by omega
    subst t
    have n : u.length = 4 := by omega
    rcases u with _|⟨i,_|⟨j,_|⟨k,_|⟨m,_|⟨x,xs⟩⟩⟩⟩⟩ <;> simp at n
    have e : k = 5 := a.own
    have f : m = 6 := a.next
    have low : 3 ≤ i := hu i (by simp)
    simp at o
    have ij : i = 3 ∧ j = 4 := by omega
    exact .inl (by rw [ij.1,ij.2,e,f])
  | @link w n h =>
    rcases w with _|⟨i,_|⟨j,_|⟨k,_|⟨x,xs⟩⟩⟩⟩ <;> simp at n
    have e : j = 5 := a.own
    have f : k = 6 := a.next
    have low := h i (by simp)
    have o : [0,1,2,i,j,k].Pairwise (· < ·) := a.increasing
    simp at o
    rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl
    · exact .inr (.inl (by rw [e,f];rfl))
    · exact .inr (.inr (by rw [e,f];rfl))

def Next (r : Row × ℕ) : Prop :=
  r.1.length = 3 ∨ Form r ∨ r = ([0,1,2,3,4,5,6],3)

/-- A minimal input with a reply reaching a lower roof must have
a further reference, strictly after the next row. -/
theorem further (m : MinimalChart P xs) (l : middle <+: P)
    (d : s.LowerRow H xs q f) (r : s.Feasible H xs [z]) (b : q ≤ z)
    (n : ∀ t : 4 < P.length, Next P[4]) :
    ∃ i, ∃ t : i < P.length, 5 ≤ i ∧ 5 ∈ P[i].1 ∧
      ¬ (RealizeRowSolver.witness (P[i].1.map (setRoof xs 3 z)) P[i].2).isSome = true ∧
      (4 ≤ P[i].1.length ∨
        (P[i] = ([5,i+1,i+2],1) ∧ ¬ Triple z (read xs 5) (read xs (i+1)))) := by
  obtain ⟨i,t,g,u,y,w⟩ := reply_obstruction m l d r b
  have v : 5 ≤ i := by
    by_contra! h
    obtain rfl : i = 4 := by omega
    obtain ⟨a₁,a₂,a₃,a₄⟩ := successor_rows m.1 l r t
    rcases n t with e|j|e
    · rcases w with c|c <;> omega
    · rcases next_form (s.valid.rows _ t) j with e|e|e
      · rw [e] at y; exact y a₁
      · rw [e] at y; exact y a₂
      · rw [e] at y; exact y a₃
    · rw [e] at y;exact y a₄
  exact ⟨i,t,v,u,y,w.imp_right And.right⟩

theorem reply_lt (m : MinimalChart P xs) (l : middle <+: P)
    (d : s.LowerRow H xs q f) (r : s.Feasible H xs [z])
    (n : ∀ t : 4 < P.length, Next P[4])
    (late : ∀ i, ∀ t : i < P.length, 5 ≤ i → 5 ∉ P[i].1) : z < q := by
  by_contra! g
  obtain ⟨i,t,v,u,_⟩ := further m l d r g n
  exact late i t v u

theorem chosen_lt (m : MinimalChart P xs) (l : middle <+: P)
    (d : s.LowerRow H xs q f)
    (n : ∀ t : 4 < P.length, Next P[4])
    (late : ∀ i, ∀ t : i < P.length, 5 ≤ i → 5 ∉ P[i].1) :
    ∃ z < q, chosen H P 3 xs = [z] := by
  let z := image H (RealizeQiComparison.pure (choice P 3 xs)) (read xs 2)
  have e : chosen H P 3 xs = [z] := by rw [chosen,ask_prefix l];rfl
  have b := s.chosen_ok H m.1
  rw [e] at b
  exact ⟨z,reply_lt m l d b n late,e⟩

end Middle
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.next_form
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.further
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.reply_lt
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.chosen_lt

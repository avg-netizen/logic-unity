import LogicUnity.CrossRepo.RealizeCompletionObstruction
import LogicUnity.CrossRepo.RealizeCompletionMiddle

/-!
# Consecutive triples at the first genuine completion

On an arbitrary chart of a tape extending the first active example,
a lower local solution and one more triple give a chain all the way
from the first coordinate.  It carries the lower solution through
any next triple, regardless of its anchor.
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

open RealizeTapePointwise (Triple read_lt)
open RealizeQiCompletion (middle)

theorem actual_triple (H : Leveled) {a b c : ℕ} :
    Triple a b c ↔ ∃ w, RowActs (initial H) w [a,b,c] 1 :=
  allowed_change H (θ:=read [a,b,c]) ([0,1,2],1)

theorem carry_triple {a b c : ℕ} (t : Triple a b c) (g : (initial H).A) :
    Triple ((initial H).act g a) ((initial H).act g b) ((initial H).act g c) := by
  obtain ⟨v,h⟩ := (actual_triple H).mp t
  exact (actual_triple H).mpr ⟨_,rowActs_app _ h g⟩

namespace Middle

variable {s : Step P 3} {q : ℕ} {f : (initial H).A}

theorem first_three (H : Leveled) (a : Admitted P xs) (l : middle <+: P) :
    Triple (read xs 0) (read xs 1) (read xs 2) ∧
    Triple (read xs 1) (read xs 2) (read xs 3) ∧
    Triple (read xs 2) (read xs 3) (read xs 4) := by
  have v := ((supported_iff H).mp a).2.2.2
  have t : Triple (read xs 0) (read xs 1) (read xs 2) :=
    a.rows ([0,1,2],1) (l.mem (by decide))
  obtain ⟨u,g⟩ := v ([0,1,2,3],1) (l.mem (by decide))
  obtain ⟨w,h⟩ := v ([0,1,2,3,4],2) (l.mem (by decide))
  change RowActs _ u [read xs 0,read xs 1,read xs 2,read xs 3] 1 at g
  change RowActs _ w [read xs 0,read xs 1,read xs 2,read xs 3,read xs 4] 2 at h
  let A := initial H
  have g0 : A.act u (read xs 0) = read xs 1 := g.2 0 (by simp)
  have g1 : A.act u (read xs 1) = read xs 2 := g.2 1 (by simp)
  have g2 : A.act u (read xs 2) = read xs 3 := g.2 2 (by simp)
  have h0 : A.act w (read xs 0) = read xs 2 := h.2 0 (by simp)
  have h1 : A.act w (read xs 1) = read xs 3 := h.2 1 (by simp)
  have h2 : A.act w (read xs 2) = read xs 4 := h.2 2 (by simp)
  exact ⟨t,by rw [←g0,←g1,←g2];exact carry_triple t u,
    by rw [←h0,←h1,←h2];exact carry_triple t w⟩

variable (d : s.LowerRow H xs q f)
include d in
theorem lower_chain (a : Admitted P xs) (l : middle <+: P) :
    let r := (initial H).act f (read xs 2)
    read xs 4 < r ∧ r < q ∧
    Triple (read xs 3) (read xs 4) r ∧ Triple (read xs 4) r q := by
  have e : P[3]'s.fit = ([0,1,3,4,5],2) := (l.getElem (by decide : 3 < middle.length)).symm
  have h := d.acts
  rw [e] at h
  change RowActs _ f [read xs 0,read xs 1,read xs 3,read xs 4,q] 2 at h
  have t := s.fit
  have n := a.length
  let A := initial H
  have h0 : A.act f (read xs 0) = read xs 3 := h.2 0 (by simp)
  have h1 : A.act f (read xs 1) = read xs 4 := h.2 1 (by simp)
  have h3 : A.act f (read xs 3) = q := h.2 2 (by simp)
  obtain ⟨u,v,_⟩ := first_three H a l
  have lo := read_lt a.sorted (by decide : 1 < 2) (by omega)
  have hi := read_lt a.sorted (by decide : 2 < 3) (by omega)
  refine ⟨h1.symm.trans_lt (A.act_strictMono f lo),(A.act_strictMono f hi).trans_eq h3,?_,?_⟩
  · rw [←h0,←h1]
    exact carry_triple u f
  · rw [←h1,←h3]
    exact carry_triple v f

include d in
theorem all_anchors (a : Admitted P xs) (l : middle <+: P)
    (split : Triple ((initial H).act f (read xs 2)) q (read xs 5)) :
    ∀ j ≤ 4, Triple (read xs j) q (read xs 5) := by
  have n := a.length
  have t := s.fit
  have u := read_lt a.sorted (by decide : 0 < 1) (by omega)
  have v := read_lt a.sorted (by decide : 1 < 2) (by omega)
  have w := read_lt a.sorted (by decide : 2 < 3) (by omega)
  have x := read_lt a.sorted (by decide : 3 < 4) (by omega)
  obtain ⟨t0,t1,t2⟩ := first_three H a l
  obtain ⟨y,z,t3,t4⟩ := lower_chain d a l
  have h4 := split.back d.high t4 y z le_rfl
  have h3 := h4.back d.high t3 x y z.le
  have h2 := h3.back d.high t2 w x d.low.le
  have h1 := h2.back d.high t1 v w (x.trans d.low).le
  have h0 := h1.back d.high t0 u v (w.trans (x.trans d.low)).le
  intro j hj
  interval_cases j <;> assumption

include d in
theorem later_row (m : MinimalChart P xs) (l : middle <+: P)
    (split : Triple ((initial H).act f (read xs 2)) q (read xs 5)) :
    ∃ i, ∃ t : i < P.length, 3 < i ∧ 5 ∈ P[i].1 ∧
      ¬ (RealizeRowSolver.witness (P[i].1.map (setRoof xs 3 q)) P[i].2).isSome = true ∧
      (4 ≤ P[i].1.length ∨
        (5 ≤ i ∧ P[i] = ([5,i+1,i+2],1) ∧
          ¬ Triple q (read xs 5) (read xs (i+1)))) :=
  d.later_anchor m (all_anchors d m.1 l split)

end Middle
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.all_anchors
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.later_row

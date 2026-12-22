import LogicUnity.CrossRepo.RealizeCompletionMiddleChain

/-!
# A feasible reply bounds the smaller roofs of a minimal input

The first proper completion has one request. If its answer z is
at least some attainable lower roof, z itself is an attainable
lower roof. All earlier anchors then accept z with the old roof
as the next point. This uses the actual high-row witness even if
it is unrelated to the lower one.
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
variable {q z : ℕ} {s : Step P k} {f : (initial H).A}

theorem Step.LowerRow.raise_to (d : s.LowerRow H xs q f) (a : Admitted P xs)
    (l : q ≤ z) (u : z < read xs (k+2)) :
    ∃ g, s.LowerRow H xs z g := by
  rcases l.eq_or_lt with rfl|v
  · exact ⟨f,d⟩
  let A := initial H
  obtain ⟨w,c,i⟩ := jump H v
  let h := term A (root H) w
  have t := s.fit
  have n := a.length
  have e : ((P[k]'s.fit).1.map (setRoof xs k q)).map (A.act h) =
      (P[k]'s.fit).1.map (setRoof xs k z) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j b
    have y := (s.valid.rows k t).entry_le b
    simp only [Function.comp_apply,setRoof]
    split
    · exact i
    apply A.crit_fix
    rcases (show j ≤ k+1 by omega).eq_or_lt with rfl|g
    · exact d.low.trans_eq c.symm
    exact ((read_lt a.sorted g (by omega)).trans d.low).trans_eq c.symm
  refine ⟨A.app h f,d.low.trans v,u,?_⟩
  rw [←e]
  exact rowActs_app _ d.acts h

namespace Middle

variable {t : Step P 3}

theorem ask_prefix (l : middle <+: P) : ask P 3 = [2] := by
  obtain ⟨V,rfl⟩ := l
  rfl

/-- A supplied reply gives both the long last row and the corresponding
four successive images. -/
theorem actual_words (a : Admitted P xs) (l : middle <+: P)
    (r : t.Feasible H xs [z]) :
    let A := initial H
    ∃ u g : A.A,
      A.crit u = read xs 0 ∧ A.act u (read xs 0) = read xs 3 ∧
      A.act u (read xs 1) = read xs 4 ∧ A.act u (read xs 2) = z ∧
      A.act u (read xs 3) = read xs 5 ∧
      A.crit g = read xs 3 ∧ A.act g (read xs 3) = read xs 4 ∧
      A.act g (read xs 4) = z ∧ A.act g z = read xs 5 := by
  let A := initial H
  obtain ⟨u,h,j⟩ := r
  have e : P[3]'t.fit = ([0,1,3,4,5],2) := (l.getElem (by decide : 3 < middle.length)).symm
  rw [e] at h
  rw [ask_prefix l] at j
  change RowActs A u [read xs 0,read xs 1,read xs 3,read xs 4,read xs 5] 2 at h
  have c : A.crit u = read xs 0 := h.1.choose_spec
  have u₀ : A.act u (read xs 0) = read xs 3 := h.2 0 (by simp)
  have u₁ : A.act u (read xs 1) = read xs 4 := h.2 1 (by simp)
  have u₂ : A.act u (read xs 2) = z := (List.cons.inj j).1
  have u₃ : A.act u (read xs 3) = read xs 5 := h.2 2 (by simp)
  obtain ⟨w,v⟩ := ((supported_iff H).mp a).2.2.2 ([0,1,2,3],1) (l.mem (by decide))
  change RowActs A w [read xs 0,read xs 1,read xs 2,read xs 3] 1 at v
  have b := rowActs_app _ v u
  simp only [List.map_cons,List.map_nil,u₀,u₁,u₂,u₃] at b
  exact ⟨u,A.app u w,c,u₀,u₁,u₂,u₃,b.1.choose_spec,
    b.2 0 (by simp),b.2 1 (by simp),b.2 2 (by simp)⟩

theorem bound_anchors (a : Admitted P xs) (l : middle <+: P)
    (r : t.Feasible H xs [z]) :
    ∀ i ≤ 4, Triple (read xs i) z (read xs 5) := by
  have n := a.length
  have y := t.fit
  have u := read_lt a.sorted (by decide : 0 < 1) (by omega)
  have v := read_lt a.sorted (by decide : 1 < 2) (by omega)
  have w := read_lt a.sorted (by decide : 2 < 3) (by omega)
  have x := read_lt a.sorted (by decide : 3 < 4) (by omega)
  obtain ⟨lo,hi⟩ := in_gap.mp ((t.interval a r).subset (List.mem_singleton_self z))
  obtain ⟨t0,t1,t2⟩ := first_three H a l
  obtain ⟨f,_,_,d,e,k,p,_⟩ := actual_words a l r
  have t3 : Triple (read xs 3) (read xs 4) z := by
    rw [←d,←e,←k];exact carry_triple t0 f
  have h4 : Triple (read xs 4) z (read xs 5) := by
    rw [←e,←k,←p];exact carry_triple t1 f
  have h3 := h4.back hi t3 x lo le_rfl
  have h2 := h3.back hi t2 w x lo.le
  have h1 := h2.back hi t1 v w (x.trans lo).le
  have h0 := h1.back hi t0 u v (w.trans (x.trans lo)).le
  intro i b
  interval_cases i <;> assumption

/-- No mechanism for the two words is assumed here. -/
theorem reply_obstruction (m : MinimalChart P xs) (l : middle <+: P)
    (d : t.LowerRow H xs q f) (r : t.Feasible H xs [z]) (b : q ≤ z) :
    ∃ i, ∃ h : i < P.length, 3 < i ∧ 5 ∈ P[i].1 ∧
      ¬ (RealizeRowSolver.witness (P[i].1.map (setRoof xs 3 z)) P[i].2).isSome = true ∧
      (4 ≤ P[i].1.length ∨
        (5 ≤ i ∧ P[i] = ([5,i+1,i+2],1) ∧
          ¬ Triple z (read xs 5) (read xs (i+1)))) := by
  have hi := (in_gap.mp ((t.interval m.1 r).subset (List.mem_singleton_self z))).2
  obtain ⟨g,w⟩ := d.raise_to m.1 b hi
  exact w.later_anchor m (bound_anchors m.1 l r)

end Middle
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.LowerRow.raise_to
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.actual_words
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.reply_obstruction

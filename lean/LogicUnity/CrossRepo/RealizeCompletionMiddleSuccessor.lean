import LogicUnity.CrossRepo.RealizeCompletionReplyBound

/-!
# A reply can replace the roof through the two links and the high row

Here a,b,c,d,e,z,p are the first seven completed values. A word u
sends a,b,c,d to d,e,z,p. The base row gives a word g with orbit
d,e,z,p. Applying g or g·g to u gives both of the required links.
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

theorem higher_end {ys : List ℕ} {p y : ℕ} (w : (initial H).A)
    (h : RowActs (initial H) w (ys ++ [p]) k)
    (low : ∀ j ∈ ys, j < p) (high : p ≤ y) :
    (RealizeRowSolver.witness (ys ++ [y]) k).isSome = true := by
  have e := (allowed_change H (θ:=id) (ys ++ [p],k))
  simp only [List.map_id] at e
  have r : Pass (ys ++ [p]) k := .inr (e.mpr ⟨_,h⟩)
  exact (r.raise H low high).resolve_left (by simp)

/-- The two link shapes, the high quadruple and the seven-entry
row pass after the reply takes the place of the old roof. -/
theorem successor_rows (a : Admitted P xs) (l : middle <+: P)
    (r : s.Feasible H xs [z]) (b : 4 < P.length) :
    let ok (u : Row × ℕ) :=
      (RealizeRowSolver.witness (u.1.map (setRoof xs 3 z)) u.2).isSome = true
    ok ([3,4,5,6],1) ∧ ok ([0,1,2,3,5,6],3) ∧
      ok ([0,1,2,4,5,6],3) ∧ ok ([0,1,2,3,4,5,6],3) := by
  let A := initial H
  have n := a.length
  have ab := read_lt a.sorted (by decide : 0 < 1) (by omega)
  have bc := read_lt a.sorted (by decide : 1 < 2) (by omega)
  have cd := read_lt a.sorted (by decide : 2 < 3) (by omega)
  have de := read_lt a.sorted (by decide : 3 < 4) (by omega)
  have py := read_lt a.sorted (by decide : 5 < 6) (by omega)
  obtain ⟨ez,zp⟩ := in_gap.mp ((s.interval a r).subset (List.mem_singleton_self z))
  change read xs 4 < z at ez
  change z < read xs 5 at zp
  obtain ⟨u,g,cu,ua,ub,uc,ud,cg,gd,ge,gz⟩ := actual_words a l r
  let w := A.app g g
  have cw : A.crit w = read xs 4 := square_critical cg gd
  have we : A.act w (read xs 4) = z := (square_agrees gd).trans ge
  have wz : A.act w z = read xs 5 := by
    have v := A.act_app g g (read xs 4)
    rwa [ge,gz] at v
  have link (h : A.A) (e : A.crit h = read xs 0) (x : ℕ)
      (ha : A.act h (read xs 0) = x) (hb : A.act h (read xs 1) = z)
      (hc : A.act h (read xs 2) = read xs 5) (lt : x < z) :
      (RealizeRowSolver.witness [read xs 0,read xs 1,read xs 2,x,z,read xs 6] 3).isSome = true := by
    apply higher_end (ys:=[read xs 0,read xs 1,read xs 2,x,z]) h _ _ py.le
    · refine ⟨⟨by simp,e⟩,fun i t => ?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil] at t
      have : i < 3 := by omega
      interval_cases i
      · exact ha
      · exact hb
      · exact hc
    · intro y m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl <;> omega
  have fix (h : A.A) (d : read xs 2 < A.crit h) :
      A.crit (A.app h u) = read xs 0 ∧
      A.act (A.app h u) (read xs 0) = A.act h (read xs 3) ∧
      A.act (A.app h u) (read xs 1) = A.act h (read xs 4) ∧
      A.act (A.app h u) (read xs 2) = A.act h z := by
    have g := bc.trans d
    have v := ab.trans g
    rw [A.crit_app,cu,A.crit_fix h _ v,app_fixed v,app_fixed g,app_fixed d,ua,ub,uc]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨c₁,a₁,b₁,d₁⟩ := fix w ((cd.trans de).trans_eq cw.symm)
  obtain ⟨c₂,a₂,b₂,d₂⟩ := fix g (cd.trans_eq cg.symm)
  refine ⟨?_,link _ c₁ _ (a₁.trans (A.crit_fix _ _ (de.trans_eq cw.symm)))
      (b₁.trans we) (d₁.trans wz) (de.trans ez),
    link _ c₂ _ (a₂.trans gd) (b₂.trans ge) (d₂.trans gz) ez,?_⟩
  · apply higher_end (ys:=[read xs 3,read xs 4,z]) g _ _ py.le
    · refine ⟨⟨by simp,cg⟩,fun i t => ?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil] at t
      have : i < 3 := by omega
      interval_cases i
      · exact gd
      · exact ge
      · exact gz
    · intro y m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> omega
  · apply higher_end (ys:=[read xs 0,read xs 1,read xs 2,read xs 3,read xs 4,z]) u _ _ py.le
    · refine ⟨⟨by simp,cu⟩,fun i t => ?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil] at t
      have : i < 4 := by omega
      interval_cases i
      · exact ua
      · exact ub
      · exact uc
      · exact ud
    · intro y m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end Middle
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Middle.successor_rows

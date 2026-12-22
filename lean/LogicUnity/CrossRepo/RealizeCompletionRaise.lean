import LogicUnity.CrossRepo.RealizeCompletionNonrigid

/-!
# Raising the roof of a suitable row

Transport the entire input chart by h·h. On the selected row and
its requests one can also transport a witness by h itself if the
two actions agree through the old roof on chart coordinates.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable (s : Step P k) {us vs : List ℕ}

theorem read_map {f : ℕ → ℕ} {i : ℕ} (l : i < xs.length) :
    read (xs.map f) i = f (read xs i) := by
  rw [read_pos (by simpa using l : i < (xs.map f).length),List.getElem_map,read_pos l]

theorem map_admitted (a : Admitted P xs) (h : (initial H).A) :
    Admitted P (xs.map ((initial H).act h)) := by
  refine (supported_iff H).mpr ⟨a.valid,by rw [List.length_map,a.length],
    List.pairwise_map.mpr (a.sorted.imp fun t => (initial H).act_strictMono h t),?_⟩
  intro r m
  obtain ⟨f,v⟩ := ((supported_iff H).mp a).2.2.2 r m
  have e : r.1.map (read (xs.map ((initial H).act h))) =
      (r.1.map (read xs)).map ((initial H).act h) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i b
    exact read_map ((Nat.lt_succ_of_le (valid_bounded a.valid r m i b)).trans_eq a.length.symm)
  rw [e]
  exact ⟨_,rowActs_app _ v h⟩

theorem le_map (xs : List ℕ) (h : (initial H).A) :
    xs ⊑ xs.map ((initial H).act h) := by
  apply (pointwise_iff (by simp)).mpr
  intro i b
  rw [read_map b]
  exact ((initial H).act_strictMono h).le_apply

theorem Step.transport (a : Admitted P xs) (f : s.Feasible H xs us)
    (h g : (initial H).A)
    (agree : ∀ i ≤ k+2, (initial H).act h (read xs i) = (initial H).act g (read xs i)) :
    s.Feasible H (xs.map ((initial H).act g)) (us.map ((initial H).act h)) := by
  let A := initial H
  have t := s.fit
  have n := a.length
  have e (r : List ℕ) (l : ∀ i ∈ r, i ≤ k+2) :
      r.map (read (xs.map (A.act g))) = (r.map (read xs)).map (A.act h) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i m
    have b := l i m
    exact (read_map (by omega : i < xs.length)).trans (agree _ b).symm
  obtain ⟨w,v,rfl⟩ := f
  refine ⟨A.app h w,?_,?_⟩
  · rw [e _ (fun _ b => (s.valid.rows k t).entry_le b)]
    exact rowActs_app _ v _
  · have bound : ∀ i ∈ ask P k, i ≤ k+2 := by
      intro i m
      have u := (s.gap.2 i m).2
      have l := (gap_bounds (s.valid.rows k t) s.suit).2.1
      omega
    rw [e _ bound]
    simp only [List.map_map,Function.comp_def]
    exact List.map_congr_left fun i _ => A.act_app h w (read xs i)

theorem Step.keep_replies (a : Admitted P xs) (f : s.Feasible H xs us)
    (g : (initial H).A) (e : (initial H).crit g = read xs (k+2)) :
    s.Feasible H (xs.map ((initial H).act g)) us := by
  have b := s.transport a f g g (fun _ _ => rfl)
  have d : us.map ((initial H).act g) = us := by
    apply List.map_congr_left (g:=id) (fun i m => ?_) |>.trans (List.map_id _)
    exact (initial H).crit_fix g _ ((in_gap.mp ((s.interval a f).subset m)).2.trans_eq e.symm)
  rwa [d] at b

theorem Step.raise (a : Admitted P xs) (f : s.Feasible H xs us) {q : ℕ} (m : q ∈ us) :
    ∃ ys vs, Admitted P ys ∧ xs ⊑ ys ∧ xs ≠ ys ∧
      (∀ i ≤ k+1, read ys i = read xs i) ∧
      (∀ zs, s.Feasible H xs zs → s.Feasible H ys zs) ∧
      s.Feasible H ys vs ∧ us ⊑ vs ∧ read xs (k+2) ∈ vs ∧ ¬s.Feasible H xs vs := by
  let A := initial H
  obtain ⟨lo,hi⟩ := in_gap.mp ((s.interval a f).subset m)
  obtain ⟨v,c,d⟩ := jump H hi
  let h := term A (root H) v
  let g := A.app h h
  let ys := xs.map (A.act g)
  have gh : A.crit g = read xs (k+2) := square_critical c d
  have t := s.fit
  have n := a.length
  have b : k+2 < xs.length := by omega
  have r : read xs (k+2) < read ys (k+2) := by
    have z := A.crit_lt g
    rw [gh] at z
    exact z.trans_eq (read_map b).symm
  have small (i : ℕ) (u : i ≤ k+1) : read xs i < q := by
    rcases u.eq_or_lt with rfl|p
    · exact lo
    · exact (RealizeTapePointwise.read_lt a.sorted p (by omega)).trans lo
  have fix (i : ℕ) (u : i ≤ k+1) : A.act g (read xs i) = read xs i :=
    A.crit_fix g _ (((small i u).trans hi).trans_eq gh.symm)
  have eq (i : ℕ) (u : i ≤ k+2) : A.act h (read xs i) = A.act g (read xs i) := by
    rcases u.eq_or_lt with rfl|p
    · exact (square_agrees d).symm
    · exact (A.crit_fix h _ ((small i (by omega)).trans_eq c.symm)).trans (fix _ (by omega)).symm
  have mem : read xs (k+2) ∈ us.map (A.act h) := List.mem_map.mpr ⟨q,m,d⟩
  refine ⟨ys,us.map (A.act h),map_admitted a g,le_map _ g,
    fun u => r.ne (congrArg (fun z => read z (k+2)) u),?_,
    fun _ z => s.keep_replies a z g gh,s.transport a f h g eq,le_map _ h,mem,?_⟩
  · exact fun i u => (read_map (by omega : i < xs.length)).trans (fix _ u)
  · intro z
    exact (lt_irrefl _) (in_gap.mp ((s.interval a z).subset mem)).2

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.map_admitted
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.transport
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.raise

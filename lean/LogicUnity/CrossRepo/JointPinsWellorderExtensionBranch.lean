import LogicUnity.CrossRepo.JointPinsWellorderExtensionStable

/-!
# The comparison order is well ordered exactly when there is no infinite branch
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

noncomputable section
universe v w
variable {α : Type v} {L : Type w}
variable {i n k m : ℕ}
variable [LinearOrder α] [LinearOrder L] [WellFoundedLT α] [WellFoundedLT L]
variable (B : PrefixData α L) (T : PrefixTree α L)
variable {y : ℕ → α}

omit [WellFoundedLT L] in
theorem PrefixData.unbounded (h : ∀ i, B.before T (y (i+1)) (y i))
    (r : ∀ i ≥ k, B.tag (y i) = B.tag (y k) ∧
      ∀ l < n + 1, B.entry T (y i) l = B.entry T (y k) l) : n < B.height T (y k) := by
  by_contra! v
  have w (i) (l : k ≤ i) : B.height T (y i) ≤ n := by
    by_contra! e
    have t := (r i l).2 n (Nat.lt_succ_self _)
    simp only [entry,if_pos e,if_neg (not_lt.mpr v)] at t
    exact (WithTop.coe_lt_top _).ne t
  have same (i) (l : k ≤ i) (j) : B.entry T (y i) j = B.entry T (y k) j := by
    rcases le_or_gt n j with u|u
    · simp only [entry,if_neg (not_lt.mpr ((w i l).trans u)),if_neg (not_lt.mpr (v.trans u))]
    exact (r i l).2 j (u.trans (Nat.lt_succ_self n))
  have d (i) (l : k ≤ i) : y (i+1) < y i := by
    rcases (B.compare T _ _).mp (h i) with t|⟨_,⟨a,_,t⟩|⟨_,t⟩⟩
    · exact (t.ne ((r _ (Nat.le.step l)).1.trans (r i l).1.symm)).elim
    · exact (t.ne ((same _ (Nat.le.step l) a).trans (same i l a).symm)).elim
    exact t
  obtain ⟨i,l,e⟩ := prefix_stabilizes y (n:=k) (fun i m => (d i m).le)
  exact (d i l).ne (e _ (Nat.le_succ _))

theorem PrefixData.branch (h : ∀ i, B.before T (y (i+1)) (y i)) :
    ∃ l x, T.Branch l x := by
  choose k r using fun n => B.stable T h (n+1)
  have d (n) : n < B.height T (y (k n)) := B.unbounded T h (r n)
  let x := fun n => B.row n (y (k n))
  refine ⟨B.tag (y (k 0)),x,?_⟩
  intro n
  have tag : B.tag (y (k n)) = B.tag (y (k 0)) :=
    (r n _ (le_max_left (k n) (k 0))).1.symm.trans (r 0 _ (le_max_right ..)).1
  rw [←tag]
  refine T.take (B.valid T _) (d n).le ?_
  intro i l
  have u := ((r i _ (le_max_left (k i) (k n))).2 i (Nat.lt_succ_self i)).symm.trans
    ((r n _ (le_max_right ..)).2 i (l.trans (Nat.lt_succ_self _)))
  simp only [entry,if_pos (d i),if_pos (l.trans (d n)),WithTop.coe_inj] at u
  exact u

theorem PrefixData.wf_iff : WellFounded (B.before T) ↔ ∀ l x, ¬T.Branch l x := by
  refine ⟨fun h _ _ t => B.bad T t h,?_⟩
  intro h
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨_,m⟩
  obtain ⟨l,x,t⟩ := B.branch T m
  exact h l x t

theorem PrefixData.wo_iff : IsWellOrder α (B.before T) ↔ ∀ l x, ¬T.Branch l x := by
  rw [←B.wf_iff T]
  exact ⟨fun h => h.wf,fun h => {wf:=h,trichotomous:=fun _ _ => B.trich T}⟩

#print axioms PrefixData.branch
#print axioms PrefixData.wf_iff
#print axioms PrefixData.wo_iff

end

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

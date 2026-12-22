import LogicUnity.CrossRepo.JointPinsWellorderExtensionPrefix

/-!
# Every descending sequence eventually agrees through any prescribed coordinate
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

noncomputable section
universe v w
variable {α : Type v} {L : Type w}
variable {i n k m : ℕ}
variable [LinearOrder α] [LinearOrder L] [WellFoundedLT α] [WellFoundedLT L]
variable (B : PrefixData α L) (T : PrefixTree α L)
variable {y : ℕ → α}

theorem prefix_stabilizes (f : ℕ → α) (h : ∀ i ≥ n, f (i+1) ≤ f i) :
    ∃ k ≥ n, ∀ i ≥ k, f i = f k := by
  let s := {a | ∃ i ≥ n, f i = a}
  obtain ⟨_,⟨k,l,rfl⟩,u⟩ := wellFounded_lt.has_min s ⟨_,n,le_rfl,rfl⟩
  refine ⟨k,l,fun i p => le_antisymm ?_ (le_of_not_gt (u _ ⟨i,l.trans p,rfl⟩))⟩
  induction i, p using Nat.le_induction with
  | base => exact le_rfl
  | succ i v ih => exact (h i (l.trans v)).trans ih

omit [WellFoundedLT α] [WellFoundedLT L] in
theorem PrefixData.next {a b : α} (h : B.before T a b)
    (t : B.tag a = B.tag b) (u : ∀ i < n, B.entry T a i = B.entry T b i) :
    B.entry T a n ≤ B.entry T b n := by
  rcases (B.compare T _ _).mp h with l|⟨_,⟨i,r,v⟩|⟨v,_⟩⟩
  · exact (l.ne t).elim
  · rcases lt_trichotomy i n with l|rfl|l
    · exact (v.ne (u _ l)).elim
    · exact v.le
    exact (r n l).le
  exact (v n).le

theorem PrefixData.stable (h : ∀ i, B.before T (y (i+1)) (y i)) (n : ℕ) :
    ∃ k, ∀ i ≥ k, B.tag (y i) = B.tag (y k) ∧
      ∀ l < n, B.entry T (y i) l = B.entry T (y k) l := by
  induction n with
  | zero =>
    obtain ⟨k,_,t⟩ := prefix_stabilizes (fun i => B.tag (y i)) (n:=0) (fun i _ => by
      rcases (B.compare T _ _).mp (h i) with u|u
      · exact u.le
      exact u.1.le)
    exact ⟨k,fun i v => ⟨t i v,fun _ e => (Nat.not_lt_zero _ e).elim⟩⟩
  | succ n ih =>
    obtain ⟨k,r⟩ := ih
    have shift (i j : ℕ) (u : k ≤ i) (v : k ≤ j) :
        B.tag (y i) = B.tag (y j) ∧ ∀ l < n, B.entry T (y i) l = B.entry T (y j) l :=
      ⟨(r i u).1.trans (r j v).1.symm,fun l d => ((r i u).2 l d).trans ((r j v).2 l d).symm⟩
    obtain ⟨m,v,t⟩ := prefix_stabilizes (fun i => B.entry T (y i) n) (n:=k) (fun i u =>
      B.next T (h i) (shift _ _ (Nat.le.step u) u).1 (shift _ _ (Nat.le.step u) u).2)
    refine ⟨m,fun i u => ⟨(shift i m (v.trans u) v).1, fun l d => ?_⟩⟩
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|e
    · exact t _ u
    exact (shift i m (v.trans u) v).2 l e

#print axioms prefix_stabilizes
#print axioms PrefixData.next
#print axioms PrefixData.stable

end

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

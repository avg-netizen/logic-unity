import LogicUnity.CrossRepo.JointPinsWellorderEscape

/-!
# Only the empty root needs to be tested

For a fixed bound b, spin the empty root by r(F) until the critical
point passes b. One more right application is then congruent to r(F)
below b. The finite multiplication table recovers every other term in
that root. The bound can be raised during the finite preliminary run.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)

open RealizeAbstractRestriction

omit [LinearOrder X] in
theorem root_lower {b d : α} {x : Finset X × B.A} (l : b ≤ d)
    (e : Acc (RootStep B r d) x) : Acc (RootStep B r b) x := by
  induction e with
  | intro x _ ih =>
    exact .intro _ fun y h => ih y ⟨h.1,h.2.1,h.2.2.1.trans_le l,h.2.2.2⟩

variable (v : Roots B r)
include L v

theorem name_above (s : F ⊆ G) (h : ∃ t, a = term B (r F) t) :
    ∃ t, a = term B (r G) t := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨i,w⟩ := reading_ladder L v F t 0
  obtain ⟨_,u,_,c,_⟩ := Reading.grow L v w G
  rw [support] at c
  change _ = term B (r (G ∪ F)) u at c
  rw [Finset.union_eq_left.mpr s] at c
  exact ⟨_,c⟩

theorem root_agree {x : Finset X × B.A}
    (e : Acc (RootStep B r b) x) (m : ∃ t, x.2 = term B (r x.1) t)
    (h : Agree B b x.2 a) : Acc (RootStep B r b) (x.1,a) := by
  induction e generalizing a with
  | intro x _ ih =>
    constructor
    rintro ⟨G,c⟩ ⟨s,_,l,d⟩
    change x.1 ⊆ G at s
    change B.crit a < b at l
    change c = B.app a (r G) at d
    subst c
    have z : B.crit x.2 < b := (h.crit (.inr l.le)).trans_lt l
    obtain ⟨t,g⟩ := name_above L v s m
    refine ih (G,B.app x.2 (r G)) ⟨s,m,z,rfl⟩ ?_ (h.right _)
    exact ⟨.dot t .gen,by change B.app x.2 _ = _; rw [g];rfl⟩

def Start (B : EmbeddingAlgebra α) (r : Finset X → B.A) :=
  ∀ b, Acc (RootStep B r b) (∅,r ∅)

omit L v [LinearOrder X] in
theorem start_spin (h : Start B r) (cof : ∀ x, ∃ i, x < gamma B (r ∅) i)
    (F : Finset X) {t : LTerm} (e : r ∅ = term B (r F) t) (n : ℕ) (b : α) :
    Acc (RootStep B r b) (F,term B (r F) (spin t n)) := by
  induction n generalizing b with
  | zero =>
    rw [spin,←e]
    exact .intro _ fun y g => (h b).inv
      ⟨Finset.empty_subset _,⟨.gen,rfl⟩,g.2.2.1,g.2.2.2⟩
  | succ n ih =>
    obtain ⟨j,u⟩ := cof (max b (B.crit (term B (r F) (spin t n))))
    exact root_lower ((le_max_left _ _).trans u.le)
      ((ih _).inv ⟨Finset.Subset.refl _,⟨spin t n,rfl⟩,(le_max_right _ _).trans_lt u,rfl⟩)

theorem root_start (h : Start B r) (cof : ∀ x, ∃ i, x < gamma B (r ∅) i)
    (F : Finset X) (b : α) : Acc (RootStep B r b) (F,r F) := by
  obtain ⟨i,u⟩ := cof b
  obtain ⟨t,e⟩ := name_above L v (Finset.empty_subset F) (a:=r ∅) ⟨.gen,rfl⟩
  obtain ⟨_,n,_,_,_,eq⟩ := reading_ladder L v F t i
  let d := 2^n - evalL n t
  have g : b < B.crit (term B (r F) (spin t d)) :=
    u.trans_le (eq.trans_le (first_cross B (r F) n t).1)
  exact root_agree L v (start_spin h cof F e (d+1) b)
    ⟨spin t (d+1),rfl⟩ (RealizeAbstractRestriction.drop g (r F))

theorem start_iff_escape (cof : ∀ x, ∃ i, x < gamma B (r ∅) i) :
    Start B r ↔ Escapes B r := by
  refine ⟨fun h b => ⟨fun ⟨F,a⟩ => ?_⟩,fun h b => (h b).apply _⟩
  by_cases e : ∃ t, a = term B (r F) t
  · obtain ⟨t,rfl⟩ := e
    obtain ⟨i,u⟩ := cof b
    obtain ⟨_,n,_,_,_,eq⟩ := reading_ladder L v F t i
    have loc : ∀ m, Acc (RootStep B r b) (F,term B (r F) (shiftWord m)) := by
      suffices ∀ m d, Acc (RootStep B r d) (F,term B (r F) (shiftWord m)) from
        fun m => this m b
      intro m
      induction m with
      | zero => exact root_start L v h cof F
      | succ m ih =>
        intro d
        obtain ⟨j,w⟩ := cof (max d (B.crit (term B (r F) (shiftWord m))))
        exact root_lower ((le_max_left _ _).trans w.le)
          ((ih _).inv ⟨Finset.Subset.refl _,⟨shiftWord m,rfl⟩,(le_max_right _ _).trans_lt w,rfl⟩)
    exact root_agree L v (loc (evalL n t - 1)) ⟨_,rfl⟩
      (table B (r F) n (u.trans_eq eq) t).symm
  exact .intro _ fun _ g => (e g.2.1).elim

theorem entries_iff_start (cof : ∀ x, ∃ i, x < gamma B (r ∅) i) :
    WellFounded (Less (X:=X) (D:=Dₛ) zₛ) ↔ Start B r :=
  (entries_iff_escape L v cof).trans (start_iff_escape L v cof).symm

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.root_agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.start_iff_escape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.entries_iff_start

import LogicUnity.CrossRepo.JointPinsWellorderObstruction

/-!
# A fresh final coordinate gives strict probe descent

Write J for the empty root. Given a term x in the root over F with
crit x < crit J, append a new *largest* coordinate d. The new root
sends the point at d exactly to crit J. The old arrow x already sends
that point at least as far. Thus the probe strictly drops after right
multiplication by the new root.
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


/-- The first crossing of the cut can be chosen on the critical
orbit of the arrow itself. -/
theorem orbit_cross (x : B.A) {k : α} (h : B.crit x < k)
    (m : ℕ) (u : k ≤ kappa B x m) :
    ∃ i, kappa B x i < k ∧ k ≤ B.act x (kappa B x i) := by
  induction m with
  | zero => exact (h.not_ge u).elim
  | succ m ih =>
    rcases lt_or_ge (kappa B x m) k with l|l
    · exact ⟨m,l,u⟩
    exact ih l

/-- A crossing from the range of the new omission starts strictly
below its critical point. -/
theorem cross_below {J x : B.A} (h : B.crit (B.app J x) < B.act J (B.crit J))
    (m : ℕ) (u : B.act J (B.crit J) ≤ kappa B (B.app J x) m) :
    B.act J (B.crit J) ≤ B.act (B.app J x) (B.crit J) := by
  obtain ⟨i,l,v⟩ := orbit_cross _ h m u
  rw [kappa_app,(B.act_strictMono J).lt_iff_lt] at l
  rw [kappa_app,B.crit_fix _ _ l] at v
  exact v.trans ((B.act_strictMono _).monotone l.le)

theorem max_pos {d : X} (w : ∀ x ∈ F, x < d) : pos F d = F.card := by
  rw [pos,Finset.filter_true_of_mem w]

theorem max_fresh {d : X} (w : ∀ x ∈ F, x < d) : d ∉ F :=
  fun z => (lt_irrefl _) (w d z)

variable (v : Roots B r)
include v

theorem Roots.ceiling (F : Finset X) :
    B.crit (r ∅) = kappa B (r F) F.card := by
  have u := v.orbit 0 F
  rw [Nat.add_zero] at u
  exact (congrArg B.crit u).trans (crit_uWord _ _ _)

theorem Roots.next_point {d : X} (w : ∀ x ∈ F, x < d) :
    let g := r (insert d F)
    kappa B g F.card < B.crit (r ∅) ∧ B.act g (kappa B g F.card) = B.crit (r ∅) := by
  intro g
  have e := v.ceiling (insert d F)
  rw [Finset.card_insert_of_notMem (max_fresh w)] at e
  exact ⟨(kappa_lt_succ B g F.card).trans_eq e.symm,e.symm⟩

theorem Roots.fresh_cross {d : X} (w : ∀ x ∈ F, x < d) (t : LTerm)
    (u : B.crit (term B (r F) t) < B.crit (r ∅)) :
    B.crit (r ∅) ≤ B.act (term B (r F) t) (kappa B (r (insert d F)) F.card) := by
  let g := r (insert d F)
  let δ := uWord B g F.card
  have e : r F = B.app δ g := by rw [v F d (max_fresh w),max_pos w]
  have m : B.crit (r ∅) = B.act δ (B.crit δ) := by
    rw [v.ceiling F,e,kappa_app,crit_uWord]
  have n : B.crit (r ∅) ≤ kappa B (term B (r F) t) F.card :=
    (v.ceiling F).trans_le (kappa_term _ _ _ _)
  rw [e,term_left,m] at u n
  rw [e,term_left,m,← crit_uWord]
  exact cross_below u _ n

theorem Roots.fresh_drop {d : X} (w : ∀ x ∈ F, x < d) (x : B.A)
    (e : ∃ t, x = term B (r F) t) (u : B.crit x < B.crit (r ∅)) :
    probe B (r ∅) (B.app x (r (insert d F))) < probe B (r ∅) x := by
  obtain ⟨t,rfl⟩ := e
  obtain ⟨l,h⟩ := v.next_point w
  exact probe_down l h.le (v.fresh_cross w t u)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.cross_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.fresh_cross
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.fresh_drop

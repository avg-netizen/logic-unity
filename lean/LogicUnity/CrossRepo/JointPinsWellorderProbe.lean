import LogicUnity.CrossRepo.JointPinsWellorderSteel

/-!
# A numerical inequality sufficient to lift critical well-foundedness

Use the value of (J · x) at the critical point of J, where J is a
fixed self-iterate of the empty root. At a finite support F it is
still a self-iterate, with index shifted up by |F|. Thus the numerical
inequality only concerns right multiplication by the generator in
one algebra on the natural numbers. The inequality is a hypothesis.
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


/-- Evaluate the lifted arrow at the critical point of the lifting map. -/
def probe (B : EmbeddingAlgebra α) (J x : B.A) : α :=
  B.act (B.app J x) (B.crit J)

noncomputable def probeNumber (i : ℕ) (t : LTerm) :=
  action L (.dot (uL i) t) (sig L (uL i))

theorem probe_value (z : B.A) (i : ℕ) (t : LTerm) :
    probe B (uWord B z i) (term B z t) = gamma B z (probeNumber L i t) := by
  rw [probe,← u_eval,identifies B z L,probeNumber,← acts]
  rfl

def ProbeAt (i : ℕ) :=
  ∀ t, sig L t < sig L (uL i) →
    probeNumber L i (.dot t .gen) < probeNumber L i t

def ProbeTail := ∃ j, ∀ i ≥ j, ProbeAt L i

theorem probe_step {i : ℕ} (h : ProbeAt L i) (z : B.A) (t : LTerm)
    (b : B.crit (term B z t) < B.crit (uWord B z i)) :
    probe B (uWord B z i) (B.app (term B z t) z) <
      probe B (uWord B z i) (term B z t) := by
  rw [← u_eval,identifies B z L,identifies B z L,(strict B z).lt_iff_lt] at b
  change probe B (uWord B z i) (term B z (.dot t .gen)) < _
  rw [probe_value L,probe_value L]
  exact strict B z (h t b)

include L in
theorem orbit_above (z : B.A) (cof : ∀ x, ∃ n, x < gamma B z n) (b : α) (j : ℕ) :
    ∃ i ≥ j, b < B.crit (uWord B z i) := by
  obtain ⟨n,u⟩ := cof b
  refine ⟨max j n,le_max_left ..,?_⟩
  rw [crit_uWord,address L]
  have inc : StrictMono (fun i => sig L (uL i)) := by
    intro a d s
    have f := kappa_strictMono B z s
    rwa [address L,address L,(strict B z).lt_iff_lt] at f
  exact u.trans_le ((strict B z).monotone ((le_max_right _ _).trans inc.le_apply))

variable (v : Roots B r)
include v

theorem Roots.orbit (j : ℕ) (F : Finset X) :
    uWord B (r ∅) j = uWord B (r F) (F.card+j) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert x F s ih =>
    rw [ih,v F x s,←u_eval,term_left,u_eval,Products.Abstract.jj _
      ((limit_pos F x).trans (Nat.le_add_right _ _)),Finset.card_insert_of_notMem s,
      Nat.add_right_comm F.card 1 j]

theorem probe_escape (h : ProbeTail L) (cof : ∀ x, ∃ n, x < gamma B (r ∅) n) :
    Escapes B r := by
  obtain ⟨j,e⟩ := h
  intro b
  obtain ⟨i,d,k⟩ := orbit_above L (r ∅) cof b j
  let rank (x : Finset X × B.A) := probe B (uWord B (r ∅) i) x.2
  apply (InvImage.wf rank wellFounded_lt).mono
  rintro x y ⟨s,m,u,g⟩
  obtain ⟨t,f⟩ := name_above L v s m
  have a := u.trans k
  change rank x < rank y
  dsimp only [rank]
  rw [g,f,v.orbit i x.1]
  rw [f,v.orbit i x.1] at a
  exact probe_step L (e _ (d.trans (Nat.le_add_left _ _))) _ _ a

theorem entries_of_probe (h : ProbeTail L) (cof : ∀ x, ∃ n, x < gamma B (r ∅) n) :
    WellFounded (Less (X:=X) (D:=Dₛ) zₛ) :=
  entries_from_escape L v (probe_escape L v h cof)

omit v in
theorem tables_of_probe (h : ProbeTail L) (c : Critical) : Tables := by
  refine ⟨L,fun X _ _ _ => ?_⟩
  obtain ⟨_,_,_,_,_,w,u⟩ := critical_iff.mp c X
  exact entries_of_probe L w h u

omit v in
theorem probe_lift (h : ProbeTail L) (X : Type) [LinearOrder X] :
    WellFounded (Less (X:=X) (D:=initial L) (root L)) →
      WellFounded (Less (X:=X) (D:=Dₛ) zₛ) := by
  intro c
  obtain ⟨_,_,_,_,_,w,u⟩ := of_wellFounded _ c
  exact entries_of_probe L w h u

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_escape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tables_of_probe
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_lift

import LogicUnity.CrossRepo.RealizeIntervalRepresentation

/-!
# The exact recurrence test on a labelled omega order

Eventually, every position must have a later occurrence of its own
label. There is no bound on the number of distinct labels.
-/

namespace LogicUnity.CrossRepo.RealizeIntervals

open LogicUnity.TrackA AppRibbonCopy LaverFBridge RealizeAbstractTables
open RealizeLaverLists SubtleOmega MixedIter FactLogic LaverDoughertyJech

universe u v w
variable {I : Type v} [LinearOrder I] {m n : ℕ} {x y : I} {a b : ℕ → ℕ}

variable {L : Type*} (S : ℕ → L)

def RecursAt (p : ℕ) := ∀ i ≥ p, ∃ j > i, S j = S i

def Recurs := ∃ p, RecursAt S p

variable {S} {p : ℕ}

theorem later (r : RecursAt S p) {i : ℕ} (h : p ≤ i) (k : ℕ) :
    ∃ j > k, S j = S i := by
  induction k with
  | zero =>
    obtain ⟨j,l,e⟩ := r i h
    exact ⟨j,by omega,e⟩
  | succ k ih =>
    obtain ⟨j,l,e⟩ := ih
    by_cases c : i ≤ j
    · obtain ⟨d,u,t⟩ := r j (h.trans c)
      exact ⟨d,by omega,t.trans e⟩
    exact ⟨i,by omega,rfl⟩

theorem from_step (m : StrictMono a) (u : p < a p) (e : ∀ i, S (a i) = S i) : RecursAt S p := by
  intro i l
  have h : i < a i := by
    induction i,l using Nat.le_induction with
    | base => exact u
    | succ i _ ih => exact (Nat.succ_le_of_lt ih).trans_lt (m (Nat.lt_succ_self i))
  exact ⟨_,h,e i⟩

theorem from_recurrence (r : RecursAt S p) :
    ∃ o : Orbit ℕ, o.first = p ∧ (∀ i, S (o.step i) = S i) ∧
      (∀ i < p, o.step i = i) := by
  have find (i k : ℕ) : ∃ t, S t = S i ∧ (i < p → t = i) ∧ (p ≤ i → max i k < t) := by
    by_cases c : i < p
    · exact ⟨i,rfl,fun _ => rfl,by omega⟩
    obtain ⟨t,l,e⟩ := later r (le_of_not_gt c) (max i k)
    exact ⟨t,e,fun b => (c b).elim,fun _ => l⟩
  choose pick w using find
  let f := fun i : ℕ => Nat.rec (motive:=fun _ => ℕ) (pick 0 0) (fun k t => pick (k+1) t) i
  have spec (i) : S (f i) = S i ∧ (i < p → f i = i) ∧ (p ≤ i → i < f i) := by
    cases i with
    | zero => exact ⟨(w _ _).1,(w _ _).2.1,fun b => (le_max_left _ _).trans_lt ((w _ _).2.2 b)⟩
    | succ i =>
      have d := w (i+1) (f i)
      exact ⟨d.1,d.2.1,fun b => (le_max_left _ _).trans_lt (d.2.2 b)⟩
  have m : StrictMono f := strictMono_nat_of_lt_succ fun i => by
    by_cases b : i+1 < p
    · rw [(spec _).2.1 b,(spec i).2.1 (by omega)]
      omega
    exact (le_max_right _ _).trans_lt ((w (i+1) (f i)).2.2 (by omega))
  exact ⟨⟨f,p,m,(spec p).2.2 le_rfl⟩,rfl,fun i => (spec i).1,fun i => (spec i).2.1⟩

theorem recurring_iff :
    RecursAt S p ↔ ∃ o : Orbit ℕ, o.first = p ∧ (∀ i, S (o.step i) = S i) := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨o,e,t,_⟩ := from_recurrence h
    exact ⟨o,e,t⟩
  rintro ⟨o,rfl,c⟩
  exact from_step o.mono o.up c

theorem finite_exceptions :
    Recurs S ↔ {i | ∀ j > i, S j ≠ S i}.Finite := by
  constructor
  · rintro ⟨p,t⟩
    refine (Set.finite_Iio p).subset fun i h => ?_
    by_contra g
    obtain ⟨j,l,e⟩ := t i (le_of_not_gt g)
    exact h j l e
  intro b
  obtain ⟨n,u⟩ := b.bddAbove
  refine ⟨n+1,fun i h => ?_⟩
  by_contra! z
  exact (Nat.not_succ_le_self n) (h.trans (u z))

variable {Ω : Type u} [LinearOrder Ω] {T : ℕ → NormalMeasure Ω}

theorem supply_iff : RecursAt T p ↔ ∃ o : Orbit ℕ, o.first = p ∧ Supply T o := by
  rw [recurring_iff]
  constructor
  · rintro ⟨o,rfl,a⟩
    exact ⟨o,rfl,a,fun i => ⟨i+1,(Nat.lt_succ_self _).trans_le o.increasing.le_apply⟩⟩
  rintro ⟨o,rfl,z⟩
  exact ⟨o,rfl,z.same⟩

end LogicUnity.CrossRepo.RealizeIntervals

#print axioms LogicUnity.CrossRepo.RealizeIntervals.later
#print axioms LogicUnity.CrossRepo.RealizeIntervals.from_step
#print axioms LogicUnity.CrossRepo.RealizeIntervals.from_recurrence
#print axioms LogicUnity.CrossRepo.RealizeIntervals.recurring_iff
#print axioms LogicUnity.CrossRepo.RealizeIntervals.finite_exceptions
#print axioms LogicUnity.CrossRepo.RealizeIntervals.supply_iff

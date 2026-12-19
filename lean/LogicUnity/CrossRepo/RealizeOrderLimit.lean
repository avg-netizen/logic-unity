import LogicUnity.CrossRepo.RealizeCountableLimit

/-!
# Ordered colimits and a finite comparison rule

For two names it suffices to transport to the later stage. Germs supply
the ambient equality relation, the increasing bonds give totality, and
descent can always be represented at nondecreasing stages.
-/

namespace LogicUnity.CrossRepo.RealizeOrderLimit

open Filter RealizeLaverLimit
universe u v
variable {X : Type u} [LinearOrder X] (d : ℕ → X ↪o X)

def advance (i : ℕ) (x : X) : ℕ → X
  | 0 => x
  | n+1 => if i ≤ n then d n (advance i x n) else x

theorem advance_before (i : ℕ) (x : X) {j : ℕ} (h : j ≤ i) : advance d i x j = x := by
  cases j with
  | zero => rfl
  | succ j => rw [advance,if_neg (by omega)]

theorem advance_step (i : ℕ) (x : X) {j : ℕ} (h : i ≤ j) :
    advance d i x (j+1) = d j (advance d i x j) := by rw [advance,if_pos h]

theorem advance_strict (i j : ℕ) : StrictMono (fun x => advance d i x j) := by
  induction j with
  | zero => exact strictMono_id
  | succ j ih =>
    by_cases h : i ≤ j
    · intro x y l
      dsimp only
      rw [advance_step d i _ h,advance_step d i _ h]
      exact (d j).strictMono (ih l)
    · intro x y l
      dsimp only
      rw [advance_before d i _ (j := j+1) (by omega),advance_before d i _ (j := j+1) (by omega)]
      exact l

theorem advance_join (x : X) {i j n : ℕ} (a : i ≤ j) (b : j ≤ n) :
    advance d j (advance d i x j) n = advance d i x n := by
  induction n,b using Nat.le_induction with
  | base => exact advance_before _ _ _ le_rfl
  | succ n l ih => rw [advance_step d j _ l,advance_step d i _ (a.trans l),ih]

def Limit := {p : Germ (atTop : Filter ℕ) X // ∃ i x, (advance d i x : Germ atTop X) = p}

instance : PartialOrder (Limit d) :=
  inferInstanceAs (PartialOrder {p : Germ (atTop : Filter ℕ) X //
    ∃ i x, (advance d i x : Germ atTop X) = p})

def leg (i : ℕ) (x : X) : Limit d := ⟨_,i,x,rfl⟩

theorem full (p : Limit d) : ∃ i x, leg d i x = p := by
  obtain ⟨i,x,h⟩ := p.2
  exact ⟨i,x,Subtype.ext h⟩

theorem transport {i j : ℕ} (h : i ≤ j) (x : X) :
    leg d j (advance d i x j) = leg d i x :=
  Subtype.ext (Germ.coe_eq.mpr ((eventually_ge_atTop j).mono fun _ l => advance_join d x h l))

theorem compatible : Compatible (fun i => d i) (leg d) := by
  intro i x
  have e := transport d (Nat.le_succ i) x
  rwa [advance_step _ _ _ le_rfl,advance_before _ _ _ le_rfl] at e

theorem leg_le (i : ℕ) (x y : X) : leg d i x ≤ leg d i y ↔ x ≤ y := by
  change (advance d i x : Germ (atTop : Filter ℕ) X) ≤ (advance d i y : Germ (atTop : Filter ℕ) X) ↔ x ≤ y
  rw [Germ.coe_le]
  exact ⟨fun h => let ⟨j,l⟩ := h.exists; (advance_strict d i j).le_iff_le.mp l,
    fun l => Eventually.of_forall fun j => (advance_strict d i j).monotone l⟩

noncomputable instance : LinearOrder (Limit d) where
  le_total p q := by
    obtain ⟨i,x,rfl⟩ := full d p
    obtain ⟨j,y,rfl⟩ := full d q
    rw [←transport d (le_max_left i j) x,←transport d (le_max_right i j) y,leg_le,leg_le]
    exact le_total _ _
  toDecidableLE := Classical.decRel _

theorem leg_mono (i : ℕ) : StrictMono (leg d i) := by
  intro x y l
  exact lt_of_not_ge fun h => l.not_ge ((leg_le _ _ _ _).mp h)

theorem compare_lt (i j : ℕ) (x y : X) :
    leg d i x < leg d j y ↔ advance d i x (max i j) < advance d j y (max i j) := by
  rw [←transport d (le_max_left i j) x,←transport d (le_max_right i j) y,
    (leg_mono d _).lt_iff_lt]

theorem compare_eq (i j : ℕ) (x y : X) :
    leg d i x = leg d j y ↔ advance d i x (max i j) = advance d j y (max i j) := by
  rw [←transport d (le_max_left i j) x,←transport d (le_max_right i j) y,
    (leg_mono d _).injective.eq_iff]

theorem order_colimit {Y : Type v} [LinearOrder Y] (g : ℕ → X → Y)
    (h : Compatible (fun i => d i) g) (m : ∀ i, StrictMono (g i)) :
    ∃! G : Limit d → Y, StrictMono G ∧ ∀ i x, G (leg d i x) = g i x := by
  obtain ⟨G,e,u⟩ := (compatible d).colimit (fun i => (leg_mono d i).injective) (full d) g h
  exact ⟨G,⟨(compatible d).strict (leg_mono d) (full d) h m e,e⟩,fun F t => u F t.2⟩

def Down (q p : ℕ × X) := p.1 ≤ q.1 ∧ q.2 < advance d p.1 p.2 q.1

theorem down_iff (q p : ℕ × X) :
    Down d q p ↔ p.1 ≤ q.1 ∧ leg d q.1 q.2 < leg d p.1 p.2 := by
  unfold Down
  refine and_congr_right fun h => ?_
  rw [←transport d h p.2,(leg_mono d _).lt_iff_lt]

theorem wf_iff : WellFoundedLT (Limit d) ↔ WellFounded (Down d) := by
  constructor
  · intro h
    exact Subrelation.wf (fun {q p} l => ((down_iff d q p).mp l).2)
      (InvImage.wf (fun p : ℕ × X => leg d p.1 p.2) wellFounded_lt)
  · intro h
    have a (p : ℕ × X) : Acc (· < ·) (leg d p.1 p.2) := by
      induction p using h.induction with
      | h p ih =>
        constructor
        intro y l
        obtain ⟨i,x,rfl⟩ := full d y
        have b := transport d (le_max_left i p.1) x
        rw [← b] at l ⊢
        exact ih (max i p.1,advance d i x (max i p.1)) ((down_iff d _ _).mpr ⟨le_max_right _ _,l⟩)
    refine ⟨⟨fun y => ?_⟩⟩
    obtain ⟨i,x,rfl⟩ := full d y
    exact a (i,x)

end LogicUnity.CrossRepo.RealizeOrderLimit

#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.compare_lt
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.compare_eq
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.order_colimit
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.wf_iff

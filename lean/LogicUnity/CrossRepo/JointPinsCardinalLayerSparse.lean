import LogicUnity.CrossRepo.JointPinsCardinalLayerFilter

/-!
# A criterion for equality with the order threshold

The pseudointersection may be any unbounded set, even a null set.
Conversely, a smaller obstruction supplies a family of allowed
sets of at most that size with no unbounded pseudointersection.
One signed probe must also have measure-one branches realizing
every pattern on a measure-one set with more than κ witnesses.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

local notation "D" => Set.Iio (s 1)
variable {n : ℕ} {A : Set (Test Ω)}

def entries (A : Set (Test Ω)) := Set.range (fun t : A × Ω => t.1.val t.2)

theorem solve_pseudo (b : #A < Order.cof D) (h : HasPseudo (entries A)) (n : ℕ) :
    Solves M n A := by
  suffices Solves M 0 A by
    induction n with
    | zero => exact this
    | succ _ ih => exact next ih
  obtain ⟨H,u,w⟩ := h
  choose d v using fun i : A => fun a : Ω => w _ (Set.mem_range_self (f:=fun t : A × Ω =>
    t.1.val t.2) (i,a))
  obtain ⟨g,q⟩ := unary_bound b d
  choose f m t using fun a => u (max a (g a))
  refine ⟨f,Filter.mem_of_superset Filter.univ_mem
    (fun a _ => lt_of_le_of_lt (le_max_left _ _) (t a)),fun T z => ?_⟩
  let i : A := ⟨T,z⟩
  exact Filter.mem_of_superset (unary_lt.mp (q i)) fun a p =>
    v i a _ (m a) (lt_trans p (lt_of_le_of_lt (le_max_right _ _) (t a)))

theorem early (h : number M n < Order.cof D) :
    ∃ B ⊆ Allowed M, #B ≤ number M n ∧ ¬ HasPseudo B := by
  obtain ⟨A,e,t,r⟩ := (matrix_first M n).1
  refine ⟨entries A,?_,?_,fun p => r (solve_pseudo (e.trans_lt h) p n)⟩
  · rintro _ ⟨i,rfl⟩
    exact t _ i.1.property i.2
  refine mk_range_le.trans ?_
  simp only [mk_prod,lift_id]
  exact mul_le_of_le (large M n).le e.le
    ((selector_bounds M).1.le.trans ((gap_bounds M n).1.trans (bounds M n).1))

theorem sparse (h : HasPseudo (Allowed M)) (n : ℕ) : number M n = Order.cof D := by
  refine le_antisymm (bounds M n).2 (le_of_not_gt fun v => ?_)
  obtain ⟨B,t,_,r⟩ := early v
  obtain ⟨H,w,u⟩ := h
  exact r ⟨H,w,fun S m => u S (t m)⟩

theorem small_allowed (h : #(Allowed M) < pseudoNumber Ω) (n : ℕ) :
    number M n = Order.cof D := by
  apply sparse
  by_contra v
  exact h.not_ge ((pseudo_exact (M:=M)).2 ⟨Allowed M,rfl,
    strong_of_large (M:=M) (fun _ m => m.1),v⟩)

def classOf (B : Set (Set Ω)) (P : Probe) (e : Bool) :=
  {T ∈ B | Branch P (e = true) T}

theorem early_many (h : number M n < Order.cof D) :
    ∃ B ⊆ Allowed M, #B ≤ number M n ∧ ¬ HasPseudo B ∧
      ∃ P e, ∃ H ∈ M.U, Many (#Ω) (classOf B P e) H := by
  classical
  obtain ⟨B,t,b,v⟩ := early h
  refine ⟨B,t,b,v,?_⟩
  by_contra w
  let F (p : Probe × Bool) := classOf B p.1 p.2
  obtain ⟨H,l,r⟩ := tame_countable (M:=M) F (fun p q => w ⟨p.1,p.2,q⟩)
  refine v ⟨H,fun a => M.above l a,fun T m => ?_⟩
  obtain ⟨j,P,p,u⟩ := t m
  have z : T ∈ F (P,decide p) := ⟨m,by simpa using u⟩
  obtain ⟨a,q⟩ := r _ T z
  exact ⟨a,fun z y g => (q z y g).mpr j⟩

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.solve_pseudo
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.early
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.sparse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.small_allowed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.early_many

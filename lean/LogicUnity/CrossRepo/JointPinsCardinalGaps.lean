import LogicUnity.CrossRepo.JointPinsCardinalCoverage

/-!
# Simultaneous tests of the unary predicates inside a seed gap

The obstruction at level n is a family of large subsets of the base
whose lifted predicates have no common witness strictly between seeds
n and n+1. Every such characteristic is bounded by the cofinality of
the first gap. At level zero it is exactly the unary selector size.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
local notation "D" => Set.Iio (s 1)

variable {A : Set (Set Ω)} {n : ℕ}

theorem lift_ae {T : Set Ω} {x : I} :
    MemLift M T x ↔ AE M {w | val x w ∈ T} := by
  have e : MemLift M T x ↔ prodMem M (rep x).arity {a | (rep x).fn a ∈ T} :=
    (congrArg (MemLift M T) (rep_spec x)).symm.to_iff
  rw [e]
  constructor
  · intro h
    refine ⟨_,prodMem_mono M ?_ h⟩
    intro a m w t
    change (rep x).fn (fun i => w i) ∈ T
    rw [funext t]
    exact m
  intro h
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have u : Supp (rep x).arity {w | val x w ∈ T} := by
    intro t w v k
    change val x w ∈ T
    rw [←val_congr x v]
    exact k
  refine prodMem_mono M ?_ (h.at u d)
  intro a v
  change (rep x).fn (fun i => pad d a i) ∈ T at v
  rw [funext (pad_agree d a)] at v
  exact v

theorem unary_value (M : NormalMeasure Ω) (n : ℕ) (f : Ω → Ω) :
    AE M {w | val (unaryAt M n f) w = f (w n)} :=
  val_cls (M:=M) (fun a : Fin (n+1) → Ω => f (a (Fin.last n)))

def Hits (M : NormalMeasure Ω) (n : ℕ) (A : Set (Set Ω)) : Prop :=
  ∃ y : IterUlt M, seed n < y ∧ y < seed (n+1) ∧ ∀ T ∈ A, MemLift M T y

def misses (M : NormalMeasure Ω) (n : ℕ) : Set Cardinal.{u} :=
  {c | ∃ A : Set (Set Ω), #A = c ∧ (∀ T ∈ A, T ∈ M.U) ∧ ¬ Hits M n A}

noncomputable def gapSize (M : NormalMeasure Ω) (n : ℕ) := sInf (misses M n)

theorem hits_zero : Hits M 0 A ↔ ∃ f, Selects M A f := by
  constructor
  · rintro ⟨y,h,l,u⟩
    obtain ⟨f,rfl⟩ := below_unary l
    exact ⟨f,(unary_lt (M:=M) (f:=id) (g:=f)).mp h,fun T w => u T w⟩
  rintro ⟨f,h,u⟩
  exact ⟨unaryAt M 0 f,(unary_lt (M:=M) (f:=id) (g:=f)).mpr h,
    unaryAt_lt_nextSeed _ _ _,fun T w => u T w⟩

theorem gap_zero (M : NormalMeasure Ω) : gapSize M 0 = selectorSize M := by
  have t : misses M 0 = obstruction M := by
    ext c
    simp only [misses,obstruction,Set.mem_setOf_eq,hits_zero]
  rw [gapSize,t,selectorSize]

theorem Hits.next (w : Hits M n A) : Hits M (n+1) A := by
  obtain ⟨y,h,l,u⟩ := w
  refine ⟨up M y,?_,?_,fun T t => (shift_memLift_iff _ _ succ_strict _ _).mpr (u T t)⟩
  · exact lt_of_eq_of_lt (shift_seed M _ succ_strict n).symm (up_strict h)
  exact lt_of_lt_of_eq (up_strict l) (shift_seed M _ succ_strict (n+1))

theorem Hits.mono {m : ℕ} (q : n ≤ m) (w : Hits M n A) : Hits M m A := by
  induction q with
  | refl => exact w
  | step _ ih => exact ih.next

variable (M)

theorem gap_upper_witness (n : ℕ) : ∃ c ∈ misses M n, c ≤ Order.cof D := by
  obtain ⟨A,h,l⟩ := Order.exists_cof_eq D
  choose g hg using fun x : A => unaryAt_cofinal_below_nextSeed M 0 x.val.property
  let T (x : A) := {b : Ω | ∀ a < b, g x a < b}
  have u (x : A) : T x ∈ M.U := M.diag (fun a => Set.Ioi (g x a)) (fun _ => M.tail _)
  refine ⟨#(Set.range T),⟨Set.range T,rfl,?_,?_⟩,mk_range_le.trans_eq l⟩
  · rintro _ ⟨x,rfl⟩
    exact u x
  rintro ⟨y,b,v,r⟩
  obtain ⟨f,q,_⟩ := unaryAt_cofinal_below_nextSeed M n v
  obtain ⟨x,t,p⟩ := h ⟨unaryAt M 0 f,unaryAt_lt_nextSeed M 0 f⟩
  let z : A := ⟨x,t⟩
  have k : unaryAt M n f < unaryAt M n (g z) := by
    let d (i : ℕ) := n+i
    have inc : StrictMono d := fun _ _ u => Nat.add_lt_add_left u _
    have l := shift_strictMono M _ inc (lt_of_le_of_lt
      (show unaryAt M 0 f ≤ x.val from p) (hg z).1)
    rw [shift_unaryAt,shift_unaryAt] at l
    exact l
  have w : unaryAt M n (g z) < y := by
    apply (lt_iff_ae _ _).mpr
    refine (((unary_value M n (g z)).inter (val_seed n)).inter
      (((lt_iff_ae _ _).mp b).inter (lift_ae.mp (r _ (Set.mem_range_self z))))).mono ?_
    rintro t ⟨⟨e,d⟩,a,v⟩
    exact lt_of_eq_of_lt e (v _ (lt_of_eq_of_lt (Eq.symm d) a))
  exact q.asymm (k.trans w)

theorem gap_least (n : ℕ) : IsLeast (misses M n) (gapSize M n) := by
  obtain ⟨c,w,_⟩ := gap_upper_witness M n
  exact ⟨csInf_mem ⟨c,w⟩,fun _ t => csInf_le' t⟩

theorem gap_mono : Monotone (gapSize M) := by
  intro i j l
  obtain ⟨A,e,h,u⟩ := (gap_least M j).1
  exact (gap_least M i).2 ⟨A,e,h,fun w => u (w.mono l)⟩

theorem gap_bounds (n : ℕ) : selectorSize M ≤ gapSize M n ∧ gapSize M n ≤ Order.cof D := by
  obtain ⟨c,w,m⟩ := gap_upper_witness M n
  exact ⟨(gap_zero M).symm.trans_le (gap_mono M (Nat.zero_le n)),((gap_least M n).2 w).trans m⟩

theorem hits_small (b : #A < gapSize M n) (u : ∀ T ∈ A, T ∈ M.U) : Hits M n A := by
  by_contra h
  exact b.not_ge ((gap_least M n).2 ⟨A,rfl,u,h⟩)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.lift_ae
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.hits_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.gap_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.gap_least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.gap_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.gap_bounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.hits_small

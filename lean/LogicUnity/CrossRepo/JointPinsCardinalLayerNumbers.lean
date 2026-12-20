import LogicUnity.CrossRepo.JointPinsCardinalLayerBridge

/-!
# The obstruction cardinal for native varying tests

These numbers are nondecreasing. At each level a cofinal family
of order tests bounds the number from above, and the unrestricted
gap number bounds it from below.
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

def bad (M : NormalMeasure Ω) (n : ℕ) : Set Cardinal.{u} :=
  {c | ∃ A : Set (Test Ω), #A = c ∧ (∀ T ∈ A, Native M T) ∧ ¬ Solves M n A}

noncomputable def number (M : NormalMeasure Ω) (n : ℕ) := sInf (bad M n)

variable (M)

theorem upper (n : ℕ) : ∃ c ∈ bad M n, c ≤ Order.cof D := by
  obtain ⟨A,u,e⟩ := Order.exists_cof_eq D
  let P : Probe := .inl (.lt 0 1,[1])
  let T (x : A) := request P (fun _ => x.val.val) (fun _ => x.val.val)
  refine ⟨#(Set.range T),⟨Set.range T,rfl,?_,?_⟩,mk_range_le.trans_eq e⟩
  · rintro _ ⟨x,rfl⟩
    exact profile_native _ _ _
  intro w
  obtain ⟨z,_,l,r⟩ := solves.mp w
  obtain ⟨f,v,_⟩ := unaryAt_cofinal_below_nextSeed M n l
  obtain ⟨p,h,k⟩ := u ⟨unaryAt M 0 f,unaryAt_lt_nextSeed M 0 f⟩
  let x : A := ⟨p,h⟩
  have t : kShift M p.val < s 1 ↔ Direct.advance M n p.val < z :=
    (target P _ (fun _ => x.val.val) (fun _ => x.val.val) l).mpr (r _ (Set.mem_range_self x))
  have d := t.mp (lt_of_eq_of_lt ((skip_mover M).fix _ p.property) p.property)
  have q := (shift_strictMono M _ (Direct.right n)).monotone
    (show unaryAt M 0 f ≤ p.val from k)
  rw [shift_unaryAt,Nat.zero_add] at q
  exact v.asymm (q.trans_lt d)

theorem least (n : ℕ) : IsLeast (bad M n) (number M n) := by
  obtain ⟨c,h,_⟩ := upper M n
  exact ⟨csInf_mem ⟨c,h⟩,fun _ t => csInf_le' t⟩

theorem bounds (n : ℕ) :
    gapSize M n ≤ number M n ∧ number M n ≤ Order.cof D := by
  haveI := infinite_base M
  obtain ⟨c,h,b⟩ := upper M n
  refine ⟨le_of_not_gt fun v => ?_,((least M n).2 h).trans b⟩
  obtain ⟨A,r,u,t⟩ := (least M n).1
  have w := (aleph0_le_mk Ω).trans_lt ((selector_bounds M).1.trans_le (gap_bounds M n).1)
  have e := max_lt w (r.trans_lt v)
  obtain ⟨X,l,_,_,p⟩ := build (le_max_left _ _) (le_max_right ℵ₀ _) u
  obtain ⟨C⟩ := Direct.coding (M:=M)
  obtain ⟨f,d,g,_⟩ := Direct.expanded C.one
    ((board_small (le_max_left _ _) l).trans_lt e) (Direct.small_one M n)
  exact t (p n ⟨f,d,g⟩)

theorem large (n : ℕ) : ℵ₀ < number M n := by
  haveI := infinite_base M
  exact (aleph0_le_mk Ω).trans_lt (((selector_bounds M).1.trans_le
    (gap_bounds M n).1).trans_le (bounds M n).1)

variable {M}
theorem small (b : #A < number M n) (v : ∀ T ∈ A, Native M T) : Solves M n A := by
  by_contra r
  exact b.not_ge ((least M n).2 ⟨A,rfl,v,r⟩)

variable (M)
theorem mono : Monotone (number M) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  obtain ⟨A,e,h,t⟩ := (least M (n+1)).1
  exact (least M n).2 ⟨A,e,h,fun w => t (next w)⟩

theorem strict_of_cof (n : ℕ)
    (h : (number M n).ord.cof = #Ω) : number M n < number M (n+1) := by
  refine lt_of_le_of_ne (mono M (Nat.le_succ n)) fun e => ?_
  obtain ⟨A,d,u,t⟩ := (least M (n+1)).1
  have m := d.trans e.symm
  obtain ⟨B,w,v⟩ := union_cardinal (M:=M) (F:=A) (by rw [m,h])
  exact t ⟨B,fun a => small ((w a).2.trans_eq m) (fun T l => u _ ((w a).1 l)),v⟩

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.bounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.strict_of_cof

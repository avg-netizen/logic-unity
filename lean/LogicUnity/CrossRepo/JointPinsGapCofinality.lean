import LogicUnity.CrossRepo.JointPinsGapExact

/-!
# Size of an obstruction at the first omitted seed

The cofinality below seed one is the least cardinality of a failing
order test for sets contained in the range together with that seed.
It also bounds the least size of an arbitrary failing signed test.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "k" => kShift M
local notation "j" => up M
local notation "D" => Set.Iio (s 1)

variable {F : Set (IterUlt M)}

theorem no_room_iff : ¬ RoomBelow F ↔ IsCofinal ((Subtype.val : D → I) ⁻¹' F) := by
  constructor
  · intro n a
    by_contra w
    apply n
    refine ⟨a.val,a.property,fun x hx l => lt_of_not_ge (fun e => ?_)⟩
    exact w ⟨⟨x,l⟩,hx,e⟩
  · rintro b ⟨p,h,m⟩
    obtain ⟨x,i,e⟩ := b ⟨p,h⟩
    exact (m x i x.property).not_ge e

theorem failing_large (sub : F ⊆ insert (s 1) (Set.range k)) (h : ¬ GapTest F) :
    Order.cof D ≤ #F := by
  have v : ¬ RoomBelow F := fun t => h ((gap_iff sub).mpr (fun _ _ => t))
  exact (Order.cof_le (no_room_iff.mp v)).trans
    (mk_preimage_of_injective _ _ Subtype.val_injective)

def boundary (A : Set D) : Set I := insert (s 1) (insert (s 2) (Subtype.val '' A))

theorem boundary_sub (A : Set D) : boundary A ⊆ insert (s 1) (Set.range k) := by
  rintro x (rfl|rfl|⟨y,_,rfl⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨s 1,k_seed_succ M 0⟩
  exact Set.mem_insert_of_mem _ ⟨y,(skip_mover M).fix _ y.property⟩

theorem boundary_fails {A : Set D} (h : IsCofinal A) : ¬ GapTest (boundary A) := by
  intro t
  obtain ⟨p,l,w⟩ := gap_bound t (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨x,m,jx⟩ := h ⟨p,l⟩
  exact (w x (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ m))) x.property).not_ge jx

variable (M)

theorem seed_cof_lower : #Ω < Order.cof D := by
  obtain ⟨A,h,l⟩ := Order.exists_cof_eq D
  by_contra! b
  have t : #(Subtype.val '' A : Set I) ≤ #Ω := mk_image_le.trans (l.le.trans b)
  exact boundary_fails h (gap_small (small_insert (small_insert t (s 2)) (s 1)))

theorem seed_cof_upper : Order.cof D ≤ 2 ^ #Ω := by
  haveI := infinite_base M
  let a (f : Ω → Ω) : D := ⟨unaryAt M 0 f,unaryAt_lt_nextSeed M 0 f⟩
  have v : IsCofinal (Set.range a) := by
    intro x
    obtain ⟨f,w,_⟩ := unaryAt_cofinal_below_nextSeed M 0 x.property
    exact ⟨a f,⟨f,rfl⟩,w.le⟩
  rw [←power_self_eq (aleph0_le_mk Ω),power_def]
  exact (Order.cof_le v).trans mk_range_le

theorem exact_order_threshold :
    IsLeast {c | ∃ F : Set I, F ⊆ insert (s 1) (Set.range k) ∧ ¬ GapTest F ∧ #F = c}
      (Order.cof D) := by
  obtain ⟨A,h,l⟩ := Order.exists_cof_eq D
  have u := boundary_fails h
  have t := boundary_sub A
  haveI := infinite_base M
  have m := (aleph0_le_mk Ω).trans (seed_cof_lower M).le
  have w : #(Subtype.val '' A : Set I) ≤ Order.cof D := mk_image_le.trans l.le
  have z : 1 ≤ Order.cof D := one_le_aleph0.trans m
  refine ⟨⟨boundary A,t,u,le_antisymm ?_ (failing_large t u)⟩,?_⟩
  · exact mk_insert_le.trans (add_le_of_le m
      (mk_insert_le.trans (add_le_of_le m w z)) z)
  rintro _ ⟨_,s',h',rfl⟩
  exact failing_large s' h'

def SignedFailure (M : NormalMeasure Ω) (c : Cardinal.{u}) : Prop :=
  ∃ F : Set (IterUlt M), #F = c ∧
    ¬∃ r, DiagramOn F r ∧ ∀ x, r (kShift M x) = kShift M (up M x)

theorem signed_size : SignedFailure M (Order.cof D) ∧
    ∀ c, SignedFailure M c → #Ω < c := by
  obtain ⟨F,_,n,h⟩ := (exact_order_threshold M).1
  refine ⟨⟨F,h,?_⟩,?_⟩
  · rintro ⟨_,w,e⟩
    exact n (w.test e)
  rintro _ ⟨G,rfl,u⟩
  by_contra! b
  obtain ⟨r,e,w⟩ := large_second_application b
  exact u ⟨r,w,e⟩

theorem signed_exact_of_gch (gch : 2 ^ #Ω = Order.succ (#Ω)) :
    IsLeast {c | SignedFailure M c} (Order.succ (#Ω)) := by
  have v := signed_size M
  have eq := le_antisymm ((seed_cof_upper M).trans_eq gch)
    (Order.succ_le_of_lt (seed_cof_lower M))
  exact ⟨eq ▸ v.1,fun c h => Order.succ_le_of_lt (v.2 c h)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.no_room_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.failing_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.seed_cof_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.seed_cof_upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.exact_order_threshold
#print axioms LogicUnity.CrossRepo.JointPinsRoom.signed_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.signed_exact_of_gch

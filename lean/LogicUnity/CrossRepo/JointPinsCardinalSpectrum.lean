import LogicUnity.CrossRepo.JointPinsCardinalBounds

/-!
# All failure sizes and the exact signed threshold

The two ingredients are the cofinality δ of the first gap and the
ordinal position vectors available in suborders. The loss set records
only vectors attainable as ordinary order positions which fail in the
Carrier class. This criterion uses no candidate application map.

In the absence of such a loss below δ the least signed failure is δ.
Any earlier failure has a reflecting hull of exactly the same size
witnessing a strict loss of the indicated intermediate vector.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

open PairSlots (Reflect)
open Products (Carrier)
variable {H B : Set (IterUlt M)} {r : IterUlt M → IterUlt M}

variable {c d : Cardinal.{u}}

def losses (M : NormalMeasure Ω) : Set Cardinal.{u} :=
  {a | ∃ (H : Set (IterUlt M)) (v : Reflect H), #H = a ∧
    requested v ∈ positions H (fun _ => True) ∧ requested v ∉ positions H Carrier}

theorem loss_fails (h : c ∈ losses M) : SignedFailure M c := by
  obtain ⟨H,v,e,_,w⟩ := h
  exact ⟨H,e,fun t => w ((signed_positions v).mp t)⟩

theorem failure_hull (h : SignedFailure M c) :
    ∃ (H : Set I) (v : Reflect H), #H = c ∧ requested v ∉ positions H Carrier := by
  haveI := infinite_base M
  have m := (aleph0_le_mk Ω).trans ((signed_size M).2 c h).le
  obtain ⟨F,b,t⟩ := h
  obtain ⟨H,i,e,v⟩ := PairSlots.reflect_hull m b.le
  exact ⟨H,v,le_antisymm e (b.symm.trans_le (mk_le_mk_of_subset i)),
    fun p => t (((signed_positions v).mpr p).mono i)⟩

theorem below_delta (b : c < Order.cof D) : SignedFailure M c ↔ c ∈ losses M := by
  refine ⟨fun h => ?_,loss_fails⟩
  obtain ⟨H,v,e,w⟩ := failure_hull h
  exact ⟨H,v,e,(order_positions v).mp (gap_lt (e.trans_lt b)),w⟩

theorem increase_size (h : SignedFailure M c) (l : c ≤ d) (u : d ≤ 2 ^ #Ω) :
    SignedFailure M d := by
  classical
  haveI := infinite_base M
  have t := (aleph0_le_mk Ω).trans (((signed_size M).2 c h).le.trans l)
  obtain ⟨F,e,w⟩ := h
  obtain ⟨a⟩ := (Cardinal.mk_out d).le.trans (u.trans_eq (iterate_size M).symm)
  let G := F ∪ Set.range a
  have q : #(Set.range a) = d := (mk_range_eq a a.injective).trans (Cardinal.mk_out d)
  have b : #G = d := le_antisymm
    ((mk_union_le _ _).trans (add_le_of_le t (e.le.trans l) q.le))
    (q.symm.trans_le (mk_le_mk_of_subset Set.subset_union_right))
  refine ⟨G,b,?_⟩
  intro n
  exact w (Signed.mono (F:=G) n Set.subset_union_left)

theorem size_bound (h : SignedFailure M c) : c ≤ 2 ^ #Ω := by
  obtain ⟨F,rfl,_⟩ := h
  exact (mk_set_le _).trans_eq (iterate_size M)

theorem failure_sizes :
    SignedFailure M c ↔ c ∈ losses M ∨ (Order.cof D ≤ c ∧ c ≤ 2 ^ #Ω) := by
  constructor
  · intro h
    rcases lt_or_ge c (Order.cof D) with l|l
    · exact Or.inl ((below_delta l).mp h)
    exact Or.inr ⟨l,size_bound h⟩
  rintro (h|⟨l,u⟩)
  · exact loss_fails h
  exact increase_size (signed_size M).1 l u

variable (M)

noncomputable def threshold : Cardinal.{u} := sInf (insert (Order.cof D) (losses M))

theorem signed_exact : IsLeast {c | SignedFailure M c} (threshold M) := by
  have e : threshold M ∈ insert (Order.cof D) (losses M) :=
    csInf_mem (Set.insert_nonempty _ _)
  constructor
  · rcases Set.mem_insert_iff.mp e with h|h
    · exact h.symm ▸ (signed_size M).1
    exact loss_fails h
  intro c h
  rcases failure_sizes.mp h with w|⟨l,_⟩
  · exact csInf_le' (Set.mem_insert_of_mem _ w)
  exact (csInf_le' (Set.mem_insert _ _)).trans l

theorem threshold_bounds : #Ω < threshold M ∧ threshold M ≤ Order.cof D :=
  ⟨(signed_size M).2 _ (signed_exact M).1,(signed_exact M).2 (signed_size M).1⟩

theorem failure_interval (c : Cardinal.{u}) :
    SignedFailure M c ↔ threshold M ≤ c ∧ c ≤ 2 ^ #Ω :=
  ⟨fun h => ⟨(signed_exact M).2 h,size_bound h⟩,
    fun h => increase_size (signed_exact M).1 h.1 h.2⟩

theorem delta_iff :
    threshold M = Order.cof D ↔ ∀ (H : Set I) (v : Reflect H), #H < Order.cof D →
      requested v ∈ positions H Carrier := by
  constructor
  · intro e H v b
    by_contra h
    have t : SignedFailure M (#H) := ⟨H,rfl,fun d => h ((signed_positions v).mp d)⟩
    exact b.not_ge (e.symm.trans_le ((signed_exact M).2 t))
  intro w
  refine le_antisymm (threshold_bounds M).2 (le_of_not_gt fun l => ?_)
  obtain ⟨H,v,e,n⟩ := failure_hull (signed_exact M).1
  exact n (w H v (e.trans_lt l))

theorem earlier_iff :
    threshold M < Order.cof D ↔
      ∃ (H : Set I) (v : Reflect H), #H < Order.cof D ∧
        ¬ Thin (H ∩ Set.Ici (s 1)) ∧
        requested v ∈ positions H (fun _ => True) ∧ requested v ∉ positions H Carrier := by
  constructor
  · intro l
    obtain ⟨H,v,e,n⟩ := failure_hull (signed_exact M).1
    have b := e.trans_lt l
    exact ⟨H,v,b,(wide_failure b (fun d => n ((signed_positions v).mp d))).1,
      (order_positions v).mp (gap_lt b),n⟩
  rintro ⟨H,v,b,_,a,t⟩
  have q : #H ∈ losses M := ⟨H,v,rfl,a,t⟩
  exact ((signed_exact M).2 (loss_fails q)).trans_lt b

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.failure_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.below_delta
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.failure_sizes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.signed_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.threshold_bounds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.failure_interval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.delta_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.earlier_iff

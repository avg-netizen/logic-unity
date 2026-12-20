import LogicUnity.CrossRepo.JointPinsCardinalThin

/-!
# The first gap, with all signs

Whenever the high part is thin and has size below δ, the same room
condition from the order obstruction suffices for the full signed
diagram. The high part may in particular be arbitrary of size at most κ.
We impose no bound on the number of low points.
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

variable {F G : Set (IterUlt M)}

def Signed (F : Set I) : Prop :=
  ∃ r : I → I, DiagramOn F r ∧ ∀ x, r (k x) = k (j x)

theorem Signed.mono (h : Signed F) (e : G ⊆ F) : Signed G :=
  let ⟨r,d,t⟩ := h
  ⟨r,d.restrict e,t⟩

theorem Signed.order (h : Signed F) : GapTest F :=
  let ⟨_,d,t⟩ := h
  d.test t

theorem high_reduction (w : Thin (F ∩ Set.Ici (s 1)))
    (b : #(F ∩ Set.Ici (s 1) : Set I) < Order.cof D) (l : RoomBelow F) : Signed F := by
  obtain ⟨t,u,v⟩ := l
  obtain ⟨r,e,d⟩ := w.with_lower b u
  refine ⟨r,d.restrict ?_,e⟩
  intro p hp
  rcases lt_or_ge p (s 1) with a|a
  · exact Or.inl (v _ hp a)
  exact Or.inr ⟨hp,a⟩

theorem signed_iff_room (a : s 1 ∈ F) (c : s 2 ∈ F)
    (w : Thin (F ∩ Set.Ici (s 1)))
    (b : #(F ∩ Set.Ici (s 1) : Set I) < Order.cof D) :
    Signed F ↔ RoomBelow F :=
  ⟨fun h => gap_bound h.order a c,high_reduction w b⟩

theorem signed_iff_small_high (a : s 1 ∈ F) (c : s 2 ∈ F)
    (b : #(F ∩ Set.Ici (s 1) : Set I) ≤ #Ω) : Signed F ↔ RoomBelow F :=
  signed_iff_room a c (thin_small b) (b.trans_lt (seed_cof_lower M))

theorem signed_iff_order_small_high (a : s 1 ∈ F) (c : s 2 ∈ F)
    (b : #(F ∩ Set.Ici (s 1) : Set I) ≤ #Ω) : Signed F ↔ GapTest F :=
  ⟨Signed.order,fun h => (signed_iff_small_high a c b).mpr (gap_bound h a c)⟩

theorem wide_failure (b : #F < Order.cof D) (h : ¬ Signed F) :
    ¬ Thin (F ∩ Set.Ici (s 1)) ∧ #Ω < #(F ∩ Set.Ici (s 1) : Set I) := by
  have low : Thin (F ∩ Set.Iio (s 1)) := (thin_lower M).mono Set.inter_subset_right
  have n : ¬ Thin (F ∩ Set.Ici (s 1)) := by
    intro u
    have v : Thin F := (low.union u).mono (by
      intro p hp
      rcases lt_or_ge p (s 1) with l|l
      · exact Or.inl ⟨hp,l⟩
      exact Or.inr ⟨hp,l⟩)
    obtain ⟨r,e,d⟩ := v.application b
    exact h ⟨r,d,e⟩
  exact ⟨n,lt_of_not_ge fun t => n (thin_small t)⟩

theorem boundary_small_high (A : Set D) :
    #(boundary A ∩ Set.Ici (s 1) : Set I) ≤ #Ω := by
  have q : boundary A ∩ Set.Ici (s 1) ⊆ ({s 1,s 2} : Set I) := by
    rintro p ⟨(rfl|rfl|⟨x,_,rfl⟩),v⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
    exact ((show x.val < s 1 from x.property).not_ge v).elim
  refine (mk_le_mk_of_subset q).trans ?_
  simpa using small_insert (small_insert (F:=∅) (by simp) (s 2)) (s 1)

variable (M)

theorem signed_threshold_small_high :
    IsLeast {c | ∃ F : Set I, #(F ∩ Set.Ici (s 1) : Set I) ≤ #Ω ∧ ¬ Signed F ∧ #F = c}
      (Order.cof D) := by
  have lower (F : Set I) (w : #(F ∩ Set.Ici (s 1) : Set I) ≤ #Ω) (h : ¬ Signed F) :
      Order.cof D ≤ #F := le_of_not_gt fun l => (wide_failure l h).2.not_ge w
  obtain ⟨A,h,l⟩ := Order.exists_cof_eq D
  have v := boundary_small_high A
  have n : ¬ Signed (boundary A) := fun t => boundary_fails h t.order
  haveI := infinite_base M
  have m := (aleph0_le_mk Ω).trans (seed_cof_lower M).le
  have u : #(Subtype.val '' A : Set I) ≤ Order.cof D := mk_image_le.trans l.le
  have q : 1 ≤ Order.cof D := one_le_aleph0.trans m
  refine ⟨⟨boundary A,v,n, le_antisymm ?_ (lower _ v n)⟩,?_⟩
  · exact mk_insert_le.trans (add_le_of_le m (mk_insert_le.trans (add_le_of_le m u q)) q)
  rintro _ ⟨F,w,t,rfl⟩
  exact lower F w t

theorem signed_threshold_thin :
    IsLeast {c | ∃ F : Set I, Thin F ∧ ¬ Signed F ∧ #F = c} (Order.cof D) := by
  obtain ⟨F,w,h,q⟩ := (signed_threshold_small_high M).1
  have u : Thin F := ((thin_lower M).union (thin_small w)).mono (by
    intro p hp
    rcases lt_or_ge p (s 1) with l|l
    · exact Or.inl l
    exact Or.inr ⟨hp,l⟩)
  refine ⟨⟨F,u,h,q⟩,?_⟩
  rintro _ ⟨G,t,n,rfl⟩
  exact le_of_not_gt fun b => (wide_failure b n).1 (t.mono Set.inter_subset_left)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.signed_iff_room
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.signed_iff_order_small_high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.wide_failure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.signed_threshold_small_high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.signed_threshold_thin

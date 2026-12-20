import LogicUnity.CrossRepo.JointPinsCardinalClubOrder

/-!
# A stationary obstruction to earlier signed failures

The rows of a return array can be chosen independently. If on each
finite piece almost every row succeeds on a club of columns, one
column function suffices for the entire signed problem below δ.
Thus an earlier failure forces a fixed finite piece with stationary
bad columns on almost every row, even for arrays which also succeed
on a measure-one set of columns there.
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

variable {F : Set (IterUlt M)}

theorem piece_bound (b : #F < Order.cof D) : #(Finset F) < Order.cof D := by
  haveI := infinite_base M
  rcases finite_or_infinite F with t|t
  · exact (lt_aleph0_of_finite (Finset F)).trans_le
      ((aleph0_le_mk Ω).trans (seed_cof_lower M).le)
  exact (mk_finset_of_infinite _).trans_lt b

noncomputable def array (G : Ω → Ω → I → I) (a b : Ω) (p : I) := G a b (slice p a)

def Returns (G : Ω → Ω → I → I) :=
  ∀ a b, Function.LeftInverse (G a b) (up M)

theorem by_columns {G : Ω → Ω → I → I} (inv : Returns G) (f : Ω → Ω)
    (v : ∀ B : Finset F, {a | DiagramOn (Subtype.val '' (B : Set F)) (array G a (f a))} ∈ M.U) :
    ∃ g, Function.LeftInverse g (kShift M) ∧ DiagramOn F g := by
  classical
  choose g w using fun p : I => assemble (fun a => array G a (f a) p)
  refine ⟨g,?_,(slice_iff (fun a => array G a (f a)) w).mpr ?_⟩
  · intro z
    apply slice_eq_iff.mpr
    refine Filter.mem_of_superset (M.U.inter_mem (w (kShift M z)) (slice_k z)) ?_
    rintro a ⟨l,t⟩
    exact (Eq.trans l (congrArg (G a (f a)) t)).trans (inv a (f a) (slice z a))
  intro B m
  let A := B.attach.image (fun p => (⟨p.val,m p.property⟩ : F))
  refine Filter.mem_of_superset (v A) fun a d => DiagramOn.restrict d ?_
  intro p hp
  have h : (⟨p,m hp⟩ : F) ∈ A := Finset.mem_image.mpr
    ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩
  exact ⟨_,h,rfl⟩

theorem by_clubs (b : #F < Order.cof D) {G : Ω → Ω → I → I} (inv : Returns G)
    (v : ∀ B : Finset F, {a | ∃ C, IsClub C ∧ ∀ y ∈ C,
      DiagramOn (Subtype.val '' (B : Set F)) (array G a y)} ∈ M.U) :
    Signed F := by
  obtain ⟨f,_,u⟩ := club_selection (piece_bound b)
    (fun B a y => DiagramOn (Subtype.val '' (B : Set F)) (array G a y)) v
  obtain ⟨_,e,d⟩ := by_columns inv f u
  obtain ⟨r,t,h⟩ := application_of_retraction e d
  exact ⟨r,h,t⟩

theorem stationary_piece (b : #F < Order.cof D) (n : ¬ Signed F)
    {G : Ω → Ω → I → I} (inv : Returns G) :
    ∃ B : Finset I, (B : Set I) ⊆ F ∧
      {a | ∀ C, IsClub C → ∃ y ∈ C, ¬ DiagramOn (B : Set I) (array G a y)} ∈ M.U := by
  classical
  have k : ¬ ∀ B : Finset F, {a | ∃ C, IsClub C ∧ ∀ y ∈ C,
      DiagramOn (Subtype.val '' (B : Set F)) (array G a y)} ∈ M.U := fun h => n (by_clubs b inv h)
  obtain ⟨B,v⟩ := not_forall.mp k
  refine ⟨B.image Subtype.val,?_,?_⟩
  · intro p h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact x.property
  rw [Finset.coe_image]
  refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr v) fun a m C t => ?_
  by_contra! h
  exact m ⟨C,t,h⟩

theorem stationary_null (b : #F < Order.cof D) (n : ¬ Signed F) :
    ∃ (G : Ω → I → I) (B : Finset I), (∀ a, Function.LeftInverse (G a) (up M)) ∧
      (B : Set I) ⊆ F ∧ {a |
        let good := {y | DiagramOn (B : Set I) (array (fun _ => G) a y)}
        good ∈ M.U ∧ ∀ C, IsClub C → ∃ y ∈ C, y ∉ good} ∈ M.U := by
  classical
  obtain ⟨G,t,v⟩ := coordinate_returns M
  obtain ⟨B,h,w⟩ := stationary_piece b n (G:=fun _ => G) (fun _ => t)
  refine ⟨G,B,t,h,Filter.mem_of_superset (M.U.inter_mem w (slice_finite B)) ?_⟩
  rintro a ⟨u,d⟩
  refine ⟨?_,u⟩
  refine Filter.mem_of_superset (v (B.image (fun p => slice p a))) fun y l => ?_
  exact DiagramOn.comp d l (fun p m => Finset.mem_image.mpr ⟨p,m,rfl⟩)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.piece_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.by_columns
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.by_clubs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.stationary_piece
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.stationary_null

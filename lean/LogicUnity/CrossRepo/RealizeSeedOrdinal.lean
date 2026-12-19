import LogicUnity.CrossRepo.RealizeSeedCollapse

/-!
# The normal ordinal function of a normal-measure iteration

Its value at an initial segment is the position of the next seed.
Continuity at limits uses one finite support, even at ordinals of
uncountable cofinality.
-/

namespace LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.RnDilatorIteratedCollapse
open Ordinal Order

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)
  {X Y : Type u} [LinearOrder X] [LinearOrder Y]


omit [WellFoundedLT Ω] in
/-- The action of a principal inclusion is the principal inclusion of its seed. -/
noncomputable def principal (f : X <i Y) : Power U X <i Power U Y where
  toRelEmbedding := (liftIndex U (OrderEmbedding.ofStrictMono _ f.strictMono)).ltEmbedding
  top := seed (uniform U Y) f.top
  mem_range_iff_rel' q := by
    change q ∈ Set.range (liftIndex U (OrderEmbedding.ofStrictMono _ f.strictMono)) ↔
      q < seed (uniform U Y) f.top
    rw [lift_range,lt_seed_iff]
    exact forall_congr' fun _ => forall_congr' fun _ => f.mem_range_iff_rel

variable [WellFoundedLT X] [WellFoundedLT Y]

noncomputable def stages (a : Ordinal.{u}) := typeLT (Power U a.ToType)

theorem stages_iso (e : X ≃o Y) : typeLT (Power U X) = typeLT (Power U Y) :=
  le_antisymm (liftIndex U e.toOrderEmbedding).ltEmbedding.ordinal_type_le
    (liftIndex U e.symm.toOrderEmbedding).ltEmbedding.ordinal_type_le

theorem stages_type (X : Type u) [LinearOrder X] [WellFoundedLT X] :
    stages U (typeLT X) = typeLT (Power U X) := by
  obtain ⟨e⟩ := Ordinal.type_eq.mp (type_toType (typeLT X))
  exact stages_iso U (OrderIso.ofRelIsoLT e)

theorem stages_rank (x : X) :
    stages U (typein (α := X) (· < ·) x) = typein (α := Power U X) (· < ·) (seed (uniform U X) x) := by
  let f : Set.Iio x <i X := PrincipalSeg.ofElement _ x
  have h : typein (α := X) (· < ·) x = typeLT (Set.Iio x) := typein_top f
  rw [h,stages_type]
  exact (typein_top (principal U f)).symm

theorem stages_strict : StrictMono (stages U) := by
  intro a b l
  have t : typeLT a.ToType < typeLT b.ToType := by simpa using l
  obtain ⟨f⟩ := Ordinal.type_lt_iff.mp t
  exact (principal U f).ordinal_type_lt

omit [WellFoundedLT Ω] in
theorem finite_below {a : Ordinal.{u}} (h : IsSuccLimit a) (F : Finset a.ToType) :
    ∃ i : a.ToType, ∀ j ∈ F, j < i := by
  rcases F.eq_empty_or_nonempty with rfl|q
  · obtain ⟨i,_⟩ := typein_surj (α := a.ToType) (· < ·) (show 0 < typeLT a.ToType by
      rw [type_toType]; exact h.pos)
    exact ⟨i,by simp⟩
  · have l := h.succ_lt (typein_lt_self (F.max' q))
    obtain ⟨i,hi⟩ := typein_surj (α := a.ToType) (· < ·) (l.trans_eq (type_toType a).symm)
    refine ⟨i,fun j hj => lt_of_le_of_lt (F.le_max' j hj) ?_⟩
    apply (typein_lt_typein (· < ·)).mp
    rw [hi]
    exact lt_succ _

theorem stages_normal : Order.IsNormal (stages U) := by
  refine Order.isNormal_iff.mpr ⟨stages_strict U,fun a h b hb => le_of_not_gt fun l => ?_⟩
  obtain ⟨p,hp⟩ := typein_surj (α := Power U a.ToType) (· < ·) l
  obtain ⟨i,hi⟩ := finite_below h (support (uniform U a.ToType) p)
  have t := hb _ (typein_lt_self i)
  rw [stages_rank,←hp] at t
  exact t.not_gt ((typein_lt_typein _).mpr ((lt_seed_iff _ _ _).mpr hi))

/-- With no slots only constants remain. -/
theorem stages_zero : stages U 0 = typeLT Ω := by
  let S := uniform U PEmpty.{u+1}
  have onto : Function.Surjective (konst S) := by
    intro p
    obtain ⟨c,e⟩ := (support_empty S p).mp (Finset.eq_empty_of_forall_notMem
      fun i => i.elim)
    exact ⟨c,e.symm⟩
  have m : StrictMono (konst S) := fun _ _ l => (konst_lt S).mpr l
  rw [←show typeLT PEmpty.{u+1} = 0 from Ordinal.type_eq_zero_of_empty _,stages_type]
  exact (RelIso.ofSurjective (OrderEmbedding.ofStrictMono _ m).ltEmbedding onto).ordinalType_congr.symm

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.principal
#print axioms LogicUnity.CrossRepo.MixedIter.stages_rank
#print axioms LogicUnity.CrossRepo.MixedIter.stages_normal
#print axioms LogicUnity.CrossRepo.MixedIter.stages_zero

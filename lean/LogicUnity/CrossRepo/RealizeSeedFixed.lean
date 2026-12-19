import LogicUnity.CrossRepo.RealizeSeedOrdinal

/-!
# The least fixed point of normal-measure iteration

The first collapse has exactly the least pre-fixed order type and is
generated in omega steps. Its semantic coefficients rule out an encoding
of all its points by natural numbers, even without computability.
-/

namespace LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.RnDilatorIteratedCollapse
open Ordinal Order

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)
  {X Y : Type u} [LinearOrder X] [LinearOrder Y]


variable [WellFoundedLT X]

theorem fixed_of_iso (e : X ≃o Power U X) : stages U (typeLT X) = typeLT X := by
  rw [stages_type]
  exact e.toRelIsoLT.ordinalType_congr.symm

theorem cut_iff (e : X ≃o Power U X) (x : X) :
    e x < seed (uniform U X) x ↔
      typein (α := X) (· < ·) x < stages U (typein (α := X) (· < ·) x) := by
  have t : typein (α := Power U X) (· < ·) (e x) = typein (α := X) (· < ·) x :=
    typein_apply e.toRelIsoLT.toInitialSeg _
  rw [stages_rank,←typein_lt_typein (α := Power U X) (· < ·),t]

theorem least_fixed_iff (e : X ≃o Power U X) :
    (∀ x, e x < seed (uniform U X) x) ↔ typeLT X = nfp (stages U) 0 := by
  have n := stages_normal U
  constructor
  · intro h
    apply le_antisymm _ (nfp_le_fp (a := 0) n.monotone bot_le (fixed_of_iso U e).le)
    by_contra! l
    obtain ⟨x,hx⟩ := typein_surj (α := X) (· < ·) l
    have t := (cut_iff U e x).mp (h x)
    rw [hx,nfp_fp n] at t
    exact lt_irrefl _ t
  · intro h x
    apply (cut_iff U e x).mpr
    by_contra! k
    have t := nfp_le_fp (a := 0) n.monotone bot_le k
    rw [←h] at t
    exact (typein_lt_type (α := X) (· < ·) x).not_ge t

theorem iso_of_fixed (h : stages U (typeLT X) = typeLT X) :
    Nonempty (X ≃o Power U X) := by
  rw [stages_type] at h
  obtain ⟨e⟩ := Ordinal.type_eq.mp h.symm
  exact ⟨OrderIso.ofRelIsoLT e⟩

theorem least_fixed :
    (∃ e : X ≃o Power U X, ∀ x, e x < seed (uniform U X) x) ↔
      typeLT X = nfp (stages U) 0 := by
  constructor
  · rintro ⟨e,g⟩
    exact (least_fixed_iff U e).mp g
  · intro h
    obtain ⟨e⟩ := iso_of_fixed U (X := X) (by rw [h,nfp_fp (stages_normal U)])
    exact ⟨e,(least_fixed_iff U e).mpr h⟩

include U in
omit [WellFoundedLT Ω] in
/-- Countable completeness and the tail sets forbid a numerical injection. -/
theorem no_numbers (f : Ω → ℕ) : ¬ Function.Injective f := by
  intro d
  obtain ⟨k,h⟩ := LogicUnity.CrossRepo.TriplesMeasureSeeds.nat_const U f
  obtain ⟨x,hx⟩ := U.U.nonempty_of_mem h
  obtain ⟨y,hy,l⟩ := U.above h x
  exact l.ne (d (Eq.trans hx (Eq.symm hy)))

omit [WellFoundedLT Ω] [WellFoundedLT X] in
theorem fixed_no_numbers (e : X ≃o Power U X) (f : X → ℕ) : ¬ Function.Injective f := by
  intro d
  have k : StrictMono (konst (uniform U X)) := fun _ _ l => (konst_lt _).mpr l
  exact no_numbers U (f ∘ e.symm ∘ konst (uniform U X))
    (d.comp (e.symm.injective.comp k.injective))

section Small
variable {A : Type} [LinearOrder A] [WellFoundedLT A] (M : NormalMeasure A)

abbrev First := Psi (Fin 1) (seedPredilator M)

noncomputable def firstRoll : First M ≃o Power M (First M) :=
  unroll (thm_2_9 _ _)

instance firstWF : WellFoundedLT (First M) := seed_psi M _

theorem first_ordinal : typeLT (First M) = nfp (stages M) 0 :=
  (least_fixed_iff M (firstRoll M)).mp (unroll_lt _)

theorem first_sup : typeLT (First M) = ⨆ n : ℕ, (stages M)^[n] 0 := by
  rw [first_ordinal,iSup_iterate_eq_nfp]

omit [WellFoundedLT A] in
theorem first_no_numbers (f : First M → ℕ) : ¬ Function.Injective f :=
  fixed_no_numbers M (firstRoll M) f

end Small
end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.least_fixed
#print axioms LogicUnity.CrossRepo.MixedIter.first_ordinal
#print axioms LogicUnity.CrossRepo.MixedIter.first_sup
#print axioms LogicUnity.CrossRepo.MixedIter.first_no_numbers

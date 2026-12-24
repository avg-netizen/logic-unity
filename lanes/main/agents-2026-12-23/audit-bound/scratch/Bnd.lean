import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyPlainProof

/-! Second reading of `agree-bound` and `disagree-many`: types and axioms of the statements, and five small consequences. -/
open Set Ordinal Cardinal
open LogicUnity.CrossRepo
universe u

namespace AuditBound

/-- 1. The two plain definitions of κ⁺ of L[V] agree, for every class V and every ordinal κ. No hypothesis. -/
theorem plus_def (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : PlainMeas.IsPlus V κ (PlainMeas.plusL V κ) :=
  PlainMeas.isPlus_iff.mpr ((PlainMeas.plusL_eq V κ).trans MainCoitPart.Mny.plus_same.symm)

/-- So κ < μ always. -/
theorem lt_plus (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : κ < PlainMeas.plusL V κ := (plus_def V κ).above

/-- 2. In `agree_own_plus` the hypotheses 0 < d, 0 < d' follow from the others. -/
theorem agree_own {κ d d' : Ordinal.{u}} {V V' : Set ZFSet.{u}} (hκ : ω < κ) (card : κ.card.ord = κ) (l : PlainMeas.plusL V κ ≤ d) (l' : PlainMeas.plusL V' κ ≤ d') (h : PlainMeas.NormalFor V κ d) (h' : PlainMeas.NormalFor V' κ d') :
    (∀ a, PlainMeas.L V a = PlainMeas.L V' a ∧ ∀ y ∈ PlainMeas.L V a, y ∈ V ↔ y ∈ V') ∧ PlainMeas.plusL V κ = PlainMeas.plusL V' κ :=
  PlainMeas.agree_own_plus hκ card l l' ((pos_of_gt (lt_plus V κ)).trans_le l) ((pos_of_gt (lt_plus V' κ)).trans_le l') h h'

/-- 3. "Agree on the common sets" is never a statement about few sets: then the two levels are equal. No hypothesis. -/
theorem agree_levels {V V' : Set ZFSet.{u}} {d : Ordinal.{u}} (h : ∀ y ∈ PlainMeas.L V' d, y ∈ PlainMeas.L V d → (y ∈ V' ↔ y ∈ V)) : ∀ a ≤ d, PlainMeas.L V' a = PlainMeas.L V a := by
  intro a ha
  rw [PlainMeas.L_eq, PlainMeas.L_eq]
  rw [PlainMeas.L_eq, PlainMeas.L_eq] at h
  exact MainCoitPart.Stg.lev_common h a ha ha

/-- 4. **A disagreement is found below μ**: if W and V disagree on a common set at length d, they do so at some a < μ, a ≤ d. -/
theorem low {V W : Set ZFSet.{u}} {κ d : Ordinal.{u}} (h : PlainMeas.NormalAll V κ) (sub : ∀ x ∈ W, x ⊆ κ.toZFSet) {y : ZFSet.{u}} (hy : y ∈ PlainMeas.L W d) (hy' : y ∈ PlainMeas.L V d) (k : ¬ (y ∈ W ↔ y ∈ V)) :
    ∃ a < PlainMeas.plusL V κ, a ≤ d ∧ ∃ z ∈ PlainMeas.L W a, z ∈ PlainMeas.L V a ∧ ¬ (z ∈ W ↔ z ∈ V) := by
  by_contra no
  push Not at no
  have T : MainCoitPart.Bnd.Topd V κ := MainCoitPart.Bnd.topd_of ((PlainMeas.normal_iff V κ 1).mp (PlainMeas.all_levels κ V h 1)) one_pos
  have hc := PlainMeas.closed_of h
  simp only [PlainMeas.L_eq] at no hy hy'
  rw [PlainMeas.plusL_eq] at no
  rcases lt_or_ge d (MainCoitPart.Bnd.plus V κ) with l | l
  · have := no d l le_rfl y hy hy'; tauto
  · have L := MainCoitPart.Bnd.plus_limit T hc
    have ag : ∀ x ∈ MainCoitPart.Rel.Lev W (MainCoitPart.Bnd.plus V κ), x ∈ MainCoitPart.Rel.Lev V (MainCoitPart.Bnd.plus V κ) → (x ∈ W ↔ x ∈ V) := fun x h1 h2 => by
      obtain ⟨a, ha, m⟩ := MainCoitPart.lev_lt L h1
      obtain ⟨b, hb, m'⟩ := MainCoitPart.lev_lt L h2
      have ab := max_lt ha hb
      have := no (max a b) ab (ab.le.trans l) x (MainCoitPart.Rel.lev_mono (le_max_left _ _) m) (MainCoitPart.Rel.lev_mono (le_max_right _ _) m')
      tauto
    exact k ((MainCoitPart.Bnd.agree_up hc T sub le_rfl ag d).2 y hy)

/-- 5. What the bound of `FamilyCard` uses: y i is in L[V], in W i, and for i < j not in W j. Disagreement with V is not used. -/
theorem family {κ ν μ : Ordinal.{u}} {V : Set ZFSet.{u}} {W : Ordinal.{u} → Set ZFSet.{u}} {y : Ordinal.{u} → ZFSet.{u}} (h : PlainMeas.NormalAll V κ) (hμ : PlainMeas.IsPlus V κ μ)
    (sub : ∀ i < ν, y i ⊆ κ.toZFSet) (mem : ∀ i < ν, ∃ e, y i ∈ PlainMeas.L V e) (big : ∀ i < ν, y i ∈ W i) (not : ∀ i j, i < j → j < ν → y i ∉ W j) : ν.card ≤ μ.card := by
  obtain ⟨A, _, _, c, rfl⟩ := PlainMeas.exists_place κ
  have s := MainCoitPart.Mny.subsets_card h.measure
  rw [PlainMeas.fam_measure h, PlainMeas.type_below, ← PlainMeas.isPlus_iff.mp hμ] at s
  have := Cardinal.mk_le_of_injective (f := fun i : Iio ν => (⟨y i.1, sub i.1 i.2, by obtain ⟨e, he⟩ := mem i.1 i.2; exact ⟨e, by rwa [PlainMeas.L_eq] at he⟩⟩ :
      {y : ZFSet.{u} | y ⊆ (MainCoitPart.place c).toZFSet ∧ ∃ E, y ∈ MainCoitPart.Rel.Lev V E})) fun i j e => by
    have e : y i.1 = y j.1 := congrArg Subtype.val e
    rcases lt_trichotomy i.1 j.1 with l | l | l
    · exact absurd (e ▸ big j.1 j.2) (not _ _ l j.2)
    · exact Subtype.ext l
    · exact absurd (e ▸ big i.1 i.2) (not _ _ l i.2)
  have := this.trans s
  rw [Cardinal.mk_Iio_ordinal] at this
  exact Cardinal.lift_le.mp this

end AuditBound

#print axioms AuditBound.plus_def
#print axioms AuditBound.agree_own
#print axioms AuditBound.agree_levels
#print axioms AuditBound.low
#print axioms AuditBound.family
#check @MainCoitPart.Mny.plus_same
#print axioms MainCoitPart.Mny.plus_same
#print axioms PlainMeas.disagree_below
#print axioms PlainMeas.same_length_below
#print axioms PlainMeas.agree_exact
#print axioms PlainMeas.disagree_remaining
#print axioms PlainMeas.agree_own_plus
#print axioms PlainMeas.plus_exists
#print axioms PlainMeas.disagree_plus_l
#print axioms PlainMeas.disagree_kappa
#print axioms PlainMeas.disagree_full
#print axioms PlainMeas.relations_enough
#print axioms PlainMeas.family_bound
#print axioms PlainMeas.family_card

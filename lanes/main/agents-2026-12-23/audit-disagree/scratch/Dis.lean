import LogicUnity.CrossRepo.RoadCrossRootMainPlainMixProof

/-! Checks for the audit of `RoadCrossRootMainPlainDis` and `RoadCrossRootMainPlainMix`. -/

namespace AuditDisagree
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PlainMeas LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainCoitPart.Rel LogicUnity.CrossRepo.MainCoitPart.Str LogicUnity.CrossRepo.MainCoitPart.Cert LogicUnity.CrossRepo.MainCoitPart.Stg Ordinal Cardinal
universe u

/-- 1. The iterates in `WfIterates` exist, along every linear order: the clause is not empty. -/
theorem iterates_there {V : Set ZFSet.{u}} {κ d : Ordinal.{u}} (s : SmallAt V κ d) :
    ∃ K : (lev V d).M, K.1 = κ.toZFSet ∧ ∀ (W : Type u) [LinearOrder W], ∃ N j, IsIterate K W N j :=
  level_iterates_exist κ d d V (eps_form s.eps).1 (eps_form s.eps).2 s.lt s.normal

/-- 2. The level of the measure itself is a small level, for each d with κ < d < κ⁺, ω^d = d. -/
theorem self_small {V : Set ZFSet.{u}} {κ d : Ordinal.{u}} (h : NormalAll V κ) (l : κ < d) (c : d.card ≤ κ.card) (e : ω ^ d = d) : SmallAt V κ d :=
  ⟨l, c, e, all_levels κ V h d, fun K hK W _ _ N j hN => level_iterates_wf κ d d V (eps_form e).1 (eps_form e).2 h K hK W N j hN⟩

/-- 3. **So κ and the length d do not determine the measure below κ⁺**: two small levels of the same length that disagree. -/
theorem same_length {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (h : NormalAll V κ) :
    ∃ (V' : Set ZFSet.{u}) (d : Ordinal.{u}) (y : ZFSet.{u}), SmallAt V κ d ∧ SmallAt V' κ d ∧ y ∈ L V d ∧ y ∈ L V' d ∧ y ∈ V' ∧ y ∉ V := by
  obtain ⟨V', d, y, k⟩ := disagree_with_measure κ V h
  exact ⟨V', d, y, self_small h k.small.lt k.small.card k.small.eps, k.small, k.mem', k.mem, k.large, k.not⟩

/-- 4. Not both a set of the level and its complement are large; one of them is. -/
theorem exactly_one {V : Set ZFSet.{u}} {κ d : Ordinal.{u}} (h : NormalFor V κ d) (R : Ordinal.{u} → Prop) (m : cut κ R ∈ L V d) (m' : cut κ (fun ξ => ¬ R ξ) ∈ L V d) :
    Xor (cut κ R ∈ V) (cut κ (fun ξ => ¬ R ξ) ∈ V) := by
  have no : ¬ (cut κ R ∈ V ∧ cut κ (fun ξ => ¬ R ξ) ∈ V) := fun ⟨a, b⟩ => by
    have k := h.inter _ _ m m' a b
    refine h.empty (Eq.mp (congrArg (· ∈ V) ?_) k)
    ext z; rw [mem_cut]
    exact ⟨fun ⟨_, _, _, a, b⟩ => absurd a b, fun q => absurd q (ZFSet.notMem_empty _)⟩
  rcases h.ultra R m with a | a
  · exact .inl ⟨a, fun b => no ⟨a, b⟩⟩
  · exact .inr ⟨a, fun b => no ⟨b, a⟩⟩

/-- 5. κ is above ω: the clause ω ≤ ξ in the statements is implied, and there is no small level at ω. -/
theorem above_omega {V : Set ZFSet.{u}} {κ d : Ordinal.{u}} (s : SmallAt V κ d) : ω < κ := by
  obtain ⟨A, _, _, c, rfl, rfl⟩ := Dis.exists_type s.lt
  exact not_le.mp fun h => not_omega (ample_of s.eps) h ((normal_iff V _ _).mp s.normal)

/-- 6. In `AgreeFromPlus` it is enough that y is in one of the levels. -/
theorem agree_one {κ d d' : Ordinal.{u}} {V V' : Set ZFSet.{u}} (l : (Order.succ κ.card).ord ≤ d) (l' : (Order.succ κ.card).ord ≤ d') (h : NormalFor V κ d) (h' : NormalFor V' κ d') :
    ∀ y ∈ L V d, y ∈ V ↔ y ∈ V' := (same_of_plus one_measure_plus l l' h h').2.1

/-- 7. The hypothesis `LongC` of `exists_lim` is not a part of "small level": it fails at the least d > κ with ω^d = d. -/
theorem long_more (κ : Ordinal.{u}) : ∃ d, κ < d ∧ ω ^ d = d ∧ ¬ LongC κ d := by
  have ex : ∃ d : Ordinal.{u}, κ < d ∧ ω ^ d = d :=
    ⟨(Order.succ (max κ.card ℵ₀)).ord, lt_ord.mpr ((le_max_left _ _).trans_lt (Order.lt_succ _)), card_eps ((le_max_right _ _).trans_lt (Order.lt_succ _))⟩
  obtain ⟨d, ⟨h1, h2⟩, mn⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {d | κ < d ∧ ω ^ d = d} ex
  refine ⟨d, h1, h2, fun l => ?_⟩
  obtain ⟨e, he, k1, k2⟩ := l κ h1
  exact mn e ⟨k1, (ample_iff (pos_of_gt k1)).mp (fixC_ample he)⟩ k2

/-- 8. One short level and one set y serve for all V and d' in `DisagreeMixed`. -/
theorem mixed_uniform {κ : Ordinal.{u}} {V₀ : Set ZFSet.{u}} (h : NormalAll V₀ κ) : ∃ V' d y, Differ κ V' d y V₀ ∧
    ∀ (V : Set ZFSet.{u}) (d' : Ordinal.{u}), (Order.succ κ.card).ord ≤ d' → NormalFor V κ d' → y ∈ L V d' ∧ y ∉ V := by
  obtain ⟨V', d, y, k⟩ := disagree_with_measure κ V₀ h
  refine ⟨V', d, y, k, fun V d' l h' => ?_⟩
  have ld : d < (Order.succ κ.card).ord := lt_ord.mpr (Order.lt_succ_iff.mpr k.small.card)
  have p := one_measure_plus κ V₀ V (all_levels κ V₀ h _) (h'.anti l) d
  exact ⟨L_mono (ld.le.trans l) (p.1 ▸ k.mem'), fun q => k.not ((p.2 y k.mem').mpr q)⟩

end AuditDisagree
open LogicUnity.CrossRepo.PlainMeas LogicUnity.CrossRepo.MainCoitPart AuditDisagree
#print axioms agree_from_plus
#print axioms disagree_almost_all
#print axioms disagree_somewhere
#print axioms disagree_countable
#print axioms disagree_at
#print axioms disagree_with_measure
#print axioms disagree_mixed
#print axioms LogicUnity.CrossRepo.PlainMeas.disagree_infinite
#print axioms disagree_over_list
#print axioms disagree_plus_many
#print axioms Mix.exists_lim
#print axioms Mix.disagree_measure
#print axioms Dis.levels_disagree_ae
#print axioms same_length
#print axioms iterates_there
#print axioms long_more
#print axioms mixed_uniform
#print axioms above_omega

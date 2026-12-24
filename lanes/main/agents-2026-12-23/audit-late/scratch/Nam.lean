import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpMap
open LogicUnity.CrossRepo.MainBenchMrp LogicUnity.CrossRepo.MainMeasMov Ordinal Set
universe u
set_option autoImplicit false

/-- On the ordinal 1 any two worlds agree, whatever the movers are. -/
theorem nam_one (s t : {σ : Iio (1 : Ordinal.{u}) → Ordinal.{u} // Mover σ}) : nam.{u}.Agree ⟨1, s⟩ ⟨1, t⟩ := by
  have sub : ∀ x y : Iio (1 : Ordinal.{u}), x = y := fun x y => Subtype.ext ((Ordinal.lt_one_iff_zero.mp x.2).trans (Ordinal.lt_one_iff_zero.mp y.2).symm)
  rintro p q ⟨c, hc⟩ ⟨c', hc'⟩ ⟨d, hd⟩ ⟨d', hd'⟩
  exact ⟨c, d, c', d', ⟨hc, fun _ _ i => (sub _ _).le⟩, ⟨hd, fun _ _ i => (sub _ _).le⟩, ⟨hc', fun _ _ i => (sub _ _).le⟩, ⟨hd', fun _ _ i => (sub _ _).le⟩,
    fun i j => iff_of_true (sub _ _).le (sub _ _).le⟩

/-- So there are two worlds with different movers that agree. -/
theorem nam_agree_example : ∃ s t : {σ : Iio (1 : Ordinal.{u}) → Ordinal.{u} // Mover σ}, s ≠ t ∧ nam.{u}.Agree ⟨1, s⟩ ⟨1, t⟩ := by
  refine ⟨⟨fun z => z, fun _ _ l => l⟩, ⟨_, succ_mover 1⟩, fun e => ?_, nam_one _ _⟩
  have := congrFun (congrArg Subtype.val e) ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
  simp at this

/-- Two different patterns of `mmp` with the same copies in all worlds: the maps are a label. -/
theorem same_copies (D : {D : Dat // Good D}) : ∃ P Q : mmp.{u}.Pat, P ≠ Q ∧ bare P = D ∧ bare Q = D ∧ ∃ e : mmp.size P = mmp.size Q, ∀ (α : Ordinal.{u}) (c : Fin (mmp.size P) → Iio α), mmp.Copy P α c ↔ mmp.Copy Q α (c ∘ Fin.cast e.symm) := by
  let P : mmp.{u}.Pat := ⟨(D.1, []), D.2, fun _ h => absurd h List.not_mem_nil⟩
  let Q : mmp.{u}.Pat := ⟨(D.1, [[]]), D.2, fun l h => by
    obtain rfl := List.mem_singleton.mp h; exact fun p hp => absurd hp List.not_mem_nil⟩
  refine ⟨P, Q, fun e => ?_, rfl, rfl, rfl, fun α c => ?_⟩
  · have := congrArg (fun P : mmp.{u}.Pat => P.1.2.length) e
    exact absurd this (by simp [P, Q])
  · exact (mmp_expand P α c).trans (mmp_expand Q α c).symm

#print axioms nam_agree_example
#print axioms same_copies

import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoExamples

/-! audit-20: what `Rich` is needed for, and `sumIso` on the image measures. -/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set
set_option autoImplicit false
set_option linter.unusedSectionVars false
universe u v
namespace Measured
variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {I : Type v} [LinearOrder I] {n : ℕ}

theorem all_of_not_rich (r : ¬ M.Rich I) (X : Set (M.Iter I)) : X ∈ M.imageD I := by
  have : ¬ (M.imageD I).NeBot := fun h => r (imageD_neBot_iff.mp h)
  rw [Filter.not_neBot.mp this]; exact Filter.mem_bot

/-- Sections are decided, with no hypothesis. -/
theorem decide_free {S : Set (Fin (n+1) → M.Iter I)} {T} (h : M.Tame T) (e : M.Fas T S) (p : Fin n → M.Iter I) :
    {x | sn p x ∈ S} ∈ M.imageD I ∨ {x | sn p x ∈ S}ᶜ ∈ M.imageD I := by
  by_cases r : M.Rich I
  · exact (M.iterate I r).decide ⟨T, h, e⟩ p
  · exact .inl (all_of_not_rich r _)

/-- Amenability, with no hypothesis. -/
theorem amen_free {S : Set (Fin (n+1) → M.Iter I)} {T} (h : M.Tame T) (e : M.Fas T S) :
    ∃ T', M.Tame T' ∧ M.Fas T' {p | {x | sn p x ∈ S} ∈ M.imageD I} := by
  by_cases r : M.Rich I
  · exact (M.iterate I r).amen ⟨T, h, e⟩
  · refine ⟨univ, tame_univ, fun p => ?_⟩
    exact iff_of_true (all_of_not_rich r _) (ae_of_forall _ fun _ => trivial)

/-- Pressing down, with no hypothesis. -/
theorem press_free {g : (I ⊕ₗ Fin (n+1) → Ω) → Ω} (hg : g ∈ M.names (I ⊕ₗ Fin (n+1)))
    {F : (Fin (n+1) → M.Iter I) → M.Iter I} (hF : M.Fam g F) :
    ∃ k, ∃ hk : k ∈ M.names (I ⊕ₗ Fin n), ∀ p : Fin n → M.Iter I,
      {x | F (sn p x) < x} ∈ M.imageD I → {x | F (sn p x) = app hk p} ∈ M.imageD I := by
  by_cases r : M.Rich I
  · exact image_press r hg hF
  · -- g with the new variable replaced by an earlier function: any name will do
    let q : I ⊕ₗ Fin (n+1) → ((I ⊕ₗ Fin n) ⊕ₗ Fin 1 → Ω) → Ω := fun k t =>
      join (fun i => t (Sum.inlₗ (Sum.inlₗ i))) (sn (fun k => t (Sum.inlₗ (Sum.inrₗ k))) (t (Sum.inrₗ 0))) k
    have hq (k) : q k ∈ M.names ((I ⊕ₗ Fin n) ⊕ₗ Fin 1) := by
      rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact M.coord_names _
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa [sn, q] using M.coord_names (Sum.inrₗ (0 : Fin 1) : (I ⊕ₗ Fin n) ⊕ₗ Fin 1)
        · simpa [sn, q] using M.coord_names (Sum.inlₗ (Sum.inrₗ j) : (I ⊕ₗ Fin n) ⊕ₗ Fin 1)
    obtain ⟨k, hk, -⟩ := names_press (names_subst hg hq)
    exact ⟨k, hk, fun _ _ => all_of_not_rich r _⟩

/-! `sumIso` and the image measures: not in the lane, but true. -/

variable {J : Type v} [LinearOrder J] (r : M.Rich I)

/-- The set T over (I + J) + 1, read over I + (J + 1). -/
def shift (T : Set ((I ⊕ₗ J) ⊕ₗ Fin 1 → Ω)) : Set (I ⊕ₗ (J ⊕ₗ Fin 1) → Ω) :=
  {t | put (join (fun i => t (Sum.inlₗ i)) fun j => t (Sum.inrₗ (Sum.inlₗ j))) (t (Sum.inrₗ (Sum.inrₗ 0))) ∈ T}

theorem shift_tame {T : Set ((I ⊕ₗ J) ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) : M.Tame (shift T) := by
  refine h.subst (q := fun k t => put (join (fun i => t (Sum.inlₗ i)) fun j => t (Sum.inrₗ (Sum.inlₗ j)))
    (t (Sum.inrₗ (Sum.inrₗ 0))) k) fun k => ?_
  rcases lex_cases k with ⟨k, rfl⟩ | ⟨j, rfl⟩
  · rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact M.coord_names _
    · exact M.coord_names _
  · exact M.coord_names _

theorem shift_put (T : Set ((I ⊕ₗ J) ⊕ₗ Fin 1 → Ω)) (u : J → M.Iter I) (y : M.Iter I) (s : I → Ω) :
    join s (M.vals (join u (fun _ : Fin 1 => y)) s) ∈ shift T ↔ put (join s (M.vals u s)) (M.nm y s) ∈ T := Iff.rfl

theorem shift_big {T : Set ((I ⊕ₗ J) ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) :
    (M.iterate I r).big1 (lift M (shift T)) ↔ M.big1 T := by
  refine Iff.trans ?_ (fubini r h.amen)
  refine iff_of_eq (congrArg (M.iterate I r).ae ?_)
  ext u
  let C : Set (I ⊕ₗ Fin 1 → Ω) :=
    {t | put (join (fun i => t (Sum.inlₗ i)) (M.vals u fun i => t (Sum.inlₗ i))) (t (Sum.inrₗ 0)) ∈ T}
  have hC : M.Tame C := by
    refine h.subst (q := fun k t => put (join (fun i => t (Sum.inlₗ i)) (M.vals u fun i => t (Sum.inlₗ i)))
      (t (Sum.inrₗ 0)) k) fun k => ?_
    rcases lex_cases k with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · exact names_reindex (join_names u k) (Sum.inlₗ : I → I ⊕ₗ Fin 1)
    · exact M.coord_names _
  exact mem_imageD r hC

theorem shift_mem {T : Set ((I ⊕ₗ J) ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) (p : M.Iter (I ⊕ₗ J)) :
    sumIso J r p ∈ (M.iterate I r).mem1 (lift M (shift T)) ↔ p ∈ M.mem1 T := by
  have hT : M.Tame {s : I ⊕ₗ J → Ω | put s (M.nm p s) ∈ T} := h.subst (q := fun k s => put s (M.nm p s) k) fun k => by
    rcases lex_cases k with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · exact M.coord_names _
    · exact M.nm_mem p
  refine Iff.trans ?_ (fubini r hT)
  refine ae_congr (nm_sumIso r p) fun u e => ?_
  have e : (M.iterate I r).nm (sumIso J r p) u = up (M.nm_mem p) u := e
  change M.ae {s : I → Ω | put (join s (M.vals u s)) (M.nm ((M.iterate I r).nm (sumIso J r p) u) s) ∈ T} ↔
    M.ae {s : I → Ω | put (join s (M.vals u s)) (M.nm p (join s (M.vals u s))) ∈ T}
  rw [e]
  refine ae_congr (M.nm_el (names_at (M.nm_mem p) u)) fun s e => ?_
  have e : M.nm (up (M.nm_mem p) u) s = M.nm p (join s (M.vals u s)) := e
  simp only [mem_setOf_eq, e]

/-- The isomorphism takes the image measure along I + J into the image measure along J of the iterate. -/
theorem sumIso_large {X : Set (M.Iter (I ⊕ₗ J))} (h : X ∈ M.imageD (I ⊕ₗ J)) :
    sumIso J r '' X ∈ (M.iterate I r).imageD J := by
  obtain ⟨T, hT, b, s⟩ := h
  refine ⟨_, lift_tame r (shift_tame hT), (shift_big r hT).mpr b, fun y hy => ?_⟩
  obtain ⟨p, rfl⟩ := (sumIso J r).surjective y
  exact ⟨p, s ((shift_mem r hT p).mp hy), rfl⟩

/-- On the named sets of the iterate along I + J the two measures agree. -/
theorem sumIso_large_iff (r' : (M.iterate I r).Rich J) {T : Set ((I ⊕ₗ J) ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) :
    sumIso J r '' M.mem1 T ∈ (M.iterate I r).imageD J ↔ M.mem1 T ∈ M.imageD (I ⊕ₗ J) := by
  refine ⟨fun m => ?_, sumIso_large r⟩
  have e : sumIso J r '' M.mem1 T = (M.iterate I r).mem1 (lift M (shift T)) := by
    ext y; obtain ⟨p, rfl⟩ := (sumIso J r).surjective y
    rw [shift_mem r h]
    exact (sumIso J r).injective.mem_set_image
  rw [e, mem_imageD r' (lift_tame r (shift_tame h)), shift_big r h] at m
  exact ⟨T, h, m, subset_rfl⟩

/-- `iterable_iterate` needs that I is well-ordered. -/
theorem index_wellFounded (h : Iterable.{max u v, v} (M.iterate I r)) : WellFoundedLT I := by
  have w : WellFoundedLT ((M.iterate I r).Iter PEmpty.{v+1}) := h PEmpty
  have w' : WellFoundedLT (M.Iter (I ⊕ₗ PEmpty.{v+1})) := (wellFounded_sum r).mp w
  exact ⟨(InvImage.wf (fun i : I => M.seed (Sum.inlₗ i : I ⊕ₗ PEmpty.{v+1})) w'.wf).mono fun _ _ l =>
    M.seed_strict (Sum.Lex.inl_strictMono l)⟩

end Measured
end LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart.Measured
#print axioms decide_free
#print axioms amen_free
#print axioms press_free
#print axioms sumIso_large
#print axioms sumIso_large_iff
#print axioms index_wellFounded

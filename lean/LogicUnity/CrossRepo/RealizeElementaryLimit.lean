import LogicUnity.CrossRepo.RealizeSeedLimit

/-!
# Elementary colimits and comparison

Every finite tuple is present together at some stage. Thus when the slot
limit is well-founded the factor map into any elementary cone is elementary.
The condition is necessary even if a competing family only preserves order.
-/

namespace LogicUnity.CrossRepo.RealizeOrderLimit
open MixedIter RealizeLaverLimit FactLogic SubtleOmega
open TriplesMeasureSeeds (IterUlt shift shift_seed shift_strictMono)
universe u v
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
  (d : ℕ → ℕ ↪o ℕ)


section Transfer
variable {X Y Z : Type*} [LinearOrder X] [WellFoundedLT X] [LinearOrder Y]
  [WellFoundedLT Y] [LinearOrder Z] [WellFoundedLT Z]
  {b : ℕ → X → X} {l : ℕ → X → Y}

omit [WellFoundedLT X] [WellFoundedLT Y] [LinearOrder X] [LinearOrder Y] in
theorem common_tuple (a : Compatible b l) (c : ∀ y, ∃ i x, l i x = y) (n : ℕ)
    (v : ℕ → Y) : ∃ (i : ℕ) (w : ℕ → X), ∀ k < n, l i (w k) = v k := by
  classical
  choose t x e using fun k => c (v k)
  haveI : Nonempty X := ⟨x 0⟩
  obtain ⟨i,h⟩ := (directed a).finset_le ((Finset.range n).image t)
  exact ⟨i,Function.invFun (l i) ∘ v,fun k hk => Function.invFun_eq
    (h (t k) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)) ⟨x k,e k⟩)⟩

theorem elementary_factor (a : Compatible b l) (c : ∀ y, ∃ i x, l i x = y)
    (e : ∀ i, Elementary (l i)) {G : Y → Z} (h : ∀ i, Elementary (G ∘ l i)) :
    Elementary G := by
  intro φ v
  obtain ⟨i,w,t⟩ := common_tuple a c (bd φ) v
  have p := sat_congr φ (v := l i ∘ w) (w := v) t
  have q := sat_congr φ (v := (G ∘ l i) ∘ w) (w := G ∘ v) fun k hk => congrArg G (t k hk)
  exact q.symm.trans (((h i φ w).trans (e i φ w).symm).trans p)

end Transfer

variable [WellFoundedLT Ω]

omit [WellFoundedLT Ω] in
theorem necessary {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] {g : ℕ → IterUlt U → Y}
    (a : Compatible (fun i => shifted U d i) g) (m : ∀ i, StrictMono (g i)) :
    WellFounded (Down d) :=
  ((shifted_wf U d).mp (wf_of_target (b := shifted U d) a m)).1

theorem sufficient (h : WellFounded (Down d)) : WellFoundedLT (Power U (Limit d)) :=
  (wf_exact _).mpr ⟨(wf_iff d).mpr h,inferInstance⟩

variable [WellFoundedLT (Limit d)]

theorem elementary_colimit {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
    (g : ℕ → IterUlt U → Y) (a : Compatible (fun i => shifted U d i) g)
    (m : ∀ i, Elementary (g i)) :
    ∃! G : Power U (Limit d) → Y, Elementary G ∧ ∀ i x, G (into U d i x) = g i x := by
  obtain ⟨G,⟨_,e⟩,u⟩ := into_order_colimit U d g a fun i => (m i).mono
  refine ⟨G,⟨elementary_factor (into_compatible U d) (into_full U d) (into_el U d) ?_,e⟩,
    fun T t => u T ⟨t.1.mono,t.2⟩⟩
  intro i
  rw [show G ∘ into U d i = g i from funext (e i)]
  exact m i

theorem finite_back (i : ℕ) (p : IterUlt U) (F : Finset (Power U (Limit d)))
    (low : ∀ q ∈ F, q < into U d i p) :
    ∃ r, Elementary.Copy (into U d i) F r ∧ ∀ q ∈ F, r q < p :=
  (into_el U d i).back_below p F low

theorem seed_core_at_limit (i j : ℕ) :
    ImageCore.CoreI (into U d i (TriplesMeasureSeeds.seed j)) := by
  rw [into_seed]
  exact seed_core _ _

theorem completion (i : ℕ) (p : IterUlt U) (xs us ys : List (IterUlt U)) (l : ℕ) :
    let t := into U d i
    (Answer (BelowR Fact (t p)) (xs.map t) l (us.map t) (ys.map t) ∧
      Fact (fList (xs.map t) (us.map t) (ys.map t) l) (l + us.length)) ↔
    (Answer (BelowR Fact p) xs l us ys ∧ Fact (fList xs us ys l) (l + us.length)) :=
  (into_el U d i).complete _ _ _ _ _

end LogicUnity.CrossRepo.RealizeOrderLimit

#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.necessary
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.sufficient
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.elementary_colimit
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.finite_back
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.seed_core_at_limit
#print axioms LogicUnity.CrossRepo.RealizeOrderLimit.completion

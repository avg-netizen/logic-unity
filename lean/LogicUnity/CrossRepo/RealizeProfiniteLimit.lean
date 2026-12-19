import LogicUnity.CrossRepo.RealizeProfiniteTargets

/-!
# The profinite colimit of any sequence of application endomorphisms

Take the fixed subalgebra of the tail idempotent. It is either the
whole inverse limit or one literal finite Laver table. The universal
property holds into every compact target separated by finite readings.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Filter Topology Proofs.III25 AppDyadicCritical

abbrev Part (e : Point) := {x : Point // app e x = x}

variable {e : Point}

def restrictApp (e : Point) (x y : Part e) : Part e :=
  ⟨app x.val y.val,by rw [ld,x.prop,y.prop]⟩

def retract (h : Idem e) (x : Point) : Part e :=
  ⟨app e x,by rw [←comp_app,show comp e e = e from h]⟩

theorem retract_preserves (h : Idem e) : Preserves app (restrictApp e) (retract h) :=
  fun _ _ => Subtype.ext (ld _ _ _)

theorem retract_onto (h : Idem e) (x : Part e) : retract h x.val = x :=
  Subtype.ext x.prop

theorem cont_retract (h : Idem e) : Continuous (retract h) :=
  (cont_app.comp (continuous_const.prodMk continuous_id)).subtype_mk _

instance part_compact (e : Point) : CompactSpace (Part e) :=
  isCompact_iff_compactSpace.mp (isClosed_eq
    (cont_app.comp (continuous_const.prodMk continuous_id)) continuous_id).isCompact

theorem part_separates (e : Point) : Separates (restrictApp e) := by
  intro x y h
  apply Subtype.ext
  apply separates_tables
  intro q
  let p : Reading (restrictApp e) :=
    ⟨q.val ∘ Subtype.val,q.cont.comp continuous_subtype_val,
      q.finite.subset (Set.range_comp_subset_range ..),fun _ _ _ _ a b => q.resp a b⟩
  exact h p

theorem part_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {m : Y → Y → Y} (p : Separates m) (h : Idem e)
    {G : Part e → Y} (a : Preserves (restrictApp e) m G) : Continuous G := by
  have t : Preserves app m (G ∘ retract h) := fun x y => by
    simp only [Function.comp_apply,retract_preserves h _ _,a _ _]
  have b : G = (G ∘ retract h) ∘ Subtype.val :=
    funext fun x => (congrArg G (retract_onto h x)).symm
  rw [b]
  exact (p.continuous t).comp continuous_subtype_val

variable (f : ℕ → Point)

noncomputable def canonicalLeg (i : ℕ) (x : Point) : Part (cutoff f) :=
  ⟨Legs f i x,through_cutoff f i x⟩

theorem canonical_preserves (i : ℕ) :
    Preserves app (restrictApp (cutoff f)) (canonicalLeg f i) :=
  fun _ _ => Subtype.ext (ld _ _ _)

theorem canonical_compatible : Compatible (Bonds f) (canonicalLeg f) :=
  fun i x => Subtype.ext (legs_compatible f i x)

theorem profinite_colimit {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {m : Y → Y → Y} (p : Separates m)
    (a : ℕ → Point → Y) (c : Compatible (Bonds f) a) (h : ∀ i, Preserves app m (a i)) :
    ∃! G : Part (cutoff f) → Y, Preserves (restrictApp (cutoff f)) m G ∧
      ∀ i x, G (canonicalLeg f i x) = a i x := by
  obtain ⟨g,⟨b,u,_⟩,unique⟩ := canonical_map p c h
  refine ⟨fun x => g x.val,⟨fun _ _ => b _ _,u⟩,?_⟩
  rintro H ⟨v,w⟩
  let P := retract (cutoff_idem f)
  have r : Preserves app (restrictApp (cutoff f)) P := retract_preserves _
  have z (x) : P (app (cutoff f) x) = P x := retract_onto _ (P x)
  have q : H ∘ P = g := by
    apply unique
    refine ⟨fun x y => ?_,fun i x => ?_,fun x => congrArg H (z x)⟩
    · simp only [Function.comp_apply,r _ _,v _ _]
    · have t : P (Legs f i x) = canonicalLeg f i x := retract_onto _ (canonicalLeg f i x)
      exact (congrArg H t).trans (w _ _)
  exact funext fun x => (congrArg H (retract_onto (cutoff_idem f) x)).symm.trans (congrFun q x.val)

/-- When all levels are eventually fixed, the original compact algebra
itself has the universal property, including for singular legs. -/
theorem profinite_full (t : Tendsto f atTop (𝓝 top))
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {m : Y → Y → Y} (p : Separates m)
    (a : ℕ → Point → Y) (c : Compatible (Bonds f) a) (h : ∀ i, Preserves app m (a i)) :
    ∃! G : Point → Y, Preserves app m G ∧ ∀ i x, G (Legs f i x) = a i x := by
  simpa only [(full_iff f).mpr t,top_app,implies_true,and_true] using canonical_map p c h

abbrev Cell (k : ℕ) := Set.Icc (1:ℕ) (2^k)

def finiteApp (k : ℕ) (x y : Cell k) : Cell k :=
  have r := value_range x.prop.1 x.prop.2 y.prop.1 y.prop.2
  ⟨_,r.1,r.2.1⟩

def cellEquiv (k : ℕ) : Part (edge k) ≃ₜ Cell k where
  toFun x := ⟨x.val.val k,range x.val k⟩
  invFun a := retract (idem_edge k) (word (shiftWord (a.val-1)))
  left_inv x := by
    apply Subtype.ext
    have h : (word (shiftWord (x.val.val k-1))).val k = x.val.val k := sample_eq _ le_rfl
    exact ((edge_test _ _ k).mpr h).trans x.prop
  right_inv a := Subtype.ext ((edge_apply_early _ (le_refl k)).trans
    (numeral_at a.prop.1 a.prop.2))
  continuous_toFun := ((cont_read k).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := continuous_of_discreteTopology

theorem cell_preserves (k : ℕ) :
    Preserves (restrictApp (edge k)) (finiteApp k) (cellEquiv k) :=
  fun _ _ => Subtype.ext rfl

theorem finite_iff (k : ℕ) :
    cutoff f = edge k ↔
      (∀ᶠ i in atTop, (f i).val k = 2^k) ∧ ¬ (∀ᶠ i in atTop, (f i).val (k+1) = 2^(k+1)) := by
  rw [←cutoff_at,←cutoff_at]
  rcases (idempotents _).mp (cutoff_idem f) with e|⟨l,e⟩
  · rw [e,iff_false_intro (Ne.symm (edge_at k).ne)]
    exact iff_of_false id (fun h => h.2 rfl)
  · rw [e,edge_inj,edge_at,edge_at]
    omega

theorem eventual_edge {k : ℕ} (h : cutoff f = edge k) :
    ∀ᶠ i in atTop, infinity f i = edge k := by
  have t := tends_iff_reads.mp (infinity_cone f).tends k
  filter_upwards [t] with i a
  have q : (infinity f i).val k = 2^k :=
    a.trans ((congrArg (fun p : Point => p.val k) h).trans ((edge_at _ _).mpr le_rfl))
  have b := cutoff_leg f i
  rw [h] at b
  exact b.symm.trans ((stabilizer _ _).mpr (ext _ _ (fun n => by
    change _ = 2^n
    rw [app_top_iff,width_edge]
    exact earlier _ top (min_le_right _ _) q)))

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.part_separates
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.profinite_colimit
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.profinite_full
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.cell_preserves
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.eventual_edge

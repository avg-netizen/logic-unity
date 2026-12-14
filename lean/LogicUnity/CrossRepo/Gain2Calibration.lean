import LogicUnity.CrossRepo.DeepForestPointer

/-! Calibration of the pair's operator `OM` (draft `I1-GAIN2-CALIBRATION-draft.md`).

`F₀` enumerates the closed ordinals (`DeepForestPointer.Closed`: epsilon numbers fixed by
every depth below themselves over the scale `ω^·`). Then:

* `calibrates_F0 : Calibrates F₀ (Delta OM)`;
* `F0_zero : F₀ 0 = longMinimum 1`;
* `lit_S_eq_supE : lit S OM 0 = supE S OM 0` (S the small Veblen ordinal);
* `deepStem_S_eq : deepStem S Delta 0 OM 0 = D S F₀ 0`, the least positive common fixed
  point of the depths `D i F₀`, `i < S`;
* `bound_eq : ω^ω^(deepStem S Delta 0 OM 0) = D S F₀ 0`;
* position: `L(1) = F₀ 0 < D S F₀ 0`, and `D S F₀ 0` is below every epsilon number fixed
  by every depth over `F₀` below itself (the closed points of the next type). -/
namespace LogicUnity.CrossRepo.Gain2Calibration

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepStem DeepCalibration
open LogicUnity.CrossRepo.DeepForestPointer (OM lt_OM closed_next OM_lt_closed OM_least)
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- The closed ordinals. -/
def C : Set O := {z | DeepForestPointer.Closed z}

theorem closed_pos {z : O} (hz : DeepForestPointer.Closed z) : 0 < z := by
  rcases eq_or_ne z 0 with rfl|h
  · have := hz.1; simp at this
  · exact pos_iff_ne_zero.2 h

theorem C_unbounded : ¬ BddAbove C := by
  rintro ⟨b,hb⟩
  have h := (closed_next b).1
  exact (hb h.2).not_gt h.1

/-- A normal function fixing every element of `t` above `δ` fixes `sSup t`. -/
theorem fixed_sSup {h : O → O} (hh : Order.IsNormal h) {t : Set O} {δ : O}
    (ne : t.Nonempty) (bdd : BddAbove t) (hδ : δ<sSup t)
    (fix : ∀ z∈t,δ<z → h z = z) : h (sSup t) = sSup t := by
  haveI : Nonempty t := ne.to_subtype
  obtain ⟨w,wt,δw⟩ := (lt_csSup_iff bdd ne).1 hδ
  apply le_antisymm _ hh.strictMono.le_apply
  rw [sSup_eq_iSup',hh.map_iSup (by rwa [Subtype.range_coe])]
  apply Ordinal.iSup_le
  rintro ⟨z,zt⟩
  rcases le_total z w with zw|wz
  · exact (hh.monotone zw).trans ((fix w wt δw).le.trans
      ((le_csSup bdd wt).trans (sSup_eq_iSup' (s:=t)).le))
  · exact (fix z zt (δw.trans_le wz)).le.trans ((le_csSup bdd zt).trans (sSup_eq_iSup' (s:=t)).le)

theorem C_sSup : ∀ t ⊆ C,t.Nonempty → BddAbove t → sSup t ∈ C := by
  intro t ht ne bdd
  obtain ⟨z0,z0t⟩ := ne
  have pos : 0<sSup t := (closed_pos (ht z0t)).trans_le (le_csSup bdd z0t)
  refine ⟨fixed_sSup (isNormal_opow one_lt_omega0) ⟨z0,z0t⟩ bdd pos
    (fun z zt _ => (ht zt).1),fun δ hδ => ?_⟩
  exact fixed_sSup ((good_depth δ).cal (calibrates 0)).normal ⟨z0,z0t⟩ bdd hδ
    (fun z zt dz => (ht zt).2 δ dz)

/-- The normal enumeration of the closed ordinals. -/
noncomputable def F0 : O → O := enumOrd C

theorem F0_normal : Order.IsNormal F0 := isNormal_enumOrd C_sSup C_unbounded

theorem mem_range_F0 (z : O) : z∈Set.range F0 ↔ DeepForestPointer.Closed z := by
  unfold F0; rw [range_enumOrd C_unbounded]; rfl

theorem F0_zero : F0 0 = longMinimum 1 := by
  unfold F0; rw [enumOrd_zero]
  exact longMinimum_one_depths.csInf_eq

/-- The next closed ordinal, `Hier OM 1`, is the next-range function of `F₀`. -/
theorem nextRange_F0 : NextRange F0 (Hier OM 1) := by
  intro s
  have h := closed_next s
  refine ⟨⟨h.1.1,(mem_range_F0 _).2 h.1.2⟩,?_⟩
  rintro z ⟨sz,hz⟩
  exact h.2 ⟨sz,(mem_range_F0 z).1 hz⟩

theorem step_F0 (β : O) : Hier OM 1 (F0 β) = F0 (β+1) := range_step F0_normal nextRange_F0 β

private theorem expH1 : ∀ x,x<Hier OM 1 x := fun x => (closed_next x).1.1

private theorem le_tower (x : O) : x ≤ ω^ω^x :=
  (right_le_opow _ one_lt_omega0).trans
    ((isNormal_opow one_lt_omega0).monotone (right_le_opow _ one_lt_omega0))

/-- The marker over `OM`, at a positive point, in the coordinates of `F₀`. -/
theorem delta_form {x : O} (hx : 1 ≤ x) :
    ∃ b,F0 b = Hier OM 1 x ∧ Delta OM x = F0 (b+ω^ω^x) := by
  obtain ⟨b,hb⟩ := (nextRange_F0 x).1.2
  refine ⟨b,hb,?_⟩
  have inf : ω ≤ (ω:O)^x := by
    simpa only [opow_one] using opow_le_opow_right omega0_pos hx
  have one : (1:O) ≤ ω^x := Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)
  have e : Hier OM (ω^x) x = Hier (Hier OM 1) (ω^x) x := by
    rw [Hier_add lt_OM 1 (ω^x) x,one_add_of_omega0_le inf]
  change Hier OM (ω^x) x = _
  rw [e,← Hier_absorb expH1 _ one x,← hb]
  exact Hier_closed _ F0_normal step_F0 _ _

theorem delta_zero : Delta OM 0 = Hier OM 1 0 := by
  change Hier OM (ω^(0:O)) 0 = _
  rw [opow_zero]

/-- **The calibration of the pair's operator (Gemini memo, claim 3).** -/
theorem calibrates_F0 : Calibrates F0 (Delta OM) := by
  have pos : 0<F0 0 := closed_pos ((mem_range_F0 _).1 ⟨0,rfl⟩)
  have eps : ∀ θ,F0 θ = θ → ω^θ = θ := fun θ h => ((mem_range_F0 θ).1 ⟨θ,h⟩).1
  have expD : ∀ x,x<Delta OM x := fun x => lt_Hier lt_OM _ _
  -- the next closed ordinal stays below every fixed point of `F₀`
  have below : ∀ θ,F0 θ = θ → ∀ x<θ,Hier OM 1 x<θ := by
    intro θ hθ x hx
    have lθ : IsSuccLimit θ := epsilon_is_limit (eps θ hθ)
    have hx' : x<F0 θ := hx.trans_eq hθ.symm
    obtain ⟨β,βθ,xβ⟩ := (F0_normal.lt_iff_exists_lt lθ).1 hx'
    exact ((nextRange_F0 x).2 ⟨xβ,⟨β,rfl⟩⟩).trans_lt
      ((F0_normal.strictMono βθ).trans_eq hθ)
  refine ⟨F0_normal,pos,eps,expD,fun t => ?_⟩
  have H := Relative.lfp_of_bounds (f := F0) F0_normal (o := 0) expD
    (fun x hx => ?_) (fun θ hθ x hx => ?_) t
  · simpa only [veblenWith_zero] using H
  · rw [veblenWith_zero]
    obtain ⟨b,_,e⟩ := delta_form hx
    rw [e]
    exact F0_normal.monotone ((le_tower x).trans le_add_self)
  · rw [veblenWith_zero] at hθ
    rcases eq_or_ne x 0 with rfl|x0
    · rw [delta_zero]; exact below θ hθ 0 hx
    · obtain ⟨b,hb,e⟩ := delta_form (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 x0))
      rw [e]
      have ep := eps θ hθ
      have bθ : b<θ := by
        have h := below θ hθ x hx
        rw [← hb] at h
        exact F0_normal.strictMono.lt_iff_lt.1 (h.trans_eq hθ.symm)
      have pw {y : O} (hy : y<θ) : ω^y<θ :=
        ((isNormal_opow one_lt_omega0).strictMono hy).trans_eq ep
      have prin : IsPrincipal (·+·) θ := by rw [← ep]; exact isPrincipal_add_omega0_opow _
      exact (F0_normal.strictMono (prin bθ (pw (pw hx)))).trans_eq hθ

/-! ### The small Veblen ordinal is `OM 0` -/

private noncomputable abbrev S := smallVeblenOrdinal

theorem OM_zero : OM 0 = S := by
  change supE (ω^ω^(0:O)) (action 0) 0 = _
  rw [opow_zero,opow_one,supE_omega (calibrates 0)]
  exact ForeignItemValue.supB_zero

theorem S_eps : (ω:O)^S = S := by
  have h := (OM_least 0).1.2 0 (opow_pos _ omega0_pos)
  rw [OM_zero] at h
  exact ((good_depth 0).cal (calibrates 0)).epsilon _ h

theorem S_limit : IsSuccLimit S := epsilon_is_limit S_eps

theorem S_one : (1:O) ≤ S := (Ordinal.one_lt_of_isSuccLimit S_limit).le

/-! ### The bound in the coordinates of `F₀` -/

theorem lit_S_eq_supE : lit S OM 0 = supE S OM 0 := by
  rw [← lit_delta S S_one OM lt_OM,(lit_E S calibrates_F0).2 S_limit,supE_delta lt_OM]

theorem supE_S_eq : supE S (Delta OM) 0 = D S F0 0 := by
  have h := supE_least_common calibrates_F0 S_limit 0
  have cS := (good_depth S).cal calibrates_F0
  have mem := (range_limit S_limit calibrates_F0 (D S F0 0)).1 ⟨0,rfl⟩
  apply le_antisymm (h.2 ⟨cS.positive,mem⟩)
  obtain ⟨b,hb⟩ := (range_limit S_limit calibrates_F0 _).2 h.1.2
  exact hb ▸ cS.normal.monotone zero_le

/-- **The deep stem of `block` at 0 is the depth-`S` enumerator over `F₀` at 0.** -/
theorem deepStem_S_eq : deepStem S Delta 0 OM 0 = D S F0 0 := by
  rw [← lit_zero,deepStem_lit S 0 lt_OM,zero_add,S_eps,lit_S_eq_supE,← supE_delta lt_OM,
    supE_S_eq]

theorem D_S_least :
    IsLeast {z : O | 0<z ∧ ∀ i<S,D i F0 z = z} (D S F0 0) := by
  rw [← supE_S_eq]; exact supE_least_common calibrates_F0 S_limit 0

theorem S_pos : (0:O)<S := pos_iff_ne_zero.2 S_limit.ne_bot

theorem F0_fixed_D : F0 (D S F0 0) = D S F0 0 :=
  (good_depth 0).down calibrates_F0 _
    ((range_limit S_limit calibrates_F0 _).1 ⟨0,rfl⟩ 0 S_pos)

theorem D_S_eps : (ω:O)^(D S F0 0) = D S F0 0 :=
  calibrates_F0.epsilon _ F0_fixed_D

/-- **A-R1005's lower bound for gain 2, in closed form.** -/
theorem bound_eq : (ω:O)^(ω:O)^(deepStem S Delta 0 OM 0) = D S F0 0 := by
  rw [deepStem_S_eq,D_S_eps,D_S_eps]

/-! ### Position -/

theorem long_lt_D_S : longMinimum 1<D S F0 0 := by
  rw [← F0_zero]
  exact (F0_normal.strictMono D_S_least.1.1).trans_eq F0_fixed_D

/-- Closed points of the next type: epsilon numbers fixed by every depth over `F₀` below
themselves. `D S F₀ 0` lies strictly below each of them. -/
def Closed1 (z : O) : Prop := (ω:O)^z = z ∧ ∀ δ<z,D δ F0 z = z

theorem D_S_lt_closed1 {z : O} (hz : Closed1 z) : D S F0 0<z := by
  have zpos : 0<z := Proofs.N61.epsilon_pos hz.1
  have Fz : F0 z = z := (good_depth 0).down calibrates_F0 z (hz.2 0 zpos)
  have cl : DeepForestPointer.Closed z := (mem_range_F0 z).1 ⟨z,Fz⟩
  have Sz : S<z := OM_zero ▸ OM_lt_closed cl zpos
  have cS := (good_depth S).cal calibrates_F0
  exact (cS.normal.strictMono zpos).trans_eq (hz.2 S Sz)

end LogicUnity.CrossRepo.Gain2Calibration

#print axioms LogicUnity.CrossRepo.Gain2Calibration.calibrates_F0
#print axioms LogicUnity.CrossRepo.Gain2Calibration.F0_zero
#print axioms LogicUnity.CrossRepo.Gain2Calibration.lit_S_eq_supE
#print axioms LogicUnity.CrossRepo.Gain2Calibration.deepStem_S_eq
#print axioms LogicUnity.CrossRepo.Gain2Calibration.bound_eq
#print axioms LogicUnity.CrossRepo.Gain2Calibration.long_lt_D_S
#print axioms LogicUnity.CrossRepo.Gain2Calibration.D_S_lt_closed1

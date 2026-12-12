import LogicUnity.Lanes.AstraC4.TernaryKernel

/-! The common inner image line in the incident kernel-plane case. -/

namespace LogicUnity.Lanes.AstraC4
open Module
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem restrict_map_subtype (W : Submodule ℝ V) (P : Submodule ℝ W)
    (M : Module.End ℝ V) (h : W.map M ≤ W) :
    (P.map (ternaryRestrict W M h)).map W.subtype = (P.map W.subtype).map M := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

private theorem line_map_onto {Z : Submodule ℝ V} (dimZ : finrank ℝ Z = 1)
    {M : Module.End ℝ V} (h : Z.map M ≤ Z) (hn : ¬ Z ≤ M.ker) : Z.map M = Z :=
  Submodule.eq_of_le_of_finrank_le h (by
    rw [dimZ, Submodule.one_le_finrank_iff]
    intro hz
    apply hn
    intro x hx
    have h : M x ∈ Z.map M := Submodule.mem_map_of_mem hx
    rwa [hz, Submodule.mem_bot] at h)

private theorem restrict_bijective {S : Submodule ℝ V} (M : Module.End ℝ V)
    (onto : S.map M = S) : Function.Bijective (ternaryRestrict S M onto.le) := by
  have surj : Function.Surjective (ternaryRestrict S M onto.le) := by
    intro v
    have hv : (v : V) ∈ S.map M := by rw [onto]; exact v.property
    obtain ⟨x, hx, he⟩ := hv
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr surj, surj⟩

private theorem line_radix_equal {F T A B C : Module.End ℝ V} (dimV : finrank ℝ V = 1)
    (rel : LinearRadix F T A B C) (uf : IsUnit F) (ut : IsUnit T) (ua : IsUnit A) :
    F = T ∧ A = B ∧ A = C := by
  have comm (P Q : Module.End ℝ V) : P * Q = Q * P := by
    obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one dimV P
    apply LinearMap.ext
    intro x
    simp [ha, Module.End.mul_apply]
  have hab := ut.mul_right_cancel ((comm A T).trans rel.t0)
  have hac := uf.mul_left_cancel (rel.f2.trans ((congrArg (· * F) hab.symm).trans (comm A F)))
  exact ⟨ua.mul_left_cancel ((comm A F).trans ((congrArg (F * ·) hab).trans rel.f1)), hab, hac.symm⟩

/-- For a kernel line contained in the ternary image plane, the second image
is a common binary-invariant line. If it escapes the kernel, all five digits
map it onto itself, with identical binary actions and identical ternary actions. -/
theorem ternary_inner_line_geometry {F T A B C : Module.End ℝ V} (hV : finrank ℝ V = 3)
    (rel : LinearRadix F T A B C) (bf : Function.Bijective F) (bt : Function.Bijective T)
    (hA : finrank ℝ A.range = 2) (incident : A.ker ≤ A.range)
    (escapes : ¬ A.range.map A ≤ A.ker) :
    let W := A.range
    let Z := W.map A
    finrank ℝ Z = 1 ∧ W.map B = Z ∧ W.map C = Z ∧
      Z.map F = Z ∧ Z.map T = Z ∧ Z.map A = Z ∧ Z.map B = Z ∧ Z.map C = Z ∧
      ∀ z ∈ Z, F z = T z ∧ A z = B z ∧ A z = C z := by
  let W := A.range
  let Z := W.map A
  obtain ⟨dimL,kB,kC,-,-,imB,imC,fw,tw⟩ := ternary_kernel_geometry hV rel bf bt hA
  have aw : W.map A ≤ W := LinearMap.map_le_range
  have bw : W.map B ≤ W := LinearMap.map_le_range.trans imB.le
  have cw : W.map C ≤ W := LinearMap.map_le_range.trans imC.le
  let aW := ternaryRestrict W A aw
  let Y := aW.range
  have liftY : Y.map W.subtype = Z := ternaryRestrict_range W A aw
  have dimZ : finrank ℝ Z = 1 := by
    have hk := (W.equivSubtypeMap aW.ker).finrank_eq
    rw [ternaryRestrict_ker, inf_eq_right.mpr incident, dimL] at hk
    have hr := (W.equivSubtypeMap Y).finrank_eq
    rw [liftY] at hr
    have hn := aW.finrank_range_add_finrank_ker
    change finrank ℝ Y + finrank ℝ aW.ker = finrank ℝ W at hn
    change finrank ℝ W = 2 at hA
    omega
  have relW := rel.restrict W fw.le tw.le aw bw cw
  obtain ⟨byW,cyW,fyW,tyW⟩ := relW.common_image (restrict_bijective F fw) (restrict_bijective T tw)
  have bz : W.map B = Z := by rw [← ternaryRestrict_range W B bw, byW, liftY]
  have cz : W.map C = Z := by rw [← ternaryRestrict_range W C cw, cyW, liftY]
  have fz : Z.map F = Z := by
    rw [← liftY, ← restrict_map_subtype W Y F fw.le, fyW]
  have tz : Z.map T = Z := by
    rw [← liftY, ← restrict_map_subtype W Y T tw.le, tyW]
  have az := line_map_onto dimZ (Submodule.map_mono (f := A) aw) escapes
  have bz' := line_map_onto dimZ ((Submodule.map_mono (f := B) aw).trans bz.le) (kB ▸ escapes)
  have cz' := line_map_onto dimZ ((Submodule.map_mono (f := C) aw).trans cz.le) (kC ▸ escapes)
  have relZ := rel.restrict Z fz.le tz.le az.le bz'.le cz'.le
  obtain ⟨ft,ab,ac⟩ := line_radix_equal dimZ relZ
    ((Module.End.isUnit_iff _).mpr (restrict_bijective F fz))
    ((Module.End.isUnit_iff _).mpr (restrict_bijective T tz))
    ((Module.End.isUnit_iff _).mpr (restrict_bijective A az))
  refine ⟨dimZ,bz,cz,fz,tz,az,bz',cz',fun z hz => ?_⟩
  exact ⟨congrArg Subtype.val (LinearMap.congr_fun ft ⟨z,hz⟩),
    congrArg Subtype.val (LinearMap.congr_fun ab ⟨z,hz⟩),
    congrArg Subtype.val (LinearMap.congr_fun ac ⟨z,hz⟩)⟩

private theorem hyperplane_scalar (W : Submodule ℝ V) (dimQ : finrank ℝ (V ⧸ W) = 1)
    (M : Module.End ℝ V) (onto : Function.Surjective M) (inv : W.map M ≤ W) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ x, M x - a • x ∈ W := by
  let Q := W.mapQ W M (Submodule.map_le_iff_le_comap.mp inv)
  obtain ⟨a,ha,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one dimQ Q
  have hs (x : V) : W.mkQ (M x) = a • W.mkQ x := by
    change Q (W.mkQ x) = _
    simp [ha]
  refine ⟨a,?_,fun x => (Submodule.Quotient.mk_eq_zero W).mp ?_⟩
  · intro h
    have all : W = ⊤ := top_unique (fun x _ => by
      obtain ⟨y,rfl⟩ := onto x
      apply (Submodule.Quotient.mk_eq_zero W).mp
      simpa [h] using hs y)
    have count := W.finrank_quotient_add_finrank
    rw [all,finrank_top] at count
    rw [all] at dimQ
    omega
  · change W.mkQ (M x - a • x) = 0
    rw [map_sub,hs,map_smul,sub_self]

/-- In the incident case the binary difference takes the whole space into the
ternary image plane and vanishes on that plane. The first and last radix
identities identify the quotient scalars with the scalars on the image plane
modulo the inner line. The middle identities then identify the two scalars. -/
theorem ternary_inner_binary_descent {F T A B C : Module.End ℝ V} (hV : finrank ℝ V = 3)
    (rel : LinearRadix F T A B C) (bf : Function.Bijective F) (bt : Function.Bijective T)
    (hA : finrank ℝ A.range = 2) (incident : A.ker ≤ A.range)
    (escapes : ¬ A.range.map A ≤ A.ker) :
    (∀ x, T x - F x ∈ A.range) ∧ (∀ x ∈ A.range, T x = F x) := by
  let W := A.range
  let L := A.ker
  let Z := W.map A
  have zw : Z ≤ W := LinearMap.map_le_range
  obtain ⟨dimL,-,-,fl,tl,imB,imC,fw,tw⟩ := ternary_kernel_geometry hV rel bf bt hA
  obtain ⟨dimZ,bz,cz,-,-,-,-,-,onZ⟩ := ternary_inner_line_geometry hV rel bf bt hA incident escapes
  have dimW : finrank ℝ W = 2 := hA
  have dimQ : finrank ℝ (V ⧸ W) = 1 := by
    have := W.finrank_quotient_add_finrank
    omega
  obtain ⟨f,_,hf⟩ := hyperplane_scalar W dimQ F bf.2 fw.le
  obtain ⟨t,ht0,ht⟩ := hyperplane_scalar W dimQ T bt.2 tw.le
  let q := Z.mkQ
  have right (D M : Module.End ℝ V) (a : ℝ) (hd : W.map D ≤ Z)
      (hm : ∀ x, M x - a • x ∈ W) (x : V) : q (D (M x)) = a • q (D x) := by
    have mem := hd (Submodule.mem_map_of_mem (hm x))
    have e := (Submodule.Quotient.mk_eq_zero Z).mpr mem
    change q (D (M x - a • x)) = 0 at e
    simpa only [map_sub,map_smul,sub_eq_zero] using e
  have leftF (y : V) (hy : y ∈ W) : q (F y) = f • q y := by
    obtain ⟨x,rfl⟩ := hy
    have e : F (A x) = A (F x) := LinearMap.congr_fun rel.f0 x
    rw [e, right A F f le_rfl hf]
  have leftT (y : V) (hy : y ∈ W) : q (T y) = t • q y := by
    obtain ⟨x,rfl⟩ : y ∈ C.range := imC ▸ hy
    have e : T (C x) = C (T x) := LinearMap.congr_fun rel.t2 x
    rw [e, right C T t cz.le ht]
  have ab (x : V) : q (A x) = q (B x) := by
    have e : T (A x) = B (T x) := LinearMap.congr_fun rel.t0 x
    have e' := congrArg q e
    rw [leftT _ (LinearMap.mem_range_self _ _), right B T t bz.le ht] at e'
    exact (smul_right_injective _ ht0) e'
  have eqft : f = t := by
    have hproper : ¬ W ≤ Z := by
      intro h
      have := Submodule.finrank_mono h
      change finrank ℝ Z = 1 at dimZ
      omega
    obtain ⟨y,hy,hn⟩ := Set.not_subset.mp hproper
    obtain ⟨x,rfl⟩ := hy
    have e : F (B x) = A (T x) := LinearMap.congr_fun rel.f1 x
    have e' := congrArg q e
    rw [leftF _ (imB.le (LinearMap.mem_range_self B x)), right A T t le_rfl ht, ← ab] at e'
    exact smul_left_injective ℝ (fun h => hn ((Submodule.Quotient.mk_eq_zero Z).mp h)) e'
  subst t
  have dz (x : V) (hx : x ∈ W) : T x - F x ∈ Z := by
    apply (Submodule.Quotient.mk_eq_zero Z).mp
    change q (T x - F x) = 0
    rw [map_sub,leftF _ hx,leftT _ hx,sub_self]
  have disj : Z ⊓ L = ⊥ := by
    by_contra hn
    have le := Submodule.one_le_finrank_iff.mpr hn
    have eq : Z ⊓ L = Z := Submodule.eq_of_le_of_finrank_le inf_le_left (dimZ ▸ le)
    change ¬ Z ≤ L at escapes
    exact escapes (eq ▸ inf_le_right)
  have split : Z ⊔ L = W := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le zw incident)
    have count := Z.finrank_sup_add_finrank_inf_eq L
    rw [disj,finrank_bot,add_zero,dimZ,dimL] at count
    change finrank ℝ W ≤ finrank ℝ ↥(Z ⊔ L)
    omega
  change (∀ x, T x - F x ∈ W) ∧ (∀ x ∈ W, T x = F x)
  refine ⟨fun x => ?_,fun x hx => ?_⟩
  · simpa using W.sub_mem (ht x) (hf x)
  · obtain ⟨z,hz,l,hl,rfl⟩ := Submodule.mem_sup.mp (split ▸ hx)
    have fl' : F l ∈ L := fl.le (Submodule.mem_map_of_mem hl)
    have tl' : T l ∈ L := tl.le (Submodule.mem_map_of_mem hl)
    have dl : T l - F l ∈ Z ⊓ L := ⟨dz l (incident hl),L.sub_mem tl' fl'⟩
    rw [disj,Submodule.mem_bot,sub_eq_zero] at dl
    rw [map_add,map_add,dl,(onZ z hz).1]

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.ternary_inner_line_geometry
#print axioms LogicUnity.Lanes.AstraC4.ternary_inner_binary_descent

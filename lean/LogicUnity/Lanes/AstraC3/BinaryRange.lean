import LogicUnity.Lanes.AstraC3.StableRange

namespace LogicUnity.Lanes.AstraC3
open Matrix LogicUnity.Lanes.AstraC2
noncomputable section

private theorem mulVec_inj {M : Block} (h : M.det ≠ 0) : Function.Injective M.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

/-- With both binary digits invertible the three ternary images coincide, also on
every common invariant subspace. At each image step both binary digits remain onto. -/
theorem ternary_image_step {F T A B C : Block} (rel : RadixRelations F T A B C)
    (hf : F.det ≠ 0) {U : Submodule ℝ V4}
    (uf : acts F U) (ut : acts T U) :
    let W := imageStep A U
    acts F W ∧ acts T W ∧ (∀ v ∈ U, B *ᵥ v ∈ W) ∧ (∀ v ∈ U, C *ᵥ v ∈ W) := by
  let W := imageStep A U
  have astep (v) (hv : v ∈ U) : A *ᵥ v ∈ W := ⟨v,hv,rfl⟩
  have fw : acts F W := by
    rintro _ ⟨w,hw,rfl⟩
    change F *ᵥ A *ᵥ w ∈ W
    rw [mulVec_mulVec,rel.f0,← mulVec_mulVec]
    exact astep _ (uf _ hw)
  have inv (v) (hv : F *ᵥ v ∈ W) : v ∈ W := by
    obtain ⟨w,hw,he⟩ := onto_of_acts (mulVec_inj hf) fw _ hv
    exact (mulVec_inj hf he) ▸ hw
  have bstep (v) (hv : v ∈ U) : B *ᵥ v ∈ W := by
    apply inv
    rw [mulVec_mulVec,rel.f1,← mulVec_mulVec]
    exact astep _ (ut _ hv)
  refine ⟨fw,?_,bstep,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    change T *ᵥ A *ᵥ w ∈ W
    rw [mulVec_mulVec,rel.t0,← mulVec_mulVec]
    exact bstep _ (ut _ hw)
  · intro v hv
    apply inv
    rw [mulVec_mulVec,rel.f2,← mulVec_mulVec]
    exact bstep _ (uf _ hv)

theorem ternary_filtration {F T A B C : Block} (rel : RadixRelations F T A B C)
    (hf : F.det ≠ 0) (n : ℕ) :
    let U := filtration A n
    acts F U ∧ acts T U ∧ acts A U ∧ acts B U ∧ acts C U ∧
    (∀ v ∈ U, B *ᵥ v ∈ filtration A (n+1)) ∧ (∀ v ∈ U, C *ᵥ v ∈ filtration A (n+1)) := by
  have inv (n : ℕ) : acts F (filtration A n) ∧ acts T (filtration A n) ∧ acts A (filtration A n) := by
    induction n with
    | zero => exact ⟨fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial⟩
    | succ n ih =>
      obtain ⟨fw,tw,_,_⟩ := ternary_image_step rel hf ih.1 ih.2.1
      exact ⟨fw,tw,fun v hv => ⟨v,by obtain ⟨w,hw,rfl⟩ := hv; exact ih.2.2 _ hw,rfl⟩⟩
  obtain ⟨uf,ut,ua⟩ := inv n
  obtain ⟨_,_,bs,cs⟩ := ternary_image_step rel hf uf ut
  have dec : filtration A (n+1) ≤ filtration A n := by
    rintro v ⟨w,hw,rfl⟩; exact ua _ hw
  exact ⟨uf,ut,ua,fun v hv => dec (bs v hv),fun v hv => dec (cs v hv),bs,cs⟩

/-- Extend a regular restriction to four states with a freely chosen scalar on the complement. -/
theorem regular_witness {F T A B C : Block} (rel : RadixRelations F T A B C)
    (U : Submodule ℝ V4) (uf : acts F U) (ut : acts T U) (ua : acts A U) (ub : acts B U) (uc : acts C U)
    (iF : ∀ v ∈ U, F *ᵥ v = 0 → v = 0) (iT : ∀ v ∈ U, T *ᵥ v = 0 → v = 0)
    (ia : ∀ v ∈ U, A *ᵥ v = 0 → v = 0) (tr : F.trace ≠ 0) :
    ∃ f X : Block, X*f = f*X^2 ∧ (X-1)^4 = 0 ∧ acts (X-1) U ∧
      (∀ v ∈ U, f *ᵥ v = F *ᵥ v) ∧ (∀ v ∈ U, (f*X) *ᵥ v = T *ᵥ v) := by
  obtain ⟨P,pm,pid,pnz⟩ := projection_data U
  obtain ⟨mul,act,det⟩ := extension_rules P pm pid
  obtain ⟨z,hz,htrace⟩ : ∃ z : ℝ, z ≠ 0 ∧ (extend P F z).trace ≠ 0 := by
    by_cases h : U = ⊤
    · have oneP : P = 1 := by
        apply Matrix.mulVec_injective
        funext x
        rw [Matrix.one_mulVec,pid _ (h ▸ Submodule.mem_top)]
      exact ⟨1,one_ne_zero,by simpa [extend,oneP] using tr⟩
    · by_cases h1 : (extend P F 1).trace = 0
      · refine ⟨2,by norm_num,?_⟩
        intro h2
        simp only [extend,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at h1 h2
        exact pnz h (by linarith)
      · exact ⟨1,one_ne_zero,h1⟩
  let f := extend P F z
  let t := extend P T z
  let a := extend P A 1
  let b := extend P B 1
  let c := extend P C 1
  have eq : RadixRelations f t a b c := by
    constructor <;> dsimp only [f,t,a,b,c] <;>
      simp only [mul _ _ _ _ uf, mul _ _ _ _ ut, mul _ _ _ _ ua, mul _ _ _ _ ub, mul _ _ _ _ uc,
        rel.f0,rel.f1,rel.f2,rel.t0,rel.t1,rel.t2,one_mul,mul_one]
  have ef : f.det ≠ 0 := det _ _ hz uf iF
  have et : t.det ≠ 0 := det _ _ hz ut iT
  have ea : a.det ≠ 0 := det _ _ one_ne_zero ua ia
  have eb : b.det ≠ 0 := by
    have e := congrArg Matrix.det eq.f1
    rw [Matrix.det_mul,Matrix.det_mul] at e
    exact fun h => (mul_ne_zero ea et) (by rw [← e,h,mul_zero])
  obtain ⟨X,xd,tx,_,_,h2,h3⟩ := radix_translation eq ef eb
  have un := translation_unipotent xd ef ea htrace h2 h3
  have af : acts f U := fun v hv => (act F z v hv) ▸ uf v hv
  have ax : acts X U := by
    intro v hv
    have mem : f *ᵥ X *ᵥ v ∈ U := by rw [mulVec_mulVec,← tx,act T z _ hv]; exact ut _ hv
    obtain ⟨w,hw,e⟩ := onto_of_acts (mulVec_inj ef) af _ mem
    exact (mulVec_inj ef e) ▸ hw
  exact ⟨f,X,h2,un,fun v hv => by rw [Matrix.sub_mulVec,Matrix.one_mulVec];exact U.sub_mem (ax _ hv) hv,
    act F z,tx ▸ act T z⟩

theorem inj_on_stable {A : Block} {n : ℕ} (ua : acts A (filtration A n))
    (stable : filtration A (n+1) = filtration A n) :
    ∀ v ∈ filtration A n, A *ᵥ v = 0 → v = 0 := by
  have asur : Function.Surjective (A.mulVecLin.restrict ua) := by
    intro v
    have hv : (v:V4) ∈ filtration A (n+1) := by rw [stable]; exact v.property
    obtain ⟨w,hw,ew⟩ := hv
    exact ⟨⟨w,hw⟩,Subtype.ext ew⟩
  have ai := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A.mulVecLin.restrict ua) rfl).mpr asur
  intro v hv he
  have e : A.mulVecLin.restrict ua ⟨v,hv⟩ = 0 := Subtype.ext he
  exact congrArg Subtype.val (ai (e.trans (map_zero _).symm))

theorem regular_binary_on_range {F T A B C : Block} (rel : RadixRelations F T A B C)
    (hf : F.det ≠ 0) (ht : T.det ≠ 0) (tr : F.trace ≠ 0)
    {n : ℕ} (stable : filtration A (n+1) = filtration A n) :
    let U := filtration A n
    ∃ f X : Block, X*f = f*X^2 ∧ (X-1)^4 = 0 ∧ acts (X-1) U ∧
      (∀ v ∈ U, f *ᵥ v = F *ᵥ v) ∧ (∀ v ∈ U, (f*X) *ᵥ v = T *ᵥ v) := by
  obtain ⟨uf,ut,ua,ub,uc,_,_⟩ := ternary_filtration rel hf n
  exact regular_witness rel _ uf ut ua ub uc (fun _ _ h => Matrix.eq_zero_of_mulVec_eq_zero hf h)
    (fun _ _ h => Matrix.eq_zero_of_mulVec_eq_zero ht h) (inj_on_stable ua stable) tr

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.ternary_filtration
#print axioms LogicUnity.Lanes.AstraC3.regular_witness
#print axioms LogicUnity.Lanes.AstraC3.regular_binary_on_range

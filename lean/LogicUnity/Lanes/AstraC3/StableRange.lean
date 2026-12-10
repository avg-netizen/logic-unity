import LogicUnity.Lanes.AstraC3.Nilpotence
import Mathlib.LinearAlgebra.Trace

namespace LogicUnity.Lanes.AstraC3
open Matrix LogicUnity.Lanes.AstraC2
noncomputable section

abbrev V4 := Fin 4 → ℝ

def acts (G : Block) (U : Submodule ℝ V4) := ∀ v ∈ U, G *ᵥ v ∈ U

theorem onto_of_acts {G : Block} {U : Submodule ℝ V4}
    (hinj : Function.Injective G.mulVec) (h : acts G U) :
    ∀ v ∈ U, ∃ w ∈ U, G *ᵥ w = v := by
  let g := G.mulVecLin.restrict h
  have hi : Function.Injective g := by
    intro x y he
    exact Subtype.ext (hinj (congrArg Subtype.val he))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=g) rfl).mp hi
  intro v hv
  obtain ⟨w,hw⟩ := hs ⟨v,hv⟩
  exact ⟨w,w.property,congrArg Subtype.val hw⟩

def imageStep (F : Block) (U : Submodule ℝ V4) := U.map F.mulVecLin

/-- Taking the image of binary zero preserves a simultaneous invariant space when
ternary zero is invertible. Both binary digits map the old space into the new one. -/
theorem image_invariant {F T A B C : Block} (rel : RadixRelations F T A B C)
    (ha : A.det ≠ 0) {U : Submodule ℝ V4}
    (uf : acts F U) (_ut : acts T U) (ua : acts A U) (ub : acts B U) (uc : acts C U) :
    let W := imageStep F U
    (∀ v ∈ U, T *ᵥ v ∈ W) ∧ acts F W ∧ acts T W ∧ acts A W ∧ acts B W ∧ acts C W := by
  let W := imageStep F U
  have inc : W ≤ U := by rintro v ⟨w,hw,rfl⟩; exact uf w hw
  have fstep (v) (hv : v ∈ U) : F *ᵥ v ∈ W := ⟨v,hv,rfl⟩
  have at' : acts A W := by
    rintro _ ⟨w,hw,rfl⟩
    change A *ᵥ F *ᵥ w ∈ W
    rw [mulVec_mulVec, ← rel.f0, ← mulVec_mulVec]
    exact fstep _ (ua _ hw)
  have ai := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ha))
  have tstep (v) (hv : v ∈ U) : T *ᵥ v ∈ W := by
    have atv : A *ᵥ T *ᵥ v ∈ W := by
      rw [mulVec_mulVec, ← rel.f1, ← mulVec_mulVec]
      exact fstep _ (ub _ hv)
    obtain ⟨w,hw,he⟩ := onto_of_acts ai at' _ atv
    exact ai he ▸ hw
  refine ⟨tstep, fun v h => fstep _ (inc h),fun v h => tstep _ (inc h),at', ?_, ?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    change B *ᵥ F *ᵥ w ∈ W
    rw [mulVec_mulVec, ← rel.f2, ← mulVec_mulVec]
    exact fstep _ (uc _ hw)
  · rintro _ ⟨w,hw,rfl⟩
    change C *ᵥ F *ᵥ w ∈ W
    rw [mulVec_mulVec, ← rel.t1, ← mulVec_mulVec]
    exact tstep _ (ub _ hw)

def filtration (F : Block) : ℕ → Submodule ℝ V4
  | 0 => ⊤
  | n+1 => imageStep F (filtration F n)

theorem filtration_data {F T A B C : Block} (rel : RadixRelations F T A B C)
    (ha : A.det ≠ 0) (n : ℕ) :
    let U := filtration F n
    acts F U ∧ acts T U ∧ acts A U ∧ acts B U ∧ acts C U := by
  induction n with
  | zero => exact ⟨fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,
      fun _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨f,t,a,b,c⟩ := ih
    exact (image_invariant rel ha f t a b c).2

private theorem filtration_stable {F T A B C : Block} (rel : RadixRelations F T A B C)
    (ha : A.det ≠ 0) : ∃ n ≤ 4, filtration F (n+1) = filtration F n := by
  have dec (n : ℕ) : filtration F (n+1) ≤ filtration F n := by
    rintro _ ⟨w,hw,rfl⟩
    exact (filtration_data rel ha n).1 w hw
  by_contra! bad
  have drop (n : ℕ) (hn : n ≤ 4) := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (dec n) (bad n hn))
  have h0 := drop 0 (by decide)
  have h1 := drop 1 (by decide)
  have h2 := drop 2 (by decide)
  have h3 := drop 3 (by decide)
  have h4 := drop 4 (by decide)
  have bound : Module.finrank ℝ (filtration F 0) ≤ 4 := by
    simpa using (filtration F 0).finrank_le
  change Module.finrank ℝ (filtration F 1) < Module.finrank ℝ (filtration F 0) at h0
  change Module.finrank ℝ (filtration F 2) < Module.finrank ℝ (filtration F 1) at h1
  change Module.finrank ℝ (filtration F 3) < Module.finrank ℝ (filtration F 2) at h2
  change Module.finrank ℝ (filtration F 4) < Module.finrank ℝ (filtration F 3) at h3
  change Module.finrank ℝ (filtration F 5) < Module.finrank ℝ (filtration F 4) at h4
  omega

/-- The complementary projection has nonzero trace unless the chosen space is all of V. -/
theorem projection_data (U : Submodule ℝ V4) :
    ∃ P : Block, (∀ x, P *ᵥ x ∈ U) ∧ (∀ x ∈ U, P *ᵥ x = x) ∧
      (U ≠ ⊤ → (1-P).trace ≠ 0) := by
  obtain ⟨K,hK⟩ := U.exists_isCompl
  let p := U.projection K hK
  let P : Block := LinearMap.toMatrixAlgEquiv' p
  have act (x : V4) : P *ᵥ x = p x := by
    change (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' p)) x = p x
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  refine ⟨P, fun x => (act x) ▸ Submodule.projection_apply_mem hK x, ?_, ?_⟩
  · intro x hx
    rw [act]; exact Submodule.projection_apply_of_mem_left hK hx
  · intro ht hz
    let q := K.projection U hK.symm
    have eq : q = 1-p := by
      change K.projection U hK.symm = LinearMap.id - U.projection K hK
      exact Submodule.projection_eq_id_sub_projection hK
    have he : q = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (Submodule.isIdempotentElem_projection hK.symm) (by
      rw [eq]
      have ex : Matrix.toLin' (1-P) = 1-p := by
        change Matrix.toLinAlgEquiv' (1-P) = _
        rw [map_sub,map_one,Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
      rw [← ex, Matrix.trace_toLin'_eq]; exact hz)
    have pid : p = 1 := by rw [eq,sub_eq_zero] at he; exact he.symm
    apply ht
    apply top_unique
    intro x _
    have := Submodule.projection_apply_mem hK x
    change p x ∈ U at this
    simpa [pid] using this

def extend (P M : Block) (c : ℝ) := M * P + c • (1-P)

theorem extension_rules {U : Submodule ℝ V4} (P : Block) (mem : ∀ v, P *ᵥ v ∈ U)
    (fixP : ∀ v ∈ U, P *ᵥ v = v) :
    (∀ M N : Block, ∀ c d : ℝ, acts N U →
      extend P M c * extend P N d = extend P (M*N) (c*d)) ∧
    (∀ M : Block, ∀ c : ℝ, ∀ v ∈ U, extend P M c *ᵥ v = M *ᵥ v) ∧
    (∀ M : Block, ∀ c : ℝ, c ≠ 0 → acts M U →
      (∀ v ∈ U, M *ᵥ v = 0 → v = 0) → (extend P M c).det ≠ 0) := by
  have absorbed {M : Block} (hm : acts M U) : P * (M*P) = M*P := by
    apply Matrix.mulVec_injective
    funext x
    simp only [← mulVec_mulVec]
    exact fixP _ (hm _ (mem x))
  have pp : P*P=P := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, fixP _ (mem x)]
  have q1 : P*(1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,pp,sub_self]
  have q2 : (1-P)*(1-P) = 1-P := by noncomm_ring [pp]
  have act (M : Block) (c : ℝ) (v : V4) :
      extend P M c *ᵥ v = M *ᵥ (P *ᵥ v) + c • (v - P *ᵥ v) := by
    simp [extend,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,← mulVec_mulVec]
  refine ⟨?_,?_,?_⟩
  · intro M N c d hN
    have kill : (1-P)*(N*P) = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, absorbed hN, sub_self]
    simp only [extend, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc M P, absorbed hN, q1, kill, q2, Matrix.mul_zero, smul_zero,
      add_zero, zero_add, smul_smul, mul_comm d c, Matrix.mul_assoc]
  · intro M c v hv
    rw [act,fixP v hv,sub_self,smul_zero,add_zero]
  · intro M c hc hm hi hdet
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [act] at h
    have ppv : P *ᵥ (P *ᵥ v) = P *ᵥ v := fixP _ (mem v)
    have h' := congrArg P.mulVec h
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_zero,
      ppv, sub_self, smul_zero,add_zero, fixP _ (hm _ (mem v))] at h'
    have pv := hi _ (mem v) h'
    rw [pv,Matrix.mulVec_zero,zero_add,sub_zero] at h
    exact hv ((smul_eq_zero.mp h).resolve_left hc)

private theorem four_on_stable {F T A B C : Block} (rel : RadixRelations F T A B C)
    (ha : A.det ≠ 0) (tr : F.trace ≠ 0)
    {n : ℕ} (stable : filtration F (n+1) = filtration F n)
    (hbc : (∀ v ∈ filtration F n, B *ᵥ v = 0 → v = 0) ∨
      (∀ v ∈ filtration F n, C *ᵥ v = 0 → v = 0)) :
    let U := filtration F n
    let D := fun k : ℕ => F^k * (T-F)
    ∀ a b c d, ∀ v ∈ U, (D a * D b * D c * D d) *ᵥ v = 0 := by
  let U := filtration F n
  obtain ⟨uf,ut,ua,ub,uc⟩ := filtration_data rel ha n
  obtain ⟨P,pm,pid,pnz⟩ := projection_data U
  obtain ⟨mul,act,det⟩ := extension_rules P pm pid
  obtain ⟨z,hz,htrace⟩ : ∃ z : ℝ, z ≠ 0 ∧ (extend P F z).trace ≠ 0 := by
    by_cases ht : U = ⊤
    · have oneP : P=1 := by
        apply Matrix.mulVec_injective
        funext x
        rw [Matrix.one_mulVec,pid _ (ht ▸ Submodule.mem_top)]
      exact ⟨1,one_ne_zero,by simpa [extend,oneP] using tr⟩
    · by_cases h : (extend P F 1).trace = 0
      · refine ⟨2,by norm_num,?_⟩
        intro h2
        simp only [extend,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at h h2
        exact pnz ht (by linarith)
      · exact ⟨1,one_ne_zero,h⟩
  let f := extend P F z
  let t := extend P T z
  let a := extend P A 1
  let b := extend P B 1
  let c := extend P C 1
  have heq : RadixRelations f t a b c := by
    constructor <;> dsimp only [f,t,a,b,c] <;>
      simp only [mul _ _ _ _ uf, mul _ _ _ _ ut, mul _ _ _ _ ua, mul _ _ _ _ ub, mul _ _ _ _ uc,
        rel.f0,rel.f1,rel.f2,rel.t0,rel.t1,rel.t2,one_mul,mul_one]
  have fsur : Function.Surjective (F.mulVecLin.restrict uf) := by
    intro v
    have hv : (v:V4) ∈ filtration F (n+1) := by rw [stable]; exact v.property
    obtain ⟨w,hw,ew⟩ := hv
    exact ⟨⟨w,hw⟩,Subtype.ext ew⟩
  have finj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F.mulVecLin.restrict uf) rfl).mpr fsur
  have hf : f.det ≠ 0 := det _ _ hz uf (by
    intro v hv he
    have e : F.mulVecLin.restrict uf ⟨v,hv⟩ = 0 := Subtype.ext he
    have e' := finj (e.trans (map_zero _).symm)
    exact congrArg Subtype.val e')
  have bdet : b.det ≠ 0 := by
    rcases hbc with hb | hc
    · exact det _ _ one_ne_zero ub hb
    · have cdet : c.det ≠ 0 := det _ _ one_ne_zero uc hc
      exact (radix_determinants heq hf).1.symm.trans_ne cdet
  have adet := ((radix_determinants heq hf).2.1 bdet).2.trans_ne bdet
  obtain ⟨X,xd,tx,_,_,h2,h3⟩ := radix_translation heq hf bdet
  have un := AstraC3.translation_unipotent xd hf adet htrace h2 h3
  let D := fun k : ℕ => F^k * (T-F)
  let d := fun k : ℕ => f^k * (t-f)
  have d4 (i j k l : ℕ) : d i * d j * d k * d l = 0 := by
    dsimp only [d]; rw [tx]; exact unipotent_four un h2 i j k l
  have fpow (k : ℕ) (v : V4) (hv : v ∈ U) : F^k *ᵥ v ∈ U ∧ f^k *ᵥ v = F^k *ᵥ v := by
    induction k with
    | zero => simp [hv]
    | succ k ih =>
      rw [pow_succ',pow_succ' f,← mulVec_mulVec,← mulVec_mulVec]
      exact ⟨uf _ ih.1,by rw [ih.2];exact act _ _ _ ih.1⟩
  have agree (k : ℕ) (v : V4) (hv : v ∈ U) : D k *ᵥ v ∈ U ∧ d k *ᵥ v = D k *ᵥ v := by
    have hh := fpow k _ (U.sub_mem (ut _ hv) (uf _ hv))
    simpa only [D,d,← mulVec_mulVec,Matrix.sub_mulVec, act T z v hv, act F z v hv, f,t] using hh
  dsimp only
  intro i j k l v hv
  have eq := congrArg (fun M : Block => M *ᵥ v) (d4 i j k l)
  change (D i * D j * D k * D l) *ᵥ v = 0
  simp only [← mulVec_mulVec, Matrix.zero_mulVec] at eq ⊢
  rw [(agree l _ hv).2, (agree k _ (agree l _ hv).1).2,
    (agree j _ (agree k _ (agree l _ hv).1).1).2,
    (agree i _ (agree j _ (agree k _ (agree l _ hv).1).1).1).2] at eq
  exact eq

/-- Invertibility of ternary zero and either other ternary digit suffices even when both
binary digits are singular. -/
theorem endpoint_four_local {F T A B C : Block} (rel : RadixRelations F T A B C)
    (ha : A.det ≠ 0) (tr : F.trace ≠ 0)
    (localInj : ∀ n : ℕ, n ≤ 4 → filtration F (n+1) = filtration F n →
       (∀ v ∈ filtration F n, B *ᵥ v = 0 → v = 0) ∨
       (∀ v ∈ filtration F n, C *ᵥ v = 0 → v = 0)) :
    let D := fun k : ℕ => F^k * (T-F)
    ∀ a b c d, D a * D b * D c * D d = 0 := by
  let D := fun k : ℕ => F^k * (T-F)
  let K := filtration F
  obtain ⟨n,hn,stable⟩ := filtration_stable rel ha
  have ps := four_on_stable rel ha tr stable (localInj n hn stable)
  have inc : Antitone K := antitone_nat_of_succ_le (fun i => by
    rintro _ ⟨v,hv,rfl⟩
    exact (filtration_data rel ha i).1 _ hv)
  have lowers (i k : ℕ) (v : V4) (hv : v ∈ K i) : D k *ᵥ v ∈ K (i+1) := by
    obtain ⟨uf,ut,ua,ub,uc⟩ := filtration_data rel ha i
    have tstep := (image_invariant rel ha uf ut ua ub uc).1 v hv
    have fstep : F *ᵥ v ∈ K (i+1) := ⟨v,hv,rfl⟩
    have hdiff : (T-F) *ᵥ v ∈ K (i+1) := by rw [Matrix.sub_mulVec];exact (K (i+1)).sub_mem tstep fstep
    change (F^k * (T-F)) *ᵥ v ∈ K (i+1)
    rw [← mulVec_mulVec]
    induction k with
    | zero => simpa using hdiff
    | succ k ih =>
      rw [pow_succ',← mulVec_mulVec]
      exact (filtration_data rel ha (i+1)).1 _ ih
  have into (a b c d : ℕ) (v : V4) : (D a * D b * D c * D d) *ᵥ v ∈ K n := by
    apply inc hn
    simp only [← mulVec_mulVec]
    exact lowers 3 a _ (lowers 2 b _ (lowers 1 c _ (lowers 0 d v (Submodule.mem_top))))
  apply four_of_sixteen D
  intro a b c d e f g h i j k l m o p q
  apply Matrix.mulVec_injective
  funext v
  change (((D a * D b * D c * D d) * (D e * D f * D g * D h)) *
    (D i * D j * D k * D l) * (D m * D o * D p * D q)) *ᵥ v = 0 *ᵥ v
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.zero_mulVec]
  exact ps a b c d _ (into e f g h _)

theorem endpoint_four {F T A B C : Block} (rel : RadixRelations F T A B C)
    (ha : A.det ≠ 0) (hbc : B.det ≠ 0 ∨ C.det ≠ 0) (tr : F.trace ≠ 0) :
    let D := fun k : ℕ => F^k * (T-F)
    ∀ a b c d, D a * D b * D c * D d = 0 := by
  apply endpoint_four_local rel ha tr
  intro _ _ _
  rcases hbc with h | h
  · exact Or.inl (fun _ _ hz => Matrix.eq_zero_of_mulVec_eq_zero h hz)
  · exact Or.inr (fun _ _ hz => Matrix.eq_zero_of_mulVec_eq_zero h hz)

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.endpoint_four

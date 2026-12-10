import LogicUnity.Lanes.AstraC3.MixedRanks
namespace LogicUnity.Lanes.AstraC3
open LogicUnity.Lanes.AstraC2 LogicUnity.TrackC Matrix
noncomputable section

/-- If F and T kill a common invariant subspace and the quotient F and B are
injective, the regular radix proof descends from an extension of the quotient. -/
theorem quotient_four {F T A B C : Block} (rel : RadixRelations F T A B C)
    (K : Submodule ℝ V4) (f0 : ∀ v ∈ K, F *ᵥ v = 0) (t0 : ∀ v ∈ K, T *ᵥ v = 0)
    (aK : acts A K) (bK : acts B K) (cK : acts C K)
    (qF : ∀ v, F *ᵥ v ∈ K → v ∈ K) (qB : ∀ v, B *ᵥ v ∈ K → v ∈ K)
    (tr : F.trace ≠ 0) :
    let D := fun k : ℕ => F^k * (T-F)
    ∀ a b c d, D a * D b * D c * D d = 0 := by
  obtain ⟨P,mem,fixP,_⟩ := projection_data K
  let Q := 1-P
  have kernel (v : V4) : Q *ᵥ v = 0 ↔ v ∈ K := by
    change (1-P) *ᵥ v = 0 ↔ _
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
    exact ⟨fun e => e ▸ mem v,fun hv => (fixP _ hv).symm⟩
  have pp : P*P=P := by
    apply Matrix.mulVec_injective;funext v;rw [← mulVec_mulVec,fixP _ (mem v)]
  have pq : P*Q=0 := by dsimp only [Q];noncomm_ring [pp]
  have qp : Q*P=0 := by dsimp only [Q];noncomm_ring [pp]
  have qq : Q*Q=Q := by dsimp only [Q];noncomm_ring [pp]
  have qmp {M : Block} (act : acts M K) : (Q*M)*P=0 := by
    apply Matrix.mulVec_injective;funext v
    simp only [← mulVec_mulVec,Matrix.zero_mulVec]
    exact (kernel _).mpr (act _ (mem v))
  have qmq {M : Block} (act : acts M K) : (Q*M)*Q=Q*M := by
    change Q*M*(1-P)=_
    rw [Matrix.mul_sub,Matrix.mul_one,qmp act,sub_zero]
  let E := fun (M : Block) (z : ℝ) => Q*M + z • P
  have mult (M N : Block) (r s : ℝ) (act : acts M K) : E M r * E N s = E (M*N) (r*s) := by
    simp only [E,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
      qmq act,qmp act,pq,pp,Matrix.zero_mul,smul_zero,add_zero,zero_add,smul_smul,mul_comm s r]
  have intertwine (M : Block) (r : ℝ) (act : acts M K) : E M r * Q = Q*M := by
    simp only [E,Matrix.add_mul,Matrix.smul_mul,qmq act,pq,smul_zero,add_zero]
  have invert (M : Block) (r : ℝ) (act : acts M K) (hr : r ≠ 0) (iq : ∀ v, M *ᵥ v ∈ K → v ∈ K) :
      (E M r).det ≠ 0 := by
    intro h
    obtain ⟨v,hv,ev⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have eq := congrArg Q.mulVec ev
    simp only [E,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,mulVec_mulVec,
      ← Matrix.mul_assoc,qq,qp,Matrix.zero_mulVec,smul_zero,add_zero,Matrix.mulVec_zero] at eq
    have vk := iq v ((kernel _).mp ((mulVec_mulVec ..).trans eq))
    have mv : (Q*M) *ᵥ v = 0 := (mulVec_mulVec ..).symm.trans ((kernel _).mpr (act _ vk))
    simp only [E,Matrix.add_mulVec,Matrix.smul_mulVec,mv,zero_add,fixP _ vk] at ev
    exact hv ((smul_eq_zero.mp ev).resolve_left hr)
  have fK : acts F K := fun v hv => (f0 v hv) ▸ K.zero_mem
  have tK : acts T K := fun v hv => (t0 v hv) ▸ K.zero_mem
  have fp : F*P=0 := by
    apply Matrix.mulVec_injective;funext v;rw [← mulVec_mulVec,f0 _ (mem v),Matrix.zero_mulVec]
  have trQF : (Q*F).trace=F.trace := by
    simp only [Q,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_mul_comm P F,fp,Matrix.trace_zero,sub_zero]
  obtain ⟨z,hz,trz⟩ : ∃ z:ℝ, z≠0 ∧ (E F z).trace ≠ 0 := by
    by_cases h : (E F 1).trace = 0
    · refine ⟨2,by norm_num,?_⟩
      intro e
      simp only [E,Matrix.trace_add,Matrix.trace_smul,trQF,smul_eq_mul] at h e
      exact tr (by linarith)
    · exact ⟨1,one_ne_zero,h⟩
  have rr : RadixRelations (E F z) (E T z) (E A 1) (E B 1) (E C 1) := by
    constructor <;> simp only [mult _ _ _ _ fK,mult _ _ _ _ tK,mult _ _ _ _ aK,
      mult _ _ _ _ bK,mult _ _ _ _ cK,rel.f0,rel.f1,rel.f2,rel.t0,rel.t1,rel.t2,mul_one,one_mul]
  have hf := invert F z fK hz qF
  have hb := invert B 1 bK one_ne_zero qB
  obtain ⟨X,xd,tx,_,_,h2,h3⟩ := radix_translation rr hf hb
  have ha := ((radix_determinants rr hf).2.1 hb).2.trans_ne hb
  have un := translation_unipotent xd hf ha trz h2 h3
  let M := fun k : ℕ => F^k * (T-F)
  let N := fun k : ℕ => (E F z)^k * (E T z-E F z)
  have n4 (i j k l : ℕ) : N i*N j*N k*N l=0 := by
    dsimp only [N];rw [tx];exact unipotent_four un h2 i j k l
  have powpass (k : ℕ) : (E F z)^k * Q = Q * F^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc,intertwine F z fK,Matrix.mul_assoc,pow_succ']
  have pass (k : ℕ) : N k * Q = Q * M k := by
    simp only [N,M,Matrix.mul_assoc,Matrix.sub_mul,intertwine T z tK,intertwine F z fK,← Matrix.mul_sub]
    rw [← Matrix.mul_assoc,powpass,Matrix.mul_assoc]
  have four (i j k l : ℕ) : Q*(M i*M j*M k*M l)=0 := by
    have e := congrArg (· * Q) (n4 i j k l)
    simp only [Matrix.mul_assoc,pass, Matrix.zero_mul] at e ⊢
    simpa only [← Matrix.mul_assoc,pass] using e
  have kill (k : ℕ) (v) (hv : v ∈ K) : M k *ᵥ v = 0 := by
    simp [M,← mulVec_mulVec,Matrix.sub_mulVec,f0 _ hv,t0 _ hv]
  apply four_of_sixteen M
  intro a b c d e f g h i j k l m n o p
  apply Matrix.mulVec_injective;funext v
  rw [← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,Matrix.zero_mulVec]
  have last : (M m*M n*M o*M p) *ᵥ v ∈ K := (kernel _).mp (by rw [mulVec_mulVec,four,Matrix.zero_mulVec])
  simp only [← mulVec_mulVec] at last ⊢
  rw [kill l _ last]
  simp

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.quotient_four

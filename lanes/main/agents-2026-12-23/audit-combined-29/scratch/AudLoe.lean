import LogicUnity.CrossRepo.RoadWeakBaseLoeSen
import LogicUnity.CrossRepo.RoadWeakBaseLoeStd

/-! Reading of `lower-eps`: what `NF` and `nLt` say in an arbitrary model of RCA₀, and controls. -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.AudLoe
open LogicUnity.CrossRepo.WeakBase RCA0
set_option autoImplicit false
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- **`NF` is determined by its clause**: a bounded property with the same clause is `NF`. -/
theorem nf_unique {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0))
    (e : ∀ x, P x ↔ x = 0 ∨ x = om (ex x) (co x) (re x) ∧ P (ex x) ∧ P (re x) ∧ Below (ex x) (re x)) (x : 𝔐.N) : P x ↔ NF x := by
  refine strong1 (R := fun x => P x ↔ NF x) (by odd [sig_nf.ap1, hP.ap1]) (fun x ih => ?_) x
  rw [e x, nf_iff]
  by_cases x0 : x = 0
  · simp [x0]
  · rw [ih _ (ex_lt x0), ih _ (re_lt x0)]

/-- The order: first the exponent, then the coefficient, then the rest. -/
theorem lt_om {e n r e' n' r' : 𝔐.N} (h : NF e) (h' : NF e') :
    nLt (om e n r) (om e' n' r') ↔ nLt e e' ∨ e = e' ∧ (n < n' ∨ n = n' ∧ nLt r r') := by
  have s : cN e e = .eq := by
    have := @lt_irrefl (NT 𝔐) _ ⟨e, h⟩
    have t := cN_swap e e
    cases c : cN e e
    · exact absurd c this
    · rfl
    · rw [c] at t; cases t
  rw [nLt, cN_om, nLt, nLt]
  by_cases q : e = e'
  · subst q
    rw [s]
    rcases lt_trichotomy n n' with l | l | l
    · simp [sel, cO_lt.mpr l, l]
    · subst l; simp only [sel, cO_eq.mpr rfl]; cases cN r r' <;> simp
    · simp [sel, cO_gt.mpr l, l.not_gt, l.ne']
  · cases c : cN e e'
    · simp [sel]
    · exact absurd (eq_of_cN h h' c) q
    · simp [sel, q]
theorem zero_lt {x : 𝔐.N} (h : x ≠ 0) : nLt 0 x := by
  rcases cN_zero x with ⟨-, q⟩ | ⟨q, -⟩
  · exact absurd q h
  · exact q

/-- The towers 0, 1, ω, ω^ω, … are a function of the model. -/
theorem tower : ∃ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ T 0 = 0 ∧ ∀ n, T (n + 1) = om (T n) 0 0 := by
  obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun x s => if x = 0 then 0 else om (ent s (pd x)) 0 0) (by odd [Fn.om])
  refine ⟨F, hF, by rw [e]; simp, fun n => ?_⟩
  rw [e, if_neg (succ_ne_zero _), pd_succ, (mkS_spec hF _).2.2 _ (lt_succ_self n)]

/-- **In each model the notations are those below some tower**, of a height in the model; the towers are notations. So `NF` is "below ε₀" in the sense of the model. -/
theorem below_tower {T : 𝔐.N → 𝔐.N} (hT : Fn fun v : Fin 1 → 𝔐.N => T (v 0)) (z : T 0 = 0) (s : ∀ n, T (n + 1) = om (T n) 0 0) :
    (∀ n, NF (T n) ∧ nLt (T n) (T (n + 1))) ∧ ∀ x : 𝔐.N, NF x → nLt x (T (x + 1)) := by
  have nf : ∀ n, NF (T n) := fun n => by
    refine strong1 (R := fun n => NF (T n)) (by odd [sig_nf.ap1, hT.app1]) (fun n ih => ?_) n
    by_cases n0 : n = 0
    · rw [n0, z]; exact nf_zero
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨pd n, (pd_add n0).symm⟩
      rw [s]; exact nf_om.mpr ⟨ih _ (lt_succ_self m), nf_zero, .inl rfl⟩
  have up : ∀ n, nLt (T n) (T (n + 1)) := fun n => by
    refine strong1 (R := fun n => nLt (T n) (T (n + 1))) (by odd [ofn_cN.app2, hT.app1]) (fun n ih => ?_) n
    by_cases n0 : n = 0
    · rw [n0, s, z]; exact zero_lt (om_ne _ _ _)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨pd n, (pd_add n0).symm⟩
      rw [s (m + 1)]
      conv_lhs => rw [s m]
      exact (lt_om (nf _) (nf _)).mpr (.inl (ih _ (lt_succ_self m)))
  refine ⟨fun n => ⟨nf n, up n⟩, fun x => ?_⟩
  have mono : ∀ d a : 𝔐.N, a ≤ d → T a = T d ∨ nLt (T a) (T d) := fun d a => by
    refine strong1 (R := fun d => a ≤ d → T a = T d ∨ nLt (T a) (T d)) (by odd [ofn_cN.app2, hT.app1]) (fun d ih l => ?_) d
    rcases l.eq_or_lt with l | l
    · exact .inl (by rw [l])
    · have d0 : d ≠ 0 := fun h => by rw [h] at l; exact absurd l (not_lt_zero _)
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨pd d, (pd_add d0).symm⟩
      rcases ih m (lt_succ_self m) ((lt_succ_le _ _).mp l) with h | h
      · rw [h]; exact .inr (up m)
      · exact .inr (@lt_trans (NT 𝔐) _ ⟨_, nf a⟩ ⟨_, nf m⟩ ⟨_, nf _⟩ h (up m))
  refine strong1 (R := fun x => NF x → nLt x (T (x + 1))) (by odd [sig_nf.ap1, ofn_cN.app2, hT.app1]) (fun x ih h => ?_) x
  rw [s]
  rcases nf_iff.mp h with rfl | ⟨e, h1, h2, -⟩
  · exact zero_lt (om_ne _ _ _)
  · have x0 : x ≠ 0 := by rw [e]; exact om_ne _ _ _
    rw [e]
    refine (lt_om h1 (nf _)).mpr (.inl ?_)
    have a := ih _ (ex_lt x0) h1
    rw [← e]
    rcases mono x (ex x + 1) ((lt_succ_le _ _).mp (add_lt_add_left (ex_lt x0) 1)) with b | b
    · rw [← b]; exact a
    · exact @lt_trans (NT 𝔐) _ ⟨_, h1⟩ ⟨_, nf _⟩ ⟨_, nf _⟩ a b

end LogicUnity.CrossRepo.WeakBase.AudLoe
open LogicUnity.CrossRepo.WeakBase
#check @Std.cn_oadd
#print axioms AudLoe.nf_unique
#print axioms AudLoe.lt_om
#print axioms AudLoe.below_tower
#print axioms Std.eps_type
#print axioms Std.nf_std
#print axioms Uni.nd_eps_prv
#print axioms Uni.cod_eps_prv
#print axioms Uni.eps_wo_prv
#print axioms Uni.eps_map_prv
#print axioms Uni.erevSent_not

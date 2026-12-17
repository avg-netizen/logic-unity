import LogicUnity.CrossRepo.Wilken2021W147AlphaPlusWindowClosure
namespace LogicUnity.CrossRepo.Wilken2021W148LambdaWindowCommute
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (queried interior_input_scope endpoint_input_scope)
open LogicUnity.CrossRepo.Wilken2021W147AlphaPlusWindowClosure
noncomputable section

section
variable {Ω A B : ℕ → O} (L : Ladder Ω) (M : Ladder A)
include L M in
private theorem itMove (s : ∀ i, A (i+1) = Ω (i+1)) {n a b} (p : IT Ω B n a b) : IT A B n a b := by
  induction p with
  | par l => exact .par l
  | add l u v w z _ _ i j k => exact .add l u v w z j k i
  | @theta n k a b d _ i =>
    have R : thetaLimSup Ω (k+2) = thetaLimSup A (k+2) := high_sup s (k+1)
    rw [← mu_upper_theta L M s (Nat.succ_pos k)]
    exact .theta (R ▸ d) i

include L in
private theorem tail_data {β d r} (h : IsTheta0 Ω β) (e : argD Ω β = d)
    (hr : r ≤ argE Ω β) : d + r < thetaLimSup Ω 1 ∧
    IsTheta0 Ω (thetaLim Ω 0 (d+r)) ∧ argD Ω (thetaLim Ω 0 (d+r)) = d ∧
    argE Ω (thetaLim Ω 0 (d+r)) = r ∧
    (r < argE Ω β → thetaLim Ω 0 (d+r) < β) ∧ (r = argE Ω β → thetaLim Ω 0 (d+r) = β) := by
  subst d
  obtain ⟨hd, _, he⟩ := h.spec L
  rw [← argD_add_argE β] at hd he
  have dv : Ω 1 ∣ argD Ω β := lvl_dvd 0 _
  have hl := argE_lt_self L h
  have h1 := hl.trans h.2.2.2
  have hrd := dom0_le L dv h1 hd hr
  have ht := (TLim_zero_iff_lt_oneInf L (hr.trans_lt h1)).2
    ((hr.trans_lt hl).trans ((TLim_zero_iff_lt_oneInf L h.2.2.2).1 h.1))
  refine ⟨hrd, ⟨.high le_rfl ((dom0_iff L).1 hrd).2 (.add (argD_mem_TRestr L h).1 ht),
    thetaLim_principal L _ _, Omega_le_thetaLim L _ _, thetaLim_lt L hrd⟩, ?_, ?_,
    fun lt => (thetaLim_add_lt L dv lt h1 hd).trans_eq he, fun eq => by rw [eq, he]⟩
  · unfold argD at hrd ⊢; rw [arg0_thetaLim L hrd]; exact (lvl_split0 L dv (hr.trans_lt h1)).1
  · unfold argE; rw [arg0_thetaLim L hrd]; exact (lvl_split0 L dv (hr.trans_lt h1)).2

private theorem absorb {c p x : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (hc : c < p)
    (hx : p ≤ x) : c + x = x := by
  calc
    c + x = c + (p + (x-p)) := by rw [Ordinal.add_sub_cancel_of_le hx]
    _ = x := by rw [← add_assoc, hp.add_eq_right hc, Ordinal.add_sub_cancel_of_le hx]

include M in
private theorem sup_tail {β c r} (g : IsTheta0 A β) (dn : argD A β ≠ 0)
    (hc : c = 0 ∨ c = A 0) (low : ∀ u < c, thetaLim Ω 0 (argD Ω β+u) < A 0)
    (eq : ∀ u ≤ argE A β, thetaLim Ω 0 (argD Ω β + (c+u)) = thetaLim A 0 (argD A β + u))
    (hr : r ≤ argE A β) : IsSupPt Ω (argD Ω β) (c+r) ↔ IsSupPt A (argD A β) r := by
  obtain ⟨_, t, df, _⟩ := tail_data M g rfl zero_le
  have l := (eps_of_argD_ne_zero M t (by rwa [df])).2
  have hcp := (hc.elim (fun e => e.le.trans zero_le) (·.le)).trans_lt l
  constructor
  · intro h u hu
    have h0 := h _ (add_lt_add_right (zero_le.trans_lt hu) c)
    rw [eq 0 zero_le] at h0
    have er : r = c+r := add_left_cancel (absorb t.2.1 hcp h0).symm
    have hh := h _ (add_lt_add_right hu c)
    rw [eq u (hu.le.trans hr)] at hh
    exact hh.trans_eq er.symm
  · intro h u hu
    rcases lt_or_ge u c with lt | ge
    · have he : c = A 0 := hc.resolve_left (fun e => lt.not_ge (e.le.trans zero_le))
      exact (low u lt).le.trans (he.ge.trans le_self_add)
    · rw [← Ordinal.add_sub_cancel_of_le ge] at hu ⊢
      have lt := (add_lt_add_iff_left c).mp hu
      rw [eq _ (lt.le.trans hr)]
      exact (h _ lt).trans le_add_self

end

theorem lambda_window {t a b : O} (tE : IsE1 t) (aE : IsEps a) (bE : IsEps b)
    (ta : t < a) (ai : a < infOp t) (ab : a < b) (bw : b < alphaPlus (baseΩ t) a) :
    lambdaOp (baseΩ t) (baseΩ b) b=lambdaOp (baseΩ a) (baseΩ b) b := by
  let L := baseLadder tE
  let M := baseLadder (.inr aE)
  let N := baseLadder (.inr bE)
  have s := base_upper_same tE ta.le ai
  have h := evalTheta tE (epsP₁₉ aE) ta.le ai
  have d := epsilon_delta_ne_zero tE aE ta h
  have ab' : baseΩ a 0 < b := by simpa only [baseΩ_zero] using ab
  have low : b < alphaPlus (baseΩ t) (baseΩ a 0) := by rw [baseΩ_zero]; exact bw
  have hh : IsTheta0 (baseΩ t) (baseΩ a 0) := by rwa [baseΩ_zero]
  have dd : argD (baseΩ t) (baseΩ a 0) ≠ 0 := by rwa [baseΩ_zero]
  obtain ⟨hB,gB⟩ := theta_trans L M s hh dd ab' low (principal_of_eps bE)
  have dt := epsilon_delta_ne_zero tE bE (ta.trans ab) hB
  have da := epsilon_delta_ne_zero (.inr aE) bE ab gB
  have de := argD_trans L M s hB gB (by simpa only [baseΩ_zero] using ta.trans ab) ab'
  obtain ⟨c,hc,lo,er,eq⟩ := tail_trans L M s hh dd ab' low (principal_of_eps bE) dt
  have S := sup_tail M gB da hc lo eq le_rfl
  have Z : zetaDeg (baseΩ t) b=zetaDeg (baseΩ a) b := by
    unfold zetaDeg
    rw [er, if_congr S rfl rfl]
    split
    · rfl
    · rename_i hn
      exact logend_add (fun e => hn (fun u hu => absurd hu (not_lt.mpr (e.le.trans zero_le))))
  have bI : baseΩ b 0 < oneInf (baseΩ t) := by rw [baseΩ_zero]; exact (TLim_zero_iff_lt_oneInf L hB.2.2.2).1 hB.1
  have aI : baseΩ b 0 < oneInf (baseΩ a) := by rw [baseΩ_zero]; exact (TLim_zero_iff_lt_oneInf M gB.2.2.2).1 gB.1
  obtain ⟨_,_,v⟩ := IT.total L N bI hB.2.2.1 (argD_mem_TRestr L hB)
  rw [baseΩ_zero] at v
  rw [lambdaOp_of_eps dt,lambdaOp_of_eps da,Z,← de,iotaT_eq L N bI v,iotaT_eq M N aI (itMove L M s v)]


#print axioms lambda_window

end
end LogicUnity.CrossRepo.Wilken2021W148LambdaWindowCommute

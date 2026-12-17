import LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery

namespace LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase floorBase_IsE1 floorBase_cover)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W22Witness (eps_absorb_mul eps_omega_dvd)
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
noncomputable section

private theorem eps_limit {b : O} (be : IsEps b) : IsSuccLimit b :=
  isSuccLimit_of_isPrincipal_add (one_lt_of_eps be) (principal_of_eps be)

private theorem logend_eps {b : O} (be : IsEps b) : logend b=b := by
  have P := epsP₁₉ be
  exact (show StrictMono (fun x : O => ω^x) from fun _ _ h => (opow_lt_opow_iff_right one_lt_omega0).2 h).injective
    ((opow_logend_of_principal P.1 P.2).trans be.symm)

theorem rho_epsilon_exact {a b : O} (ae : IsEps a) (be : IsEps b) (ab : a < b)
    (bi : b < infOp a) : rhoExt (baseΩ a) b=b := by
  have z := Ordinal.mod_eq_zero_of_dvd (eps_omega_dvd be)
  have L : limPart b=b := by
    have E := limPart_add_mod b
    rwa [z,add_zero] at E
  rw [rhoExt_of_ne bi.ne,rhoOp,baseΩ_zero,logend_eps be,z,Ordinal.zero_sub,add_zero,L]
  exact eps_absorb_mul be ae ab

theorem lambda_at_epsilon_mu {a b : O} (ae : IsEps a) (be : IsEps b) (ab : a < b)
    (md : ¬ IsLimitUpsilonRoot a) (bm : b=segmentMu a) :
    segmentLambda a < b+b := by
  by_cases root : a∈range upsilon
  · obtain ⟨i,rfl⟩ := eps_root_is_successor ae md root
    rw [segmentMu_endpoint] at bm
    have F := upsilon_add_one (i+1)
    rw [max_eq_left (one_lt_of_eps ae).le] at F
    rw [F] at bm
    rw [segmentLambda_endpoint,← bm]
    exact lt_add_of_pos_right _ (epsP₁₉ be).2.bot_lt
  · let t := floorBase a
    have te := floorBase_IsE1 a
    have ta : t < a := max_lt ((upsilonSeg_spec a).2.1.lt_of_ne (fun h => root ⟨_,h⟩)) (one_lt_of_eps ae)
    have T := evalTheta te (epsP₁₉ ae) ta.le (floorBase_cover a)
    have D := epsilon_delta_ne_zero te ae ta T
    have n : ¬∃ i, a=upsilon (i+1) := fun ⟨i,h⟩ => root ⟨i+1,h.symm⟩
    let L := baseLadder te
    let A := baseLadder (.inr ae)
    obtain ⟨z,k,_,_,ι,μ⟩ := mu_normal L A (baseΩ_zero a) T D
    have B : b=ω^(z+↑(k+chi (baseΩ a) z)) := by
      rw [bm,segmentMu,dif_neg n]
      exact μ
    have E : z+↑(k+chi (baseΩ a) z)=b := (show StrictMono (fun x : O => ω^x) from fun _ _ h => (opow_lt_opow_iff_right one_lt_omega0).2 h).injective (B.symm.trans be.symm)
    have N : k+chi (baseΩ a) z=0 := by
      cases H : k+chi (baseΩ a) z with
      | zero => rfl
      | succ n =>
        rw [H,Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one] at E
        exact ((not_isSuccPrelimit_iff_succ_eq.2 ⟨_,not_isMax_iff.2 ⟨_,lt_succ _⟩,E⟩) (eps_limit be).isSuccPrelimit).elim
    have k0 : k=0 := by omega
    have zb : z=b := by simpa [N] using E
    have ie : iotaT (baseΩ t) (baseΩ a) (argD (baseΩ t) a)=b := by
      rw [ι,k0,Nat.cast_zero,add_zero,zb]
      exact eps_absorb_mul be ae ab
    rw [segmentLambda,if_neg n,lambdaOp_of_eps D,ie]
    exact (add_lt_add_iff_left b).2 (((zetaDeg_le_argE _).trans_lt (argE_lt_self L T)).trans ab)

theorem epsilon_tail_bound {a b : O} (ae : IsEps a) (be : IsEps b) (ab : a < b)
    (md : ¬ IsLimitUpsilonRoot a) (bm : b≤segmentMu a) :
    tailCritical a b ≤ b+b := by
  rcases bm.lt_or_eq with h | h
  · rw [tailCritical,if_pos h,rho_epsilon_exact ae be ab (h.trans_le (segmentMu_le_inf ae md))]
    split
    · exact add_le_add_right ab.le b
    · exact add_le_add_right (one_lt_of_eps be).le b
  · rw [tailCritical,if_neg h.not_lt]
    exact Order.add_one_le_iff.2 (lambda_at_epsilon_mu ae be ab md h)

theorem endpoint_lt_of_epsilon_raw {b y : O}
    (yb : y < b+b) (ne : y≠b) (ny : y≠0) : tEnd y < b := by
  have here : tEnd y ≤ y := tEnd_le ny
  by_contra! z
  obtain ⟨q,Q⟩ := exists_eq_tEnd_mul ny
  by_cases qz : q=0
  · have m : y=tEnd y := by conv_lhs => rw [Q,qz,zero_add,mul_one]
    have p : IsAddPrincipal y := m.symm ▸ tEnd_spec ny
    have ill : ¬ b < y := fun lt => (show b+b<y from p.1 lt lt).not_ge yb.le
    exact ne (le_antisymm (le_of_not_gt ill) (z.trans_eq m.symm))
  · have ql : (1:O) ≤ q := one_le_iff_pos.2 (pos_iff_ne_zero.2 qz)
    have K : b+b ≤ tEnd y*(q+1) := by
      calc
        b+b = b*(1+1) := by rw [mul_add,mul_one]
        _ ≤ tEnd y*(q+1) := mul_le_mul z (add_le_add_left ql 1) zero_le zero_le
    exact yb.not_ge (K.trans_eq Q.symm)

theorem actual_epsilon_exit {c : IndexChain} (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {i : ℕ} (il : 1 ≤ i) (ih : i < c.rows.length)
    (ep : IsEps (lastEnd c.rows i)) (up : (maxBase c.rows i).value < lastEnd c.rows i) :
    endpoint c.rows (i+1) 1 < lastEnd c.rows i := by
  let g := c.rows
  have ig : i < g.length := ih
  let r := rowAt g i
  let a := (maxBase g i).value
  let b := lastEnd g i
  let y := nth g (i+1) 1
  have Q := good_regular c G.1 nz
  have R : r∈g := List.mem_of_getElem? (row_lookup il ih.le)
  have R' : rowAt g (i+1)∈g := List.mem_of_getElem? (row_lookup (by omega) (by omega))
  have rn : r≠[] := c.nonemptyRow r R
  have w : 1 ≤ r.length := List.length_pos_iff.2 rn
  have rp : 1 ≤ (rowAt g (i+1)).length := List.length_pos_iff.2 (c.nonemptyRow _ R')
  have yn : y≠0 := Q.pos _ R' _ (by unfold y; rw [nth_current (by omega) (by omega) le_rfl rp]; exact List.getElem_mem _)
  have H := G.1.2.2.2 i il ih
  have neq : y≠b := H.2 up ep
  change tEnd y<b
  rcases eq_or_lt_of_le w with one | wide
  · have E : b=endpoint g i 1 := by
      unfold b lastEnd endpoint
      rw [nth_head]
      obtain ⟨u,tail,e⟩ := List.exists_cons_of_ne_nil rn
      change rowAt g i=u::tail at e
      have t : tail=[] := by have M := one; change 1=(rowAt g i).length at M; rw [e] at M; simp at M; exact M
      rw [e,t]
      rfl
    have B : y ≤ b := by
      rw [E]
      exact critical_singleton_bound (show (rowAt g i).length≤1 from one.ge)
        (unit_one_le G.1.1 ih.le) H.1
    exact (tEnd_le yn).trans_lt (B.lt_of_ne neq)
  · let j := r.length-1
    have J : 1 ≤ j := by dsimp [j]; omega
    have jh : j<r.length := by dsimp [j]; omega
    have A : a=endpoint g i j := by
      change (baseAt g i (rowAt g i).length).value=endpoint g i j
      rw [base_previous_column _ _ _ wide]
    obtain ⟨ae,mu⟩ := edge_current G.1.1 il ih.le J jh
    have md := G.2.1 i j il ih.le J jh
    have last : nth g i (j+1)=r.getLastD 0 := by
      rw [nth_current il ih.le (by omega) (by change j+1 ≤ r.length; omega)]
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast rn,List.getLast_eq_getElem]
      congr 1
    have bmu : b≤segmentMu a := by
      change nth g i (j+1) ≤ segmentMu (endpoint g i j) at mu
      rw [← A,last] at mu
      have rnz := Q.pos r R (r.getLastD 0) (by
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast rn]
        exact List.getLast_mem rn)
      exact (tEnd_le rnz).trans mu
    have W : y < tailCritical a b := by
      have H' := H.1
      rw [critical,if_neg wide.not_ge] at H'
      exact H'
    exact endpoint_lt_of_epsilon_raw (W.trans_le (epsilon_tail_bound (A.symm ▸ ae) ep up (A.symm ▸ md) bmu)) neq yn

#print axioms rho_epsilon_exact
#print axioms lambda_at_epsilon_mu
#print axioms epsilon_tail_bound
#print axioms endpoint_lt_of_epsilon_raw
#print axioms actual_epsilon_exit
end
end LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit

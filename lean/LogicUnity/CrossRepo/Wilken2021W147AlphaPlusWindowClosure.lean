import LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
import LogicUnity.CrossRepo.Wilken2021MuLambda

namespace LogicUnity.CrossRepo.Wilken2021W147AlphaPlusWindowClosure
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
noncomputable section

section
variable {Ω A B : ℕ → O} (L : Ladder Ω) (M : Ladder A)
private theorem hullMove (s : ∀ i, A (i+1) = Ω (i+1)) {n m : ℕ} (h : 0 < m)
    {H g a b z} (p : Hull Ω n m H g a b z) : Hull A n m H g a b z := by
  induction p with
  | lowΩ l => exact .lowΩ (by cases m with | zero => omega | succ i => rwa [s])
  | lowβ l => exact .lowβ l
  | add _ _ i j => exact .add i j
  | high l u v _ i => exact .high l u (by rw [s]; exact v) i
  | self l _ i => exact .self l i

private theorem levelMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (h : 0 < m) (H) :
    collapseLevel Ω n m H = collapseLevel A n m H := by
  funext a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    rw [collapseLevel_eq,collapseLevel_eq (Ω := A)]
    refine (collapseStep_congr (fun _ _ => rfl) ih).trans ?_
    have E : ∀ b z, Hull Ω n m H (collapseLevel A n m H) a b z = Hull A n m H (collapseLevel A n m H) a b z :=
      fun _ _ => propext ⟨hullMove s h,hullMove (fun i => (s i).symm) h⟩
    simp only [collapseStep,Candidate,E,s]

private theorem thetaMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (h : 0 < m) :
    theta Ω n m = theta A n m := by
  rw [theta.eq_1,theta.eq_1 A]
  split
  · rw [levelMove s n m h]
    congr 1
    funext k
    split
    · rename_i l
      exact thetaMove s n k (h.trans l)
    · rfl
  · rfl
termination_by n-m

private theorem bigMove (s : ∀ i, A (i+1) = Ω (i+1)) (n k m : ℕ) (h : 0 < m) :
    bigTheta Ω n k m = bigTheta A n k m := by
  rw [bigTheta.eq_1,bigTheta.eq_1 A,thetaMove s n m h]
  split
  · rw [bigMove s n k (m+1) (by omega)]
  · rfl
termination_by n-m

private theorem supMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) :
    thetaSup Ω n (m+1) = thetaSup A n (m+1) := by
  unfold thetaSup
  exact congrArg iSup (funext fun k => bigMove s n k _ (by omega))

theorem high_sup (s : ∀ i, A (i+1)=Ω (i+1)) (m : ℕ) :
    thetaLimSup Ω (m+1)=thetaLimSup A (m+1) := by
  unfold thetaLimSup
  simp only [supMove s]

include L M in
private theorem sub_move (s : ∀ i, A (i+1)=Ω (i+1)) {p x : O}
    (hp : IsPrincipal (· + ·) p) (hp0 : Ω 0 ≤ p) (hp1 : p < Ω 1) (h : Sub Ω 0 p x) :
    ∃ q, p ≤ q ∧ Sub A 0 q x ∧ IsPrincipal (· + ·) q ∧ q < Ω 1 := by
  induction h with
  | refl => exact ⟨_,le_rfl,.refl,hp,hp1⟩
  | summand he hlt _ ih =>
    obtain ⟨q,hq,hs,hP,h1⟩ := ih
    exact ⟨q,hq,.summand he hlt hs,hP,h1⟩
  | @app k z hk hz hs ih =>
    cases k with
    | zero =>
      have h1 := thetaLim_lt (k := 0) L hz
      have ht : TLim Ω 1 (thetaLim Ω 0 z) := .lowΩ h1
      have hle : p≤starLim Ω 0 (thetaLim Ω 0 z) := (starLim_isGreatest_P (m := 0) L ht).2
        (Or.inr ⟨.app hk hz hs,hp,hp0,hp1⟩)
      exact ⟨_,hle.trans (starLim_le_self L ht h1),.refl,thetaLim_principal L _ _,h1⟩
    | succ k =>
      obtain ⟨q,hq,ht,hP,h1⟩ := ih
      have hi := mu_upper_theta L (M := M) s (Nat.succ_pos k)
      rw [← hi,high_sup s] at *
      exact ⟨q,hq,.app hk hz ht,hP,h1⟩

include L M in
theorem star_transfer (s : ∀ i, A (i+1)=Ω (i+1)) {x b : O}
    (xd : x < thetaLimSup Ω 1) (ba : A 0 ≤ b) (h : starLim A 0 x < b) :
    starLim Ω 0 x < b := by
  have xda := xd.trans_eq (high_sup s 0)
  have T := ((dom0_iff L).1 xd).1
  have U := ((dom0_iff M).1 xda).1
  rcases (starLim_isGreatest_P (m := 0) L T).1 with z | ⟨hx,P,lo,hi⟩
  · exact z.trans_lt ((M.pos 0).trans_le ba)
  obtain ⟨q,Lq,Qt,Qp,Qu⟩ := sub_move L (M := M) s P lo hi hx
  rcases lt_or_ge q (A 0) with l | l
  · exact Lq.trans_lt (l.trans_le ba)
  · exact Lq.trans_lt (((starLim_isGreatest_P (m := 0) M U).2
      (.inr ⟨Qt,Qp,l,by rwa [s 0]⟩)).trans_lt h)

include L M in
theorem nested_alphaPlus (s : ∀ i, A (i+1)=Ω (i+1))
    (T : IsTheta0 Ω (A 0)) (D : argD Ω (A 0) ≠ 0) {b : O}
    (lo : A 0 < b) (hi : b < alphaPlus Ω (A 0)) (P : IsPrincipal (· + ·) b) :
    alphaPlus A b ≤ alphaPlus Ω (A 0) := by
  let δ := argD Ω (A 0)
  have E := alphaPlus_eq_thetaLim_alpha L M s rfl T D
  have ha : δ < thetaLimSup Ω 1 := (Ordinal.mul_div_le _ _).trans_lt (T.spec L).1
  have hA : δ < thetaLimSup A 1 := ha.trans_eq (high_sup s 0)
  have hb := (theta_trans L M s T D lo hi P).2
  have hd := (hb.spec M).1
  have bh := (hb.spec M).2.2
  have Q : starLim A 0 δ < A 0 :=
    star_transfer M L (fun i => (s i).symm) hA T.2.2.1 (argD_mem_TRestr L T).2
  have B : arg0 A b < δ := by
    rw [E,← bh] at hi
    rcases (thetaLim_lt_thetaLim_iff M hd hA).1 hi with h | h
    · exact h.1
    · rw [bh] at h
      exact (lo.not_ge (h.trans Q.le)).elim
  have C : arg0 A b+1 ≤ δ := Order.add_one_le_iff.2 B
  rw [E]
  unfold alphaPlus
  rcases C.eq_or_lt with eq | lt
  · rw [eq]
  · refine ((thetaLim_lt_thetaLim_iff M ((lt_alphaPlus M hb).2) hA).2 (.inl ⟨lt,?_⟩)).le
    have xT := TLim_mono M (hb.spec M).2.1 1 (by decide)
    have T1 : TLim A 1 (1:O) := .lowΩ (M.one_lt 0)
    have S := starLim_add_le (m := 0) M xT T1
    have xS : starLim A 0 (arg0 A b) < b := (starLim_lt_thetaLim M hd).trans_eq bh
    have one : starLim A 0 1 ≤ 1 := starLim_le_self M T1 (M.one_lt 0)
    have one_b : 1 < b := by
      have eps := (eps_of_argD_ne_zero L T D).1
      exact (one_lt_of_eps eps).trans lo
    exact S.trans_lt ((max_lt xS (one.trans_lt one_b)).trans (hi.trans_eq E))

end

theorem base_upper_same {t a : O} (te : IsE1 t) (ta : t ≤ a) (ai : a < infOp t) :
    ∀ i,baseΩ a (i+1)=baseΩ t (i+1) := by
  have C : baseCard a=baseCard t := by
    have h := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (ai.trans (infOp_lt_baseΩ_one te)))
    exact le_antisymm (max_le (le_max_left _ _) h) (max_le_max le_rfl (card_le_card ta))
  intro i
  rw [baseΩ_succ,baseΩ_succ,C]

theorem nested_epsilon_window {t a b : O} (te : IsE1 t) (ae : IsEps a) (be : IsEps b)
    (ta : t < a) (ai : a < infOp t) (ab : a < b) (bi : b < alphaPlus (baseΩ t) a) :
    lambdaOp (baseΩ a) (baseΩ b) b < alphaPlus (baseΩ t) a ∧
      muOp (baseΩ a) (baseΩ b) b < alphaPlus (baseΩ t) a := by
  let L := baseLadder te
  let A := baseLadder (.inr ae)
  let B := baseLadder (.inr be)
  have U := base_upper_same te ta.le ai
  have T := evalTheta te (epsP₁₉ ae) ta.le ai
  have D := epsilon_delta_ne_zero te ae ta T
  have T' : IsTheta0 (baseΩ t) (baseΩ a 0) := by rwa [baseΩ_zero]
  have D' : argD (baseΩ t) (baseΩ a 0) ≠ 0 := by rwa [baseΩ_zero]
  have ab' : baseΩ a 0<b := by rwa [baseΩ_zero]
  have bi' : b < alphaPlus (baseΩ t) (baseΩ a 0) := by rwa [baseΩ_zero]
  have Q := (theta_trans L A U T' D' ab' bi' (epsP₁₉ be).1).2
  have bd := (nested_alphaPlus L A U T' D' ab' bi' (epsP₁₉ be).1).trans_eq
    (by rw [baseΩ_zero])
  have Db := epsilon_delta_ne_zero (.inr ae) be ab
    (evalTheta (.inr ae) (epsP₁₉ be) ab.le ((TLim_zero_iff_lt_oneInf A Q.2.2.2).1 Q.1))
  exact ⟨(lambdaOp_lt_alphaPlus' A B (baseΩ_zero b) Q).trans_le bd,
    ((lemma_3_7_bounds A B (baseΩ_zero b) Q Db).1).trans_le bd⟩

end
end LogicUnity.CrossRepo.Wilken2021W147AlphaPlusWindowClosure
open LogicUnity.CrossRepo.Wilken2021W147AlphaPlusWindowClosure
#print axioms star_transfer
#print axioms nested_alphaPlus
#print axioms nested_epsilon_window

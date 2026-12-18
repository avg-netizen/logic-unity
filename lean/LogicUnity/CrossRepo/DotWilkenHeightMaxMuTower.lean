import LogicUnity.CrossRepo.DotWilkenHeightTowerDescent
import LogicUnity.CrossRepo.Wilken2021W147AlphaPlusWindowClosure

namespace LogicUnity.CrossRepo.DotWilkenHeightTowerDescent
open Ordinal Wilken2021
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
open Wilken2021W147AlphaPlusWindowClosure (nested_epsilon_window base_upper_same)

section RebaseHigh
variable {Ω A : ℕ→O}
private theorem hull_move (s : ∀ i, A (i+1) = Ω (i+1)) {n m : ℕ}
    (hm : 0 < m) {H g a b x} (h : Hull Ω n m H g a b x) : Hull A n m H g a b x := by
  induction h with
  | lowΩ h =>
    apply Hull.lowΩ
    cases m with
    | zero => omega
    | succ i => rwa [s]
  | lowβ h => exact Hull.lowβ h
  | add _ _ i j => exact Hull.add i j
  | @high k x hk hn hx _ ih => exact Hull.high hk hn (by rwa [s]) ih
  | self hx _ ih => exact Hull.self hx ih

private theorem highTheta (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (hm : 0 < m) :
    theta Ω n m = theta A n m := by
  rw [theta.eq_1, theta.eq_1 A]
  split
  · unfold collapseLevel
    congr 1
    funext a ih
    unfold collapseStep Candidate
    rw [s]
    have he : (fun k => if _ : m < k then theta Ω n k else fun _ => 0) =
        (fun k => if _ : m < k then theta A n k else fun _ => 0) := by
      funext k
      split
      · exact highTheta s n k (by omega)
      · rfl
    have hh : ∀ H g, Hull Ω n m H g = Hull A n m H g := by
      intro H g
      funext x y z
      exact propext ⟨hull_move s hm, hull_move (fun i => (s i).symm) hm⟩
    rw [he, hh]
  · rfl
termination_by n - m

private theorem highBig (s : ∀ i, A (i+1) = Ω (i+1)) (n k m : ℕ) (hm : 0 < m) :
    bigTheta Ω n k m = bigTheta A n k m := by
  rw [bigTheta.eq_1, bigTheta.eq_1 A, highTheta s n m hm]
  split
  · rw [highBig s n k (m+1) (by omega)]
  · rfl
termination_by n - m

private theorem highSup (s : ∀ i, A (i+1) = Ω (i+1)) (m : ℕ) :
    thetaLimSup Ω (m+1) = thetaLimSup A (m+1) := by
  unfold thetaLimSup thetaSup
  simp only [highBig s _ _ (m+1) (Nat.succ_pos m)]

private theorem highLim (s : ∀ i, A (i+1) = Ω (i+1)) (m : ℕ) :
    thetaLim Ω (m+1) = thetaLim A (m+1) := by
  funext x
  unfold thetaLim limIndex thetaSup
  simp only [highBig s _ _ (m+1+1) (Nat.succ_pos _), highTheta s _ (m+1) (Nat.succ_pos _)]
private theorem it_move (s : ∀ i, A (i+1) = Ω (i+1)) {B : ℕ → Ordinal.{0}}
    {n x y} (h : IT Ω B n x y) : IT A B n x y := by
  induction h with
  | par h => exact .par h
  | add a b c d e _ _ f i j => exact .add a b c d e i j f
  | @theta n k z w hd _ ih =>
    rw [highLim s]; rw [highSup s (k+1)] at hd
    exact .theta hd ih

end RebaseHigh

private theorem alphaPlus_lt_inf {t a : O} (te : IsE1 t) (ae : IsEps a)
    (ta : t<a) (ai : a < infOp t) : alphaPlus (baseΩ t) a < infOp t := by
  let B := baseΩ t
  let L := baseLadder te
  have T := evalTheta te (epsP₁₉ ae) ta.le ai
  have ad := (lt_alphaPlus L T).2
  have ad2 : arg0 B a+1<B 2 := by
    apply ad.trans_le
    unfold thetaLimSup
    apply Ordinal.iSup_le
    intro i
    exact (thetaSup_lt L (by omega)).le
  have T1 : TLim B 0 1 := by
    rcases te with rfl|ep
    · have D : TLim B 0 (thetaLim B 0 0) := .high le_rfl (L.pos 2) (.lowΩ (L.pos 0))
      rw [thetaLim_zero L,baseΩ_zero] at D
      exact D
    · exact .lowΩ (one_lt_of_eps ep)
  have TA : TLim B 0 (alphaPlus B a) :=
    .high le_rfl ad2 (.add (T.spec L).2.1 T1)
  rw [←baseΩ_zero t,infOp_eq_oneInf L te]
  exact (TLim_zero_iff_lt_oneInf L (thetaLim_lt L ad)).1 TA

private theorem mu_rebase_window {t a b : O} (te : IsE1 t) (ae : IsEps a)
    (be : IsEps b) (ta : t<a) (ai : a < infOp t)
    (ab : a<b) (bi : b<alphaPlus (baseΩ t) a) : muBase t b=muBase a b := by
  have T := evalTheta te (epsP₁₉ ae) ta.le ai
  have D : argD (baseΩ t) a≠0 := by
    obtain ⟨d,_,E⟩ := T.spec (baseLadder te)
    have B := (thetaLim_epsilon_iff (baseLadder te) (m:=0) d).1 (by rw [E,baseΩ_zero]; exact ⟨ae,ta⟩)
    intro hd
    have e := lvl_add_mod0 (Ω := baseΩ t) (arg0 (baseΩ t) a)
    unfold argD at hd
    rw [hd,zero_add] at e
    exact B.not_gt (e ▸ mod_lt _ ((baseLadder te).pos 1).ne')
  let L := baseLadder te
  let N := baseLadder (.inr ae)
  let B := baseLadder (.inr be)
  have Hs := base_upper_same te ta.le ai
  have Tx : IsTheta0 (baseΩ t) (baseΩ a 0) := by simpa only [baseΩ_zero] using T
  have Dx : argD (baseΩ t) (baseΩ a 0)≠0 := by simpa only [baseΩ_zero] using D
  have al : baseΩ a 0<b := by simpa only [baseΩ_zero] using ab
  have ap : b<alphaPlus (baseΩ t) (baseΩ a 0) := by simpa only [baseΩ_zero] using bi
  obtain ⟨P,Q⟩ := theta_trans L N Hs Tx Dx al ap (epsP₁₉ be).1
  have DP := argD_trans L N Hs P Q (by simpa only [baseΩ_zero] using ta.trans ab) al
  have upper : baseΩ t 1=baseΩ a 1 := (Hs 0).symm
  have pInf := (TLim_zero_iff_lt_oneInf L P.2.2.2).1 P.1
  have qInf := (TLim_zero_iff_lt_oneInf N Q.2.2.2).1 Q.1
  have hi : baseΩ b 0<oneInf (baseΩ t) := (baseΩ_zero b).trans_lt pInf
  have hi' : baseΩ b 0<oneInf (baseΩ a) := (baseΩ_zero b).trans_lt qInf
  have low : baseΩ t 0≤baseΩ b 0 := by simpa only [baseΩ_zero] using (ta.trans ab).le
  have er : ω ^ baseΩ b 0 = baseΩ b 0 := be
  obtain ⟨_,_,J⟩ := IT.total L B hi low (by simpa only [baseΩ_zero] using argD_mem_TRestr L P)
  obtain ⟨_,q,_,V,Qe,_⟩ := IT.divideOmega L B hi low er J (lvl_dvd 0 _)
  obtain ⟨k,K⟩ := exists_lim_nat q
  have tr := V.tsub L B hi
  rw [K] at tr
  have ss : ∀ e, Summand e (limPart q) → Summand e (limPart q+(k:ℕ)) :=
    fun e h => summand_add_left h ((natCast_lt_omega0 k).trans_le (by
      simpa only [opow_one] using opow_le_opow_right (a:=ω) omega0_pos (show 1≤e+1 from le_add_self)))
  have U : TRestr (baseΩ t) (baseΩ b 0) (limPart q) :=
    ⟨TLim_of_summands_subset L tr.1 ss,(starLim_le_of_summands L (TLim_mono L tr.1 1 (by decide)) ss).trans_lt tr.2⟩
  obtain ⟨_,_,j⟩ := IT.total L B hi low U
  have iota := (iotaT_eq L B hi j).trans (iotaT_eq N B hi' (it_move Hs j)).symm
  have qe : argD (baseΩ t) b / baseΩ t 1=q := by rw [Qe,Ordinal.mul_div_cancel _ (L.pos 1).ne']
  unfold muBase muOp
  rw [←DP,←upper,qe]
  simp only [iota]

/-- Prepend a genuine μ successor and retain all later μ-admissibility
conditions by the checked base-change and window bounds. -/
theorem prepend_mu_reference {t a z : O} {s : List O} (te : IsE1 t) (ae : IsEps a)
    (ta : t<a) (ai : a < infOp t) (R : RefEnd a s z)
    (head : ∀ b, s.head?=some b→b≤muBase t a) :
    RefEnd t (a::s) z ∧ a<z ∧ IsEps z ∧ z<alphaPlus (baseΩ t) a := by
  have cap := alphaPlus_lt_inf te ae ta ai
  induction R with
  | @first b ab be bi =>
    have hh := (head b rfl).trans_lt (evalMuBounds te ae ta ai).1
    exact ⟨.step (.first ta ae ai) ab be (hh.trans cap) (head b rfl),ab,be,hh⟩
  | @step s b c R bc ce ci M ih =>
    have keep (x : O) (hx : s.head?=some x) : x≤muBase t a := by
      apply head x
      cases s with
      | nil => exact False.elim (R.ne_nil rfl)
      | cons y t => exact hx
    obtain ⟨P,ab,be,bi⟩ := ih keep
    have W := (nested_epsilon_window te ae be ta ai ab bi).2
    have cw := M.trans_lt W
    have C : c≤muBase t b := (mu_rebase_window te ae be ta ai ab bi).symm ▸ M
    have E : a :: (s++[c])=(a::s)++[c] := rfl
    rw [E]
    exact ⟨.step P bc ce (cw.trans cap) C,ab.trans bc,ce,cw⟩

/-- The descent tower of arithmetically admissible reference points.
Length n+1, with the collapse nesting dropping at each rebasing. -/
noncomputable def muTowerReference (t : O) : ℕ → List O
  | 0 => []
  | n+1 => let a := nest (baseΩ t) (n+1) 0
           a :: muTowerReference a n

private theorem nest_from_base_bounds {t : O} (te : IsE1 t) {n : ℕ} (hn:0<n) :
    let a := nest (baseΩ t) n 0
    IsEps a ∧ t<a ∧ a < infOp t := by
  let L := baseLadder te
  have E := nest_epsilon_generic L hn
  have q := (nest_eq L (Nat.zero_le n))
  have l := (lt_thetaSup L (n:=n+1) (j:=0) (Nat.zero_lt_succ n) 1)
  have x : nest (baseΩ t) n 0<oneInf (baseΩ t) :=
    (q.trans_lt l).trans_le (Ordinal.le_iSup (fun k=>thetaSup (baseΩ t) (k+1) 0) n)
  exact ⟨E.1,(baseΩ_zero t).symm ▸ E.2,(infOp_eq_oneInf L te).symm ▸ x⟩

theorem muTowerReference_length (t : O) (n : ℕ) : (muTowerReference t n).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [muTowerReference,List.length_cons,ih]

theorem muTowerReference_valid (t : O) (te : IsE1 t) (n : ℕ) :
    ∃ z, RefEnd t (muTowerReference t (n+1)) z := by
  induction n generalizing t with
  | zero =>
    obtain ⟨E,L,H⟩ := nest_from_base_bounds te (Nat.zero_lt_succ 0)
    exact ⟨nest (baseΩ t) 1 0,.first L E H⟩
  | succ n ih =>
    let a := nest (baseΩ t) (n+1+1) 0
    let b := nest (baseΩ a) (n+1) 0
    obtain ⟨E,L,H⟩ := nest_from_base_bounds te (Nat.zero_lt_succ (n+1))
    have Ea : IsE1 a := .inr E
    obtain ⟨z,R⟩ := ih a Ea
    have eq := mu_nest_descends (baseLadder te) (baseLadder Ea) (n+1+1) (by omega)
      (baseΩ_zero a) (by
        rw [baseΩ_zero,←infOp_eq_oneInf (baseLadder te) te]
        exact H)
    have M : muBase t a=b := by simpa only [muBase,Nat.add_sub_cancel] using eq
    have hhead : (muTowerReference a (n+1)).head?=some b := rfl
    have head (x : O) (hx : (muTowerReference a (n+1)).head?=some x) : x≤muBase t a := by
      exact (Option.some.inj (hx.symm.trans hhead)).le.trans_eq M.symm
    exact ⟨z,(prepend_mu_reference te E L H R head).1⟩

/-- This is a family of genuinely μ-admissible candidates of unbounded
length, unlike the finite-coefficient localization family. Whether their
evaluated points match the required native row-two chains is separate. -/
theorem unbounded_wilken_mu_reference_families (n : ℕ) :
    ∃ (s : List O) (z : O), s.length=n+1 ∧ RefEnd 1 s z := by
  obtain ⟨z,H⟩ := muTowerReference_valid 1 (.inl rfl) n
  exact ⟨muTowerReference 1 (n+1),z,muTowerReference_length _ _,H⟩


inductive ExactMuEnd (t : O) : List O → O → Prop where
  | first {a} : t<a → IsEps a → a < infOp t → ExactMuEnd t [a] a
  | step {s a b} : ExactMuEnd t s a → a<b → IsEps b → b < infOp t →
    b=muBase t a → ExactMuEnd t (s++[b]) b

theorem ExactMuEnd.refEnd {t a : O} {s : List O} (R : ExactMuEnd t s a) : RefEnd t s a := by
  induction R with
  | first lo ep hi => exact .first lo ep hi
  | step _ lo ep hi eq ih => exact .step ih lo ep hi eq.le

theorem prepend_exact_mu_reference {t a z : O} {s : List O} (te : IsE1 t) (ae : IsEps a)
    (ta : t<a) (ai : a < infOp t) (R : ExactMuEnd a s z)
    (head : s.head?=some (muBase t a)) : ExactMuEnd t (a::s) z := by
  have cap := alphaPlus_lt_inf te ae ta ai
  induction R with
  | @first b ab be bi =>
    have E : b=muBase t a := Option.some.inj head
    have bw : b<alphaPlus (baseΩ t) a := E.trans_lt (evalMuBounds te ae ta ai).1
    exact .step (.first ta ae ai) ab be (bw.trans cap) E
  | @step s b c R bc ce ci E ih =>
    have keep : s.head?=some (muBase t a) := by
      cases s with
      | nil => exact False.elim (R.refEnd.ne_nil rfl)
      | cons y t => exact head
    have K (x : O) (hx : s.head?=some x) : x≤muBase t a :=
      (Option.some.inj (hx.symm.trans keep)).le
    obtain ⟨_,ab,be,bi⟩ := prepend_mu_reference te ae ta ai R.refEnd K
    have W := (nested_epsilon_window te ae be ta ai ab bi).2
    have cw := E.trans_lt W
    have C : c=muBase t b := E.trans (mu_rebase_window te ae be ta ai ab bi).symm
    change ExactMuEnd t ((a::s)++[c]) c
    exact .step (ih keep) bc ce (cw.trans cap) C

theorem muTowerReference_exact (t : O) (te : IsE1 t) (n : ℕ) :
    ∃ z, ExactMuEnd t (muTowerReference t (n+1)) z := by
  induction n generalizing t with
  | zero =>
    obtain ⟨E,L,H⟩ := nest_from_base_bounds te (Nat.zero_lt_succ 0)
    exact ⟨nest (baseΩ t) 1 0,.first L E H⟩
  | succ n ih =>
    let a := nest (baseΩ t) (n+1+1) 0
    let b := nest (baseΩ a) (n+1) 0
    obtain ⟨E,L,H⟩ := nest_from_base_bounds te (Nat.zero_lt_succ (n+1))
    have Ea : IsE1 a := .inr E
    obtain ⟨z,R⟩ := ih a Ea
    have eq := mu_nest_descends (baseLadder te) (baseLadder Ea) (n+1+1) (by omega)
      (baseΩ_zero a) (by
        rw [baseΩ_zero,←infOp_eq_oneInf (baseLadder te) te]
        exact H)
    have M : muBase t a=b := by simpa only [muBase,Nat.add_sub_cancel] using eq
    have hhead : (muTowerReference a (n+1)).head?=some b := rfl
    exact ⟨z,prepend_exact_mu_reference te E L H R (hhead.trans (congrArg some M.symm))⟩

#print axioms prepend_mu_reference
#print axioms unbounded_wilken_mu_reference_families
#print axioms muTowerReference_exact
end LogicUnity.CrossRepo.DotWilkenHeightTowerDescent

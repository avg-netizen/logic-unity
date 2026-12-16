import LogicUnity.CrossRepo.Wilken2021BaseFine
import LogicUnity.CrossRepo.Wilken2021Upsilon

noncomputable section
open Ordinal Order
namespace LogicUnity.CrossRepo.Wilken2021
variable {Ω Ω' : ℕ → Ordinal.{0}} {σ τ ξ : Ordinal.{0}}

private theorem compareInf (L : Ladder Ω) (L' : Ladder Ω') (h0 : Ω 0 ≤ Ω' 0) :
    oneInf Ω ≤ oneInf Ω' := by
  have aux : ∀ x < oneInf Ω, ∀ y n, BT Ω' Ω n y x → x ≤ y := by
    intro x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      intro hx y n h
      by_contra! lt
      obtain ⟨m,z,t⟩ := BT.surj L' L h0 ((TLim_zero_iff_lt_oneInf L
        (lt.trans (hx.trans (oneInf_lt L)))).mpr (lt.trans hx))
      exact (ih y lt (lt.trans hx) z m t).not_gt ((BT.lt_iff L' L t h).mpr lt)
  by_contra! lt
  have l := lt.trans (oneInf_lt L)
  obtain ⟨n,y,t⟩ := BT.surj L' L h0 ((TLim_zero_iff_lt_oneInf L l).mpr lt)
  have f := BT.facts L' L t
  exact (aux _ lt y n t).not_gt ((TLim_zero_iff_lt_oneInf L' ((f.2.2.1 1).mpr l)).mp f.1)

theorem oneInf_eq_of_base_eq (L : Ladder Ω) (L' : Ladder Ω') (h0 : Ω 0 = Ω' 0) :
    oneInf Ω = oneInf Ω' := le_antisymm (compareInf L L' h0.le) (compareInf L' L h0.ge)

theorem infOp_eq_oneInf (L : Ladder Ω) (hτ : IsE1 (Ω 0)) : infOp (Ω 0) = oneInf Ω :=
  oneInf_eq_of_base_eq (baseLadder hτ) L (baseΩ_zero _)

theorem infOp_mono_le (hσ : IsE1 σ) (hτ : IsE1 τ) (h : σ ≤ τ) : infOp σ ≤ infOp τ :=
  compareInf (baseLadder hσ) (baseLadder hτ) (by rwa [baseΩ_zero,baseΩ_zero])

section Shared
variable (E : ∀ k, Ω (k+1) = Ω' (k+1)) {n : ℕ}
include E

private theorem highHull {m : ℕ} (hm : 0 < m) {a b x : Ordinal.{0}}
    (hi : ∀ k, m < k → k < n → theta Ω n k = theta Ω' n k)
    (lo : ∀ z < a, theta Ω n m z = theta Ω' n m z) (h : C Ω n m a b x) : C Ω' n m a b x := by
  induction h with
  | lowΩ u => exact .lowΩ (by cases m with | zero => contradiction | succ k => rwa [← E k])
  | lowβ u => exact .lowβ u
  | add _ _ i j => exact .add i j
  | @high k z mk kn u _ i =>
    rw [hi k mk kn]
    exact .high mk kn (by rw [← E (k+1)]; exact u) i
  | @self z u _ i => rw [lo z u]; exact .self u i

private theorem highLe {m : ℕ} (hm : 0 < m) (mn : m < n) (a : Ordinal.{0})
    (hi : ∀ k, m < k → k < n → theta Ω n k = theta Ω' n k)
    (lo : ∀ z < a, theta Ω n m z = theta Ω' n m z) : theta Ω n m a ≤ theta Ω' n m a := by
  by_cases l : theta Ω' n m a < Ω' (m+1)
  · obtain ⟨_,cl,mem⟩ := theta_spec mn l
    refine theta_le_of_candidate mn ⟨by rwa [E],fun x hx lx => cl x (highHull E hm hi lo hx)
      (by rwa [← E]), ?_⟩
    exact highHull (fun k => (E k).symm) hm (fun k u v => (hi k u v).symm)
      (fun z u => (lo z u).symm) mem
  exact (theta_le mn).trans ((E m).le.trans (le_of_not_gt l))

private theorem highEq (m : ℕ) (hm : 0 < m) (mn : m < n) : theta Ω n m = theta Ω' n m := by
  have hi : ∀ k, m < k → k < n → theta Ω n k = theta Ω' n k := by
    intro k u v
    exact highEq k (hm.trans u) v
  funext a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    exact le_antisymm (highLe E hm mn a hi ih) (highLe (fun k => (E k).symm) hm mn a
      (fun k u v => (hi k u v).symm) (fun z u => (ih z u).symm))
termination_by n - m

variable (L : Ladder Ω)
include L

-- Low self-applications in a closed hull can be replaced by parameters.
private theorem backHull (hn : 0 < n) {a b x : Ordinal.{0}} (a2 : a < Ω 2)
    (bl : b < Ω 1) (cl : ∀ y, C Ω n 0 a b y → y < Ω 1 → y < b)
    (h : C Ω n 0 a b x) (c : Ordinal.{0}) : C Ω' n 0 c b x := by
  induction h with
  | lowΩ u => exact .lowβ (cl _ (.lowΩ u) (u.trans (L.lt_succ 0)))
  | lowβ u => exact .lowβ u
  | add _ _ i j => exact .add i j
  | @high k z mk kn u _ i =>
    rw [highEq E k mk kn]
    exact .high mk kn (by rw [← E (k+1)]; exact u) i
  | @self z u t _ =>
    exact .lowβ (cl _ (.self u t) (theta_lt_of_Tp L hn (Tp_of_lt_dom L
      (lt_dom L le_rfl hn bl.le t (u.trans a2)))))

-- Reserve a prefix D built entirely at higher levels. Its collapse pays for
-- all the extra parameters; addition on the left keeps self-indices ordered.
private theorem shifted (hn : 0 < n) {D : Ordinal.{0}} (d2 : D < Ω 2)
    (mem : ∀ a b, C Ω n 0 a b D) (pay : Ω' 0 ≤ theta Ω n 0 D) (dl : theta Ω n 0 D < Ω 1)
    (a : Ordinal.{0}) (a2 : a < Ω 2) (l : theta Ω n 0 (D+a) < Ω 1) :
    theta Ω' n 0 a ≤ theta Ω n 0 (D+a) := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    let b := theta Ω n 0 (D+a)
    have ab := L.principal 2 d2 a2
    obtain ⟨_,cl,ma⟩ := theta_spec hn l
    have base : Ω' 0 ≤ b := by
      by_cases e : a = 0
      · simpa [b,e] using pay
      exact pay.trans (theta_lt_theta hn (lt_add_of_pos_right D (pos_iff_ne_zero.mpr e)) l (mem _ _) dl).le
    have fwd : ∀ x, C Ω' n 0 a b x → C Ω n 0 (D+a) b x := by
      intro x hx
      induction hx with
      | lowΩ u => exact .lowβ (u.trans_le base)
      | lowβ u => exact .lowβ u
      | add _ _ i j => exact .add i j
      | @high k z mk kn u _ i =>
        rw [← highEq E k mk kn]
        exact .high mk kn (by rw [E (k+1)]; exact u) i
      | @self z u _ i =>
        have dz : C Ω n 0 (D+a) b (D+z) := .add (mem _ _) i
        have v := add_lt_add_right u D
        have t := theta_lt_of_Tp L hn (Tp_of_lt_dom L (lt_dom L le_rfl hn l.le dz (v.trans ab)))
        exact .lowβ ((ih z u (u.trans a2) t).trans_lt (theta_lt_theta hn v l dz t))
    refine theta_le_of_candidate hn ⟨by rw [← E]; exact l,fun x hx lx => cl x (fwd x hx)
      (by rw [E]; exact lx), ?_⟩
    apply backHull E L hn ab l cl _ a
    exact mem_of_summands L fun e he => summand_mem L hn ma e (summand_add_right he)

private theorem stageIncl {m : ℕ} (hm : 0 < m) (hpay : Ω' 0 ≤ thetaSup Ω m 0)
    {x : Ordinal.{0}} (hx : T Ω' (m+1) 0 x) : T Ω (m+1) 0 x := by
  let D := bigTheta Ω (m+1) 1 1
  have hn : 0 < m+1 := Nat.zero_lt_succ _
  have h1 : 1 < m+1 := by omega
  have dc := bigTheta_collapse L h1 1
  have d2 : D < Ω 2 := dc.1
  have mem : ∀ a b, C Ω (m+1) 0 a b D := dc.2 0 (by decide)
  have eq : theta Ω (m+1) 0 D = thetaSup Ω m 0 := by
    rw [← bigTheta_one_eq L 0 hm, bigTheta_of_lt h1]
  have dl : theta Ω (m+1) 0 D < Ω 1 := eq.trans_lt (thetaSup_lt L hm)
  have pay := hpay.trans eq.ge
  induction hx with
  | lowΩ u =>
    exact (T_iff_lt_thetaSup L hn ((u.trans_le pay).trans dl)).mpr
      ((u.trans_le hpay).trans (thetaSup_lt_succ L hm))
  | lowβ u => exact (zero_le.not_gt u).elim
  | add _ _ i j => exact .add i j
  | @high k z mk kn u _ i =>
    rw [← highEq E k mk kn]
    exact .high mk kn (by rw [E (k+1)]; exact u) i
  | @self z u _ i =>
    have z2 : z < Ω 2 := by rw [E 1]; exact u
    have dz : T Ω (m+1) 0 (D+z) := .add (mem _ _) i
    have v := L.principal 2 d2 z2
    have t := theta_lt_of_Tp L hn (Tp_of_lt_dom L (lt_dom L le_rfl hn zero_le dz v))
    have r := shifted E L hn d2 mem pay dl z z2 t
    exact (T_iff_lt_thetaSup L hn (r.trans_lt t)).mpr
      (r.trans_lt ((T_iff_lt_thetaSup L hn t).mp (.self v dz)))

private theorem sharedBound (L' : Ladder Ω') (h : Ω' 0 < oneInf Ω) : oneInf Ω' ≤ oneInf Ω := by
  obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.mp h
  by_contra! lt
  obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.mp lt
  let r := k+m+1
  have hr : 0 < r := Nat.zero_lt_succ _
  have pay : Ω' 0 ≤ thetaSup Ω r 0 := hm.le.trans (thetaSup_mono L (Nat.zero_lt_succ m) (by unfold r; omega))
  have t := (T_iff_lt_thetaSup L' (Nat.zero_lt_succ k) (hk.trans (thetaSup_lt L' (Nat.zero_lt_succ k)))).mpr hk
  have s := stageIncl E L hr pay (T_mono L' (Nat.zero_lt_succ k) (show k+1 ≤ r+1 by unfold r; omega) t)
  exact (lt_irrefl _ ((TLim_zero_iff_lt_oneInf L (oneInf_lt L)).mp
    ((TLim_iff L).mpr ⟨_,Nat.zero_lt_succ r,s⟩)))
end Shared

theorem infOp_le_of_lt_infOp (hσ : IsE1 σ) (hτ : IsE1 τ) (h1 : σ ≤ τ) (h2 : τ < infOp σ) :
    infOp τ ≤ infOp σ := by
  let A : ℕ → Ordinal.{0} := fun k => if k = 0 then σ else baseΩ τ k
  have a0 : A 0 = σ := rfl
  have E : ∀ k, A (k+1) = baseΩ τ (k+1) := fun _ => rfl
  have L := baseLadder hτ
  have S := baseLadder hσ
  have LA : Ladder A := by
    refine ⟨by rw [a0,← baseΩ_zero σ]; exact S.zero_pos,
      by rw [a0,← baseΩ_zero σ]; exact S.principal_zero,L.card_ord,L.regular,L.aleph0_lt,?_⟩
    intro m
    cases m with
    | zero => exact (Ordinal.card_le_card (show A 0 ≤ baseΩ τ 0 by rwa [a0,baseΩ_zero])).trans_lt (L.card_lt 0)
    | succ j => exact L.card_lt (j+1)
  have eq : infOp σ = oneInf A := oneInf_eq_of_base_eq S LA ((baseΩ_zero σ).trans a0.symm)
  rw [eq] at h2 ⊢
  exact sharedBound E LA L (by rwa [baseΩ_zero])

theorem infOp_eq_of_mem_Ico (hσ : IsE1 σ) (hτ : IsE1 τ) (h1 : σ ≤ τ) (h2 : τ < infOp σ) :
    infOp τ = infOp σ := le_antisymm (infOp_le_of_lt_infOp hσ hτ h1 h2) (infOp_mono_le hσ hτ h1)

theorem infOp_eq_upsilon_succ (hτ : IsE1 τ) (h1 : upsilon ξ ≤ τ) (h2 : τ < upsilon (ξ+1)) :
    infOp τ = upsilon (ξ+1) := by
  by_cases z : ξ = 0
  · rw [z,zero_add,upsilon_one] at h2 ⊢
    have h := one_le_Omega0 (baseLadder hτ)
    rw [baseΩ_zero] at h
    exact infOp_eq_of_mem_Ico (.inl rfl) hτ h h2
  rw [upsilon_succ z] at h2 ⊢
  exact infOp_eq_of_mem_Ico (isE1_upsilon z) hτ h1 h2

theorem infOp_mem_range_upsilon (hτ : IsE1 τ) : infOp τ ∈ Set.range upsilon := by
  obtain ⟨i,⟨a,b⟩,_⟩ := upsilon_segment τ
  exact ⟨i+1,(infOp_eq_upsilon_succ hτ a b).symm⟩

theorem no_upsilon_between_infOp (hτ : IsE1 τ) : ∀ ζ, ¬ (τ < upsilon ζ ∧ upsilon ζ < infOp τ) := by
  obtain ⟨i,⟨a,b⟩,_⟩ := upsilon_segment τ
  rintro ζ ⟨u,v⟩
  rw [infOp_eq_upsilon_succ hτ a b] at v
  exact (Order.succ_le_of_lt (upsilon_strictMono.lt_iff_lt.mp (a.trans_lt u))).not_gt
    (upsilon_strictMono.lt_iff_lt.mp v)

private theorem segExists (α : Ordinal.{0}) : ∃ p : Ordinal.{0} × ℕ,
    (p.1 = 0 ∨ IsSuccLimit p.1) ∧ upsilon (p.1 + p.2) ≤ α ∧ α < upsilon (p.1 + p.2 + 1) := by
  obtain ⟨i,h,_⟩ := upsilon_segment α
  obtain ⟨m,e⟩ := exists_lim_nat i
  refine ⟨(limPart i,m),?_,?_⟩
  · exact or_iff_not_imp_left.mpr fun z => Ordinal.isSuccLimit_iff.mpr
      ⟨z,Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (omega0_dvd_limPart _)⟩
  · simpa only [← e] using h

/-- Wilken 3.23: the limit and finite parts of the interval index. -/
def upsilonSeg (α : Ordinal.{0}) : Ordinal.{0} × ℕ := (segExists α).choose

theorem upsilonSeg_spec (α : Ordinal.{0}) :
    ((upsilonSeg α).1 = 0 ∨ IsSuccLimit (upsilonSeg α).1) ∧
    upsilon ((upsilonSeg α).1 + (upsilonSeg α).2) ≤ α ∧
    α < upsilon ((upsilonSeg α).1 + (upsilonSeg α).2 + 1) := (segExists α).choose_spec

private theorem lexIndex {a b : Ordinal.{0}} {i j : ℕ} (ha : a = 0 ∨ IsSuccLimit a)
    (h : a + i ≤ b + j) : a < b ∨ a = b ∧ i ≤ j := by
  rcases lt_trichotomy a b with l|e|g
  · exact .inl l
  · subst b
    refine .inr ⟨rfl,le_of_not_gt fun v => h.not_gt (add_lt_add_right ?_ a)⟩
    exact_mod_cast v
  · have s := ha.resolve_left (zero_le.trans_lt g).ne'
    have t : ∀ k : ℕ, b + k < a := by
      intro k
      induction k with
      | zero => simpa using g
      | succ k ih => rw [Nat.cast_succ,← add_assoc]; exact s.succ_lt ih
    exact ((t j).not_ge (le_self_add.trans h)).elim

theorem upsilonSeg_unique {α a : Ordinal.{0}} {m : ℕ} (ha : a = 0 ∨ IsSuccLimit a)
    (h1 : upsilon (a+m) ≤ α) (h2 : α < upsilon (a+m+1)) : upsilonSeg α = (a,m) := by
  obtain ⟨l,t⟩ := upsilonSeg_spec α
  have e := (upsilon_segment α).unique t ⟨h1,h2⟩
  apply toLex.injective
  exact le_antisymm (Prod.Lex.toLex_le_toLex.mpr (lexIndex l e.le))
    (Prod.Lex.toLex_le_toLex.mpr (lexIndex ha e.ge))

theorem upsilonSeg_mono {α β : Ordinal.{0}} (h : α ≤ β) : toLex (upsilonSeg α) ≤ toLex (upsilonSeg β) := by
  obtain ⟨l,t,_⟩ := upsilonSeg_spec α
  apply Prod.Lex.toLex_le_toLex.mpr
  apply lexIndex l
  exact Order.le_of_lt_succ (upsilon_strictMono.lt_iff_lt.mp ((t.trans h).trans_lt (upsilonSeg_spec β).2.2))

theorem upsilonSeg_eq_zero_iff {α : Ordinal.{0}} : upsilonSeg α = (0,0) ↔ α < upsilon 1 := by
  constructor
  · intro e
    simpa [e] using (upsilonSeg_spec α).2.2
  · intro h
    exact upsilonSeg_unique (.inl rfl) (by simp [upsilon_zero]) (by simpa using h)

theorem infOp_eq_upsilonSeg (hτ : IsE1 τ) :
    infOp τ = upsilon ((upsilonSeg τ).1 + (upsilonSeg τ).2 + 1) :=
  infOp_eq_upsilon_succ hτ (upsilonSeg_spec τ).2.1 (upsilonSeg_spec τ).2.2

#print axioms oneInf_eq_of_base_eq
#print axioms infOp_eq_oneInf
#print axioms infOp_mono_le
#print axioms infOp_le_of_lt_infOp
#print axioms infOp_eq_of_mem_Ico
#print axioms infOp_eq_upsilon_succ
#print axioms infOp_mem_range_upsilon
#print axioms no_upsilon_between_infOp
#print axioms upsilonSeg_spec
#print axioms upsilonSeg_unique
#print axioms upsilonSeg_mono
#print axioms upsilonSeg_eq_zero_iff
#print axioms infOp_eq_upsilonSeg
end LogicUnity.CrossRepo.Wilken2021

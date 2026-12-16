import LogicUnity.CrossRepo.Wilken2021MuBase
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {Ω A B G : ℕ → Ordinal.{0}} {x y z w : Ordinal.{0}} {n m : ℕ}

private theorem small (L : Ladder Ω) (t : IsTheta0 Ω x) : x < oneInf Ω :=
  (TLim_zero_iff_lt_oneInf L t.2.2.2).mp t.1

theorem IsTheta0.aligned (L : Ladder Ω) (t : IsTheta0 Ω x) :
    ∃ A, Ladder A ∧ A 0 = x ∧ ∀ i, A (i+1) = Ω (i+1) := by
  refine ⟨fun i => match i with | 0 => x | i+1 => Ω (i+1), ?_, rfl, fun _ => rfl⟩
  refine ⟨(L.pos 0).trans_le t.2.2.1,t.2.1,L.card_ord,L.regular,L.aleph0_lt,?_⟩
  rintro (_|i)
  · exact L.card_lt_of_lt t.2.2.2
  · exact L.card_lt (i+1)

theorem IT.argWitness (L : Ladder Ω) (M : Ladder A) (t : IsTheta0 Ω (A 0)) :
    ∃ k, IT Ω A k (argD Ω (A 0)) (iotaT Ω A (argD Ω (A 0))) := by
  obtain ⟨k,_,i⟩ := IT.total L M (small L t) t.2.2.1 (argD_mem_TRestr L t)
  rw [iotaT_eq L M (small L t) i]
  exact ⟨k,i⟩

theorem IT.base_square_obstruction (L : Ladder Ω) (K : Ladder G) (M : Ladder A) (N : Ladder B)
    (u : B 0 < oneInf G) (l : Ω 0 < A 0) (r : G 0 < B 0) (ne : Ω 0 ≠ G 0) :
    BT Ω G 1 (Ω 0) (G 0) ∧ IT Ω A 0 (Ω 0) (Ω 0) ∧
    ¬ ∃ k y j, IT G B k (G 0) y ∧ BT A B j (Ω 0) y := by
  refine ⟨BT.Omega0 L K,.par l,?_⟩
  rintro ⟨_,_,_,h,b⟩
  have e := (BT.facts M N b).2.2.2.1 l
  exact ne (e.symm.trans (IT.unique K N u h (.par r)))

private theorem chiZ (L : Ladder Ω) (a : ω ^ Ω 0 = Ω 0) (t : IsTheta0 Ω x)
    (h : zetaDeg Ω x ≠ 0) : chi Ω (zetaDeg Ω x) = chi Ω (arg0 Ω x) := by
  have v : argE Ω x ≠ 0 := fun e => h (zetaDeg_eq_zero_iff.mpr (.inr (.inl e)))
  have q : zetaDeg Ω x = logend (argE Ω x) := by
    rw [zetaDeg_eq L t] at h ⊢
    split
    · rfl
    · rename_i f
      exact (h (if_neg f)).elim
  have r := (zetaDeg_le_argE (Ω := Ω) x).trans_lt ((argE_lt_self L t).trans t.2.2.2)
  rw [← argD_add_argE x,chi_add L _ v,← chi_opow L a r,q,opow_logend v]
  exact (chi_tEnd L v).symm

private theorem lvlSmall (L : Ladder Ω) {i : ℕ} (h : x < Ω (i+1)) : lvl Ω i x = 0 := by
  simpa using (lvl_split L (m := i) (dvd_zero _) h).1

private theorem lvlBig (L : Ladder Ω) {i : ℕ} (p : IsPrincipal (· + ·) x)
    (l : Ω (i+1) ≤ x) : lvl Ω i x = x := by
  have d := principal_dvd_of_le (L.principal _) (L.pos _).ne' p ((L.pos _).trans_le l).ne' l
  simpa using (lvl_split L d (L.pos _)).1

private theorem lvlAdd (L : Ladder Ω) {i : ℕ} (x : Ordinal.{0}) (l : y < Ω (i+1)) :
    lvl Ω i (x + y) = lvl Ω i x := by
  have u := L.principal (i+1) (mod_lt x (L.pos (i+1)).ne') l
  simpa only [← add_assoc,lvl_add_mod] using (lvl_split L (lvl_dvd i x) u).1

private theorem lvlAddBig (L : Ladder Ω) {i : ℕ} (p : IsPrincipal (· + ·) y)
    (l : Ω (i+1) ≤ y) (d : y ∣ x) : lvl Ω i (x+y) = x+y := by
  have v := principal_dvd_of_le (L.principal _) (L.pos _).ne' p ((L.pos _).trans_le l).ne' l
  simpa using (lvl_split L (m := i) (dvd_add (v.trans d) v) (L.pos _)).1

theorem IT.cutLevel (L : Ladder Ω) (M : Ladder A) (u : A 0 < oneInf Ω)
    (h : IT Ω A n x y) (i : ℕ) : ∃ k ≤ n, IT Ω A k (lvl Ω (i+1) x) (lvl A i y) := by
  induction h with
  | @par z l =>
    rw [lvlSmall L (l.trans_le (u.trans (oneInf_lt L) |>.le.trans (L.strictMono.monotone (by omega)))),
        lvlSmall M (l.trans_le (M.strictMono.monotone (by omega)))]
    exact ⟨_,le_rfl,IT.zero M⟩
  | @theta j k z w d t _ =>
    have h := IT.theta d t
    rcases lt_or_ge (thetaLim Ω (k+1) z) (Ω (i+2)) with l|l
    · rw [lvlSmall L l,lvlSmall M (((IT.facts L M u h).2.2.1 (i+1)).mp l)]
      exact ⟨_,Nat.zero_le _,IT.zero M⟩
    have r := le_of_not_gt (mt (((IT.facts L M u h).2.2.1 (i+1)).mpr) l.not_gt)
    rw [lvlBig L (thetaLim_principal L _ _) l,lvlBig M (thetaLim_principal M _ _) r]
    exact ⟨_,le_rfl,h⟩
  | @add j k z p z' p' w hp hn hd hz t s e ih _ =>
    rcases lt_or_ge p (Ω (i+2)) with l|l
    · rw [lvlAdd L z l,lvlAdd M z' (((IT.facts L M u s).2.2.1 (i+1)).mp l)]
      obtain ⟨r,hr,b⟩ := ih
      exact ⟨r,by omega,b⟩
    have r := le_of_not_gt (mt (((IT.facts L M u s).2.2.1 (i+1)).mpr) l.not_gt)
    rw [lvlAddBig L hp l hd,lvlAddBig M ((IT.facts L M u s).2.2.2.2.2.2.mp hp) r e]
    exact ⟨_,le_rfl,.add w hp hn hd hz t s e⟩

theorem IT.starApp (L : Ladder A) {i : ℕ} (d : x < thetaLimSup A (i+1))
    (h : TLim A 0 x) : starLim A 0 x ≤ starLim A 0 (thetaLim A i x) := by
  have U := TLim_mono L (TLim.high (Nat.zero_le i) (d.trans (thetaLimSup_lt L _)) h) 1 (by decide)
  rcases (starLim_isGreatest_P L (TLim_mono L h 1 (by decide))).1 with e|e
  · exact e.le.trans bot_le
  exact le_starLim_of_P L (.app (Nat.zero_le _) d e.1) e.2.1 e.2.2.1 e.2.2.2 U

open scoped Classical
private theorem chiNode (L : Ladder Ω) (M : Ladder A) (s : ∀ i, A (i+1) = Ω (i+1))
    (a : ω ^ Ω 0 = Ω 0) (t : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0)
    {i : ℕ} (u : y < thetaLimSup A (i+1)) (h : TLim A 0 y)
    (v : starLim A 0 (thetaLim A i y) < alphaPlus Ω (A 0)) (nz : i = 0 → y ≠ 0) :
    chi Ω (thetaLim A i y) = if ChiDown A i y then chi Ω (lvl A i y) else chi Ω y := by
  have T := (TRestr_trans L M s t d y).mpr ⟨h,(IT.starApp M u h).trans_lt v⟩
  have U := (lt_thetaLimSup_iff_TLim L (k := i)).mpr
    ⟨TLim_mono L T.1 _ (Nat.zero_le _), (u.trans (thetaLimSup_lt M _)).trans_eq (s _)⟩
  cases i with
  | succ j =>
    have c : ChiDown A (j+1) y ↔ ChiDown Ω (j+1) y := by
      unfold ChiDown IsSupPtAt lvl
      rw [s,mu_upper_theta L M s (Nat.succ_pos j)]
    rw [mu_upper_theta L M s (Nat.succ_pos j), c]
    have l := Omega0_lt_thetaLim L U (by simp)
    split
    · rename_i hc
      rw [chi_thetaLim_down L U l hc]
      unfold lvl
      rw [s]
    · rename_i hc
      exact chi_thetaLim_up L U l hc
  | zero =>
    have lo := Omega0_lt_thetaLim M u nz
    have hi := (starLim_thetaLim M u).symm.trans_lt v
    have p := thetaLim_principal M 0 y
    obtain ⟨b,g⟩ := theta_trans L M s t d lo hi p
    have l := t.2.2.1.trans_lt lo
    have e := argD_trans L M s b g l lo
    have z := zetaDeg_trans L M s a t d lo hi p
    have q := arg0_thetaLim M u
    have r : ChiDown A 0 y ↔ zetaDeg A (thetaLim A 0 y) = 0 := by
      simpa only [q] using (chiDown_zero_iff_zetaDeg (Ω := A) (α := thetaLim A 0 y))
    rw [chi_of_isTheta0 L b l,r,z,e]
    split
    · unfold argD; rw [q]
    · rename_i hn
      rw [← chiZ L a b (z ▸ hn),z]
      have ne : argE A (thetaLim A 0 y) ≠ 0 := fun f => hn (zetaDeg_eq_zero_iff.mpr (.inr (.inl f)))
      have eq := zetaDeg_eq M g
      split at eq
      · have r' := (zetaDeg_le_argE (Ω := A) (thetaLim A 0 y)).trans_lt ((argE_lt_self M g).trans g.2.2.2)
        rw [← chi_opow L a (r'.trans_eq (s 0)),eq,opow_logend ne]
        have w := argD_add_argE (Ω := A) (thetaLim A 0 y)
        rw [q] at w
        exact (chi_tEnd L ne).symm.trans ((chi_add L _ ne).symm.trans (congrArg (chi Ω) w))
      · exact (hn eq).elim

private theorem cutStar (L : Ladder A) {i : ℕ} (h : TLim A 0 x) :
    starLim A 0 (lvl A i x) ≤ starLim A 0 x := by
  apply starLim_le_of_summands L (TLim_mono L h 1 (by decide))
  intro e he
  exact (summand_split L (m := i+1)).1 he

private theorem chiIT (L : Ladder Ω) (M : Ladder A) (s : ∀ i, A (i+1) = Ω (i+1))
    (a : ω ^ Ω 0 = Ω 0) (t : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0)
    (h : IT Ω A n x y) (v : starLim A 0 y < alphaPlus Ω (A 0)) :
    chi Ω y = chi Ω x ∨ (chi Ω x = 0 ∧ chi Ω y = chi Ω (A 0)) := by
  have u := small L t
  have ea := (eps_of_argD_ne_zero L t d).1
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    cases h with
    | par => exact .inl rfl
    | @add i j z p z' p' _ _ hn _ _ b c _ =>
      have r := (IT.facts L M u c).2.2.2.2.2.1.not.mp hn
      rw [chi_add L _ hn,chi_add L _ r]
      have f := TLim_mono M (TLim.add (IT.facts L M u b).2.1 (IT.facts L M u c).2.1) 1 (by decide)
      exact ih j (by omega) c ((starLim_le_of_summands M f (fun _ he => summand_add_right he)).trans_lt v)
    | @theta j i z w l b =>
      have r := IT.dom L M u b l
      have g := (IT.facts L M u b).2.1
      have lo := Omega0_lt_thetaLim L l (by simp)
      by_cases e : i = 0 ∧ w = 0
      · obtain ⟨rfl,rfl⟩ := e
        have eq := (IT.eq_iff L M u b (IT.zero M)).mpr rfl
        subst z
        rw [thetaLim_zero M,thetaLim_zero L]
        have c : ChiDown Ω 1 0 := Or.inl (by
          intro σ hσ
          rw [Ordinal.mod_eq_of_lt (L.pos 2)] at hσ
          exact (not_lt_of_ge bot_le hσ).elim)
        have p := chi_thetaLim_down L l lo c
        rw [lvlSmall L (L.pos 2),thetaLim_zero L,chi_of_lt (L.pos 0)] at p
        exact .inr ⟨p,rfl⟩
      rw [chiNode L M s a t d r g v (fun h k => e ⟨h,k⟩),← IT.down_shift L M u ea b l]
      have vs := (IT.starApp M r g).trans_lt v
      split
      · rename_i hc
        rw [chi_thetaLim_down L l lo hc]
        obtain ⟨k,hk,bk⟩ := IT.cutLevel L M u b i
        exact ih k (by omega) bk ((cutStar M g).trans_lt vs)
      · rename_i hc
        rw [chi_thetaLim_up L l lo hc]
        exact ih j (by omega) b vs

private theorem moveIT (L : Ladder Ω) (M : Ladder A) (N : Ladder B) (e : A 0 = B 0)
    (u : A 0 < oneInf Ω) (h : IT Ω A n x y) : ∃ k j z, IT Ω B k x z ∧ BT A B j y z := by
  have v := e.symm.trans_lt u
  induction h with
  | par l => exact ⟨_,_,_,.par (l.trans_eq e),.par l (l.trans_eq e)⟩
  | add _ _ _ _ _ _ _ _ ih ig =>
    obtain ⟨_,_,_,t,b⟩ := ih
    obtain ⟨_,_,_,r,c⟩ := ig
    obtain ⟨_,f⟩ := IT.add_dom L N v _ t r
    obtain ⟨_,g⟩ := BT.add_dom M N _ b c
    exact ⟨_,_,_,f,g⟩
  | theta d t ih =>
    obtain ⟨_,_,_,r,c⟩ := ih
    exact ⟨_,_,_,.theta d r,.theta (IT.dom L M u t d) c⟩

theorem IT.moveArg (L : Ladder Ω) (M : Ladder A) (N : Ladder B) (e : A 0 = B 0)
    (t : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0) :
    iotaT Ω A (argD Ω (A 0)) = iotaT Ω B (argD Ω (A 0)) := by
  obtain ⟨_,h⟩ := IT.argWitness L M t
  obtain ⟨_,_,_,r,c⟩ := moveIT L M N e (small L t) h
  rw [iotaT_eq L N (e.symm.trans_lt (small L t)) r]
  exact BT.eq_of_base_eq M N e c (iotaT_argD_bounds L M rfl t (eps_of_argD_ne_zero L t d).2 d).2

theorem lemma_3_5a_lambda (L : Ladder Ω) (a : ω ^ Ω 0 = Ω 0) (M : Ladder A) (e : A 0 = x)
    (t : IsTheta0 Ω x) (l : Ω 0 < x) : chi Ω (lambdaOp Ω A x) = chi Ω x := by
  subst x
  by_cases z : zetaDeg Ω (A 0) = 0
  · have c := chi_of_isTheta0 L t l
    rw [if_pos z] at c
    by_cases d : argD Ω (A 0) = 0
    · rw [lambdaOp_of_not_eps d,z,c,d]
    rw [lambdaOp_of_eps d,z,add_zero]
    obtain ⟨B,N,f,s⟩ := IsTheta0.aligned L t
    rw [IT.moveArg L M N f.symm t d]
    generalize A 0 = x at *
    subst x
    obtain ⟨_,b⟩ := IT.argWitness L N t
    have u := (iotaT_argD_bounds L N rfl t l d).2
    have v := (starLim_le_self N (.lowΩ u) u).trans_lt (iotaT_argD_lt_alphaPlus L N rfl t d)
    exact (chiIT L N s a t d b v).elim (fun h => h.trans c.symm) And.right
  rw [chi_of_isTheta0 L t l,if_neg z]
  by_cases d : argD Ω (A 0) = 0
  · rw [lambdaOp_of_not_eps d]; exact chiZ L a t z
  rw [lambdaOp_of_eps d,chi_add L _ z]
  exact chiZ L a t z

#print axioms IT.moveArg
#print axioms IT.argWitness
#print axioms IsTheta0.aligned
#print axioms IT.starApp
#print axioms IT.cutLevel
#print axioms IT.base_square_obstruction
#print axioms lemma_3_5a_lambda
end LogicUnity.CrossRepo.Wilken2021

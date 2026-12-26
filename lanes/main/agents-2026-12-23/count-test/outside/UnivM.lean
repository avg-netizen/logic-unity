import MoveM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Coverings extend over the whole free extension** (compare `act_val`, `run_val`, `free_cov`). A covering of a stage is given by a number τ, since it is the identity on N; so
"every covering of stage m extends to stage n" is arithmetical, and `rec_ex` gives the covering of the union. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f g κ : Num M → Num M} {V₀ W Q F G U B d x y l t w τ n m j a b c H H₀ : Num M} {D : Num M → Prop}

/-! ### 1. Finite maps as numbers -/

/-- The first name of x in τ. -/
def Rf (τ x y : Num M) : Prop := (∃ i, (Ops.lt i (Ops.ln (Ops.cp 1 τ)) ∧ Ops.gt (Ops.cp 1 τ) i = x ∧ y = Ops.gt (Ops.cp 5 τ) i) ∧ ∀ j, Ops.lt j i → ¬ Ops.gt (Ops.cp 1 τ) j = x) ∨ (¬ Ops.mem x (Ops.cp 1 τ) ∧ y = x)
theorem dn_rf : Dn₃ (Rf (M := M)) := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  have a4 := dn_mem (M := M); have c1 := dt_cp (M := M) 1; have c5 := dt_cp (M := M) 5
  show Dn₃ fun τ x y : Num M => Rf τ x y; unfold Rf; dn
theorem Rf.rn {τ x y : Num M} (h : Rf τ x y) : Rn τ x y := h.imp (fun ⟨i, h, _⟩ => ⟨i, h⟩) id
theorem Rf.un {τ x y y' : Num M} (h : Rf τ x y) (h' : Rf τ x y') : y = y' := by
  rcases h with ⟨i, ⟨a1, a2, a3⟩, a4⟩ | ⟨a, a'⟩ <;> rcases h' with ⟨j, ⟨b1, b2, b3⟩, b4⟩ | ⟨b, b'⟩
  · rcases num_tri i j with k | k | k
    · exact absurd a2 (b4 i k)
    · rw [a3, b3, k]
    · exact absurd b2 (a4 j k)
  · exact absurd ((mem_pl _ _).2 ⟨i, a1, a2⟩) b
  · exact absurd ((mem_pl _ _).2 ⟨j, b1, b2⟩) a
  · rw [a', b']
theorem rf_ex (τ x : Num M) : ∃ y, Rf τ x y := by
  by_cases h : Ops.mem x (Ops.cp 1 τ)
  · obtain ⟨i, h1, h2⟩ := (mem_pl _ _).1 h
    have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
    have d : Dn₁ fun i => Ops.lt i (Ops.ln (Ops.cp 1 τ)) ∧ Ops.gt (Ops.cp 1 τ) i = x := by dn
    obtain ⟨j, j1, j2⟩ := d.least ⟨i, h1, h2⟩
    exact ⟨_, .inl ⟨j, ⟨j1.1, j1.2, rfl⟩, fun k hk e => j2 k hk ⟨lt_tr _ _ _ hk j1.1, e⟩⟩⟩
  · exact ⟨x, .inr ⟨h, rfl⟩⟩
theorem fv_ex : ∃ f : Num M → Num M → Num M, Dt₂ f ∧ ∀ τ x, (∃ y, Rf τ x y) → Rf τ x (f τ x) := skol dn_rf
/-- The map with the number τ. -/
noncomputable def fv : Num M → Num M → Num M := (fv_ex (M := M)).choose
theorem dt_fv : Dt₂ (fv (M := M)) := (fv_ex (M := M)).choose_spec.1
theorem fv_rf (τ x : Num M) : Rf τ x (fv τ x) := (fv_ex (M := M)).choose_spec.2 τ x (rf_ex τ x)
theorem fv_rn (τ x : Num M) : Rn τ x (fv τ x) := (fv_rf τ x).rn
theorem fv_iff {τ x y : Num M} : y = fv τ x ↔ Rf τ x y := ⟨fun h => h ▸ fv_rf τ x, fun h => h.un (fv_rf τ x)⟩
theorem dt_fv₁ (τ : Num M) : Dt₁ (fv τ) := show Dt (Cx.nil M).more fun d => fv τ d.2 from .fn₂ dt_fv (.const _ _) (.last _)
theorem dt_mv : Dt₂ fun τ l : Num M => mp (fv τ) l := by
  have a := dt_gt (M := M); have a' := dt_ln (M := M); have a3 := dt_fv (M := M); have a4 : Dn₂ (M := M) Ops.lt := dn_below
  have k : Dn₃ fun τ l c : Num M => Ops.ln c = Ops.ln l ∧ ∀ i, Ops.lt i (Ops.ln l) → Ops.gt c i = fv τ (Ops.gt l i) := by dn
  exact Dn.congr k fun u => ⟨fun e => (mp_eq (dt_fv₁ _) _ _ e.1 e.2).symm, fun e => by
    have e : u.2 = mp (fv u.1.1.2) u.1.2 := e
    dsimp only; rw [e]; exact ⟨mp_ln (dt_fv₁ _) _, fun i hi => mp_gt (dt_fv₁ _) _ hi⟩⟩
theorem num_ex (hf : Dt₁ f) (G : Num M) : ∃ τ, (∀ x, Ops.mem x G → fv τ x = f x) ∧ ∀ x, ¬ Ops.mem x G → fv τ x = x := by
  obtain ⟨τ, -, t1, -, -, -, t5⟩ := mk6 G G G G G (mp f G)
  refine ⟨τ, fun x hx => ?_, fun x hx => ?_⟩
  · rcases fv_rn τ x with ⟨i, h1, h2, h3⟩ | ⟨h1, -⟩
    · rw [t1] at h1 h2; rw [h3, t5, mp_gt hf _ h1, h2]
    · exact absurd (t1 ▸ hx) h1
  · rcases fv_rn τ x with ⟨i, h1, h2, h3⟩ | ⟨-, h2⟩
    · rw [t1] at h1 h2; exact absurd ((mem_pl _ _).2 ⟨i, h1, h2⟩) hx
    · exact h2

theorem CvM.congr (h : CvM N S H₀ D K f) (hW : Lw K) (hL : LinS K) (hN : ∀ x, N.E x → K.E x) (hf : Dt₁ f) (hg : Dt₁ g) (e : ∀ x, K.E x → g x = f x) : CvM N S H₀ D K g := by
  have el : ∀ l, PT K l → mp g l = mp f l := fun l hl => mp_cong hg hf fun i hi => e _ (hl.1 i hi)
  refine ⟨⟨fun x y k => ?_, fun x k => e x k ▸ h.cov.E x k, fun x l k => ?_, fun x y k => ?_⟩, fun x hx => (e x (hN x hx)).trans (h.id x hx), fun q hq => e q hq ▸ h.fl q hq,
    fun q hq => e q hq ▸ h.tz q hq, fun q l hq k => el l (hW.s1 _ _ k).2.1 ▸ h.t1 q l hq k⟩
  · rw [e x (hL.s _ _ k).1, e y (hL.s _ _ k).2]; exact h.cov.lt _ _ k
  · rw [e x (hW.s1 _ _ k).1, el l (hW.s1 _ _ k).2.1]; exact h.cov.r1 _ _ k
  · rw [e x (hW.s2 _ _ k).1, e y (hW.s2 _ _ k).2.1]; exact h.cov.r2 _ _ k

/-! ### 2. One step -/

theorem LL_hd {r : Num M → Num M → Prop} {t d : Num M} (h : ∀ i, below i (Ops.ln t) → r (Ops.gt t i) d) : LL r t (Ops.sg d) := by
  obtain ⟨z, z1, z2, z3⟩ := sg_pl d
  refine ⟨z, fun j hj => absurd hj (z1 j), z2, ?_⟩
  rcases num_tri z (Ops.ln t) with k | k | k
  · exact .inr ⟨k, by rw [gt_sg _ _ z2]; exact h z k⟩
  · exact .inl k
  · exact absurd k (z1 _)

section
variable (h : Run N V₀ V) (hS : TgM N S H₀ D)
include h hS

theorem act_val (hf : Dt₁ f) (hc : CvM N S H₀ D (stS N (V n)) f) (hH : ∀ j, Le j n → HsV N S H₀ D (stS N (V j)) (stS N (V n)) f)
    (hB : ∀ y, Ops.mem y H → S.lt y (f (Ops.cp 0 (h.e n)))) :
    ∃ f', Dt₁ f' ∧ CvM N S H₀ D (stS N (V (succ n))) f' ∧ (∀ x, (stS N (V n)).E x → f' x = f x) ∧
      ∀ q, (stS N (V (succ n))).E q → ¬ (stS N (V n)).E q → (stS N (V n)).E (Ops.cp 0 (h.e n)) ∧ ¬ N.E (Ops.cp 0 (h.e n)) ∧ (stS N (V (succ n))).lt q (Ops.cp 0 (h.e n)) ∧
        (∀ z, (stS N (V n)).E z → (stS N (V (succ n))).lt z (Ops.cp 0 (h.e n)) → (stS N (V (succ n))).lt z q) ∧ ∀ h, Ops.mem h H → S.lt h (f' q) := by
  have dm := dn_mem (M := M)
  by_cases hm : Mv N (fun j => stS N (V j)) n (h.e n)
  swap
  · rcases h.st n with ⟨g, -⟩ | ⟨-, e⟩
    · exact absurd g hm
    · rw [e]; exact ⟨f, hf, hc, fun _ _ => rfl, fun q h1 h2 => absurd h1 h2⟩
  have I := h.inv n
  have LS := hS.lin
  obtain ⟨-, E0⟩ := st_inv h.dN h.gd (h.ok n).1
  obtain ⟨τ, Q, ⟨e0, e1, e2, e3, e4⟩, dat, hQ, hO, st⟩ := h.suc hm
  have dE := hm.1.1
  have dN := hm.1.2.1
  have dL := (h.dN.st (V n)).lt
  obtain ⟨Z, hZ⟩ := sep_ex (R := fun x => (stS N (V n)).lt x (Ops.cp 0 (h.e n))) (Dn.rel₂ dL (.last _) (.const _ _)) (Ops.cp 1 (V n))
  obtain ⟨H1, hH1⟩ := uni_ex H H₀
  obtain ⟨H', hH'⟩ := uni_ex H1 (mp f Z)
  obtain ⟨κ, ck, κd⟩ := move_val h hS hf hc hH hm (H := H') fun x hx => by
    rcases (hH' x).1 hx with hx | hx
    · exact ((hH1 x).1 hx).elim (hB x) (hc.fl _ dE dN x)
    · obtain ⟨z, h1, rfl⟩ := (im_iff hf _ _).1 hx
      exact hc.cov.lt _ _ ((hZ z).1 h1).2
  rw [← e0] at κd dE dN hZ ⊢
  rw [← e1] at κd ck
  rw [← e2, ← e3] at ck
  rw [← e4] at κd
  obtain ⟨f', df, f1, f2⟩ := dt_ite (P := fun x => Ops.mem x (Ops.cp 5 τ)) (Dn.rel₂ dm (.last _) (.const _ _)) (dt_comp ck.dt (dt_rn (w := Ops.cp 1 τ) dat.wi)) hf
  have giG := dat.gi I.lin
  have wi : ∀ i, below i (Ops.ln (Ops.cp 1 τ)) → f' (Ops.gt (Ops.cp 5 τ) i) = κ (Ops.gt (Ops.cp 1 τ) i) := fun i hi => by
    have hi' : below i (Ops.ln (Ops.cp 5 τ)) := by rwa [dat.wl]
    rw [f1 _ ((mem_pl _ _).2 ⟨i, hi', rfl⟩), rn_new dat.wi hi']
  have fg : ∀ g, Ops.mem g (Ops.cp 1 τ) → f' (rn (Ops.cp 1 τ) (Ops.cp 5 τ) g) = κ g := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
    rw [rn_new giG hi, wi i hi]
  have fK : ∀ x, (stS N (V n)).E x → f' x = f x := fun x hx => f2 x fun k => dat.wn x k hx
  have fF : ∀ x, Ops.mem x (Ops.cp 2 τ) → f' (rn (Ops.cp 1 τ) (Ops.cp 5 τ) x) = κ x := fun x hx => by
    rw [rn_F I.lin dat hx, fK x (I.lin.s _ _ (dat.F1 x hx)).1, ck.fF x hx]
  have nQ : ∀ x, nw Q x → ∃ g, Ops.mem g (Ops.cp 1 τ) ∧ f' x = κ g := fun x hx => by
    unfold nw at hx; rw [hQ.c1] at hx
    obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx
    rw [dat.wl] at hi
    exact ⟨_, (mem_pl _ _).2 ⟨i, hi, rfl⟩, wi i hi⟩
  have fd : f' (Ops.cp 0 Q) = f (Ops.cp 0 τ) := by rw [hQ.c0]; exact fK _ dE
  have cK := hc.congr I.laws I.lin I.E hf df fK
  have cp : CopM (stS N (V n)) S Q f' := by
    refine ⟨fun x hx => ?_, fun x y k => ?_, fun x t k => ?_, fun x y k => ?_, fun x y k => ?_, fun x hx => ?_, fun x y hx k => ?_, fun x k => ?_⟩
    · obtain ⟨g, hg, e⟩ := nQ x hx; rw [e]; exact ck.E g hg
    · obtain ⟨i, j, hij, hj, rfl, rfl⟩ := k
      rw [hQ.c1] at hj ⊢
      rw [dat.wl] at hj
      rw [wi i (lt_tr _ _ _ hij hj), wi j hj]; exact ck.lt i j hij hj
    · obtain ⟨g, s, q, rfl, rfl⟩ := (hQ.t1 _ _).1 k
      have dr : Dt₁ (rn (Ops.cp 1 τ) (Ops.cp 5 τ)) := dt_rn giG
      rw [fg g q.1, mp_mp df dr (dt_comp df dr), mp_cong (dt_comp df dr) ck.dt fun i hi => (q.2.2.1 i hi).elim (fF _) (fg _)]
      exact ck.r1 g s q
    · obtain ⟨g, g', ⟨h1, h2, h3⟩, rfl, rfl⟩ := (hQ.t2 _ _).1 k
      rw [fg g h1, fg g' h2]; exact ck.r2 g g' h1 h2 h3
    · obtain ⟨g, ⟨h1, h2, h3⟩, rfl⟩ := (hQ.tx _ _).1 k
      have := fF x h1
      rw [rn_F I.lin dat h1] at this
      rw [this, fg g h2]; exact ck.rx x g h1 h2 h3
    · obtain ⟨g, hg, e⟩ := nQ x hx; rw [e, fd]; exact (κd g hg).1
    · obtain ⟨g, hg, e⟩ := nQ x hx
      rw [hQ.c0] at k
      have yE := (I.lin.s _ _ k).1
      rw [e, fK y yE]
      rcases (E0 y).1 yE with q | q
      · rw [hc.id y q]
        exact hS.fl _ (ck.E g hg) (fun h hh => (κd g hg).2.1 h ((hH' h).2 (.inl ((hH1 h).2 (.inr hh))))) y q
      · exact (κd g hg).2.1 _ ((hH' _).2 (.inr (mem_im hf _ _ ((hZ y).2 ⟨q, k⟩))))
    · obtain ⟨g, ⟨h1, h2⟩, rfl⟩ := (hQ.tm _).1 k
      rw [fg g h1, fd]; exact (κd g h1).2.2 h2
  have cov := ins_cov_M hS.laws hS.lin df cK.cov cp
  have Dd : D (Ops.sg (f' (Ops.cp 0 Q))) := by rw [fd]; exact hc.tz _ dE dN
  have κE : ∀ x, nw Q x → S.lt (f' x) (f' (Ops.cp 0 Q)) := cp.up
  have cv : CvM N S H₀ D (Ins (stS N (V n)) Q) f' := by
    refine ⟨cov, cK.id, fun q hq hn h hh => ?_, fun q hq hn => ?_, fun q l hn k => ?_⟩
    · rcases hq with hq | hq
      · exact cK.fl q hq hn h hh
      · obtain ⟨g, hg, e⟩ := nQ q hq; rw [e]; exact (κd g hg).2.1 h ((hH' h).2 (.inl ((hH1 h).2 (.inr hh))))
    · rcases hq with hq | hq
      · exact cK.tz q hq hn
      · exact hS.low _ _ Dd (PT_sg (cp.E q hq)) (.inr (LL_sg.2 (κE q hq)))
    · have p := (hS.laws.s1 _ _ (cov.r1 _ _ k)).2.1
      have low : ∀ t, Pat.LE (InsL (stS N (V n)) Q) l t → D (mp f' t) → D (mp f' l) := fun t k k' => hS.low _ _ k' p (mp_LE df (fun _ _ _ => cov.lt _ _) k)
      obtain ⟨-, -, ⟨-, t, k1, k2⟩ | ⟨-, ⟨t, k1, k2⟩ | ⟨-, k1 | ⟨t, k1, k2⟩⟩⟩⟩ := k
      · exact low t k2 (cK.t1 q t hn k1)
      · refine low t k2 (hS.low _ _ Dd (hS.laws.s1 _ _ (cp.r1 _ _ k1)).2.1 (.inr (LL_hd fun i hi => ?_)))
        rw [mp_ln df] at hi; rw [mp_gt df _ hi]
        exact (hO.par _ _ i k1 hi).elim (κE _) (cK.cov.lt _ _)
      · exact low _ k1 (by rw [mp_sg df]; exact Dd)
      · exact low t k2 (cK.t1 _ t (by rw [hQ.c0]; exact dN) k1)
  rw [st]
  refine ⟨f', df, cv, fK, fun q hq hn => ?_⟩
  have hq := hq.resolve_left hn
  refine ⟨dE, dN, .inr (.inr (.inl ⟨hq, .inl hQ.c0.symm⟩)), fun z hz k => .inr (.inl ⟨hq, ?_⟩), fun h hh => ?_⟩
  · rw [hQ.c0]; exact (old_lt I.lin hO hz dE).1 k
  · obtain ⟨g, hg, e⟩ := nQ q hq; rw [e]; exact (κd g hg).2.1 h ((hH' h).2 (.inl ((hH1 h).2 (.inl hh))))

/-! ### 3. Along the stages -/

omit hS in
theorem cv_down (hj : Le j n) (hc : CvM N S H₀ D (stS N (V n)) f) : CvM N S H₀ D (stS N (V j)) f :=
  ⟨⟨fun _ _ k => hc.cov.lt _ _ (h.mL hj k), fun _ k => hc.cov.E _ (h.mE hj k), fun _ _ k => hc.cov.r1 _ _ (h.m1 hj k), fun _ _ k => hc.cov.r2 _ _ (h.m2 hj k)⟩, hc.id,
    fun q hq => hc.fl q (h.mE hj hq), fun q hq => hc.tz q (h.mE hj hq), fun q l hq k => hc.t1 q l hq (h.m1 hj k)⟩
omit hS in
theorem cv_num (hf : Dt₁ f) (hc : CvM N S H₀ D (stS N (V n)) f) : ∃ τ, CvM N S H₀ D (stS N (V n)) (fv τ) ∧ ∀ x, (stS N (V n)).E x → fv τ x = f x := by
  obtain ⟨-, E0⟩ := st_inv h.dN h.gd (h.ok n).1
  obtain ⟨τ, t1, t2⟩ := num_ex hf (Ops.cp 1 (V n))
  have I := h.inv n
  have e : ∀ x, (stS N (V n)).E x → fv τ x = f x := fun x hx => by
    by_cases k : Ops.mem x (Ops.cp 1 (V n))
    · exact t1 x k
    · rw [t2 x k, hc.id x (((E0 x).1 hx).resolve_right k)]
  exact ⟨τ, hc.congr I.laws I.lin I.E hf (dt_fv₁ τ) e, e⟩

theorem dn_cv : Dn₂ fun n τ => CvM N S H₀ D (stS N (V n)) (fv τ) := by
  have a3 := dt_fv (M := M); have a5 := dt_mv (M := M); have a6 := dt_sg (M := M); have a7 := dn_mem (M := M)
  obtain ⟨h1, h2, h3, h4, -⟩ := h.dn3
  obtain ⟨s1, s2, s3, s4, -⟩ := hS.dS
  have dD := hS.dD
  have n1 := h.dN.E
  have k : ∀ {e : Num M → Num M → Prop} {l r s : Num M → Num M → Num M → Prop}, Dn₂ e → Dn₃ l → Dn₃ r → Dn₃ s → Dn₂ fun n τ =>
      ((∀ x y, l n x y → S.lt (fv τ x) (fv τ y)) ∧ (∀ x, e n x → S.E (fv τ x)) ∧ (∀ x t, r n x t → S.R1 (fv τ x) (mp (fv τ) t)) ∧ ∀ x y, s n x y → S.R2 (fv τ x) (fv τ y)) ∧
      (∀ x, N.E x → fv τ x = x) ∧ (∀ q, e n q → ¬ N.E q → ∀ h, Ops.mem h H₀ → S.lt h (fv τ q)) ∧ (∀ q, e n q → ¬ N.E q → D (Ops.sg (fv τ q))) ∧
      ∀ q t, ¬ N.E q → r n q t → D (mp (fv τ) t) := by
    intro e l r s q1 q2 q3 q4
    refine .and (.and (by dn) (.and (by dn) (.and ?_ (by dn)))) (.and (by dn) (.and (by dn) (.and (by dn) ?_)))
    · generalize hv : (fun τ l : Num M => mp (fv τ) l) = v at a5
      have : Dn₂ fun n τ => ∀ x t, r n x t → S.R1 (fv τ x) (v τ t) := by dn
      subst hv; exact this
    · generalize hv : (fun τ l : Num M => mp (fv τ) l) = v at a5
      have : Dn₂ fun n τ => ∀ q t, ¬ N.E q → r n q t → D (v τ t) := by dn
      subst hv; exact this
  exact Dn.congr (k h1 h2 h3 h4) fun d => ⟨fun ⟨⟨a, b, c, d⟩, e, f, g, i⟩ => ⟨⟨a, b, c, d⟩, e, f, g, i⟩, fun ⟨⟨a, b, c, d⟩, e, f, g, i⟩ => ⟨⟨a, b, c, d⟩, e, f, g, i⟩⟩

/-- A covering of stage m extends to stage n; the points put directly below a come above any given finite set below the image of a. -/
def ValAt (N S : Sr (Num M)) (V : Num M → Num M) (H₀ : Num M) (D : Num M → Prop) (m n : Num M) : Prop :=
  ∀ τ, CvM N S H₀ D (stS N (V m)) (fv τ) → ∀ a, (stS N (V m)).E a → ¬ N.E a → ∀ H, (∀ h, Ops.mem h H → S.lt h (fv τ a)) →
    ∃ τ', CvM N S H₀ D (stS N (V n)) (fv τ') ∧ (∀ x, (stS N (V m)).E x → fv τ' x = fv τ x) ∧
      ∀ q, (stS N (V n)).E q → ¬ N.E q → (stS N (V n)).lt q a → (∀ z, (stS N (V m)).E z → (stS N (V n)).lt z a → (stS N (V n)).lt z q) → ∀ h, Ops.mem h H → S.lt h (fv τ' q)

theorem hist_val (ih : ∀ m, Le m n → ValAt N S V H₀ D m n) (hc : CvM N S H₀ D (stS N (V n)) (fv τ)) : ∀ j, Le j n → HsV N S H₀ D (stS N (V j)) (stS N (V n)) (fv τ) := by
  intro j hj a ha hn H hH
  obtain ⟨τ', h1, h2, h3⟩ := ih j hj τ (cv_down h hj hc) a ha hn H hH
  exact ⟨fv τ', dt_fv₁ _, h1, h2, h3⟩

/-- **Every stage is cofinally valid in S.** -/
theorem run_val (n : Num M) : ∀ m, Le m n → ValAt N S V H₀ D m n := by
  have self : ∀ n, ValAt N S V H₀ D n n := fun n τ hc a ha hn H hH =>
    ⟨τ, hc, fun _ _ => rfl, fun q hq _ hqa g => absurd (g q hq hqa) ((h.inv n).lin.irr _)⟩
  have dV : Dn₁ fun n => ∀ m, Le m n → ValAt N S V H₀ D m n := by
    have c := dn_cv h hS
    have a3 := dt_fv (M := M); have a7 := dn_mem (M := M); have a4 : Dn₂ (M := M) Ops.lt := dn_below
    have dl : Dn₂ (Le (M := M)) := by show Dn₂ fun j n : Num M => Le j n; unfold Le; dn
    have h1 := h.dn3.E
    have h2 := h.dn3.lt
    have s2 := hS.dS.lt
    have n1 := h.dN.E
    have k : ∀ {A e : Num M → Num M → Prop} {l : Num M → Num M → Num M → Prop}, Dn₂ A → Dn₂ e → Dn₃ l → Dn₁ fun n => ∀ m, Le m n → ∀ τ, A m τ → ∀ a, e m a → ¬ N.E a →
        ∀ H, (∀ h, Ops.mem h H → S.lt h (fv τ a)) → ∃ τ', A n τ' ∧ (∀ x, e m x → fv τ' x = fv τ x) ∧
          ∀ q, e n q → ¬ N.E q → l n q a → (∀ z, e m z → l n z a → l n z q) → ∀ h, Ops.mem h H → S.lt h (fv τ' q) := by
      intro A e l q1 q2 q3; dn
    exact k c h1 h2
  refine Dn₁.ind dV (fun m hm => by rw [le_zero hm]; exact self _) (fun n ih m hm => ?_) n
  rcases le_succ.1 hm with hm | rfl
  swap
  · exact self _
  intro τ hc a ha hn H hH
  obtain ⟨τ₁, h1, h2, h3⟩ := ih m hm τ hc a ha hn H hH
  have L1 := (h.inv (succ n)).lin
  have up : ∀ {x y}, (stS N (V n)).E x → (stS N (V n)).E y → ((stS N (V (succ n))).lt x y ↔ (stS N (V n)).lt x y) := fun hx hy => (h.ext (Le.succ (.inl rfl))).2.1 _ _ hx hy
  have mE : ∀ {x}, (stS N (V m)).E x → (stS N (V n)).E x := h.mE hm
  by_cases hB : ∀ y, Ops.mem y H → S.lt y (fv τ₁ (Ops.cp 0 (h.e n)))
  · obtain ⟨f', df, h4, h5, h6⟩ := act_val h hS (dt_fv₁ τ₁) h1 (hist_val h hS ih h1) hB
    obtain ⟨τ', t1, t2⟩ := cv_num h df h4
    refine ⟨τ', t1, fun x hx => (t2 x (h.mE (Le.succ (.inl rfl)) (mE hx))).trans ((h5 x (mE hx)).trans (h2 x hx)), fun q hq hqn hqa gap y hy => ?_⟩
    rw [t2 q hq]
    by_cases hq' : (stS N (V n)).E q
    · rw [h5 q hq']; exact h3 q hq' hqn ((up hq' (mE ha)).1 hqa) (fun z hz k => (up (mE hz) hq').1 (gap z hz ((up (mE hz) (mE ha)).2 k))) y hy
    · exact (h6 q hq hq').2.2.2.2 y hy
  · obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
    obtain ⟨f', df, h4, h5, h6⟩ := act_val h hS (dt_fv₁ τ₁) h1 (hist_val h hS ih h1) (H := o) fun x hx => absurd hx (ho x)
    obtain ⟨τ', t1, t2⟩ := cv_num h df h4
    refine ⟨τ', t1, fun x hx => (t2 x (h.mE (Le.succ (.inl rfl)) (mE hx))).trans ((h5 x (mE hx)).trans (h2 x hx)), fun q hq hqn hqa gap y hy => ?_⟩
    rw [t2 q hq]
    by_cases hq' : (stS N (V n)).E q
    · rw [h5 q hq']; exact h3 q hq' hqn ((up hq' (mE ha)).1 hqa) (fun z hz k => (up (mE hz) hq').1 (gap z hz ((up (mE hz) (mE ha)).2 k))) y hy
    · exfalso
      obtain ⟨p1, p2, p3, p4, -⟩ := h6 q hq hq'
      refine hB fun x hx => ?_
      rcases (h.inv n).lin.tot _ _ p1 (mE ha) with k | k | k
      · rw [k, h2 a ha]; exact hH x hx
      · exact h3 _ p1 p2 k (fun z hz k' => (up (mE hz) p1).1 (L1.tr _ _ _ (gap z hz ((up (mE hz) (mE ha)).2 k')) p3)) x hx
      · exact absurd (L1.tr _ _ _ hqa (p4 a (mE ha) ((up (mE ha) p1).2 k))) (L1.irr _)

/-- **A covering of the first stage extends over the whole free extension.** -/
theorem fr_cov (hf : Dt₁ f) (hc : CvM N S H₀ D (stS N V₀) f) : ∃ f', Dt₁ f' ∧ CovM (frS N V) S f' ∧ (∀ n, CvM N S H₀ D (stS N (V n)) f') ∧ ∀ x, (stS N V₀).E x → f' x = f x := by
  rw [← h.z] at hc ⊢
  obtain ⟨τ₀, h0, h0'⟩ := cv_num h hf hc
  have c := dn_cv h hS
  have h1 := h.dn3.E
  have a3 := dt_fv (M := M)
  have dR : Dn₃ fun n τ τ' => CvM N S H₀ D (stS N (V (succ n))) (fv τ') ∧ ∀ x, (stS N (V n)).E x → fv τ' x = fv τ x := by
    have k : ∀ {A e : Num M → Num M → Prop}, Dn₂ A → Dn₂ e → Dn₃ fun n τ τ' => A (succ n) τ' ∧ ∀ x, e n x → fv τ' x = fv τ x := by
      intro A e q1 q2
      have ds : Dt₁ (M := M) succ := dt_succ
      dn
    exact k c h1
  obtain ⟨F, dF, hF⟩ := skol dR
  obtain ⟨s, ds, s0, s1⟩ := rec_ex dF τ₀
  have step : ∀ n τ, CvM N S H₀ D (stS N (V n)) (fv τ) → CvM N S H₀ D (stS N (V (succ n))) (fv (F n τ)) ∧ ∀ x, (stS N (V n)).E x → fv (F n τ) x = fv τ x := fun n τ hc => by
    refine hF n τ ?_
    obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
    obtain ⟨f', df, h4, h5, -⟩ := act_val h hS (dt_fv₁ τ) hc (hist_val h hS (run_val h hS n) hc) (H := o) fun x hx => absurd hx (ho x)
    obtain ⟨τ', t1, t2⟩ := cv_num h df h4
    exact ⟨τ', t1, fun x hx => (t2 x (h.mE (Le.succ (.inl rfl)) hx)).trans (h5 x hx)⟩
  have cs : ∀ n, CvM N S H₀ D (stS N (V n)) (fv (s n)) := Dn₁.ind (R := fun n => CvM N S H₀ D (stS N (V n)) (fv (s n))) (Dn.rel₂ c (.last _) (.fn₁ ds (.last _))) (by rw [s0]; exact h0)
    fun n ih => by rw [s1]; exact (step n _ ih).1
  have es : ∀ n m, Le m n → ∀ x, (stS N (V m)).E x → fv (s n) x = fv (s m) x := by
    have dl : Dn₂ (Le (M := M)) := by
      have a4 : Dn₂ (M := M) Ops.lt := dn_below
      show Dn₂ fun j n : Num M => Le j n; unfold Le; dn
    have k : ∀ {e : Num M → Num M → Prop}, Dn₂ e → Dn₁ fun n => ∀ m, Le m n → ∀ x, e m x → fv (s n) x = fv (s m) x := by intro e q; dn
    refine Dn₁.ind (k h1) (fun m hm x _ => by rw [le_zero hm]) fun n ih m hm x hx => ?_
    rcases le_succ.1 hm with hm | rfl
    · rw [s1, (step n _ (cs n)).2 x (h.mE hm hx)]; exact ih m hm x hx
    · rfl
  obtain ⟨u, du, hu⟩ := skol (R := fun x _ n => (stS N (V n)).E x) (Dn.rel₂ h1 (.last _) (Dt.last _).wk.wk)
  obtain ⟨f', hf'⟩ : ∃ f' : Num M → Num M, f' = fun x => fv (s (u x x)) x := ⟨_, rfl⟩
  have df : Dt₁ f' := by rw [hf']; dn
  have ef : ∀ n x, (stS N (V n)).E x → f' x = fv (s n) x := fun n x hx => by
    have hx' := hu x x ⟨n, hx⟩
    rw [hf']
    rcases le_tot (u x x) n with k | k
    · exact (es _ _ k x hx').symm
    · exact es _ _ k x hx
  have cv : ∀ n, CvM N S H₀ D (stS N (V n)) f' := fun n => (cs n).congr (h.inv n).laws (h.inv n).lin (h.inv n).E (dt_fv₁ _) df (ef n)
  exact ⟨f', df, ⟨fun x y ⟨n, k⟩ => (cv n).cov.lt _ _ k, fun x ⟨n, k⟩ => (cv n).cov.E _ k, fun x l ⟨n, k⟩ => (cv n).cov.r1 _ _ k, fun x y ⟨n, k⟩ => (cv n).cov.r2 _ _ k⟩, cv,
    fun x hx => by rw [ef _ x hx, s0, h0' x hx]⟩
end

#print axioms act_val
#print axioms run_val
#print axioms fr_cov
end QiOutside

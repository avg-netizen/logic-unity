import UnifR

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**"N is a model, with the certificates a, b, e" is uniformly definable**, up to the well-foundedness of N. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {S N K A B : ∀ P : Pt, Num P.M → Sr (Num P.M)} {V E a b : ∀ P : Pt, Num P.M → Num P.M → Num P.M} {W v f : ∀ P : Pt, Num P.M → Num P.M} {R e Z : ∀ P : Pt, Num P.M → Num P.M → Prop}

/-! ### 1. Finite maps, reflection -/

theorem ut_fv : Ut₂ fun P => fv (M := P.M) := by
  have a := un_lt; have b := ut_ln; have c := ut_gt; have d := un_me
  exact Un.congr (show Un₃ fun P (τ x y : Num P.M) => Rf τ x y by unfold Rf; un) fun d => fv_iff.symm
theorem ut_mv : Ut₂ fun P (τ l : Num P.M) => mp (fv τ) l := by
  have a := un_lt; have b := ut_ln; have c := ut_gt; have d := ut_fv
  exact Un.congr (show Un₃ fun P (τ l c : Num P.M) => Ops.ln c = Ops.ln l ∧ ∀ i, Ops.lt i (Ops.ln l) → Ops.gt c i = fv τ (Ops.gt l i) by un) fun u =>
    ⟨fun e => (mp_eq (dt_fv₁ _) _ _ e.1 e.2).symm, fun e => by
      have e : u.2 = mp (fv u.1.1.2) u.1.2 := e
      dsimp only; rw [e]; exact ⟨mp_ln (dt_fv₁ _) _, fun i hi => mp_gt (dt_fv₁ _) _ hi⟩⟩
theorem un_pm : Un₂ fun P => Pm (M := P.M) := by
  have a := un_nw; have b := un_p1; have c := un_px; have d := un_below
  show Un₂ fun P (V x : Num P.M) => Pm V x; unfold Pm; un
theorem un_tw : Un₁ fun P => Tw (M := P.M) := by
  have a := un_nw; have b := un_p1; have c := un_px; have d := un_p2
  exact Un.congr (show Un₁ fun P (W : Num P.M) => (∀ x t, p1 W x t → nw W x) ∧ (∀ x y, p2 W x y → nw W x ∧ nw W y) ∧ ∀ x y, px W x y → ¬ nw W x ∧ nw W y by un) fun d =>
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
theorem u3_rl (h : U3 S) : Un₃ fun P q W τ => Rl (S P q) W (fv τ) := by
  have a := un_nw; have b := un_p1; have c := un_px; have d := un_p2; have e := un_ql; have f := ut_fv; have pm := un_pm
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have k : ∀ {v : ∀ P : Pt, Num P.M → Num P.M → Num P.M}, Ut₂ v → Un₃ fun P q W τ => (∀ x, nw W x → (S P q).E (fv τ x)) ∧ (∀ x y, ql W x y → (S P q).lt (fv τ x) (fv τ y)) ∧ (∀ x t, p1 W x t → (S P q).R1 (fv τ x) (v P τ t)) ∧
      (∀ x y, p2 W x y → (S P q).R2 (fv τ x) (fv τ y)) ∧ (∀ x y, px W x y → (S P q).R2 (fv τ x) (fv τ y)) ∧ ∀ x, Pm W x → fv τ x = x := by
    intro v hv; un
  exact Un.congr (k ut_mv) fun d => ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
theorem u3_ref1 (h : U3 S) : Un₃ fun P q a b => Ref1 (S P q) a b := by
  have q0 := un_nw; have q1 := un_p1; have f := ut_fv; have pm := un_pm; have tw := un_tw; have r := u3_rl h; have LL := u3_LL h.lt; have h2 := h.lt
  have k : ∀ {v : ∀ P : Pt, Num P.M → Num P.M → Num P.M} {R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop}, Ut₂ v → Un₃ R → Un₃ fun P q a b => ∀ W τ, Tw W → (∀ x, Pm W x → (S P q).lt x a) → R P q W τ →
      (∀ x, nw W x → (fv τ x = a ∨ (S P q).lt a (fv τ x)) ∧ Pat.LL (S P q).lt (Ops.sg (fv τ x)) b) → (∀ x t, p1 W x t → Pat.LL (S P q).lt (v P τ t) b) →
      ∀ H, (∀ h, Ops.mem h H → (S P q).lt h a) → ∃ τ', R P q W τ' ∧ ∀ x, nw W x → (S P q).lt (fv τ' x) a ∧ ∀ h, Ops.mem h H → (S P q).lt h (fv τ' x) := by
    intro v R hv hR; un
  exact Un.congr (k ut_mv r) fun d => ref1_iff.symm
theorem u3_ref2 (h : U3 S) : Un₃ fun P q a b => Ref2 (S P q) a b := by
  have q0 := un_nw; have q1 := un_p1; have f := ut_fv; have pm := un_pm; have tw := un_tw; have r := u3_rl h; have h2 := h.lt; have h3 := h.R1
  have k : ∀ {R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop}, Un₃ R → Un₃ fun P q a b => ∀ W τ, Tw W → (∀ x, Pm W x → (S P q).lt x a) → R P q W τ →
      (∀ x, nw W x → (fv τ x = a ∨ (S P q).lt a (fv τ x)) ∧ (S P q).lt (fv τ x) b) →
      ∀ H, (∀ h, Ops.mem h H → (S P q).lt h a) → ∃ τ', R P q W τ' ∧ (∀ x, nw W x → (S P q).lt (fv τ' x) a ∧ ∀ h, Ops.mem h H → (S P q).lt h (fv τ' x)) ∧
        ∀ x, nw W x → (S P q).R1 (fv τ x) (Ops.sg b) → (S P q).R1 (fv τ' x) (Ops.sg a) := by
    intro R hR; un
  exact Un.congr (k r) fun d => ref2_iff.symm
theorem u3_cof (h : U3 S) : Un₃ fun P q W a => CofN (S P q) W a := by
  have q0 := un_nw; have f := ut_fv; have r := u3_rl h; have h2 := h.lt
  have k : ∀ {R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop}, Un₃ R → Un₃ fun P q W a => ∀ H, (∀ h, Ops.mem h H → (S P q).lt h a) → ∃ τ, R P q W τ ∧
      ∀ x, nw W x → (S P q).lt (fv τ x) a ∧ ∀ h, Ops.mem h H → (S P q).lt h (fv τ x) := by
    intro R hR; un
  exact k r
theorem u3_up (h : U3 S) : Un₃ fun P q a b => Up (S P q) a b := by
  have pm := un_pm; have tw := un_tw; have c := u3_cof h; have h2 := h.lt
  exact Un.congr (show Un₃ fun P q a b => ∀ W, Tw W → (∀ x, Pm W x → (S P q).lt x a) → CofN (S P q) W a → CofN (S P q) W b by un) fun d => up_iff.symm

/-! ### 2. Witnesses for "illegal" -/

theorem u3_ilw (hN : U3 N) (hW : Ut₁ W) (hV : Ut₂ V) (hE : Ut₂ E) (hZ : Un₂ Z) (hd : ∀ P q, DnS (N P q)) : Un₁ fun P q => IlW (N P q) (W P q) (V P q) (E P q) (Z P q) := by
  have r := u3_run hN hV hE hW hd; have st := u3_sta hN hW; have fr := hN.fr hV; have rf := u3_ref2 fr
  have n1 := hN.E; have f1 := fr.E; have f2 := fr.lt; have f4 := fr.R2
  have k : Un₁ fun P q => ((∃ x, (frS (N P q) (V P q)).E x ∧ Z P q x) ∧ ∀ x, (frS (N P q) (V P q)).E x → Z P q x → ∃ y, (frS (N P q) (V P q)).E y ∧ Z P q y ∧ (frS (N P q) (V P q)).lt y x) ∨
      ∃ c u, (N P q).E c ∧ ¬ (N P q).E u ∧ (frS (N P q) (V P q)).R2 c u ∧ ¬ Ref2 (frS (N P q) (V P q)) c u := by un
  exact Un.congr (Un.or st.not (.and r k)) fun d => or_congr Iff.rfl and_assoc

/-! ### 3. All certificates -/

theorem U3.dn (h : U3 S) (P : Pt) (q : Num P.M) : DnS (S P q) := ⟨(h.E.dn P).at q, (h.lt.dn P).at q, (h.R1.dn P).at q, (h.R2.dn P).at q, (h.G.dn P).at q⟩

theorem StaM.tw {M : Str} [Tru M] [Th0 M] {N : Sr (Num M)} {V : Num M} (hN : GdM N) (h : StaM N V) : Tw V := by
  have q : ∀ x y, ql V x y → nw V x ∧ nw V y := fun x y ⟨i, j, h1, h2, h3, h4⟩ => ⟨(mem_pl _ _).2 ⟨i, lt_tr _ _ _ h1 h2, h3⟩, (mem_pl _ _).2 ⟨j, h2, h4⟩⟩
  refine ⟨fun x t k => (h.ok.s1 x t k).1, fun x y k => q x y (h.ok.s2 x y k).1, fun x y k => ⟨fun hx => h.ok.new x hx (.inl ?_), (h.ok.sx x y k).1⟩⟩
  rcases (h.ok.sx x y k).2 with k | ⟨-, k⟩
  · exact (hN.laws.s2 _ _ k).1
  · exact hN.gE _ k.1

theorem u3_ctw (h : U3 S) (ha : Ut₂ a) (hb : Ut₂ b) (he : Un₂ e) : Un₁ fun P q => GdM (S P q) ∧ CtW (S P q) (a P q) (b P q) (e P q) := by
  have g := u3_gd h
  have pa' := ut_pa; have pb' := ut_pb; have pr' := ut_pr; have l := un_le; have q0 := un_nw; have f := ut_fv; have lt' := un_below; have c0 := ut_cp 0; have sc := ut_succ
  have h1 := h.E; have h2 := h.lt; have h5 := h.G
  -- the index w = pr (pr q (pr v l)) (pr l' V₀)
  have q' : Ut₁ fun P w => pa (pa w) := by un
  have R0 : U3 fun P z => rs (S P (pa z)) (a P (pa z) (Ops.pr (pa (pb z)) (pb (pb z)))) := (h.comp pa').rs (by un)
  have R1 : U3 fun P w => rs (S P (pa (pa w))) (a P (pa (pa w)) (Ops.pr (pa (pb (pa w))) (succ (pa (pb w))))) := (h.comp q').rs (by un)
  have R2 : U3 fun P w => rs (S P (pa (pa w))) (a P (pa (pa w)) (Ops.pr (pa (pb (pa w))) (pa (pb w)))) := (h.comp q').rs (by un)
  have su := u3_sub R0 (h.comp pa')
  have st := u3_sta (R0.comp pa') pb'
  have rl := u3_rl R1
  have rz : Un₁ fun P w => ∃ τ, Rl (rs (S P (pa (pa w))) (a P (pa (pa w)) (Ops.pr (pa (pb (pa w))) (succ (pa (pb w)))))) (pb (pb w)) (fv τ) ∧
      ∀ x, nw (pb (pb w)) x → ∀ y, (S P (pa (pa w))).lt y (a P (pa (pa w)) (Ops.pr (pa (pb (pa w))) (pb (pb (pa w))))) → (S P (pa (pa w))).lt y (fv τ x) :=
    .ex (.and (.rel₃ rl (Ut.last _).wk (by un) (Ut.last _)) (by un))
  have jw : Un₁ fun P w => JW (b P (pa (pa w))) (e P (pa (pa w))) (pa (pb (pa w))) (pb (pb (pa w))) (pb (pb w)) (rs (S P (pa (pa w))) (a P (pa (pa w)) (Ops.pr (pa (pb (pa w))) (pa (pb w))))) :=
    u3_ilw (V := fun P z i => b P (pa (pa z)) (Ops.pr (Ops.pr (Ops.pr (pa (pb (pa z))) (pb (pb (pa z)))) (pb (pb z))) (Ops.pr (zero P.M) i)))
      (E := fun P z i => b P (pa (pa z)) (Ops.pr (Ops.pr (Ops.pr (pa (pb (pa z))) (pb (pb (pa z)))) (pb (pb z))) (Ops.pr (succ (zero P.M)) i)))
      (Z := fun P z x => e P (pa (pa z)) (Ops.pr (Ops.pr (Ops.pr (pa (pb (pa z))) (pb (pb (pa z)))) (pb (pb z))) x)) R2 (by un) (by un) (by un) (by un) fun P q => R2.dn P q
  have I : ∀ {C : Ux} {f1 f2 f3 f4 f5 : ∀ d : C.D, Num (C.π d).M}, Ut C f1 → Ut C f2 → Ut C f3 → Ut C f4 → Ut C f5 → Ut C fun d => Ops.pr (Ops.pr (f1 d) (Ops.pr (f2 d) (f3 d))) (Ops.pr (f4 d) (f5 d)) :=
    fun i1 i2 i3 i4 i5 => .fn₂ pr' (.fn₂ pr' i1 (.fn₂ pr' i2 i3)) (.fn₂ pr' i4 i5)
  have su' : Un₃ fun P q v l => SubM (rs (S P (pa (Ops.pr q (Ops.pr v l)))) (a P (pa (Ops.pr q (Ops.pr v l))) (Ops.pr (pa (pb (Ops.pr q (Ops.pr v l)))) (pb (pb (Ops.pr q (Ops.pr v l))))))) (S P (pa (Ops.pr q (Ops.pr v l)))) :=
    .rel₁ su (.fn₂ pr' (Ut.last _).wk.wk (.fn₂ pr' (Ut.last _).wk (Ut.last _)))
  have ex' : Un₂ fun P q v => ∀ l V₀, ¬ (S P q).lt (Ops.cp 0 V₀) v → (∀ x, nw V₀ x → ¬ (S P q).lt x v) →
      StaM (rs (S P (pa (pa (Ops.pr (Ops.pr q (Ops.pr v l)) V₀)))) (a P (pa (pa (Ops.pr (Ops.pr q (Ops.pr v l)) V₀))) (Ops.pr (pa (pb (pa (Ops.pr (Ops.pr q (Ops.pr v l)) V₀)))) (pb (pb (pa (Ops.pr (Ops.pr q (Ops.pr v l)) V₀)))))))
        (pb (Ops.pr (Ops.pr q (Ops.pr v l)) V₀)) → ∃ l', Le l l' ∧ ∃ w, w = Ops.pr (Ops.pr q (Ops.pr v l)) (Ops.pr l' V₀) ∧
      ((∃ τ, Rl (rs (S P (pa (pa w))) (a P (pa (pa w)) (Ops.pr (pa (pb (pa w))) (succ (pa (pb w)))))) (pb (pb w)) (fv τ) ∧
        ∀ x, nw (pb (pb w)) x → ∀ y, (S P (pa (pa w))).lt y (a P (pa (pa w)) (Ops.pr (pa (pb (pa w))) (pb (pb (pa w))))) → (S P (pa (pa w))).lt y (fv τ x)) ∨
        JW (b P (pa (pa w))) (e P (pa (pa w))) (pa (pb (pa w))) (pb (pb (pa w))) (pb (pb w)) (rs (S P (pa (pa w))) (a P (pa (pa w)) (Ops.pr (pa (pb (pa w))) (pa (pb w)))))) :=
    .all (.all (.imp (by un) (.imp (by un) (.imp (.rel₁ st (.fn₂ pr' (.fn₂ pr' (Ut.last _).wk.wk.wk (.fn₂ pr' (Ut.last _).wk.wk (Ut.last _).wk)) (Ut.last _)))
      (.ex (.and (.rel₂ l (Ut.last _).wk.wk (Ut.last _)) (.ex (.and (.eq (Ut.last _) (I (Ut.last _).wk.wk.wk.wk.wk (Ut.last _).wk.wk.wk.wk (Ut.last _).wk.wk.wk (Ut.last _).wk (Ut.last _).wk.wk))
        (.or (.rel₁ rz (Ut.last _)) (.rel₁ jw (Ut.last _)))))))))))
  simp only [pa_pr, pb_pr, exists_eq_left] at su' ex'
  have da : ∀ P q, Dt₁ (a P q) := fun P q => Dn₃.at (ha.dn P) q
  have db : ∀ P q, Dt₁ (b P q) := fun P q => Dn₃.at (hb.dn P) q
  refine Un.congr (show Un₁ fun P q => GdM (S P q) ∧ ∀ v, (S P q).G v → (∀ l, (S P q).lt (a P q (Ops.pr v l)) v) ∧ (∀ l l', below l l' → a P q (Ops.pr v l) = a P q (Ops.pr v l') ∨ (S P q).lt (a P q (Ops.pr v l)) (a P q (Ops.pr v l'))) ∧
    (∀ x, (S P q).lt x v → ∃ l, (S P q).lt x (a P q (Ops.pr v l))) ∧ (∀ l, SubM (rs (S P q) (a P q (Ops.pr v l))) (S P q)) ∧
    ∀ l V₀, ¬ (S P q).lt (Ops.cp 0 V₀) v → (∀ x, nw V₀ x → ¬ (S P q).lt x v) → StaM (rs (S P q) (a P q (Ops.pr v l))) V₀ → ∃ l', Le l l' ∧
      ((∃ τ, Rl (rs (S P q) (a P q (Ops.pr v (succ l')))) V₀ (fv τ) ∧ ∀ x, nw V₀ x → ∀ y, (S P q).lt y (a P q (Ops.pr v l)) → (S P q).lt y (fv τ x)) ∨
        JW (b P q) (e P q) v l V₀ (rs (S P q) (a P q (Ops.pr v l')))) from
      .and g <| .all (.imp (by un) (.and (by un) (.and (by un) (.and (by un) (.and (.all su') ex')))))) fun d => ?_
  refine and_congr_right fun gd => ?_
  have red : ∀ {v l V₀ l' : Num d.1.M}, StaM (rs (S d.1 d.2) (a d.1 d.2 (Ops.pr v l))) V₀ → ((∃ τ, Rl (rs (S d.1 d.2) (a d.1 d.2 (Ops.pr v (succ l')))) V₀ (fv τ) ∧ ∀ x, nw V₀ x → ∀ y, (S d.1 d.2).lt y (a d.1 d.2 (Ops.pr v l)) → (S d.1 d.2).lt y (fv τ x)) ↔
      ∃ g, Dt₁ g ∧ Rl (rs (S d.1 d.2) (a d.1 d.2 (Ops.pr v (succ l')))) V₀ g ∧ ∀ x, nw V₀ x → ∀ y, (S d.1 d.2).lt y (a d.1 d.2 (Ops.pr v l)) → (S d.1 d.2).lt y (g x)) := by
    intro v l V₀ l' hs
    refine ⟨fun ⟨τ, r1, r2⟩ => ⟨_, dt_fv₁ τ, r1, r2⟩, fun ⟨g, dg, r1, r2⟩ => ?_⟩
    obtain ⟨τ, e1, e2⟩ := num_ex dg (Ops.cp 1 V₀)
    exact ⟨τ, (r1.congr (hs.tw (rs_gd gd _)) dg (dt_fv₁ _) e1 e2).1, fun x hx => by rw [e1 x hx]; exact r2 x hx⟩
  have dpr : ∀ v : Num d.1.M, Dt₁ fun l => a d.1 d.2 (Ops.pr v l) := fun v => by
    have a := da d.1 d.2; have b := dt_pr (M := d.1.M)
    exact Dt.fn₁ a (.fn₂ b (.const _ _) (.last _))
  constructor
  · intro k
    refine ⟨da _ _, db _ _, Dn₂.at (he.dn d.1) d.2, fun v hv => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := k v hv
    exact ⟨dpr v, c1, c2, c3, c4, fun l V₀ h1 h2 h3 => (c5 l V₀ h1 h2 h3).imp fun l' q => ⟨q.1, q.2.imp_left (red h3).1⟩⟩
  · intro k v hv
    obtain ⟨-, c1, c2, c3, c4, c5⟩ := k.k v hv
    exact ⟨c1, c2, c3, c4, fun l V₀ h1 h2 h3 => (c5 l V₀ h1 h2 h3).imp fun l' q => ⟨q.1, q.2.imp_left (red h3).2⟩⟩

#print axioms u3_ref1
#print axioms u3_up
#print axioms u3_ilw
#print axioms u3_ctw
end QiOutside

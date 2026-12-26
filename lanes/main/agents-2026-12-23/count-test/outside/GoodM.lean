import CertM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Lemma 3 in a model of ACA₀**, second part: parts below a point, certificates, and `good_ref`. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f g k : Num M → Num M} {V₀ W Q F G U B d v x y l t w τ n m j a b c H H₀ : Num M} {D P : Num M → Prop}

/-- The part of S below v. -/
def rs (S : Sr (Num M)) (v : Num M) : Sr (Num M) where
  E x := S.E x ∧ S.lt x v
  lt x y := S.lt x y ∧ S.lt y v
  R1 x l := S.R1 x l ∧ S.lt x v ∧ ∀ i, Ops.lt i (Ops.ln l) → S.lt (Ops.gt l i) v
  R2 x y := S.R2 x y ∧ S.lt y v
  G x := S.G x ∧ S.lt x v

theorem DnS.rs (h : DnS S) (v : Num M) : DnS (rs S v) := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Dn₁ fun x => S.E x ∧ S.lt x v; dn
  · show Dn₂ fun x y => S.lt x y ∧ S.lt y v; dn
  · show Dn₂ fun x l => S.R1 x l ∧ S.lt x v ∧ ∀ i, Ops.lt i (Ops.ln l) → S.lt (Ops.gt l i) v; dn
  · show Dn₂ fun x y => S.R2 x y ∧ S.lt y v; dn
  · show Dn₁ fun x => S.G x ∧ S.lt x v; dn

theorem rs_PT : PT (rs S v) l ↔ PT S l ∧ ∀ i, below i (Ops.ln l) → S.lt (Ops.gt l i) v :=
  ⟨fun h => ⟨⟨fun i hi => (h.1 i hi).1, fun i j hj hij => (h.2 i j hj hij).imp_right And.left⟩, fun i hi => (h.1 i hi).2⟩,
    fun h => ⟨fun i hi => ⟨h.1.1 i hi, h.2 i hi⟩, fun i j hj hij => (h.1.2 i j hj hij).imp_right fun k => ⟨k, h.2 i (lt_tr _ _ _ hij hj)⟩⟩⟩
theorem rs_LL {l'} (h : ∀ i, below i (Ops.ln l') → S.lt (Ops.gt l' i) v) : LL (rs S v).lt l l' ↔ LL S.lt l l' := ⟨LL_mono fun _ _ _ k => k.1, LL_mono fun i _ hi k => ⟨k, h i hi⟩⟩
theorem rs_lin (h : LinS S) (v : Num M) : LinS (rs S v) :=
  ⟨fun x y k => ⟨⟨(h.s _ _ k.1).1, h.tr _ _ _ k.1 k.2⟩, (h.s _ _ k.1).2, k.2⟩, fun x k => h.irr _ k.1, fun x y z k k' => ⟨h.tr _ _ _ k.1 k'.1, k'.2⟩,
    fun x y k k' => (h.tot _ _ k.1 k'.1).imp_right (Or.imp (fun q => ⟨q, k'.2⟩) fun q => ⟨q, k.2⟩)⟩
theorem sg_lt (h : S.lt x v) : ∀ i, below i (Ops.ln (Ops.sg x)) → S.lt (Ops.gt (Ops.sg x) i) v := fun i hi => by rwa [gt_sg _ _ hi]
theorem rs_laws (h : Lw S) (hL : LinS S) (v : Num M) : Lw (rs S v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨k1, k2, k3⟩
    obtain ⟨a, b, c⟩ := h.s1 _ _ k1
    exact ⟨⟨a, k2⟩, rs_PT.2 ⟨b, k3⟩, (rs_LL k3).2 c⟩
  · rintro x y ⟨k1, k2⟩
    obtain ⟨a, b, c⟩ := h.s2 _ _ k1
    exact ⟨⟨a, hL.tr _ _ _ c k2⟩, ⟨b, k2⟩, c, k2⟩
  · rintro x l t ⟨k1, k2, k3⟩ hl hx hlt
    obtain ⟨p, q⟩ := rs_PT.1 hl
    exact ⟨h.btw _ _ _ k1 p ((rs_LL q).1 hx) (hlt.imp_right (rs_LL k3).1), k2, q⟩
  · rintro x y ⟨k1, k2⟩; exact ⟨h.sub _ _ k1, hL.tr _ _ _ (h.s2 _ _ k1).2.2 k2, sg_lt k2⟩
  · rintro x y l ⟨k1, k2, -⟩ ⟨k4, -, k6⟩; exact ⟨h.tr1 _ _ _ k1 k4, k2, k6⟩
  · rintro x y z ⟨k1, -⟩ ⟨k3, k4⟩; exact ⟨h.tr2 _ _ _ k1 k3, k4⟩
  · rintro x y z ⟨k1, k2⟩ ⟨k3, k4, -⟩ ⟨k5, -⟩; exact ⟨h.mix _ _ _ k1 k3 k5, k4⟩
theorem rs_gd (hS : GdM S) (v : Num M) : GdM (rs S v) := by
  refine ⟨rs_laws hS.laws hS.lin v, rs_lin hS.lin v, fun c hc => ⟨hS.gE _ hc.1, hc.2⟩, fun c l hc hl k => ?_, fun c g hg k => ⟨hS.g2 _ _ hg.1 k.1, k.2.1⟩⟩
  obtain ⟨p, q⟩ := rs_PT.1 hl
  exact ⟨hS.g1 _ _ hc.1 p ((rs_LL q).1 k), hc.2, q⟩
/-- Only the condition on the points that are not good is left. -/
theorem rs_sub (hS : Lw S) (hL : LinS S) (h : ∀ x l, S.lt x v → ¬ S.G x → S.R1 x l → ∀ i, below i (Ops.ln l) → S.lt (Ops.gt l i) v) : SubM (rs S v) S :=
  ⟨fun x hx => hx.1, fun x y hy => ⟨fun k => ⟨k, hy.2⟩, And.left⟩, fun x l hx hl => ⟨fun k => ⟨k, hx.2, (rs_PT.1 hl).2⟩, And.left⟩, fun x y hy => ⟨fun k => ⟨k, hy.2⟩, And.left⟩,
    fun x hx => ⟨fun k => ⟨k, hx.2⟩, And.left⟩, fun x l hx hg k => rs_PT.2 ⟨(hS.s1 _ _ k).2.1, h x l hx.2 (fun q => hg ⟨q, hx.2⟩) k⟩⟩

/-- **A certificate for v** (compare `Cert`): initial parts of S, increasing to v, such that each task that may stand above a part is realized above it in a later part, or is illegal
over a later part. The names in the task are not points below v. J says what "illegal" means: the plain form is ¬ LegM; the form of `CtW` names a witness. -/
structure CrtJ (J : Num M → Num M → Sr (Num M) → Prop) (S : Sr (Num M)) (v : Num M) (α : Num M → Num M) : Prop where
  dt : Dt₁ α
  lt : ∀ l, S.lt (α l) v
  mo : ∀ l l', below l l' → α l = α l' ∨ S.lt (α l) (α l')
  cof : ∀ x, S.lt x v → ∃ l, S.lt x (α l)
  sub : ∀ l, SubM (rs S (α l)) S
  ex : ∀ l V₀, ¬ S.lt (Ops.cp 0 V₀) v → (∀ x, nw V₀ x → ¬ S.lt x v) → StaM (rs S (α l)) V₀ → ∃ l', Le l l' ∧
    ((∃ g, Dt₁ g ∧ Rl (rs S (α (succ l'))) V₀ g ∧ ∀ x, nw V₀ x → ∀ y, S.lt y (α l) → S.lt y (g x)) ∨ J l V₀ (rs S (α l')))
abbrev Crt (S : Sr (Num M)) (v : Num M) (α : Num M → Num M) : Prop := CrtJ (fun _ V₀ K => ¬ LegM K V₀) S v α
def CertM (S : Sr (Num M)) (v : Num M) : Prop := ∃ α, Crt S v α

/-- E is an enumeration for the run V. -/
def EnE (N : Sr (Num M)) (V E : Num M → Num M) : Prop := Dt₁ E ∧ (∀ t m, ∃ n, below m n ∧ Cmp t (E n)) ∧ ∀ n, Stp N V (E n) n

/-- V, with the enumeration E, and P witness that V₀ is illegal over N: a free extension with a set without least element, or with a relation 2 from N that does not reflect. -/
def IlW (N : Sr (Num M)) (V₀ : Num M) (V E : Num M → Num M) (P : Num M → Prop) : Prop :=
  ¬ StaM N V₀ ∨ (Run N V₀ V ∧ EnE N V E ∧ (((∃ x, (frS N V).E x ∧ P x) ∧ ∀ x, (frS N V).E x → P x → ∃ y, (frS N V).E y ∧ P y ∧ (frS N V).lt y x) ∨
    ∃ c u, N.E c ∧ ¬ N.E u ∧ (frS N V).R2 c u ∧ ¬ Ref2 (frS N V) c u))
theorem IlW.not {V E : Num M → Num M} {P : Num M → Prop} (h : IlW N V₀ V E P) (dP : Dn₁ P) : ¬ LegM N V₀ := fun ⟨h1, h2⟩ => by
  rcases h with h | ⟨r, -, ⟨q1, q2⟩ | ⟨c, u, q1, q2, q3, q4⟩⟩
  · exact h h1
  · obtain ⟨x, x1, x2, x3⟩ := (h2 V r).1 P dP q1
    obtain ⟨y, y1, y2, y3⟩ := q2 x x1 x2
    exact x3 y y1 y2 y3
  · exact q4 ((h2 V r).2 c u q1 q2 q3)
theorem IlW.of (h : ¬ LegM N V₀) : ∃ V E P, Dt₁ V ∧ Dt₁ E ∧ Dn₁ P ∧ IlW N V₀ V E P := by
  have t : Dn₁ fun x : Num M => x = x := by dn
  by_cases st : StaM N V₀
  · have h : ¬ ∀ V, Run N V₀ V → _ := fun q => h ⟨st, q⟩
    push Not at h
    obtain ⟨V, r, h⟩ := h
    by_cases w : WfM (frS N V)
    · obtain ⟨c, u, q1, q2, q3, q4⟩ := h w
      exact ⟨V, _, _, r.dt, r.dt_e, t, .inr ⟨r, r.ex.choose_spec, .inr ⟨c, u, q1, q2, q3, q4⟩⟩⟩
    · unfold WfM at w
      push Not at w
      obtain ⟨P, dP, q1, q2⟩ := w
      exact ⟨V, _, P, r.dt, r.dt_e, dP, .inr ⟨r, r.ex.choose_spec, .inl ⟨q1, q2⟩⟩⟩
  · exact ⟨fun x => x, fun x => x, _, show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M), show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M), t, .inl st⟩

/-- The witness for v, l and V₀ is read off from two sets b and e; b gives the run and its enumeration. -/
def JW (b : Num M → Num M) (e : Num M → Prop) (v l V₀ : Num M) (K : Sr (Num M)) : Prop :=
  IlW K V₀ (fun i => b (Ops.pr (Ops.pr (Ops.pr v l) V₀) (Ops.pr (zero M) i))) (fun i => b (Ops.pr (Ops.pr (Ops.pr v l) V₀) (Ops.pr (succ (zero M)) i))) fun x => e (Ops.pr (Ops.pr (Ops.pr v l) V₀) x)
/-- **All certificates with their witnesses, as three sets** (`Mod*` of count-lean, section 5: with it "N is a model" needs no choice in Σ¹₂ form). -/
structure CtW (S : Sr (Num M)) (a b : Num M → Num M) (e : Num M → Prop) : Prop where
  da : Dt₁ a
  db : Dt₁ b
  de : Dn₁ e
  k : ∀ v, S.G v → CrtJ (JW b e v) S v fun l => a (Ops.pr v l)
theorem CrtJ.mono {J J' : Num M → Num M → Sr (Num M) → Prop} {α : Num M → Num M} (h : CrtJ J S v α) (g : ∀ l V₀ K, J l V₀ K → J' l V₀ K) : CrtJ J' S v α :=
  ⟨h.dt, h.lt, h.mo, h.cof, h.sub, fun l V₀ h1 h2 h3 => (h.ex l V₀ h1 h2 h3).imp fun l' q => ⟨q.1, q.2.imp_right (g _ _ _)⟩⟩
theorem JW.not {b : Num M → Num M} {e : Num M → Prop} (de : Dn₁ e) (h : JW b e v l V₀ K) : ¬ LegM K V₀ :=
  IlW.not h (Dn.rel₁ de (.fn₂ dt_pr (.const _ _) (.last _)))
theorem CtW.cert {a b : Num M → Num M} {e : Num M → Prop} (h : CtW S a b e) (hv : S.G v) : CertM S v := ⟨_, (h.k v hv).mono fun _ _ _ q => JW.not h.de q⟩

theorem Crt.fin {α : Num M → Num M} (h : Crt S v α) (hD : DnS S) (hL : LinS S) (L : Num M) (hl : ∀ x, Ops.mem x L → S.lt x v) : ∃ l, ∀ x, Ops.mem x L → S.lt x (α l) := by
  have a := h.dt; have a2 := dt_gt (M := M); have s2 := hD.lt
  obtain ⟨e, e1, e2⟩ := choose_ex (R := fun i n => S.lt (Ops.gt L i) (α n)) (by dn) (Ops.ln L) fun i hi => h.cof _ (hl _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩))
  have e1 : Ops.ln e = Ops.ln L := e1
  obtain ⟨b, hb⟩ := bd_l e
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx
  exact (h.mo _ _ (lt_tr _ _ _ (lt_sg _) (hb i (by rw [e1]; exact hi)))).elim (fun q => q ▸ e2 i hi) fun q => hL.tr _ _ _ (e2 i hi) q

/-- **Lemma 3.** -/
theorem good_ref (hD : DnS S) (hS : GdM S) (hW : WfM S) (Fr : Fre S) (hC : ∀ v, S.G v → CertM S v) (h1 : ∀ a b, ¬ S.G a → S.R1 a b → Ref1 S a b) (h2 : ∀ a b, S.R2 a b → Ref2 S a b ∧ Up S a b) :
    ∀ a b, S.R1 a b → Ref1 S a b := by
  have LS := hS.lin
  suffices key : ∀ b, PT S b → ∀ c, S.G c → S.R1 c b → RefN S c b by
    intro a b hab
    by_cases ha : S.G a
    · exact ref1_iff.2 (key b (hS.laws.s1 _ _ hab).2.1 a ha hab)
    · exact h1 a b ha hab
  have dr := dn_refN hD; have s3 := hD.R1; have s5 := hD.G
  have dL : Dn₂ (LL S.lt) := by
    have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below; have s2 := hD.lt
    show Dn₂ fun l l' => LL S.lt l l'; unfold LL; dn
  refine list_ind hD hW LS (P := fun b => ∀ c, S.G c → S.R1 c b → RefN S c b) (by dn) fun b hb ih c hc hcb => ref1_iff.1 ?_
  intro W f hT hP df r hfb ht H hH
  obtain ⟨α, C⟩ := hC c hc
  obtain ⟨F, hF⟩ := pm_ex W
  obtain ⟨U₀, hU₀⟩ := tg_ex W
  obtain ⟨G, g1, so⟩ := srt hD LS (mp f (Ops.cp 1 W)) fun x hx => by obtain ⟨y, k, rfl⟩ := (im_iff df _ _).1 hx; exact r.E _ k
  have hG : ∀ x, Ops.mem x G ↔ ∃ y, nw W y ∧ f y = x := fun x => (g1 x).trans (im_iff df _ _)
  have giG : Inj G := fun i j hij hj e => LS.irr _ (e ▸ so i j hij hj)
  have cG : ∀ x g, S.lt x c → Ops.mem g G → S.lt x g := fun x g hx hg => by obtain ⟨y, k, rfl⟩ := (hG g).1 hg; exact lt_le' LS hx (hfb y k).1
  have GE : ∀ g, Ops.mem g G → S.E g := fun g hg => by obtain ⟨y, k, rfl⟩ := (hG g).1 hg; exact r.E _ k
  obtain ⟨L, hL⟩ := uni_ex F H
  obtain ⟨l, hl⟩ := C.fin hD LS L fun x hx => ((hL x).1 hx).elim (fun hx => hP x ((hF x).1 hx)) (hH x)
  have mo : ∀ {i j x}, Le i j → S.lt x (α i) → S.lt x (α j) := fun h k => h.elim (fun e => e ▸ k) fun h => (C.mo _ _ h).elim (fun q => q ▸ k) fun q => LS.tr _ _ _ k q
  have Fl : ∀ x, Ops.mem x F → S.lt x (α l) := fun x hx => hl x ((hL x).2 (.inl hx))
  -- the task of the facts of S on G
  obtain ⟨d, -, hd⟩ := Fr c
  have s1 := hD.E
  obtain ⟨w, w1, w2, w3⟩ := new_ex (K := ⟨fun x => S.E x ∨ x = d, S.lt, S.R1, S.R2, S.G⟩) (show Dn₁ fun x => S.E x ∨ x = d by dn) (fun b => by
    obtain ⟨c, c1, c2⟩ := mx_ex b d
    obtain ⟨x, x1, x2⟩ := Fr c
    exact ⟨x, lt_tr _ _ _ c1 x1, fun g => g.elim x2 fun e => num_irr _ (lt_tr _ _ _ (e ▸ x1) c2)⟩) (Ops.ln G)
  obtain ⟨V₀, tk⟩ := task_ex (w := w) (m := fun _ => False) hD (Dn.congr (show Dn₁ fun x : Num M => ¬ x = x by dn) fun d => ⟨fun k => k rfl, False.elim⟩) giG d F (mp (mp f) U₀)
  have nV : ∀ x, nw V₀ x → ¬ S.E x := fun x hx k => by unfold nw at hx; rw [tk.c1] at hx; exact w2 x hx (.inl k)
  have sta : ∀ l', Le l l' → StaM (rs S (α l')) V₀ := fun l' hl' => sta_of (hD.rs _) hS (rs_gd hS _) (C.sub l') hd w1 (fun x hx => ⟨fun k => w2 x hx (.inl k), fun k => w2 x hx (.inr k)⟩) w3 so
    (fun g hg => ⟨GE g hg, fun k => LS.irr _ (cG _ _ (LS.tr _ _ _ k.2 (C.lt l')) hg)⟩) (fun x g hx hg => cG _ _ (LS.tr _ _ _ hx.2 (C.lt l')) hg) (fun x hx => ⟨(LS.s _ _ (Fl x hx)).1, mo hl' (Fl x hx)⟩) tk
  have drG : Dt₁ (rn G w) := dt_rn giG
  have wm : ∀ g, Ops.mem g G → nw V₀ (rn G w g) := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
    rw [rn_new giG hi]; unfold nw; rw [tk.c1]; exact (mem_pl _ _).2 ⟨i, by rwa [w1], rfl⟩
  have FG : ∀ x, Ops.mem x F → ¬ Ops.mem x G := fun x hx k => LS.irr _ (cG x x (hP x ((hF x).1 hx)) k)
  have Fw : ∀ x, Ops.mem x F → ¬ nw V₀ x := fun x hx k => nV x k (LS.s _ _ (Fl x hx)).1
  have tV : Tw V₀ := ⟨fun x t k => by obtain ⟨g, s, q, rfl, -⟩ := (tk.t1 _ _).1 k; exact wm g q.1, fun x y k => by obtain ⟨g, g', q, rfl, rfl⟩ := (tk.t2 _ _).1 k; exact ⟨wm g q.1, wm g' q.2.1⟩,
    fun x y k => by obtain ⟨g, q, rfl⟩ := (tk.tx _ _).1 k; exact ⟨Fw x q.1, wm g q.2.1⟩⟩
  obtain ⟨l', hl', ⟨g, dg, rg, ga⟩ | il⟩ := C.ex l V₀ (by rw [tk.c0]; exact fun q => hd (LS.s _ _ q).1) (fun x hx q => nV x hx (LS.s _ _ q).1) (sta l (.inl rfl))
  · -- the task is realized below c
    have rS := (C.sub (succ l')).rl' (rs_laws hS.laws LS _) tV rg
    obtain ⟨θ, dθ, θ1, θ2⟩ := dt_ite (P := fun x => Ops.mem x G) (Dn.rel₂ dn_mem (.last _) (.const _ _)) (dt_comp dg drG) (g := fun x => x) (show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M))
    have kp : Kp S S F G (mp (mp f) U₀) θ := by
      refine ⟨fun x hx => θ2 x (FG x hx), fun g' hg' => by rw [θ1 g' hg']; exact rS.E _ (wm g' hg'), fun x g' hx hg' k => ?_, fun g' s hg' hs hs' k => ?_, fun x g' hx hg' k => ?_⟩
      · rw [θ1 g' hg']
        rcases hx with hx | hx
        · rw [θ2 x (FG x hx)]; exact ga _ (wm g' hg') x (Fl x hx)
        · rw [θ1 x hx]
          obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx
          obtain ⟨j, hj, rfl⟩ := (mem_pl _ _).1 hg'
          refine rS.lt _ _ ⟨i, j, ?_, by rw [tk.c1, w1]; exact hj, by rw [tk.c1, rn_new giG hi], by rw [tk.c1, rn_new giG hj]⟩
          rcases num_tri i j with q | q | q
          · exact q
          · exact absurd (q ▸ k) (LS.irr _)
          · exact absurd (LS.tr _ _ _ k (so j i q hi)) (LS.irr _)
      · have p := (tk.t1 _ _).2 ⟨g', s, ⟨hg', hs, hs', k⟩, rfl, rfl⟩
        have e : mp g (mp (rn G w) s) = mp θ s := by
          rw [mp_mp dg drG (dt_comp dg drG)]
          refine mp_cong (dt_comp dg drG) dθ fun i hi => ?_
          rcases hs' i hi with q | q
          · rw [θ2 _ (FG _ q)]
            show g (rn G w _) = _
            rw [rn_old (FG _ q)]
            exact rS.fx _ ⟨Fw _ q, .inr ⟨_, _, i, p, by rw [mp_ln drG]; exact hi, by rw [mp_gt drG _ hi, rn_old (FG _ q)]⟩⟩
          · exact (θ1 _ q).symm
        rw [θ1 g' hg', ← e]; exact rS.r1 _ _ p
      · rw [θ1 g' hg']
        rcases hx with hx | hx
        · have p := (tk.tx x _).2 ⟨g', ⟨hx, hg', k⟩, rfl⟩
          have := rS.rx _ _ p
          rw [rS.fx x ⟨Fw x hx, .inl ⟨_, p⟩⟩] at this
          rw [θ2 x (FG x hx)]; exact this
        · rw [θ1 x hx]; exact rS.r2 _ _ ((tk.t2 _ _).2 ⟨x, g', ⟨hx, hg', k⟩, rfl, rfl⟩)
    have fc := full_copy hT r df dθ (fun x => (hF x).2) (fun x hx => (hG _).2 ⟨x, hx, rfl⟩) (fun x u k => (im_iff (dt_mp df) _ _).2 ⟨u, (hU₀ u).2 ⟨x, k⟩, rfl⟩) kp
    refine ⟨_, dt_comp dθ df, fc, fun x hx => ?_⟩
    have fG := (hG _).2 ⟨x, hx, rfl⟩
    show S.lt (θ (f x)) c ∧ ∀ h, Ops.mem h H → S.lt h (θ (f x))
    rw [θ1 _ fG]
    exact ⟨LS.tr _ _ _ (rg.E _ (wm _ fG)).2 (C.lt _), fun y hy => ga _ (wm _ fG) y (hl y ((hL y).2 (.inr hy)))⟩
  · -- the task is realized in S itself, so it is legal
    refine absurd ?_ il
    have dw : Dt₁ (rn w G) := dt_rn w3
    have wg : ∀ g, Ops.mem g G → rn w G (rn G w g) = g := fun g hg => by
      obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
      rw [rn_new giG hi, rn_new w3 (by rwa [w1])]
    have wx : ∀ x, S.E x → rn w G x = x := fun x hx => rn_old fun k => w2 x k (.inl hx)
    have nG : ∀ x, nw V₀ x → ∃ g, Ops.mem g G ∧ rn w G x = g := fun x hx => by
      unfold nw at hx; rw [tk.c1] at hx
      obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx
      exact ⟨_, (mem_pl _ _).2 ⟨i, by rwa [← w1], rfl⟩, rn_new w3 hi⟩
    have Gb : ∀ g, Ops.mem g G → LL S.lt (Ops.sg g) b := fun g hg => by obtain ⟨y, k, rfl⟩ := (hG g).1 hg; exact (hfb y k).2
    have ws : ∀ {g s}, A1 S G F (mp (mp f) U₀) g s → mp (rn w G) (mp (rn G w) s) = s := fun {g s} q => by
      rw [mp_mp dw drG (dt_comp dw drG)]
      refine mp_eq (dt_comp dw drG) _ _ rfl fun i hi => ?_
      show _ = rn w G (rn G w _)
      rcases q.2.2.1 i hi with q | q
      · rw [rn_old (FG _ q), wx _ (LS.s _ _ (Fl _ q)).1]
      · rw [wg _ q]
    have αE := (LS.s _ _ (C.lt l')).1
    refine legal (N := rs S (α l')) (S := S) (H₀ := Ops.sg (α l')) (D := fun l => LL S.lt l b) (g := rn w G) (rs_gd hS _) (hD.rs _) ?_ hW (C.sub l') (fun c l hc hl k => hS.g1 _ _ hc.1 hl k) (sta l' hl') ?_
    · refine ⟨hD, Dn.rel₂ dL (.last _) (.const _ _), hS.laws, LS, fun l l' k _ q => LE_LL LS.tr q k, fun x hx => hx.1, (C.sub l').lt, fun x l k => k.1, fun x y k => k.1, fun h hh => by rw [mem_sg.1 hh]; exact αE,
        fun y _ hy x hx => LS.tr _ _ _ hx.2 (hy _ (mem_sg.2 rfl)), fun a b' _ hb' hab => ?_, fun a b' _ hab => h2 a b' hab⟩
      by_cases ha : S.G a
      · exact ref1_iff.2 (ih b' (hS.laws.s1 _ _ hab).2.1 hb' a ha hab)
      · exact h1 a b' ha hab
    · refine ⟨dw, fun x hx => wx x hx.1, fun x hx => ?_, fun x y k => ?_, fun x t k => ?_, fun x y k => ?_, fun x y k => ?_, fun x hx => ?_, fun x t k => ?_⟩
      · obtain ⟨g, hg, e⟩ := nG x hx
        rw [e]; exact ⟨GE g hg, fun h hh => by rw [mem_sg.1 hh]; exact cG _ _ (C.lt l') hg⟩
      · obtain ⟨i, j, hij, hj, rfl, rfl⟩ := k
        rw [tk.c1] at hj ⊢
        rw [rn_new w3 (lt_tr _ _ _ hij hj), rn_new w3 hj]; exact so i j hij (by rwa [← w1])
      · obtain ⟨g, s, q, rfl, rfl⟩ := (tk.t1 _ _).1 k
        rw [wg g q.1, ws q]; exact q.2.2.2
      · obtain ⟨g, g', q, rfl, rfl⟩ := (tk.t2 _ _).1 k
        rw [wg g q.1, wg g' q.2.1]; exact q.2.2
      · obtain ⟨g, q, rfl⟩ := (tk.tx _ _).1 k
        rw [wx x (LS.s _ _ (Fl x q.1)).1, wg g q.2.1]; exact q.2.2
      · obtain ⟨g, hg, e⟩ := nG x hx; rw [e]; exact Gb g hg
      · obtain ⟨g, s, q, rfl, rfl⟩ := (tk.t1 _ _).1 k
        rw [ws q]
        rcases q.2.1 with p | ⟨g', hg', rfl⟩
        · obtain ⟨u, hu, rfl⟩ := (im_iff (dt_mp df) _ _).1 p
          obtain ⟨y, hy⟩ := (hU₀ u).1 hu
          exact ht y u hy
        · exact Gb g' hg'

#print axioms good_ref
end QiOutside

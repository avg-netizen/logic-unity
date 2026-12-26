import LimM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Complete templates, in a model of ACA₀** (compare `tmpl`, `tmpl_rea`, `legal_of_real`, `ref2_trans`). A complete template of finitely many points G over F has all facts of S on G as its
relations. Then: a template that is realized in a model is legal over the parts below it (`TkD.leg`), and relation 2 reflects along compositions (`ref2_tr`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N S S' : Sr (Num M)} {f g : Num M → Num M} {V₀ W F G U A d w x y l t n m a b h H H₀ : Num M}

/-- V₀ is the task of all facts of S on G, with parameters F and new names w. -/
structure TkD (S : Sr (Num M)) (d G w F U V₀ : Num M) : Prop where
  hd : ¬ S.E d
  w1 : Ops.ln w = Ops.ln G
  w2 : ∀ x, Ops.mem x w → ¬ S.E x ∧ ¬ x = d
  w3 : Inj w
  so : ∀ i j, below i j → below j (Ops.ln G) → S.lt (Ops.gt G i) (Ops.gt G j)
  GE : ∀ g, Ops.mem g G → S.E g
  FE : ∀ x, Ops.mem x F → S.E x
  up : ∀ x g, Ops.mem x F → Ops.mem g G → S.lt x g
  tk : Tsk S d G w F U (fun _ => False) V₀

/-- The complete template of given points G over F exists. -/
theorem tkd_mk (hD : DnS S) (hL : LinS S) (Fr : Fre S) (F U : Num M) (so : ∀ i j, below i j → below j (Ops.ln G) → S.lt (Ops.gt G i) (Ops.gt G j)) (GE : ∀ g, Ops.mem g G → S.E g)
    (FE : ∀ x, Ops.mem x F → S.E x) (up : ∀ x g, Ops.mem x F → Ops.mem g G → S.lt x g) : ∃ d w V₀, TkD S d G w F U V₀ := by
  have giG : Inj G := fun i j hij hj e => hL.irr _ (e ▸ so i j hij hj)
  obtain ⟨d, -, hd⟩ := Fr F
  have s1 := hD.E
  obtain ⟨w, w1, w2, w3⟩ := new_ex (K := ⟨fun x => S.E x ∨ x = d, S.lt, S.R1, S.R2, S.G⟩) (show Dn₁ fun x => S.E x ∨ x = d by dn) (fun b => by
    obtain ⟨c, c1, c2⟩ := mx_ex b d
    obtain ⟨x, x1, x2⟩ := Fr c
    exact ⟨x, lt_tr _ _ _ c1 x1, fun g => g.elim x2 fun e => num_irr _ (lt_tr _ _ _ (e ▸ x1) c2)⟩) (Ops.ln G)
  obtain ⟨V₀, tk⟩ := task_ex (w := w) (m := fun _ => False) hD (Dn.congr (show Dn₁ fun x : Num M => ¬ x = x by dn) fun d => ⟨fun k => k rfl, False.elim⟩) giG d F U
  exact ⟨d, w, V₀, hd, w1, fun x hx => ⟨fun k => w2 x hx (.inl k), fun k => w2 x hx (.inr k)⟩, w3, so, GE, FE, up, tk⟩

theorem tkd_ex (hD : DnS S) (hL : LinS S) (Fr : Fre S) (df : Dt₁ f) (F U : Num M) (hA : ∀ x, Ops.mem x A → S.E (f x)) (FE : ∀ x, Ops.mem x F → S.E x)
    (up : ∀ x y, Ops.mem x F → Ops.mem y A → S.lt x (f y)) : ∃ d G w V₀, TkD S d G w F U V₀ ∧ ∀ x, Ops.mem x G ↔ ∃ y, Ops.mem y A ∧ f y = x := by
  obtain ⟨G, g1, so⟩ := srt hD hL (mp f A) fun x hx => by obtain ⟨y, k, rfl⟩ := (im_iff df _ _).1 hx; exact hA _ k
  have hG : ∀ x, Ops.mem x G ↔ ∃ y, Ops.mem y A ∧ f y = x := fun x => (g1 x).trans (im_iff df _ _)
  obtain ⟨d, w, V₀, k⟩ := tkd_mk hD hL Fr F U so (fun g hg => by obtain ⟨y, k, rfl⟩ := (hG g).1 hg; exact hA _ k) FE fun x g hx hg => by obtain ⟨y, k, rfl⟩ := (hG g).1 hg; exact up _ _ hx k
  exact ⟨d, G, w, V₀, k, hG⟩

section tkd
variable (k : TkD S d G w F U V₀) (hL : LinS S)
include k hL

theorem TkD.gi : Inj G := fun i j hij hj e => hL.irr _ (e ▸ k.so i j hij hj)
theorem TkD.FG (hx : Ops.mem x F) : ¬ Ops.mem x G := fun q => hL.irr _ (k.up x x hx q)
omit hL in
theorem TkD.nV (hx : nw V₀ x) : ¬ S.E x := by unfold nw at hx; rw [k.tk.c1] at hx; exact (k.w2 x hx).1
theorem TkD.wm (hg : Ops.mem x G) : nw V₀ (rn G w x) := by
  obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
  rw [rn_new (k.gi hL) hi]; unfold nw; rw [k.tk.c1]; exact (mem_pl _ _).2 ⟨i, by rwa [k.w1], rfl⟩
omit hL in
theorem TkD.Fw (hx : Ops.mem x F) : ¬ nw V₀ x := fun q => k.nV q (k.FE x hx)
theorem TkD.tw : Tw V₀ :=
  ⟨fun x t q => by obtain ⟨g, s, p, rfl, -⟩ := (k.tk.t1 _ _).1 q; exact k.wm hL p.1, fun x y q => by obtain ⟨g, g', p, rfl, rfl⟩ := (k.tk.t2 _ _).1 q; exact ⟨k.wm hL p.1, k.wm hL p.2.1⟩,
    fun x y q => by obtain ⟨g, p, rfl⟩ := (k.tk.tx _ _).1 q; exact ⟨k.Fw p.1, k.wm hL p.2.1⟩⟩
theorem TkD.pm (h : Pm V₀ x) : Ops.mem x F := by
  obtain ⟨h1, ⟨y, q⟩ | ⟨y, t, i, q, hi, rfl⟩⟩ := h
  · obtain ⟨g, p, -⟩ := (k.tk.tx _ _).1 q; exact p.1
  · obtain ⟨g, s, p', -, rfl⟩ := (k.tk.t1 _ _).1 q
    have dr : Dt₁ (rn G w) := dt_rn (k.gi hL)
    rw [mp_ln dr] at hi; rw [mp_gt dr _ hi] at h1 ⊢
    rcases p'.2.2.1 i hi with p | p
    · rw [rn_old (k.FG hL p)]; exact p
    · exact absurd (k.wm hL p) h1
omit hL in
theorem TkD.wx (hx : S.E x) : rn w G x = x := rn_old fun q => (k.w2 x q).1 hx
theorem TkD.wg (hg : Ops.mem x G) : rn w G (rn G w x) = x := by
  obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
  rw [rn_new (k.gi hL) hi, rn_new k.w3 (by rwa [k.w1])]
omit hL in
theorem TkD.wG (hx : nw V₀ x) : Ops.mem (rn w G x) G := by
  unfold nw at hx; rw [k.tk.c1] at hx
  obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx
  rw [rn_new k.w3 hi]; exact (mem_pl _ _).2 ⟨i, by rwa [← k.w1], rfl⟩
theorem TkD.ws {g s} (q : A1 S G F U g s) : mp (rn w G) (mp (rn G w) s) = s := by
  have dw : Dt₁ (rn w G) := dt_rn k.w3
  have dr : Dt₁ (rn G w) := dt_rn (k.gi hL)
  rw [mp_mp dw dr (dt_comp dw dr)]
  refine mp_eq (dt_comp dw dr) _ _ rfl fun i hi => ?_
  show _ = rn w G (rn G w _)
  rcases q.2.2.1 i hi with q | q
  · rw [rn_old (k.FG hL q), k.wx (k.FE _ q)]
  · rw [k.wg hL q]
/-- The points G realize the template. -/
theorem TkD.rl : Rl S V₀ (rn w G) := by
  refine ⟨fun x hx => k.GE _ (k.wG hx), fun x y q => ?_, fun x t q => ?_, fun x y q => ?_, fun x y q => ?_, fun x hx => k.wx (k.FE _ (k.pm hL hx))⟩
  · obtain ⟨i, j, hij, hj, rfl, rfl⟩ := q
    rw [k.tk.c1] at hj ⊢
    rw [rn_new k.w3 (lt_tr _ _ _ hij hj), rn_new k.w3 hj]; exact k.so i j hij (by rwa [← k.w1])
  · obtain ⟨g, s, p, rfl, rfl⟩ := (k.tk.t1 _ _).1 q
    rw [k.wg hL p.1, k.ws hL p]; exact p.2.2.2
  · obtain ⟨g, g', p, rfl, rfl⟩ := (k.tk.t2 _ _).1 q
    rw [k.wg hL p.1, k.wg hL p.2.1]; exact p.2.2
  · obtain ⟨g, p, rfl⟩ := (k.tk.tx _ _).1 q
    rw [k.wx (k.FE _ p.1), k.wg hL p.2.1]; exact p.2.2

/-- Another copy of the template keeps all facts on F and G. -/
theorem TkD.kp (dg : Dt₁ g) (r : Rl S' V₀ g) (lo : ∀ x y, Ops.mem x F → nw V₀ y → S'.lt x (g y)) :
    ∃ θ, Dt₁ θ ∧ (∀ x, ¬ Ops.mem x G → θ x = x) ∧ (∀ x, Ops.mem x G → θ x = g (rn G w x)) ∧ Kp S S' F G U θ := by
  have dr : Dt₁ (rn G w) := dt_rn (k.gi hL)
  have LS := hL
  obtain ⟨θ, dθ, θ1, θ2⟩ := dt_ite (P := fun x => Ops.mem x G) (Dn.rel₂ dn_mem (.last _) (.const _ _)) (dt_comp dg dr) (g := fun x => x) (show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M))
  refine ⟨θ, dθ, θ2, θ1, fun x hx => θ2 x (k.FG hL hx), fun g' hg' => by rw [θ1 g' hg']; exact r.E _ (k.wm hL hg'), fun x g' hx hg' q => ?_, fun g' s hg' hs hs' q => ?_, fun x g' hx hg' q => ?_⟩
  · rw [θ1 g' hg']
    rcases hx with hx | hx
    · rw [θ2 x (k.FG hL hx)]; exact lo _ _ hx (k.wm hL hg')
    · rw [θ1 x hx]
      obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx
      obtain ⟨j, hj, rfl⟩ := (mem_pl _ _).1 hg'
      refine r.lt _ _ ⟨i, j, ?_, by rw [k.tk.c1, k.w1]; exact hj, by rw [k.tk.c1, rn_new (k.gi hL) hi], by rw [k.tk.c1, rn_new (k.gi hL) hj]⟩
      rcases num_tri i j with p | p | p
      · exact p
      · exact absurd (p ▸ q) (LS.irr _)
      · exact absurd (LS.tr _ _ _ q (k.so j i p hi)) (LS.irr _)
  · have p := (k.tk.t1 _ _).2 ⟨g', s, ⟨hg', hs, hs', q⟩, rfl, rfl⟩
    have e : mp g (mp (rn G w) s) = mp θ s := by
      rw [mp_mp dg dr (dt_comp dg dr)]
      refine mp_cong (dt_comp dg dr) dθ fun i hi => ?_
      rcases hs' i hi with q | q
      · rw [θ2 _ (k.FG hL q)]
        show g (rn G w _) = _
        rw [rn_old (k.FG hL q)]
        exact r.fx _ ⟨k.Fw q, .inr ⟨_, _, i, p, by rw [mp_ln dr]; exact hi, by rw [mp_gt dr _ hi, rn_old (k.FG hL q)]⟩⟩
      · exact (θ1 _ q).symm
    rw [θ1 g' hg', ← e]; exact r.r1 _ _ p
  · rw [θ1 g' hg']
    rcases hx with hx | hx
    · have p := (k.tk.tx x _).2 ⟨g', ⟨hx, hg', q⟩, rfl⟩
      have := r.rx _ _ p
      rw [r.fx x ⟨k.Fw hx, .inl ⟨_, p⟩⟩] at this
      rw [θ2 x (k.FG hL hx)]; exact this
    · rw [θ1 x hx]; exact r.r2 _ _ ((k.tk.t2 _ _).2 ⟨x, g', ⟨hx, hg', q⟩, rfl, rfl⟩)
end tkd

/-- The same task belongs to a part that contains F and G. -/
theorem TkD.part (k : TkD S d G w F U V₀) (h : SubM N S) (hS : Lw S) (hW : Lw N) (GN : ∀ g, Ops.mem g G → N.E g) (FN : ∀ x, Ops.mem x F → N.E x) : TkD N d G w F U V₀ := by
  have so : ∀ i j, below i j → below j (Ops.ln G) → N.lt (Ops.gt G i) (Ops.gt G j) := fun i j hij hj => (h.lt _ _ (GN _ ((mem_pl _ _).2 ⟨j, hj, rfl⟩))).1 (k.so i j hij hj)
  have eN : ∀ {s}, (∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) → ∀ i, below i (Ops.ln s) → N.E (Ops.gt s i) := fun hs i hi => (hs i hi).elim (FN _) (GN _)
  refine ⟨fun q => k.hd (h.sub _ q), k.w1, fun x hx => ⟨fun q => (k.w2 x hx).1 (h.sub _ q), (k.w2 x hx).2⟩, k.w3, so, GN, FN, fun x g hx hg => (h.lt _ _ (GN g hg)).1 (k.up x g hx hg), k.tk.c0, k.tk.c1, fun x t => ?_, fun x y => ?_, fun x y => ?_, k.tk.tm⟩
  · refine (k.tk.t1 x t).trans (exists_congr fun g => exists_congr fun s => and_congr_left fun _ => and_congr_right fun hg => and_congr_right fun _ => and_congr_right fun hs => ?_)
    exact ⟨fun q => (h.r1 _ _ (GN g hg) (h.pt (hS.s1 _ _ q).2.1 (eN hs))).1 q, h.upR1 hW⟩
  · exact (k.tk.t2 x y).trans (exists_congr fun g => exists_congr fun g' => and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun hg' => h.r2 _ _ (GN _ hg'))
  · exact (k.tk.tx x y).trans (exists_congr fun g => and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun hg => h.r2 _ _ (GN _ hg))

/-- **A template that is realized in a model above H₀ is legal over the part N below H₀.** -/
theorem TkD.leg (k : TkD S d G w F U V₀) (hS : ModM S) (hN : GdM N) (hD : DnS N) (h : SubM N S) (hE : ∀ h, Ops.mem h H₀ → S.E h)
    (fl : ∀ y, S.E y → (∀ h, Ops.mem h H₀ → S.lt h y) → ∀ x, N.E x → S.lt x y) (GH : ∀ g, Ops.mem g G → ∀ h, Ops.mem h H₀ → S.lt h g) (FN : ∀ x, Ops.mem x F → N.E x) : LegM N V₀ := by
  have hL := hS.gd.lin
  have GN : ∀ g, Ops.mem g G → ¬ N.E g := fun g hg q => hL.irr _ (fl g (k.GE g hg) (GH g hg) g q)
  have st := sta_of hD hS.gd hN h k.hd k.w1 k.w2 k.w3 k.so (fun g hg => ⟨k.GE g hg, GN g hg⟩) (fun x g hx hg => fl g (k.GE g hg) (GH g hg) x hx) FN k.tk
  have r := k.rl hL
  refine legal (S := S) (H₀ := H₀) (D := fun _ => True) (g := rn w G) hN hD ?_ hS.wf h (fun c l hc hl q => hS.gd.g1 _ _ ((h.g _ (hN.gE _ hc)).2 hc) hl q) st ?_
  · exact ⟨hS.dN, Dn.congr (show Dn₁ fun x : Num M => x = x by dn) fun d => ⟨fun _ => trivial, fun _ => rfl⟩, hS.gd.laws, hL, fun _ _ _ _ _ => trivial, h.sub, h.lt, fun x l q => h.upR1 hN.laws q,
      fun x y q => h.upR2 hN.laws q, hE, fl, fun a b _ _ q => hS.r1 _ _ q, fun a b _ q => hS.r2 _ _ q⟩
  · exact ⟨dt_rn k.w3, fun x hx => k.wx (h.sub _ hx), fun x hx => ⟨r.E x hx, GH _ (k.wG hx)⟩, r.lt, r.r1, r.r2, r.rx, fun _ _ => trivial, fun _ _ _ => trivial⟩

/-- **Relation 2 reflects along compositions** (compare `ref2_trans`). -/
theorem ref2_tr (hD : DnS S) (hS : GdM S) (Fr : Fre S) (hah : S.R2 a h) (hhb : S.R2 h b) (h1 : Ref2 S a h) (h2 : Ref2 S h b) : Ref2 S a b := by
  have LS := hS.lin
  have hW := hS.laws
  obtain ⟨-, hE, ahl⟩ := hW.s2 _ _ hah
  obtain ⟨-, bE, hbl⟩ := hW.s2 _ _ hhb
  intro W f hT hP df r hb H hH
  have s2 := hD.lt
  obtain ⟨F₀, hF₀⟩ := pm_ex W
  obtain ⟨U₀, hU₀⟩ := tg_ex W
  obtain ⟨A₂, hA₂⟩ := sep_ex (R := fun y => f y = h ∨ S.lt h (f y)) (by dn) (Ops.cp 1 W)
  obtain ⟨A₁, hA₁⟩ := sep_ex (R := fun y => S.lt (f y) h) (by dn) (Ops.cp 1 W)
  obtain ⟨F, hF⟩ := uni_ex F₀ (mp f A₁)
  have Fl : ∀ x, Ops.mem x F → S.lt x h := fun x hx => ((hF x).1 hx).elim (fun q => LS.tr _ _ _ (hP x ((hF₀ x).1 q)) ahl) fun q => by
    obtain ⟨y, p, rfl⟩ := (im_iff df _ _).1 q; exact ((hA₁ y).1 p).2
  have side : ∀ y, nw W y → Ops.mem y A₁ ∨ Ops.mem y A₂ := fun y hy => by
    rcases LS.tot (f y) h (r.E y hy) hE with q | q | q
    · exact .inr ((hA₂ y).2 ⟨hy, .inl q⟩)
    · exact .inl ((hA₁ y).2 ⟨hy, q⟩)
    · exact .inr ((hA₂ y).2 ⟨hy, .inr q⟩)
  obtain ⟨d, G, w, V₀, k, hG⟩ := tkd_ex (A := A₂) hD LS Fr df F (mp (mp f) U₀) (fun x hx => r.E x ((hA₂ x).1 hx).1) (fun x hx => (LS.s _ _ (Fl x hx)).1) fun x y hx hy => lt_le' LS (Fl x hx) ((hA₂ y).1 hy).2
  have Gh : ∀ x, Ops.mem x G → le' S h x := fun x hx => by obtain ⟨y, q, rfl⟩ := (hG x).1 hx; exact ((hA₂ y).1 q).2
  have FG : ∀ y, nw W y → Ops.mem (f y) F ∨ Ops.mem (f y) G := fun y hy => (side y hy).imp (fun q => (hF _).2 (.inr (mem_im df _ _ q))) fun q => (hG _).2 ⟨y, q, rfl⟩
  have FG' : ∀ x, Ops.mem x F₀ ∨ Ops.mem x (mp f (Ops.cp 1 W)) → Ops.mem x F ∨ Ops.mem x G := fun x hx => hx.elim (fun q => .inl ((hF x).2 (.inl q))) fun q => by
    obtain ⟨y, p, rfl⟩ := (im_iff df _ _).1 q; exact FG y p
  obtain ⟨B, hB⟩ := mem_ex.2 F a
  obtain ⟨g, ⟨dg, rg, gb⟩, mk⟩ := h2 V₀ (rn w G) (k.tw LS) (fun x hx => Fl x (k.pm LS hx)) (dt_rn k.w3) (k.rl LS) (fun x hx => by
    obtain ⟨y, q, e⟩ := (hG _).1 (k.wG hx)
    rw [← e]; exact ⟨((hA₂ y).1 q).2, (hb y ((hA₂ y).1 q).1).2⟩) B fun x hx => ((hB x).1 hx).elim (Fl x) fun e => e ▸ ahl
  obtain ⟨θ, dθ, θ2, θ1, K⟩ := k.kp LS dg rg fun x y hx hy => (gb y hy).2 x ((hB x).2 (.inl hx))
  have θF : ∀ x, Ops.mem x F → θ x = x := K.fx
  have low : ∀ {x y}, Ops.mem x F ∨ Ops.mem x G → Ops.mem y F → S.lt x y → Ops.mem x F := fun {x y} hx hy q => hx.resolve_right fun p => LS.irr _ (lt_le' LS (LS.tr _ _ _ q (Fl y hy)) (Gh x p))
  have θlt : ∀ {x y}, Ops.mem x F ∨ Ops.mem x G → Ops.mem y F ∨ Ops.mem y G → S.lt x y → S.lt (θ x) (θ y) := fun {x y} hx hy q => hy.elim (fun hy => by rw [θF x (low hx hy q), θF y hy]; exact q) fun hy => K.lt _ _ hx hy q
  have θh : ∀ x, Ops.mem x F ∨ Ops.mem x G → S.lt (θ x) h := fun x hx => hx.elim (fun hx => by rw [θF x hx]; exact Fl x hx) fun hx => by rw [θ1 x hx]; exact (gb _ (k.wm LS hx)).1
  have θE : ∀ x, Ops.mem x F ∨ Ops.mem x G → S.E (θ x) := fun x hx => (LS.s _ _ (θh x hx)).1
  have xE : ∀ x, Ops.mem x F ∨ Ops.mem x G → S.E x := fun x hx => hx.elim (k.FE x) (k.GE x)
  have K' : Kp S S F₀ (mp f (Ops.cp 1 W)) (mp (mp f) U₀) θ := by
    refine ⟨fun x hx => θF x ((hF x).2 (.inl hx)), fun x hx => θE x (FG' x (.inr hx)), fun x y hx hy q => θlt (FG' x hx) (FG' y (.inr hy)) q, fun x s hx hs hs' q => ?_, fun x y hx hy q => ?_⟩
    · have hs' := fun i hi => FG' _ (hs' i hi)
      obtain ⟨xE', p, ll⟩ := hW.s1 _ _ q
      rcases FG' x (.inr hx) with hx | hx
      · rw [θF x hx]
        by_cases all : ∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F
        · rw [mp_id dθ fun i hi => θF _ (all i hi)]; exact q
        · push Not at all
          obtain ⟨i, hi, ni⟩ := all
          obtain ⟨z₀, z1, z2, -⟩ := sg_pl (Ops.gt s i)
          have z0l : below z₀ (Ops.ln s) := by
            rcases num_tri z₀ i with q | q | q
            · exact lt_tr _ _ _ q hi
            · exact q ▸ hi
            · exact absurd q (z1 _)
          have le : LE S.lt (Ops.sg h) s := by
            refine LE_sg z1 z0l ?_
            have u := Gh _ ((hs' i hi).resolve_left ni)
            rcases hd_max p ⟨z₀, z1, z0l, rfl⟩ hi with e | e
            · rw [← e]; exact u
            · exact .inr (u.elim (fun u => u ▸ e) fun u => LS.tr _ _ _ u e)
          have xh := hW.cutR LS q (Fl x hx) le
          refine hW.btw _ _ _ xh ⟨fun j hj => ?_, fun i j hj hij => ?_⟩ ?_ (.inr (LL_hd fun j hj => ?_))
          · rw [mp_ln dθ] at hj; rw [mp_gt dθ _ hj]; exact θE _ (hs' j hj)
          · rw [mp_ln dθ] at hj; rw [mp_gt dθ _ hj, mp_gt dθ _ (lt_tr _ _ _ hij hj)]
            exact (p.2 i j hj hij).imp (congrArg θ) (θlt (hs' j hj) (hs' i (lt_tr _ _ _ hij hj)))
          · have := mp_LL (r' := S.lt) dθ (fun i hi hi' q => θlt (by rw [gt_sg _ _ hi]; exact .inl hx) (hs' i hi') q) ll
            rwa [mp_sg dθ, θF x hx] at this
          · rw [mp_ln dθ] at hj; rw [mp_gt dθ _ hj]; exact θh _ (hs' j hj)
      · refine K.r1 _ _ hx (hs.imp_right fun ⟨g', hg', e⟩ => ⟨g', ?_, e⟩) hs' q
        refine (FG' g' (.inr hg')).resolve_left fun p => LS.irr _ (lt_le' LS (LS.tr _ _ _ (LL_sg.1 (e ▸ ll)) (Fl g' p)) (Gh x hx))
    · have hx := FG' x hx
      have lt := (hW.s2 _ _ q).2.2
      rcases FG' y (.inr hy) with hy | hy
      · rw [θF x (low hx hy lt), θF y hy]; exact q
      · exact K.r2 _ _ hx hy q
  have r' := full_copy hT r df dθ (fun x => (hF₀ x).2) (fun x hx => mem_im df _ _ hx) (fun x u q => (im_iff (dt_mp df) _ _).2 ⟨u, (hU₀ u).2 ⟨x, q⟩, rfl⟩) K'
  have ge : ∀ x, nw W x → le' S a (θ (f x)) := fun x hx => by
    rcases FG x hx with p | p
    · rw [θF _ p]; exact (hb x hx).1
    · rw [θ1 _ p]; exact .inr ((gb _ (k.wm LS p)).2 a ((hB a).2 (.inr rfl)))
  obtain ⟨f', c, mk'⟩ := h1 W _ hT hP (dt_comp dθ df) r' (fun x hx => ⟨ge x hx, θh _ (FG x hx)⟩) H hH
  refine ⟨f', c, fun x hx q => mk' x hx ?_⟩
  show S.R1 (θ (f x)) (Ops.sg h)
  rcases FG x hx with p | p
  · rw [θF _ p]; exact hW.cutR LS q (Fl _ p) (.inr (LL_sg.2 hbl))
  · rw [θ1 _ p]
    have := mk _ (k.wm LS p)
    rw [k.wg LS p] at this; exact this q

#print axioms TkD.leg
#print axioms ref2_tr
end QiOutside

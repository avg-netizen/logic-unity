import CofM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**A new good point on top of a model, in a model of ACA₀** (compare `Kl`, `Star`, `top_mod`). "All models" are the structures given by arithmetical formulas with sets of M. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S N' : Sr (Num M)} {f g : Num M → Num M} {V₀ W F G U A X d w x y l t n m a b c u v H H₀ : Num M}

/-! ### 1. Parts of models -/

section part
variable (h : SubM N S) (hS : ModM S) (hN : GdM N)
include h hS hN

/-- **An initial part of a model is a model.** -/
theorem SubM.model (dN : DnS N) : ModM N := by
  have gS := hS.gd
  have E : ∀ {x y}, N.E y → S.lt x y → N.E x := fun hy k => (hN.lin.s _ _ ((h.lt _ _ hy).1 k)).1
  refine ⟨dN, hN, fun c x hc k => ?_, fun P dP ⟨x, hx, px⟩ => ?_, fun b => ?_, ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · have cE := hN.gE _ hc
    refine (h.r2 _ _ cE).1 (hS.g3 c x ((h.g _ cE).2 hc) fun H hH => ?_)
    obtain ⟨y, k1, k2, k3⟩ := k H fun z hz => (h.lt _ _ cE).1 (hH z hz)
    have yE := (hN.lin.s _ _ k2).1
    exact ⟨y, (h.r2 _ _ yE).2 k1, (h.lt _ _ cE).2 k2, fun z hz => (h.lt _ _ yE).2 (k3 z hz)⟩
  · obtain ⟨y, y1, ⟨y2, y3⟩, y4⟩ := hS.wf (fun x => N.E x ∧ P x) (.and dN.E dP) ⟨x, h.sub _ hx, hx, px⟩
    exact ⟨y, y2, y3, fun z hz pz q => y4 z (h.sub _ hz) ⟨hz, pz⟩ ((h.lt _ _ y2).2 q)⟩
  · obtain ⟨x, h1, h2⟩ := hS.fre b
    exact ⟨x, h1, fun q => h2 (h.sub _ q)⟩
  · obtain ⟨a, b, e, C₀⟩ := hS.cert
    refine ⟨a, b, e, C₀.da, C₀.db, C₀.de, fun v hv => ?_⟩
    have vE := hN.gE _ hv
    have C := C₀.k v ((h.g _ vE).2 hv)
    generalize (fun l => a (Ops.pr v l)) = α at C ⊢
    have αE : ∀ l, N.E (α l) := fun l => E vE (C.lt l)
    have e : ∀ l, rs N (α l) = rs S (α l) := fun l => rs_part h gS hN (αE l)
    refine ⟨C.dt, fun l => (h.lt _ _ vE).1 (C.lt l), fun l l' q => (C.mo l l' q).imp_right (h.lt _ _ (αE l')).1, fun x q => ?_, fun l => ?_, fun l V₀ hd hn st => ?_⟩
    · obtain ⟨l, hl⟩ := C.cof x ((h.lt _ _ vE).2 q)
      exact ⟨l, (h.lt _ _ (αE l)).1 hl⟩
    · refine rs_sub hN.laws hN.lin fun x l' hx hg k i hi => ?_
      obtain ⟨xE, p, -⟩ := hN.laws.s1 _ _ k
      have hx' := (h.lt _ _ (αE l)).2 hx
      have := (C.sub l).out x l' ⟨h.sub _ xE, hx'⟩ (fun q => hg ((h.g _ xE).1 q.1)) (h.upR1 hN.laws k)
      exact (h.lt _ _ (αE l)).1 (this.1 i hi).2
    · obtain ⟨l', hl', q⟩ := C.ex l V₀ (fun q => hd ((h.lt _ _ vE).1 q)) (fun x hx q => hn x hx ((h.lt _ _ vE).1 q)) (by rw [← e l]; exact st)
      refine ⟨l', hl', q.imp ?_ fun q => by rw [e l']; exact q⟩
      rintro ⟨g, dg, rg, hg⟩
      refine ⟨g, dg, by rw [e]; exact rg, fun x hx y hy => ?_⟩
      have gE := (rg.E x hx).2
      exact (h.lt _ _ (E (αE _) gE)).1 (hg x hx y ((h.lt _ _ (αE l)).2 hy))
  · obtain ⟨aE, bE, -⟩ := hN.laws.s1 _ _ hab
    intro W f hT hP df r hfb ht
    have hP' : ∀ x, Pm W x → S.lt x a := fun x hx => (h.lt _ _ aE).2 (hP x hx)
    have LN : ∀ {l}, Pat.LL N.lt l b → Pat.LL S.lt l b := fun k => (h.LL bE.1).2 k
    exact (cof_part h gS hN hT aE hP').1 (hS.r1 _ _ (h.upR1 hN.laws hab) W f hT hP' df (h.rl' hN.laws hT r) (fun x hx => ⟨(hfb x hx).1.imp_right (h.upL hN.lin), LN (hfb x hx).2⟩) fun x t k => LN (ht x t k))
  · obtain ⟨aE, bE, lt⟩ := hN.laws.s2 _ _ hab
    obtain ⟨q1, q2⟩ := hS.r2 _ _ (h.upR2 hN.laws hab)
    refine ⟨fun W f hT hP df r hfb H hH => ?_, fun W hT hP hco => ?_⟩
    · have hP' : ∀ x, Pm W x → S.lt x a := fun x hx => (h.lt _ _ aE).2 (hP x hx)
      obtain ⟨f', ⟨df', r', q⟩, mk⟩ := q1 W f hT hP' df (h.rl' hN.laws hT r) (fun x hx => ⟨(hfb x hx).1.imp_right (h.upL hN.lin), h.upL hN.lin (hfb x hx).2⟩) H fun x hx => (h.lt _ _ aE).2 (hH x hx)
      have fN : ∀ x, nw W x → N.E (f' x) := fun x hx => E aE (q x hx).1
      exact ⟨f', ⟨df', h.rl gS.laws hT df' r' fN fun x hx => (hN.lin.s _ _ (hP x hx)).1, fun x hx => ⟨(h.lt _ _ aE).1 (q x hx).1, fun y hy => (h.lt _ _ (fN x hx)).1 ((q x hx).2 y hy)⟩⟩, fun x hx k =>
        (h.r1 _ _ (fN x hx) (PT_sg aE)).1 (mk x hx (h.upR1 hN.laws k))⟩
    · have hP' : ∀ x, Pm W x → S.lt x a := fun x hx => (h.lt _ _ aE).2 (hP x hx)
      exact (cof_part h gS hN hT bE fun x hx => gS.lin.tr _ _ _ (hP' x hx) (h.upL hN.lin lt)).1 (q2 W hT hP' ((cof_part h gS hN hT aE hP').2 hco))
end part

theorem ModM.rs (hS : ModM S) (h : SubM (rs S v) S) : ModM (rs S v) := h.model hS (rs_gd hS.gd v) (hS.dN.rs v)

/-- Parts of the same structure. -/
theorem SubM.of_le (h : SubM N S) (h' : SubM K S) (hS : Lw S) (hK : Lw K) (e : ∀ x, N.E x → K.E x) : SubM N K := by
  have pt : ∀ {l}, Pat.PT N l → Pat.PT K l := fun hl => h'.pt (h.PT hl) fun i hi => e _ (hl.1 i hi)
  exact ⟨e, fun x y hy => (h'.lt _ _ (e y hy)).symm.trans (h.lt _ _ hy), fun x l hx hl => (h'.r1 _ _ (e x hx) (pt hl)).symm.trans (h.r1 _ _ hx hl), fun x y hy => (h'.r2 _ _ (e y hy)).symm.trans (h.r2 _ _ hy),
    fun x hx => (h'.g _ (e x hx)).symm.trans (h.g _ hx), fun x l hx hg k => h.out _ _ hx hg (h'.upR1 hK k)⟩

/-- If N consists of the points of S below v, it is the part below v. -/
theorem rs_eq (h : SubM N S) (hS : GdM S) (hN : GdM N) (e : ∀ x, N.E x ↔ S.E x ∧ S.lt x v) : rs S v = N := by
  refine sr_ext (fun x => (e x).symm) (fun x y => ?_) (fun x l => ?_) (fun x y => ?_) fun x => ?_
  · exact ⟨fun k => (h.lt _ _ ((e y).2 ⟨(hS.lin.s _ _ k.1).2, k.2⟩)).1 k.1, fun k => ⟨h.upL hN.lin k, ((e y).1 (hN.lin.s _ _ k).2).2⟩⟩
  · constructor
    · rintro ⟨k1, k2, k3⟩
      obtain ⟨a, b, -⟩ := hS.laws.s1 _ _ k1
      exact (h.r1 _ _ ((e x).2 ⟨a, k2⟩) (h.pt b fun i hi => (e _).2 ⟨b.1 i hi, k3 i hi⟩)).1 k1
    · intro k
      obtain ⟨a, b, -⟩ := hN.laws.s1 _ _ k
      exact ⟨h.upR1 hN.laws k, ((e x).1 a).2, fun i hi => ((e _).1 (b.1 i hi)).2⟩
  · exact ⟨fun k => (h.r2 _ _ ((e y).2 ⟨(hS.laws.s2 _ _ k.1).2.1, k.2⟩)).1 k.1, fun k => ⟨h.upR2 hN.laws k, ((e y).1 (hN.laws.s2 _ _ k).2.1).2⟩⟩
  · exact ⟨fun k => (h.g _ ((e x).2 ⟨hS.gE _ k.1, k.2⟩)).1 k.1, fun k => ⟨(h.g _ (hN.gE _ k)).2 k, ((e x).1 (hN.gE _ k)).2⟩⟩

/-! ### 2. The class of extensions, and what a new top has for it -/

/-- Models that extend B, in which each h in X has relation 2 to each later good point (compare `Kl`). -/
structure KlM (B : Sr (Num M)) (X : Num M) (N : Sr (Num M)) : Prop where
  mod : ModM N
  sub : SubM B N
  rel : ∀ h, Ops.mem h X → ∀ g, N.G g → N.lt h g → N.R2 h g

/-- Compare `Star`. -/
structure StarM (B : Sr (Num M)) (X : Num M) (N : Sr (Num M)) : Prop where
  dn : ∀ N', KlM B X N' → SubM N N' → ∀ W f, Tw W → (∀ x, Pm W x → N.E x) → Dt₁ f → Rl N' W f → (∀ x, nw W x → ¬ N.E (f x)) → ∀ H, (∀ h, Ops.mem h H → N.E h) →
    ∃ f', Dt₁ f' ∧ Rl N W f' ∧ ∀ x, nw W x → (∀ h, Ops.mem h H → N.lt h (f' x)) ∧ (N'.G (f x) → N.G (f' x))
  up : ∀ d w F V₀, (∀ x, Ops.mem x F → N.E x) → (∀ H, (∀ h, Ops.mem h H → N.E h) → ∃ G U, TkD N d G w F U V₀ ∧ ∀ g, Ops.mem g G → ∀ h, Ops.mem h H → N.lt h g) →
    ∀ N', KlM B X N' → SubM N N' → ¬ N'.E (Ops.cp 0 V₀) → (∀ x, nw V₀ x → ¬ N'.E x) → LegM N' V₀

/-- A certificate for the whole of N (compare `Crt`). -/
structure Crw (J : Num M → Num M → Sr (Num M) → Prop) (N : Sr (Num M)) (α : Num M → Num M) : Prop where
  dt : Dt₁ α
  E : ∀ l, N.E (α l)
  mo : ∀ l l', below l l' → α l = α l' ∨ N.lt (α l) (α l')
  cof : ∀ x, N.E x → ∃ l, N.lt x (α l)
  sub : ∀ l, SubM (rs N (α l)) N
  ex : ∀ l V₀, ¬ N.E (Ops.cp 0 V₀) → (∀ x, nw V₀ x → ¬ N.E x) → StaM (rs N (α l)) V₀ → ∃ l', Le l l' ∧
    ((∃ g, Dt₁ g ∧ Rl (rs N (α (succ l'))) V₀ g ∧ ∀ x, nw V₀ x → ∀ y, N.lt y (α l) → N.lt y (g x)) ∨ J l V₀ (rs N (α l')))

/-- relation 2 from x to the new top -/
def Tp (N : Sr (Num M)) (X x : Num M) : Prop := (N.E x ∧ ∀ z, N.E z → ∃ y, N.R2 x y ∧ N.lt z y) ∨ ∃ h, Ops.mem h X ∧ (x = h ∨ N.R2 x h)

/-- The conditions for a new top (compare `Pre`). -/
structure PreM (N : Sr (Num M)) (X d : Num M) : Prop where
  mod : ModM N
  nE : ¬ N.E d
  cert : ∃ a b e, Dt₁ a ∧ Dt₁ b ∧ Dn₁ e ∧ Crw (JW b e d) N fun l => a (Ops.pr d l)
  good : ∀ h, Ops.mem h X → N.G h
  rel : ∀ h, Ops.mem h X → ∀ g, N.G g → N.lt h g → N.R2 h g
  star : ∀ h, Ops.mem h X → ∃ B X' N', GdM N' ∧ (∀ x, N'.E x ↔ N.E x ∧ N.lt x h) ∧ KlM B X' N ∧ SubM B N' ∧ SubM N' N ∧ StarM B X' N'

section top
variable (hp : PreM N X d)
include hp

theorem PreM.tp : TopC N (Tp N X) d := by
  have hN := hp.mod.gd
  have hL := hN.laws
  refine ⟨hp.nE, ?_, ?_, ?_⟩
  · rintro x (⟨xE, k⟩ | ⟨h, hh, rfl | k⟩)
    · obtain ⟨a, b, e, -, -, -, C⟩ := hp.cert
      generalize (fun l => a (Ops.pr d l)) = α at C
      obtain ⟨l, hl⟩ := C.cof x xE
      obtain ⟨y, k1, k2⟩ := k _ (C.E l)
      by_contra hG
      have := (C.sub l).out x _ ⟨xE, hl⟩ (fun q => hG q.1) (hL.sub _ _ k1)
      obtain ⟨z, z1, z2, z3⟩ := hd_sg y
      have q := (this.1 z z2).2
      rw [z3] at q
      exact hN.lin.irr _ (hN.lin.tr _ _ _ q k2)
    · exact hp.good _ hh
    · exact hN.g2 _ _ (hp.good _ hh) (hL.sub _ _ k)
  · rintro x y h' (⟨yE, k⟩ | ⟨h, hh, rfl | k⟩)
    · refine .inl ⟨(hL.s2 _ _ h').1, fun z hz => ?_⟩
      obtain ⟨u, k1, k2⟩ := k z hz
      exact ⟨u, hL.tr2 _ _ _ h' k1, k2⟩
    · exact .inr ⟨_, hh, .inr h'⟩
    · exact .inr ⟨h, hh, .inr (hL.tr2 _ _ _ h' k)⟩
  · rintro x y k hy hxy
    have yE := hN.gE _ hy
    have mix : ∀ {z}, N.R2 x z → N.lt y z → N.R2 x y := fun {z} k1 k2 => hL.mix _ _ _ k1 (hN.g1 _ _ hy (PT_sg (hL.s2 _ _ k1).2.1) (LL_sg.2 k2)) hxy
    rcases k with ⟨-, k⟩ | ⟨h, hh, rfl | k⟩
    · obtain ⟨z, k1, k2⟩ := k y yE
      exact mix k1 k2
    · exact hp.rel _ hh y hy hxy
    · rcases hN.lin.tot y h yE (hN.gE _ (hp.good _ hh)) with q | q | q
      · exact q ▸ k
      · exact mix k q
      · exact hL.tr2 _ _ _ k (hp.rel _ hh y hy q)

theorem dn_tp : Dn₁ (Tp N X) := by
  have a4 := dn_mem (M := M)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hp.mod.dN
  show Dn₁ fun x => (N.E x ∧ ∀ z, N.E z → ∃ y, N.R2 x y ∧ N.lt z y) ∨ ∃ h, Ops.mem h X ∧ (x = h ∨ N.R2 x h); dn

/-- N with the new top -/
theorem ntop_gd : GdM (topS N (Tp N X) d) := top_M hp.mod.gd hp.tp
theorem ntop_sub : SubM N (topS N (Tp N X) d) := by
  have hN := hp.mod.gd
  have nd : ∀ {x}, N.E x → ¬ x = d := fun hx e => hp.nE (e ▸ hx)
  exact ⟨fun x hx => .inl hx, fun x y hy => top_lt hN hp.tp hy, fun x l hx hl => top_R1 hN hp.tp hl, fun x y hy => top_R2 hN hp.tp hy, fun x hx => ⟨fun k => k.resolve_right (nd hx), .inl⟩,
    fun x l hx hg k => k.elim (fun k => (hN.laws.s1 _ _ k).2.1) fun k => absurd (k.1.resolve_right (nd hx)) hg⟩
theorem ntop_fre : Fre (topS N (Tp N X) d) := fun b => by
  obtain ⟨c, c1, c2⟩ := mx_ex b d
  obtain ⟨x, x1, x2⟩ := hp.mod.fre c
  exact ⟨x, lt_tr _ _ _ c1 x1, fun g => g.elim x2 fun e => num_irr _ (lt_tr _ _ _ (e ▸ x1) c2)⟩

/-- **Relation 2 reflects from the points of X to the new top**, by `StarM`. -/
theorem ntop_star {h : Num M} (hh : Ops.mem h X) : Ref2 (topS N (Tp N X) d) h d ∧ Up (topS N (Tp N X) d) h d := by
  have hN := hp.mod.gd
  have hs := ntop_sub hp
  have hR := ntop_gd hp
  have LR := hR.lin
  have hhG := hp.good h hh
  have hhE := hN.gE _ hhG
  obtain ⟨B, X', N', gN', E', hK, sB, sN, hst⟩ := hp.star h hh
  have sR := sN.trans hs
  have low : ∀ x, (topS N (Tp N X) d).lt x h → N'.E x := fun x k => (E' x).2 (by have k := (hs.lt _ _ hhE).1 k; exact ⟨(hN.lin.s _ _ k).1, k⟩)
  have low' : ∀ x, N'.E x → (topS N (Tp N X) d).lt x h := fun x k => (hs.lt _ _ hhE).2 ((E' x).1 k).2
  have ld : ∀ x, (topS N (Tp N X) d).lt x d → N.E x := fun x k => k.elim (fun k => absurd (hN.lin.s _ _ k).2 hp.nE) And.left
  have dl : ∀ x, N.E x → (topS N (Tp N X) d).lt x d := fun x k => .inr ⟨k, rfl⟩
  constructor
  · intro W f hT hP df r hb H hH
    have fN : ∀ x, nw W x → N.E (f x) := fun x hx => ld _ (hb x hx).2
    obtain ⟨f', df', r', q⟩ := hst.dn N hK sN W f hT (fun x hx => low x (hP x hx)) df (hs.rl hR.laws hT df r fN fun x hx => sN.sub _ (low x (hP x hx)))
      (fun x hx k => LR.irr _ (lt_le' LR (low' _ k) (hb x hx).1)) H fun y hy => low y (hH y hy)
    refine ⟨f', ⟨df', sR.rl' gN'.laws hT r', fun x hx => ⟨low' _ (r'.E x hx), fun y hy => (sR.lt _ _ (r'.E x hx)).2 ((q x hx).1 y hy)⟩⟩, fun x hx k => ?_⟩
    have g1 : N.G (f x) := (hR.g2 _ _ (.inr rfl) k).resolve_right fun e => hp.nE (e ▸ fN x hx)
    exact hR.g1 _ _ ((sR.g _ (r'.E x hx)).2 ((q x hx).2 g1)) (PT_sg (hs.sub _ hhE)) (LL_sg.2 (low' _ (r'.E x hx)))
  · intro W hT hP hco H hH
    have dR : DnS (topS N (Tp N X) d) := hp.mod.dN.top (dn_tp hp) d
    obtain ⟨d₀, w, F, V₀, Fh, cp, back⟩ := cof_tk dR hR (ntop_fre hp) hT hP hco
    have FN' : ∀ x, Ops.mem x F → N'.E x := fun x hx => low x (Fh x hx)
    have leg := hst.up d₀ w F V₀ FN' fun H hH => by
      obtain ⟨G, U, t, q⟩ := cp H fun x hx => low' x (hH x hx)
      have GN : ∀ g, Ops.mem g G → N'.E g := fun g hg => low g (q g hg).1
      exact ⟨G, U, t.part sR hR.laws gN'.laws GN FN', fun g hg y hy => (sR.lt _ _ (GN g hg)).1 ((q g hg).2 y hy)⟩
    obtain ⟨a, b, e, -, -, de, C⟩ := hp.cert
    generalize (fun l => a (Ops.pr d l)) = α at C
    obtain ⟨L₁, hL₁⟩ := uni_ex F H
    obtain ⟨L, hL⟩ := mem_ex.2 L₁ h
    have LN : ∀ x, Ops.mem x L → N.E x := fun x hx => ((hL x).1 hx).elim (fun hx => ((hL₁ x).1 hx).elim (fun hx => sN.sub _ (FN' x hx)) fun hx => ld _ (hH x hx)) fun e => e ▸ hhE
    obtain ⟨l, hl⟩ : ∃ l, ∀ x, Ops.mem x L → N.lt x (α l) := by
      have a := C.dt; have a2 := dt_gt (M := M); have s2 := hp.mod.dN.lt
      obtain ⟨e, e1, e2⟩ := choose_ex (R := fun i n => N.lt (Ops.gt L i) (α n)) (by dn) (Ops.ln L) fun i hi => C.cof _ (LN _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩))
      have e1 : Ops.ln e = Ops.ln L := e1
      obtain ⟨b, hb⟩ := bd_l e
      refine ⟨b, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx
      exact (C.mo _ _ (lt_tr _ _ _ (lt_sg _) (hb i (by rw [e1]; exact hi)))).elim (fun q => q ▸ e2 i hi) fun q => hN.lin.tr _ _ _ (e2 i hi) q
    have mo : ∀ {i j x}, Le i j → N.lt x (α i) → N.lt x (α j) := fun h k => h.elim (fun e => e ▸ k) fun h => (C.mo _ _ h).elim (fun q => q ▸ k) fun q => hN.lin.tr _ _ _ k q
    have hα : N.lt h (α l) := hl h ((hL h).2 (.inr rfl))
    obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
    obtain ⟨G₀, U₀, t, -⟩ := cp o fun x hx => absurd hx (ho x)
    -- V₀ is legal over each later part
    have lg : ∀ l', Le l l' → LegM (rs N (α l')) V₀ := fun l' hl' => by
      have gK := rs_gd hN (α l')
      have e : ∀ x, N'.E x → (rs N (α l')).E x := fun x hx => ⟨sN.sub _ hx, hN.lin.tr _ _ _ ((E' x).1 hx).2 (mo hl' hα)⟩
      have s1 := sN.of_le (C.sub l') hN.laws gK.laws e
      exact leg _ ⟨hp.mod.rs (C.sub l'), sB.trans s1, fun x hx g hg k => ⟨hK.rel x hx g hg.1 k.1, hg.2⟩⟩ s1 (fun q => t.hd (by rw [← t.tk.c0]; exact .inl q.1)) fun x hx q => t.nV hx (.inl q.1)
    obtain ⟨l', hl', ⟨g, dg, rg, ga⟩ | il⟩ := C.ex l V₀ (fun q => t.hd (by rw [← t.tk.c0]; exact .inl q)) (fun x hx q => t.nV hx (.inl q)) (lg l (.inl rfl)).1
    · have rR := ((C.sub (succ l')).trans hs).rl' (rs_gd hN _).laws (t.tw LR) rg
      have gN : ∀ y, nw V₀ y → N.E (g y) := fun y hy => (rg.E y hy).1
      obtain ⟨f, df, rf, e⟩ := back _ g dg rR fun x y hx hy => (hs.lt _ _ (gN y hy)).2 (ga y hy x (hl x ((hL x).2 (.inl ((hL₁ x).2 (.inl hx))))))
      refine ⟨f, df, rf, fun x hx => ?_⟩
      obtain ⟨y, hy, e⟩ := e x hx
      rw [e]
      exact ⟨dl _ (gN y hy), fun z hz => (hs.lt _ _ (gN y hy)).2 (ga y hy z (hl z ((hL z).2 (.inl ((hL₁ z).2 (.inr hz))))))⟩
    · exact absurd (lg l' hl') (JW.not de il)

/-- **N with the new top is a model.** -/
theorem ntop_mod : ModM (topS N (Tp N X) d) := by
  have hN := hp.mod.gd
  have hs := ntop_sub hp
  have hR := ntop_gd hp
  have dR : DnS (topS N (Tp N X) d) := hp.mod.dN.top (dn_tp hp) d
  have ld : ∀ x, (topS N (Tp N X) d).lt x d → N.E x := fun x k => k.elim (fun k => absurd (hN.lin.s _ _ k).2 hp.nE) And.left
  have dl : ∀ x, N.E x → (topS N (Tp N X) d).lt x d := fun x k => .inr ⟨k, rfl⟩
  obtain ⟨a₀, b₀, e₀, da₀, db₀, de₀, C⟩ := hp.cert
  obtain ⟨α, hα⟩ : ∃ α, α = fun l => a₀ (Ops.pr d l) := ⟨_, rfl⟩
  rw [← hα] at C
  have wf : WfM (topS N (Tp N X) d) := fun P dP ⟨x, hx, px⟩ => by
    by_cases q : ∃ x, N.E x ∧ P x
    · obtain ⟨y, y1, y2, y3⟩ := hp.mod.wf P dP q
      refine ⟨y, .inl y1, y2, fun z hz pz k => ?_⟩
      have k := (hs.lt _ _ y1).1 k
      exact y3 z (hN.lin.s _ _ k).1 pz k
    · exact ⟨x, hx, px, fun z hz pz k => q ⟨z, hx.elim (fun hx => (hN.lin.s _ _ ((hs.lt _ _ hx).1 k)).1) fun e => ld z (e ▸ k), pz⟩⟩
  have g3 : G3 (topS N (Tp N X) d) := fun c x hc k => by
    rcases hc with hc | rfl
    · have cE := hN.gE _ hc
      refine (hs.r2 _ _ cE).2 (hp.mod.g3 c x hc fun H hH => ?_)
      obtain ⟨y, k1, k2, k3⟩ := k H fun z hz => (hs.lt _ _ cE).2 (hH z hz)
      have k2 := (hs.lt _ _ cE).1 k2
      have yE := (hN.lin.s _ _ k2).1
      exact ⟨y, (hs.r2 _ _ yE).1 k1, k2, fun z hz => (hs.lt _ _ yE).1 (k3 z hz)⟩
    · have key : ∀ z, N.E z → ∃ y, N.R2 x y ∧ N.lt z y := fun z hz => by
        obtain ⟨y, k1, k2, k3⟩ := k (Ops.sg z) fun u hu => by rw [mem_sg.1 hu]; exact dl z hz
        have yE := ld y k2
        exact ⟨y, (hs.r2 _ _ yE).1 k1, (hs.lt _ _ yE).1 (k3 z (mem_sg.2 rfl))⟩
      obtain ⟨y, k1, -⟩ := key _ (C.E (zero M))
      exact .inr ⟨rfl, .inl ⟨(hN.laws.s2 _ _ k1).1, key⟩⟩
  have e : ∀ l, rs N (α l) = rs (topS N (Tp N X) d) (α l) := fun l => rs_part hs hR hN (C.E l)
  -- the certificate of d
  have certd : CrtJ (JW b₀ e₀ d) (topS N (Tp N X) d) d α := by
    refine ⟨C.dt, fun l => dl _ (C.E l), fun l l' q => (C.mo l l' q).imp_right (hs.lt _ _ (C.E l')).2, fun x q => ?_, fun l => e l ▸ (C.sub l).trans hs, fun l V₀ hd hn st => ?_⟩
    · obtain ⟨l, hl⟩ := C.cof x (ld x q)
      exact ⟨l, (hs.lt _ _ (C.E l)).2 hl⟩
    · obtain ⟨l', hl', q⟩ := C.ex l V₀ (fun q => hd (dl _ q)) (fun x hx q => hn x hx (dl _ q)) (by rw [e l]; exact st)
      refine ⟨l', hl', q.imp ?_ fun q => by rw [← e l']; exact q⟩
      rintro ⟨g, dg, rg, hg⟩
      refine ⟨g, dg, by rw [← e]; exact rg, fun x hx y hy => ?_⟩
      exact (hs.lt _ _ (rg.E x hx).1).2 (hg x hx y ((hs.lt _ _ (C.E l)).1 hy))
  have cert : ∃ a b e, CtW (topS N (Tp N X) d) a b e := by
    obtain ⟨a₁, b₁, e₁, C₁⟩ := hp.mod.cert
    obtain ⟨π, σ, dπ, -, hπ⟩ := prj (M := M)
    have d3 : Dt₁ fun q => π (π (π q)) := show Dt (Cx.nil M).more fun d => π (π (π d.2)) from .fn₁ dπ (.fn₁ dπ (.fn₁ dπ (.last _)))
    have e3 : ∀ v l V₀ i, π (π (π (Ops.pr (Ops.pr (Ops.pr v l) V₀) i))) = v := fun v l V₀ i => by simp only [(hπ _ _).1]
    have q1 : Dn₁ fun q => π q = d := .eq (.fn₁ dπ (.last _)) (.const _ _)
    have q3 : Dn₁ fun q => π (π (π q)) = d := .eq d3 (.const _ _)
    obtain ⟨a, da, a1, a2⟩ := dt_ite q1 da₀ C₁.da
    obtain ⟨b, db, b1, b2⟩ := dt_ite q3 db₀ C₁.db
    refine ⟨a, b, fun q => (π (π (π q)) = d ∧ e₀ q) ∨ (¬ π (π (π q)) = d ∧ e₁ q), da, db, .or (.and q3 de₀) (.and q3.not C₁.de), fun v hv => ?_⟩
    rcases hv with hv | rfl
    · have vE := hN.gE _ hv
      have ne : ¬ v = d := fun k => hp.nE (k ▸ vE)
      have k := cert_part hs hR hN vE (C₁.k v hv)
      have x1 : (fun l => a (Ops.pr v l)) = fun l => a₁ (Ops.pr v l) := funext fun l => a2 _ (by rw [(hπ _ _).1]; exact ne)
      have x2 : ∀ l V₀ i, b (Ops.pr (Ops.pr (Ops.pr v l) V₀) i) = b₁ (Ops.pr (Ops.pr (Ops.pr v l) V₀) i) := fun l V₀ i => b2 _ (by rw [e3]; exact ne)
      rw [x1]
      refine k.mono fun l V₀ K q => ?_
      simp only [JW, x2, e3, ne, false_and, not_false_eq_true, true_and, false_or]; exact q
    · have x1 : (fun l => a (Ops.pr v l)) = fun l => a₀ (Ops.pr v l) := funext fun l => a1 _ (hπ _ _).1
      have x2 : ∀ l V₀ i, b (Ops.pr (Ops.pr (Ops.pr v l) V₀) i) = b₀ (Ops.pr (Ops.pr (Ops.pr v l) V₀) i) := fun l V₀ i => b1 _ (e3 _ _ _ _)
      rw [x1]
      refine (hα ▸ certd).mono fun l V₀ K q => ?_
      simp only [JW, x2, e3, true_and, not_true_eq_false, false_and, or_false]; exact q
  have r1 : ∀ a b, ¬ (topS N (Tp N X) d).G a → (topS N (Tp N X) d).R1 a b → Ref1 (topS N (Tp N X) d) a b := fun a b hg k => by
    rcases k with k | k
    · obtain ⟨aE, bE, -⟩ := hN.laws.s1 _ _ k
      exact ref1_part hs hR hN aE bE (hp.mod.r1 _ _ k)
    · exact absurd k.1 hg
  have old : ∀ {a b}, N.R2 a b → Ref2 (topS N (Tp N X) d) a b ∧ Up (topS N (Tp N X) d) a b := fun {a b} k => by
    obtain ⟨aE, bE, lt⟩ := hN.laws.s2 _ _ k
    obtain ⟨q1, q2⟩ := hp.mod.r2 _ _ k
    exact ⟨ref2_part hs hR hN aE bE q1, up_part hs hR hN aE bE (hs.upL hN.lin lt) q2⟩
  have r2 : ∀ a b, (topS N (Tp N X) d).R2 a b → Ref2 (topS N (Tp N X) d) a b ∧ Up (topS N (Tp N X) d) a b := by
    rintro a b (k | ⟨rfl, ⟨aE, k⟩ | ⟨h, hh, rfl | k⟩⟩)
    · exact old k
    · -- a has relation 2 cofinally in N
      have cof : ∀ L, (∀ x, Ops.mem x L → N.E x) → ∃ y, N.R2 a y ∧ ∀ x, Ops.mem x L → N.lt x y := fun L hL => by
        have a4 := dn_mem (M := M); have s2 := hp.mod.dN.lt
        by_cases ne : ∃ x, Ops.mem x L
        · obtain ⟨b, hb⟩ := bd_m L
          have key : ∀ n, ∃ z, N.E z ∧ ∀ x, Ops.mem x L → below x n → z = x ∨ N.lt x z := by
            have s1 := hp.mod.dN.E
            have a3 : Dn₂ (M := M) below := dn_below
            refine Dn₁.ind (R := fun n => ∃ z, N.E z ∧ ∀ x, Ops.mem x L → below x n → z = x ∨ N.lt x z) (by dn) ⟨a, aE, fun x _ q => absurd q (not_below_zero _)⟩ fun n ⟨z, z1, z2⟩ => ?_
            by_cases hn : Ops.mem n L
            · rcases hN.lin.tot n z (hL n hn) z1 with q | q | q
              · exact ⟨z, z1, fun x hx hl => (below_succ.1 hl).elim (z2 x hx) fun e => .inl (e ▸ q.symm)⟩
              · exact ⟨z, z1, fun x hx hl => (below_succ.1 hl).elim (z2 x hx) fun e => .inr (e ▸ q)⟩
              · exact ⟨n, hL n hn, fun x hx hl => (below_succ.1 hl).elim (fun p => .inr ((z2 x hx p).elim (fun e => e ▸ q) fun p => hN.lin.tr _ _ _ p q)) fun e => .inl e.symm⟩
            · exact ⟨z, z1, fun x hx hl => (below_succ.1 hl).elim (z2 x hx) fun e => absurd (e ▸ hx) hn⟩
          obtain ⟨z, z1, z2⟩ := key b
          obtain ⟨y, y1, y2⟩ := k z z1
          exact ⟨y, y1, fun x hx => (z2 x hx (hb x hx)).elim (fun e => e ▸ y2) fun q => hN.lin.tr _ _ _ q y2⟩
        · obtain ⟨y, y1, -⟩ := k a aE
          exact ⟨y, y1, fun x hx => absurd ⟨x, hx⟩ ne⟩
      constructor
      · intro W f hT hP df r hb H hH
        obtain ⟨y, y1, y2⟩ := cof (mp f (Ops.cp 1 W)) fun x hx => by obtain ⟨u, hu, rfl⟩ := (im_iff df _ _).1 hx; exact ld _ (hb u hu).2
        have yE := (hN.laws.s2 _ _ y1).2.1
        have fy : ∀ x, nw W x → (topS N (Tp N X) b).lt (f x) y := fun x hx => (hs.lt _ _ yE).2 (y2 _ (mem_im df _ _ hx))
        obtain ⟨f', c, mk⟩ := (old y1).1 W f hT hP df r (fun x hx => ⟨(hb x hx).1, fy x hx⟩) H hH
        exact ⟨f', c, fun x hx q => mk x hx (hR.laws.cutR hR.lin q (fy x hx) (.inr (LL_sg.2 (dl y yE))))⟩
      · intro W hT hP hco H hH
        obtain ⟨y, y1, y2⟩ := cof H fun x hx => ld x (hH x hx)
        have yE := (hN.laws.s2 _ _ y1).2.1
        obtain ⟨f, df, r, q⟩ := (old y1).2 W hT hP hco H fun x hx => (hs.lt _ _ yE).2 (y2 x hx)
        exact ⟨f, df, r, fun x hx => ⟨hR.lin.tr _ _ _ (q x hx).1 (dl y yE), (q x hx).2⟩⟩
    · exact ntop_star hp hh
    · obtain ⟨q1, q2⟩ := old k
      obtain ⟨p1, p2⟩ := ntop_star hp hh
      have ah := (hs.upR2 hN.laws k)
      have hb : (topS N (Tp N X) b).R2 h b := .inr ⟨rfl, .inr ⟨h, hh, .inl rfl⟩⟩
      exact ⟨ref2_trans_M dR hR.laws hR.lin ah hb q1 p1, fun W hT hP hco => p2 W hT (fun x hx => hR.lin.tr _ _ _ (hP x hx) (hR.laws.s2 _ _ ah).2.2) (q2 W hT hP hco)⟩
  exact ⟨dR, hR, g3, wf, ntop_fre hp, cert, good_ref dR hR wf (ntop_fre hp) (fun v hv => by obtain ⟨a, b, e, k⟩ := cert; exact k.cert hv) r1 r2, r2⟩
end top

#print axioms SubM.model
#print axioms ntop_mod
end QiOutside

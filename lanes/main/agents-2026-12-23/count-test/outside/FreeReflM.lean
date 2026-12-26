import UnionM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The free extension reflects**, first part: pairs of new points (compare `free_ref1`, `free_ref2`, `free_up`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f : Num M → Num M} {V₀ W Q F B d x y l τ n m j a b c k₀ μ : Num M}

theorem uni_ex (c c' : Num M) : ∃ d, ∀ x, Ops.mem x d ↔ Ops.mem x c ∨ Ops.mem x c' := by
  obtain ⟨b1, h1⟩ := bd_m c
  obtain ⟨b2, h2⟩ := bd_m c'
  obtain ⟨b, k1, k2⟩ := mx_ex b1 b2
  have a := dn_mem (M := M)
  obtain ⟨d, hd⟩ := fin_ex (R := fun x => Ops.mem x c ∨ Ops.mem x c') (by dn) b
  exact ⟨d, fun x => (hd x).trans (and_iff_right_of_imp fun h => h.elim (fun h => lt_tr _ _ _ (h1 _ h) k1) fun h => lt_tr _ _ _ (h2 _ h) k2)⟩
theorem sep_ex {R : Num M → Prop} (h : Dn₁ R) (c : Num M) : ∃ d, ∀ x, Ops.mem x d ↔ Ops.mem x c ∧ R x := by
  obtain ⟨b, hb⟩ := bd_m c
  obtain ⟨d, hd⟩ := fin_ex (R := fun x => Ops.mem x c ∧ R x) (.and (Dn.rel₂ dn_mem (.last _) (.const _ _)) h) b
  exact ⟨d, fun x => (hd x).trans (and_iff_right_of_imp fun h => hb _ h.1)⟩
theorem mem_sg : Ops.mem x (Ops.sg y) ↔ x = y := by
  constructor
  · intro h; obtain ⟨i, h1, h2⟩ := (mem_pl _ _).1 h; rw [gt_sg _ _ h1] at h2; exact h2.symm
  · rintro rfl; obtain ⟨z, -, h2, -⟩ := sg_pl x; exact (mem_pl _ _).2 ⟨z, h2, gt_sg _ _ h2⟩

/-- A copy of the full template of the image, given by a successful step. -/
theorem Run.use (h : Run N V₀ V) (hT : Tw W) (hf : Dt₁ f) (r : Rl (frS N V) W f) (hF : ∀ x, Pm W x → Ops.mem x F) (hFE : ∀ x, Ops.mem x F → (frS N V).E x)
    (hB : ∀ x, Ops.mem x B → (frS N V).E x) (hd : (frS N V).E d)
    (mv : ∀ n, Le k₀ n → (∀ x, Ops.mem x B → (stS N (V n)).E x) → (∀ x, Ops.mem x F → (stS N (V n)).E x) → (stS N (V n)).E d → (∀ x, nw W x → (stS N (V n)).E (f x)) →
      ∀ t, (∀ x, Ops.mem x (Ops.cp 1 t) ↔ ∃ y, nw W y ∧ f y = x) → (∀ i j, below i j → below j (Ops.ln (Ops.cp 1 t)) → (stS N (V n)).lt (Ops.gt (Ops.cp 1 t) i) (Ops.gt (Ops.cp 1 t) j)) →
        (∀ s, Ops.mem s (Ops.cp 3 t) ↔ ∃ u, (∃ x, p1 W x u) ∧ mp f u = s) → Ops.cp 0 t = d → Ops.cp 2 t = F → Ops.cp 4 t = μ → Mv N (fun j => stS N (V j)) n t) :
    ∃ f', Dt₁ f' ∧ Rl (frS N V) W f' ∧ ∀ x, nw W x → (frS N V).lt (f' x) d ∧ (∀ y, Ops.mem y B → (frS N V).lt y d → (frS N V).lt y (f' x)) ∧
      (Ops.mem (f x) μ → (frS N V).R1 (f' x) (Ops.sg d)) ∧ ¬ N.E (f' x) := by
  have hI := h.invF
  have im := fun x => im_iff hf (Ops.cp 1 W) x
  obtain ⟨G, g1, g2⟩ := srt h.dnF hI.lin (mp f (Ops.cp 1 W)) fun x hx => by obtain ⟨y, h1, rfl⟩ := (im x).1 hx; exact r.E _ h1
  have hG : ∀ x, Ops.mem x G ↔ ∃ y, nw W y ∧ f y = x := fun x => (g1 x).trans (im x)
  obtain ⟨U₀, hU₀⟩ := tg_ex W
  have hU : ∀ s, Ops.mem s (mp (mp f) U₀) ↔ ∃ u, (∃ x, p1 W x u) ∧ mp f u = s := fun s => (im_iff (dt_mp hf) _ _).trans (exists_congr fun t => and_congr_left fun _ => hU₀ t)
  obtain ⟨t, t0, t1, t2, t3, t4, -⟩ := mk6 d G F (mp (mp f) U₀) μ μ
  -- a stage with all points
  obtain ⟨k1, h1⟩ := h.fin' B hB
  obtain ⟨k2, h2⟩ := h.fin' F hFE
  obtain ⟨k3, h3⟩ := h.fin' G fun x hx => by obtain ⟨y, h1, rfl⟩ := (hG x).1 hx; exact r.E _ h1
  obtain ⟨k4, h4⟩ := hd
  obtain ⟨p, p1', p2', p3', p4'⟩ := bd4 k1 k2 k3 k4
  obtain ⟨p', q1, q2⟩ := mx_ex p k₀
  obtain ⟨n, n1, c0, c1, c2, c3, c4⟩ := h.fair t p'
  obtain ⟨t', n2⟩ : ∃ t', h.e n = t' := ⟨_, rfl⟩
  replace t0 := c0.trans t0; replace t1 := c1.trans t1; replace t2 := c2.trans t2; replace t3 := c3.trans t3; replace t4 := c4.trans t4
  rw [n2] at t0 t1 t2 t3 t4
  have le : ∀ {k}, below k p → Le k n := fun g => .inr (lt_tr _ _ _ (lt_tr _ _ _ g q1) n1)
  have B' := h1 n (le p1'); have F' := h2 n (le p2'); have G' := h3 n (le p3'); have d' := h.mE (le p4') h4
  have gE : ∀ x, nw W x → (stS N (V n)).E (f x) := fun x hx => G' _ ((hG _).2 ⟨x, hx, rfl⟩)
  have hm := mv n (.inr (lt_tr _ _ _ q2 n1)) B' F' d' gE t' (by rw [t1]; exact hG) (by
    rw [t1]; exact fun i j hij hj => (h.fL (G' _ ((mem_pl _ _).2 ⟨i, lt_tr _ _ _ hij hj, rfl⟩)) (G' _ ((mem_pl _ _).2 ⟨j, hj, rfl⟩))).1 (g2 i j hij hj)) (by rw [t3]; exact hU) t0 t2 t4
  obtain ⟨τ, Q, e, dat, hQ, hO, st⟩ := h.suc (n2.symm ▸ hm)
  rw [n2] at e
  obtain ⟨e0, e1, e2, e3, e4⟩ := e
  have hL := (h.inv n).lin
  obtain ⟨c1, c2⟩ := ins_copy hL dat hQ hO
  rw [← st] at c1 c2
  have wn : ∀ g, Ops.mem g (Ops.cp 1 τ) → ¬ N.E (rn (Ops.cp 1 τ) (Ops.cp 5 τ) g) := fun g hg k => dat.wn _ (rn_G hL dat hg) ((h.inv n).E _ k)
  rw [e1, t1] at c1 c2 wn
  rw [e2, t2, e3, t3] at c1
  rw [e0, t0, e4, t4] at c2
  have dr : Dt₁ (rn G (Ops.cp 5 τ)) := dt_rn fun i j hij hj e => hI.lin.irr _ (e ▸ g2 i j hij hj)
  -- the realization at stage n
  have pE : ∀ x, Pm W x → (stS N (V n)).E x := fun x hx => F' x (hF x hx)
  have eE : ∀ {x u}, p1 W x u → ∀ i, below i (Ops.ln (mp f u)) → (stS N (V n)).E (Ops.gt (mp f u) i) := fun {x u} k i hi => by
    rw [mp_ln hf] at hi; rw [mp_gt hf _ hi]
    by_cases g : nw W (Ops.gt u i)
    · exact gE _ g
    · have p : Pm W (Ops.gt u i) := ⟨g, .inr ⟨x, u, i, k, hi, rfl⟩⟩
      rw [r.fx _ p]; exact pE _ p
  have rn' : Rl (stS N (V n)) W f := by
    refine ⟨gE, fun x y k => (h.fL (gE _ (ql_mem' k).1) (gE _ (ql_mem' k).2)).1 (r.lt _ _ k), fun x u k => ?_, fun x y k => (h.f2 (gE _ (hT.w2 _ _ k).2)).1 (r.r2 _ _ k),
      fun x y k => (h.f2 (gE _ (hT.wx _ _ k).2)).1 (r.rx _ _ k), r.fx⟩
    have g := r.r1 _ _ k
    exact (h.f1 (gE _ (hT.w1 _ _ k)) (h.pt_n (eE k) (hI.laws.s1 _ _ g).2.1)).1 g
  have fc := full_copy hT rn' hf dr hF (fun x hx => (hG _).2 ⟨x, hx, rfl⟩) (fun x u k => (hU _).2 ⟨u, ⟨x, k⟩, rfl⟩) c1
  refine ⟨_, dt_comp dr hf, ⟨fun x hx => ⟨_, fc.E x hx⟩, fun x y k => ⟨_, fc.lt x y k⟩, fun x u k => ⟨_, fc.r1 x u k⟩, fun x y k => ⟨_, fc.r2 x y k⟩, fun x y k => ⟨_, fc.rx x y k⟩, fc.fx⟩, fun x hx => ?_⟩
  obtain ⟨g1, g2, g3⟩ := c2 _ ((hG _).2 ⟨x, hx, rfl⟩)
  exact ⟨⟨_, g1⟩, fun y hy k => ⟨_, g2 y ((h.fL (B' y hy) d').1 k)⟩, fun k => ⟨_, g3 k⟩, wn _ ((hG _).2 ⟨x, hx, rfl⟩)⟩

section
variable (h : Run N V₀ V)
include h

theorem Run.new_ge (na : ¬ N.E a) (aE : (frS N V).E a) (g : le' (frS N V) a x) : ¬ N.E x := by
  have hI := h.invF
  rcases g with rfl | g
  · exact na
  · intro hx; exact hI.lin.irr _ (hI.lin.tr _ _ _ g (hI.up _ _ hx aE na))

/-- **Relation 1 reflects at new points.** -/
theorem fr_ref1 (na : ¬ N.E a) (hab : (frS N V).R1 a b) : Ref1 (frS N V) a b := by
  intro W f hT hP hf r hfb ht H hH
  have hI := h.invF
  obtain ⟨aE, bP, -⟩ := hI.laws.s1 _ _ hab
  obtain ⟨F, hF⟩ := pm_ex W
  obtain ⟨B, hB⟩ := uni_ex H b
  obtain ⟨μ, hμ⟩ := (mem_ex (M := M)).1
  have U := h.use (k₀ := zero M) (μ := μ) hT hf r (fun x => (hF x).2) (fun x hx => (hI.lin.s _ _ (hP x ((hF x).1 hx))).1)
    (fun x hx => ((hB x).1 hx).elim (fun hx => (hI.lin.s _ _ (hH x hx)).1) fun hx => by obtain ⟨i, i1, rfl⟩ := (mem_pl _ _).1 hx; exact bP.1 i i1) aE
  refine (U ?_).elim ?_
  rotate_left
  · rintro f' ⟨k1, k2, k3⟩
    exact ⟨f', k1, k2, fun x hx => ⟨(k3 x hx).1, fun y hy => (k3 x hx).2.1 y ((hB y).2 (.inl hy)) (hH y hy)⟩⟩
  intro n _ B' F' d' gE t t1 so t3 t0 t2 t4
  have bE : ∀ i, below i (Ops.ln b) → (stS N (V n)).E (Ops.gt b i) := fun i hi => B' _ ((hB _).2 (.inr ((mem_pl _ _).2 ⟨i, hi, rfl⟩)))
  have sE : ∀ {x}, (stS N (V n)).E x → ∀ i, below i (Ops.ln (Ops.sg x)) → (stS N (V n)).E (Ops.gt (Ops.sg x) i) := fun g i hi => by rwa [gt_sg _ _ hi]
  refine ⟨⟨by rw [t0]; exact d', by rw [t0]; exact na, so, fun g hg => by obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg; exact gE _ h1, fun x hx => ?_⟩, .inl ⟨b, ?_, fun g hg => ?_, fun s hs => ?_, by rw [t4]; exact hμ⟩⟩
  · rw [t2] at hx; rw [t0]; exact (h.fL (F' x hx) d').1 (hP x ((hF x).1 hx))
  · rw [t0]; exact (h.f1 d' (h.pt_n bE bP)).1 hab
  · obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg
    rw [t0]
    exact ⟨(hfb y h1).1.imp_right (h.fL d' (gE _ h1)).1, (h.ll_n (sE (gE _ h1)) bE).1 (hfb y h1).2⟩
  · obtain ⟨u, ⟨x, h1⟩, rfl⟩ := (t3 s).1 hs
    refine (h.ll_n (fun i hi => ?_) bE).1 (ht x u h1)
    rw [mp_ln hf] at hi; rw [mp_gt hf _ hi]
    by_cases g : nw W (Ops.gt u i)
    · exact gE _ g
    · have p : Pm W (Ops.gt u i) := ⟨g, .inr ⟨x, u, i, h1, hi, rfl⟩⟩
      rw [r.fx _ p]; exact F' _ ((hF _).2 p)

/-- **Relation 2 reflects downwards at new points**, and the copies are new. -/
theorem fr_ref2' (na : ¬ N.E a) (hab : (frS N V).R2 a b) : ∀ W f, Tw W → (∀ x, Pm W x → (frS N V).lt x a) → Dt₁ f → Rl (frS N V) W f →
    (∀ x, nw W x → le' (frS N V) a (f x) ∧ (frS N V).lt (f x) b) → ∀ H, (∀ h, Ops.mem h H → (frS N V).lt h a) →
    ∃ f', Cp (frS N V) W a H f' ∧ ∀ x, nw W x → ((frS N V).R1 (f x) (Ops.sg b) → (frS N V).R1 (f' x) (Ops.sg a)) ∧ ¬ N.E (f' x) := by
  intro W f hT hP hf r hfb H hH
  have hI := h.invF
  obtain ⟨aE, bE, ab⟩ := hI.laws.s2 _ _ hab
  have nf : ∀ x, nw W x → ¬ N.E (f x) := fun x hx => h.new_ge na aE (hfb x hx).1
  have im := fun x => im_iff hf (Ops.cp 1 W) x
  obtain ⟨F₀, hF₀⟩ := pm_ex W
  -- a stage with the points; there the basis
  obtain ⟨k1, h1⟩ := h.fin' (mp f (Ops.cp 1 W)) fun x hx => by obtain ⟨y, h1, rfl⟩ := (im x).1 hx; exact r.E _ h1
  obtain ⟨k2, h2⟩ := aE
  obtain ⟨k₀, g1, g2⟩ := mx_ex k1 k2
  have a0 := h.mE (.inr g2) h2
  have f0 : ∀ x, nw W x → (stS N (V k₀)).E (f x) := fun x hx => h1 k₀ (.inr g1) _ ((im _).2 ⟨x, hx, rfl⟩)
  obtain ⟨-, E0⟩ := st_inv h.dN h.gd (h.ok k₀).1
  obtain ⟨B₀, b1, b2⟩ := bas_ex (h.dN.st (V k₀)) h.dN (h.inv k₀) (Z := Ops.cp 1 (V k₀)) (fun x hx => (E0 x).1 hx) a0 na
  obtain ⟨F, hF⟩ := uni_ex F₀ B₀
  obtain ⟨B, hB⟩ := mem_ex.2 H b
  have dR := h.dnF.R1
  obtain ⟨μ, hμ⟩ := sep_ex (R := fun x => (frS N V).R1 x (Ops.sg b)) (Dn.rel₂ dR (.last _) (.const _ _)) (mp f (Ops.cp 1 W))
  have U := h.use (k₀ := k₀) (μ := μ) hT hf r (fun x hx => (hF x).2 (.inl ((hF₀ x).2 hx)))
    (fun x hx => ((hF x).1 hx).elim (fun hx => (hI.lin.s _ _ (hP x ((hF₀ x).1 hx))).1) fun hx => ⟨k₀, ((h.inv k₀).lin.s _ _ (b1 x hx)).1⟩)
    (fun x hx => ((hB x).1 hx).elim (fun hx => (hI.lin.s _ _ (hH x hx)).1) fun e => e ▸ bE) ⟨k₀, a0⟩
  refine (U ?_).elim ?_
  rotate_left
  · rintro f' ⟨k1, k2, k3⟩
    exact ⟨f', ⟨k1, k2, fun x hx => ⟨(k3 x hx).1, fun y hy => (k3 x hx).2.1 y ((hB y).2 (.inl hy)) (hH y hy)⟩⟩, fun x hx => ⟨fun k => (k3 x hx).2.2.1 ((hμ _).2 ⟨(im _).2 ⟨x, hx, rfl⟩, k⟩), (k3 x hx).2.2.2⟩⟩
  intro n hn B' F' d' gE t t1 so t3 t0 t2 t4
  have b' := B' b ((hB b).2 (.inr rfl))
  refine ⟨⟨by rw [t0]; exact d', by rw [t0]; exact na, so, fun g hg => by obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg; exact gE _ h1, fun x hx => ?_⟩, .inr (.inl ⟨b, ?_, fun g hg => ?_, fun x g hg p1 p2 => ?_, fun g hg => ?_⟩)⟩
  · rw [t2] at hx; rw [t0]
    exact ((hF x).1 hx).elim (fun hx => (h.fL (F' x ((hF x).2 (.inl hx))) d').1 (hP x ((hF₀ x).1 hx))) fun hx => h.mL hn (b1 x hx)
  · rw [t0]; exact (h.f2 b').1 hab
  · obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg
    rw [t0]
    exact ⟨(hfb y h1).1.imp_right (h.fL d' (gE _ h1)).1, (h.fL (gE _ h1) b').1 (hfb y h1).2⟩
  · obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg
    rw [t0] at p1; rw [t2]
    obtain ⟨z, z1, z2, z3⟩ := b2 x (f y) (nf y h1) (((h.ext hn).2.2.2 _ _ a0).1 p1) (((h.ext hn).2.2.2 _ _ (f0 y h1)).1 p2)
    exact ⟨z, (hF z).2 (.inr z1), z2.imp_right (h.m2 hn), h.m2 hn z3⟩
  · obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg
    rw [t4, hμ, and_iff_right ((im _).2 ⟨y, h1, rfl⟩)]
    exact h.f1 (gE _ h1) (PT_sg b')

theorem fr_ref2 (na : ¬ N.E a) (hab : (frS N V).R2 a b) : Ref2 (frS N V) a b := fun W f hT hP hf r hfb H hH =>
  (fr_ref2' h na hab W f hT hP hf r hfb H hH).imp fun f' k => ⟨k.1, fun x hx => (k.2 x hx).1⟩

/-- There is a new point below each new point with a relation 2. -/
theorem fr_below (na : ¬ N.E a) (hab : (frS N V).R2 a b) : ∃ q, (frS N V).E q ∧ ¬ N.E q ∧ (frS N V).lt q a := by
  have hI := h.invF
  obtain ⟨aE, bE, ab⟩ := hI.laws.s2 _ _ hab
  obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
  obtain ⟨W, -, w1, w2, w3, w4, w5⟩ := mk6 o (Ops.sg o) o o o o
  have e1 : ∀ x t, ¬ p1 W x t := fun x t => by unfold p1; rw [w2]; exact ho _
  have e2 : ∀ x t, ¬ p2 W x t := fun x t => by unfold p2; rw [w3]; exact ho _
  have ex : ∀ x t, ¬ px W x t := fun x t => by unfold px; rw [w4]; exact ho _
  have eP : ∀ x, ¬ Pm W x := fun x => by rintro ⟨-, ⟨y, g⟩ | ⟨y, t, i, g, -⟩⟩; exacts [ex _ _ g, e1 _ _ g]
  have eN : nw W o := by unfold nw; rw [w1]; exact mem_sg.2 rfl
  have ca : Dt₁ fun _ : Num M => a := Dt.const _ a
  have eL : ∀ x y, ¬ ql W x y := fun x y g => by
    obtain ⟨i, j, i1, i2, -⟩ := g
    rw [w1] at i2
    obtain ⟨z, z1, z2, z3⟩ := sg_pl o
    rw [z3 j i2] at i1; exact absurd i1 (z1 _)
  obtain ⟨f', ⟨-, r, p⟩, q⟩ := fr_ref2' h na hab W (fun _ => a) ⟨fun x t g => absurd g (e1 _ _), fun x t g => absurd g (e2 _ _), fun x t g => absurd g (ex _ _)⟩ (fun x g => absurd g (eP x)) ca
    ⟨fun _ _ => aE, fun x y g => absurd g (eL _ _), fun x t g => absurd g (e1 _ _), fun x t g => absurd g (e2 _ _), fun x t g => absurd g (ex _ _), fun x g => absurd g (eP x)⟩
    (fun _ _ => ⟨.inl rfl, ab⟩) o fun x g => absurd g (ho x)
  exact ⟨f' o, r.E _ eN, (q _ eN).2, (p _ eN).1⟩

/-- **Upward reflection for new pairs.** -/
theorem fr_up (na : ¬ N.E a) (hab : (frS N V).R2 a b) : Up (frS N V) a b := by
  intro W hT hP hco H hH
  have hI := h.invF
  obtain ⟨aE, bE, ab⟩ := hI.laws.s2 _ _ hab
  obtain ⟨q, q1, q2, q3⟩ := fr_below h na hab
  obtain ⟨F, hF⟩ := pm_ex W
  have PE : ∀ x, Pm W x → (frS N V).E x := fun x hx => (hI.lin.s _ _ (hP x hx)).1
  -- the stage P
  obtain ⟨k1, h1⟩ := h.fin' F fun x hx => PE x ((hF x).1 hx)
  obtain ⟨k2, h2⟩ := q1
  obtain ⟨k3, h3⟩ := aE
  obtain ⟨j, g1, g2, g3, -⟩ := bd4 k1 k2 k3 k3
  have q0 := h.mE (.inr g2) h2
  have a0 := h.mE (.inr g3) h3
  obtain ⟨-, E0⟩ := st_inv h.dN h.gd (h.ok j).1
  have dL := h.dnF.lt
  obtain ⟨H', hH'⟩ := sep_ex (R := fun x => (frS N V).lt x a) (Dn.rel₂ dL (.last _) (.const _ _)) (Ops.cp 1 (V j))
  obtain ⟨f, hf, r, k⟩ := hco H' fun x hx => ((hH' x).1 hx).2
  have qH : Ops.mem q H' := (hH' q).2 ⟨((E0 q).1 q0).resolve_left q2, q3⟩
  have fn : ∀ x, nw W x → ¬ N.E (f x) := fun x hx => h.new_ge q2 ⟨j, q0⟩ (.inr ((k x hx).2 q qH))
  have gap : ∀ x, nw W x → ∀ z, (stS N (V j)).E z → (frS N V).lt z a → (frS N V).lt z (f x) := fun x hx z hz hza =>
    ((E0 z).1 hz).elim (fun hz => hI.up _ _ hz (r.E x hx) (fn x hx)) fun hz => (k x hx).2 z ((hH' z).2 ⟨hz, hza⟩)
  obtain ⟨B, hB⟩ := mem_ex.2 H b
  obtain ⟨μ, hμ⟩ := (mem_ex (M := M)).1
  have U := h.use (k₀ := j) (μ := μ) hT hf r (fun x => (hF x).2) (fun x hx => PE x ((hF x).1 hx))
    (fun x hx => ((hB x).1 hx).elim (fun hx => (hI.lin.s _ _ (hH x hx)).1) fun e => e ▸ bE) bE
  refine (U ?_).elim ?_
  rotate_left
  · rintro f' ⟨l1, l2, l3⟩
    exact ⟨f', l1, l2, fun x hx => ⟨(l3 x hx).1, fun y hy => (l3 x hx).2.1 y ((hB y).2 (.inl hy)) (hH y hy)⟩⟩
  intro n hn B' F' d' gE t t1 so t3 t0 t2 t4
  have an := h.mE hn a0
  refine ⟨⟨by rw [t0]; exact d', by rw [t0]; exact h.new_ge na ⟨j, a0⟩ (.inr ab), so, fun g hg => by obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg; exact gE _ h1, fun x hx => ?_⟩,
    .inr (.inr (.inl ⟨j, hn, a, a0, na, ?_, fun g hg => ?_, fun x hx => ?_, by rw [t4]; exact hμ⟩))⟩
  · rw [t2] at hx; rw [t0]
    exact (h.fL (F' x hx) d').1 (hI.lin.tr _ _ _ (hP x ((hF x).1 hx)) ab)
  · rw [t0]; exact (h.f2 d').1 hab
  · obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg
    exact ⟨fn y h1, (h.fL (gE _ h1) an).1 (k y h1).1, fun z hz hza => (h.fL (h.mE hn hz) (gE _ h1)).1 (gap y h1 z hz ⟨n, hza⟩)⟩
  · rw [t2] at hx
    exact ⟨h1 j (.inr g1) x hx, (h.fL (F' x hx) an).1 (hP x ((hF x).1 hx))⟩
end

#print axioms fr_up
#print axioms Run.use
#print axioms fr_ref1
#print axioms fr_ref2
end QiOutside

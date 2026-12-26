import PointM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**One step of the count, and k steps, in a model of ACA₀** (compare `exists_limit`, `Chn.step`, `ck_wf`). What is left as a hypothesis is the existence of the chain of one step (`ChM`,
with its three kinds of tasks): this is the only place where the agreement of coded models on Σ¹₂ formulas is used. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S N' B : Sr (Num M)} {c : Num M → Sr (Num M)} {f g : Num M → Num M} {V₀ W F G U A X D d w x y l t n m a b u v H H₀ : Num M}

/-- f realizes W in N' above N, with the points in D good. -/
def Rz (N N' : Sr (Num M)) (W D : Num M) (f : Num M → Num M) : Prop :=
  Dt₁ f ∧ Rl N' W f ∧ ∀ x, nw W x → (∀ y, N.E y → N'.lt y (f x)) ∧ (Ops.mem x D → N'.G (f x))

/-- **The chain of one step**: models of the class, each a part of the next one. Stage m treats the task number `en m`. A task (W, D, 0) is realized in the next stage, if some model of the
class above stage m realizes it; a task (V₀, D, 1) is illegal over the next stage, if it is so over some model of the class above stage m. The certificates of all stages, and the witnesses for
"V₀ is illegal over stage m", are given as sets. -/
structure ChM (B : Sr (Num M)) (X : Num M) (c : Num M → Sr (Num M)) : Prop where
  dc : DnF c
  cw : CtF c
  k : ∀ n, KlM B X (c n)
  s : ∀ n, SubM (c n) (c (succ n))
  fre : Fre (limS c)
  t1 : ∀ m W D, en m = Ops.pr (Ops.pr W D) (zero M) → Tw W → (∀ x, Pm W x → (c m).E x) → ∀ N', KlM B X N' → SubM (c m) N' → (∃ f, Rz (c m) N' W D f) → ∃ f, Rz (c m) (c (succ m)) W D f
  t2 : ∀ m V₀ D, en m = Ops.pr (Ops.pr V₀ D) (succ (zero M)) → (∀ x, Pm V₀ x → (c m).E x) → ∀ N', KlM B X N' → SubM (c m) N' → ¬ N'.E (Ops.cp 0 V₀) → (∀ x, nw V₀ x → ¬ N'.E x) → ¬ LegM N' V₀ → ¬ LegM (c (succ m)) V₀
  wi : ∃ (b : Num M → Num M → Num M) (e : Num M → Num M → Prop), Dt₂ b ∧ Dn₂ e ∧ ∀ m V₀ D, en m = Ops.pr (Ops.pr V₀ D) (zero M) → ¬ LegM (c m) V₀ → IlW (c m) V₀ (fun i => b m (Ops.pr (zero M) i)) (fun i => b m (Ops.pr (succ (zero M)) i)) (e m)

/-! ### 1. V₀ is realized in its free extension -/

theorem fr_new {V : Num M → Num M} (r : Run N V₀ V) (st : StaM N V₀) (hx : nw V₀ x) : (frS N V).E x ∧ ∀ y, N.E y → (frS N V).lt y x := by
  have xE : (frS N V).E x := ⟨zero M, by show (stS N (V (zero M))).E x; rw [r.z]; exact ((st_inv r.dN r.gd st).2 x).2 (.inr hx)⟩
  exact ⟨xE, fun y hy => r.invF.up _ _ hy xE fun k => st.ok.new _ hx (.inl k)⟩

theorem fr_id {V : Num M → Num M} (r : Run N V₀ V) (st : StaM N V₀) : Rl (frS N V) V₀ fun x => x := by
  have ok := st.ok
  have tc := hi_C r.gd st.nE
  have L := top_lin r.gd tc
  have W := top_laws_M r.gd tc
  have nd : ∀ {x}, nw V₀ x → ¬ x = Ops.cp 0 V₀ := fun hx e => ok.new _ hx (.inr e)
  have di : Dt₁ fun x : Num M => x := show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M)
  have z0 : ∀ {P : Sr (Num M) → Prop}, P (stS N V₀) → P (stS N (V (zero M))) := fun k => by rw [r.z]; exact k
  refine ⟨fun x hx => (fr_new r st hx).1, fun x y k => ⟨zero M, z0 (P := fun K => K.lt x y) ?_⟩, fun x t k => ⟨zero M, z0 (P := fun K => K.R1 x (mp (fun x => x) t)) ?_⟩,
    fun x y k => ⟨zero M, z0 (P := fun K => K.R2 x y) ?_⟩, fun x y k => ⟨zero M, z0 (P := fun K => K.R2 x y) ?_⟩, fun _ _ => rfl⟩
  · exact ⟨.inr (.inr (.inr k)), nd (ql_mem' k).1, nd (ql_mem' k).2⟩
  · rw [mp_id di fun _ _ => rfl]
    obtain ⟨h1, h2, h3⟩ := ok.s1 _ _ k
    exact ⟨⟨h2, h3, .inr ⟨h1, .inl ⟨t, k, .inl rfl⟩⟩⟩, nd h1, fun i hi e => (ok.par _ _ i k hi).elim (fun q => nd q e) fun q => L.irr _ (e ▸ q)⟩
  · have q := ql_mem' (ok.s2 _ _ k).1
    exact ⟨.inr (.inr k), nd q.1, nd q.2⟩
  · obtain ⟨h1, h2⟩ := ok.sx _ _ k
    exact ⟨.inr (.inl ⟨h1, x, .inl rfl, k⟩), fun e => L.irr _ (e ▸ (W.s2 _ _ h2).2.2), nd h1⟩

/-! ### 2. The limit of the chain -/

section step
variable (h : ChM B X c)
include h

theorem ChM.gd (n : Num M) : GdM (c n) := (h.k n).mod.gd
theorem ChM.ls (n : Num M) : SubM (c n) (limS c) := lim_sub h.dc h.gd h.s n
theorem ChM.cs {m n : Num M} (e : Le m n) : SubM (c m) (c n) := chain_sub h.dc h.gd h.s e
theorem ChM.kl : KlM B X (limS c) :=
  ⟨lim_mod h.dc h.cw (fun n => (h.k n).mod) h.s h.fre, (h.k (zero M)).sub.trans (h.ls _), fun x hx g ⟨n, hg⟩ k => ⟨n, (h.k n).rel x hx g hg (((h.ls n).lt _ _ ((h.gd n).gE _ hg)).1 k)⟩⟩
theorem ChM.fin (L : Num M) (hL : ∀ x, Ops.mem x L → (limS c).E x) : ∃ n, ∀ x, Ops.mem x L → (c n).E x := by
  obtain ⟨n, hn⟩ := lim_pt h.dc h.gd h.s (l := L) fun i hi => hL _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩)
  exact ⟨n, fun x hx => by obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx; exact hn i hi⟩
/-- A point outside a stage is above it. -/
theorem ChM.ab (hN : LinS N') (hs : SubM (c n) N') (hx : N'.E x) (hn : ¬ (c n).E x) (hy : (c n).E y) : N'.lt y x := by
  rcases hN.tot y x (hs.sub _ hy) hx with q | q | q
  · exact absurd (q ▸ hy) hn
  · exact q
  · exact absurd ((h.gd n).lin.s _ _ ((hs.lt _ _ hy).1 q)).1 hn

/-- Each stage has a larger one: one new point without relations is legal. -/
theorem ChM.gr (n : Num M) : ∃ z, (limS c).E z ∧ ¬ (c n).E z := by
  obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
  obtain ⟨d, -, hd⟩ := h.fre (zero M)
  obtain ⟨x, dx, hx⟩ := h.fre d
  obtain ⟨V₀, p⟩ := pt_ex d x
  obtain ⟨m, hm, tm⟩ := en_fair (Ops.pr (Ops.pr V₀ o) (zero M)) n
  have lg := p.leg (N := c m) (fun k => hd ⟨m, k⟩) (fun k => hx ⟨m, k⟩) (fun e => num_irr _ (e ▸ dx)) (h.k m).mod.dN (h.gd m) (h.k m).mod.wf
  obtain ⟨V, r, kl', sb⟩ := (h.k m).extend lg
  obtain ⟨f, -, rf, hf⟩ := h.t1 m V₀ o tm ⟨fun _ _ k => absurd k (p.n1 _ _), fun _ _ k => absurd k (p.n2 _ _), fun _ _ k => absurd k (p.nx _ _)⟩ (fun y hy => by
    obtain ⟨-, ⟨z, k⟩ | ⟨z, t, i, k, -⟩⟩ := hy
    · exact absurd k (p.nx _ _)
    · exact absurd k (p.n1 _ _)) (frS (c m) V) kl' sb ⟨fun x => x, show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M), fr_id r lg.1, fun x hx => ⟨fun y hy => (fr_new r lg.1 hx).2 y hy, fun k => absurd k (ho x)⟩⟩
  have hx' : nw V₀ x := p.nw.2 rfl
  exact ⟨f x, ⟨_, rf.E x hx'⟩, fun k => (h.gd (succ m)).lin.irr _ ((hf x hx').1 _ ((h.cs (.inr hm)).sub _ k))⟩

/-- The certificate of the limit. -/
theorem ChM.cert (d : Num M) : ∃ a b e, Dt₁ a ∧ Dt₁ b ∧ Dn₁ e ∧ Crw (JW b e d) (limS c) fun l => a (Ops.pr d l) := by
  have kl := h.kl
  have LL' := kl.mod.gd.lin
  obtain ⟨α', dα, hα⟩ := skol (R := fun _ l x : Num M => (limS c).E x ∧ ¬ (c l).E x ∧ ∀ y, (limS c).E y → ¬ (c l).E y → ¬ (limS c).lt y x) (by
    have k : ∀ {E L : Num M → Num M → Prop} {A : Num M → Prop}, Dn₂ E → Dn₂ L → Dn₁ A → Dn₃ fun _ l x : Num M => A x ∧ ¬ E l x ∧ ∀ y, A y → ¬ E l y → ¬ L y x := by intro E L A h1 h2 h3; dn
    exact k h.dc.E h.dc.lim.lt h.dc.lim.E)
  let α := α' (zero M)
  have dα : Dt₁ α := show Dt (Cx.nil M).more fun d => α' (zero M) d.2 from .fn₂ dα (.const _ _) (.last _)
  have hα : ∀ l, (limS c).E (α l) ∧ ¬ (c l).E (α l) ∧ ∀ y, (limS c).E y → ¬ (c l).E y → ¬ (limS c).lt y (α l) := fun l => hα _ l (by
    have k : ∀ {E : Num M → Num M → Prop}, Dn₂ E → Dn₁ fun x => ¬ E l x := by intro E h1; dn
    exact kl.mod.wf (fun x => ¬ (c l).E x) (k h.dc.E) (h.gr l) |>.imp fun x q => q)
  have rse : ∀ l, rs (limS c) (α l) = c l := fun l => rs_eq (h.ls l) kl.mod.gd (h.gd l) fun x =>
    ⟨fun q => ⟨⟨l, q⟩, h.ab LL' (h.ls l) (hα l).1 (hα l).2.1 q⟩, fun q => by by_contra k; exact (hα l).2.2 x q.1 k q.2⟩
  -- the stage at which V₀ is treated, after l
  obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
  obtain ⟨μ, dμ, hμ⟩ := skol (M := M) (R := fun l V₀ m => below l m ∧ en m = Ops.pr (Ops.pr V₀ o) (zero M)) (by
    have a3 : Dn₂ (M := M) below := dn_below
    have a5 := dt_pr (M := M); have a6 := dt_en (M := M); dn)
  have hμ : ∀ l V₀, below l (μ l V₀) ∧ en (μ l V₀) = Ops.pr (Ops.pr V₀ o) (zero M) := fun l V₀ => hμ l V₀ (en_fair _ l)
  obtain ⟨b, e, db, de, hw⟩ := h.wi
  obtain ⟨π, σ, dπ, dσ, hπ⟩ := prj (M := M)
  have dm : Dt₁ fun q => μ (σ (π (π q))) (σ (π q)) := show Dt (Cx.nil M).more fun d => μ (σ (π (π d.2))) (σ (π d.2)) from .fn₂ dμ (.fn₁ dσ (.fn₁ dπ (.fn₁ dπ (.last _)))) (.fn₁ dσ (.fn₁ dπ (.last _)))
  refine ⟨fun q => α (σ q), fun q => b (μ (σ (π (π q))) (σ (π q))) (σ q), fun q => e (μ (σ (π (π q))) (σ (π q))) (σ q), show Dt (Cx.nil M).more fun d => α (σ d.2) from .fn₁ dα (.fn₁ dσ (.last _)),
    show Dt (Cx.nil M).more fun d => b (μ (σ (π (π d.2))) (σ (π d.2))) (σ d.2) from .fn₂ db dm (.fn₁ dσ (.last _)), Dn.rel₂ de dm (.fn₁ dσ (.last _)), ?_⟩
  simp only [(hπ _ _).2]
  refine ⟨dα, fun l => (hα l).1, fun l l' q => ?_, fun x ⟨l, hx⟩ => ⟨l, h.ab LL' (h.ls l) (hα l).1 (hα l).2.1 hx⟩, fun l => by rw [rse l]; exact h.ls l, fun l V₀ hd hn st => ?_⟩
  · have o : ¬ (c l).E (α l') := fun k => (hα l').2.1 ((h.cs (.inr q)).sub _ k)
    exact (LL'.tot _ _ (hα l).1 (hα l').1).imp_right fun q => q.resolve_right ((hα l).2.2 _ (hα l').1 o)
  · simp only [rse] at st ⊢
    -- the parameters of V₀ lie in the stage l
    obtain ⟨F, hF⟩ := pm_ex V₀
    have par : Tw V₀ ∧ ∀ x, Pm V₀ x → (c l).E x := by
      have ok := st.ok
      have nd : ∀ {x}, (topS (c l) (Hi (c l)) (Ops.cp 0 V₀)).lt x (Ops.cp 0 V₀) → (c l).E x := fun k => k.elim (fun k => absurd ((h.gd l).lin.s _ _ k).2 st.nE) And.left
      have nE : ∀ {x}, (c l).E x → ¬ nw V₀ x := fun hx k => ok.new _ k (.inl hx)
      have rE : ∀ {x}, (topS (c l) (Hi (c l)) (Ops.cp 0 V₀)).R2 x (Ops.cp 0 V₀) → (c l).E x := fun k =>
        k.elim (fun k => absurd ((h.gd l).laws.s2 _ _ k).2.1 st.nE) fun k => (h.gd l).gE _ k.2.1
      refine ⟨⟨fun x t k => (ok.s1 _ _ k).1, fun x y k => ⟨(ql_mem' (ok.s2 _ _ k).1).1, (ql_mem' (ok.s2 _ _ k).1).2⟩, fun x y k => ⟨nE (rE (ok.sx _ _ k).2), (ok.sx _ _ k).1⟩⟩, fun x hx => ?_⟩
      obtain ⟨h1, ⟨y, q⟩ | ⟨y, t, i, q, hi, rfl⟩⟩ := hx
      · exact rE (ok.sx _ _ q).2
      · exact nd ((ok.par _ _ i q hi).resolve_left h1)
    obtain ⟨hm, tm⟩ := hμ l V₀
    refine ⟨μ l V₀, .inr hm, ?_⟩
    have jw : ¬ LegM (c (μ l V₀)) V₀ → JW (fun q => b (μ (σ (π (π q))) (σ (π q))) (σ q)) (fun q => e (μ (σ (π (π q))) (σ (π q))) (σ q)) d l V₀ (c (μ l V₀)) := fun k => by
      simp only [JW, (hπ _ _).1, (hπ _ _).2]; exact hw _ V₀ o tm k
    generalize μ l V₀ = m at hm tm jw ⊢
    have q := h.t1 m V₀ o tm par.1 fun x hx => (h.cs (.inr hm)).sub _ (par.2 x hx)
    by_cases lg : LegM (c m) V₀
    · left
      -- the free extension is a larger model of the class
      obtain ⟨V, r, kl', sb⟩ := (h.k m).extend lg
      obtain ⟨f, df, rf, hf⟩ := q (frS (c m) V) kl' sb ⟨fun x => x, show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M), fr_id r lg.1, fun x hx => ⟨fun y hy => (fr_new r lg.1 hx).2 y hy, fun k => absurd k (ho x)⟩⟩
      exact ⟨f, df, rf, fun x hx y hy => (h.ls _).upL (h.gd _).lin ((hf x hx).1 y ((h.cs (.inr hm)).sub _ (by
        by_contra k; exact (hα l).2.2 y (LL'.s _ _ hy).1 k hy)))⟩
    · exact .inr (jw lg)

/-- **The limit has `StarM`.** -/
theorem ChM.star : StarM B X (limS c) := by
  have kl := h.kl
  have LL' := kl.mod.gd.lin
  constructor
  · intro N' hK hs W f hT hP df r hn H hH
    have LN := hK.mod.gd.lin
    obtain ⟨F, hF⟩ := pm_ex W
    obtain ⟨L, hL⟩ := uni_ex F H
    obtain ⟨n, hn'⟩ := h.fin L fun x hx => ((hL x).1 hx).elim (fun q => hP x ((hF x).1 q)) (hH x)
    obtain ⟨D, hD⟩ := sep_ex (R := fun x => N'.G (f x)) (Dn.rel₁ hK.mod.dN.G (.fn₁ df (.last _))) (Ops.cp 1 W)
    obtain ⟨m, hm, tm⟩ := en_fair (Ops.pr (Ops.pr W D) (zero M)) n
    have hm : Le n m := .inr hm
    have q := h.t1 m W D tm hT fun x hx => (h.cs hm).sub _ (hn' x ((hL x).2 (.inl ((hF x).2 hx))))
    obtain ⟨f', df', r', hf'⟩ := q N' hK ((h.ls m).trans hs) ⟨f, df, r, fun x hx => ⟨fun y hy => h.ab LN ((h.ls m).trans hs) (r.E x hx) (fun k => hn x hx ⟨m, k⟩) hy, fun k => ((hD x).1 k).2⟩⟩
    refine ⟨f', df', (h.ls _).rl' (h.gd _).laws hT r', fun x hx => ⟨fun y hy => ?_, fun k => ⟨_, (hf' x hx).2 ((hD x).2 ⟨hx, k⟩)⟩⟩⟩
    exact (h.ls _).upL (h.gd _).lin ((hf' x hx).1 y ((h.cs hm).sub _ (hn' y ((hL y).2 (.inr hy)))))
  · intro d w F V₀ hF cp N' hK hs hd hn
    by_contra lg
    obtain ⟨n, hn'⟩ := h.fin F hF
    obtain ⟨m, hm, tm⟩ := en_fair (Ops.pr (Ops.pr V₀ d) (succ (zero M))) n
    have hm : Le n m := .inr hm
    obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
    obtain ⟨G₀, U₀, t₀, -⟩ := cp o fun x hx => absurd hx (ho x)
    refine h.t2 m V₀ d tm (fun x hx => (h.cs hm).sub _ (hn' x (t₀.pm LL' hx))) N' hK ((h.ls m).trans hs) hd hn lg ?_
    obtain ⟨z, z1, z2⟩ := h.gr (succ m)
    obtain ⟨G, U, t, tz⟩ := cp (Ops.sg z) fun x hx => by rw [mem_sg.1 hx]; exact z1
    refine t.leg (H₀ := Ops.sg z) kl.mod (h.gd _) (h.k _).mod.dN (h.ls _) (fun x hx => by rw [mem_sg.1 hx]; exact z1) (fun y _ hy x hx => ?_) tz fun x hx => (h.cs (hm.elim (fun e => .inr (e ▸ below_succ.2 (.inr rfl))) fun e => .inr (lt_tr _ _ _ e (below_succ.2 (.inr rfl))))).sub _ (hn' x hx)
    exact LL'.tr _ _ _ (h.ab LL' (h.ls _) z1 z2 hx) (hy z (mem_sg.2 rfl))
end step

#print axioms ChM.cert
#print axioms ChM.star
end QiOutside

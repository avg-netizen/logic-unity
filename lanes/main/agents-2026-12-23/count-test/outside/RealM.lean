import UnivM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Lemma 1 in a model of ACA₀** (compare `Sub`, `Real.sta`, `Legal`, `legal_of_real`): if a template is realized above N in a well-ordered S whose relations reflect, it may stand
above N, and the free extension is well-ordered and reflects from N. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f g k : Num M → Num M} {V₀ W Q F G U B d x y l t w τ n m j a b c H H₀ : Num M} {D : Num M → Prop}

/-! ### 1. Initial parts -/

/-- N is an initial part of S; points of N that are not good have no relation to lists outside. -/
structure SubM (N S : Sr (Num M)) : Prop where
  sub : ∀ x, N.E x → S.E x
  lt : ∀ x y, N.E y → (S.lt x y ↔ N.lt x y)
  r1 : ∀ x l, N.E x → PT N l → (S.R1 x l ↔ N.R1 x l)
  r2 : ∀ x y, N.E y → (S.R2 x y ↔ N.R2 x y)
  g : ∀ x, N.E x → (S.G x ↔ N.G x)
  out : ∀ x l, N.E x → ¬ N.G x → S.R1 x l → PT N l

theorem SubM.pt (h : SubM N S) (p : PT S l) (e : ∀ i, below i (Ops.ln l) → N.E (Ops.gt l i)) : PT N l :=
  ⟨e, fun i j hj hij => (p.2 i j hj hij).imp_right (h.lt _ _ (e i (lt_tr _ _ _ hij hj))).1⟩

theorem mp_E (hT : Tw W) (fx : ∀ x, Pm W x → k x = x) (dk : Dt₁ k) (h1 : ∀ x, nw W x → N.E (k x)) (h2 : ∀ x, Pm W x → N.E x) (h : p1 W x t) :
    ∀ i, below i (Ops.ln (mp k t)) → N.E (Ops.gt (mp k t) i) := fun i hi => by
  rw [mp_ln dk] at hi; rw [mp_gt dk _ hi]
  by_cases g : nw W (Ops.gt t i)
  · exact h1 _ g
  · have p : Pm W (Ops.gt t i) := ⟨g, .inr ⟨x, t, i, h, hi, rfl⟩⟩
    rw [fx _ p]; exact h2 _ p
theorem SubM.rl (h : SubM N S) (hS : Lw S) (hT : Tw W) (dk : Dt₁ k) (r : Rl S W k) (h1 : ∀ x, nw W x → N.E (k x)) (h2 : ∀ x, Pm W x → N.E x) : Rl N W k :=
  ⟨h1, fun x y q => (h.lt _ _ (h1 _ (ql_mem' q).2)).1 (r.lt _ _ q), fun x t q => (h.r1 _ _ (h1 _ (hT.w1 _ _ q)) (h.pt (hS.s1 _ _ (r.r1 _ _ q)).2.1 (mp_E hT r.fx dk h1 h2 q))).1 (r.r1 _ _ q),
    fun x y q => (h.r2 _ _ (h1 _ (hT.w2 _ _ q).2)).1 (r.r2 _ _ q), fun x y q => (h.r2 _ _ (h1 _ (hT.wx _ _ q).2)).1 (r.rx _ _ q), r.fx⟩
theorem SubM.rl' (h : SubM N S) (hN : Lw N) (hT : Tw W) (r : Rl N W k) : Rl S W k :=
  ⟨fun x hx => h.sub _ (r.E x hx), fun x y q => (h.lt _ _ (r.E _ (ql_mem' q).2)).2 (r.lt _ _ q), fun x t q => (h.r1 _ _ (r.E _ (hT.w1 _ _ q)) (hN.s1 _ _ (r.r1 _ _ q)).2.1).2 (r.r1 _ _ q),
    fun x y q => (h.r2 _ _ (r.E _ (hT.w2 _ _ q).2)).2 (r.r2 _ _ q), fun x y q => (h.r2 _ _ (r.E _ (hT.wx _ _ q).2)).2 (r.rx _ _ q), r.fx⟩

/-- N is an initial part of its free extension. -/
theorem fr_sub (h : Run N V₀ V) : SubM N (frS N V) := by
  have I := h.invF
  refine ⟨I.E, I.lt, I.a1, I.a2, fun _ _ => Iff.rfl, fun x l hx hg q => ?_⟩
  obtain ⟨xE, p, ll⟩ := I.laws.s1 _ _ q
  refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
  all_goals
    have key : ∀ i, below i (Ops.ln l) → N.E (Ops.gt l i) := fun i hi => by
      by_contra hn
      -- the first entry e is new, too, and x has relation 1 to [e]
      obtain ⟨z, z1, z2, z3⟩ := sg_pl (Ops.gt l i)
      have zl : below z (Ops.ln l) := by
        rcases num_tri z i with k | k | k
        · exact lt_tr _ _ _ k hi
        · exact k ▸ hi
        · exact absurd k (z1 _)
      have e0 : (frS N V).E (Ops.gt l z) := p.1 z zl
      have en : ¬ N.E (Ops.gt l z) := by
        rcases num_tri z i with k | k | k
        · rcases p.2 z i hi k with q | q
          · exact q ▸ hn
          · exact fun g => hn (h.gd.lin.s _ _ ((I.lt _ _ g).1 q)).1
        · exact k ▸ hn
        · exact absurd k (z1 _)
      exact hg (I.ng x _ hx e0 en (I.laws.cutR I.lin q (I.up _ _ hx e0 en) (LE_sg z1 zl (.inl rfl))))
  · exact key i hi
  · exact (p.2 i j hj hij).imp_right (I.lt _ _ (key i (lt_tr _ _ _ hij hj))).1

/-! ### 2. A realized template may stand above N -/

/-- A task that is allowed below the top of K is allowed below the top of a smaller part that contains its parameters. -/
theorem ok_part {X : Num M → Prop} (hN : GdM N) (hS : Lw S) (hL : LinS (topS S X d)) (h : SubM N S) (hd : ¬ S.E d) (hO : Ok (topS S X d) V₀) (e0 : Ops.cp 0 V₀ = d) (hX : ∀ x, X x → N.E x)
    (hE : ∀ x t i, p1 V₀ x t → below i (Ops.ln t) → N.E (Ops.gt t i) ∨ nw V₀ (Ops.gt t i)) (hm : ∀ x, ¬ mu V₀ x) (hLN : LinS (topS N X d)) : Ok (topS N X d) V₀ := by
  have nK : ∀ x, nw V₀ x → ¬ S.E x ∧ ¬ x = d := fun x hx => ⟨fun g => hO.new x hx (.inl g), fun g => hO.new x hx (.inr g)⟩
  have dN : ¬ N.E d := fun g => hd (h.sub _ g)
  have sE : ∀ {x}, (topS N X d).E x → (topS S X d).E x := fun g => g.imp (h.sub _) id
  have lt : ∀ x y, (topS N X d).E x → (topS N X d).E y → ((topS S X d).lt x y ↔ (topS N X d).lt x y) := by
    intro x y hx hy
    rcases hy with hy | rfl
    · refine or_congr (h.lt _ _ hy) ⟨fun g => absurd (g.2 ▸ hy) dN, fun g => absurd (g.2 ▸ hy) dN⟩
    · refine ⟨fun g => .inr ⟨hx.resolve_right fun e => hL.irr _ (e ▸ g), rfl⟩, fun g => ?_⟩
      exact g.elim (fun g => absurd (hN.lin.s _ _ g).2 dN) fun g => .inr ⟨h.sub _ g.1, rfl⟩
  have il : ∀ x y, InsE (topS N X d) V₀ x → InsE (topS N X d) V₀ y → (InsL (topS S X d) V₀ x y ↔ InsL (topS N X d) V₀ x y) := by
    intro x y hx hy
    have dE : (topS N X d).E (Ops.cp 0 V₀) := .inr e0
    have a1 : ∀ {x y}, InsE (topS N X d) V₀ x → InsE (topS N X d) V₀ y → (topS S X d).lt x y → (topS N X d).lt x y := fun hx hy g =>
      (lt _ _ (hx.resolve_right fun q => hO.new _ q (hL.s _ _ g).1) (hy.resolve_right fun q => hO.new _ q (hL.s _ _ g).2)).1 g
    have a2 : ∀ {x y}, (topS N X d).lt x y → (topS S X d).lt x y := fun g => (lt _ _ (hLN.s _ _ g).1 (hLN.s _ _ g).2).2 g
    exact ⟨fun g => g.imp (a1 hx hy) (Or.imp (And.imp_right (a1 hx (.inl dE))) (Or.imp (And.imp_right (Or.imp_right (a1 (.inl dE) hy))) id)),
      fun g => g.imp a2 (Or.imp (And.imp_right a2) (Or.imp (And.imp_right (Or.imp_right a2)) id))⟩
  have tE : ∀ {x t}, p1 V₀ x t → ∀ i, below i (Ops.ln t) → InsE (topS N X d) V₀ (Ops.gt t i) := fun q i hi => (hE _ _ i q hi).imp .inl id
  have sgE : ∀ {x}, nw V₀ x → ∀ i, below i (Ops.ln (Ops.sg x)) → InsE (topS N X d) V₀ (Ops.gt (Ops.sg x) i) := fun q i hi => by rw [gt_sg _ _ hi]; exact .inr q
  have LLi : ∀ {l l'}, (∀ i, below i (Ops.ln l) → InsE (topS N X d) V₀ (Ops.gt l i)) → (∀ i, below i (Ops.ln l') → InsE (topS N X d) V₀ (Ops.gt l' i)) →
      (LL (InsL (topS S X d) V₀) l l' ↔ LL (InsL (topS N X d) V₀) l l') := fun p q => ⟨LL_mono fun i hi hi' => (il _ _ (p i hi) (q i hi')).1, LL_mono fun i hi hi' => (il _ _ (p i hi) (q i hi')).2⟩
  have LEi : ∀ {l l'}, (∀ i, below i (Ops.ln l) → InsE (topS N X d) V₀ (Ops.gt l i)) → (∀ i, below i (Ops.ln l') → InsE (topS N X d) V₀ (Ops.gt l' i)) →
      (Pat.LE (InsL (topS S X d) V₀) l l' ↔ Pat.LE (InsL (topS N X d) V₀) l l') := fun p q => or_congr Iff.rfl (LLi p q)
  have yN : ∀ {y z}, px V₀ y z → N.E y := fun q => by
    have := (hO.sx _ _ q).2
    rw [e0] at this
    exact this.elim (fun g => absurd (hS.s2 _ _ g).2.1 hd) fun g => hX _ g.2
  have r2 : ∀ {x y}, N.E y → (topS S X d).R2 x y → (topS N X d).R2 x y := fun hy g => g.elim (fun g => .inl ((h.r2 _ _ hy).1 g)) fun g => absurd (g.1 ▸ hy) dN
  have r2d : ∀ {x}, (topS S X d).R2 x d → (topS N X d).R2 x d := fun g => g.elim (fun g => absurd (hS.s2 _ _ g).2.1 hd) .inr
  have vi' : ∀ {x z}, vi (topS S X d) V₀ x z → vi (topS N X d) V₀ x z := by
    rintro x z ⟨y, h1, h2⟩
    exact ⟨y, h1.imp_right (r2 (yN h2)), h2⟩
  have p2n : ∀ {x y}, p2 V₀ x y → nw V₀ x ∧ nw V₀ y := fun q => ql_mem' (hO.s2 _ _ q).1
  refine ⟨.inr e0, fun x hx g => hO.new x hx (sE g), hO.inj, fun x t q => ?_, fun x t i q hi => ?_, fun x y q => ?_, fun x y q => ?_, hO.sm, fun x y t t' q q' q1 q2 => ?_, hO.c4, fun x y z t q q1 q2 q3 q4 => ?_,
    fun x y z q q' => vi' (hO.c7 _ _ _ q q'), fun x y z t q q1 q2 q3 => ?_, fun x y t q => absurd q (hm _), fun x y q => absurd q (hm _), fun x y z q q1 q2 q3 => absurd q3 (hm _)⟩
  · obtain ⟨a, b, c⟩ := hO.s1 _ _ q
    exact ⟨a, ⟨tE q, fun i j hj hij => (b.2 i j hj hij).imp_right (il _ _ (tE q j hj) (tE q i (lt_tr _ _ _ hij hj))).1⟩, (LLi (sgE a) (tE q)).1 c⟩
  · refine (hO.par _ _ i q hi).imp_right fun g => ?_
    rcases hE _ _ i q hi with k | k
    · rw [e0]; exact .inr ⟨k, rfl⟩
    · exact absurd (hL.s _ _ g).1 (hO.new _ k)
  · obtain ⟨a, t, b, c⟩ := hO.s2 _ _ q
    exact ⟨a, t, b, (LEi (sgE (p2n q).2) (tE b)).1 c⟩
  · obtain ⟨a, b⟩ := hO.sx _ _ q
    rw [e0] at b ⊢
    exact ⟨a, r2d b⟩
  · obtain ⟨u, a, b⟩ := hO.c2 _ _ _ _ q q' q1 ((LEi (sgE (ql_mem' q1).2) (tE q)).2 q2)
    exact ⟨u, a, (LEi (tE q') (tE a)).1 b⟩
  · exact hO.c5 _ _ _ _ q q1 q2 q3 ((LEi (sgE (ql_mem' q2).2) (tE q3)).2 q4)
  · exact vi' (hO.c8 _ _ _ _ q q1 q2 ((LEi (sgE (ql_mem' q1).2) (tE q2)).2 q3))

/-- **The facts of S on finitely many points G above N give a template that may stand above N** (compare `tmpl_clo`, `Real.sta`). -/
theorem sta_ex (hDS : DnS S) (hDN : DnS N) (hS : GdM S) (hN : GdM N) (h : SubM N S) (Fr : Fre S) (G F U : Num M)
    (so : ∀ i j, below i j → below j (Ops.ln G) → S.lt (Ops.gt G i) (Ops.gt G j)) (GS : ∀ g, Ops.mem g G → S.E g ∧ ¬ N.E g) (up : ∀ x g, N.E x → Ops.mem g G → S.lt x g)
    (FN : ∀ x, Ops.mem x F → N.E x) : ∃ V₀ w, StaM N V₀ ∧ Ops.cp 1 V₀ = w ∧ Ops.ln w = Ops.ln G ∧ Inj w ∧ (∀ x, Ops.mem x w → ¬ S.E x) ∧
      (∀ x t, p1 V₀ x t ↔ ∃ g s, A1 S G F U g s ∧ x = rn G w g ∧ t = mp (rn G w) s) ∧
      (∀ x y, p2 V₀ x y ↔ ∃ g h, (Ops.mem g G ∧ Ops.mem h G ∧ S.R2 g h) ∧ x = rn G w g ∧ y = rn G w h) ∧ ∀ x y, px V₀ x y ↔ ∃ g, (Ops.mem x F ∧ Ops.mem g G ∧ S.R2 x g) ∧ y = rn G w g := by
  obtain ⟨z₀, -⟩ := (mem_ex (M := M)).1
  obtain ⟨d, -, hd⟩ := Fr z₀
  have dN : ¬ N.E d := fun g => hd (h.sub _ g)
  let S1 : Sr (Num M) := { S with G := N.G }
  have g1 : GdM S1 := by
    refine ⟨⟨hS.laws.s1, hS.laws.s2, hS.laws.btw, hS.laws.sub, hS.laws.tr1, hS.laws.tr2, hS.laws.mix⟩, ⟨hS.lin.s, hS.lin.irr, hS.lin.tr, hS.lin.tot⟩, fun c hc => h.sub _ (hN.gE _ hc),
      fun c l hc hl k => hS.g1 _ _ ((h.g _ (hN.gE _ hc)).2 hc) hl k, fun c g hg k => ?_⟩
    have gE := hN.gE _ hg
    have cE := (hN.lin.s _ _ ((h.lt _ _ gE).1 (LL_sg.1 (hS.laws.s1 _ _ k).2.2))).1
    exact (h.g _ cE).1 (hS.g2 _ _ ((h.g _ gE).2 hg) k)
  have hC := hi_C hN dN
  have tc : TopC S1 (Hi N) d := ⟨hd, fun x hx => hx.1, fun x y k hy => hC.t2 _ _ ((h.r2 _ _ (hN.gE _ hy.1)).1 k) hy, fun x y hx hy k =>
    (h.r2 _ _ (hN.gE _ hy)).2 (hC.t3 _ _ hx hy ((h.lt _ _ (hN.gE _ hy)).1 k))⟩
  have hT := top_M g1 tc
  have hT' := top_M hN hC
  have dS1 : DnS S1 := ⟨hDS.E, hDS.lt, hDS.R1, hDS.R2, hDN.G⟩
  have dK := dS1.top (dn_hi hDN) d
  -- new names
  obtain ⟨w, w1, w2, w3⟩ := new_ex (K := topS S1 (Hi N) d) dK.E (fun b => by
    obtain ⟨c, c1, c2⟩ := mx_ex b d
    obtain ⟨x, x1, x2⟩ := Fr c
    exact ⟨x, lt_tr _ _ _ c1 x1, fun g => g.elim x2 fun e => num_irr _ (lt_tr _ _ _ (e ▸ x1) c2)⟩) (Ops.ln G)
  have dat : Dat (topS S1 (Hi N) d) d G w F fun _ => False := by
    refine ⟨.inr rfl, fun i j hij hj => .inl (so i j hij hj), fun g hg => .inl (GS g hg).1, w1, w2, w3, fun x hx => .inr ⟨h.sub _ (FN x hx), rfl⟩, fun x g hx hg => .inl (up x g (FN x hx) hg),
      fun x g hx hg k => ?_, fun _ _ _ _ k => k.elim, fun _ _ _ k => k.elim, fun _ _ _ _ _ _ _ _ _ k => k.elim⟩
    have k : S.R2 x g := k.elim id fun k => absurd (k.1 ▸ (GS g hg).1) hd
    refine .inr ⟨rfl, ?_, fun y hy q => ?_⟩
    · by_contra hG
      have p := h.out x _ (FN x hx) hG (hS.laws.sub _ _ k)
      obtain ⟨z, h1, h2, h3⟩ := hd_sg g
      exact (GS g hg).2 (h3 ▸ p.1 z h2)
    · have yE := hN.gE _ hy
      exact (h.r2 _ _ yE).1 (hS.laws.mix _ _ _ k (hS.g1 _ _ ((h.g _ yE).2 hy) (PT_sg (GS g hg).1) (LL_sg.2 (up y g yE hg))) ((h.lt _ _ yE).2 q))
  obtain ⟨V₀, hV⟩ := task_ex (w := w) (m := fun _ => False) dK (Dn.congr (show Dn₁ fun x : Num M => ¬ x = x by dn) fun d => ⟨fun k => k rfl, False.elim⟩) (dat.gi hT.lin) d F U
  have hO := task_ok hT.laws hT.lin dat hV
  have giG := dat.gi hT.lin
  have r1 : ∀ g s, Ops.mem g G → (∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) → ((topS S1 (Hi N) d).R1 g s ↔ S.R1 g s) := fun g s hg hs => by
    refine ⟨fun k => k.elim id fun k => ?_, .inl⟩
    obtain ⟨z, -, h2, h3⟩ := k.2.1
    have : S.E d := h3 ▸ (hs z h2).elim (fun q => h.sub _ (FN _ q)) fun q => (GS _ q).1
    exact absurd this hd
  have r2 : ∀ x g, Ops.mem g G → ((topS S1 (Hi N) d).R2 x g ↔ S.R2 x g) := fun x g hg => ⟨fun k => k.elim id fun k => absurd (k.1 ▸ (GS g hg).1) hd, .inl⟩
  have t1 : ∀ x t, p1 V₀ x t ↔ ∃ g s, A1 S G F U g s ∧ x = rn G w g ∧ t = mp (rn G w) s := fun x t => (hV.t1 x t).trans (exists_congr fun g => exists_congr fun s =>
    and_congr_left fun _ => and_congr_right fun hg => and_congr_right fun _ => and_congr_right fun hs => r1 g s hg hs)
  have mu0 : ∀ x, ¬ mu V₀ x := fun x hx => by obtain ⟨g, ⟨-, k⟩, -⟩ := (hV.tm _).1 hx; exact k
  refine ⟨V₀, w, ⟨by rw [hV.c0]; exact dN, ?_, mu0⟩, hV.c1, w1, w3, fun x hx g => w2 x hx (.inl g), t1, fun x y => (hV.t2 x y).trans (exists_congr fun g => exists_congr fun g' =>
    and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun hg' => r2 g g' hg'), fun x y => (hV.tx x y).trans (exists_congr fun g => and_congr_left fun _ =>
    and_congr_right fun _ => and_congr_right fun hg => r2 x g hg)⟩
  rw [hV.c0]
  have h1 : SubM N S1 := ⟨h.sub, h.lt, h.r1, h.r2, fun _ _ => Iff.rfl, fun x l hx hg k => h.out x l hx hg k⟩
  refine ok_part hN g1.laws hT.lin h1 hd hO hV.c0 (fun x hx => hN.gE _ hx.1) (fun x t i q hi => ?_) mu0 hT'.lin
  obtain ⟨g, s, k, rfl, rfl⟩ := (t1 _ _).1 q
  have dr : Dt₁ (rn G w) := dt_rn giG
  rw [mp_ln dr] at hi
  rw [mp_gt dr _ hi]
  rcases k.2.2.1 i hi with q | q
  · rw [rn_F hT.lin dat q]; exact .inl (FN _ q)
  · exact .inr (nwG hT.lin dat hV q)

#print axioms fr_sub
#print axioms ok_part
#print axioms sta_ex
end QiOutside

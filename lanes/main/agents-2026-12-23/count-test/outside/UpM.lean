import FreeReflM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Upward reflection from a point of N to a new point** (compare `cof_full`, `free_up_old`). The finitely many full templates of the library are replaced by `pig`: finitely
many facts are decided one after the other, each for cofinally many copies. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f g : Num M → Num M} {V₀ W Q F G B d x y l t w w' τ n m j a b c nm H : Num M}

/-! ### 1. Copies that agree on finitely many facts -/

theorem pig_c {C Φ : Num M → Num M → Prop} {Sc : Num M → Prop} (dC : Dn₂ C) (dP : Dn₂ Φ) (dS : Dn₁ Sc) (h0 : ∃ H, Sc H)
    (hj : ∀ H H', Sc H → Sc H' → ∃ K, Sc K ∧ ∀ y, C K y → C H y ∧ C H' y) (hc : ∀ H, Sc H → ∃ y, C H y) (k : Num M) :
    ∃ d H0, Sc H0 ∧ (∀ H, Sc H → ∃ y, C H y ∧ ∀ e, Ops.mem e d → Φ y e) ∧ ∀ y, C H0 y → (∀ e, Ops.mem e d → Φ y e) → ∀ e, below e k → Φ y e → Ops.mem e d := by
  have dm := dn_mem (M := M)
  have a3 : Dn₂ (M := M) below := dn_below
  refine Dn₁.ind (R := fun k => ∃ d H0, Sc H0 ∧ (∀ H, Sc H → ∃ y, C H y ∧ ∀ e, Ops.mem e d → Φ y e) ∧ ∀ y, C H0 y → (∀ e, Ops.mem e d → Φ y e) → ∀ e, below e k → Φ y e → Ops.mem e d)
    (by dn) ?_ ?_ k
  · obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
    obtain ⟨H, hH⟩ := h0
    exact ⟨o, H, hH, fun H hH => (hc H hH).imp fun y hy => ⟨hy, fun e he => absurd he (ho e)⟩, fun y _ _ e he => absurd he (not_below_zero _)⟩
  · rintro k ⟨d, H0, h1, h2, h3⟩
    by_cases q : ∀ H, Sc H → ∃ y, C H y ∧ (∀ e, Ops.mem e d → Φ y e) ∧ Φ y k
    · obtain ⟨d', hd'⟩ := mem_ex.2 d k
      refine ⟨d', H0, h1, fun H hH => ?_, fun y hy hd e he p => ?_⟩
      · obtain ⟨y, y1, y2, y3⟩ := q H hH
        exact ⟨y, y1, fun e he => ((hd' e).1 he).elim (y2 e) fun g => g ▸ y3⟩
      · rcases below_succ.1 he with g | g
        · exact (hd' e).2 (.inl (h3 y hy (fun e he => hd e ((hd' e).2 (.inl he))) e g p))
        · exact (hd' e).2 (.inr g)
    · push Not at q
      obtain ⟨H1, q1, q2⟩ := q
      obtain ⟨K, k1, k2⟩ := hj H0 H1 h1 q1
      refine ⟨d, K, k1, h2, fun y hy hd e he p => ?_⟩
      rcases below_succ.1 he with g | g
      · exact h3 y (k2 y hy).1 hd e g p
      · exact absurd (g ▸ p) (q2 y (k2 y hy).2 hd)

/-- **There is a copy y above H₁ such that cofinally many copies have all facts below k that y has.** -/
theorem pig {C Φ : Num M → Num M → Prop} {Sc : Num M → Prop} (dC : Dn₂ C) (dP : Dn₂ Φ) (dS : Dn₁ Sc)
    (hj : ∀ H H', Sc H → Sc H' → ∃ K, Sc K ∧ ∀ y, C K y → C H y ∧ C H' y) (hc : ∀ H, Sc H → ∃ y, C H y) (k : Num M) {H₁ : Num M} (h1 : Sc H₁) :
    ∃ y, C H₁ y ∧ ∀ H, Sc H → ∃ y', C H y' ∧ ∀ e, below e k → Φ y e → Φ y' e := by
  obtain ⟨d, H0, a1, a2, a3⟩ := pig_c dC dP dS ⟨_, h1⟩ hj hc k
  obtain ⟨K, k1, k2⟩ := hj _ _ h1 a1
  obtain ⟨y, y1, y2⟩ := a2 K k1
  exact ⟨y, (k2 y y1).1, fun H hH => (a2 H hH).imp fun y' h => ⟨h.1, fun e he p => h.2 e (a3 y (k2 y y1).2 y2 e he p)⟩⟩

/-! ### 2. Copies as numbers -/

theorem mp_cong (hf : Dt₁ f) (hg : Dt₁ g) (h : ∀ i, below i (Ops.ln l) → f (Ops.gt l i) = g (Ops.gt l i)) : mp f l = mp g l :=
  mp_eq hf _ _ (mp_ln hg _) fun i hi => (mp_gt hg _ hi).trans (h i hi).symm
theorem rn_mp (gi : Inj G) (hf : Dt₁ f) (h : Ops.mem x G) : rn G (mp f G) x = f x := by
  obtain ⟨i, h1, rfl⟩ := (mem_pl _ _).1 h
  rw [rn_new gi h1, mp_gt hf _ h1]

/-- The names of τ are a copy of W in N below c and above H. -/
def CN (N : Sr (Num M)) (W c H τ : Num M) : Prop :=
  Ops.cp 1 τ = Ops.cp 1 W ∧ Ops.ln (Ops.cp 5 τ) = Ops.ln (Ops.cp 1 W) ∧ (∀ x x', nw W x → Rn τ x x' → N.E x' ∧ N.lt x' c ∧ ∀ h, Ops.mem h H → N.lt h x') ∧
  (∀ x y x' y', ql W x y → Rn τ x x' → Rn τ y y' → N.lt x' y') ∧ (∀ x t x' t', p1 W x t → Rn τ x x' → Img τ t t' → N.R1 x' t') ∧
  (∀ x y x' y', p2 W x y → Rn τ x x' → Rn τ y y' → N.R2 x' y') ∧ ∀ x y x' y', px W x y → Rn τ x x' → Rn τ y y' → N.R2 x' y'
/-- The fact number e holds for τ. -/
def Fa (N : Sr (Num M)) (τ e : Num M) : Prop :=
  ∃ x u s, e = Ops.pr (Ops.pr x u) s ∧ ((s = zero M ∧ ∀ x' t', Rn τ x x' → Img τ u t' → N.R1 x' t') ∨ (¬ s = zero M ∧ ∀ x' y', Rn τ x x' → Rn τ u y' → N.R2 x' y'))

section dn
theorem dn_CN (hN : DnS N) (W c : Num M) : Dn₂ (CN N W c) := by
  have a' := dt_ln (M := M); have r := dn_rn (M := M); have r' := dn_img (M := M); have a4 := dn_mem (M := M); have a5 := dt_pr (M := M)
  have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  have c1 := dt_cp (M := M) 1; have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4; have c5 := dt_cp (M := M) 5
  obtain ⟨n1, n2, n3, n4, -⟩ := hN
  have q0 : Dn₂ (nw (α := Num M)) := by show Dn₂ fun V x : Num M => nw V x; unfold nw; dn
  have q1 : Dn₃ (ql (α := Num M)) := by show Dn₃ fun V x y : Num M => ql V x y; unfold ql; dn
  have q2 : Dn₃ (p1 (α := Num M)) := by show Dn₃ fun V x t : Num M => p1 V x t; unfold p1; dn
  have q3 : Dn₃ (p2 (α := Num M)) := by show Dn₃ fun V x t : Num M => p2 V x t; unfold p2; dn
  have q4 : Dn₃ (px (α := Num M)) := by show Dn₃ fun V x t : Num M => px V x t; unfold px; dn
  show Dn₂ fun H τ => CN N W c H τ
  unfold CN
  refine .and (by dn) (.and (by dn) (.and (by dn) (.and ?_ (.and ?_ (.and ?_ ?_))))) <;> dn
theorem dn_Fa (hN : DnS N) : Dn₂ (Fa N) := by
  have r := dn_rn (M := M); have r' := dn_img (M := M); have a5 := dt_pr (M := M)
  obtain ⟨-, -, n3, n4, -⟩ := hN
  show Dn₂ fun τ e => Fa N τ e
  unfold Fa; dn
end dn

/-- The closure of N: x is below c in relation 2 if it is below points cofinal in c. -/
def G3 (N : Sr (Num M)) : Prop := ∀ c x, N.G c → (∀ H, (∀ h, Ops.mem h H → N.lt h c) → ∃ y, N.R2 x y ∧ N.lt y c ∧ ∀ h, Ops.mem h H → N.lt h y) → N.R2 x c

theorem CN.rl (h : CN N W c H τ) (gi : Inj (Ops.cp 1 W)) (hT : Tw W) :
    Rl N W (rn (Ops.cp 1 W) (Ops.cp 5 τ)) ∧ ∀ x, nw W x → N.lt (rn (Ops.cp 1 W) (Ops.cp 5 τ) x) c ∧ ∀ h, Ops.mem h H → N.lt h (rn (Ops.cp 1 W) (Ops.cp 5 τ) x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have gi' : Inj (Ops.cp 1 τ) := by rw [h1]; exact gi
  have R : ∀ x, Rn τ x (rn (Ops.cp 1 W) (Ops.cp 5 τ) x) := fun x => (Rn_iff gi').2 (by rw [h1])
  have I : ∀ t, Img τ t (mp (rn (Ops.cp 1 W) (Ops.cp 5 τ)) t) := fun t => (Img_iff gi').2 (by rw [h1])
  exact ⟨⟨fun x hx => (h3 _ _ hx (R x)).1, fun x y k => h4 _ _ _ _ k (R x) (R y), fun x t k => h5 _ _ _ _ k (R x) (I t), fun x y k => h6 _ _ _ _ k (R x) (R y),
    fun x y k => h7 _ _ _ _ k (R x) (R y), fun x k => rn_old k.1⟩, fun x hx => (h3 _ _ hx (R x)).2⟩

theorem CN.of (hT : Tw W) (gi : Inj (Ops.cp 1 W)) (hf : Dt₁ f) (r : Rl N W f) (hb : ∀ x, nw W x → N.lt (f x) c ∧ ∀ h, Ops.mem h H → N.lt h (f x)) (h1 : Ops.cp 1 τ = Ops.cp 1 W)
    (h5 : Ops.cp 5 τ = mp f (Ops.cp 1 W)) : CN N W c H τ := by
  have gi' : Inj (Ops.cp 1 τ) := by rw [h1]; exact gi
  have R : ∀ x x', (nw W x ∨ Pm W x) → Rn τ x x' → x' = f x := fun x x' hx k => by
    have k := (Rn_iff gi').1 k
    rw [h1, h5] at k
    rcases hx with hx | hx
    · rw [k, rn_mp gi hf hx]
    · rw [k, rn_old hx.1, r.fx _ hx]
  have dr : Dt₁ (rn (Ops.cp 1 W) (mp f (Ops.cp 1 W))) := dt_rn gi
  refine ⟨h1, by rw [h5, mp_ln hf], fun x x' hx k => ?_, fun x y x' y' k k1 k2 => ?_, fun x t x' t' k k1 k2 => ?_, fun x y x' y' k k1 k2 => ?_, fun x y x' y' k k1 k2 => ?_⟩
  · rw [R x x' (.inl hx) k]; exact ⟨r.E x hx, hb x hx⟩
  · rw [R x x' (.inl (ql_mem' k).1) k1, R y y' (.inl (ql_mem' k).2) k2]; exact r.lt _ _ k
  · have k2 := (Img_iff gi').1 k2
    rw [h1, h5] at k2
    rw [R x x' (.inl (hT.w1 _ _ k)) k1, k2]
    have e : mp (rn (Ops.cp 1 W) (mp f (Ops.cp 1 W))) t = mp f t := mp_cong dr hf fun i hi => by
      by_cases g : nw W (Ops.gt t i)
      · exact rn_mp gi hf g
      · have p : Pm W (Ops.gt t i) := ⟨g, .inr ⟨x, t, i, k, hi, rfl⟩⟩
        rw [rn_old g, r.fx _ p]
    rw [e]; exact r.r1 _ _ k
  · rw [R x x' (.inl (hT.w2 _ _ k).1) k1, R y y' (.inl (hT.w2 _ _ k).2) k2]; exact r.r2 _ _ k
  · rw [R x x' (.inr ⟨(hT.wx _ _ k).1, .inl ⟨y, k⟩⟩) k1, R y y' (.inl (hT.wx _ _ k).2) k2]; exact r.rx _ _ k

/-! ### 3. Upward reflection from N -/

section
variable (h : Run N V₀ V) (h3 : G3 N)
include h h3

theorem fr_up_old (hc : N.E c) (nb : ¬ N.E b) (hcb : (frS N V).R2 c b) : Up (frS N V) c b := by
  intro W hT hP hco H hH
  have hI := h.invF
  have LN := h.gd.lin
  obtain ⟨-, bE, cb⟩ := hI.laws.s2 _ _ hcb
  have cG : N.G c := hI.ng c b hc bE nb (hI.laws.sub _ _ hcb)
  obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
  -- all that is below c lies in N
  have low : ∀ x, (frS N V).lt x c → N.lt x c := fun x k => (hI.lt _ _ hc).1 k
  have lowE : ∀ x, (frS N V).lt x c → N.E x := fun x k => (LN.s _ _ (low x k)).1
  obtain ⟨F, hF⟩ := pm_ex W
  have FE : ∀ x, Pm W x → N.lt x c := fun x hx => low x (hP x hx)
  have gi : Inj (Ops.cp 1 W) := fun i j hij hj e => by
    obtain ⟨f, hf, r, -⟩ := hco o fun x hx => absurd hx (ho x)
    have := r.lt _ _ ⟨i, j, hij, hj, rfl, rfl⟩
    rw [e] at this; exact hI.lin.irr _ this
  -- copies in the extension below c are copies in N
  have toN : ∀ f, Dt₁ f → Rl (frS N V) W f → (∀ x, nw W x → (frS N V).lt (f x) c) → Rl N W f := by
    intro f hf r hb
    have eN : ∀ x, nw W x → N.E (f x) := fun x hx => lowE _ (hb x hx)
    refine ⟨eN, fun x y k => (hI.lt _ _ (eN _ (ql_mem' k).2)).1 (r.lt _ _ k), fun x t k => ?_, fun x y k => (hI.a2 _ _ (eN _ (hT.w2 _ _ k).2)).1 (r.r2 _ _ k),
      fun x y k => (hI.a2 _ _ (eN _ (hT.wx _ _ k).2)).1 (r.rx _ _ k), r.fx⟩
    have g := r.r1 _ _ k
    have pt := (hI.laws.s1 _ _ g).2.1
    have E : ∀ i, below i (Ops.ln (mp f t)) → N.E (Ops.gt (mp f t) i) := fun i hi => by
      rw [mp_ln hf] at hi; rw [mp_gt hf _ hi]
      by_cases g : nw W (Ops.gt t i)
      · exact eN _ g
      · have p : Pm W (Ops.gt t i) := ⟨g, .inr ⟨x, t, i, k, hi, rfl⟩⟩
        rw [r.fx _ p]; exact (LN.s _ _ (FE _ p)).1
    exact (hI.a1 _ _ (eN _ (hT.w1 _ _ k)) ⟨E, fun i j hj hij => (pt.2 i j hj hij).imp_right (hI.lt _ _ (E i (lt_tr _ _ _ hij hj))).1⟩).1 g
  -- copies as numbers
  let Sc : Num M → Prop := fun H => ∀ h, Ops.mem h H → N.lt h c
  have dS : Dn₁ Sc := by
    have n2 := h.dN.lt; have a4 := dn_mem (M := M)
    show Dn₁ fun H => ∀ h, Ops.mem h H → N.lt h c; dn
  have hj : ∀ H H', Sc H → Sc H' → ∃ K, Sc K ∧ ∀ y, CN N W c K y → CN N W c H y ∧ CN N W c H' y := fun H H' k k' => by
    obtain ⟨K, hK⟩ := uni_ex H H'
    exact ⟨K, fun x hx => ((hK x).1 hx).elim (k x) (k' x), fun y ⟨a1, a2, a3, a4⟩ =>
      ⟨⟨a1, a2, fun x x' p q => ⟨(a3 x x' p q).1, (a3 x x' p q).2.1, fun h hh => (a3 x x' p q).2.2 h ((hK h).2 (.inl hh))⟩, a4⟩,
        ⟨a1, a2, fun x x' p q => ⟨(a3 x x' p q).1, (a3 x x' p q).2.1, fun h hh => (a3 x x' p q).2.2 h ((hK h).2 (.inr hh))⟩, a4⟩⟩⟩
  have hcN : ∀ H, Sc H → ∃ y, CN N W c H y := fun H hH => by
    obtain ⟨f, hf, r, k⟩ := hco H fun x hx => (hI.lt _ _ hc).2 (hH x hx)
    have r' := toN f hf r fun x hx => (k x hx).1
    obtain ⟨τ, -, t1, -, -, -, t5⟩ := mk6 o (Ops.cp 1 W) o o o (mp f (Ops.cp 1 W))
    exact ⟨τ, .of hT gi hf r' (fun x hx => ⟨low _ (k x hx).1, fun y hy => (hI.lt _ _ (r'.E x hx)).1 ((k x hx).2 y hy)⟩) t1 t5⟩
  -- a bound for the facts
  obtain ⟨U₀, hU₀⟩ := tg_ex W
  obtain ⟨b1, hb1⟩ := bd_m F
  obtain ⟨b2, hb2⟩ := bd_l (Ops.cp 1 W)
  obtain ⟨b3, hb3⟩ := bd_m U₀
  obtain ⟨B, B1, B2, B3, B4⟩ := bd4 b1 b2 b3 (succ (zero M))
  obtain ⟨B', hB'⟩ := pr_bd B
  obtain ⟨B'', B5, B6⟩ := mx_ex B' B
  obtain ⟨k, hk⟩ := pr_bd B''
  have fB : ∀ x u s, below x B → below u B → below s B → below (Ops.pr (Ops.pr x u) s) k := fun x u s k1 k2 k3 => hk _ _ (lt_tr _ _ _ (hB' _ _ k1 k2) B5) (lt_tr _ _ _ k3 B6)
  have Bz : below (zero M) B := lt_tr _ _ _ (below_succ.2 (.inr rfl)) B4
  have Bn : ∀ x, nw W x → below (Ops.sg x) B := fun x hx => by obtain ⟨i, i1, rfl⟩ := (mem_pl _ _).1 hx; exact lt_tr _ _ _ (hb2 i i1) B2
  have Bn' : ∀ x, nw W x → below x B := fun x hx => lt_tr _ _ _ (lt_sg _) (Bn x hx)
  obtain ⟨τ₀, c0, c1⟩ := pig (dn_CN h.dN W c) (dn_Fa h.dN) dS hj hcN k (H₁ := F) fun x hx => FE x ((hF x).1 hx)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = rn (Ops.cp 1 W) (Ops.cp 5 τ₀) := ⟨_, rfl⟩
  obtain ⟨rN, bN⟩ := c0.rl gi hT
  rw [← hθ] at rN bN
  have dθ : Dt₁ θ := by rw [hθ]; exact dt_rn gi
  have nθ : ∀ x, nw W x → N.E (θ x) := rN.E
  -- the realization in the extension
  have rF : Rl (frS N V) W θ := by
    refine ⟨fun x hx => hI.E _ (nθ x hx), fun x y k => (hI.lt _ _ (nθ _ (ql_mem' k).2)).2 (rN.lt _ _ k), fun x t k => ?_, fun x y k => (hI.a2 _ _ (nθ _ (hT.w2 _ _ k).2)).2 (rN.r2 _ _ k),
      fun x y k => (hI.a2 _ _ (nθ _ (hT.wx _ _ k).2)).2 (rN.rx _ _ k), rN.fx⟩
    have g := rN.r1 _ _ k
    exact (hI.a1 _ _ (nθ _ (hT.w1 _ _ k)) (h.gd.laws.s1 _ _ g).2.1).2 g
  obtain ⟨B₀, hB₀⟩ := mem_ex.2 H b
  obtain ⟨μ, hμ⟩ := (mem_ex (M := M)).1
  have U := h.use (k₀ := zero M) (μ := μ) hT dθ rF (fun x => (hF x).2) (fun x hx => hI.E _ (LN.s _ _ (FE x ((hF x).1 hx))).1)
    (fun x hx => ((hB₀ x).1 hx).elim (fun hx => (hI.lin.s _ _ (hH x hx)).1) fun e => e ▸ bE) bE
  refine (U ?_).elim ?_
  rotate_left
  · rintro f' ⟨l1, l2, l3⟩
    exact ⟨f', l1, l2, fun x hx => ⟨(l3 x hx).1, fun y hy => (l3 x hx).2.1 y ((hB₀ y).2 (.inl hy)) (hH y hy)⟩⟩
  intro n hn _ F' d' gE t t1 so t3 t0 t2 t4
  have I := h.inv n
  have sN : ∀ i j, Ops.lt i j → Ops.lt j (Ops.ln (Ops.cp 1 t)) → N.lt (Ops.gt (Ops.cp 1 t) i) (Ops.gt (Ops.cp 1 t) j) := fun i j hij hj => by
    obtain ⟨y, h1, h2⟩ := (t1 _).1 ((mem_pl _ _).2 ⟨j, hj, rfl⟩)
    exact (I.lt _ _ (h2 ▸ nθ y h1)).1 (so i j hij hj)
  have giG : Inj (Ops.cp 1 t) := fun i j hij hj e => LN.irr _ (e ▸ sN i j hij hj)
  -- order between the images
  have ord : ∀ x y, nw W x → nw W y → N.lt (θ x) (θ y) → ql W x y := fun x y hx hy k => by
    obtain ⟨i, i1, rfl⟩ := (mem_pl _ _).1 hx
    obtain ⟨j, j1, rfl⟩ := (mem_pl _ _).1 hy
    rcases num_tri i j with g | g | g
    · exact ⟨i, j, g, j1, rfl, rfl⟩
    · exact absurd (g ▸ k) (LN.irr _)
    · exact absurd (LN.tr _ _ _ k (rN.lt _ _ ⟨j, i, g, i1, rfl, rfl⟩)) (LN.irr _)
  have θi : ∀ x y, nw W x → nw W y → θ x = θ y → x = y := fun x y hx hy e => by
    obtain ⟨i, i1, rfl⟩ := (mem_pl _ _).1 hx
    obtain ⟨j, j1, rfl⟩ := (mem_pl _ _).1 hy
    rcases num_tri i j with g | g | g
    · exact absurd (e ▸ rN.lt _ _ ⟨i, j, g, j1, rfl, rfl⟩) (LN.irr _)
    · rw [g]
    · exact absurd (e ▸ rN.lt _ _ ⟨j, i, g, i1, rfl, rfl⟩) (LN.irr _)
  have w0 : Inj (Ops.cp 5 τ₀) := fun i j hij hj e => by
    have hj : below j (Ops.ln (Ops.cp 1 W)) := by rw [← c0.2.1]; exact hj
    have hi := lt_tr _ _ _ hij hj
    refine gi i j hij hj (θi _ _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩) ((mem_pl _ _).2 ⟨j, hj, rfl⟩) ?_)
    rw [hθ, rn_new gi hi, rn_new gi hj]; exact e
  -- every copy with the facts of τ₀ gives a copy of the data t
  have cp : ∀ H, Sc H → ∃ θ' : Num M → Num M, (∀ x, nw W x → N.lt (θ' x) c ∧ ∀ h, Ops.mem h H → N.lt h (θ' x)) ∧ (∀ x, ¬ nw W x → θ' x = x) ∧
      (∀ x y, nw W x → (Ops.mem y F ∨ nw W y) → N.R2 (θ y) (θ x) → N.R2 (θ' y) (θ' x)) ∧ ∃ τ, Cmp t τ ∧ KpR N τ ∧
      ∀ i, Ops.lt i (Ops.ln (Ops.cp 1 τ)) → N.lt (Ops.gt (Ops.cp 5 τ) i) c ∧ ∀ h, Ops.mem h H → N.lt h (Ops.gt (Ops.cp 5 τ) i) := by
    intro H hH
    obtain ⟨τ₁, d0, d1⟩ := c1 H hH
    obtain ⟨r1, b1⟩ := d0.rl gi hT
    obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = rn (Ops.cp 1 W) (Ops.cp 5 τ₁) := ⟨_, rfl⟩
    rw [← hθ'] at r1 b1
    have dθ' : Dt₁ θ' := by rw [hθ']; exact dt_rn gi
    have R0 : ∀ x x', Rn τ₀ x x' ↔ x' = θ x := fun x x' => by rw [Rn_iff (by rw [c0.1]; exact gi), c0.1, hθ]
    have R1 : ∀ x x', Rn τ₁ x x' ↔ x' = θ' x := fun x x' => by rw [Rn_iff (by rw [d0.1]; exact gi), d0.1, hθ']
    have I0 : ∀ x x', Img τ₀ x x' ↔ x' = mp θ x := fun x x' => by rw [Img_iff (by rw [c0.1]; exact gi), c0.1, hθ]
    have I1 : ∀ x x', Img τ₁ x x' ↔ x' = mp θ' x := fun x x' => by rw [Img_iff (by rw [d0.1]; exact gi), d0.1, hθ']
    have f1 : ∀ x u, nw W x → below u B → N.R1 (θ x) (mp θ u) → N.R1 (θ' x) (mp θ' u) := fun x u hx hu k => by
      obtain ⟨x₁, u₁, s, e, g⟩ := d1 _ (fB x u _ (Bn' x hx) hu Bz) ⟨x, u, zero M, rfl, .inl ⟨rfl, fun x' t' p q => by rw [(R0 _ _).1 p, (I0 _ _).1 q]; exact k⟩⟩
      obtain ⟨e1, rfl⟩ := pr_inj _ _ _ _ e
      obtain ⟨rfl, rfl⟩ := pr_inj _ _ _ _ e1
      rcases g with ⟨-, g⟩ | ⟨g, -⟩
      · exact g _ _ ((R1 _ _).2 rfl) ((I1 _ _).2 rfl)
      · exact absurd rfl g
    have f2 : ∀ x y, nw W x → (Ops.mem y F ∨ nw W y) → N.R2 (θ y) (θ x) → N.R2 (θ' y) (θ' x) := fun x y hx hy k => by
      have nz : ¬ succ (zero M) = zero M := fun e => not_below_zero _ (e ▸ (below_succ.2 (.inr rfl) : below (zero M) (succ (zero M))))
      obtain ⟨x₁, u₁, s, e, g⟩ := d1 _ (fB y x _ (hy.elim (fun hy => lt_tr _ _ _ (hb1 _ hy) B1) (Bn' y)) (Bn' x hx) B4)
        ⟨y, x, succ (zero M), rfl, .inr ⟨nz, fun x' t' p q => by rw [(R0 _ _).1 p, (R0 _ _).1 q]; exact k⟩⟩
      obtain ⟨e1, rfl⟩ := pr_inj _ _ _ _ e
      obtain ⟨rfl, rfl⟩ := pr_inj _ _ _ _ e1
      rcases g with ⟨g, -⟩ | ⟨-, g⟩
      · exact absurd g nz
      · exact g _ _ ((R1 _ _).2 rfl) ((R1 _ _).2 rfl)
    have ox : ∀ x, ¬ nw W x → θ' x = x := fun x hx => by rw [hθ']; exact rn_old hx
    have ox0 : ∀ x, ¬ nw W x → θ x = x := fun x hx => by rw [hθ]; exact rn_old hx
    -- from the points θ x to the points θ' x
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rn (Ops.cp 5 τ₀) (Ops.cp 5 τ₁) := ⟨_, rfl⟩
    have dρ : Dt₁ ρ := by rw [hρ]; exact dt_rn w0
    have ρn : ∀ x, nw W x → ρ (θ x) = θ' x := fun x hx => by
      obtain ⟨i, i1, rfl⟩ := (mem_pl _ _).1 hx
      rw [hθ, hθ', rn_new gi i1, rn_new gi i1, hρ, rn_new w0 (by rw [c0.2.1]; exact i1)]
    obtain ⟨τ, s0, s1, s2, s3, s4, s5⟩ := mk6 (Ops.cp 0 t) (Ops.cp 1 t) (Ops.cp 2 t) (Ops.cp 3 t) (Ops.cp 4 t) (mp ρ (Ops.cp 1 t))
    have giτ : Inj (Ops.cp 1 τ) := by rw [s1]; exact giG
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = rn (Ops.cp 1 t) (mp ρ (Ops.cp 1 t)) := ⟨_, rfl⟩
    have dσ : Dt₁ σ := by rw [hσ]; exact dt_rn giG
    have σn : ∀ x, nw W x → σ (θ x) = θ' x := fun x hx => by rw [hσ, rn_mp giG dρ ((t1 _).2 ⟨x, hx, rfl⟩), ρn x hx]
    have Fn : ∀ x, Ops.mem x F → ¬ nw W x := fun x hx => ((hF x).1 hx).1
    have σF : ∀ x, Ops.mem x F → σ x = x := fun x hx => by
      rw [hσ]; refine rn_old fun k => ?_
      obtain ⟨y, h1, h2⟩ := (t1 _).1 k
      exact LN.irr _ (h2 ▸ (bN y h1).2 x hx)
    have gG : ∀ i, Ops.lt i (Ops.ln (Ops.cp 1 t)) → ∃ x, nw W x ∧ θ x = Ops.gt (Ops.cp 1 t) i ∧ Ops.gt (Ops.cp 5 τ) i = θ' x := fun i hi => by
      obtain ⟨x, h1, h2⟩ := (t1 _).1 ((mem_pl _ _).2 ⟨i, hi, rfl⟩)
      exact ⟨x, h1, h2, by rw [s5, mp_gt dρ _ hi, ← h2, ρn x h1]⟩
    refine ⟨θ', b1, ox, f2, τ, ⟨s0, s1, s2, s3, s4⟩, ⟨by rw [s5, s1, mp_ln dρ], ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [s1]; intro i j hij hj
      obtain ⟨x, x1, x2, x3⟩ := gG i (lt_tr _ _ _ hij hj)
      obtain ⟨y, y1, y2, y3⟩ := gG j hj
      rw [x3, y3]
      exact r1.lt _ _ (ord x y x1 y1 (by rw [x2, y2]; exact sN i j hij hj))
    · rw [s1, s2, s3]; intro i s s' hi hs _ k1 k2
      obtain ⟨x, x1, x2, x3⟩ := gG i hi
      have k2 := (Img_iff giτ).1 k2
      rw [s1, s5, ← hσ] at k2
      rw [x3, k2]
      rw [← x2] at k1
      rcases hs with hs | ⟨g', hg', rfl⟩
      · obtain ⟨u, ⟨z, hz⟩, rfl⟩ := (t3 s).1 hs
        have e : mp σ (mp θ u) = mp θ' u := by
          rw [mp_mp dσ dθ (dt_comp dσ dθ)]
          refine mp_cong (dt_comp dσ dθ) dθ' fun i hi => ?_
          by_cases g : nw W (Ops.gt u i)
          · exact σn _ g
          · have p : Pm W (Ops.gt u i) := ⟨g, .inr ⟨z, u, i, hz, hi, rfl⟩⟩
            show σ (θ (Ops.gt u i)) = _
            rw [ox _ g, ox0 _ g, σF _ ((hF _).2 p)]
        rw [e]; exact f1 x u x1 (lt_tr _ _ _ (hb3 _ ((hU₀ u).2 ⟨z, hz⟩)) B3) k1
      · obtain ⟨y, y1, rfl⟩ := (t1 _).1 hg'
        rw [mp_sg dσ, σn y y1, ← mp_sg dθ']
        rw [← mp_sg dθ] at k1
        exact f1 x _ x1 (Bn y y1) k1
    · rw [s1]; intro i j hi hj k1
      obtain ⟨x, x1, x2, x3⟩ := gG i hi
      obtain ⟨y, y1, y2, y3⟩ := gG j hj
      rw [x3, y3]; rw [← x2, ← y2] at k1
      exact f2 y x y1 (.inr x1) k1
    · rw [s1, s2, t2]; intro x i hx hi k1
      obtain ⟨y, y1, y2, y3⟩ := gG i hi
      rw [y3]; rw [← y2, ← ox0 x (Fn x hx)] at k1
      have := f2 y x y1 (.inl hx) k1
      rwa [ox x (Fn x hx)] at this
    · rw [s1]; intro i hi
      obtain ⟨x, x1, x2, x3⟩ := gG i hi
      rw [x3]; exact b1 x x1
  refine ⟨⟨by rw [t0]; exact d', by rw [t0]; exact nb, so, fun g hg => by obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg; exact gE _ h1, fun x hx => ?_⟩,
    .inr (.inr (.inr ⟨c, cG, ?_, fun g hg => ?_, fun x hx => ?_, fun H hH => ?_, by rw [t4]; exact hμ⟩))⟩
  · rw [t2] at hx; rw [t0]
    exact I.up _ _ (LN.s _ _ (FE x ((hF x).1 hx))).1 d' nb
  · rw [t0]; exact (h.f2 d').1 hcb
  · obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg
    exact ⟨nθ y h1, (bN y h1).1⟩
  · rw [t2] at hx
    refine ⟨FE x ((hF x).1 hx), fun g hg => ?_⟩
    obtain ⟨y, h1, rfl⟩ := (t1 g).1 hg
    refine ⟨(bN y h1).2 x hx, fun k => h3 c x cG fun H hH => ?_⟩
    obtain ⟨θ', p1, p2, p3, -⟩ := cp H hH
    have nx := ((hF x).1 hx).1
    have ex : θ x = x := by rw [hθ]; exact rn_old nx
    have := p3 y x h1 (.inl hx) (by rw [ex]; exact k)
    rw [p2 x nx] at this
    exact ⟨_, this, p1 y h1⟩
  · obtain ⟨-, -, -, -, q⟩ := cp H hH
    exact q
end

#print axioms pig
#print axioms fr_up_old
end QiOutside

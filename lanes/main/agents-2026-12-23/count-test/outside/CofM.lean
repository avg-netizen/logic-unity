import TmplM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Copies cofinally below a point have a common complete template, in a model of ACA₀** (compare `cof_full`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N S S' : Sr (Num M)} {f g θ θ' : Num M → Num M} {V₀ W F G U A d w x y l t n m a b c h H H₀ : Num M}

/-- As `pig`, with "exactly the facts that y has". -/
theorem pig_iff {C Φ : Num M → Num M → Prop} {Sc : Num M → Prop} (dC : Dn₂ C) (dP : Dn₂ Φ) (dS : Dn₁ Sc)
    (hj : ∀ H H', Sc H → Sc H' → ∃ K, Sc K ∧ ∀ y, C K y → C H y ∧ C H' y) (hc : ∀ H, Sc H → ∃ y, C H y) (k : Num M) {H₁ : Num M} (h1 : Sc H₁) :
    ∃ y, C H₁ y ∧ ∀ H, Sc H → ∃ y', C H y' ∧ ∀ e, below e k → (Φ y e ↔ Φ y' e) := by
  obtain ⟨d, H0, a1, a2, a3⟩ := pig_c dC dP dS ⟨_, h1⟩ hj hc k
  obtain ⟨K, k1, k2⟩ := hj _ _ h1 a1
  obtain ⟨y, y1, y2⟩ := a2 K k1
  refine ⟨y, (k2 y y1).1, fun H hH => ?_⟩
  obtain ⟨K', l1, l2⟩ := hj _ _ hH a1
  obtain ⟨y', z1, z2⟩ := a2 K' l1
  exact ⟨y', (l2 y' z1).1, fun e he => ⟨fun p => z2 e (a3 y (k2 y y1).2 y2 e he p), fun p => y2 e (a3 y' (l2 y' z1).2 z2 e he p)⟩⟩

theorem rn_mp' (gi : Inj A) (hf : Dt₁ f) (gi' : Inj (mp f A)) (h : Ops.mem x A) : rn (mp f A) w (f x) = rn A w x := by
  obtain ⟨i, h1, rfl⟩ := (mem_pl _ _).1 h
  have h2 : below i (Ops.ln (mp f A)) := by rwa [mp_ln hf]
  have := rn_new (w := w) gi' h2
  rw [mp_gt hf _ h1] at this
  rw [this, rn_new gi h1]

/-- Two copies of the names A with the same facts have the same complete template. -/
theorem TkD.same (k : TkD S d (mp θ A) w F (mp (mp θ) U) V₀) (gA : Inj A) (dθ : Dt₁ θ) (dθ' : Dt₁ θ') (fx : ∀ x, ¬ Ops.mem x A → θ x = x) (fx' : ∀ x, ¬ Ops.mem x A → θ' x = x)
    (FA : ∀ x, Ops.mem x F → ¬ Ops.mem x A) (hU : ∀ u, Ops.mem u U → ∀ i, below i (Ops.ln u) → Ops.mem (Ops.gt u i) A ∨ Ops.mem (Ops.gt u i) F) (so : ∀ i j, below i j → below j (Ops.ln A) → S.lt (θ (Ops.gt A i)) (θ (Ops.gt A j))) (hL : LinS S)
    (so' : ∀ i j, below i j → below j (Ops.ln A) → S.lt (θ' (Ops.gt A i)) (θ' (Ops.gt A j))) (up : ∀ x y, Ops.mem x F → Ops.mem y A → S.lt x (θ' y)) (E' : ∀ x, Ops.mem x A → S.E (θ' x))
    (e1 : ∀ y u, Ops.mem y A → (Ops.mem u U ∨ ∃ y', Ops.mem y' A ∧ u = Ops.sg y') → (S.R1 (θ y) (mp θ u) ↔ S.R1 (θ' y) (mp θ' u)))
    (e2 : ∀ y x, Ops.mem y A → (Ops.mem x F ∨ Ops.mem x A) → (S.R2 (θ x) (θ y) ↔ S.R2 (θ' x) (θ' y))) : TkD S d (mp θ' A) w F (mp (mp θ') U) V₀ := by
  have mk : ∀ {ρ : Num M → Num M}, Dt₁ ρ → (∀ i j, below i j → below j (Ops.ln A) → S.lt (ρ (Ops.gt A i)) (ρ (Ops.gt A j))) →
      ∀ i j, below i j → below j (Ops.ln (mp ρ A)) → S.lt (Ops.gt (mp ρ A) i) (Ops.gt (mp ρ A) j) := fun dρ s i j hij hj => by
    rw [mp_ln dρ] at hj; rw [mp_gt dρ _ hj, mp_gt dρ _ (lt_tr _ _ _ hij hj)]; exact s i j hij hj
  have mi : ∀ {ρ : Num M → Num M}, Dt₁ ρ → (∀ i j, below i j → below j (Ops.ln A) → S.lt (ρ (Ops.gt A i)) (ρ (Ops.gt A j))) → Inj (mp ρ A) := fun dρ s i j hij hj e =>
    hL.irr _ (e ▸ mk dρ s i j hij hj)
  -- one direction, for both maps
  have half : ∀ {ρ σ : Num M → Num M}, Dt₁ ρ → Dt₁ σ → (∀ x, ¬ Ops.mem x A → ρ x = x) → (∀ x, ¬ Ops.mem x A → σ x = x) → (hρ : ∀ i j, below i j → below j (Ops.ln A) → S.lt (ρ (Ops.gt A i)) (ρ (Ops.gt A j))) →
      (hσ : ∀ i j, below i j → below j (Ops.ln A) → S.lt (σ (Ops.gt A i)) (σ (Ops.gt A j))) → (∀ x y, Ops.mem x F → Ops.mem y A → S.lt x (ρ y)) → (∀ x y, Ops.mem x F → Ops.mem y A → S.lt x (σ y)) →
      (∀ y u, Ops.mem y A → (Ops.mem u U ∨ ∃ y', Ops.mem y' A ∧ u = Ops.sg y') → S.R1 (ρ y) (mp ρ u) → S.R1 (σ y) (mp σ u)) →
      (∀ y x, Ops.mem y A → (Ops.mem x F ∨ Ops.mem x A) → S.R2 (ρ x) (ρ y) → S.R2 (σ x) (σ y)) →
      (∀ x t, (∃ g s, (Ops.mem g (mp ρ A) ∧ (Ops.mem s (mp (mp ρ) U) ∨ ∃ g', Ops.mem g' (mp ρ A) ∧ s = Ops.sg g') ∧ (∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) (mp ρ A)) ∧ S.R1 g s) ∧
          x = rn (mp ρ A) w g ∧ t = mp (rn (mp ρ A) w) s) →
        ∃ g s, (Ops.mem g (mp σ A) ∧ (Ops.mem s (mp (mp σ) U) ∨ ∃ g', Ops.mem g' (mp σ A) ∧ s = Ops.sg g') ∧ (∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) (mp σ A)) ∧ S.R1 g s) ∧
          x = rn (mp σ A) w g ∧ t = mp (rn (mp σ A) w) s) ∧
      (∀ x y, (∃ g h, (Ops.mem g (mp ρ A) ∧ Ops.mem h (mp ρ A) ∧ S.R2 g h) ∧ x = rn (mp ρ A) w g ∧ y = rn (mp ρ A) w h) →
        ∃ g h, (Ops.mem g (mp σ A) ∧ Ops.mem h (mp σ A) ∧ S.R2 g h) ∧ x = rn (mp σ A) w g ∧ y = rn (mp σ A) w h) ∧
      ∀ x y, (∃ g, (Ops.mem x F ∧ Ops.mem g (mp ρ A) ∧ S.R2 x g) ∧ y = rn (mp ρ A) w g) → ∃ g, (Ops.mem x F ∧ Ops.mem g (mp σ A) ∧ S.R2 x g) ∧ y = rn (mp σ A) w g := by
    intro ρ σ dρ dσ fρ fσ hρ hσ uρ uσ q1 q2
    have iρ := mi dρ hρ
    have iσ := mi dσ hσ
    have nm : ∀ {x}, Ops.mem x F → ¬ Ops.mem x (mp ρ A) ∧ ¬ Ops.mem x (mp σ A) := fun {x} hx => by
      constructor <;> intro k
      · obtain ⟨y, k1, k2⟩ := (im_iff dρ _ _).1 k; exact hL.irr _ (k2 ▸ uρ x y hx k1)
      · obtain ⟨y, k1, k2⟩ := (im_iff dσ _ _).1 k; exact hL.irr _ (k2 ▸ uσ x y hx k1)
    -- lists
    have ls : ∀ u,
        (∀ i, below i (Ops.ln u) → ¬ Ops.mem (Ops.gt u i) A → Ops.mem (Ops.gt u i) F) →
        (∀ i, below i (Ops.ln (mp σ u)) → Ops.mem (Ops.gt (mp σ u) i) F ∨ Ops.mem (Ops.gt (mp σ u) i) (mp σ A)) ∧ mp (rn (mp ρ A) w) (mp ρ u) = mp (rn (mp σ A) w) (mp σ u) := fun u hu => by
      have dr : Dt₁ (rn (mp ρ A) w) := dt_rn iρ
      have ds : Dt₁ (rn (mp σ A) w) := dt_rn iσ
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [mp_ln dσ] at hi; rw [mp_gt dσ _ hi]
        by_cases q : Ops.mem (Ops.gt u i) A
        · exact .inr (mem_im dσ _ _ q)
        · rw [fσ _ q]; exact .inl (hu i hi q)
      · rw [mp_mp dr dρ (dt_comp dr dρ), mp_mp ds dσ (dt_comp ds dσ)]
        refine mp_cong (dt_comp dr dρ) (dt_comp ds dσ) fun i hi => ?_
        show rn (mp ρ A) w (ρ _) = rn (mp σ A) w (σ _)
        by_cases q : Ops.mem (Ops.gt u i) A
        · rw [rn_mp' gA dρ iρ q, rn_mp' gA dσ iσ q]
        · have p := nm (hu i hi q)
          rw [fρ _ q, fσ _ q, rn_old p.1, rn_old p.2]
    refine ⟨?_, ?_, ?_⟩
    · rintro x t ⟨g, s, ⟨hg, hs, hs', r⟩, rfl, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (im_iff dρ _ _).1 hg
      obtain ⟨u, hu, rfl⟩ : ∃ u, (Ops.mem u U ∨ ∃ y', Ops.mem y' A ∧ u = Ops.sg y') ∧ mp ρ u = s := by
        rcases hs with hs | ⟨g', hg', rfl⟩
        · obtain ⟨u, hu, e⟩ := (im_iff (dt_mp dρ) _ _).1 hs; exact ⟨u, .inl hu, e⟩
        · obtain ⟨y', hy', rfl⟩ := (im_iff dρ _ _).1 hg'; exact ⟨_, .inr ⟨y', hy', rfl⟩, mp_sg dρ _⟩
      have hF : ∀ i, below i (Ops.ln u) → ¬ Ops.mem (Ops.gt u i) A → Ops.mem (Ops.gt u i) F := fun i hi q => by
        rcases hu with hu | ⟨y', hy', e⟩
        · exact (hU u hu i hi).resolve_left q
        · subst e; rw [gt_sg _ _ hi] at q; exact absurd hy' q
      obtain ⟨l1, l2⟩ := ls u hF
      refine ⟨σ y, mp σ u, ⟨mem_im dσ _ _ hy, hu.imp (fun q => mem_im (dt_mp dσ) _ _ q) (fun ⟨y', hy', e⟩ => ⟨σ y', mem_im dσ _ _ hy', by rw [e, mp_sg dσ]⟩), l1, q1 y u hy hu r⟩, ?_, l2⟩
      rw [rn_mp' gA dρ iρ hy, rn_mp' gA dσ iσ hy]
    · rintro x y ⟨g, h, ⟨hg, hh, r⟩, rfl, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (im_iff dρ _ _).1 hg
      obtain ⟨z, hz, rfl⟩ := (im_iff dρ _ _).1 hh
      exact ⟨σ y, σ z, ⟨mem_im dσ _ _ hy, mem_im dσ _ _ hz, q2 z y hz (.inr hy) r⟩, by rw [rn_mp' gA dρ iρ hy, rn_mp' gA dσ iσ hy], by rw [rn_mp' gA dρ iρ hz, rn_mp' gA dσ iσ hz]⟩
    · rintro x y ⟨g, ⟨hx, hg, r⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (im_iff dρ _ _).1 hg
      refine ⟨σ z, ⟨hx, mem_im dσ _ _ hz, ?_⟩, by rw [rn_mp' gA dρ iρ hz, rn_mp' gA dσ iσ hz]⟩
      have := q2 z x hz (.inl hx)
      rw [fρ x (FA x hx), fσ x (FA x hx)] at this; exact this r
  have up0 : ∀ x y, Ops.mem x F → Ops.mem y A → S.lt x (θ y) := fun x y hx hy => k.up x _ hx (mem_im dθ _ _ hy)
  obtain ⟨a1, a2, a3⟩ := half dθ dθ' fx fx' so so' up0 up (fun y u hy hu => (e1 y u hy hu).1) fun y x hy hx => (e2 y x hy hx).1
  obtain ⟨b1, b2, b3⟩ := half dθ' dθ fx' fx so' so up up0 (fun y u hy hu => (e1 y u hy hu).2) fun y x hy hx => (e2 y x hy hx).2
  refine ⟨k.hd, by rw [k.w1, mp_ln dθ, mp_ln dθ'], k.w2, k.w3, mk dθ' so', fun g hg => ?_, k.FE, fun x g hx hg => ?_, k.tk.c0, k.tk.c1, fun x t => (k.tk.t1 x t).trans ⟨a1 x t, b1 x t⟩,
    fun x y => (k.tk.t2 x y).trans ⟨a2 x y, b2 x y⟩, fun x y => (k.tk.tx x y).trans ⟨a3 x y, b3 x y⟩, fun x => (k.tk.tm x).trans ⟨fun ⟨g, q, _⟩ => q.2.elim, fun ⟨g, q, _⟩ => q.2.elim⟩⟩
  · obtain ⟨y, hy, rfl⟩ := (im_iff dθ' _ _).1 hg; exact E' y hy
  · obtain ⟨y, hy, rfl⟩ := (im_iff dθ' _ _).1 hg; exact up x y hx hy

/-- **Copies of W cofinally below c.** There is one complete template V₀ that has copies cofinally below c, and each copy of V₀ contains a copy of W. -/
theorem cof_tk (hD : DnS S) (hS : GdM S) (Fr : Fre S) (hT : Tw W) (hP : ∀ x, Pm W x → S.lt x c) (hco : Cof S W c) :
    ∃ d w F V₀, (∀ x, Ops.mem x F → S.lt x c) ∧ (∀ H, (∀ h, Ops.mem h H → S.lt h c) → ∃ G U, TkD S d G w F U V₀ ∧ ∀ g, Ops.mem g G → S.lt g c ∧ ∀ h, Ops.mem h H → S.lt h g) ∧
      ∀ (S' : Sr (Num M)) g, Dt₁ g → Rl S' V₀ g → (∀ x y, Ops.mem x F → nw V₀ y → S'.lt x (g y)) → ∃ f, Dt₁ f ∧ Rl S' W f ∧ ∀ x, nw W x → ∃ y, nw V₀ y ∧ f x = g y := by
  have LS := hS.lin
  obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
  obtain ⟨F, hF⟩ := pm_ex W
  have gi : Inj (Ops.cp 1 W) := fun i j hij hj e => by
    obtain ⟨f, hf, r, -⟩ := hco o fun x hx => absurd hx (ho x)
    have := r.lt _ _ ⟨i, j, hij, hj, rfl, rfl⟩
    rw [e] at this; exact LS.irr _ this
  -- copies as numbers
  let Sc : Num M → Prop := fun H => ∀ h, Ops.mem h H → S.lt h c
  have dS : Dn₁ Sc := by
    have n2 := hD.lt; have a4 := dn_mem (M := M)
    show Dn₁ fun H => ∀ h, Ops.mem h H → S.lt h c; dn
  have hj : ∀ H H', Sc H → Sc H' → ∃ K, Sc K ∧ ∀ y, CN S W c K y → CN S W c H y ∧ CN S W c H' y := fun H H' k k' => by
    obtain ⟨K, hK⟩ := uni_ex H H'
    exact ⟨K, fun x hx => ((hK x).1 hx).elim (k x) (k' x), fun y ⟨a1, a2, a3, a4⟩ =>
      ⟨⟨a1, a2, fun x x' p q => ⟨(a3 x x' p q).1, (a3 x x' p q).2.1, fun h hh => (a3 x x' p q).2.2 h ((hK h).2 (.inl hh))⟩, a4⟩,
        ⟨a1, a2, fun x x' p q => ⟨(a3 x x' p q).1, (a3 x x' p q).2.1, fun h hh => (a3 x x' p q).2.2 h ((hK h).2 (.inr hh))⟩, a4⟩⟩⟩
  have hcN : ∀ H, Sc H → ∃ y, CN S W c H y := fun H hH => by
    obtain ⟨f, hf, r, k⟩ := hco H hH
    obtain ⟨τ, -, t1, -, -, -, t5⟩ := mk6 o (Ops.cp 1 W) o o o (mp f (Ops.cp 1 W))
    exact ⟨τ, .of hT gi hf r k t1 t5⟩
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
  obtain ⟨τ₀, c0, c1⟩ := pig_iff (dn_CN hD W c) (dn_Fa hD) dS hj hcN k (H₁ := F) fun x hx => hP x ((hF x).1 hx)
  -- a copy above F as a map, with its facts
  have cp : ∀ τ H, CN S W c H τ → (∀ x, Ops.mem x F → Ops.mem x H) → ∃ θ : Num M → Num M, Dt₁ θ ∧ Rl S W θ ∧ (∀ x, ¬ nw W x → θ x = x) ∧ (∀ x, nw W x → S.lt (θ x) c ∧ ∀ h, Ops.mem h H → S.lt h (θ x)) ∧
      (∀ x u, S.R1 (θ x) (mp θ u) ↔ Fa S τ (Ops.pr (Ops.pr x u) (zero M))) ∧ ∀ x u, S.R2 (θ x) (θ u) ↔ Fa S τ (Ops.pr (Ops.pr x u) (succ (zero M))) := by
    intro τ H h _
    obtain ⟨r, b⟩ := h.rl gi hT
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = rn (Ops.cp 1 W) (Ops.cp 5 τ) := ⟨_, rfl⟩
    rw [← hθ] at r b
    have R : ∀ x x', Rn τ x x' ↔ x' = θ x := fun x x' => by rw [Rn_iff (by rw [h.1]; exact gi), h.1, hθ]
    have I : ∀ x x', Img τ x x' ↔ x' = mp θ x := fun x x' => by rw [Img_iff (by rw [h.1]; exact gi), h.1, hθ]
    have nz : ¬ succ (zero M) = zero M := fun e => not_below_zero (zero M) (by have : below (zero M) (succ (zero M)) := below_succ.2 (.inr rfl); rwa [e] at this)
    refine ⟨θ, by rw [hθ]; exact dt_rn gi, r, fun x hx => by rw [hθ]; exact rn_old hx, b, fun x u => ⟨fun q => ⟨x, u, _, rfl, .inl ⟨rfl, fun x' t' p p' => by rw [(R _ _).1 p, (I _ _).1 p']; exact q⟩⟩, ?_⟩,
      fun x u => ⟨fun q => ⟨x, u, _, rfl, .inr ⟨nz, fun x' t' p p' => by rw [(R _ _).1 p, (R _ _).1 p']; exact q⟩⟩, ?_⟩⟩
    · rintro ⟨x₁, u₁, s, e, g⟩
      obtain ⟨e1, rfl⟩ := pr_inj _ _ _ _ e
      obtain ⟨rfl, rfl⟩ := pr_inj _ _ _ _ e1
      rcases g with ⟨-, g⟩ | ⟨g, -⟩
      · exact g _ _ ((R _ _).2 rfl) ((I _ _).2 rfl)
      · exact absurd rfl g
    · rintro ⟨x₁, u₁, s, e, g⟩
      obtain ⟨e1, rfl⟩ := pr_inj _ _ _ _ e
      obtain ⟨rfl, rfl⟩ := pr_inj _ _ _ _ e1
      rcases g with ⟨g, -⟩ | ⟨-, g⟩
      · exact absurd g nz
      · exact g _ _ ((R _ _).2 rfl) ((R _ _).2 rfl)
  have so : ∀ {θ : Num M → Num M}, Rl S W θ → ∀ i j, below i j → below j (Ops.ln (Ops.cp 1 W)) → S.lt (θ (Ops.gt (Ops.cp 1 W) i)) (θ (Ops.gt (Ops.cp 1 W) j)) := fun r i j hij hj =>
    r.lt _ _ ⟨i, j, hij, hj, rfl, rfl⟩
  obtain ⟨θ, dθ, r, fx, b, p1', p2'⟩ := cp τ₀ F c0 fun _ h => h
  have FA : ∀ x, Ops.mem x F → ¬ Ops.mem x (Ops.cp 1 W) := fun x hx => ((hF x).1 hx).1
  have FE : ∀ x, Ops.mem x F → S.E x := fun x hx => (LS.s _ _ (hP x ((hF x).1 hx))).1
  obtain ⟨d, w, V₀, t⟩ := tkd_mk (G := mp θ (Ops.cp 1 W)) hD LS Fr F (mp (mp θ) U₀) (fun i j hij hj => by
      rw [mp_ln dθ] at hj; rw [mp_gt dθ _ hj, mp_gt dθ _ (lt_tr _ _ _ hij hj)]; exact so r i j hij hj)
    (fun g hg => by obtain ⟨y, hy, rfl⟩ := (im_iff dθ _ _).1 hg; exact r.E y hy) FE fun x g hx hg => by obtain ⟨y, hy, rfl⟩ := (im_iff dθ _ _).1 hg; exact (b y hy).2 x hx
  refine ⟨d, w, F, V₀, fun x hx => hP x ((hF x).1 hx), fun H hH => ?_, fun S' g dg rg lo => ?_⟩
  · obtain ⟨H', hH'⟩ := uni_ex H F
    obtain ⟨τ₁, d0, d1⟩ := c1 H' fun x hx => ((hH' x).1 hx).elim (hH x) fun hx => hP x ((hF x).1 hx)
    obtain ⟨θ', dθ', r', fx', b', q1', q2'⟩ := cp τ₁ H' d0 fun x hx => (hH' x).2 (.inr hx)
    have uB : ∀ u, (Ops.mem u U₀ ∨ ∃ y', Ops.mem y' (Ops.cp 1 W) ∧ u = Ops.sg y') → below u B := fun u hu => hu.elim (fun q => lt_tr _ _ _ (hb3 u q) B3) fun ⟨y', q, e⟩ => e ▸ Bn y' q
    refine ⟨_, _, t.same gi dθ dθ' fx fx' FA (fun u hu i hi => ?_) (so r) LS (so r') (fun x y hx hy => (b' y hy).2 x ((hH' x).2 (.inr hx))) r'.E (fun y u hy hu => ?_) fun y x hy hx => ?_, fun g hg => ?_⟩
    · obtain ⟨x, q⟩ := (hU₀ u).1 hu
      by_cases n : Ops.mem (Ops.gt u i) (Ops.cp 1 W)
      · exact .inl n
      · exact .inr ((hF _).2 ⟨n, .inr ⟨x, u, i, q, hi, rfl⟩⟩)
    · exact (p1' y u).trans ((d1 _ (fB _ _ _ (Bn' y hy) (uB u hu) Bz)).trans (q1' y u).symm)
    · exact (p2' x y).trans ((d1 _ (fB _ _ _ (hx.elim (fun hx => lt_tr _ _ _ (hb1 x hx) B1) (Bn' x)) (Bn' y hy) B4)).trans (q2' x y).symm)
    · obtain ⟨y, hy, rfl⟩ := (im_iff dθ' _ _).1 hg
      exact ⟨(b' y hy).1, fun h hh => (b' y hy).2 h ((hH' h).2 (.inl hh))⟩
  · obtain ⟨σ, dσ, -, σ1, K⟩ := t.kp LS dg rg lo
    refine ⟨_, dt_comp dσ dθ, full_copy hT r dθ dσ (fun x => (hF x).2) (fun x hx => mem_im dθ _ _ hx) (fun x u q => (im_iff (dt_mp dθ) _ _).2 ⟨u, (hU₀ u).2 ⟨x, q⟩, rfl⟩) K, fun x hx => ?_⟩
    have := mem_im dθ _ _ hx
    exact ⟨_, t.wm LS this, σ1 _ this⟩

#print axioms cof_tk
end QiOutside

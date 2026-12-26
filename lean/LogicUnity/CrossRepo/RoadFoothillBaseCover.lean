import LogicUnity.CrossRepo.RoadFoothillBaseName

/-!
# The base with marks: a power reaches a point as soon as all finite sets below it have a covering

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

* `Cov.Good`: as `Lower.Good`, but the places in a first gap have to be exact only up to the last point `γ`. The lemmas and `Cov.swap` have
  the proofs of `RoadFoothillBaseLower` and `RoadFoothillBaseLowering`.
* `Cov.reach_of_cover`: let the power of block `ζ` reach all points before `u`. If each finite set of names before `u` has a covering
  below `ζ`, beyond each parameter, then it reaches `u`. A covering has to keep `≤₁` in one direction only.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

open Jump (ResP Cp)
open Region (refl le trans lost region bot_iff)
open Pt

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

/-- What a change of names has to keep. `ζ` is the block of the point that copies, `b₀ < ζ` bounds the parameters. -/
structure Good (S : G → G → Prop) (B L : Set Ordinal.{0}) (D : Set G) (γ : Pt G) (ζ b₀ : Ordinal.{0}) (β σ : Ordinal.{0} → Ordinal.{0})
    (τ : Ordinal.{0} → G → G) : Prop where
  bm : ∀ a ∈ B, ∀ b ∈ B, a < b → β a < β b
  sm : ∀ r ∈ L, ∀ s ∈ L, r < s → σ r < σ s
  s0 : σ 0 = 0
  sb : ∀ r ∈ L, σ r ≤ β r
  bl : ∀ a < ζ, β a = a
  sl : ∀ r < ζ, σ r = r
  tl : ∀ a < ζ, ∀ d, τ a d = d
  bh : ∀ a ∈ B, ζ ≤ a → b₀ < β a
  t0 : ∀ a ∈ B, τ a ⊥ = ⊥
  tm : ∀ a ∈ B, ∀ d ∈ D, ∀ d' ∈ D, d < d' → τ a d < τ a d'
  te : ∀ a ∈ B, ∀ d ∈ D, ∀ d' ∈ D, z a 0 d' ≤ γ → (S (τ a d) (τ a d') ↔ S d d')

section maps
variable {B L : Set Ordinal.{0}} {D : Set G} {ζ b₀ : Ordinal.{0}} {γ : Pt G} {β σ : Ordinal.{0} → Ordinal.{0}} {τ : Ordinal.{0} → G → G}

variable (g : Good S B L D γ ζ b₀ β σ τ) (LB : L ⊆ B) (l0 : 0 ∈ L)
include g LB

theorem F_ok {p : Pt G} (h : ok p) (hb : blk p ∈ B) (hn : nx p ∈ L) : ok (F β σ τ p) := by
  cases p with
  | v a x =>
    rcases h with rfl | h
    · exact .inl g.s0
    · exact .inr ((g.sb x hn).trans_lt (g.bm x (LB hn) a hb h))
  | z a x d => exact (g.sb x hn).trans ((mono_le g.bm (LB hn) hb).2 h)
  | _ => trivial

omit LB in
theorem F_lt {p q : Pt G} (hp : blk p ∈ B ∧ nx p ∈ L ∧ dx p ∈ D) (hq : blk q ∈ B ∧ nx q ∈ L ∧ dx q ∈ D) (h : p < q) :
    F β σ τ p < F β σ τ q := by
  rw [lt_def] at h ⊢
  rw [blk_F, blk_F, kd_F, kd_F, nx_F g.s0, nx_F g.s0]
  rcases h with h | ⟨e, h | ⟨e2, h | ⟨e3, h⟩⟩⟩
  · exact .inl (g.bm _ hp.1 _ hq.1 h)
  · exact .inr ⟨by rw [e], .inl h⟩
  · exact .inr ⟨by rw [e], .inr ⟨e2, .inl (g.sm _ hp.2.1 _ hq.2.1 h)⟩⟩
  · refine .inr ⟨by rw [e], .inr ⟨e2, .inr ⟨by rw [e3], ?_⟩⟩⟩
    cases p <;> cases q <;> simp at e2 e e3 h
    subst e e3
    simp only [F, dx]
    split_ifs
    · exact g.tm _ hp.1 _ hp.2.2 _ hq.2.2 h
    · exact h

omit LB in
theorem F_le {p q : Pt G} (hp : blk p ∈ B ∧ nx p ∈ L ∧ dx p ∈ D) (hq : blk q ∈ B ∧ nx q ∈ L ∧ dx q ∈ D) :
    F β σ τ p ≤ F β σ τ q ↔ p ≤ q := by
  refine ⟨fun k => not_lt.1 fun l => (F_lt g hq hp l).not_ge k, fun l => ?_⟩
  rcases l.eq_or_lt with rfl | l
  exacts [le_rfl, (F_lt g hp hq l).le]

omit LB in
theorem F_inj {p q : Pt G} (hp : blk p ∈ B ∧ nx p ∈ L ∧ dx p ∈ D) (hq : blk q ∈ B ∧ nx q ∈ L ∧ dx q ∈ D)
    (e : F β σ τ p = F β σ τ q) : p = q := le_antisymm ((F_le g hp hq).1 e.le) ((F_le g hq hp).1 e.ge)

omit LB in
theorem F_low {p : Pt G} (h : ok p) (hb : blk p < ζ) : F β σ τ p = p := by
  have hn := g.sl _ ((nx_le h).trans_lt hb)
  have hb' := g.bl _ hb
  cases p with
  | z a x d => simp only [nx, blk] at hn hb' hb; simp [F, hn, hb', g.tl a hb]
  | _ => simp only [nx, blk] at hn hb'; simp [F, hn, hb']

omit LB in
theorem lab_F {p : Pt G} (hb : blk p ∈ B) (hd : dx p ∈ D) (d0 : ⊥ ∈ D) : lab (F β σ τ p) = σ (lab p) := by
  cases p with
  | z a x d =>
    by_cases hx : x = 0
    · subst hx
      by_cases h1 : τ a d = ⊥ <;> by_cases h2 : d = ⊥ <;> simp [F, lab, h1, h2, g.s0]
    · by_cases h2 : d = ⊥ <;> simp [F, lab, h2, hx, g.s0]
  | _ => simp [F, g.s0]

omit LB in
theorem F_PP (l0 : 0 ∈ L) (d0 : ⊥ ∈ D) {p q r : Pt G} (hp : blk p ∈ B ∧ nx p ∈ L ∧ dx p ∈ D) (hq : blk q ∈ B ∧ nx q ∈ L ∧ dx q ∈ D)
    (hr : blk r ∈ B ∧ nx r ∈ L ∧ dx r ∈ D) : PP p q r ↔ PP (F β σ τ p) (F β σ τ q) (F β σ τ r) := by
  have hl : lab p ∈ L := by
    cases p with
    | z a x d => by_cases h2 : d = ⊥ <;> simp [lab, h2, l0]; exact hp.2.1
    | _ => exact l0
  constructor
  · rintro (⟨a, ⟨k, l⟩, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl⟩)
    · refine .inl ⟨β a, ⟨by rw [kd_F]; exact k, by rw [blk_F]; exact g.bm _ hp.1 _ hq.1 l⟩, by simp [F, g.s0], ?_⟩
      rw [lab_F g hp.1 hp.2.2 d0]; rfl
    · exact .inr (.inl ⟨β a, by simp [F, g.s0], rfl, rfl⟩)
    · exact .inr (.inr ⟨β a, rfl, rfl, rfl⟩)
  · rintro (⟨a, ⟨k, l⟩, e1, e2⟩ | ⟨a, e, e1, e2⟩ | ⟨a, e, e1, e2⟩)
    · rw [lab_F g hp.1 hp.2.2 d0] at e2
      rw [blk_F] at l; rw [kd_F] at k
      cases q <;> simp only [F, Pt.v.injEq, reduceCtorEq] at e1
      cases r <;> simp only [F, Pt.v.injEq, reduceCtorEq] at e2
      rename_i b x c y
      obtain ⟨rfl, e1⟩ := e1
      obtain ⟨e2, e3⟩ := e2
      have h1 : x = 0 := mono_eq g.sm hq.2.1 l0 (e1.trans g.s0.symm)
      have h2 : c = b := mono_eq g.bm hr.1 hq.1 e2
      have h3 : y = lab p := mono_eq g.sm hr.2.1 hl e3
      subst h1 h2 h3
      exact .inl ⟨c, ⟨k, (mono_lt g.bm hp.1 hq.1).1 l⟩, rfl, rfl⟩
    · cases p <;> simp only [F, Pt.v.injEq, reduceCtorEq] at e
      cases q <;> simp only [F, Pt.w.injEq, reduceCtorEq] at e1
      cases r <;> simp only [F, Pt.w.injEq, reduceCtorEq] at e2
      rename_i b x c c'
      obtain ⟨rfl, e⟩ := e
      have h1 : x = 0 := mono_eq g.sm hp.2.1 l0 (e.trans g.s0.symm)
      have h2 : c = b := mono_eq g.bm hq.1 hp.1 e1
      have h3 : c' = b := mono_eq g.bm hr.1 hp.1 e2
      subst h1 h2 h3
      exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
    · cases p <;> simp only [F, Pt.w.injEq, reduceCtorEq] at e
      cases q <;> simp only [F, Pt.n.injEq, reduceCtorEq] at e1
      cases r <;> simp only [F, Pt.n.injEq, reduceCtorEq] at e2
      rename_i b c c'
      subst e
      have h2 : c = b := mono_eq g.bm hq.1 hp.1 e1
      have h3 : c' = b := mono_eq g.bm hr.1 hp.1 e2
      subst h2 h3
      exact .inr (.inr ⟨_, rfl, rfl, rfl⟩)

/-- Points that are not powers `≥ ζ` keep `≤₁` in both directions. -/
theorem F_free [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (l0 : 0 ∈ L) (d0 : ⊥ ∈ D)
    (HL : ∀ l ∈ I B L D γ, blk l < ζ → ∀ y y', ζ ≤ blk y → ok y → y ≤ γ → b₀ < blk y' → ok y' → y' ≤ γ → (Q R l y ↔ Q R l y'))
    (hγ : ∀ x ∈ I B L D γ, F β σ τ x ≤ γ) {p y : Pt G} (hp : p ∈ I B L D γ) (np : ¬ ∃ a, p = v a 0 ∧ ζ ≤ a) (hy : y ∈ I B L D γ) :
    Q R p y ↔ Q R (F β σ τ p) (F β σ τ y) := by
  have okp := F_ok g LB hp.1 hp.2.2.1 hp.2.2.2.1
  have oky := F_ok g LB hy.1 hy.2.2.1 hy.2.2.2.1
  -- a point that reaches nothing
  have iso : (∀ y, Q R p y → y = p) → (∀ y, Q R (F β σ τ p) y → y = F β σ τ p) → (Q R p y ↔ Q R (F β σ τ p) (F β σ τ y)) := by
    intro h1 h2
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [h1 y k]; exact Q_refl h okp
    · rw [F_inj g hy.2.2 hp.2.2 (h2 _ k)]; exact Q_refl h hp.1
  cases p with
  | v a x =>
    by_cases hx : x = 0
    · subst hx
      have aζ : a < ζ := not_le.1 fun q => np ⟨a, rfl, q⟩
      rw [F_low g hp.1 aζ]
      rcases lt_or_ge (blk y) ζ with l | l
      · rw [F_low g hy.1 l]
      · exact HL _ hp aζ y _ l hy.1 hy.2.1 (by rw [blk_F]; exact g.bh _ hy.2.2.1 l) oky (hγ y hy)
    · refine iso (fun y k => Q_v h hx k) fun y k => Q_v h (fun e => hx ?_) k
      exact mono_eq g.sm hp.2.2.2.1 l0 (e.trans g.s0.symm)
  | w a => exact iso (fun y k => Q_w h k) fun y k => Q_w h k
  | n a => exact iso (fun y k => Q_n h k) fun y k => Q_n h k
  | z a x d =>
    have xa : x ≤ a := hp.1
    by_cases hd : d = ⊥
    · subst hd
      by_cases hx : x = 0
      · subst hx
        have e : F β σ τ (z a 0 ⊥) = z (β a) 0 ⊥ := by simp [F, g.s0, g.t0 a hp.2.2.1]
        refine iso (fun y k => Q_z0 h k) fun y k => ?_
        rw [e] at k ⊢; exact Q_z0 h k
      · have hx' : σ x ≠ 0 := fun e => hx (mono_eq g.sm hp.2.2.2.1 l0 (e.trans g.s0.symm))
        have e : F β σ τ (z a x ⊥) = z (β a) (σ x) ⊥ := by simp [F, hx]
        rw [Q_c h hS xa hx hy.1]
        have := F_le g hp.2.2 hy.2.2
        rw [e] at this okp ⊢
        rw [Q_c h hS okp hx' oky, this, blk_F, mono_le g.bm hy.2.2.1 (show a ∈ B from hp.2.2.1)]
    · by_cases hx : x = 0
      · subst hx
        have e : F β σ τ (z a 0 d) = z (β a) 0 (τ a d) := by simp [F, g.s0]
        have hd' : τ a d ≠ ⊥ := by
          have := g.tm a hp.2.2.1 ⊥ d0 d hp.2.2.2.2 (bot_lt_iff_ne_bot.2 hd)
          exact (bot_le.trans_lt this).ne'
        rw [e, Q_z h hS xa hd, Q_z h hS zero_le hd']
        constructor
        · rintro ⟨d', rfl, k⟩
          exact ⟨τ a d', by simp [F, g.s0], (g.te a hp.2.2.1 d hp.2.2.2.2 d' hy.2.2.2.2 hy.2.1).2 k⟩
        · rintro ⟨d', e', k⟩
          cases y <;> simp only [F, Pt.z.injEq, reduceCtorEq] at e'
          rename_i b x' d''
          obtain ⟨e1, e2, e3⟩ := e'
          have h1 : b = a := mono_eq g.bm hy.2.2.1 hp.2.2.1 e1
          have h2 : x' = 0 := mono_eq g.sm hy.2.2.2.1 l0 (e2.trans g.s0.symm)
          subst h1 h2
          rw [if_pos rfl] at e3; subst e3
          exact ⟨d'', rfl, (g.te b hp.2.2.1 d hp.2.2.2.2 d'' hy.2.2.2.2 hy.2.1).1 k⟩
      · have e : F β σ τ (z a x d) = z (β a) (σ x) d := by simp [F, hx]
        rw [e] at okp ⊢
        rw [Q_z h hS xa hd, Q_z h hS okp hd]
        constructor
        · rintro ⟨d', rfl, k⟩; exact ⟨d', by simp [F, hx], k⟩
        · rintro ⟨d', e', k⟩
          cases y <;> simp only [F, Pt.z.injEq, reduceCtorEq] at e'
          rename_i b x' d''
          obtain ⟨e1, e2, e3⟩ := e'
          have h1 : b = a := mono_eq g.bm hy.2.2.1 hp.2.2.1 e1
          have h2 : x' = x := mono_eq g.sm hy.2.2.2.1 hp.2.2.2.1 e2
          subst h1 h2
          rw [if_neg hx] at e3; subst e3
          exact ⟨_, rfl, k⟩

end maps


section exchange
variable {B L : Set Ordinal.{0}} {D : Set G} {ζ b₀ : Ordinal.{0}} {β σ : Ordinal.{0} → Ordinal.{0}} {τ : Ordinal.{0} → G → G}

/-- **Exchange of a piece.** -/
theorem swap [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (fB : B.Finite) (fL : L.Finite) (fD : D.Finite) (LB : L ⊆ B)
    (l0 : 0 ∈ L) (d0 : ⊥ ∈ D) {γ : Pt G} (b0 : b₀ < ζ) (g : Good S B L D γ ζ b₀ β σ τ)
    (cov : ∀ x ∈ I B L D γ, ∀ y ∈ I B L D γ, Q R x y → Q R (F β σ τ x) (F β σ τ y)) {q : Ordinal.{0}} {u : Pt G}
    (hp : v q 0 ∈ I B L D γ) (hq : ζ ≤ q) (hu : u ∈ I B L D γ) (pu : v q 0 < u)
    (first : ∀ x ∈ I B L D γ, v q 0 ≤ x → x < u → Q R (v q 0) x) (nu : ¬ Q R (v q 0) u)
    (k : Q R (F β σ τ (v q 0)) (F β σ τ u)) :
    ∃ β' σ' τ', Good S B L D γ ζ b₀ β' σ' τ' ∧ (∀ r ∈ L, σ' r ≤ σ r) ∧ (∀ x ∈ I B L D γ, F β' σ' τ' x ≤ F β σ τ x) ∧
      F β' σ' τ' (v q 0) < F β σ τ (v q 0) ∧ (∀ b, b < q ∨ u ≤ v b 0 → F β' σ' τ' (v b 0) = F β σ τ (v b 0)) ∧
      ∀ q₁ ∈ B, q ≤ q₁ → ∀ b ∈ I B L D γ, v q₁ 0 < b → b < u → Q R (v q₁ 0) b → Q R (F β' σ' τ' (v q₁ 0)) (F β' σ' τ' b) := by
  classical
  have ζ0 : 0 < ζ := (zero_le).trans_lt b0
  have qB : q ∈ B := hp.2.2.1
  have fp : F β σ τ (v q 0) = v (β q) 0 := by simp [F, g.s0]
  have bq : b₀ < β q := g.bh q qB hq
  rw [fp] at k
  have pu' : v (β q) 0 < F β σ τ u := by rw [← fp]; exact F_lt g hp.2.2 hu.2.2 pu
  -- points below `u`
  have mem : ∀ x : Pt G, ok x → x < u → blk x ∈ B → nx x ∈ L → dx x ∈ D → x ∈ I B L D γ := fun x h1 h2 h3 h4 h5 =>
    ⟨h1, h2.le.trans hu.2.1, h3, h4, h5⟩
  let E0 : Set (Pt G) := F β σ τ '' {x | x ∈ I B L D γ ∧ x < u}
  let E1 : Set (Pt G) := (fun r => z (σ r) (σ r) ⊥) '' {r | r ∈ L ∧ σ r < β q}
  let E : Set (Pt G) := insert (n b₀) (E0 ∪ E1)
  have fE : E.Finite := (((((I_fin fB fL fD).subset fun x hx => hx.1 : {x | x ∈ I B L D γ ∧ x < u}.Finite)).image _).union
    ((fL.subset fun x hx => hx.1 : {r | r ∈ L ∧ σ r < β q}.Finite).image _)).insert _
  have okF : ∀ x ∈ I B L D γ, ok (F β σ τ x) := fun x hx => F_ok g LB hx.1 hx.2.2.1 hx.2.2.2.1
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := copy h k fE
    (by
      rintro x (rfl | ⟨x, hx, rfl⟩ | ⟨r, hr, rfl⟩)
      · trivial
      · exact okF x hx.1
      · exact le_rfl)
    (by
      rintro x (rfl | ⟨x, hx, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact (lt_v.2 (show blk (n b₀ : Pt G) < β q from bq)).trans pu'
      · exact F_lt g hx.1.2.2 hu.2.2 hx.2
      · exact (lt_v.2 (show blk (z (σ r) (σ r) ⊥ : Pt G) < β q from hr.2)).trans pu')
  have eN : n b₀ ∈ E := .inl rfl
  have eF : ∀ x, x ∈ I B L D γ → x < u → F β σ τ x ∈ E := fun x hx l => .inr (.inl ⟨x, ⟨hx, l⟩, rfl⟩)
  have wN : f (n b₀) = n b₀ := f6 _ eN (lt_v.2 bq)
  let W : Pt G → Pt G := fun x => f (F β σ τ x)
  have Wlt : ∀ x y, x ∈ I B L D γ → y ∈ I B L D γ → x < u → y < u → x < y → W x < W y := fun x y hx hy xu yu l =>
    (f2 _ (eF x hx xu) _ (eF y hy yu)).1 (F_lt g hx.2.2 hy.2.2 l)
  have Wq : ∀ x, x ∈ I B L D γ → x < u → blk (W x) < β q := fun x hx xu => lt_v.1 (f5 _ (eF x hx xu))
  have Wok : ∀ x, x ∈ I B L D γ → x < u → ok (W x) := fun x hx xu => f1 _ (eF x hx xu)
  have Wfix : ∀ x, x ∈ I B L D γ → x < u → blk x < q → W x = F β σ τ x := fun x hx xu l =>
    f6 _ (eF x hx xu) (lt_v.2 (by rw [blk_F]; exact g.bm _ hx.2.2.1 _ qB l))
  have WPP : ∀ x y z, x ∈ I B L D γ → y ∈ I B L D γ → z ∈ I B L D γ → x < u → y < u → z < u → PP x y z → PP (W x) (W y) (W z) :=
    fun x y z hx hy hz xu yu zu k => (f3 _ (eF x hx xu) _ (eF y hy yu) _ (eF z hz zu)).1 ((F_PP g l0 d0 hx.2.2 hy.2.2 hz.2.2).1 k)
  have WQ : ∀ x y, x ∈ I B L D γ → y ∈ I B L D γ → x < u → y < u → Q R x y → Q R (W x) (W y) := fun x y hx hy xu yu k =>
    (f4 _ (eF x hx xu) _ (eF y hy yu)).1 (cov x hx y hy k)
  have mv0 : ∀ b ∈ B, v b 0 < u → v b 0 ∈ I B L D γ := fun b hb l => mem _ (.inl rfl) l hb l0 d0
  -- the new blocks
  let mv : Ordinal.{0} → Prop := fun b => b ∈ B ∧ q ≤ b ∧ v b 0 < u
  let β' : Ordinal.{0} → Ordinal.{0} := fun b => if mv b then blk (W (v b 0)) else β b
  have β1 : ∀ b, mv b → β' b = blk (W (v b 0)) := fun b hb => if_pos hb
  have β2 : ∀ b, ¬ mv b → β' b = β b := fun b hb => if_neg hb
  have Wv : ∀ b ∈ B, v b 0 < u → W (v b 0) = v (β' b) 0 := fun b hb l => by
    by_cases hbq : q ≤ b
    · rw [β1 b ⟨hb, hbq, l⟩]
      have h1 : PP (n b₀) (F β σ τ (v b 0)) (F β σ τ (v b 0)) :=
        .inl ⟨β b, ⟨by simp, g.bh b hb (hq.trans hbq)⟩, by simp [F, g.s0], by simp [F, g.s0]⟩
      have h2 := (f3 _ eN _ (eF _ (mv0 b hb l) l) _ (eF _ (mv0 b hb l) l)).1 h1
      rw [wN] at h2
      obtain ⟨a, ha⟩ := PP_p h2 (by simp)
      show f _ = v (blk (f _)) 0
      rw [ha]; rfl
    · rw [β2 b fun q => hbq q.2.1, Wfix _ (mv0 b hb l) l (not_le.1 hbq)]; simp [F, g.s0]
  have βq : ∀ b, mv b → β' b < β q := fun b hb => by rw [β1 b hb]; exact Wq _ (mv0 b hb.1 hb.2.2) hb.2.2
  have ββ : ∀ b, mv b → β' b < β b := fun b hb => (βq b hb).trans_le ((mono_le g.bm qB hb.1).2 hb.2.1)
  have βle : ∀ b, β' b ≤ β b := fun b => by
    by_cases hb : mv b
    exacts [(ββ b hb).le, (β2 b hb).le]
  have βb : ∀ b, mv b → b₀ < β' b := fun b hb => by
    have := (f2 _ eN _ (eF _ (mv0 b hb.1 hb.2.2) hb.2.2)).1 (lt_of_blk (by simpa [F] using g.bh b hb.1 (hq.trans hb.2.1)))
    rw [wN, show f (F β σ τ (v b 0)) = _ from Wv b hb.1 hb.2.2, lt_v] at this
    exact this
  have low : ∀ a, a < ζ → ¬ mv a := fun a ha hm => (ha.trans_le hq).not_ge hm.2.1
  have bm' : ∀ a ∈ B, ∀ b ∈ B, a < b → β' a < β' b := fun a ha b hb l => by
    by_cases hbu : v b 0 < u
    · have lab : (v a 0 : Pt G) < v b 0 := lt_v.2 l
      have := Wlt _ _ (mv0 a ha (lab.trans hbu)) (mv0 b hb hbu) (lab.trans hbu) hbu lab
      rw [Wv a ha (lab.trans hbu), Wv b hb hbu, lt_v] at this
      exact this
    · rw [β2 b fun q => hbu q.2.2]; exact (βle a).trans_lt (g.bm a ha b hb l)
  -- the marks
  have Ww : ∀ b ∈ B, w b < u → W (w b) = w (β' b) := fun b hb l => by
    have l' : v b 0 < u := (lt_def.2 (by simp)).trans l
    have hm := mem (w b) trivial l hb l0 d0
    have := WPP _ _ _ (mv0 b hb l') hm hm l' l l (.inr (.inl ⟨b, rfl, rfl, rfl⟩))
    rw [Wv b hb l'] at this; exact PP_w this
  have Wn : ∀ b ∈ B, n b < u → W (n b) = n (β' b) := fun b hb l => by
    have l' : w b < u := (lt_def.2 (by simp)).trans l
    have hm := mem (n b) trivial l hb l0 d0
    have := WPP _ _ _ (mem (w b) trivial l' hb l0 d0) hm hm l' l l (.inr (.inr ⟨b, rfl, rfl, rfl⟩))
    rw [Ww b hb l'] at this; exact PP_n this
  -- the new labels
  have cd : ∀ r ∈ L, z r r ⊥ < u → z r r ⊥ ∈ I B L D γ := fun r hr l => mem _ le_rfl l (LB hr) hr d0
  let ρ : Ordinal.{0} → Ordinal.{0} := fun r => lab (W (z r r ⊥))
  have cu : ∀ r a, r < a → v a r < u → z r r ⊥ < u := fun r a ra l => (lt_of_blk (show blk (z r r ⊥ : Pt G) < blk (v a r : Pt G) from ra)).trans l
  have Wρ : ∀ a ∈ B, ∀ r ∈ L, r < a → v a r < u → W (v a r) = v (β' a) (ρ r) := fun a ha r hr ra l => by
    have l' : v a 0 < u := lt_of_le_of_lt (v_le.2 le_rfl) l
    have := WPP _ _ _ (cd r hr (cu r a ra l)) (mv0 a ha l') (mem (v a r) (.inr ra) l ha hr d0) (cu r a ra l) l' l
      (.inl ⟨a, ⟨by simp, ra⟩, rfl, by simp⟩)
    rw [Wv a ha l'] at this; exact PP_v this
  have ρfix : ∀ a ∈ B, ∀ r ∈ L, r < a → v a r < u → σ r < β q → ρ r = σ r := fun a ha r hr ra l lq => by
    have l' : v a 0 < u := lt_of_le_of_lt (v_le.2 le_rfl) l
    have e1 : z (σ r) (σ r) ⊥ ∈ E := .inr (.inr ⟨r, ⟨hr, lq⟩, rfl⟩)
    have h1 : PP (z (σ r) (σ r) ⊥) (F β σ τ (v a 0)) (F β σ τ (v a r)) :=
      .inl ⟨β a, ⟨by simp, (g.sb r hr).trans_lt (g.bm r (LB hr) a ha ra)⟩, by simp [F, g.s0], by simp [F]⟩
    have h2 := (f3 _ e1 _ (eF _ (mv0 a ha l') l') _ (eF _ (mem (v a r) (.inr ra) l ha hr d0) l)).1 h1
    rw [f6 _ e1 (lt_v.2 lq), show f (F β σ τ (v a 0)) = _ from Wv a ha l', show f (F β σ τ (v a r)) = _ from Wρ a ha r hr ra l] at h2
    have := PP_v h2
    simpa using this
  have ρle : ∀ a ∈ B, ∀ r ∈ L, r < a → v a r < u → ρ r ≤ β' r := fun a ha r hr ra l => by
    have rB := LB hr
    have nl : n r < u := (lt_of_blk (show blk (n r : Pt G) < blk (v a r : Pt G) from ra)).trans l
    have h1 := Wlt _ _ (cd r hr (cu r a ra l)) (mem (n r) trivial nl rB l0 d0) (cu r a ra l) nl (lt_def.2 (by simp))
    rw [Wn r rB nl] at h1
    exact (lab_le (Wok _ (cd r hr (cu r a ra l)) (cu r a ra l))).trans (le_n.1 h1.le)
  let tied : Ordinal.{0} → Prop := fun r => r ∈ L ∧ q ≤ r ∧ ∃ a ∈ B, r < a ∧ v a r < u
  let σ' : Ordinal.{0} → Ordinal.{0} := fun r => if tied r then ρ r else if mv r then min (σ r) (β' r) else σ r
  have σ1 : ∀ r, tied r → σ' r = ρ r := fun r hr => if_pos hr
  have σ2 : ∀ r, ¬ tied r → mv r → σ' r = min (σ r) (β' r) := fun r hr hm => by simp only [σ', if_neg hr, if_pos hm]
  have σ3 : ∀ r, ¬ tied r → ¬ mv r → σ' r = σ r := fun r hr hm => by simp only [σ', if_neg hr, if_neg hm]
  have tmv : ∀ r, tied r → mv r := fun r ⟨hr, h1, a, ha, ra, l⟩ => ⟨LB hr, h1, (lt_v.2 (show blk (v r 0 : Pt G) < a from ra)).trans_le (v_le.2 le_rfl) |>.trans l⟩
  have σlow : ∀ r, r < q → σ' r = σ r := fun r hr => σ3 r (fun q => hr.not_ge q.2.1) fun q => hr.not_ge q.2.1
  -- the names of the values
  have Wσ : ∀ a ∈ B, ∀ r ∈ L, r < a → v a r < u → W (v a r) = v (β' a) (σ' r) := fun a ha r hr ra l => by
    rw [Wρ a ha r hr ra l]
    rcases lt_or_ge r q with rq | rq
    · rw [σlow r rq, ρfix a ha r hr ra l ((g.sb r hr).trans_lt (g.bm r (LB hr) q qB rq))]
    · rw [σ1 r ⟨hr, rq, a, ha, ra, l⟩]
  have σle : ∀ r ∈ L, σ' r ≤ σ r := fun r hr => by
    by_cases ht : tied r
    · rw [σ1 r ht]
      obtain ⟨-, rq, a, ha, ra, l⟩ := ht
      rcases lt_or_ge (σ r) (β q) with lq | lq
      · exact (ρfix a ha r hr ra l lq).le
      · exact ((ρle a ha r hr ra l).trans (βq r (tmv r ⟨hr, rq, a, ha, ra, l⟩)).le).trans lq
    · by_cases hm : mv r
      · rw [σ2 r ht hm]; exact min_le_left _ _
      · exact (σ3 r ht hm).le
  have σb : ∀ r ∈ L, σ' r ≤ β' r := fun r hr => by
    by_cases ht : tied r
    · rw [σ1 r ht]; obtain ⟨-, rq, a, ha, ra, l⟩ := ht; exact ρle a ha r hr ra l
    · by_cases hm : mv r
      · rw [σ2 r ht hm]; exact min_le_right _ _
      · rw [σ3 r ht hm, β2 r hm]; exact g.sb r hr
  have sm' : ∀ r ∈ L, ∀ s ∈ L, r < s → σ' r < σ' s := fun r hr s hs l => by
    by_cases ht : tied s
    · obtain ⟨-, sq, a, ha, sa, la⟩ := ht
      have l1 : (v a r : Pt G) < v a s := lt_def.2 (by simp [l])
      have := Wlt _ _ (mem (v a r) (.inr (l.trans sa)) (l1.trans la) ha hr d0) (mem (v a s) (.inr sa) la ha hs d0) (l1.trans la) la l1
      rw [Wσ a ha r hr (l.trans sa) (l1.trans la), Wσ a ha s hs sa la, lt_def] at this
      simpa using this
    · by_cases hm : mv s
      · rw [σ2 s ht hm]
        exact lt_min ((σle r hr).trans_lt (g.sm r hr s hs l)) ((σb r hr).trans_lt (bm' r (LB hr) s (LB hs) l))
      · rw [σ3 s ht hm]; exact (σle r hr).trans_lt (g.sm r hr s hs l)
  -- the new places in the first gaps
  have ex : ∀ a, mv a → ∃ t : G → G, t ⊥ = ⊥ ∧ (∀ d ∈ D, ∀ d' ∈ D, d < d' → t d < t d') ∧
      (∀ d ∈ D, ∀ d' ∈ D, S (t d) (t d') ↔ S d d') ∧ ∀ d ∈ D, z a 0 d < u → z (β' a) 0 (t d) ≤ W (z a 0 d) := fun a ha => by
    have zI : ∀ d ∈ D, z a 0 d < u → z a 0 d ∈ I B L D γ := fun d hd l => mem _ zero_le l ha.1 l0 hd
    have zz : ∀ {d d' : G}, d < d' → (z a 0 d : Pt G) < z a 0 d' := fun l => lt_def.2 (by simpa using l)
    refine reloc h hS fD (fun d => z a 0 d < u) (fun d => W (z a 0 d)) (fun d d' l l' => (zz l').trans l) (fun d hd l => ?_)
      (fun d hd l nd => ?_) (fun d hd d' hd' l l' q => Wlt _ _ (zI d hd l) (zI d' hd' l') l l' (zz q)) (fun d hd d' hd' l l' nd => ?_)
      fun d hd d' hd' l l' nd q => ?_
    · have wl : (w a : Pt G) < z a 0 d := lt_def.2 (by simp)
      have := Wlt _ _ (mem (w a) trivial (wl.trans l) ha.1 l0 d0) (zI d hd l) (wl.trans l) l wl
      rwa [Ww a ha.1 (wl.trans l)] at this
    · have l1 := zz (bot_lt_iff_ne_bot.2 nd)
      have wl : (w a : Pt G) < z a 0 ⊥ := lt_def.2 (by simp)
      have l2 := Wlt _ _ (mem (w a) trivial (wl.trans (l1.trans l)) ha.1 l0 d0) (zI ⊥ d0 (l1.trans l)) (wl.trans (l1.trans l)) (l1.trans l) wl
      rw [Ww a ha.1 (wl.trans (l1.trans l))] at l2
      exact (z0_le l2).trans_lt (Wlt _ _ (zI ⊥ d0 (l1.trans l)) (zI d hd l) (l1.trans l) l l1)
    · have nt : τ a d ≠ ⊥ := by
        have := g.tm a ha.1 ⊥ d0 d hd (bot_lt_iff_ne_bot.2 nd)
        exact (bot_le.trans_lt this).ne'
      rw [← g.te a ha.1 d hd d' hd' (zI d' hd' l').2.1, gap_iff h hS (a := β a) (x := 0) zero_le nt]
      have := f4 _ (eF _ (zI d hd l) l) _ (eF _ (zI d' hd' l') l')
      simpa [F, g.s0, W] using this
    · have h1 := first _ (zI d hd l) (v_le.2 ha.2.1) l
      have h2 := Q_trans h h1 ((gap_iff h hS (a := a) (x := 0) zero_le nd).1 q)
      exact nu (Q_mid h h2 hu.1 pu.le (not_lt.1 l'))
  choose! t t1 t2 t3 t4 using ex
  let τ' : Ordinal.{0} → G → G := fun a => if mv a then t a else τ a
  have τ1 : ∀ a, mv a → τ' a = t a := fun a ha => if_pos ha
  have τ2 : ∀ a, ¬ mv a → τ' a = τ a := fun a ha => if_neg ha
  have s0' : σ' 0 = 0 := by rw [σlow 0 (ζ0.trans_le hq), g.s0]
  have g' : Good S B L D γ ζ b₀ β' σ' τ' :=
    { bm := bm'
      sm := sm'
      s0 := s0'
      sb := σb
      bl := fun a ha => by rw [β2 a (low a ha), g.bl a ha]
      sl := fun r hr => by rw [σlow r (hr.trans_le hq), g.sl r hr]
      tl := fun a ha d => by rw [τ2 a (low a ha), g.tl a ha]
      bh := fun a ha q => by
        by_cases hm : mv a
        · exact βb a hm
        · rw [β2 a hm]; exact g.bh a ha q
      t0 := fun a ha => by
        by_cases hm : mv a
        · rw [τ1 a hm]; exact t1 a hm
        · rw [τ2 a hm]; exact g.t0 a ha
      tm := fun a ha => by
        by_cases hm : mv a
        · rw [τ1 a hm]; exact t2 a hm
        · rw [τ2 a hm]; exact g.tm a ha
      te := fun a ha => by
        by_cases hm : mv a
        · rw [τ1 a hm]; exact fun d hd d' hd' _ => t3 a hm d hd d' hd'
        · rw [τ2 a hm]; exact g.te a ha }
  have Fv : ∀ b, F β' σ' τ' (v b 0) = v (β' b) 0 := fun b => by simp [F, s0']
  have pm : mv q := ⟨qB, le_rfl, pu⟩
  refine ⟨β', σ', τ', g', σle, fun x hx => ?_, ?_, fun b hb => ?_, fun q₁ hq₁ qq b hb l1 l2 kb => ?_⟩
  · by_cases hm : mv (blk x)
    · exact (lt_of_blk (by rw [blk_F, blk_F]; exact ββ _ hm)).le
    · rw [le_def, blk_F, blk_F, kd_F, kd_F, nx_F s0', nx_F g.s0, β2 _ hm]
      refine .inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩
      rcases (σle _ hx.2.2.2.1).lt_or_eq with e | e
      · exact .inl e
      · refine .inr ⟨e, ?_⟩
        cases x with
        | z a x d => simp only [F, dx]; rw [τ2 a hm]
        | _ => exact le_rfl
  · rw [Fv, fp]; exact lt_v.2 (βq q pm)
  · have hm : ¬ mv b := fun hm => hb.elim (fun q => q.not_ge hm.2.1) fun q => q.not_gt hm.2.2
    rw [Fv, β2 b hm]; simp [F, g.s0]
  · rw [Fv]
    have hv := mv0 q₁ hq₁ (l1.trans l2)
    have K := WQ _ _ hv hb (l1.trans l2) l2 kb
    rw [Wv q₁ hq₁ (l1.trans l2)] at K
    have okb := F_ok g' LB hb.1 hb.2.2.1 hb.2.2.2.1
    have vb : v (β' q₁) 0 ≤ F β' σ' τ' b := by rw [← Fv]; exact (F_lt g' hv.2.2 hb.2.2 l1).le
    cases b with
    | v a x =>
      rcases hb.1 with rfl | xa
      · rw [Fv, ← Wv a hb.2.2.1 l2]; exact K
      · rw [Wσ a hb.2.2.1 x hb.2.2.2.1 xa l2] at K; exact K
    | w a => rw [Ww a hb.2.2.1 l2] at K; exact K
    | n a => rw [Wn a hb.2.2.1 l2] at K; exact K
    | z a x d =>
      have aq : q₁ ≤ a := blk_le l1.le
      have am : mv a := ⟨hb.2.2.1, qq.trans aq, lt_of_le_of_lt (v_le.2 le_rfl) l2⟩
      by_cases hx : x = 0
      · subst hx
        have e : F β' σ' τ' (z a 0 d) = z (β' a) 0 (t a d) := by simp [F, s0', τ1 a am]
        rw [e] at okb vb ⊢
        exact Q_mid h K okb vb (t4 a am d hb.2.2.2.2 l2)
      · -- a point beyond a code: then the end of the block is reached
        have xa : x ≤ a := hb.1
        have c1 : z a x ⊥ ≤ z a x d := le_def.2 (by simp)
        have k1 := Q_mid h kb (q := z a x ⊥) xa (v_le.2 aq) c1
        have k2 := Q_trans h k1 (code_end h hS xa hx)
        have nl : n a < u := by
          by_contra q'
          exact nu (Q_mid h (Q_trans h (first _ hv (v_le.2 qq) (l1.trans l2)) k2) hu.1 pu.le (not_lt.1 q'))
        have k3 := WQ _ _ hv (mem (n a) trivial nl hb.2.2.1 l0 d0) (l1.trans l2) nl k2
        rw [Wv q₁ hq₁ (l1.trans l2), Wn a hb.2.2.1 nl] at k3
        exact Q_mid h k3 okb vb (le_n.2 (by rw [blk_F]; exact le_rfl))


/-- **Coverings are enough.** -/
theorem reach_of_cover [WellFoundedLT G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ) {u : Pt G} (hu : ok u) (lu : v ζ 0 < u)
    (first : ∀ q, ok q → v ζ 0 ≤ q → q < u → Q R (v ζ 0) q)
    (H : ∀ γ, ok γ → v ζ 0 ≤ γ → γ < u → ∀ (B L : Set Ordinal.{0}) (D : Set G), B.Finite → L.Finite → D.Finite → L ⊆ B → 0 ∈ L → ⊥ ∈ D →
      γ ∈ I B L D γ → ζ ∈ B → (∀ a ∈ B, v a 0 ≤ γ) → ∀ b₀ < ζ, (∀ a ∈ B, a < ζ → a ≤ b₀) → ∃ β σ τ, Good S B L D γ ζ b₀ β σ τ ∧ (∀ a ∈ B, β a < ζ) ∧
        ∀ a ∈ B, ζ ≤ a → ∀ y ∈ I B L D γ, Q R (v a 0) y → Q R (v (β a) 0) (F β σ τ y)) : Q R (v ζ 0) u := by
  classical
  refine ⟨.inl rfl, hu, (h _ _).2 ⟨lu.le, fun A _ Z hZ => ?_⟩⟩
  let E : Set (Mm G) := insert ⟨v ζ 0, .inl rfl⟩ (Set.range Z)
  have fE : E.Finite := (Set.finite_range Z).insert _
  obtain ⟨γ, γE, hγ⟩ := Set.exists_max_image E id fE ⟨_, .inl rfl⟩
  have γy : γ.1 < u := by
    rcases γE with rfl | ⟨i, rfl⟩
    exacts [lu, hZ i]
  have ζγ : v ζ 0 ≤ γ.1 := hγ _ (.inl rfl)
  have kγ := first γ.1 γ.2 ζγ γy
  let L : Set Ordinal.{0} := insert 0 ((fun x : Mm G => nx x.1) '' E)
  let B : Set Ordinal.{0} := L ∪ (fun x : Mm G => blk x.1) '' E
  let D : Set G := insert ⊥ ((fun x : Mm G => dx x.1) '' E)
  have fL : L.Finite := (fE.image _).insert _
  have fB : B.Finite := fL.union (fE.image _)
  have fD : D.Finite := (fE.image _).insert _
  have d0 : ⊥ ∈ D := .inl rfl
  have l0 : 0 ∈ L := .inl rfl
  have LB : L ⊆ B := Set.subset_union_left
  have EI : ∀ x ∈ E, x.1 ∈ I B L D γ.1 := fun x hx => ⟨x.2, hγ x hx, .inr ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩⟩
  have fI : (I B L D γ.1).Finite := I_fin fB fL fD
  have Bγ : ∀ a ∈ B, v a 0 ≤ γ.1 := by
    rintro a ((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact v_le.2 zero_le
    · exact v_le.2 ((nx_le x.2).trans (blk_le (hγ x hx)))
    · exact v_le.2 (blk_le (hγ x hx))
  -- parameters
  obtain ⟨hz1, hz2, kM⟩ := id kγ
  obtain ⟨m, -, m2, m3⟩ := low_ok h kM (fI.preimage (f := Subtype.val) Subtype.val_injective.injOn) ⟨v 0 0, .inl rfl⟩
    (show (v 0 0 : Pt G) < v ζ 0 from lt_v.2 ζ0)
  obtain ⟨b₀, b1, b2, b3⟩ := bound (fB.subset (s := B) (t := {a | a ∈ B ∧ a < ζ}) fun a ha => ha.1) id (fun a ha => ha.2) (blk m.1)
    (lt_v.1 m2)
  have HL : ∀ l ∈ I B L D γ.1, blk l < ζ → ∀ y y', ζ ≤ blk y → ok y → y ≤ γ.1 → b₀ < blk y' → ok y' → y' ≤ γ.1 →
      (Q R l y ↔ Q R l y') := fun l hl lζ y y' h1 h2 h3 h4 h5 h6 => by
    have := (m3 ⟨l, hl.1⟩ hl (show l < v ζ 0 from lt_v.2 lζ)).2 ⟨y, h2⟩ ⟨y', h5⟩ (show v ζ 0 ≤ y from v_le.2 h1) h3
      (show m.1 < y' from lt_of_blk (b1.trans_lt h4)) h6
    exact ⟨fun ⟨_, _, q⟩ => ⟨hl.1, h5, this.1 q⟩, fun ⟨_, _, q⟩ => ⟨hl.1, h2, this.2 q⟩⟩
  obtain ⟨β, σ, τ, g₀, βζ, cv⟩ := H γ.1 γ.2 ζγ γy B L D fB fL fD LB l0 d0 (EI γ γE) (.inr ⟨_, .inl rfl, rfl⟩) Bγ b₀ b2 fun a ha l => b3 a ⟨ha, l⟩
  have hlt : ∀ x ∈ I B L D γ.1, F β σ τ x < v ζ 0 := fun x hx => lt_v.2 (by rw [blk_F]; exact βζ _ hx.2.2.1)
  have hle : ∀ x ∈ I B L D γ.1, F β σ τ x ≤ γ.1 := fun x hx => (hlt x hx).le.trans ζγ
  have cov : ∀ x ∈ I B L D γ.1, ∀ y ∈ I B L D γ.1, Q R x y → Q R (F β σ τ x) (F β σ τ y) := fun x hx y hy k => by
    by_cases gx : ∃ a, x = v a 0 ∧ ζ ≤ a
    · obtain ⟨a, rfl, ha⟩ := gx
      have := cv a hx.2.2.1 ha y hy k
      simpa [F, g₀.s0] using this
    · exact (F_free g₀ LB h hS l0 d0 HL hle hx gx hy).1 k
  let 𝓕 : Set (Pt G → Pt G) := {f | ∃ β σ τ, f = F β σ τ ∧ Good S B L D γ.1 ζ b₀ β σ τ ∧ ∀ x ∈ I B L D γ.1, f x ≤ γ.1}
  obtain ⟨f, ⟨β', σ', τ', rfl, g, -⟩, g3, g4⟩ := least_cov (R := Q R) (O := {p | ok p}) (fun x hx => Q_refl h hx) (fun _ _ => Q_le h)
    (fun _ _ _ => Q_trans h) (fun _ _ k y hy => Q_mid h k hy) fI (fun x hx => hx.1) (fun p => ∃ a, p = v a 0 ∧ ζ ≤ a) 𝓕
    (by rintro f ⟨β, σ, τ, rfl, g, -⟩ x hx; exact F_ok g LB hx.1 hx.2.2.1 hx.2.2.2.1)
    (by rintro f ⟨β, σ, τ, rfl, g, -⟩ x hx y hy l; exact F_lt g hx.2.2 hy.2.2 l)
    (by rintro f ⟨β, σ, τ, rfl, g, hf⟩ p hp np y hy; exact F_free g LB h hS l0 d0 HL hf hp np hy)
    (by
      rintro f ⟨β, σ, τ, rfl, g, hf⟩ cov p hp u hu ⟨q, rfl, hq⟩ pu first nu k
      obtain ⟨β', σ', τ', g', e1, e2, e3, e4, e5⟩ := swap h hS fB fL fD LB l0 d0 b2 g cov hp hq hu pu first nu k
      refine ⟨_, ⟨β', σ', τ', rfl, g', fun x hx => (e2 x hx).trans (hf x hx)⟩, e2, e3, ?_, ?_⟩
      · rintro x hx ⟨a, rfl, ha⟩ (l | l)
        · exact e4 a (.inl (lt_v.1 l))
        · exact e4 a (.inr l)
      · rintro x hx ⟨a, rfl, ha⟩ l b hb l1 l2 kb
        exact e5 a hx.2.2.1 (v_le.1 l) b hb l1 l2 kb)
    _ ⟨β, σ, τ, rfl, g₀, hle⟩ cov
  have m : ∀ i, (Z i).1 ∈ I B L D γ.1 := fun i => EI _ (.inr ⟨i, rfl⟩)
  refine ⟨fun i => ⟨F β' σ' τ' (Z i).1, F_ok g LB (m i).1 (m i).2.2.1 (m i).2.2.2.1⟩, ⟨fun i j => ?_, fun i j k => ?_, fun i j => ?_⟩,
    fun i => (g3 _ (m i)).trans_lt (hlt _ (m i)), fun i l => Subtype.ext (F_low g (Z i).2 (lt_v.1 l))⟩
  · show (Z i).1 < (Z j).1 ↔ F β' σ' τ' (Z i).1 < F β' σ' τ' (Z j).1
    rw [← not_le, ← not_le, F_le g (m j).2.2 (m i).2.2]
  · exact F_PP g l0 d0 (m i).2.2 (m j).2.2 (m k).2.2
  · exact ⟨fun q => ((g4 _ (m i) _ (m j)).1 ⟨_, _, q⟩).2.2, fun q => ((g4 _ (m i) _ (m j)).2 ⟨_, _, q⟩).2.2⟩

end exchange

end LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

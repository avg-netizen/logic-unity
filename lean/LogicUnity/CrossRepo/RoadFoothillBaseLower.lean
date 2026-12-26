import LogicUnity.CrossRepo.RoadFoothillBaseBlocks

/-!
# Lowering of labels for the rule M on named points

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

A finite set of names is given by blocks, labels and places in the gaps (`I`). `F β σ τ` changes the names. Under the
conditions `Good` it keeps the order, the relation of the base (`F_PP`), and `≤₁` for all points but the powers above the
parameters (`F_free`). `reloc`: if a copy of a block has free points too far up, they can be put into the first gap.
The lowering itself is in `RoadFoothillBaseLowering`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)
open Region (refl le trans lost region bot_iff)
open RoadFoothillsMinimal (Laws laws_of)
open Pt

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

open Classical in
/-- New blocks `β`, new labels `σ`, and new places `τ` in the first gap of each block. -/
noncomputable def F (β σ : Ordinal.{0} → Ordinal.{0}) (τ : Ordinal.{0} → G → G) : Pt G → Pt G
  | v a x => v (β a) (σ x)
  | w a => w (β a)
  | z a x d => z (β a) (σ x) (if x = 0 then τ a d else d)
  | n a => n (β a)

/-- The finite set of all points up to `γ` with blocks in `B`, labels in `L`, places in `D`. -/
def I (B L : Set Ordinal.{0}) (D : Set G) (γ : Pt G) : Set (Pt G) := {p | ok p ∧ p ≤ γ ∧ blk p ∈ B ∧ nx p ∈ L ∧ dx p ∈ D}

theorem I_fin {B L : Set Ordinal.{0}} {D : Set G} {γ : Pt G} (hB : B.Finite) (hL : L.Finite) (hD : D.Finite) : (I B L D γ).Finite := by
  have : (B ×ˢ (Set.Iic 3 ×ˢ (L ×ˢ D)) : Set (Ordinal.{0} × ℕ × Ordinal.{0} × G)).Finite :=
    hB.prod ((Set.finite_Iic 3).prod (hL.prod hD))
  refine (this.preimage (f := fun p : Pt G => (blk p, kd p, nx p, dx p)) ?_).subset ?_
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨h1, h2, h3, h4⟩ := e
    cases p <;> cases q <;> simp_all
  · intro p hp
    refine ⟨hp.2.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2⟩
    cases p <;> simp

/-- What a change of names has to keep. `ζ` is the block of the point that copies, `b₀ < ζ` bounds the parameters. -/
structure Good (S : G → G → Prop) (B L : Set Ordinal.{0}) (D : Set G) (ζ b₀ : Ordinal.{0}) (β σ : Ordinal.{0} → Ordinal.{0})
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
  te : ∀ a ∈ B, ∀ d ∈ D, ∀ d' ∈ D, S (τ a d) (τ a d') ↔ S d d'

omit [LinearOrder G] [OrderBot G] in
theorem nx_le {p : Pt G} (h : ok p) : nx p ≤ blk p := by
  cases p with
  | v a x => rcases h with rfl | h; exacts [zero_le, le_of_lt h]
  | z a x d => exact h
  | _ => exact zero_le

section maps
variable {B L : Set Ordinal.{0}} {D : Set G} {ζ b₀ : Ordinal.{0}} {β σ : Ordinal.{0} → Ordinal.{0}} {τ : Ordinal.{0} → G → G}

theorem mono_le {X : Set Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ a ∈ X, ∀ b ∈ X, a < b → f a < f b) {a b : Ordinal.{0}}
    (ha : a ∈ X) (hb : b ∈ X) : f a ≤ f b ↔ a ≤ b := by
  refine ⟨fun q => not_lt.1 fun l => (hf b hb a ha l).not_ge q, fun l => ?_⟩
  rcases l.eq_or_lt with rfl | l
  exacts [le_rfl, (hf a ha b hb l).le]

theorem mono_lt {X : Set Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ a ∈ X, ∀ b ∈ X, a < b → f a < f b) {a b : Ordinal.{0}}
    (ha : a ∈ X) (hb : b ∈ X) : f a < f b ↔ a < b := by
  rw [← not_le, ← not_le, mono_le hf hb ha]

theorem mono_eq {X : Set Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ a ∈ X, ∀ b ∈ X, a < b → f a < f b) {a b : Ordinal.{0}}
    (ha : a ∈ X) (hb : b ∈ X) (e : f a = f b) : a = b :=
  le_antisymm ((mono_le hf ha hb).1 e.le) ((mono_le hf hb ha).1 e.ge)

omit [LinearOrder G] [OrderBot G] in
@[simp] theorem blk_F (p : Pt G) : blk (F β σ τ p) = β (blk p) := by cases p <;> rfl
omit [LinearOrder G] [OrderBot G] in
@[simp] theorem kd_F (p : Pt G) : kd (F β σ τ p) = kd p := by cases p <;> rfl

omit [LinearOrder G] [OrderBot G] in
theorem nx_F (s0 : σ 0 = 0) (p : Pt G) : nx (F β σ τ p) = σ (nx p) := by cases p <;> simp [F, s0]

variable (g : Good S B L D ζ b₀ β σ τ) (LB : L ⊆ B) (l0 : 0 ∈ L)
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
theorem F_free [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (l0 : 0 ∈ L) (d0 : ⊥ ∈ D) {γ : Pt G}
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
          exact ⟨τ a d', by simp [F, g.s0], (g.te a hp.2.2.1 d hp.2.2.2.2 d' hy.2.2.2.2).2 k⟩
        · rintro ⟨d', e', k⟩
          cases y <;> simp only [F, Pt.z.injEq, reduceCtorEq] at e'
          rename_i b x' d''
          obtain ⟨e1, e2, e3⟩ := e'
          have h1 : b = a := mono_eq g.bm hy.2.2.1 hp.2.2.1 e1
          have h2 : x' = 0 := mono_eq g.sm hy.2.2.2.1 l0 (e2.trans g.s0.symm)
          subst h1 h2
          rw [if_pos rfl] at e3; subst e3
          exact ⟨d'', rfl, (g.te b hp.2.2.1 d hp.2.2.2.2 d'' hy.2.2.2.2).1 k⟩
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

/-- New places in the first gap of a block, for a copy whose points may lie further up. -/
theorem reloc [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {a : Ordinal.{0}} {D : Set G} (hD : D.Finite) (K : G → Prop) (hat : G → Pt G)
    (Kd : ∀ d d', K d' → d < d' → K d) (hw : ∀ d ∈ D, K d → w a < hat d) (hz : ∀ d ∈ D, K d → d ≠ ⊥ → z a 0 ⊥ < hat d)
    (ho : ∀ d ∈ D, ∀ d' ∈ D, K d → K d' → d < d' → hat d < hat d')
    (hq : ∀ d ∈ D, ∀ d' ∈ D, K d → K d' → d ≠ ⊥ → (S d d' ↔ Q R (hat d) (hat d')))
    (hn : ∀ d ∈ D, ∀ d' ∈ D, K d → ¬ K d' → d ≠ ⊥ → ¬ S d d') :
    ∃ t : G → G, t ⊥ = ⊥ ∧ (∀ d ∈ D, ∀ d' ∈ D, d < d' → t d < t d') ∧ (∀ d ∈ D, ∀ d' ∈ D, S (t d) (t d') ↔ S d d') ∧
      ∀ d ∈ D, K d → z a 0 (t d) ≤ hat d := by
  classical
  let K1 : G → Prop := fun d => K d ∧ hat d < z a 1 ⊥
  have wit : ∀ d : G, ∃ e, d ≠ ⊥ → d < e ∧ ¬ S d e := fun d => by
    by_cases hd : d = ⊥
    · exact ⟨d, fun q => absurd hd q⟩
    · obtain ⟨e, he⟩ := hS.fin d hd; exact ⟨e, fun _ => he⟩
  choose wt wt1 using wit
  obtain ⟨d₀, hd₀⟩ := (hD.image fun d => wt (dx (hat d))).bddAbove
  have hd₀ : ∀ d ∈ D, wt (dx (hat d)) ≤ d₀ := fun d hd => hd₀ ⟨d, hd, rfl⟩
  have form : ∀ d ∈ D, d ≠ ⊥ → K1 d → hat d = z a 0 (dx (hat d)) ∧ dx (hat d) ≠ ⊥ := fun d hd nd k => by
    have l := hz d hd k.1 nd
    obtain ⟨y, e, he⟩ := zone l.le (k.2.trans_le (le_n.2 le_rfl))
    have k2 := k.2
    rw [he] at l k2 ⊢
    have : y = 0 := by rw [lt_def] at k2; simpa using k2
    subst this
    refine ⟨rfl, ?_⟩
    rintro (rfl : e = ⊥)
    exact lt_irrefl _ l
  let ι := {d : G // d ∈ D ∧ d ≠ ⊥ ∧ ¬ K1 d}
  haveI : Finite ι := (hD.subset (s := D) (t := {d | d ∈ D ∧ d ≠ ⊥ ∧ ¬ K1 d}) fun d hd => hd.1).to_subtype
  obtain ⟨f, f1, f2, f3⟩ := hS.all (ι := ι) (laws_of hS.res Subtype.val fun _ _ l => l) d₀
  let t : G → G := fun d => if d = ⊥ then ⊥ else if hd : d ∈ D ∧ d ≠ ⊥ ∧ ¬ K1 d then f ⟨d, hd⟩ else dx (hat d)
  have t0 : t ⊥ = ⊥ := if_pos rfl
  have t1 : ∀ d (hd : d ∈ D ∧ d ≠ ⊥ ∧ ¬ K1 d), t d = f ⟨d, hd⟩ := fun d hd => by simp only [t, if_neg hd.2.1, dif_pos hd]
  have t2 : ∀ d, d ≠ ⊥ → K1 d → t d = dx (hat d) := fun d nd k => by
    simp only [t, if_neg nd]; rw [dif_neg]; exact fun q => q.2.2 k
  have K1d : ∀ d ∈ D, ∀ d' ∈ D, K1 d' → d < d' → K1 d := fun d hd d' hd' k l =>
    ⟨Kd d d' k.1 l, (ho d hd d' hd' (Kd d d' k.1 l) k.1 l).trans k.2⟩
  have tb : ∀ d ∈ D, d ≠ ⊥ → t d ≠ ⊥ := fun d hd nd => by
    by_cases k : K1 d
    · rw [t2 d nd k]; exact (form d hd nd k).2
    · rw [t1 d ⟨hd, nd, k⟩]; exact (bot_le.trans_lt (f2 _)).ne'
  have cross : ∀ d ∈ D, ∀ d' ∈ D, d ≠ ⊥ → K1 d → ¬ K1 d' → d' ≠ ⊥ → wt (dx (hat d)) < t d' := fun d hd d' hd' nd k k' nd' => by
    rw [t1 d' ⟨hd', nd', k'⟩]; exact (hd₀ d hd).trans_lt (f2 _)
  have tm : ∀ d ∈ D, ∀ d' ∈ D, d < d' → t d < t d' := fun d hd d' hd' l => by
    have nd' : d' ≠ ⊥ := (bot_le.trans_lt l).ne'
    by_cases nd : d = ⊥
    · subst nd; rw [t0]; exact bot_lt_iff_ne_bot.2 (tb d' hd' nd')
    by_cases k : K1 d <;> by_cases k' : K1 d'
    · rw [t2 d nd k, t2 d' nd' k']
      have := ho d hd d' hd' k.1 k'.1 l
      rw [(form d hd nd k).1, (form d' hd' nd' k').1, lt_def] at this
      simpa using this
    · rw [t2 d nd k]
      exact ((wt1 _ (form d hd nd k).2).1).trans (cross d hd d' hd' nd k k' nd')
    · exact absurd (K1d d hd d' hd' k' l) k
    · rw [t1 d ⟨hd, nd, k⟩, t1 d' ⟨hd', nd', k'⟩]; exact f1 l
  refine ⟨t, t0, tm, fun d hd d' hd' => ?_, fun d hd k => ?_⟩
  · by_cases nd : d = ⊥
    · subst nd
      rw [t0, bot_iff hS.res, bot_iff hS.res]
      refine ⟨fun q => ?_, fun q => by rw [q, t0]⟩
      by_contra nd'; exact tb d' hd' nd' q
    rcases lt_or_ge d' d with l | l
    · exact iff_of_false (fun q => (tm d' hd' d hd l).not_ge (le hS.res q)) fun q => l.not_ge (le hS.res q)
    have nd' : d' ≠ ⊥ := fun e => nd (le_bot_iff.1 (e ▸ l))
    by_cases k : K1 d <;> by_cases k' : K1 d'
    · rw [t2 d nd k, t2 d' nd' k', hq d hd d' hd' k.1 k'.1 nd]
      conv_rhs => rw [(form d hd nd k).1, (form d' hd' nd' k').1]
      exact gap_iff h hS zero_le (form d hd nd k).2
    · refine iff_of_false (fun q => ?_) fun q => ?_
      · have := wt1 _ (form d hd nd k).2
        rw [t2 d nd k] at q
        exact this.2 (hS.res.mid q this.1.le (cross d hd d' hd' nd k k' nd').le)
      · by_cases kk : K d'
        · have := (hq d hd d' hd' k.1 kk nd).1 q
          rw [(form d hd nd k).1, Q_z h hS zero_le (form d hd nd k).2] at this
          obtain ⟨e, he, -⟩ := this
          exact k' ⟨kk, by rw [he, lt_def]; simp⟩
        · exact hn d hd d' hd' k.1 kk nd q
    · rcases l.eq_or_lt with rfl | l
      · exact absurd k' k
      · exact absurd (K1d d hd d' hd' k' l) k
    · rw [t1 d ⟨hd, nd, k⟩, t1 d' ⟨hd', nd', k'⟩]
      exact (f3 ⟨d, _⟩ ⟨d', _⟩).symm
  · by_cases nd : d = ⊥
    · subst nd; rw [t0]; exact z0_le (hw _ hd k)
    by_cases k1 : K1 d
    · rw [t2 d nd k1]; exact (form d hd nd k1).1.ge
    · have : z a 1 ⊥ ≤ hat d := not_lt.1 fun q => k1 ⟨k, q⟩
      exact le_trans (le_def.2 (by simp)) this

end LogicUnity.CrossRepo.RoadFoothillBase.Lower

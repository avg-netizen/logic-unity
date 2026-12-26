import LogicUnity.CrossRepo.RoadFoothillBaseLower

/-!
# Lowering of labels for the rule M on named points: the main step

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`swap`: if a power reaches a point after a change of names, but not before, the piece between the two can be exchanged for a
lower one. With `least` this gives:

* `lower_labels`: let the power of block `ζ` reach a value `γ = v g s` with `ζ ≤ s`. Each finite set of points up to `γ` has a copy
  with the same order, the same relation of the base and the same `≤₁`, in which the parameters stay and all labels are `< ζ`.
* `lower_copy`: so it has such a copy below the power of block `ζ`.
* `lowering`: so the power of block `ζ` reaches all further values over `g`. `loss_label`: the label at which it loses is `< ζ`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)
open Region (refl le trans lost region bot_iff)
open Pt

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}
  {B L : Set Ordinal.{0}} {D : Set G} {ζ b₀ : Ordinal.{0}} {β σ : Ordinal.{0} → Ordinal.{0}} {τ : Ordinal.{0} → G → G}

theorem PP_v {X W : Pt G} {a : Ordinal.{0}} (q : PP X (v a 0) W) : W = v a (lab X) := by
  rcases q with ⟨b, -, e, e'⟩ | ⟨b, -, e, -⟩ | ⟨b, -, e, -⟩
  · simp only [Pt.v.injEq, and_true] at e; subst e; exact e'
  · cases e
  · cases e

theorem PP_p {X Y : Pt G} (q : PP X Y Y) (k : 2 ≤ kd X) : ∃ a, Y = v a 0 := by
  rcases q with ⟨b, -, e, e'⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩
  · exact ⟨b, e⟩
  · simp at k
  · simp at k

/-- **Exchange of a piece.** -/
theorem swap [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (fB : B.Finite) (fL : L.Finite) (fD : D.Finite) (LB : L ⊆ B)
    (l0 : 0 ∈ L) (d0 : ⊥ ∈ D) {γ : Pt G} (b0 : b₀ < ζ) (g : Good S B L D ζ b₀ β σ τ)
    (cov : ∀ x ∈ I B L D γ, ∀ y ∈ I B L D γ, Q R x y → Q R (F β σ τ x) (F β σ τ y)) {q : Ordinal.{0}} {u : Pt G}
    (hp : v q 0 ∈ I B L D γ) (hq : ζ ≤ q) (hu : u ∈ I B L D γ) (pu : v q 0 < u)
    (first : ∀ x ∈ I B L D γ, v q 0 ≤ x → x < u → Q R (v q 0) x) (nu : ¬ Q R (v q 0) u)
    (k : Q R (F β σ τ (v q 0)) (F β σ τ u)) :
    ∃ β' σ' τ', Good S B L D ζ b₀ β' σ' τ' ∧ (∀ r ∈ L, σ' r ≤ σ r) ∧ (∀ x ∈ I B L D γ, F β' σ' τ' x ≤ F β σ τ x) ∧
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
      rw [← g.te a ha.1 d hd d' hd', gap_iff h hS (a := β a) (x := 0) zero_le nt]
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
  have g' : Good S B L D ζ b₀ β' σ' τ' :=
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
        · rw [τ1 a hm]; exact t3 a hm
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

/-- Room below a block whose power reaches anything. -/
theorem room' (h : ResP PM R) {ζ : Ordinal.{0}} {γ : Pt G} (kγ : Q R (v ζ 0) γ) (l : v ζ 0 < γ) {b : Ordinal.{0}} (hb : b < ζ) :
    Order.succ b < ζ := by
  have l1 : (n b : Pt G) < v ζ 0 := lt_v.2 hb
  obtain ⟨f, -, -, f3, -, f5, f6⟩ := copy h kγ (E := {n b, v ζ 0}) (by simp) (by simp) (by
    rintro x (rfl | rfl); exacts [l1.trans l, l])
  have := (f3 (n b) (by simp) (v ζ 0) (by simp) (v ζ 0) (by simp)).1 (.inl ⟨ζ, ⟨by simp, hb⟩, rfl, by simp⟩)
  rw [f6 _ (by simp) l1] at this
  obtain ⟨a, ha⟩ := PP_p this (by simp)
  have l2 := this.lt
  have l3 := f5 (v ζ 0) (by simp)
  rw [ha, lt_v] at l2 l3
  exact (Order.succ_le_of_lt l2).trans_lt l3

/-- **Lowering of labels**, for finite sets of names. -/
theorem lower_labels [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {ζ c s : Ordinal.{0}} (hs : ζ ≤ s) (sc : s < c)
    (kγ : Q R (v ζ 0) (v c s)) (fB : B.Finite) (fL : L.Finite) (fD : D.Finite) (LB : L ⊆ B) (l0 : 0 ∈ L) (d0 : ⊥ ∈ D) :
    ∃ b₀ β σ τ, Good S B L D ζ b₀ β σ τ ∧ (∀ r ∈ L, σ r < ζ) ∧ (∀ x ∈ I B L D (v c s), F β σ τ x < v c s) ∧
      ∀ x ∈ I B L D (v c s), ∀ y ∈ I B L D (v c s), Q R x y ↔ Q R (F β σ τ x) (F β σ τ y) := by
  classical
  set γ : Pt G := v c s with hγ
  have ζγ : (v ζ 0 : Pt G) < γ := lt_of_blk (hs.trans_lt sc)
  have fI : (I B L D γ).Finite := I_fin fB fL fD
  have ζ0 : 0 < ζ := by
    obtain ⟨f, -, -, -, -, f5, -⟩ := copy h kγ (E := {v ζ 0}) (by simp) (by simp) (by rintro x rfl; exact ζγ)
    exact (zero_le).trans_lt (lt_v.1 (f5 _ rfl))
  have suc : ∀ b < ζ, Order.succ b < ζ := fun b hb => room' h kγ ζγ hb
  -- parameters
  obtain ⟨hz1, hz2, kM⟩ := id kγ
  obtain ⟨m, -, m2, m3⟩ := low_ok h kM (fI.preimage (f := Subtype.val) Subtype.val_injective.injOn) ⟨v 0 0, .inl rfl⟩
    (show (v 0 0 : Pt G) < v ζ 0 from lt_v.2 ζ0)
  obtain ⟨b₀, b1, b2, b3⟩ := bound (fB.subset (s := B) (t := {a | a ∈ B ∧ a < ζ}) fun a ha => ha.1) id (fun a ha => ha.2) (blk m.1)
    (lt_v.1 m2)
  have HL : ∀ l ∈ I B L D γ, blk l < ζ → ∀ y y', ζ ≤ blk y → ok y → y ≤ γ → b₀ < blk y' → ok y' → y' ≤ γ →
      (Q R l y ↔ Q R l y') := fun l hl lζ y y' h1 h2 h3 h4 h5 h6 => by
    have := (m3 ⟨l, hl.1⟩ hl (show l < v ζ 0 from lt_v.2 lζ)).2 ⟨y, h2⟩ ⟨y', h5⟩ (show v ζ 0 ≤ y from v_le.2 h1) h3
      (show m.1 < y' from lt_of_blk (b1.trans_lt h4)) h6
    exact ⟨fun ⟨_, _, q⟩ => ⟨hl.1, h5, this.1 q⟩, fun ⟨_, _, q⟩ => ⟨hl.1, h2, this.2 q⟩⟩
  -- the first change of names: the labels `≥ ζ` go down
  let cnt : Ordinal.{0} → ℕ := fun r => (fL.toFinset.filter fun t => ζ ≤ t ∧ t < r).card
  have cntm : ∀ r ∈ L, ζ ≤ r → ∀ t, r < t → cnt r < cnt t := fun r hr hζ t l =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.trans l⟩).2 ⟨r, by simp [hr, hζ, l], by simp⟩)
  let σ₀ : Ordinal.{0} → Ordinal.{0} := fun r => if ζ ≤ r then Order.succ^[cnt r + 1] b₀ else r
  have it : ∀ k : ℕ, Order.succ^[k] b₀ < ζ := fun k => by
    induction k with
    | zero => exact b2
    | succ k ih => rw [Function.iterate_succ_apply']; exact suc _ ih
  have itm : StrictMono fun k : ℕ => Order.succ^[k] b₀ := strictMono_nat_of_lt_succ fun k => by
    rw [Function.iterate_succ_apply']; exact Order.lt_succ _
  have σh : ∀ r, ζ ≤ r → σ₀ r = Order.succ^[cnt r + 1] b₀ := fun r hr => if_pos hr
  have σl : ∀ r, r < ζ → σ₀ r = r := fun r hr => if_neg (not_le.2 hr)
  have σζ : ∀ r, σ₀ r < ζ := fun r => by
    rcases lt_or_ge r ζ with l | l
    · rw [σl r l]; exact l
    · rw [σh r l]; exact it _
  have σr : ∀ r, σ₀ r ≤ r := fun r => by
    rcases lt_or_ge r ζ with l | l
    · exact (σl r l).le
    · exact (σζ r).le.trans l
  have g₀ : Good S B L D ζ b₀ id σ₀ fun _ d => d :=
    { bm := fun _ _ _ _ l => l
      sm := fun r hr t ht l => by
        rcases lt_or_ge t ζ with l1 | l1
        · rw [σl r (l.trans l1), σl t l1]; exact l
        · rcases lt_or_ge r ζ with l2 | l2
          · rw [σl r l2, σh t l1]
            exact (b3 r ⟨LB hr, l2⟩).trans_lt (itm (Nat.succ_pos _))
          · rw [σh r l2, σh t l1]; exact itm (Nat.succ_lt_succ (cntm r hr l2 t l))
      s0 := σl 0 ζ0
      sb := fun r _ => σr r
      bl := fun _ _ => rfl
      sl := σl
      tl := fun _ _ _ => rfl
      bh := fun a _ l => b2.trans_le l
      t0 := fun _ _ => rfl
      tm := fun _ _ _ _ _ _ l => l
      te := fun _ _ _ _ _ _ => Iff.rfl }
  have hid : ∀ x : Pt G, F id σ₀ (fun _ d => d) x ≤ x := fun x => by
    rw [le_def, blk_F, kd_F, nx_F g₀.s0]
    refine .inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩
    rcases (σr (nx x)).lt_or_eq with e | e
    · exact .inl e
    · exact .inr ⟨e, by cases x <;> simp [F]⟩
  have hlt : ∀ x ∈ I B L D γ, F id σ₀ (fun _ d => d) x < γ := fun x hx => by
    have := hx.2.1
    rw [hγ, le_def] at this; rw [hγ, lt_def, blk_F, kd_F, nx_F g₀.s0]
    rcases this with q | ⟨q, q' | ⟨q', -⟩⟩
    · exact .inl q
    · simp at q'
    · exact .inr ⟨q, .inr ⟨q', .inl ((σζ _).trans_le hs)⟩⟩
  let 𝓕 : Set (Pt G → Pt G) := {f | ∃ β σ τ, f = F β σ τ ∧ Good S B L D ζ b₀ β σ τ ∧ (∀ r ∈ L, σ r ≤ σ₀ r) ∧ ∀ x ∈ I B L D γ, f x ≤ γ}
  obtain ⟨f, ⟨β, σ, τ, rfl, g, g1, -⟩, g3, g4⟩ := least (R := Q R) (O := {p | ok p}) (fun x hx => Q_refl h hx) (fun _ _ => Q_le h)
    (fun _ _ _ => Q_trans h) (fun _ _ k y hy => Q_mid h k hy) fI (fun x hx => hx.1) (fun p => ∃ a, p = v a 0 ∧ ζ ≤ a) 𝓕
    (by rintro f ⟨β, σ, τ, rfl, g, -⟩ x hx; exact F_ok g LB hx.1 hx.2.2.1 hx.2.2.2.1)
    (by rintro f ⟨β, σ, τ, rfl, g, -⟩ x hx y hy l; exact F_lt g hx.2.2 hy.2.2 l)
    (by rintro f ⟨β, σ, τ, rfl, g, -, hf⟩ p hp np y hy; exact F_free g LB h hS l0 d0 HL hf hp np hy)
    (by
      rintro f ⟨β, σ, τ, rfl, g, g1, hf⟩ cov p hp u hu ⟨q, rfl, hq⟩ pu first nu k
      obtain ⟨β', σ', τ', g', e1, e2, e3, e4, e5⟩ := swap h hS fB fL fD LB l0 d0 b2 g cov hp hq hu pu first nu k
      refine ⟨_, ⟨β', σ', τ', rfl, g', fun r hr => (e1 r hr).trans (g1 r hr), fun x hx => (e2 x hx).trans (hf x hx)⟩, e2, e3, ?_, ?_⟩
      · rintro x hx ⟨a, rfl, ha⟩ (l | l)
        · exact e4 a (.inl (lt_v.1 l))
        · exact e4 a (.inr l)
      · rintro x hx ⟨a, rfl, ha⟩ l b hb l1 l2 kb
        exact e5 a hx.2.2.1 (v_le.1 l) b hb l1 l2 kb)
    _ ⟨id, σ₀, fun _ d => d, rfl, g₀, fun _ _ => le_rfl, fun x hx => (hlt x hx).le⟩ (fun x _ => hid x)
    (by rintro x hx ⟨a, rfl, ha⟩; simp [F, g₀.s0])
  exact ⟨b₀, β, σ, τ, g, fun r hr => (g1 r hr).trans_lt (σζ r), fun x hx => (g3 x hx).trans_lt (hlt x hx), g4⟩

/-- Each finite set of points up to `v c s` has an exact copy below the power of block `ζ`. -/
theorem lower_copy [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {ζ c s : Ordinal.{0}} (hs : ζ ≤ s) (sc : s < c)
    (kγ : Q R (v ζ 0) (v c s)) {E : Set (Pt G)} (fE : E.Finite) (hE : ∀ x ∈ E, ok x ∧ x ≤ v c s) :
    ∃ f : Pt G → Pt G, (∀ x ∈ E, ok (f x)) ∧ (∀ x ∈ E, ∀ y ∈ E, x < y ↔ f x < f y) ∧
      (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, PP x y z ↔ PP (f x) (f y) (f z)) ∧ (∀ x ∈ E, ∀ y ∈ E, Q R x y ↔ Q R (f x) (f y)) ∧
      (∀ x ∈ E, f x < v ζ 0) ∧ ∀ x ∈ E, x < v ζ 0 → f x = x := by
  let L : Set Ordinal.{0} := insert 0 (nx '' E)
  let B : Set Ordinal.{0} := L ∪ blk '' E
  let D : Set G := insert ⊥ (dx '' E)
  have fL : L.Finite := (fE.image _).insert _
  have fB : B.Finite := fL.union (fE.image _)
  have fD : D.Finite := (fE.image _).insert _
  have d0 : ⊥ ∈ D := .inl rfl
  have l0 : 0 ∈ L := .inl rfl
  have EI : ∀ x ∈ E, x ∈ I B L D (v c s) := fun x hx => ⟨(hE x hx).1, (hE x hx).2, .inr ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩⟩
  have LB : L ⊆ B := Set.subset_union_left
  obtain ⟨b₀, β, σ, τ, g, -, g2, g3⟩ := lower_labels h hS hs sc kγ fB fL fD LB l0 d0
  have ok' : ∀ x ∈ E, ok (F β σ τ x) := fun x hx => F_ok g LB (EI x hx).1 (EI x hx).2.2.1 (EI x hx).2.2.2.1
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := copy h kγ (fE.image (F β σ τ)) (by rintro _ ⟨x, hx, rfl⟩; exact ok' x hx)
    (by rintro _ ⟨x, hx, rfl⟩; exact g2 x (EI x hx))
  have m : ∀ x ∈ E, F β σ τ x ∈ F β σ τ '' E := fun x hx => ⟨x, hx, rfl⟩
  refine ⟨fun x => f (F β σ τ x), fun x hx => f1 _ (m x hx), fun x hx y hy => ?_, fun x hx y hy z hz => ?_, fun x hx y hy => ?_,
    fun x hx => f5 _ (m x hx), fun x hx l => ?_⟩
  · refine Iff.trans ?_ (f2 _ (m x hx) _ (m y hy))
    rw [← not_le, ← not_le, F_le g (EI y hy).2.2 (EI x hx).2.2]
  · exact (F_PP g l0 d0 (EI x hx).2.2 (EI y hy).2.2 (EI z hz).2.2).trans (f3 _ (m x hx) _ (m y hy) _ (m z hz))
  · exact (g3 x (EI x hx) y (EI y hy)).trans (f4 _ (m x hx) _ (m y hy))
  · have e := F_low g (hE x hx).1 (lt_v.1 l)
    have := f6 _ (m x hx) (by rw [e]; exact l)
    exact this.trans e

/-- **A power that reaches a value whose label is not below it reaches all further values of that block.** -/
theorem lowering [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {ζ c s : Ordinal.{0}} (hs : ζ ≤ s) (sc : s < c)
    (kγ : Q R (v ζ 0) (v c s)) : Q R (v ζ 0) (w c) := by
  suffices H : ∀ y : Mm G, v c s ≤ y.1 → y.1 ≤ w c → Q R (v ζ 0) y.1 from
    H ⟨w c, trivial⟩ (lt_def.2 (by simp)).le le_rfl
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
  intro l1 l2
  rcases l1.eq_or_lt with e | l1
  · rw [← e]; exact kγ
  have ζc : (v ζ 0 : Pt G) < v c s := lt_of_blk (hs.trans_lt sc)
  refine ⟨.inl rfl, y.2, (h _ _).2 ⟨(ζc.trans l1).le, fun A _ Z hZ => ?_⟩⟩
  let E : Set (Mm G) := insert ⟨v c s, .inr sc⟩ (Set.range Z)
  have fE : E.Finite := (Set.finite_range Z).insert _
  obtain ⟨γ, γE, hγ⟩ := Set.exists_max_image E id fE ⟨_, .inl rfl⟩
  have γy : γ < y := by
    rcases γE with rfl | ⟨i, rfl⟩
    exacts [l1, hZ i]
  have sγ : v c s ≤ γ.1 := hγ _ (.inl rfl)
  have kγ' := ih γ γy sγ ((show γ.1 < y.1 from γy).le.trans l2)
  obtain ⟨t, st, tc, e⟩ : ∃ t, s ≤ t ∧ t < c ∧ γ.1 = v c t := by
    have l3 : γ.1 < w c := (show γ.1 < y.1 from γy).trans_le l2
    have h2 := γ.2
    have eb : blk γ.1 = c := le_antisymm (blk_le l3.le) (blk_le sγ)
    generalize γ.1 = p at *
    rw [le_def] at sγ; rw [lt_def] at l3
    cases p with
    | v a x =>
      simp only [blk] at eb; subst eb
      have sx : s ≤ x := by simp at sγ; rcases sγ with q | q; exacts [q.le, q.le]
      refine ⟨x, sx, ?_, rfl⟩
      rcases h2 with rfl | h2
      · exact lt_of_le_of_lt zero_le sc
      · exact h2
    | _ => simp only [blk] at eb; subst eb; simp at l3
  rw [e] at kγ'
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := lower_copy h hS (hs.trans st) tc kγ' (E := Set.range fun i => (Z i).1) (Set.finite_range _)
    (by rintro _ ⟨i, rfl⟩; exact ⟨(Z i).2, e ▸ (hγ _ (.inr ⟨i, rfl⟩))⟩)
  have m : ∀ i, (Z i).1 ∈ Set.range fun i => (Z i).1 := fun i => ⟨i, rfl⟩
  refine ⟨fun i => ⟨f (Z i).1, f1 _ (m i)⟩, ⟨fun i j => f2 _ (m i) _ (m j), fun i j k => f3 _ (m i) _ (m j) _ (m k), fun i j => ?_⟩,
    fun i => f5 _ (m i), fun i l => Subtype.ext (f6 _ (m i) l)⟩
  exact ⟨fun q => (((f4 _ (m i) _ (m j)).1 ⟨_, _, q⟩).2).2, fun q => (((f4 _ (m i) _ (m j)).2 ⟨_, _, q⟩).2).2⟩

/-- The label at which a power loses is smaller than the power. -/
theorem loss_label [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {ζ c s : Ordinal.{0}} (sc : s < c) (k : Q R (v ζ 0) (v c s))
    (l : ¬ Q R (v ζ 0) (w c)) : s < ζ := not_le.1 fun q => l (lowering h hS q sc k)

end LogicUnity.CrossRepo.RoadFoothillBase.Lower

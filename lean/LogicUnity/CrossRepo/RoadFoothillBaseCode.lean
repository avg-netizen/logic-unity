import LogicUnity.CrossRepo.RoadFoothillBaseCost

/-!
# The base with marks: each finite set over a power has a cost

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`code`: let `γ` be the last point of a finite set of names over the power of block `c`. There is a way `t` that leads from `c` to a point
`≤ γ`, and wherever `t` leads from a power `c'` to a point `y'`, the finite set has a covering between `c'` and `y'` (`Map`). The labels may
be lowered before (`σ`).
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

open Jump (ResP Cp)
open Region (bot_iff)
open Pt Ordinal

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}
  {Λ : Ordinal.{0}} {rk : G → Ordinal.{0}}

/-- The finite sets of blocks, labels and places, and the change of labels. -/
structure Dat (Λ : Ordinal.{0}) (B L : Set Ordinal.{0}) (D : Set G) (σ : Ordinal.{0} → Ordinal.{0}) : Prop where
  fB : B.Finite
  fL : L.Finite
  fD : D.Finite
  LB : L ⊆ B
  l0 : 0 ∈ L
  d0 : ⊥ ∈ D
  s0 : σ 0 = 0
  sm : ∀ r ∈ L, ∀ s ∈ L, r < s → σ r < σ s
  sle : ∀ r ∈ L, σ r ≤ r
  sΛ : ∀ r ∈ L, σ r < Λ

/-- A covering of the points between `v c 0` and `γ` by points between `v c' 0` and `y'`. -/
structure Map (R : Mm G → Mm G → Prop) (S : G → G → Prop) (B L : Set Ordinal.{0}) (D : Set G) (σ : Ordinal.{0} → Ordinal.{0}) (c : Ordinal.{0}) (γ : Pt G)
    (c' : Ordinal.{0}) (y' : Pt G) (β : Ordinal.{0} → Ordinal.{0}) (η : Ordinal.{0} → G → G) : Prop where
  b0 : β c = c'
  bm : ∀ a ∈ B, ∀ b ∈ B, c ≤ a → a < b → v b 0 ≤ γ → β a < β b
  bl : β (blk γ) = blk y'
  hm : ∀ a ∈ B, c ≤ a → ∀ d ∈ D, ∀ d' ∈ D, z a 0 d' ≤ γ → d < d' → η a d < η a d'
  hs : ∀ a ∈ B, c ≤ a → ∀ d ∈ D, ∀ d' ∈ D, z a 0 d' ≤ γ → S d d' → S (η a d) (η a d')
  h0 : ∀ a ∈ B, c ≤ a → z a 0 ⊥ ≤ γ → η a ⊥ = ⊥
  le : ∀ p ∈ I B L D γ, v c 0 ≤ p → F β σ η p ≤ y'
  q : ∀ a ∈ B, c < a → ∀ p ∈ I B L D γ, v a 0 ≤ p → Q R (v a 0) p → Q R (v (β a) 0) (F β σ η p)

/-- The position of the end of the way for `γ`. -/
def Lp (σ : Ordinal.{0} → Ordinal.{0}) : Pt G → Option (Po G) → Prop
  | v _ x, p => (x = 0 → p = none) ∧ (x ≠ 0 → p = some (.lb (σ x)))
  | w _, p => p = some .w
  | z _ x d, p => (x = 0 → ∃ m ≤ d, p = some (.g m)) ∧ (x ≠ 0 → p = some .e)
  | n _, p => p = some .e

variable {B L : Set Ordinal.{0}} {D : Set G} {σ : Ordinal.{0} → Ordinal.{0}}

theorem Num.g1 (N : Num Λ rk) (d : G) : Λ < Λ + 1 + rk d := (lt_add_one _).trans_le le_self_add
theorem Num.g2 (N : Num Λ rk) (d : G) : Λ + 1 + rk d < Λ + Λ := by rw [add_assoc]; exact (add_lt_add_iff_left Λ).2 (N.lt d)
theorem Num.g3 (N : Num Λ rk) : Λ < Λ + Λ := (N.g1 ⊥).trans (N.g2 ⊥)

theorem Dat.pos (X : Dat Λ B L D σ) {r : Ordinal.{0}} (hr : r ∈ L) (h : r ≠ 0) : 0 < σ r := by
  have := X.sm 0 X.l0 r hr (pos_iff_ne_zero.2 h); rwa [X.s0] at this

/-- **One more position.** `γ₁` is the last point before `γ` in the same block whose way is known; `π` is the next position. -/
theorem next_pos [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (N : Num Λ rk) (X : Dat Λ B L D σ) {γ₁ γ : Pt G} {t₁ : Nm G} (hw : Wf S Λ rk t₁)
    (hγ : γ ∈ I B L D γ) (h1 : γ₁ ∈ I B L D γ₁) (l : γ₁ < γ) (eb : blk γ₁ = blk γ) (h2 : Lp σ γ₁ (lp t₁)) (np : ∀ a, γ ≠ v a 0)
    (nc : ∀ x, x ≠ 0 → x ≤ blk γ → z (blk γ) x ⊥ ≤ γ₁ → n (blk γ) < γ) :
    ∃ π, Pok S Λ π ∧ ex Λ rk (lp t₁) < ex Λ rk (some π) ∧ (∀ k, (∀ r ∈ L, σ r < k) → ∀ x, π = .lb x → x < k) ∧ 
      (∀ b, Q R (v b 0) γ → Q R (v b 0) (pt (blk γ) (some π))) ∧
      Lp σ γ (some π) ∧ ok (pt (blk γ) (some π)) ∧ ∃ hat : G → G,
        (∀ d ∈ D, γ₁ < z (blk γ) 0 d → z (blk γ) 0 d ≤ γ → ∀ m, lp t₁ = some (.g m) → m < hat d) ∧
        (∀ d ∈ D, ∀ d' ∈ D, γ₁ < z (blk γ) 0 d → z (blk γ) 0 d' ≤ γ → d < d' → hat d < hat d') ∧
        (∀ d ∈ D, ∀ d' ∈ D, γ₁ < z (blk γ) 0 d → z (blk γ) 0 d' ≤ γ → S d d' → S (hat d) (hat d')) ∧
        (γ₁ < z (blk γ) 0 ⊥ → z (blk γ) 0 ⊥ ≤ γ → hat ⊥ = ⊥) ∧
        ∀ p ∈ I B L D γ, γ₁ < p → ∀ (β : Ordinal.{0} → Ordinal.{0}) (η : Ordinal.{0} → G → G),
          (∀ d ∈ D, γ₁ < z (blk γ) 0 d → z (blk γ) 0 d ≤ γ → η (blk γ) d = hat d) → F β σ η p ≤ pt (β (blk γ)) (some π) := by
  classical
  have okγ := hγ.1
  have okγ₁ := h1.1
  have nxγ : nx γ ∈ L := hγ.2.2.2.1
  have nxγ₁ : nx γ₁ ∈ L := h1.2.2.2.1
  -- blocks between
  have bp : ∀ p, γ₁ < p → p ≤ γ → blk p = blk γ := fun p q1 q2 => le_antisymm (blk_le q2) (eb ▸ blk_le q1.le)
  have zz : ∀ {a : Ordinal.{0}} {d d' : G}, d < d' ↔ (z a 0 d : Pt G) < z a 0 d' := fun {a d d'} => by rw [lt_def]; simp
  have zz' : ∀ {a : Ordinal.{0}} {d d' : G}, d ≤ d' ↔ (z a 0 d : Pt G) ≤ z a 0 d' := fun {a d d'} => by rw [le_def]; simp
  -- positions when there is no place of the first gap to choose
  have wide : ∀ (Q' : Prop), (∀ d, z (blk γ) 0 d ≤ γ → Q') ∨ ∃ hat : G → G,
        (∀ d ∈ D, γ₁ < z (blk γ) 0 d → ∀ m, lp t₁ = some (.g m) → m < hat d) ∧
        (∀ d ∈ D, ∀ d' ∈ D, γ₁ < z (blk γ) 0 d → d < d' → hat d < hat d') ∧
        (∀ d ∈ D, ∀ d' ∈ D, γ₁ < z (blk γ) 0 d → S d d' → S (hat d) (hat d')) ∧ (γ₁ < z (blk γ) 0 ⊥ → hat ⊥ = ⊥) := by
    intro Q'
    right
    let ι := {d : G // d ∈ D ∧ d ≠ ⊥}
    haveI : Finite ι := (X.fD.subset (s := D) (t := {d | d ∈ D ∧ d ≠ ⊥}) fun d hd => hd.1).to_subtype
    let d₀ : G := match lp t₁ with
      | some (.g m) => m
      | _ => ⊥
    obtain ⟨f, f1, f2, f3⟩ := hS.all (ι := ι) (RoadFoothillsMinimal.laws_of hS.res Subtype.val fun _ _ l => l) d₀
    let hat : G → G := fun d => if hd : d ∈ D ∧ d ≠ ⊥ then f ⟨d, hd⟩ else ⊥
    have e1 : ∀ d (hd : d ∈ D ∧ d ≠ ⊥), hat d = f ⟨d, hd⟩ := fun d hd => dif_pos hd
    have e0 : hat ⊥ = ⊥ := dif_neg fun q => q.2 rfl
    refine ⟨hat, fun d hd q m e => ?_, fun d hd d' hd' _ q => ?_, fun d hd d' hd' _ q => ?_, fun _ => e0⟩
    · have nd : d ≠ ⊥ := by
        rintro rfl
        cases γ₁ with
        | z a x d1 =>
          simp only [blk] at eb; subst eb
          exact absurd q (not_lt.2 (le_def.2 (by
            rcases eq_or_ne x 0 with rfl | hx
            · simp
            · simp [pos_iff_ne_zero.2 hx])))
        | v a x =>
          rcases eq_or_ne x 0 with hx | hx
          · rw [h2.1 hx] at e; cases e
          · rw [h2.2 hx] at e; cases e
        | w a => have h2 : lp t₁ = some .w := h2; rw [h2] at e; cases e
        | n a => have h2 : lp t₁ = some .e := h2; rw [h2] at e; cases e
      rw [e1 d ⟨hd, nd⟩]
      have : d₀ = m := by simp only [d₀, e]
      exact this ▸ f2 _
    · have nd' : d' ≠ ⊥ := (bot_le.trans_lt q).ne'
      rw [e1 d' ⟨hd', nd'⟩]
      by_cases nd : d = ⊥
      · subst nd; rw [e0]; exact bot_le.trans_lt (f2 _)
      · rw [e1 d ⟨hd, nd⟩]; exact f1 q
    · by_cases nd : d = ⊥
      · subst nd; rw [(bot_iff hS.res _).1 q]; exact Region.refl hS.res _
      · have nd' : d' ≠ ⊥ := fun e => nd (le_bot_iff.1 (e ▸ Region.le hS.res q))
        rw [e1 d ⟨hd, nd⟩, e1 d' ⟨hd', nd'⟩]; exact (f3 ⟨d, hd, nd⟩ ⟨d', hd', nd'⟩).1 q
  have sml : ∀ {a' x r : Ordinal.{0}}, x ∈ L → r ∈ L → x ≤ r → (v a' (σ x) : Pt G) ≤ v a' (σ r) := fun hx hr q => by
    rcases q.lt_or_eq with q | rfl
    · exact (lt_def.2 (by simpa using X.sm _ hx _ hr q)).le
    · exact le_rfl
  -- the way before ends before the first gap or in it
  have old : lp t₁ ≠ some .e ∨ n (blk γ) < γ := by
    cases γ₁ with
    | v a x =>
      left
      rcases eq_or_ne x 0 with hx | hx
      · rw [h2.1 hx]; simp
      · rw [h2.2 hx]; simp
    | w a => left; rw [show lp t₁ = some .w from h2]; simp
    | z a x d =>
      rcases eq_or_ne x 0 with hx | hx
      · obtain ⟨m, -, e⟩ := h2.1 hx; left; rw [e]; simp
      · right; exact nc x hx (eb ▸ okγ₁) (by rw [← eb]; exact le_def.2 (by simp))
    | n a => right; rw [← eb]; exact l
  have old' : lp t₁ ≠ some .e := old.resolve_right (not_lt.2 (le_n.2 le_rfl))
  have exe : ex Λ rk (lp t₁) < Λ + Λ := by
    have := lp_ok hw
    rcases e : lp t₁ with _ | (x | _ | d | _)
    · exact zero_le.trans_lt N.g3
    · exact ((this _ e).2).trans N.g3
    · exact N.g3
    · exact N.g2 d
    · exact absurd e old'
  have big : (∀ p ∈ I B L D γ, γ₁ < p → ∀ (β : Ordinal.{0} → Ordinal.{0}) (η : Ordinal.{0} → G → G), F β σ η p ≤ pt (β (blk γ)) (some .e)) :=
    fun p hp q β η => by rw [← bp p q hp.2.1]; exact le_n.2 (by rw [blk_F])
  cases γ with
  | v a r =>
    have r0 : r ≠ 0 := fun e => np a (by rw [e])
    have ra : r < a := okγ.resolve_left r0
    have rL : r ∈ L := nxγ
    have no : ∀ d, ¬ (z a 0 d : Pt G) ≤ v a r := fun d q => by simp [le_def] at q
    refine ⟨.lb (σ r), ⟨(X.pos rL r0).ne', X.sΛ r rL⟩, ?_, fun k hk x e => by cases e; exact hk r rL, fun b k => ?_, ?_,
      .inr ((X.sle r rL).trans_lt ra), id, fun d _ _ q => absurd q (no d), fun _ _ d' _ _ q => absurd q (no d'), fun _ _ d' _ _ q => absurd q (no d'),
      fun _ q => absurd q (no _), fun p hp q β η _ => ?_⟩
    · cases γ₁ with
      | v a1 x =>
        simp only [blk] at eb; subst eb
        have xr : x < r := by simpa [lt_def] using l
        rcases eq_or_ne x 0 with hx | hx
        · rw [h2.1 hx]; exact X.pos rL r0
        · rw [h2.2 hx]; exact X.sm x nxγ₁ r rL xr
      | _ => simp only [blk] at eb; subst eb; simp [lt_def] at l
    · have q1 : (v a (σ r) : Pt G) ≤ v a r := by
        rcases (X.sle r rL).lt_or_eq with q | q
        · exact (lt_def.2 (by simpa using q)).le
        · rw [q]
      have ba : b ≤ a := v_le.1 (Q_le h k)
      exact Q_mid h k (.inr ((X.sle r rL).trans_lt ra)) (v_le.2 ba) q1
    · exact ⟨fun e => absurd e r0, fun _ => rfl⟩
    · have e := bp p q hp.2.1
      have hx := hp.2.2.2.1
      have q2 := hp.2.1
      cases p with
      | v a1 x =>
        simp only [blk] at e; subst e
        exact sml hx rL (by
          rw [le_def] at q2; simp only [blk, lt_irrefl, kd, nx, false_or, true_and] at q2
          exact q2.elim le_of_lt fun h => h.1.le)
      | _ => simp only [blk] at e; subst e; simp [le_def] at q2
  | w a =>
    have no : ∀ d, ¬ (z a 0 d : Pt G) ≤ w a := fun d q => by simp [le_def] at q
    refine ⟨.w, trivial, ?_, fun _ _ _ e => (by cases e), fun _ k => k, rfl, trivial, id, fun d _ _ q => absurd q (no d),
      fun _ _ d' _ _ q => absurd q (no d'), fun _ _ d' _ _ q => absurd q (no d'), fun _ q => absurd q (no _), fun p hp q β η _ => ?_⟩
    · cases γ₁ with
      | v a1 x =>
        rcases eq_or_ne x 0 with hx | hx
        · rw [h2.1 hx]; exact (zero_le).trans_lt (N.lt ⊥)
        · rw [h2.2 hx]; exact X.sΛ x nxγ₁
      | _ => simp only [blk] at eb; subst eb; simp [lt_def] at l
    · have e := bp p q hp.2.1
      have q2 := hp.2.1
      cases p with
      | v a1 x => simp only [blk] at e; subst e; exact (lt_def.2 (by simp [F, pt])).le
      | w a1 => simp only [blk] at e; subst e; exact le_rfl
      | _ => simp only [blk] at e; subst e; simp [le_def] at q2
  | n a =>
    obtain ⟨hat, a1, a2, a3, a4⟩ := (wide False).resolve_left fun q => q ⊥ (le_n.2 le_rfl)
    exact ⟨.e, trivial, exe, fun _ _ _ e => (by cases e), fun _ k => k, rfl, trivial, hat, fun d hd q _ => a1 d hd q, fun d hd d' hd' q _ => a2 d hd d' hd' q,
      fun d hd d' hd' q _ => a3 d hd d' hd' q, fun q _ => a4 q, fun p hp q β η _ => big p hp q β η⟩
  | z a x d =>
    rcases eq_or_ne x 0 with rfl | hx
    swap
    · have c1 : (z a 0 ⊥ : Pt G) ≤ z a x d := le_def.2 (by simp [pos_iff_ne_zero, hx])
      obtain ⟨hat, a1, a2, a3, a4⟩ := (wide False).resolve_left fun q => q ⊥ c1
      refine ⟨.e, trivial, exe, fun _ _ _ e => (by cases e), fun b k => ?_, ⟨fun e => absurd e hx, fun _ => rfl⟩, trivial, hat, fun d hd q _ => a1 d hd q,
        fun d hd d' hd' q _ => a2 d hd d' hd' q, fun d hd d' hd' q _ => a3 d hd d' hd' q, fun q _ => a4 q, fun p hp q β η _ => big p hp q β η⟩
      exact past_gap h hS hx (Q_mid h k (q := z a x ⊥) okγ (v_le.2 (show b ≤ a from v_le.1 (Q_le h k))) (le_def.2 (by simp)))
    · -- the least place that is enough
      simp only [blk] at bp eb ⊢
      let P : G → (G → G) → Prop := fun m hat =>
        (∀ d' ∈ D, γ₁ < z a 0 d' → z a 0 d' ≤ z a 0 d → ∀ m, lp t₁ = some (.g m) → m < hat d') ∧
        (∀ d₁ ∈ D, ∀ d' ∈ D, γ₁ < z a 0 d₁ → z a 0 d' ≤ z a 0 d → d₁ < d' → hat d₁ < hat d') ∧
        (∀ d₁ ∈ D, ∀ d' ∈ D, γ₁ < z a 0 d₁ → z a 0 d' ≤ z a 0 d → S d₁ d' → S (hat d₁) (hat d')) ∧
        (γ₁ < z a 0 ⊥ → z a 0 ⊥ ≤ z a 0 d → hat ⊥ = ⊥) ∧ ∀ d' ∈ D, γ₁ < z a 0 d' → z a 0 d' ≤ z a 0 d → hat d' ≤ m
      have dD : d ∈ D := hγ.2.2.2.2
      have Pd : ∃ m, ∃ hat, P m hat := by
        refine ⟨d, id, fun d' _ q _ m e => ?_, fun _ _ _ _ _ _ q => q, fun _ _ _ _ _ _ q => q, fun _ _ => rfl, fun d' _ _ q => zz'.2 q⟩
        cases γ₁ with
        | z a1 x d1 =>
          simp only [blk] at eb; subst eb
          rcases eq_or_ne x 0 with rfl | hx
          · obtain ⟨m', m1, e'⟩ := h2.1 rfl
            rw [e'] at e; cases e
            exact m1.trans_lt (zz.2 q)
          · rw [h2.2 hx] at e; cases e
        | v a x =>
          rcases eq_or_ne x 0 with hx | hx
          · rw [h2.1 hx] at e; cases e
          · rw [h2.2 hx] at e; cases e
        | w a => have h2 : lp t₁ = some .w := h2; rw [h2] at e; cases e
        | n a => have h2 : lp t₁ = some .e := h2; rw [h2] at e; cases e
      obtain ⟨m, ⟨hat, p1, p2, p3, p4, p5⟩, mmin⟩ := (wellFounded_lt (α := G)).has_min {m | ∃ hat, P m hat} Pd
      have mle : ∀ m' hat', P m' hat' → m ≤ m' := fun m' hat' q => not_lt.1 (mmin m' ⟨hat', q⟩)
      have hatd : hat d = m := by
        refine le_antisymm (p5 d dD l le_rfl) (mle _ hat ⟨p1, p2, p3, p4, fun d' hd' q1 q2 => ?_⟩)
        rcases (zz'.2 q2).lt_or_eq with q | rfl
        · exact (p2 d' hd' d dD q1 le_rfl q).le
        · exact le_rfl
      have md : m ≤ d := by
        obtain ⟨hat', hh⟩ : ∃ hat', P d hat' := by
          refine ⟨id, fun d' _ q _ m e => ?_, fun _ _ _ _ _ _ q => q, fun _ _ _ _ _ _ q => q, fun _ _ => rfl, fun d' _ _ q => zz'.2 q⟩
          cases γ₁ with
          | z a1 x d1 =>
            simp only [blk] at eb; subst eb
            rcases eq_or_ne x 0 with rfl | hx
            · obtain ⟨m', m1, e'⟩ := h2.1 rfl
              rw [e'] at e; cases e
              exact m1.trans_lt (zz.2 q)
            · rw [h2.2 hx] at e; cases e
          | v a x =>
            rcases eq_or_ne x 0 with hx | hx
            · rw [h2.1 hx] at e; cases e
            · rw [h2.2 hx] at e; cases e
          | w a => have h2 : lp t₁ = some .w := h2; rw [h2] at e; cases e
          | n a => have h2 : lp t₁ = some .e := h2; rw [h2] at e; cases e
        exact mle _ _ hh
      -- the place before holds itself
      obtain ⟨P0, fP0, q1, q2⟩ : ∃ P0 : Set G, P0.Finite ∧ (∀ m1, lp t₁ = some (.g m1) → m1 ∈ P0 ∧ ∀ e ∈ P0, e ≤ m1) ∧ ∀ m1, lp t₁ = some (.g m1) →
          ∀ g : G → G, (∀ e ∈ P0, ∀ e' ∈ P0, e < e' → g e < g e') → (∀ e ∈ P0, ∀ e' ∈ P0, S e e' → S (g e) (g e')) → m1 ≤ g m1 := by
        by_cases q : ∃ m1, lp t₁ = some (Po.g m1)
        · obtain ⟨m1, e⟩ := q
          obtain ⟨P0, a1, a2, a3, a4⟩ : Pin S m1 := lp_ok hw _ e
          refine ⟨P0, a1, fun m2 e2 => ?_, fun m2 e2 => ?_⟩ <;> (rw [e] at e2; cases e2)
          exacts [⟨a2, a3⟩, a4]
        · exact ⟨∅, Set.finite_empty, fun m1 e => absurd ⟨m1, e⟩ q, fun m1 e => absurd ⟨m1, e⟩ q⟩
      let E2 : Set G := {d' | d' ∈ D ∧ γ₁ < z a 0 d' ∧ (z a 0 d' : Pt G) ≤ z a 0 d}
      have fE2 : E2.Finite := X.fD.subset fun _ h => h.1
      have dE : d ∈ E2 := ⟨dD, l, le_rfl⟩
      let P1 : Set G := hat '' E2 ∪ {e | e ∈ P0 ∧ ∃ m1, lp t₁ = some (.g m1)}
      have pin : Pin S m := by
        refine ⟨P1, (fE2.image _).union (fP0.subset fun _ h => h.1), .inl ⟨d, dE, hatd⟩, ?_, fun g gm gs => ?_⟩
        · rintro e (⟨d', hd', rfl⟩ | ⟨he, m1, hm⟩)
          · exact p5 d' hd'.1 hd'.2.1 hd'.2.2
          · exact ((q1 m1 hm).2 e he).trans (hatd ▸ p1 d dD l le_rfl m1 hm).le
        · have hm : ∀ d' ∈ E2, hat d' ∈ P1 := fun d' q => .inl ⟨d', q, rfl⟩
          have gpre : ∀ m1, lp t₁ = some (.g m1) → m1 ≤ g m1 := fun m1 e =>
            q2 m1 e g (fun e1 h1 e2 h2 => gm e1 (.inr ⟨h1, m1, e⟩) e2 (.inr ⟨h2, m1, e⟩)) fun e1 h1 e2 h2 => gs e1 (.inr ⟨h1, m1, e⟩) e2 (.inr ⟨h2, m1, e⟩)
          have mE : ∀ {d₁ d'}, d₁ ∈ D → d' ∈ D → γ₁ < z a 0 d₁ → (z a 0 d' : Pt G) ≤ z a 0 d → d₁ ≤ d' → d₁ ∈ E2 ∧ d' ∈ E2 := fun h1 h2 h3 h4 h5 =>
            ⟨⟨h1, h3, (zz'.1 h5).trans h4⟩, h2, h3.trans_le (zz'.1 h5), h4⟩
          refine mle (g m) (fun d' => if d' = ⊥ then ⊥ else g (hat d')) ⟨fun d' hd' h3 h4 m1 e => ?_, fun d₁ h1 d' h2' h3 h4 q => ?_, fun d₁ h1 d' h2' h3 h4 q => ?_,
            fun _ _ => if_pos rfl, fun d' hd' h3 h4 => ?_⟩
          · have nd : d' ≠ ⊥ := by
              rintro rfl
              have := p1 ⊥ hd' h3 h4 m1 e
              rw [p4 h3 h4] at this
              exact not_lt_bot this
            simp only [if_neg nd]
            exact (gpre m1 e).trans_lt (gm _ (.inr ⟨(q1 m1 e).1, m1, e⟩) _ (hm d' ⟨hd', h3, h4⟩) (p1 d' hd' h3 h4 m1 e))
          · have ⟨e1, e2⟩ := mE h1 h2' h3 h4 q.le
            have nd' : d' ≠ ⊥ := (bot_le.trans_lt q).ne'
            have := gm _ (hm _ e1) _ (hm _ e2) (p2 d₁ h1 d' h2' h3 h4 q)
            simp only [if_neg nd']
            split_ifs
            · exact bot_le.trans_lt this
            · exact this
          · have ⟨e1, e2⟩ := mE h1 h2' h3 h4 (Region.le hS.res q)
            by_cases nd : d₁ = ⊥
            · subst nd; rw [(bot_iff hS.res _).1 q]; exact Region.refl hS.res _
            · have nd' : d' ≠ ⊥ := fun e => nd (le_bot_iff.1 (e ▸ Region.le hS.res q))
              simp only [if_neg nd, if_neg nd']
              exact gs _ (hm _ e1) _ (hm _ e2) (p3 d₁ h1 d' h2' h3 h4 q)
          · show (if d' = ⊥ then ⊥ else g (hat d')) ≤ g m
            split_ifs with nd
            · exact bot_le
            · rcases (p5 d' hd' h3 h4).lt_or_eq with q | q
              · exact (gm _ (hm d' ⟨hd', h3, h4⟩) _ (.inl ⟨d, dE, hatd⟩) q).le
              · rw [q]
      refine ⟨.g m, pin, ?_, fun _ _ _ e => (by cases e), fun b k => ?_, ⟨fun _ => ⟨m, md, rfl⟩, fun e => absurd rfl e⟩, zero_le, hat, p1, p2, p3, p4,
        fun p hp q β η hη => ?_⟩
      · rcases e : lp t₁ with _ | (x | _ | m1 | _)
        · exact zero_le.trans_lt ((zero_le.trans_lt (N.lt ⊥)).trans (N.g1 m))
        · exact ((lp_ok hw _ e).2).trans (N.g1 m)
        · exact N.g1 m
        · have := hatd ▸ p1 d dD l le_rfl m1 e
          exact (add_lt_add_iff_left _).2 (N.mono this)
        · exact absurd e old'
      · have ba : b ≤ a := v_le.1 (Q_le h k)
        exact Q_mid h k (q := z a 0 m) zero_le (v_le.2 ba) (zz'.1 md)
      · have e := bp p q hp.2.1
        have q2 := hp.2.1
        cases p with
        | v a1 x => simp only [blk] at e; subst e; exact (lt_def.2 (by simp [F, pt])).le
        | w a1 => simp only [blk] at e; subst e; exact (lt_def.2 (by simp [F, pt])).le
        | n a1 => simp only [blk] at e; subst e; simp [le_def] at q2
        | z a1 x d' =>
          simp only [blk] at e; subst e
          have x0 : x = 0 := by
            rw [le_def] at q2; simpa using (q2.resolve_left (lt_irrefl _)).2.resolve_left (lt_irrefl _) |>.2.elim (fun h => absurd h not_lt_zero) (·.1)
          subst x0
          have := p5 d' hp.2.2.2.2 q q2
          rw [← hη d' hp.2.2.2.2 q q2] at this
          simp only [F, X.s0, if_true, pt]
          exact zz'.1 this

theorem F_low' {c γ₁ : Pt G} {a : Ordinal.{0}} {β σ : Ordinal.{0} → Ordinal.{0}} {η : Ordinal.{0} → G → G} {hat : G → G} (hc : c ≤ γ₁) :
    F β σ (fun b d => if b = a ∧ γ₁ < z a 0 d then hat d else η b d) c = F β σ η c := by
  cases c with
  | z b x d =>
    by_cases hx : x = 0
    · subst hx
      have : ¬ (b = a ∧ γ₁ < z a 0 d) := by rintro ⟨rfl, q⟩; exact hc.not_gt q
      simp only [F, if_neg this]
    · simp only [F, if_neg hx]
  | _ => rfl

theorem F_congr {p : Pt G} {β β' σ : Ordinal.{0} → Ordinal.{0}} {η η' : Ordinal.{0} → G → G} (h1 : β (blk p) = β' (blk p))
    (h2 : η (blk p) = η' (blk p)) : F β σ η p = F β' σ η' p := by
  cases p <;> simp only [blk] at h1 h2 <;> simp [F, h1, h2]

/-- **Each finite set over a power has a cost.** -/
theorem code [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (N : Num Λ rk) (X : Dat Λ B L D σ) : ∀ γ : Pt G, γ ∈ I B L D γ → ∀ m : ℕ, ∀ c ∈ B,
    v c 0 ≤ γ → (X.fB.toFinset.filter fun b => c ≤ b).card ≤ m → ∃ t y, Wf S Λ rk t ∧ (∀ k, (∀ r ∈ L, σ r < k) → Lab t k) ∧ Ev R c y t ∧
      (∀ b, Q R (v b 0) γ → Q R (v b 0) y) ∧ blk y = blk γ ∧ Lp σ γ (lp t) ∧ ((γ = v c 0 ∨ ∃ a ∈ B, c < a ∧ Q R (v a 0) γ) → NP t) ∧
      ∀ c' y', (∀ r ∈ L, σ r < c') → Ev R c' y' t → ∃ β η, Map R S B L D σ c γ c' y' β η := by
  classical
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ihγ =>
  intro hγ m
  induction m with
  | zero =>
    intro c hc _ hm
    have : c ∈ X.fB.toFinset.filter fun b => c ≤ b := Finset.mem_filter.2 ⟨X.fB.mem_toFinset.2 hc, le_rfl⟩
    exact absurd hm (not_le.2 (Finset.card_pos.2 ⟨c, this⟩))
  | succ m ihm =>
  intro c hc cγ hm
  have okγ := hγ.1
  have dn : ∀ {p : Pt G}, p ∈ I B L D γ → p ∈ I B L D p := fun hp => ⟨hp.1, le_rfl, hp.2.2⟩
  have up : ∀ {p γ' : Pt G}, p ∈ I B L D γ' → γ' ≤ γ → p ∈ I B L D γ := fun hp l => ⟨hp.1, hp.2.1.trans l, hp.2.2⟩
  have fI : (I B L D γ).Finite := I_fin X.fB X.fL X.fD
  have vI : ∀ a ∈ B, v a 0 ≤ γ → v a 0 ∈ I B L D γ := fun a ha l => ⟨.inl rfl, l, ha, X.l0, X.d0⟩
  rcases cγ.eq_or_lt with e0 | cγ'
  · -- nothing
    subst e0
    refine ⟨.o, v c 0, trivial, fun _ _ => trivial, rfl, fun _ k => k, rfl, ⟨fun _ => rfl, fun q => absurd rfl q⟩, fun _ => trivial, ?_⟩
    rintro c' y' _ rfl
    have noz : ∀ a, c ≤ a → ∀ d, ¬ (z a 0 d : Pt G) ≤ v c 0 := fun a ha d q => by
      rw [le_def] at q; simp only [blk, kd] at q
      rcases q with q | ⟨-, q | ⟨q, -⟩⟩
      · exact ha.not_gt q
      · exact absurd q (by simp)
      · exact absurd q (by simp)
    refine ⟨fun _ => c', fun _ d => d, rfl, fun a _ b _ q1 q2 q3 => absurd (q1.trans_lt q2) (not_lt.2 (v_le.1 q3)), rfl,
      fun a _ ha d _ d' _ q => absurd q (noz a ha d'), fun a _ ha d _ d' _ q => absurd q (noz a ha d'), fun a _ ha q => absurd q (noz a ha _),
      fun p hp q => ?_, fun a _ ha p hp q => absurd (q.trans hp.2.1) (not_le.2 (lt_v.2 ha))⟩
    rw [le_antisymm hp.2.1 q]; simp [F, X.s0]
  by_cases src : ∃ x ∈ B, c < x ∧ Q R (v x 0) γ
  · -- the least power that reaches `γ`
    obtain ⟨x, ⟨xB, cx, kx⟩, xmin⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min {x | x ∈ B ∧ c < x ∧ Q R (v x 0) γ} src
    have xγ := Q_le h kx
    obtain ⟨γ₀, ⟨g1, g2⟩, g3⟩ := Set.exists_max_image {p | p ∈ I B L D γ ∧ p < v x 0} id (fI.subset fun p hp => hp.1) ⟨v c 0, vI c hc cγ, lt_v.2 cx⟩
    have cγ₀ : v c 0 ≤ γ₀ := g3 _ ⟨vI c hc cγ, lt_v.2 cx⟩
    obtain ⟨t1, y1, w1, l1, e1, r1, b1, p1, -, d1⟩ := ihγ γ₀ (g2.trans_le xγ) (dn g1) _ c hc cγ₀ le_rfl
    obtain ⟨t2, y2, w2, l2, e2, r2, b2, p2, -, d2⟩ := ihm x xB xγ (by
      have : (X.fB.toFinset.filter fun b => x ≤ b) ⊂ (X.fB.toFinset.filter fun b => c ≤ b) :=
        (Finset.ssubset_iff_of_subset fun b hb => by
          simp only [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, cx.le.trans hb.2⟩).2 ⟨c, by simp [hc], by simp [cx]⟩
      have := Finset.card_lt_card this
      omega)
    refine ⟨.ext t1 t2, y2, ⟨w1, w2⟩, fun k hk => ⟨l1 k hk, l2 k hk⟩, ⟨y1, x, e1, by rw [b1]; exact lt_v.1 g2, e2, r2 x kx⟩, r2, b2, p2, fun _ => trivial, ?_⟩
    rintro c' y' hσ ⟨y1', b', f1, f2, f3, f4⟩
    obtain ⟨β1, η1, M1⟩ := d1 c' y1' hσ f1
    have cb' : c' ≤ b' := f1.le.trans f2.le
    obtain ⟨β2, η2, M2⟩ := d2 b' y' (fun r hr => (hσ r hr).trans_le cb') f3
    have y1y : y1' ≤ y' := (lt_of_blk (f2.trans_le f3.le)).le
    let β : Ordinal.{0} → Ordinal.{0} := fun a => if a < x then β1 a else β2 a
    let η : Ordinal.{0} → G → G := fun a => if a < x then η1 a else η2 a
    have β1' : ∀ a, a < x → β a = β1 a := fun a ha => if_pos ha
    have β2' : ∀ a, x ≤ a → β a = β2 a := fun a ha => if_neg (not_lt.2 ha)
    have η1' : ∀ a, a < x → η a = η1 a := fun a ha => if_pos ha
    have η2' : ∀ a, x ≤ a → η a = η2 a := fun a ha => if_neg (not_lt.2 ha)
    have low : ∀ p, ok p → blk p ∈ B → nx p ∈ L → dx p ∈ D → p < v x 0 → p ∈ I B L D γ₀ := fun p a1 a2 a3 a4 a5 =>
      ⟨a1, g3 p ⟨⟨a1, (a5.trans_le xγ).le, a2, a3, a4⟩, a5⟩, a2, a3, a4⟩
    have zlow : ∀ a ∈ B, a < x → ∀ d ∈ D, (z a 0 d : Pt G) ≤ γ₀ := fun a ha q d hd => (low (z a 0 d) zero_le ha X.l0 hd (lt_v.2 q)).2.1
    have vlow : ∀ a ∈ B, a < x → (v a 0 : Pt G) ∈ I B L D γ₀ := fun a ha q => low (v a 0) (.inl rfl) ha X.l0 X.d0 (lt_v.2 q)
    have F1 : ∀ p : Pt G, p < v x 0 → F β σ η p = F β1 σ η1 p := fun p q => F_congr (β1' _ (lt_v.1 q)) (η1' _ (lt_v.1 q))
    have F2 : ∀ p : Pt G, v x 0 ≤ p → F β σ η p = F β2 σ η2 p := fun p q => F_congr (β2' _ (v_le.1 q)) (η2' _ (v_le.1 q))
    have β1le : ∀ a ∈ B, c ≤ a → a < x → β1 a < b' := fun a ha q q' => by
      have := M1.le _ (vlow a ha q') (v_le.2 q)
      exact lt_of_le_of_lt (by simpa [F] using blk_le this) f2
    have β2le : ∀ b ∈ B, x ≤ b → v b 0 ≤ γ → b' ≤ β2 b := fun b hb q q' => by
      rcases q.eq_or_lt with rfl | q
      · exact M2.b0.ge
      · exact M2.b0 ▸ (M2.bm x xB b hb le_rfl q q').le
    refine ⟨β, η, ?_, fun a ha b hb q1 q2 q3 => ?_, ?_, fun a ha q1 d hd d' hd' q2 => ?_, fun a ha q1 d hd d' hd' q2 => ?_, fun a ha q1 q2 => ?_,
      fun p hp q1 => ?_, fun a ha q1 p hp q2 k => ?_⟩
    · rw [β1' c cx]; exact M1.b0
    · rcases lt_or_ge b x with q | q
      · rw [β1' a (q2.trans q), β1' b q]; exact M1.bm a ha b hb q1 q2 (vlow b hb q).2.1
      · rcases lt_or_ge a x with q' | q'
        · rw [β1' a q', β2' b q]; exact (β1le a ha q1 q').trans_le (β2le b hb q q3)
        · rw [β2' a q', β2' b q]; exact M2.bm a ha b hb q' q2 q3
    · rw [β2' _ (v_le.1 xγ)]; exact M2.bl
    · rcases lt_or_ge a x with q | q
      · rw [η1' a q]; exact M1.hm a ha q1 d hd d' hd' (zlow a ha q d' hd')
      · rw [η2' a q]; exact M2.hm a ha q d hd d' hd' q2
    · rcases lt_or_ge a x with q | q
      · rw [η1' a q]; exact M1.hs a ha q1 d hd d' hd' (zlow a ha q d' hd')
      · rw [η2' a q]; exact M2.hs a ha q d hd d' hd' q2
    · rcases lt_or_ge a x with q | q
      · rw [η1' a q]; exact M1.h0 a ha q1 (zlow a ha q _ X.d0)
      · rw [η2' a q]; exact M2.h0 a ha q q2
    · rcases lt_or_ge p (v x 0) with q | q
      · rw [F1 p q]; exact (M1.le p (low p hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 q) q1).trans y1y
      · rw [F2 p q]; exact M2.le p hp q
    · rcases lt_or_ge a x with q | q
      · have pl : p < v x 0 := by
          by_contra q'
          have q' := not_lt.1 q'
          exact xmin a ⟨ha, q1, Q_trans h (Q_mid h k (q := v x 0) (.inl rfl) (v_le.2 q.le) q') kx⟩ q
        rw [β1' a q, F1 p pl]
        exact M1.q a ha q1 p (low p hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 pl) q2 k
      · have xp : v x 0 ≤ p := (v_le.2 q).trans q2
        rw [β2' a q, F2 p xp]
        rcases q.eq_or_lt with rfl | q
        · rw [M2.b0]
          have okp : ok (F β2 σ η2 p) := by
            have xb : ∀ r ∈ L, σ r < β2 (blk p) := fun r hr => (hσ r hr).trans_le (cb'.trans (β2le _ hp.2.2.1 (v_le.1 xp) ((v_le.2 le_rfl).trans hp.2.1)))
            have hn := hp.2.2.2.1
            cases p with
            | v b r => exact .inr (xb r hn)
            | z b r d => exact (xb r hn).le
            | _ => trivial
          refine Q_mid h f4 okp (v_le.2 ?_) (M2.le p hp xp)
          rw [blk_F]; exact β2le _ hp.2.2.1 (v_le.1 xp) ((v_le.2 le_rfl).trans hp.2.1)
        · exact M2.q a ha q p hp q2 k
  · -- one position more
    push Not at src
    set a := blk γ with ea
    have aB : a ∈ B := hγ.2.2.1
    have ca : c ≤ a := v_le.1 cγ
    have np : ∀ b, γ ≠ v b 0 := fun b e => by
      have : a = b := by rw [ea, e]; rfl
      subst this
      rcases ca.eq_or_lt with q | q
      · rw [q, ← e] at cγ'; exact lt_irrefl _ cγ'
      · refine src a aB q ?_
        conv_rhs => rw [e]
        exact Q_refl h (.inl rfl)
    have aγ : v a 0 < γ := lt_of_le_of_ne (v_le.2 le_rfl) (np a).symm
    obtain ⟨γ₁, ⟨g1, g2, g3⟩, g4⟩ := Set.exists_max_image {p | p ∈ I B L D γ ∧ p < γ ∧ (p = v c 0 ∨ ∃ b ∈ B, c < b ∧ Q R (v b 0) p)} id
      (fI.subset fun p hp => hp.1) ⟨v c 0, vI c hc cγ, cγ', .inl rfl⟩
    have aγ₁ : v a 0 ≤ γ₁ := g4 _ ⟨vI a aB aγ.le, aγ, by
      rcases ca.eq_or_lt with q | q
      · exact .inl (by rw [q])
      · exact .inr ⟨a, aB, q, Q_refl h (.inl rfl)⟩⟩
    have eb : blk γ₁ = a := le_antisymm (blk_le g2.le) (v_le.1 aγ₁)
    have un : ∀ b ∈ B, c < b → ∀ p ∈ I B L D γ, γ₁ < p → ¬ Q R (v b 0) p := fun b hb cb p hp q k => by
      rcases hp.2.1.eq_or_lt with rfl | l
      · exact src b hb cb k
      · exact (g4 p ⟨hp, l, .inr ⟨b, hb, cb, k⟩⟩).not_gt q
    have cγ₁ : v c 0 ≤ γ₁ := g4 _ ⟨vI c hc cγ, cγ', .inl rfl⟩
    -- a source of `γ₁`, if `γ₁` is not the first power
    have srcz : ∀ p ∈ I B L D γ, 1 ≤ kd p → blk p = a → p ≤ γ₁ → ∃ b ∈ B, c < b ∧ Q R (v b 0) γ₁ ∧ v b 0 ≤ p := fun p hp kp bp pl => by
      rcases g3 with rfl | ⟨b, hb, cb, k⟩
      · exfalso
        have eb : c = a := eb
        rcases le_def.1 pl with q | ⟨-, q | ⟨q, -⟩⟩
        · rw [bp, ← eb] at q; exact lt_irrefl _ q
        · exact absurd q (Nat.not_lt_zero _)
        · have q : kd p = 0 := q
          omega
      · exact ⟨b, hb, cb, k, v_le.2 (by rw [bp, ← eb]; exact v_le.1 (Q_le h k))⟩
    obtain ⟨t1, y1, w1, l1, e1, r1, b1, p1, n1, d1⟩ := ihγ γ₁ g2 (dn g1) _ c hc cγ₁ le_rfl
    obtain ⟨π, π1, π2, π3, π4, π5, π6, hat, h1, h2, h3, h4, h5⟩ := next_pos h hS N X w1 hγ (dn g1) g2 eb p1 np fun x hx xa q => by
      by_contra q'
      have zI : z a x ⊥ ≤ γ₁ := q
      rcases g3 with e | ⟨b, hb, cb, k⟩
      · rw [e] at zI eb
        rcases le_def.1 zI with q2 | ⟨-, q2 | ⟨q2, -⟩⟩
        · exact q2.ne eb.symm
        · exact absurd q2 (Nat.not_lt_zero _)
        · exact absurd q2 (by simp)
      · have ba : b ≤ a := eb ▸ v_le.1 (Q_le h k)
        exact src b hb cb (Q_mid h (past_gap h hS hx (Q_mid h k (q := z a x ⊥) xa (v_le.2 ba) zI)) okγ (v_le.2 ba) (not_lt.1 q'))
    rw [← ea] at π4 π6 h1 h2 h3 h4 h5
    have Wfp : Wf S Λ rk (.pos t1 π) := ⟨w1, n1 g3, π2, π1⟩
    refine ⟨.pos t1 π, pt a (some π), Wfp, fun k hk => ⟨l1 k hk, π3 k hk⟩, ⟨y1, e1, by rw [b1, eb], π6⟩, π4, by rw [blk_pt], π5, ?_, ?_⟩
    · rintro (q | ⟨b, hb, cb, k⟩)
      · exact absurd q (np c)
      · exact absurd k (src b hb cb)
    rintro c' y' hσ ⟨y1', f1, rfl, f3⟩
    obtain ⟨β, η1, M⟩ := d1 c' y1' hσ f1
    have st := f1.step N Wfp
    have βa : β a = blk y1' := by rw [← eb]; exact M.bl
    let η : Ordinal.{0} → G → G := fun b d => if b = a ∧ γ₁ < z a 0 d then hat d else η1 b d
    have F1 : ∀ p : Pt G, p ≤ γ₁ → F β σ η p = F β σ η1 p := fun p q => F_low' q
    have ηn : ∀ b d, ¬ (b = a ∧ γ₁ < z a 0 d) → η b d = η1 b d := fun b d q => if_neg q
    have ηy : ∀ d, γ₁ < z a 0 d → η a d = hat d := fun d q => if_pos ⟨rfl, q⟩
    have zlt : ∀ {b : Ordinal.{0}} {d d' : G}, d < d' → (z b 0 d : Pt G) < z b 0 d' := fun l => lt_def.2 (by simpa using l)
    have low : ∀ b, b < a → ∀ p : Pt G, blk p = b → p ≤ γ₁ := fun b q p e => (lt_of_blk (by rw [e, eb]; exact q)).le
    have zI : ∀ d ∈ D, (z a 0 d : Pt G) ≤ γ → z a 0 d ∈ I B L D γ := fun d hd q => ⟨zero_le, q, aB, X.l0, hd⟩
    -- blocks up to `a`
    have ba : ∀ b (p : Pt G), blk p = b → p ≤ γ → b ≤ a := fun b p e q => e ▸ blk_le q
    refine ⟨β, η, M.b0, fun b hb b' hb' q1 q2 q3 => M.bm b hb b' hb' q1 q2 (v_le.2 (by rw [eb]; exact v_le.1 q3)), by rw [blk_pt]; exact βa,
      fun b hb q1 d hd d' hd' q2 q3 => ?_, fun b hb q1 d hd d' hd' q2 q3 => ?_, fun b hb q1 q2 => ?_, fun p hp q1 => ?_, fun b hb q1 p hp q2 k => ?_⟩
    · rcases (ba b _ rfl q2).lt_or_eq with q | rfl
      · rw [ηn b d fun q' => q.ne q'.1, ηn b d' fun q' => q.ne q'.1]
        exact M.hm b hb q1 d hd d' hd' (low b q _ rfl) q3
      · by_cases k' : γ₁ < z a 0 d'
        · rw [ηy d' k']
          by_cases k : γ₁ < z a 0 d
          · rw [ηy d k]; exact h2 d hd d' hd' k q2 q3
          · have k := not_lt.1 k
            rw [ηn a d fun q' => k.not_gt q'.2]
            -- the end of the way for `γ₁`
            have a1 := M.le (z a 0 d) ⟨zero_le, k, hb, X.l0, hd⟩ (v_le.2 q1)
            rw [f1.eq, ← βa] at a1
            simp only [F, X.s0, if_true] at a1
            rcases e : lp t1 with _ | (x | _ | m1 | _) <;> rw [e] at a1 <;> simp only [pt, le_def, blk, kd, nx, dx, lt_irrefl, false_or, true_and] at a1
            · simp at a1
            · simp at a1
            · simp at a1
            · exact a1.trans_lt (h1 d' hd' k' q2 m1 e)
            · exact absurd π2 (by
                rw [e, not_lt]
                rcases π with x | _ | d1 | _
                · exact (π1.2.trans N.g3).le
                · exact N.g3.le
                · exact (N.g2 d1).le
                · exact le_rfl)
        · have k' := not_lt.1 k'
          have k := (zlt q3).trans_le k'
          rw [ηn a d fun q' => k.not_gt q'.2, ηn a d' fun q' => k'.not_gt q'.2]
          exact M.hm a hb q1 d hd d' hd' k' q3
    · rcases (ba b _ rfl q2).lt_or_eq with q | rfl
      · rw [ηn b d fun q' => q.ne q'.1, ηn b d' fun q' => q.ne q'.1]
        exact M.hs b hb q1 d hd d' hd' (low b q _ rfl) q3
      · have dd := Region.le hS.res q3
        have zz : (z a 0 d : Pt G) ≤ z a 0 d' := by
          rcases dd.lt_or_eq with q | rfl
          exacts [(zlt q).le, le_rfl]
        by_cases k' : γ₁ < z a 0 d'
        · rw [ηy d' k']
          by_cases k : γ₁ < z a 0 d
          · rw [ηy d k]; exact h3 d hd d' hd' k q2 q3
          · have k := not_lt.1 k
            exfalso
            by_cases nd : d = ⊥
            · subst nd; rw [(bot_iff hS.res _).1 q3] at k'; exact k.not_gt k'
            · obtain ⟨b0, a1, a2, a3, a4⟩ := srcz _ (zI d hd (zz.trans q2)) (by simp) rfl k
              refine un b0 a1 a2 _ (zI d' hd' q2) k' (Q_trans h (Q_mid h a3 zero_le a4 k) ?_)
              exact (gap_iff h hS (a := a) (x := 0) zero_le nd).1 q3
        · have k' := not_lt.1 k'
          have k := zz.trans k'
          rw [ηn a d fun q' => k.not_gt q'.2, ηn a d' fun q' => k'.not_gt q'.2]
          exact M.hs a hb q1 d hd d' hd' k' q3
    · rcases (ba b _ rfl q2).lt_or_eq with q | rfl
      · rw [ηn b ⊥ fun q' => q.ne q'.1]; exact M.h0 b hb q1 (low b q _ rfl)
      · by_cases k : γ₁ < z a 0 ⊥
        · rw [ηy _ k]; exact h4 k q2
        · rw [ηn a ⊥ fun q' => k q'.2]; exact M.h0 a hb q1 (not_lt.1 k)
    · rcases le_or_gt p γ₁ with q | q
      · rw [F1 p q]; exact (M.le p ⟨hp.1, q, hp.2.2⟩ q1).trans st.le
      · rw [← βa]; exact h5 p hp q β η fun d _ q' _ => ηy d q'
    · have q : p ≤ γ₁ := not_lt.1 fun q => un b hb q1 p hp q k
      rw [F1 p q]; exact M.q b hb q1 p ⟨hp.1, q, hp.2.2⟩ q2 k

end LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

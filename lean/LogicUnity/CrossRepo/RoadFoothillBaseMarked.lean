import LogicUnity.CrossRepo.RoadFoothillBaseReach

/-!
# One collapse and lowering of labels over the same base

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`collapse_loc`, `closed_loc`: `Label.collapse` and `Label.closed` for a relation `R` that has copies up to values of the rule
(`Loc`) and need not be `≤₁` over the rule alone. The proofs are those of the two theorems.

`PV` is the rule `p (c, v a 0) = v a (lab c)` alone, for all lower `c`, without the marks of `RoadFoothillBaseBlocks`. `loc_PV`: `≤₁`
over the base with the marks has copies for `PV`. `marked_collapse`: so each power that reaches everything has the closed terms
of one collapse below it. The base is the one of `lowering`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Label

open Jump (Cp ResP)

variable {M : Type*} [LinearOrder M] {P : M → M → M → Prop} {R : M → M → Prop} {lt : M → M → Prop} {m₀ : M} {cd : M → M}

theorem collapse_loc [WellFoundedLT M] (H : Rule P lt) (h : Loc P R) (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β)
    {α : M} (hα : ∀ β, α ≤ β → R α β) (hP : ∃ x z, P x α z) :
    ∃ ϑ : Tm M → M → M, (∀ e a, Good α e → a < α → ϑ e a < α ∧ Good (ϑ e a) e ∧ a < ϑ e a ∧
        (∃ x z, P x (ϑ e a) z) ∧ ∀ v < ϑ e a, ∃ g x z, v < g ∧ g < ϑ e a ∧ P x g z) ∧
      ∀ e a e' a', Good α e → a < α → Good α e' → a' < α → Lt lt e e' ∨ e = e' ∧ lt a a' →
        Good (ϑ e' a') e → a < ϑ e' a' → ϑ e a < ϑ e' a' := by
  classical
  have ex : ∀ (t : Tm M), Good α t → ∀ m, α ≤ m → ∃ z, Re P R m t z := by
    intro t
    induction t with
    | nil => exact fun _ m _ => ⟨m, rfl⟩
    | cons e a l ihe ihl =>
      intro g0 m hm
      obtain ⟨μ, h1, ⟨x', z', h2⟩, h3⟩ := big m
      have αμ := hm.trans_lt h1
      obtain ⟨u, hu⟩ := H.total _ a _ _ h2 (g0.2.1.trans αμ)
      obtain ⟨x, hx⟩ := ihe g0.1 μ αμ.le
      have μx := re_ge H e μ x hx
      obtain ⟨g, k1, ⟨x'', z'', k2⟩, -⟩ := big x
      have μg := μx.trans_lt k1
      obtain ⟨y, hy⟩ := H.total _ a _ _ k2 (g0.2.1.trans (αμ.trans μg))
      have gy := H.up _ _ _ hy
      obtain ⟨z, hz⟩ := ihl g0.2.2 y (αμ.le.trans (μg.le.trans gy))
      exact ⟨z, μ, u, x, g, y, h1, hu, hx, k1, hy, h3 _ (μg.le.trans gy), hz⟩
  have small : ∀ e a, Good α e → a < α → ∃ κ < α, Top P R κ e a := fun e a g0 ha => by
    obtain ⟨x, hx⟩ := ex e g0 α le_rfl
    obtain ⟨x', z', h0⟩ := hP
    obtain ⟨u, hu⟩ := H.total _ a _ _ h0 ha
    obtain ⟨g, k1, ⟨x'', z'', k2⟩, -⟩ := big x
    have αg := (re_ge H e α x hx).trans_lt k1
    obtain ⟨y, hy⟩ := H.total _ a _ _ k2 (ha.trans αg)
    obtain ⟨β, hβ, ⟨x₁, z₁, hz⟩, -⟩ := big y
    have hβ' := hβ.trans_le (H.up _ _ _ hz)
    exact descend H h g0 hu hx k1 hy hz (hα z₁ (αg.le.trans ((H.up _ _ _ hy).trans hβ'.le))) hβ'
  have least : ∀ (e : Tm M) (a : M), ∃ κ, (∃ κ, Top P R κ e a) → Top P R κ e a ∧ ∀ κ', Top P R κ' e a → κ ≤ κ' := fun e a => by
    by_cases k : ∃ κ, Top P R κ e a
    · obtain ⟨m, m1, m2⟩ := (wellFounded_lt (α := M)).has_min {κ | Top P R κ e a} k
      exact ⟨m, fun _ => ⟨m1, fun κ' hκ' => not_lt.1 (m2 κ' hκ')⟩⟩
    · exact ⟨α, fun h' => absurd h' k⟩
  choose ϑ hϑ using least
  refine ⟨ϑ, fun e a g0 ha => ?_, fun e a e' a' ge ha ge' ha' l g1 g2 => ?_⟩
  · obtain ⟨κ, k1, k2⟩ := small e a g0 ha
    obtain ⟨⟨t0, u, x, g, y, t1, t2, t3, t4, t5⟩, t⟩ := hϑ e a ⟨κ, k2⟩
    refine ⟨(t κ k2).trans_lt k1, t0, H.low _ _ _ t1, ⟨_, _, t1⟩, fun v hv => ?_⟩
    have κg := (re_ge H e _ x t2).trans_lt t3
    have gy := H.up _ _ _ t4
    obtain ⟨w, w1, w2, w3⟩ := h.1 _ _ _ _ _ _ t1 t4 t5 (Fin 4) ![v, a, ϑ e a, u] (by
      intro i
      fin_cases i
      · exact hv.trans (κg.trans_le gy)
      · exact (H.low _ _ _ t1).trans (κg.trans_le gy)
      · exact κg.trans_le gy
      · exact (H.next _ _ _ _ _ _ t1 t4 κg).trans_le gy)
    have e0 : w 0 = v := w3 0 hv
    have := (w1.1 0 2).1 hv
    rw [e0] at this
    exact ⟨w 2, w 1, w 3, this, w2 2, (w1.2.1 1 2 3).1 t1⟩
  · obtain ⟨κ, -, k2⟩ := small e' a' ge' ha'
    obtain ⟨κ', e1, e2⟩ := top_lower H h (hϑ e' a' ⟨κ, k2⟩).1 l g1 g2
    exact ((hϑ e a ⟨κ', e2⟩).2 κ' e2).trans_lt e1


theorem lim_top_loc (H : Rule P lt) (h : Loc P R) (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β)
    {α : M} (hα : ∀ β, α ≤ β → R α β) (hP : ∃ x z, P x α z) : Lim P α := by
  refine ⟨hP, fun v hv => ?_⟩
  obtain ⟨x, z, hx⟩ := hP
  have xα := H.low _ _ _ hx
  obtain ⟨β₀, hβ₀, ⟨x', β, hz'⟩, -⟩ := big z
  have hβ := hβ₀.trans_le (H.up _ _ _ hz')
  have αz := H.up _ _ _ hx
  obtain ⟨w, w1, w2, w3⟩ := h.1 _ _ _ _ _ _ hx hz' (hα β (αz.trans hβ.le)) (Fin 4) ![v, x, α, z] (by
    intro i
    fin_cases i
    · exact hv.trans_le (αz.trans hβ.le)
    · exact xα.trans_le (αz.trans hβ.le)
    · exact αz.trans_lt hβ
    · exact hβ)
  have e0 : w 0 = v := w3 0 hv
  have := (w1.1 0 2).1 hv
  rw [e0] at this
  exact ⟨_, _, _, this, w2 2, (w1.2.1 1 2 3).1 hx⟩

theorem closed_loc [WellFoundedLT M] (H : Rule P lt) (h : Loc P R)
    (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β)
    (h0 : ∀ m, m₀ ≤ m) (cd1 : ∀ v w, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → Lim P w → cd m₀ < w → v < w → lt (cd v) (cd w))
    (cd2 : ∀ v, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → v ≤ cd v)
    (cd3 : ∀ v κ, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → Lim P κ → cd m₀ < κ → v < κ → cd v < κ)
    {α : M} (hα : ∀ β, α ≤ β → R α β) (hP : ∃ x z, P x α z) (hc : cd m₀ < α) :
    ∃ v : C true → M, (∀ t, v t < α) ∧ ∀ s t, CLt s t → v s < v t := by
  obtain ⟨ϑ, h1, h2⟩ := collapse_loc H h big hα hP
  have αl := lim_top_loc H h big hα hP
  have m0 : m₀ < α := by obtain ⟨x, z, hx⟩ := hP; exact (h0 x).trans_lt (H.low _ _ _ hx)
  have A : ∀ {b} (t : C b), Good α (val m₀ cd ϑ t).1 ∧ (val m₀ cd ϑ t).2 < α ∧
      ((val m₀ cd ϑ t).2 = m₀ ∨ (Lim P (val m₀ cd ϑ t).2 ∧ cd m₀ < (val m₀ cd ϑ t).2)) := by
    intro b t
    induction t with
    | nil => exact ⟨trivial, m0, .inl rfl⟩
    | zero => exact ⟨trivial, m0, .inl rfl⟩
    | cons e s l ie is il => exact ⟨⟨ie.1, cd3 _ α is.2.2 αl hc is.2.1, il.1⟩, m0, .inl rfl⟩
    | th e s ie is =>
      have k := h1 _ _ ie.1 (cd3 _ α is.2.2 αl hc is.2.1)
      refine ⟨trivial, k.1, .inr ⟨k.2.2.2, lt_of_le_of_lt ?_ k.2.2.1⟩⟩
      rcases is.2.2 with e0 | e0
      · rw [e0]
      · exact e0.2.le.trans (cd2 _ is.2.2)
  have αc : ∀ (s : C true), cd (val m₀ cd ϑ s).2 < α := fun s => cd3 _ α (A s).2.2 αl hc (A s).2.1
  have lim : ∀ (e : C false) (s : C true), Lim P (val m₀ cd ϑ (.th e s)).2 := fun e s => (h1 _ _ (A e).1 (αc s)).2.2.2
  -- the value of `ϑ` is closed under codes
  have K : ∀ (e : C false) (s c : C true), (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 →
      cd (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 := fun e s c =>
    cd3 _ _ (A c).2.2 (lim e s) ((A (.th e s)).2.2.resolve_left fun e0 => by
      have := (h1 _ _ (A e).1 (αc s)).2.2.1
      exact ((h0 _).trans_lt this).ne' e0).2
  have par : ∀ (e : C false) (s c : C true), Pr c e ∨ c = s → (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 := by
    intro e s c hc
    have k := h1 _ _ (A e).1 (αc s)
    rcases hc with hc | rfl
    · exact pr_val (fun v hv => (cd2 _ (A v).2.2).trans_lt hv) e k.2.1 c hc
    · exact (cd2 _ (A _).2.2).trans_lt k.2.2.1
  have cd1' : ∀ (s t : C true), (val m₀ cd ϑ s).2 < (val m₀ cd ϑ t).2 →
      lt (cd (val m₀ cd ϑ s).2) (cd (val m₀ cd ϑ t).2) := fun s t l =>
    cd1 _ _ (A s).2.2 ((A t).2.2.resolve_left fun e => ((h0 _).trans_lt l).ne' e).1
      ((A t).2.2.resolve_left fun e => ((h0 _).trans_lt l).ne' e).2 l
  have key : ∀ {b} (s t : C b), CLt s t → (b = false → Lt lt (val m₀ cd ϑ s).1 (val m₀ cd ϑ t).1) ∧
      (b = true → (val m₀ cd ϑ s).2 < (val m₀ cd ϑ t).2) := by
    intro b s t l
    induction l with
    | nil_cons e s l => exact ⟨fun _ => .nil_cons _ _ _, nofun⟩
    | tail e s _ ih => exact ⟨fun _ => .tail _ _ (ih.1 rfl), nofun⟩
    | @head t e s l f _ j2 _ i1 i3 =>
      refine ⟨fun _ => .head _ fun c' d' hcd ne => ?_, nofun⟩
      obtain ⟨c, d, k, rfl, rfl⟩ := hd_val t hcd
      cases e0 : f c d with
      | true => exact (i1 c d k e0).1 rfl
      | false => exact absurd ⟨by rw [j2 c d k e0], cd1' _ _ ((i3 c d k e0).2 rfl)⟩ ne
    | zero_th e s => exact ⟨nofun, fun _ => (h0 _).trans_lt (par e s s (.inr rfl))⟩
    | @fst e s e' s' _ _ _ i1 i2 i3 =>
      exact ⟨nofun, fun _ => h2 _ _ _ _ (A e).1 (αc s) (A e').1 (αc s') (.inl (i1.1 rfl))
        (good_val (K e' s') e fun c hc => (i2 c hc).2 rfl) (K e' s' _ (i3.2 rfl))⟩
    | @snd e s s' _ _ _ i1 i2 i3 =>
      exact ⟨nofun, fun _ => h2 _ _ _ _ (A e).1 (αc s) (A e).1 (αc s') (.inr ⟨rfl, cd1' _ _ (i1.2 rfl)⟩)
        (good_val (K e s') e fun c hc => (i2 c hc).2 rfl) (K e s' _ (i3.2 rfl))⟩
    | par_eq hc => exact ⟨nofun, fun _ => par _ _ _ hc⟩
    | par_lt hc _ ih => exact ⟨nofun, fun _ => (ih.2 rfl).trans (par _ _ _ hc)⟩
  exact ⟨fun t => (val m₀ cd ϑ t).2, fun t => (A t).2.1, fun s t l => (key s t l).2 rfl⟩


end LogicUnity.CrossRepo.RoadFoothillBase.Label

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)
open Label (Rule Loc C CLt closed_loc Lim)
open Pt

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

/-- The rule without the marks. -/
def PVp (X Y W : Pt G) : Prop := ∃ a, blk X < a ∧ Y = v a 0 ∧ W = v a (lab X)
def PV (X Y W : Mm G) : Prop := PVp X.1 Y.1 W.1

theorem rule_PV : Rule (PV (G := G)) fun X Y => lab X.1 < lab Y.1 where
  low := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ _ ⟨a, h, e, -⟩
    show X < Y
    rw [show Y = v a 0 from e]; exact lt_v.2 h
  up := by
    rintro _ ⟨Y, hY⟩ ⟨W, hW⟩ ⟨a, -, e, e'⟩
    show Y ≤ W
    rw [show Y = v a 0 from e, show W = _ from e']; exact v_le.2 le_rfl
  total := by
    rintro _ ⟨X, hX⟩ ⟨Y, hY⟩ _ ⟨a, -, e, -⟩ l
    have e : Y = v a 0 := e
    have l : X < Y := l
    rw [e, lt_v] at l
    exact ⟨⟨v a (lab X), .inr ((lab_le hX).trans_lt l)⟩, a, l, e, rfl⟩
  next := by
    rintro _ ⟨Y, hY⟩ ⟨W, hW⟩ _ ⟨Y', hY'⟩ _ ⟨a, -, e, e'⟩ ⟨b, -, e2, -⟩ l
    have l : Y < Y' := l
    rw [show Y = v a 0 from e, show Y' = v b 0 from e2, lt_v] at l
    show W < Y'
    rw [show W = _ from e', show Y' = v b 0 from e2]; exact lt_v.2 l
  shows := by
    rintro _ _ ⟨Y, hY⟩ ⟨W, hW⟩ ⟨W', hW'⟩ l ⟨a, -, e, e'⟩ ⟨b, -, e2, e2'⟩
    have : a = b := by have := (show Y = v a 0 from e).symm.trans e2; simpa using this
    subst this
    show W < W'
    rw [show W = _ from e', show W' = _ from e2', lt_def]
    exact .inr ⟨rfl, .inr ⟨rfl, .inl l⟩⟩

theorem lab_kd {X : Pt G} (h : kd X < 2) : lab X = 0 := by cases X <;> simp at h ⊢

/-- Copies for the rule with marks can be made copies for the rule without marks. -/
theorem loc_PV (h : ResP PM R) : Loc (PV (G := G)) R := by
  classical
  refine ⟨?_, fun _ _ _ k => h.mid k⟩
  rintro ⟨A₀, hA₀⟩ ⟨M₀, hM₀⟩ U B₀ G₀ ⟨y, hy⟩ ⟨m, m0, e, -⟩ - k A _ Z hZ
  have e : M₀ = v m 0 := e
  subst e
  have m0 : 0 < m := (zero_le).trans_lt m0
  have kQ : Q R (v m 0) y := ⟨_, _, k⟩
  have my := Q_le h kQ
  let Zs : Set (Pt G) := Set.range fun i => (Z i).1
  have fZ : Zs.Finite := Set.finite_range _
  -- the marks of the blocks, and the first codes of the labels of values
  let E1 : Set (Pt G) := ((fun x => v (blk x) 0) '' Zs ∪ (fun x => w (blk x)) '' Zs) ∪ ((fun x => n (blk x)) '' Zs ∪
    (fun x => z (nx x) (nx x) ⊥) '' Zs)
  let E : Set (Pt G) := {x | x ∈ insert (n 0) (insert (v 0 0) (Zs ∪ E1)) ∧ ok x ∧ x < y}
  have fE : E.Finite := (((((fZ.union (((fZ.image _).union (fZ.image _)).union ((fZ.image _).union (fZ.image _)))).insert _).insert _)).subset
    fun x hx => hx.1)
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := copy h kQ fE (fun x hx => hx.2.1) fun x hx => hx.2.2
  have n0 : (n 0 : Pt G) < v m 0 := lt_v.2 m0
  have v0 : (v 0 0 : Pt G) < v m 0 := lt_v.2 m0
  have en : n 0 ∈ E := ⟨.inl rfl, trivial, n0.trans_le my⟩
  have ev : v 0 0 ∈ E := ⟨.inr (.inl rfl), .inl rfl, v0.trans_le my⟩
  have fn : f (n 0) = n 0 := f6 _ en n0
  have fv : f (v 0 0) = v 0 0 := f6 _ ev v0
  have zE : ∀ x ∈ Zs, x ∈ E := by
    rintro _ ⟨i, rfl⟩; exact ⟨.inr (.inr (.inl ⟨i, rfl⟩)), (Z i).2, hZ i⟩
  have vE : ∀ x ∈ Zs, v (blk x) 0 ∈ E := fun x hx => ⟨.inr (.inr (.inr (.inl (.inl ⟨x, hx, rfl⟩)))), .inl rfl,
    lt_of_le_of_lt (v_le.2 le_rfl) (zE x hx).2.2⟩
  -- powers are recognized
  have pw : ∀ Y ∈ E, ∀ a, 0 < a → Y = v a 0 → ∃ a', f Y = v a' 0 := fun Y hY a ha e => by
    have h1 : PP (n 0) Y Y := .inl ⟨a, ⟨by simp, ha⟩, e, by simp [e]⟩
    have h2 := (f3 _ en _ hY _ hY).1 h1
    rw [fn] at h2; exact PP_p h2 (by simp)
  have pw0 : ∀ x ∈ Zs, ∃ a', f (v (blk x) 0) = v a' 0 := fun x hx => by
    rcases eq_or_ne (blk x) 0 with e | e
    · rw [e]; exact ⟨0, fv⟩
    · exact pw _ (vE x hx) _ (pos_iff_ne_zero.2 e) rfl
  -- values and marks stay values and marks
  have kl : ∀ x ∈ Zs, kd x < 2 → lab (f x) = 0 := fun x hx hk => by
    obtain ⟨a', ha'⟩ := pw0 x hx
    have xE := zE x hx
    cases x with
    | v b r =>
      by_cases hr : r = 0
      · subst hr; rw [show f (v b 0) = v a' 0 from ha']; rfl
      · have rb : r < b := xE.2.1.resolve_left hr
        have cE : z r r ⊥ ∈ E := ⟨.inr (.inr (.inr (.inr (.inr ⟨_, hx, rfl⟩)))), le_rfl,
          (lt_of_blk (show blk (z r r ⊥ : Pt G) < blk (v b r : Pt G) from rb)).trans xE.2.2⟩
        have h1 := (f3 _ cE _ (vE _ hx) _ xE).1 (.inl ⟨b, ⟨by simp, rb⟩, rfl, by simp⟩)
        rw [ha'] at h1; rw [PP_v h1]; rfl
    | w b =>
      have h1 := (f3 _ (vE _ hx) _ xE _ xE).1 (.inr (.inl ⟨b, rfl, rfl, rfl⟩))
      rw [ha'] at h1; rw [PP_w h1]; rfl
    | _ => simp at hk
  -- codes stay free points
  have kc : ∀ x ∈ Zs, ∀ a, blk x < a → v a 0 ∈ E → kd x = 2 → 2 ≤ kd (f x) := fun x hx a ha aE hk => by
    obtain ⟨a', ha'⟩ := pw0 x hx
    have nl : (n (blk x) : Pt G) < y := (lt_v.2 (show blk (n (blk x) : Pt G) < a from ha)).trans aE.2.2
    have wn : (w (blk x) : Pt G) < n (blk x) := lt_def.2 (by simp)
    have nE : n (blk x) ∈ E := ⟨.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩)))), trivial, nl⟩
    have wE : w (blk x) ∈ E := ⟨.inr (.inr (.inr (.inl (.inr ⟨x, hx, rfl⟩)))), trivial, wn.trans nl⟩
    have h1 := (f3 _ (vE x hx) _ wE _ wE).1 (.inr (.inl ⟨_, rfl, rfl, rfl⟩))
    rw [ha'] at h1; have h1 := PP_w h1
    have h2 := (f3 _ wE _ nE _ nE).1 (.inr (.inr ⟨_, rfl, rfl, rfl⟩))
    rw [h1] at h2; have h2 := PP_n h2
    have l1 : w (blk x) < x := by rw [lt_def]; cases x <;> simp at hk ⊢
    have l2 : x < n (blk x) := by rw [lt_def]; cases x <;> simp at hk ⊢
    have l1 := (f2 _ wE _ (zE x hx)).1 l1
    have l2 := (f2 _ (zE x hx) _ nE).1 l2
    rw [h1] at l1; rw [h2] at l2
    obtain ⟨a, b, e⟩ := zone (z0_le l1) l2
    rw [e]; simp
  have inj : ∀ a ∈ E, ∀ b ∈ E, f a = f b → a = b := fun a ha b hb e => le_antisymm
    (not_lt.1 fun l => ((f2 _ hb _ ha).1 l).ne e.symm) (not_lt.1 fun l => ((f2 _ ha _ hb).1 l).ne e)
  have main : ∀ X ∈ Zs, ∀ Y ∈ Zs, ∀ W ∈ Zs, PVp X Y W ↔ PVp (f X) (f Y) (f W) := fun X hX Y hY W hW => by
    have XE := zE X hX; have YE := zE Y hY; have WE := zE W hW
    constructor
    · rintro ⟨a, l, rfl, eW⟩
      obtain ⟨a', ha'⟩ := pw _ YE a ((zero_le).trans_lt l) rfl
      have l' := (f2 _ XE _ YE).1 (lt_v.2 l)
      rw [ha', lt_v] at l'
      refine ⟨a', l', ha', ?_⟩
      rcases lt_or_ge (kd X) 2 with hk | hk
      · rw [lab_kd hk] at eW; rw [kl X hX hk, eW, ha']
      · have := (f3 _ XE _ YE _ WE).1 (.inl ⟨a, ⟨hk, l⟩, rfl, eW⟩)
        rw [ha'] at this; exact PP_v this
    · rintro ⟨a', l, eY, eW⟩
      have h1 : PP (n 0) (f Y) (f Y) := .inl ⟨a', ⟨by simp, (zero_le).trans_lt l⟩, eY, by simp [eY]⟩
      rw [← fn] at h1
      obtain ⟨a, rfl⟩ := PP_p ((f3 _ en _ YE _ YE).2 h1) (by simp)
      have l' : X < v a 0 := (f2 _ XE _ YE).2 (by rw [eY]; exact lt_v.2 l)
      rw [lt_v] at l'
      refine ⟨a, l', rfl, ?_⟩
      have low : lab (f X) = 0 → W = v a 0 := fun q => inj _ WE _ YE (by rw [eW, eY, q])
      rcases lt_or_ge (kd X) 2 with hk | hk
      · rw [lab_kd hk]; exact low (kl X hX hk)
      · rcases lt_or_ge (kd (f X)) 2 with hk' | hk'
        · have : lab X = 0 := by
            cases X with
            | z b x d => exact absurd (kc _ hX a l' YE rfl) (not_le.2 hk')
            | _ => rfl
          rw [this]; exact low (lab_kd hk')
        · exact PP_v ((f3 _ XE _ YE _ WE).2 (.inl ⟨a', ⟨hk', l⟩, eY, eW⟩))
  have m : ∀ i, (Z i).1 ∈ Zs := fun i => ⟨i, rfl⟩
  refine ⟨fun i => ⟨f (Z i).1, f1 _ (zE _ (m i))⟩, ⟨fun i j => f2 _ (zE _ (m i)) _ (zE _ (m j)), fun i j k => main _ (m i) _ (m j) _ (m k),
    fun i j => ?_⟩, fun i => f5 _ (zE _ (m i)), fun i l => Subtype.ext (f6 _ (zE _ (m i)) l)⟩
  exact ⟨fun q => (((f4 _ (zE _ (m i)) _ (zE _ (m j))).1 ⟨_, _, q⟩).2).2, fun q => (((f4 _ (zE _ (m i)) _ (zE _ (m j))).2 ⟨_, _, q⟩).2).2⟩

/-- **The base of `lowering` has at least one collapse.** Below each power that reaches everything there are values for the
closed terms `0` and `ϑ (Ω·e + s)`, strictly increasing in the order of the terms. -/
theorem marked_collapse [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ)
    (hζ : ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) :
    ∃ f : C true → Mm G, (∀ t, (f t).1 < v ζ 0) ∧ ∀ s t, CLt s t → f s < f t := by
  classical
  let cd : Mm G → Mm G := fun p => ⟨z (blk p.1) (blk p.1) ⊥, le_rfl⟩
  have L : ∀ p : Mm G, Lim PV p → ∃ a, p.1 = v a 0 := fun p ⟨⟨_, _, a, _, e, _⟩, _⟩ => ⟨a, e⟩
  have mono : ∀ p q : Mm G, (∃ a, q.1 = v a 0) → p < q → blk p.1 < blk q.1 := by
    rintro ⟨p, _⟩ ⟨q, _⟩ ⟨a, e⟩ l
    have e : q = v a 0 := e
    subst e; exact lt_v.1 l
  refine closed_loc (m₀ := ⟨v 0 0, .inl rfl⟩) (cd := cd) rule_PV (loc_PV h) (fun m => ?_) (fun m => v_le.2 zero_le) ?_ ?_ ?_
    (α := ⟨v ζ 0, .inl rfl⟩) (fun β l => (hζ β.1 β.2 l).2.2) ⟨⟨v 0 0, .inl rfl⟩, ⟨v ζ 0, .inl rfl⟩, ζ, ζ0, rfl, rfl⟩
    (by show (z (blk (v 0 0 : Pt G)) (blk (v 0 0 : Pt G)) ⊥ : Pt G) < v ζ 0; exact lt_v.2 ζ0)
  · obtain ⟨μ, h1, h2⟩ := power_all hS h (blk m.1)
    exact ⟨⟨v μ 0, .inl rfl⟩, lt_v.2 h1, ⟨⟨v 0 0, .inl rfl⟩, ⟨v μ 0, .inl rfl⟩, μ, (zero_le).trans_lt h1, rfl, rfl⟩,
      fun β l => (h2 β.1 β.2 l).2.2⟩
  · intro p q _ hq _ l
    show lab (z _ _ ⊥) < lab (z _ _ ⊥)
    rw [lab_z, lab_z]; exact mono p q (L q hq) l
  · rintro ⟨p, hp⟩ hp'
    have : ∃ a, p = v a 0 := hp'.elim (fun e => ⟨0, congrArg Subtype.val e⟩) fun k => L _ k.1
    obtain ⟨a, rfl⟩ := this
    exact v_le.2 le_rfl
  · rintro p ⟨q, _⟩ _ hq _ l
    have := mono p _ (L _ hq) l
    obtain ⟨a, e⟩ := L _ hq
    have e : q = v a 0 := e
    subst e; exact lt_v.2 this

end LogicUnity.CrossRepo.RoadFoothillBase.Lower

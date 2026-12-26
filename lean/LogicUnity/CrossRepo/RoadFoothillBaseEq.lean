import LogicUnity.CrossRepo.RoadFoothillBaseValue

/-!
# The base with marks: the place is at most the rank of the word 0 3

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

* `type_le_vals`: names for the points of a well-order `Z` in a collapse of D over `Z` and an initial piece of a collapse of D nested once
  more. Then `Z` is at most as long as the latter.
* `eps_below`: in a collapse of F nested once more over two points, a point has at least `ε₀` points below it.
* `place_le`: if the order `G` of places in the gaps is at most as long as `ε₀`, the least power that reaches everything is at most the
  rank of 0 3; `place_eq`: **so it is this rank.**
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.FoothillSystems
open Set

theorem wf_sum {A B : Type} [LinearOrder A] [LinearOrder B] [WellFoundedLT A] [WellFoundedLT B] : WellFoundedLT (A ⊕ₗ B) :=
  ⟨Subrelation.wf (r := InvImage (Sum.Lex (α := A) (β := B) (· < ·) (· < ·)) ofLex) (fun {_ _} l => l)
    (InvImage.wf _ (Sum.lex_wf wellFounded_lt wellFounded_lt))⟩

/-- Each element of a collapse has a term of the nested system. -/
theorem ex_term {G : WSys} {X E : Type} [LinearOrder X] [LinearOrder E] [WellFoundedLT E] (C : Col G.D X E) (q : E) :
    ∃ p : Tm (nar G.D G.wf) X, Is C p.t p.v q ∧ ∀ e, C.Par e q ↔ e ∈ range p.v := by
  obtain ⟨N, f, hf, hr⟩ := fin_cover {e | C.Par e q} (C.par_fin q)
  obtain ⟨e, he⟩ := (fc G.D G.wf N).pull C hf q fun y hy => by rw [hr]; exact hy
  refine ⟨⟨⟨N, e, fun i => ?_⟩, f, hf⟩, he, fun e => by change _ ↔ e ∈ range f; rw [hr]; rfl⟩
  have : C.Par (f i) q := by have : f i ∈ range f := ⟨i, rfl⟩; rw [hr] at this; exact this
  obtain ⟨j, h1, h2⟩ := he.par this
  exact hf.injective h2 ▸ h1

/-- **Names over an initial piece.** -/
theorem type_le_vals {G : WSys} {X₀ E Z V : Type} [LinearOrder X₀] [LinearOrder E] [WellFoundedLT E] (K : Col G.next.D X₀ E) (e₀ : E)
    [LinearOrder Z] [WellFoundedLT Z] [LinearOrder V] [WellFoundedLT V] (C : Col G.D (Iic e₀ ⊕ₗ Z) V) (q : Z → V)
    (h1 : ∀ z x, C.Par x (q z) → x < toLex (.inr z)) (h2 : ∀ z, C.Par (toLex (.inl ⟨e₀, le_rfl⟩)) (q z))
    (h3 : ∀ z z', z < z' → q z < q z' ∨ ∃ x, C.Par x (q z') ∧ toLex (.inr z) ≤ x) :
    Ordinal.type (α := Z) (· < ·) ≤ Ordinal.type (α := E) (· < ·) := by
  classical
  let O := Iic e₀ ⊕ₗ Z
  haveI : WellFoundedLT O := wf_sum
  have il : ∀ {a b : Iic e₀}, (toLex (.inl a) : O) < toLex (.inl b) ↔ a < b := Sum.Lex.inl_lt_inl_iff
  have ir : ∀ {a b : Z}, (toLex (.inr a) : O) < toLex (.inr b) ↔ a < b := Sum.Lex.inr_lt_inr_iff
  have ilr : ∀ (a : Iic e₀) (b : Z), (toLex (.inl a) : O) < toLex (.inr b) := fun a b => Sum.Lex.inl_lt_inr a b
  have A : ∀ a : Iic e₀, ∃ s : X₀ ⊕ Tm G.next.ar (Iic e₀), (∀ x, s = .inl x → a.1 = K.at' x) ∧ ∀ p, s = .inr p → a.1 = K.th (p.map Subtype.val fun _ _ l => l) := by
    rintro ⟨a, ha⟩
    rcases K.cases a with ⟨x, hx⟩ | ⟨p, hp⟩
    · exact ⟨.inl x, fun y e => by cases e; exact hx, fun _ e => by cases e⟩
    · exact ⟨.inr ⟨p.t, fun i => ⟨p.v i, ((hp ▸ K.arg p i).le.trans ha)⟩, fun _ _ l => p.sm l⟩, fun _ e => (by cases e), fun q e => by cases e; exact hp⟩
  choose s1 s2 s3 using A
  choose t t1 t2 using fun z => ex_term C (q z)
  let j : Iic e₀ → O := fun a => toLex (.inl a)
  have hj : StrictMono j := fun _ _ l => il.2 l
  let N : O → X₀ ⊕ Tm G.next.ar O := fun o => (ofLex o).elim (fun a => (s1 a).map id fun p => p.map j hj) fun z => .inr (t z)
  have Nl : ∀ a, N (toLex (.inl a)) = (s1 a).map id fun p => p.map j hj := fun _ => rfl
  have Nr : ∀ z, N (toLex (.inr z)) = .inr (t z) := fun _ => rfl
  have cas : ∀ o : O, (∃ a, o = toLex (.inl a)) ∨ ∃ z, o = toLex (.inr z) := fun o => by
    rcases o with a | z
    · exact .inl ⟨a, rfl⟩
    · exact .inr ⟨z, rfl⟩
  have e1 : ∀ a x, N (toLex (.inl a)) = .inl x → a.1 = K.at' x := fun a x e => by
    rw [Nl] at e; rcases k : s1 a with y | p <;> rw [k] at e
    · cases e; exact s2 _ _ k
    · cases e
  have e2 : ∀ a p, N (toLex (.inl a)) = .inr p → ∃ p' : Tm G.next.ar (Iic e₀), p = p'.map j hj ∧ a.1 = K.th (p'.map Subtype.val fun _ _ l => l) := fun a p e => by
    rw [Nl] at e; rcases k : s1 a with y | p' <;> rw [k] at e
    · cases e
    · cases e; exact ⟨p', rfl, s3 _ _ k⟩
  have nam : Naming G.next.D X₀ O N := by
    refine ⟨fun o o' x x' e e' l => ?_, fun o o' x p e e' => ?_, fun o p e i => ?_, fun o o' p p' e e' l => ?_⟩
    · rcases cas o with ⟨a, rfl⟩ | ⟨z, rfl⟩
      · rcases cas o' with ⟨b, rfl⟩ | ⟨z, rfl⟩
        · have := il.1 l
          have : a.1 < b.1 := this
          rw [e1 _ _ e, e1 _ _ e'] at this; exact K.at_lt.lt_iff_lt.1 this
        · rw [Nr] at e'; cases e'
      · rw [Nr] at e; cases e
    · rcases cas o with ⟨a, rfl⟩ | ⟨z, rfl⟩
      · rcases cas o' with ⟨b, rfl⟩ | ⟨z, rfl⟩
        · obtain ⟨p', -, k⟩ := e2 _ _ e'
          refine il.2 (show a.1 < b.1 from ?_)
          rw [e1 _ _ e, k]; exact K.at_th _ _
        · exact ilr _ _
      · rw [Nr] at e; cases e
    · rcases cas o with ⟨a, rfl⟩ | ⟨z, rfl⟩
      · obtain ⟨p', rfl, k⟩ := e2 _ _ e
        exact il.2 (show (p'.v i).1 < a.1 by rw [k]; exact K.arg (p'.map Subtype.val fun _ _ l => l) i)
      · rw [Nr] at e; cases e
        exact h1 _ _ ((t2 z _).2 ⟨i, rfl⟩)
    · rcases cas o' with ⟨b, rfl⟩ | ⟨z', rfl⟩
      · rcases cas o with ⟨a, rfl⟩ | ⟨z, rfl⟩
        · obtain ⟨p1, rfl, k⟩ := e2 _ _ e
          obtain ⟨p2, rfl, k'⟩ := e2 _ _ e'
          have l : a.1 < b.1 := il.1 l
          rw [k, k'] at l
          rcases K.lt_iff.1 l with ⟨g, -⟩ | ⟨i, g⟩
          · exact .inl ((G.next.D.nat _ _ j hj _ _).1 ((G.next.D.nat _ _ Subtype.val (fun _ _ l => l) _ _).2 g))
          · rw [← k] at g; exact .inr ⟨i, hj.monotone (show a ≤ p2.v i from g)⟩
        · exact absurd l (ilr _ _).asymm
      · rw [Nr] at e'; cases e'
        rcases cas o with ⟨a, rfl⟩ | ⟨z, rfl⟩
        · obtain ⟨i, hi⟩ := (t2 z' _).1 (h2 z')
          exact .inr ⟨i, hi ▸ hj.monotone (show a.1 ≤ e₀ from a.2)⟩
        · rw [Nr] at e; cases e
          rcases h3 z z' (ir.1 l) with g | ⟨x, g1, g2⟩
          · exact .inl ((nlt_iff C (t z).sm (t z').sm (pat_self G.D G.wf _ _) (t1 z) (t1 z')).2 g)
          · obtain ⟨i, rfl⟩ := (t2 z' _).1 g1
            exact .inr ⟨i, g2⟩
  have : Ordinal.type (α := O) (· < ·) ≤ Ordinal.type (α := E) (· < ·) := (type_le_iff K).2 ⟨N, nam⟩
  exact (Ordinal.type_le_iff'.2 ⟨(OrderEmbedding.ofStrictMono (fun z : Z => (toLex (.inr z) : O)) fun _ _ l => ir.2 l).ltEmbedding⟩).trans this

end LogicUnity.FoothillSystems

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

open Jump (ResP Cp)
open LogicUnity.FoothillSystems Ordinal
open Pt

section eps
variable {E E' U : Type} [LinearOrder E] [LinearOrder E'] [LinearOrder U] {K : Col (Fn 0).next.D (Fin 2) E} (L : Lev K E')

/-- The part of the collapse that one constructor with atoms makes. -/
noncomputable def ph (x z : E) : E := L.th (T2 (show Col First.D E E' from L.C) (L.C.at' x) (L.C.at' z))

variable {L}

theorem at_lt' {x z : E} (h : x < z) : L.C.at' x < L.C.at' z := L.C.at_lt h
theorem ph_par {x z e : E} (h : x < z) : L.C.Par e (T2 (show Col First.D E E' from L.C) (L.C.at' x) (L.C.at' z)) ↔ e = x ∨ e = z :=
  (par_T2 (show Col First.D E E' from L.C) (at_lt' h)).trans (or_congr L.C.par_at L.C.par_at)
theorem ph_arg {x z : E} (h : x < z) : z < ph L x z := L.arg _ _ ((ph_par h).2 (.inr rfl))
theorem ph_lt {x z y w : E} (h : x < z) (g : y < w) (l : x < y ∨ x = y ∧ z < w) (h2 : z < ph L y w) : ph L x z < ph L y w := by
  refine L.th_lt _ _ (T2_lt _ (at_lt' h) (at_lt' g) ?_ (at_T2 _ _ (at_lt' g)) (at_T2 _ _ (at_lt' g))) fun e he => ?_
  · exact l.imp (fun l => at_lt' l) fun l => ⟨by rw [l.1], at_lt' l.2⟩
  · rcases (ph_par h).1 he with rfl | rfl
    · exact h.trans h2
    · exact h2

inductive Fr (C : Col First.D (Fin 2) U) (L : Lev K E') : U → E → Prop
  | pt (i) : Fr C L (C.at' i) (K.at' i)
  | c {x z x' z'} : x < z → x' < z' → Fr C L x x' → Fr C L z z' → Fr C L (T2 C x z) (ph L x' z')

variable {C : Col First.D (Fin 2) U}

theorem Fr.inv {u e} (h : Fr C L u e) : (∃ i, u = C.at' i ∧ e = K.at' i) ∨ ∃ x z x' z', x < z ∧ x' < z' ∧ Fr C L x x' ∧ Fr C L z z' ∧ u = T2 C x z ∧ e = ph L x' z' := by
  cases h with
  | pt i => exact .inl ⟨i, rfl, rfl⟩
  | c h1 h2 h3 h4 => exact .inr ⟨_, _, _, _, h1, h2, h3, h4, rfl, rfl⟩

theorem T2_iff {x z y w : U} (h : x < z) (g : y < w) (l : T2 C x z < T2 C y w) :
    ((x < y ∨ x = y ∧ z < w) ∧ z < T2 C y w) ∨ T2 C x z ≤ w := by
  rw [T2_eq C h, T2_eq C g] at *
  rcases C.lt_iff.1 l with ⟨h1, h2⟩ | ⟨i, h2⟩
  · exact .inl ⟨h1, h2 (1 : Fin 2)⟩
  · right
    revert i
    show ∀ i : Fin 2, _ ≤ (![y, w] : Fin 2 → U) i → _
    intro i; fin_cases i
    · exact fun k => k.trans g.le
    · exact id

theorem Fr.cmp [WellFoundedLT U] : ∀ u' u e e', Fr C L u e → Fr C L u' e' → (u < u' → e < e') ∧ (u = u' → e = e') := by
  intro u'
  induction u' using WellFoundedLT.induction with
  | ind u' ih' =>
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
  intro e e' h h'
  rcases h.inv with ⟨i, rfl, rfl⟩ | ⟨x, z, x', z', g, g', a1, a2, rfl, rfl⟩ <;>
    rcases h'.inv with ⟨j, rfl, rfl⟩ | ⟨y, w, y', w', k, k', b1, b2, rfl, rfl⟩
  · exact ⟨fun l => K.at_lt (C.at_lt.lt_iff_lt.1 l), fun e => by rw [C.at_lt.injective e]⟩
  · exact ⟨fun _ => L.pt_th _ _, fun e => absurd e (at_T2 C _ k).ne⟩
  · exact ⟨fun l => absurd l (at_T2 C _ g).asymm, fun e => absurd e (at_T2 C _ g).ne'⟩
  · have cy := ih' y (k.trans (T2_snd C k)) x _ _ a1 b1
    have cw := ih' w (T2_snd C k) z _ _ a2 b2
    constructor
    · intro l
      rcases T2_iff g k l with ⟨l1, l2⟩ | l1
      · refine ph_lt g' k' ?_ ((ih z (T2_snd C g) _ _ a2 h').1 l2)
        exact l1.imp cy.1 fun l => ⟨cy.2 l.1, cw.1 l.2⟩
      · have := ih' w (T2_snd C k) _ _ _ h b2
        rcases l1.lt_or_eq with q | q
        · exact (this.1 q).trans (ph_arg k')
        · rw [this.2 q]; exact ph_arg k'
    · intro e
      rw [T2_eq C g, T2_eq C k] at e
      have := RoadFootRankAll.c_inj (h := g) (g := k) e
      rw [cy.2 this.1, cw.2 this.2]

theorem Fr.ex [WellFoundedLT U] : ∀ u, ∃ e, Fr C L u e := C.gen {u | ∃ e, Fr C L u e} (fun i => ⟨_, .pt i⟩) fun p hp => by
  obtain ⟨⟨⟩, v, hv⟩ := p
  obtain ⟨a, ha⟩ := hp (0 : Fin 2); obtain ⟨b, hb⟩ := hp (1 : Fin 2)
  have l : v (0 : Fin 2) < v (1 : Fin 2) := hv (show (0 : Fin 2) < 1 by decide)
  have e : (⟨(), v, hv⟩ : Tm First.ar U) = ⟨(), ![v (0 : Fin 2), v (1 : Fin 2)], RoadFootRankAll.sm2 l⟩ := by congr 1; funext i; fin_cases i <;> rfl
  change ∃ e, Fr C L (C.th _) e
  rw [e, ← T2_eq C l]; exact ⟨_, .c l ((Fr.cmp _ _ _ _ ha hb).1 l) ha hb⟩

/-- **A point with at least `ε₀` points below it.** -/
theorem eps_below [WellFoundedLT E] (K : Col (Fn 1).D (Fin 2) E) : ∃ e₀ : E, ε₀ ≤ RoadFootRankLow.rk e₀ := by
  have K : Col (Fn 0).next.D (Fin 2) E := K
  obtain ⟨E', _, _, ⟨L⟩⟩ := ex_lev K
  obtain ⟨U, _, _, ⟨C⟩, hU⟩ := First.exists_eps
  let A : Col First.D E E' := L.C
  have l01 : A.at' (K.at' 0) < A.at' (K.at' 1) := at_lt' (K.at_lt (by decide))
  let q1 := T2 A (A.at' (K.at' 0)) (A.at' (K.at' 1))
  let q2 := T2 A (A.at' (K.at' 0)) q1
  have l1 : A.at' (K.at' 0) < q1 := at_T2 A _ l01
  have l12 : q1 < q2 := T2_snd A l1
  let e₀ : E := L.th (T2 A q1 q2)
  have low : ∀ u e, Fr C L u e → e < e₀ := fun u e h => by
    induction h with
    | pt i => exact L.pt_th _ _
    | @c x z x' z' _ g _ _ i1 i2 =>
      refine L.th_lt _ _ (T2_lt A (at_lt' g) l12 (.inl (at_T2 A _ l01)) (at_T2 A _ l12) (at_T2 A _ l12)) fun e he => ?_
      rcases (ph_par g).1 he with rfl | rfl
      · exact i1
      · exact i2
  choose f hf using Fr.ex (C := C) (L := L)
  refine ⟨e₀, ?_⟩
  rw [← hU]
  have : RoadFootRankLow.rk e₀ = Ordinal.type (α := Set.Iio e₀) (· < ·) := rfl
  rw [this]
  exact Ordinal.type_le_iff'.2 ⟨(OrderEmbedding.ofStrictMono (fun u => (⟨f u, low _ _ (hf u)⟩ : Set.Iio e₀)) fun a b l => (Fr.cmp _ _ _ _ (hf a) (hf b)).1 l).ltEmbedding⟩
end eps

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

/-- Labels are bounded. -/
theorem Lab.bd {c : Ordinal.{0}} (c0 : 0 < c) : ∀ t : Nm G, Lab t c → ∃ p < c, ∀ c', p < c' → Lab t c'
  | .o, _ => ⟨0, c0, fun _ _ => trivial⟩
  | .pos t π, h => by
    obtain ⟨p, h1, h2⟩ := Lab.bd c0 t h.1
    rcases π with x | _ | d | _
    · exact ⟨max p x, max_lt h1 (h.2 x rfl), fun c' hc => ⟨h2 c' ((le_max_left _ _).trans_lt hc), fun y e => by cases e; exact (le_max_right _ _).trans_lt hc⟩⟩
    all_goals exact ⟨p, h1, fun c' hc => ⟨h2 c' hc, fun y e => by cases e⟩⟩
  | .ext t r, h => by
    obtain ⟨p, h1, h2⟩ := Lab.bd c0 t h.1
    obtain ⟨p', h1', h2'⟩ := Lab.bd c0 r h.2
    exact ⟨max p p', max_lt h1 h1', fun c' hc => ⟨h2 c' ((le_max_left _ _).trans_lt hc), h2' c' ((le_max_right _ _).trans_lt hc)⟩⟩

/-- **The other half**: the least power that reaches everything is at most as far as the collapse of F nested once more is long. -/
theorem place_le [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}}
    (least : ∀ ξ < ζ, 0 < ξ → ∃ y, ok y ∧ v ξ 0 ≤ y ∧ ¬ Q R (v ξ 0) y) (i : G → Ordinal.{0}) (hi : StrictMono i) (hi' : ∀ d, i d < ε₀)
    {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn 1).D (Fin 2) E) : ζ ≤ Ordinal.type (α := E) (· < ·) := by
  classical
  obtain ⟨e₀, he₀⟩ := eps_below K
  let Z := ζ.ToType
  let X := Set.Iic e₀ ⊕ₗ Z
  haveI : WellFoundedLT X := wf_sum
  obtain ⟨U, _, ⟨C⟩⟩ := exists_col First.D RoadFootRankNest.first_wf X
  haveI : WellFoundedLT U := C.wf RoadFootRankNest.first_wf
  have eω : ∀ {a b : Ordinal.{0}}, a < ε₀ → b < ε₀ → a + b < ε₀ := fun {a b} ha hb => by
    have e : ω ^ (ε₀ : Ordinal.{0}) = ε₀ := omega0_opow_epsilon 0
    rw [← e] at ha hb ⊢; exact isPrincipal_add_omega0_opow _ ha hb
  have e3 : ((3 : ℕ) : Ordinal.{0}) < ε₀ := natCast_lt_epsilon 3 0
  -- points below `e₀`
  have sur : ∀ o : Ordinal.{0}, ∃ e : E, o < ε₀ → RoadFootRankLow.rk e = o ∧ e < e₀ := fun o => by
    by_cases ho : o < ε₀
    · obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) ((ho.trans_le he₀).trans (typein_lt_type _ _))
      have he : RoadFootRankLow.rk e = o := he
      exact ⟨e, fun _ => ⟨he, RoadFootRankLow.rk_lt.1 (by rw [he]; exact ho.trans_le he₀)⟩⟩
    · exact ⟨e₀, fun q => absurd q ho⟩
  choose pt hpt using sur
  let a : Ordinal.{0} → X := fun o => toLex (.inl ⟨min (pt o) e₀, min_le_right _ _⟩)
  have a_lt : ∀ {o o'}, o < o' → o' < ε₀ → a o < a o' := fun {o o'} l l' => Sum.Lex.inl_lt_inl_iff.2 (show min _ _ < min _ _ by
    have h1 := hpt o (l.trans l'); have h2 := hpt o' l'
    rw [min_eq_left h1.2.le, min_eq_left h2.2.le]
    exact RoadFootRankLow.rk_lt.1 (by rw [h1.1, h2.1]; exact l))
  let tp : X := toLex (.inl ⟨e₀, le_rfl⟩)
  have a_tp : ∀ {o}, o < ε₀ → a o < tp := fun {o} l => Sum.Lex.inl_lt_inl_iff.2 (show min _ _ < e₀ from (min_le_left _ _).trans_lt (hpt o l).2)
  let nb : Set.Iio ζ → Z := fun r => enum (α := Z) (· < ·) ⟨r.1, by rw [Set.mem_Iio, type_toType]; exact r.2⟩
  have nb_lt : ∀ r s, r < s → nb r < nb s := fun r s l => (enum_lt_enum (α := Z) (r := (· < ·))).2 l
  let lb : Ordinal.{0} → X := fun r => if hr : r < ζ then toLex (.inr (nb ⟨r, hr⟩)) else tp
  have lb_eq : ∀ r (hr : r < ζ), lb r = toLex (.inr (nb ⟨r, hr⟩)) := fun r hr => dif_pos hr
  have cst : ∀ {m n : ℕ}, m < n → n ≤ 3 → a m < a n := fun l l' => a_lt (by exact_mod_cast l) (lt_of_le_of_lt (by exact_mod_cast l') e3)
  have i3 : ∀ d, ((3 : ℕ) : Ordinal.{0}) + i d < ε₀ := fun d => eω e3 (hi' d)
  let P : Pts G ζ X :=
    { a0 := a (0 : ℕ), a1 := a (1 : ℕ), a2 := a (2 : ℕ), top := tp, g := fun d => a ((3 : ℕ) + i d), lb := lb
      h01 := cst (by norm_num) (by norm_num), h12 := cst (by norm_num) (by norm_num)
      h2 := a_tp (lt_of_le_of_lt (by exact_mod_cast (by norm_num : 2 ≤ 3)) e3)
      gm := fun d d' l => a_lt ((add_lt_add_iff_left _).2 (hi l)) (i3 d')
      g1 := fun d => a_lt (lt_of_lt_of_le (by exact_mod_cast (by norm_num : 1 < 3)) le_self_add) (i3 d)
      gt := fun d => a_tp (i3 d)
      tl := fun r hr => by rw [lb_eq r hr]; exact Sum.Lex.inl_lt_inr _ _
      lm := fun r s hs l => by rw [lb_eq r (l.trans hs), lb_eq s hs]; exact Sum.Lex.inr_lt_inr_iff.2 (nb_lt _ _ l) }
  let Λ : Ordinal.{0} := max ζ ε₀
  have N : Num Λ i := ⟨hi, fun d => (eω (lt_of_le_of_lt (by exact_mod_cast (by norm_num : 1 ≤ 3)) e3) (hi' d)).trans_le (le_max_right _ _)⟩
  -- the least cost that is missing
  have T : ∀ c, ∃ t : Nm G, c < ζ → 0 < c → Wf S Λ i t ∧ Lab t c ∧ ¬ Real S Λ i c t ∧ ∀ s, Wf S Λ i s → Lab s c → ¬ Real S Λ i c s → V Λ i t ≤ V Λ i s := fun c => by
    by_cases q : c < ζ ∧ 0 < c
    · have : ∃ t : Nm G, Wf S Λ i t ∧ Lab t c ∧ ¬ Real S Λ i c t := by
        by_contra k
        push Not at k
        obtain ⟨y, h1, h2, h3⟩ := least c q.1 q.2
        exact h3 (full_of_real h hS N q.2 (q.1.le.trans (le_max_left _ _)) k y h1 h2)
      obtain ⟨t, ht, tm⟩ := (InvImage.wf (fun t : Nm G => V Λ i t) wellFounded_lt).has_min {t | Wf S Λ i t ∧ Lab t c ∧ ¬ Real S Λ i c t} this
      exact ⟨t, fun _ _ => ⟨ht.1, ht.2.1, ht.2.2, fun s s1 s2 s3 => not_lt.1 (tm s ⟨s1, s2, s3⟩)⟩⟩
    · exact ⟨.o, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose t ht using T
  have Pp : ∀ c, ∃ p, c < ζ → 0 < c → p < c ∧ ∀ c', p < c' → c' < c → V Λ i (t c') < V Λ i (t c) := fun c => by
    by_cases q : c < ζ ∧ 0 < c
    · obtain ⟨h1, h2, h3, -⟩ := ht c q.1 q.2
      have : ∃ s, Wf S Λ i s ∧ Lab s c ∧ V Λ i s < V Λ i (t c) ∧ ∃ p < c, ∀ c', p < c' → c' < c → Lab s c' → ¬ Real S Λ i c' s := by
        by_contra k
        push Not at k
        exact h3 (.intro fun s a1 a2 a3 p a4 => k s a1 a2 a3 p a4)
      obtain ⟨s, a1, a2, a3, p, a4, a5⟩ := this
      obtain ⟨p', b1, b2⟩ := Lab.bd q.2 s a2
      refine ⟨max p p', fun _ _ => ⟨max_lt a4 b1, fun c' l l' => lt_of_le_of_lt ?_ a3⟩⟩
      have l2 := b2 c' ((le_max_right _ _).trans_lt l)
      exact (ht c' (l'.trans q.1) (zero_le.trans_lt l)).2.2.2 s a1 l2 (a5 c' ((le_max_left _ _).trans_lt l) l' l2)
    · exact ⟨0, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose p hp using Pp
  have Cq : ∀ c, ∃ τ : U, c < ζ → 0 < c → Cd Λ i C P true (V Λ i (t c)) τ ∧ Ps C P c τ := fun c => by
    by_cases q : c < ζ ∧ 0 < c
    · obtain ⟨τ, hτ⟩ := name_cd (C := C) (P := P) N (le_max_left _ _) q.1.le (t c) (ht c q.1 q.2).1 (ht c q.1 q.2).2.1
      exact ⟨τ, fun _ _ => hτ⟩
    · exact ⟨cO C P, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose τ hτ using Cq
  let q : Ordinal.{0} → U := fun c => if c = 0 then cO C P else T2 C (τ c) (T2 C (C.at' (lb (p c))) (τ c))
  have q0 : q 0 = cO C P := if_pos rfl
  have qc : ∀ c, 0 < c → q c = T2 C (τ c) (T2 C (C.at' (lb (p c))) (τ c)) := fun c hc => if_neg hc.ne'
  -- points lie below codes
  have atl : ∀ {ν u} (x : X), Cd Λ i C P true ν u → C.at' x < u := fun x k => (at_T2 C _ h12').trans (k.big.2 rfl)
  have m1 : ∀ c, c < ζ → 0 < c → C.at' (lb (p c)) < τ c := fun c h1 h2 => atl _ (hτ c h1 h2).1
  have m2 : ∀ c, c < ζ → 0 < c → τ c < T2 C (C.at' (lb (p c))) (τ c) := fun c h1 h2 => T2_snd C (m1 c h1 h2)
  have pq : ∀ c, c < ζ → 0 < c → ∀ x, C.Par x (q c) ↔ C.Par x (τ c) ∨ x = lb (p c) := fun c h1 h2 x => by
    rw [qc c h2, par_T2 C (m2 c h1 h2), par_T2 C (m1 c h1 h2), C.par_at]; tauto
  have tinr : ∀ z : Z, tp < toLex (.inr z) := fun z => Sum.Lex.inl_lt_inr _ _
  let num : Z → Ordinal.{0} := fun z => typein (α := Z) (· < ·) z
  have num_lt : ∀ z, num z < ζ := fun z => (typein_lt_type _ z).trans_eq (type_toType ζ)
  have nn : ∀ z, nb ⟨num z, num_lt z⟩ = z := fun z => enum_typein (α := Z) (· < ·) z
  have lbn : ∀ z, lb (num z) = toLex (.inr z) := fun z => by rw [lb_eq _ (num_lt z), nn]
  have numm : ∀ {z z'}, z < z' → num z < num z' := fun l => (typein_lt_typein (α := Z) (· < ·)).2 l
  have pO : ∀ x, C.Par x (cO C P) → x ≤ tp := fun x k => by
    rcases (par_T2 C h2').1 k with k | k <;> rw [C.par_at.1 k]
    · exact P.h2.le
  have main := type_le_vals (G := Fn 0) (Z := Z) K e₀ (show Col (Fn 0).D X U from C) (fun z => q (num z)) (fun z x k => ?_) (fun z => ?_) (fun z z' l => ?_)
  · rwa [type_toType] at main
  · rcases eq_or_ne (num z) 0 with e | e
    · rw [e, q0] at k; exact (pO x k).trans_lt (tinr z)
    · have e := pos_iff_ne_zero.2 e
      have lbl : ∀ r < num z, lb r < toLex (.inr z) := fun r hr => lbn z ▸ P.lm r _ (num_lt z) hr
      rcases (pq _ (num_lt z) e x).1 k with k | rfl
      · rcases (hτ _ (num_lt z) e).2 x k with k | ⟨r, hr, rfl⟩
        · exact lt_of_le_of_lt k (tinr z)
        · exact lbl r hr
      · exact lbl _ (hp _ (num_lt z) e).1
  · rcases eq_or_ne (num z) 0 with e | e
    · show C.Par _ (q (num z))
      rw [e, q0]; exact (par_T2 C h2').2 (.inr .pt)
    · have e := pos_iff_ne_zero.2 e
      exact (pq _ (num_lt z) e _).2 (.inl ((hτ _ (num_lt z) e).1.par_top rfl))
  · have l := numm l
    have z0' : 0 < num z' := zero_le.trans_lt l
    rcases le_or_gt (num z) (p (num z')) with k | k
    · refine .inr ⟨lb (p (num z')), (pq _ (num_lt z') z0' _).2 (.inr rfl), ?_⟩
      rw [← lbn z]
      rcases k.lt_or_eq with k | k
      · exact (P.lm _ _ ((hp _ (num_lt z') z0').1.trans (num_lt z')) k).le
      · rw [k]
    · left
      have z0 : 0 < num z := zero_le.trans_lt k
      have lt := cd_lt N (hτ _ (num_lt z) z0).1 (hτ _ (num_lt z') z0').1 ((hp _ (num_lt z') z0').2 _ k l)
      have m2' := m2 _ (num_lt z') z0'
      have lt' : τ (num z) < T2 C (τ (num z')) (T2 C (C.at' (lb (p (num z')))) (τ (num z'))) := lt.trans (T2_fst C m2')
      show q (num z) < q (num z')
      rw [qc _ z0, qc _ z0']
      exact T2_lt C (m2 _ (num_lt z) z0) m2' (.inl lt) lt'
        (T2_lt C (m1 _ (num_lt z) z0) m2' (.inl (atl _ (hτ _ (num_lt z') z0').1)) (at_T2 C _ m2') lt')

/-- **The place is the rank of the word 0 3**, if the places in the gaps are at most as many as `ε₀`. -/
theorem place_eq [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ)
    (hζ : ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) (least : ∀ ξ < ζ, 0 < ξ → ∃ y, ok y ∧ v ξ 0 ≤ y ∧ ¬ Q R (v ξ 0) y)
    (i : G → Ordinal.{0}) (hi : StrictMono i) (hi' : ∀ d, i d < ε₀) : ζ = (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank := by
  obtain ⟨E, _, _, ⟨K⟩⟩ := ex_fn 1 (Fin 2)
  rw [RoadFootRankAll.start_eq 1 K]
  exact le_antisymm (place_le hS h least i hi hi' K) (marked_place hS h ζ0 hζ K)

end LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

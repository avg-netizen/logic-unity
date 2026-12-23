import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevAmple

/-!
# Recursion inside the hierarchy T

`Bef z x`: the pair with the number z is before the pair with the number x, lexicographically. For a step G the recursion
`Val x = G x (Val below x)` is done on the ordinals below D, where the earlier values are coded by one set `Upto x` of pairs.

`upto_num`: s is a sequence of length D·D + 1 of closed limits of closed ordinals. If the step is definable over each such
ordinal above D, then every `Upto x` has a number below the member of s after the place of x.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- The lexicographic order of the entries. -/
def Bef (z x : Ordinal.{u}) : Prop := pi1 z < pi1 x ∨ pi1 z = pi1 x ∧ pi2 z < pi2 x

theorem bef_wf : WellFounded (Bef.{u}) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun x : Ordinal.{u} => (pi1 x, pi2 x)) (fun {a b} h => ?_)
    (InvImage.wf _ (wellFounded_lt.prod_lex wellFounded_lt))
  rcases h with h | ⟨h, k⟩
  · exact .left _ _ h
  · change Prod.Lex _ _ (pi1 a, pi2 a) (pi1 b, pi2 b)
    rw [h]; exact .right _ k

theorem Bef.trans {x y z : Ordinal.{u}} (h : Bef x y) (k : Bef y z) : Bef x z := by
  rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
  · exact .inl (h.trans k)
  · exact .inl (h.trans_eq k)
  · exact .inl (h.trans_lt k)
  · exact .inr ⟨h.trans k, h'.trans k'⟩

section Recursion
variable (D : Ordinal.{u}) (G : Ordinal.{u} → Set Ordinal.{u} → Set Ordinal.{u})

/-- **The recursion.** -/
noncomputable def Val : Ordinal.{u} → Set Ordinal.{u} := bef_wf.fix fun x ih =>
  {w | w < D ∧ w ∈ G x {p | ∃ z, z < D ∧ ∃ h : Bef z x, ∃ w', w' ∈ ih z h ∧ p = pr z w'}}

/-- The values before x, as one set. -/
def Upto (x : Ordinal.{u}) : Set Ordinal.{u} := {p | ∃ z, z < D ∧ Bef z x ∧ ∃ w, w ∈ Val D G z ∧ p = pr z w}

theorem Val_eq (x : Ordinal.{u}) : Val D G x = {w | w < D ∧ w ∈ G x (Upto D G x)} := by
  rw [Val, bef_wf.fix_eq]
  have : {p | ∃ z, z < D ∧ ∃ _ : Bef z x, ∃ w', w' ∈ Val D G z ∧ p = pr z w'} = Upto D G x := by
    ext p; simp only [Upto, exists_prop, mem_setOf_eq]
  rw [← this]; rfl

variable {D G}

theorem mem_upto {x z w : Ordinal.{u}} : pr z w ∈ Upto D G x ↔ z < D ∧ Bef z x ∧ w ∈ Val D G z := by
  constructor
  · rintro ⟨z', h1, h2, w', h3, e⟩
    obtain ⟨rfl, rfl⟩ := pr_inj e
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨z, h1, h2, w, h3, rfl⟩

variable {N : Set (Set Ordinal.{u})} {d : Ordinal.{u}}

/-- T b codes the values before z. -/
def Ap (N : Set (Set Ordinal.{u})) (D : Ordinal.{u}) (G : Ordinal.{u} → Set Ordinal.{u} → Set Ordinal.{u})
    (d z b : Ordinal.{u}) : Prop :=
  (∀ p, p < d → p ∈ T N b → ∃ y, y < D ∧ Bef y z ∧ ∃ w, w < D ∧ p = pr y w) ∧
    ∀ y, y < D → Bef y z → ∃ c, c < d ∧ (∀ q, q < d → (q ∈ T N c ↔ q ∈ T N b ∧ Bef (pi1 q) y)) ∧
      ∀ w, w < D → (pr y w ∈ T N b ↔ w ∈ G y (T N c))

theorem cut_upto {y z : Ordinal.{u}} (h : Bef y z) {q : Ordinal.{u}} : q ∈ Upto D G y ↔ q ∈ Upto D G z ∧ Bef (pi1 q) y := by
  constructor
  · rintro ⟨x, h1, h2, w, h3, rfl⟩
    exact ⟨⟨x, h1, h2.trans h, w, h3, rfl⟩, by rwa [pi1_pr]⟩
  · rintro ⟨⟨x, h1, h2, w, h3, rfl⟩, k⟩
    rw [pi1_pr] at k
    exact ⟨x, h1, k, w, h3, rfl⟩

theorem T_ext {b c : Ordinal.{u}} (hb : b < d) (hc : c < d) {X : Set Ordinal.{u}} (hX : X = T N b)
    (h : ∀ q, q < d → (q ∈ T N c ↔ q ∈ X)) : T N c = X := by
  ext q
  by_cases hq : q < d
  · exact h q hq
  · exact ⟨fun k => absurd ((T_sub c k).trans hc) hq, fun k => absurd ((T_sub b (hX ▸ k)).trans hb) hq⟩

theorem ap_iff {z b : Ordinal.{u}} (hb : b < d)
    (low : ∀ y, y < D → Bef y z → ∃ c < d, T N c = Upto D G y) : Ap N D G d z b ↔ T N b = Upto D G z := by
  constructor
  · rintro ⟨h1, h2⟩
    have val : ∀ y, y < D → Bef y z → ∀ w, pr y w ∈ T N b ↔ w ∈ Val D G y := by
      intro y
      induction y using bef_wf.induction with
      | h y ih =>
        intro hy hyz w
        obtain ⟨c, hc, e1, e2⟩ := h2 y hy hyz
        obtain ⟨c', hc', e'⟩ := low y hy hyz
        have : T N c = Upto D G y := by
          refine T_ext hc' hc e'.symm fun q hq => (e1 q hq).trans ?_
          constructor
          · rintro ⟨hqb, k⟩
            obtain ⟨x, hx, hxz, u, hu, rfl⟩ := h1 q hq hqb
            rw [pi1_pr] at k
            exact mem_upto.mpr ⟨hx, k, (ih x k hx hxz u).mp hqb⟩
          · rintro ⟨x, hx, k, u, hu, rfl⟩
            exact ⟨(ih x k hx (k.trans hyz) u).mpr hu, by rwa [pi1_pr]⟩
        rw [Val_eq, mem_setOf_eq, ← this]
        constructor
        · intro hm
          have hw : w < D := by
            obtain ⟨y', -, -, w', hw', e⟩ := h1 _ ((T_sub b hm).trans hb) hm
            exact (pr_inj e).2 ▸ hw'
          exact ⟨hw, (e2 w hw).mp hm⟩
        · rintro ⟨hw, hm⟩
          exact (e2 w hw).mpr hm
    ext p
    constructor
    · intro hp
      obtain ⟨y, hy, hyz, w, -, rfl⟩ := h1 p ((T_sub b hp).trans hb) hp
      exact mem_upto.mpr ⟨hy, hyz, (val y hy hyz w).mp hp⟩
    · rintro ⟨y, hy, hyz, w, hw, rfl⟩
      exact (val y hy hyz w).mpr hw
  · intro e
    refine ⟨fun p _ hp => ?_, fun y hy hyz => ?_⟩
    · rw [e] at hp
      obtain ⟨y, hy, hyz, w, hw, rfl⟩ := hp
      rw [Val_eq] at hw
      exact ⟨y, hy, hyz, w, hw.1, rfl⟩
    · obtain ⟨c, hc, ec⟩ := low y hy hyz
      refine ⟨c, hc, fun q _ => by rw [e, ec]; exact cut_upto hyz, fun w hw => ?_⟩
      rw [e, ec, mem_upto, Val_eq]
      exact ⟨fun h => h.2.2.2, fun h => ⟨hy, hyz, hw, h⟩⟩

/-- The place of a pair of ordinals below D in the lexicographic order. -/
noncomputable def rk (D x : Ordinal.{u}) : Ordinal.{u} := D * pi1 x + pi2 x

theorem rk_lt {z x : Ordinal.{u}} (hz : z < D) (h : Bef z x) : rk D z < rk D x := by
  rcases h with h | ⟨h, k⟩
  · calc rk D z < D * pi1 z + D := by rw [rk, add_lt_add_iff_left]; exact (pi2_le z).trans_lt hz
      _ = D * (pi1 z + 1) := by rw [mul_add, mul_one]
      _ ≤ D * pi1 x := by gcongr; exact Order.add_one_le_of_lt h
      _ ≤ _ := le_self_add
  · rw [rk, rk, h, add_lt_add_iff_left]; exact k

theorem rk_bd (hc : Closed D) {x : Ordinal.{u}} (hx : x < D) (k : ℕ) : rk D x + k ≤ D * D := by
  have h1 := hc.nat ((pi2_le x).trans_lt hx) k
  calc rk D x + k = D * pi1 x + (pi2 x + k) := by rw [rk, add_assoc]
    _ ≤ D * pi1 x + D := by gcongr
    _ = D * (pi1 x + 1) := by rw [mul_add, mul_one]
    _ ≤ D * D := by gcongr; exact Order.add_one_le_of_lt ((pi1_le x).trans_lt hx)

variable {E : Ordinal.{u}} {s : Ordinal.{u} → Ordinal.{u}} (hc : Closed D) (R : Room D E s)
  (def' : ∀ d, D < d → LimC d → Dt N d 3 fun v => (v 2).1 ∈ G (v 0).1 (T N (v 1).1))
include hc R def'

/-- **All values of the recursion have numbers**, below the next member of the sequence. -/
theorem upto_num : ∀ x, x < D → ∃ b < s (rk D x + 1), T N b = Upto D G x := by
  intro x
  induction x using bef_wf.induction with
  | h x ih =>
    intro hxD
    have b1 : rk D x + 1 ≤ D * D := by simpa using rk_bd hc hxD 1
    have b0 : rk D x ≤ D * D := le_self_add.trans b1
    have dD := R.lo _ b0
    have d3 := (R.lim _ b0).1
    have dx := hxD.trans dD
    have low (y) (hy : y < D) (k : Bef y x) : ∃ c < s (rk D x), T N c = Upto D G y := by
      obtain ⟨b, hb, e⟩ := ih y k hy
      refine ⟨b, hb.trans_le ?_, e⟩
      rcases (Order.add_one_le_of_lt (rk_lt hy k)).lt_or_eq with l | l
      · exact (R.mono _ _ l b0).le
      · rw [l]
    have DG := def' _ dD (R.lim _ b0)
    have Q : Dt N (s (rk D x)) 1 fun v => ∃ z, z < D ∧ Bef z x ∧ ∃ w, w < D ∧ (v 0).1 = pr z w ∧
        ∃ b, b < s (rk D x) ∧ Ap N D G (s (rk D x)) z b ∧ w ∈ G z (T N b) := by
      unfold Ap Bef
      dfn d3
      · exact Dt.sub3 (R := fun x b w => w ∈ G x (T N b)) DG (.proj _ fun _ => rfl) (.proj _ fun _ => rfl)
          (.proj _ fun _ => rfl)
      · exact Dt.sub3 (R := fun x b w => w ∈ G x (T N b)) DG (.proj _ fun _ => rfl) (.proj _ fun _ => rfl)
          (.proj _ fun _ => rfl)
    obtain ⟨c, hc', ec⟩ := Dt.num d3 (R.lim _ b1).1 (R.mono _ _ (lt_add_of_pos_right _ one_pos) b1)
      (Q := fun p => ∃ z, z < D ∧ Bef z x ∧ ∃ w, w < D ∧ p = pr z w ∧
        ∃ b, b < s (rk D x) ∧ Ap N D G (s (rk D x)) z b ∧ w ∈ G z (T N b)) Q
    refine ⟨c, hc', ec.trans ?_⟩
    ext p
    constructor
    · rintro ⟨-, z, hz, k, w, hw, rfl, b, hb, ap, m⟩
      rw [ap_iff hb fun y hy k' => low y hy (k'.trans k)] at ap
      rw [ap] at m
      exact mem_upto.mpr ⟨hz, k, by rw [Val_eq]; exact ⟨hw, m⟩⟩
    · rintro ⟨z, hz, k, w, m, rfl⟩
      rw [Val_eq] at m
      obtain ⟨b, hb, eb⟩ := low z hz k
      refine ⟨d3.pr (hz.trans dD) (m.1.trans dD), z, hz, k, w, m.1, rfl, b, hb, ?_, by rw [eb]; exact m.2⟩
      rw [ap_iff hb fun y hy k' => low y hy (k'.trans k)]
      exact eb

end Recursion
end LogicUnity.CrossRepo.MainCoitPart

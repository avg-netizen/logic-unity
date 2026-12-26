import LogicUnity.CrossRepo.RoadFoothillBaseRestMap

/-!
# Rule N: exchange of a piece

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.
Rule N is `p (x, y) = y + lN x` (`RoadFoothillBaseRest`); the maps `F β κ` are those of `RoadFoothillBaseRestMap`.

* `swap`: let a map keep `≤₁` in one direction, and let the image of a power `ω ^ q` reach the image of `u`, while `ω ^ q` reaches all given
  points before `u`, but not `u`. Then there is a lower map of the same kind that still keeps what the powers from `ω ^ q` on reach before `u`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Rest

open Ordinal
open Jump (Cp ResP Gr)
open Region (refl le trans)
open Label (copy_on)
open Free
open RoadFoothillsPlaceMod (All eps_ne)
open RoadFoothillsRule (O add_pow pow_mono pow_lt)
open Pins (Cvr Up all_shift)

variable {R : O → O → Prop}

/-! ### Points of a block -/

theorem dec2 {x : O} (x0 : x ≠ 0) : ∃ e, e = log ω x ∧ ((∃ s < ω ^ e, x = ω ^ e + s) ∨ ∃ s < ω ^ (e + 1), x = ω ^ e * 2 + s) := by
  refine ⟨_, rfl, ?_⟩
  have h1 : ω ^ log ω x ≤ x := opow_log_le_self ω x0
  rcases lt_or_ge x (ω ^ log ω x * 2) with q | q
  · obtain ⟨s, e⟩ := exists_add_of_le h1
    refine .inl ⟨s, ?_, e⟩
    rw [two_eq] at q
    exact (add_lt_add_iff_left _).1 (lt_of_eq_of_lt e.symm q)
  · obtain ⟨s, e⟩ := exists_add_of_le q
    exact .inr ⟨s, lt_of_le_of_lt (le_add_self.trans e.ge) (lt_next x), e⟩

theorem sub_mono {c a b : O} (h : c ≤ a) (l : a < b) : a - c < b - c := by
  obtain ⟨s, rfl⟩ := exists_add_of_le h
  obtain ⟨t, rfl⟩ := exists_add_of_le (h.trans l.le)
  rw [Ordinal.add_sub_cancel, Ordinal.add_sub_cancel]; exact (add_lt_add_iff_left _).1 l

theorem all_mult {a b : O} (h : a ≤ b) (a0 : a ≠ 0) (m : a % ε₀ = 0) : All 0 a b := ⟨h, .inr (.inl ⟨a0, m⟩)⟩

theorem mult_two {e : O} (he : ε₀ ≤ e) (n : ℕ) : (ω ^ e * n) % ε₀ = 0 := by
  obtain ⟨ν, hν, -⟩ := Move.eps_pow he; rw [hν, mul_assoc]; simp

theorem mult_two' {e : O} (he : ε₀ ≤ e) : (ω ^ e * 2) % ε₀ = 0 := by simpa using mult_two he 2

/-- Distances from a start behind the values, for points that are no powers. -/
theorem dist_all (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {c x y : O} (hc : ε₀ ≤ c) (h1 : ω ^ c * 2 < x) (np : x ∉ Label.Pow) (k : R x y) :
    All 0 (x - ω ^ c * 2) (y - ω ^ c * 2) := by
  have x0 : x ≠ 0 := (zero_le.trans_lt h1).ne'
  have xy : x ≤ y := le h k
  obtain ⟨e, -, hx⟩ := dec2 x0
  have ce : c ≤ e := by
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact (blk_cmp (two_gt c).le (by simpa using cod_nx (b := c) (r := 0) (opow_pos _ omega0_pos)) le_self_add (val_nx' hs)).2 h1.le
    · exact (blk_cmp (two_gt c).le (by simpa using cod_nx (b := c) (r := 0) (opow_pos _ omega0_pos)) (cod_ge _ _).le (cod_nx hs)).2 h1.le
  have ε1 : (1 : O) ≤ ε₀ := Order.one_le_iff_pos.2 (epsilon_pos 0)
  have e1 : 1 ≤ e := (ε1.trans hc).trans ce
  rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · have s0 : s ≠ 0 := by rintro rfl; rw [add_zero] at np; exact np (pow_mem e1)
    rw [val_tied h e1 s0 hs k]; exact Pins.all_trans (Free.all_res |> fun r => refl r _) (refl Free.all_res _)
  · have C := cod_R h e1 hs
    have pd : ∀ {s : O}, s ≠ 0 → s % ε₀ = 0 → (ω ^ e * 2 + s) % ε₀ = 0 := fun {s} _ q => by
      obtain ⟨ν, hν⟩ := dvd_iff_mod_eq_zero.2 (mult_two' (hc.trans ce))
      obtain ⟨μ, hμ⟩ := dvd_iff_mod_eq_zero.2 q
      rw [hν, hμ, ← mul_add]; simp
    rcases ce.eq_or_lt with rfl | ce
    · rw [Ordinal.add_sub_cancel]
      have s0 : s ≠ 0 := by rintro rfl; rw [add_zero] at h1; exact h1.ne rfl
      obtain ⟨t, rfl⟩ := exists_add_of_le (h1.le.trans xy)
      rw [Ordinal.add_sub_cancel]
      rcases lt_or_ge t (ω ^ (c + 1)) with q | q
      · exact (((C.1 t q).1 k).resolve_left fun q => s0 q.1).2
      · have := (C.2 _ (q.trans le_add_self)).1 k
        exact all_mult ((add_le_add_iff_left _).1 xy) s0 this.2.2
    · have ab : ∀ z : O, ω ^ e ≤ z → z - ω ^ c * 2 = z := fun z hz => by
        have l : ω ^ c * 2 < ω ^ e := by
          have := cod_nx (b := c) (r := 0) (opow_pos _ omega0_pos)
          rw [add_zero] at this
          exact this.trans_le (pow_mono (Order.add_one_le_of_lt ce))
        conv_lhs => rw [← Ordinal.add_of_omega0_opow_le l hz]
        rw [Ordinal.add_sub_cancel]
      have xe : ω ^ e ≤ ω ^ e * 2 + s := (cod_ge _ _).le
      rw [ab _ xe, ab _ (xe.trans xy)]
      by_cases s0 : s = 0
      · subst s0; rw [add_zero] at xy x0 ⊢; exact all_mult xy x0 (mult_two' (hc.trans ce.le))
      obtain ⟨t, rfl⟩ := exists_add_of_le ((le_self_add).trans xy)
      rcases lt_or_ge t (ω ^ (e + 1)) with q | q
      · exact (all_shift (mult_two' (hc.trans ce.le)) s0).2 (((C.1 t q).1 k).resolve_left fun q => s0 q.1).2
      · have := (C.2 _ (q.trans le_add_self)).1 k
        exact all_mult xy x0 (pd s0 this.2.2)

/-- A point that is no power and reaches a power. -/
theorem big_form (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {x z : O} (hx : ω ≤ x) (np : x ∉ Label.Pow) (xz : x < z) (hz : z ∈ Label.Pow) (k : R x z) :
    ∃ e s : O, 1 ≤ e ∧ s < ω ^ (e + 1) ∧ x = ω ^ e * 2 + s ∧ z = ω ^ (e + 1) ∧ s ≠ 0 ∧ s % ε₀ = 0 := by
  obtain ⟨e, he, H⟩ := dec2 (omega0_pos.trans_le hx).ne'
  have e1 : 1 ≤ e := by rw [he]; exact (opow_le_iff_le_log one_lt_omega0 (omega0_pos.trans_le hx).ne').1 (by rwa [opow_one])
  rcases H with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · have s0 : s ≠ 0 := by rintro rfl; rw [add_zero] at np; exact np (pow_mem e1)
    exact absurd (val_tied h e1 s0 hs k) xz.ne'
  · obtain ⟨a, -, rfl⟩ := hz
    have : ω ^ (e + 1) ≤ ω ^ a := pow_mono (Order.add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).1 ((cod_ge e s).trans xz)))
    obtain ⟨a1, a2, a3⟩ := ((cod_R h e1 hs).2 _ this).1 k
    exact ⟨e, s, e1, hs, rfl, a1, a2, a3⟩

/-! ### The finite sets of points -/

def Rs (Q N : Set O) (r : O) : Prop := mu r ∈ Q ∧ (r % ε₀ = 0 ∨ r % ε₀ ∈ N)

inductive Jt (A : Set O) (b₀ : O) (B₀ B Q N : Set O) : O → Prop
  | low (x : O) (a : x ∈ A) (h : x < ω ^ b₀) : Jt A b₀ B₀ B Q N x
  | val (b r : O) (hb : b ∈ B) (hr : Rs Q N r) (h : r < ω ^ b) : Jt A b₀ B₀ B Q N (ω ^ b + r)
  | cod (b r : O) (hb : b ∈ B₀) (hr : Rs Q N r) (h : r < ω ^ (b + 1)) : Jt A b₀ B₀ B Q N (ω ^ b * 2 + r)

theorem Jt.pnt {A : Set O} {b₀ : O} {B₀ B Q N : Set O} {x : O} (h : Jt A b₀ B₀ B Q N x) : Pnt b₀ B₀ B Q x := by
  cases h with
  | low x a h => exact .low x h
  | val b r hb hr h => exact .val b r hb hr.1 h
  | cod b r hb hr h => exact .cod b r hb hr.1 h

theorem Rs_fin {Q N : Set O} (fQ : Q.Finite) (fN : N.Finite) : {r | Rs Q N r}.Finite := by
  refine (((fQ.prod (fN.insert 0))).image fun p : O × O => p.1 + p.2).subset fun r hr => ?_
  exact ⟨(mu r, r % ε₀), ⟨hr.1, hr.2.imp (fun e => e) fun e => e⟩, mu_add r⟩

theorem Jt_fin {A : Set O} {b₀ : O} {B₀ B Q N : Set O} (fA : A.Finite) (f0 : B₀.Finite) (fB : B.Finite) (fQ : Q.Finite) (fN : N.Finite) :
    {x | Jt A b₀ B₀ B Q N x}.Finite := by
  refine ((fA.union ((fB.prod (Rs_fin fQ fN)).image fun p : O × O => ω ^ p.1 + p.2)).union
    ((f0.prod (Rs_fin fQ fN)).image fun p : O × O => ω ^ p.1 * 2 + p.2)).subset fun x hx => ?_
  cases hx with
  | low x a h => exact .inl (.inl a)
  | val b r hb hr h => exact .inl (.inr ⟨(b, r), ⟨hb, hr⟩, rfl⟩)
  | cod b r hb hr h => exact .inr ⟨(b, r), ⟨hb, hr⟩, rfl⟩

/-! ### New blocks -/

section blocks
open Classical in
/-- Blocks that follow a used block stay next to it. -/
noncomputable def nb (B₀ : Set O) (mv : O → Prop) (e β : O → O) (b : O) : O :=
  if h : ∃ a, a ∈ B₀ ∧ b = a + 1 then nb B₀ mv e β h.choose + 1 else if mv b then e b else β b
termination_by b
decreasing_by have := h.choose_spec.2; conv_rhs => rw [this]
              exact lt_add_one _

variable {B₀ : Set O} {mv : O → Prop} {e β : O → O}

theorem add1_inj {a b : O} (e : a + 1 = b + 1) : a = b :=
  le_antisymm (Order.lt_add_one_iff.1 (e ▸ lt_add_one a)) (Order.lt_add_one_iff.1 (e.symm ▸ lt_add_one b))

theorem nb_succ {a : O} (ha : a ∈ B₀) : nb B₀ mv e β (a + 1) = nb B₀ mv e β a + 1 := by
  have h : ∃ a', a' ∈ B₀ ∧ a + 1 = a' + 1 := ⟨a, ha, rfl⟩
  have : h.choose = a := (add1_inj h.choose_spec.2).symm
  rw [nb, dif_pos h, this]

theorem nb_mv {b : O} (h : ¬ ∃ a, a ∈ B₀ ∧ b = a + 1) (hm : mv b) : nb B₀ mv e β b = e b := by rw [nb, dif_neg h, if_pos hm]
theorem nb_st {b : O} (h : ¬ ∃ a, a ∈ B₀ ∧ b = a + 1) (hm : ¬ mv b) : nb B₀ mv e β b = β b := by rw [nb, dif_neg h, if_neg hm]
end blocks

set_option maxHeartbeats 4000000 in
/-- **Exchange of a piece.** -/
theorem swap (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {ζ b₀ : O} {B₀ B Q N A : Set O} {β κ : O → O} (D : Dt ζ b₀ B₀ B Q N)
    (g : Gd ζ b₀ B₀ B Q β κ) (fA : A.Finite)
    {q u : O} (qB : q ∈ B)
    (cov : ∀ x y, Jt A b₀ B₀ B Q N x → Jt A b₀ B₀ B Q N y → x < u → y < u → R x y → R (F ζ β κ x) (F ζ β κ y))
    (hu : Jt A b₀ B₀ B Q N u) (pu : ω ^ q < u) (first : ∀ x, Jt A b₀ B₀ B Q N x → ω ^ q ≤ x → x < u → R (ω ^ q) x) (nu : ¬ R (ω ^ q) u)
    (k : R (F ζ β κ (ω ^ q)) (F ζ β κ u)) :
    ∃ β' κ', Gd ζ b₀ B₀ B Q β' κ' ∧ (∀ x, Jt A b₀ B₀ B Q N x → F ζ β' κ' x ≤ F ζ β κ x) ∧ F ζ β' κ' (ω ^ q) < F ζ β κ (ω ^ q) ∧
      (∀ b ∈ B, (¬ ∃ a, a ∈ B₀ ∧ b = a + 1) → b < q ∨ u ≤ ω ^ b → F ζ β' κ' (ω ^ b) = F ζ β κ (ω ^ b)) ∧
      ∀ q₁ ∈ B, q ≤ q₁ → ∀ y, Jt A b₀ B₀ B Q N y → ω ^ q₁ < y → y < u → R (ω ^ q₁) y → R (F ζ β' κ' (ω ^ q₁)) (F ζ β' κ' y) := by
  classical
  set J := Jt A b₀ B₀ B Q N with hJ
  have ε1 : (1 : O) ≤ ε₀ := Order.one_le_iff_pos.2 (epsilon_pos 0)
  have b1 : 1 ≤ b₀ := ε1.trans D.eb
  have z0 : ω ^ b₀ < ω ^ ζ := pow_lt D.bz
  have zb : ∀ b ∈ B, 1 ≤ b := fun b hb => (b1.trans D.bz.le).trans (D.zB b hb)
  have eb : ∀ b ∈ B, ε₀ ≤ b := fun b hb => (D.eb.trans D.bz.le).trans (D.zB b hb)
  have o0 : ∀ a : O, (0 : O) < ω ^ a := fun a => opow_pos _ omega0_pos
  have r0' : Rs Q N 0 := ⟨by simpa [mu] using D.q0, .inl (by simp)⟩
  have κ0 : rem κ 0 = 0 := (rem_zero D g r0'.1).1 rfl
  have Fp : ∀ b ∈ B, F ζ β κ (ω ^ b) = ω ^ β b := fun b hb => by
    have := F_val (β := β) (κ := κ) (D.zB b hb) (o0 b); rwa [add_zero, κ0, add_zero] at this
  have Jp : ∀ b ∈ B, J (ω ^ b) := fun b hb => by have := Jt.val (A := A) (b₀ := b₀) (B₀ := B₀) b 0 hb r0' (o0 b); rwa [add_zero] at this
  have bq : b₀ < β q := g.bh q qB
  have Flt : ∀ x y, J x → J y → x < y → F ζ β κ x < F ζ β κ y := fun x y hx hy l => F_lt D g hx.pnt hy.pnt l
  rw [Fp q qB] at k
  have pu' : ω ^ β q < F ζ β κ u := by rw [← Fp q qB]; exact Flt _ _ (Jp q qB) hu pu
  -- the copy
  let E : Set O := {ω ^ b₀} ∪ (F ζ β κ '' {x | J x ∧ x < u} ∪ (cod '' {m | m ∈ κ '' Q ∧ m ≠ 0 ∧ m < ω ^ β q} ∪ cod '' {r | Rs Q N r ∧ r ≠ 0 ∧ r < ω ^ (b₀ + 1)}))
  have fE : E.Finite := (Set.finite_singleton _).union ((((Jt_fin fA (D.fB.subset D.BB) D.fB D.fQ D.fN).subset fun x hx => hx.1).image _).union
    ((((D.fQ.image _).subset fun x hx => hx.1).image _).union (((Rs_fin D.fQ D.fN).subset fun x hx => hx.1).image _)))
  have lowE : ∀ {r : O}, r ≠ 0 → r < ω ^ (b₀ + 1) → cod r < ω ^ β q := fun r0 hr => (cod_lt r0 hr).trans_le (pow_mono (Order.add_one_le_of_lt bq))
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (G := E) fE (by
    rintro x (rfl | ⟨x, hx, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact (pow_lt bq).trans pu'
    · exact Flt _ _ hx.1 hu hx.2
    · exact (cod_lt hm.2.1 hm.2.2).trans pu'
    · exact (lowE hr.2.1 hr.2.2).trans pu')
  have eN : ω ^ b₀ ∈ E := .inl rfl
  have eF : ∀ x, J x → x < u → F ζ β κ x ∈ E := fun x hx l => .inr (.inl ⟨x, ⟨hx, l⟩, rfl⟩)
  have wN : f (ω ^ b₀) = ω ^ b₀ := f3 _ eN (pow_lt bq)
  let W : O → O := fun x => f (F ζ β κ x)
  have Wlt : ∀ x y, J x → J y → x < u → y < u → x < y → W x < W y := fun x y hx hy xu yu l =>
    (f1.1 _ (eF x hx xu) _ (eF y hy yu)).1 (Flt x y hx hy l)
  have WR : ∀ x y, J x → J y → x < u → y < u → R x y → R (W x) (W y) := fun x y hx hy xu yu l =>
    (f1.2.2 _ (eF x hx xu) _ (eF y hy yu)).1 (cov x y hx hy xu yu l)
  have Wq : ∀ x, J x → x < u → W x < ω ^ β q := fun x hx xu => f2 _ (eF x hx xu)
  have lN0' : lN (ω ^ b₀) = 0 := by have := lN_val (b := b₀) (o0 b₀); rwa [add_zero] at this
  have Wpow : ∀ x, J x → x < u → ω ^ b₀ < F ζ β κ x → ω ^ b₀ < W x ∧ (F ζ β κ x ∈ Label.Pow ↔ W x ∈ Label.Pow) := fun x hx xu l => by
    have l1 := (f1.1 _ eN _ (eF x hx xu)).1 l
    rw [wN] at l1
    have := f1.2.1 _ eN _ (eF x hx xu) _ (eF x hx xu)
    rw [wN] at this
    refine ⟨l1, fun q => (this.1 ⟨l, q, by simp [lN0']⟩).2.1, fun q => (this.2 ⟨l1, q, by simp [lN0']⟩).2.1⟩
  let ex : O → O := fun b => log ω (W (ω ^ b))
  have Wv : ∀ b ∈ B, ω ^ b < u → W (ω ^ b) = ω ^ ex b := fun b hb l => by
    have := (Wpow _ (Jp b hb) l (by rw [Fp b hb]; exact pow_lt (g.bh b hb))).2.1 (by rw [Fp b hb]; exact pow_mem (b1.trans (g.bh b hb).le))
    obtain ⟨a, -, ha⟩ := this
    show W (ω ^ b) = ω ^ log ω (W (ω ^ b))
    rw [ha, log_opow one_lt_omega0]
  have exm : ∀ a ∈ B, ∀ b ∈ B, a < b → ω ^ b < u → ex a < ex b := fun a ha b hb l lu => by
    have := Wlt _ _ (Jp a ha) (Jp b hb) ((pow_lt l).trans lu) lu (pow_lt l)
    rwa [Wv a ha ((pow_lt l).trans lu), Wv b hb lu, opow_lt_opow_iff_right one_lt_omega0] at this
  have exl : ∀ b ∈ B, b < q → ex b = β b := fun b hb l => by
    have : W (ω ^ b) = ω ^ β b := by
      show f (F ζ β κ (ω ^ b)) = _
      rw [f3 _ (eF _ (Jp b hb) ((pow_lt l).trans pu)) (by rw [Fp b hb]; exact pow_lt (g.bm b hb q qB l)), Fp b hb]
    show log ω (W (ω ^ b)) = _
    rw [this, log_opow one_lt_omega0]
  have exb : ∀ b ∈ B, ω ^ b < u → b₀ < ex b := fun b hb l => by
    have := (Wpow _ (Jp b hb) l (by rw [Fp b hb]; exact pow_lt (g.bh b hb))).1
    rwa [Wv b hb l, opow_lt_opow_iff_right one_lt_omega0] at this
  have exq : ∀ b ∈ B, ω ^ b < u → ex b < β q := fun b hb l => by
    have := Wq _ (Jp b hb) l
    rwa [Wv b hb l, opow_lt_opow_iff_right one_lt_omega0] at this
  -- the new blocks
  let mv : O → Prop := fun b => q ≤ b ∧ ω ^ b < u
  let β' : O → O := nb B₀ mv ex β
  have ns : ∀ {b}, (¬ ∃ a, a ∈ B₀ ∧ b = a + 1) → mv b → β' b = ex b := fun h1 h2 => nb_mv h1 h2
  have nt : ∀ {b}, (¬ ∃ a, a ∈ B₀ ∧ b = a + 1) → ¬ mv b → β' b = β b := fun h1 h2 => nb_st h1 h2
  have nn : ∀ {a}, a ∈ B₀ → β' (a + 1) = β' a + 1 := fun h1 => nb_succ h1
  have n1 : ∀ b, b ∈ B → b < q → β' b = β b := fun b => by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    intro hb l
    by_cases hs : ∃ a, a ∈ B₀ ∧ b = a + 1
    · obtain ⟨a, ha, rfl⟩ := hs
      rw [nn ha, ih a (lt_add_one a) (D.BB ha) ((lt_add_one a).trans l), g.bn a ha]
    · exact nt hs fun q => l.not_ge q.1
  have n2 : ∀ b, b ∈ B → ω ^ b < u → β' b ≤ ex b := fun b => by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    intro hb l
    by_cases hs : ∃ a, a ∈ B₀ ∧ b = a + 1
    · obtain ⟨a, ha, rfl⟩ := hs
      have la := lt_add_one a
      rw [nn ha]
      exact Order.add_one_le_of_lt ((ih a la (D.BB ha) ((pow_lt la).trans l)).trans_lt (exm a (D.BB ha) _ hb la l))
    · by_cases qb : q ≤ b
      · exact (ns hs ⟨qb, l⟩).le
      · rw [n1 b hb (not_le.1 qb), exl b hb (not_le.1 qb)]
  have n3 : ∀ b, b ∈ B → β' b ≤ β b := fun b => by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    intro hb
    by_cases hs : ∃ a, a ∈ B₀ ∧ b = a + 1
    · obtain ⟨a, ha, rfl⟩ := hs
      rw [nn ha, g.bn a ha]; exact add_le_add_left (ih a (lt_add_one a) (D.BB ha)) 1
    · by_cases hm : mv b
      · rw [ns hs hm]
        refine (exq b hb hm.2).le.trans ?_
        rcases hm.1.eq_or_lt with rfl | l
        exacts [le_rfl, (g.bm q qB b hb l).le]
      · exact (nt hs hm).le
  have n4 : ∀ b, b ∈ B → b₀ < β' b := fun b => by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    intro hb
    by_cases hs : ∃ a, a ∈ B₀ ∧ b = a + 1
    · obtain ⟨a, ha, rfl⟩ := hs
      rw [nn ha]; exact (ih a (lt_add_one a) (D.BB ha)).trans (lt_add_one _)
    · by_cases hm : mv b
      · rw [ns hs hm]; exact exb b hb hm.2
      · rw [nt hs hm]; exact g.bh b hb
  have n5 : ∀ b, b ∈ B → ∀ a ∈ B, a < b → β' a < β' b := fun b => by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    intro hb a ha l
    by_cases hs : ∃ a, a ∈ B₀ ∧ b = a + 1
    · obtain ⟨c, hc, rfl⟩ := hs
      rw [nn hc]
      rcases (Order.lt_add_one_iff.1 l).eq_or_lt with rfl | l'
      · exact lt_add_one _
      · exact (ih c (lt_add_one c) (D.BB hc) a ha l').trans (lt_add_one _)
    · by_cases hm : mv b
      · rw [ns hs hm]; exact (n2 a ha ((pow_lt l).trans hm.2)).trans_lt (exm a ha b hb l hm.2)
      · rw [nt hs hm]; exact (n3 a ha).trans_lt (g.bm a ha b hb l)
  -- labels
  let ρ : O → O := fun r => lN (W (cod r))
  have Rsm : ∀ {m}, m ∈ Q → Rs Q N m ∧ mu m = m := fun {m} hm => by
    have e : mu m = m := by have := mu_add m; rwa [D.qm m hm, add_zero] at this
    exact ⟨⟨e.symm ▸ hm, .inl (D.qm m hm)⟩, e⟩
  have remm : ∀ {m}, m ∈ Q → rem κ m = κ m := fun {m} hm => by rw [rem, (Rsm hm).2, D.qm m hm, add_zero]
  have κ1 : κ (ω ^ b₀) = ω ^ b₀ := g.kl _ D.qb z0
  have big : ∀ {m}, m ∈ Q → ω ^ ζ ≤ m → ω ^ b₀ < κ m := fun {m} hm l => by
    have := g.km _ D.qb m hm (z0.trans_le l); rwa [κ1] at this
  -- labels of values
  have val1 : ∀ a ∈ B, ∀ r, Rs Q N r → r < ω ^ a → ω ^ a + r < u → ∀ x ∈ E, x < ω ^ β a → lN x = rem κ r → W (ω ^ a + r) = ω ^ ex a + lN (f x) :=
    fun a ha r hr ra l x hx xa e => by
      have l' : ω ^ a < u := le_self_add.trans_lt l
      have h1 : Gr Label.Pow (fun x y => y + lN x) x (F ζ β κ (ω ^ a)) (F ζ β κ (ω ^ a + r)) := by
        rw [Fp a ha, F_val (D.zB a ha) ra]
        exact ⟨xa, pow_mem (b1.trans (g.bh a ha).le), by show _ = ω ^ β a + lN x; rw [e]⟩
      have := ((f1.2.1 x hx _ (eF _ (Jp a ha) l') _ (eF _ (.val a r ha hr ra) l)).1 h1).2.2
      rw [show f (F ζ β κ (ω ^ a)) = ω ^ ex a from Wv a ha l'] at this
      exact this
  have small : ∀ r, Rs Q N r → r < ω ^ ζ → r < ω ^ (b₀ + 1) := fun r hr l => by
    have h1 : mu r ≤ ω ^ b₀ := D.qz _ hr.1 ((mu_le r).trans_lt l)
    rw [← mu_add r]
    refine add_pow (h1.trans_lt (pow_lt (lt_add_one _))) (((rest_lt r).trans_le (eps_le_pow D.eb)).trans (pow_lt (lt_add_one _)))
  have valS : ∀ a ∈ B, ∀ r, Rs Q N r → r < ω ^ a → ω ^ a + r < u → r < ω ^ ζ → W (ω ^ a + r) = ω ^ ex a + r := fun a ha r hr ra l lz => by
    by_cases r0 : r = 0
    · subst r0; rw [add_zero, add_zero]; exact Wv a ha (le_self_add.trans_lt l)
    have s := small r hr lz
    have xE : cod r ∈ E := .inr (.inr (.inr ⟨r, ⟨hr, r0, s⟩, rfl⟩))
    have := val1 a ha r hr ra l _ xE ((cod_lt r0 s).trans_le (pow_mono (Order.add_one_le_of_lt (g.bh a ha)))) (by rw [lN_cod, rem_low g hr.1 lz])
    rwa [f3 _ xE (lowE r0 s), lN_cod] at this
  -- codes of large labels
  have cdJ : ∀ m ∈ Q, ω ^ ζ ≤ m → ∀ n, n = 0 ∨ n ∈ N → m + n < ω ^ (log ω m + 1) ∧ cod (m + n) = ω ^ log ω m * 2 + (m + n) ∧ J (cod (m + n)) ∧
      Rs Q N (m + n) ∧ F ζ β κ (cod (m + n)) = ω ^ β (log ω m) * 2 + rem κ (m + n) := fun m hm l n hn => by
    have lB := D.ql m hm l
    have m0 : m ≠ 0 := ((o0 ζ).trans_le l).ne'
    have nε : n < ε₀ := by rcases hn with rfl | hn; exacts [epsilon_pos 0, (D.nn n hn).2]
    have h1 : m + n < ω ^ (log ω m + 1) := add_pow (lt_next m) (nε.trans_le (eps_le_pow ((eb _ (D.BB lB)).trans (lt_add_one _).le)))
    have h2 : log ω (m + n) = log ω m := in_block ((opow_log_le_self ω m0).trans le_self_add) h1
    have h3 : Rs Q N (m + n) := by
      have := mu_of (D.qm m hm) nε
      exact ⟨by rw [this.1]; exact hm, by rw [this.2]; exact hn⟩
    have h4 : cod (m + n) = ω ^ log ω m * 2 + (m + n) := by rw [cod, h2]
    exact ⟨h1, h4, h4 ▸ .cod _ _ lB h3 h1, h3, by rw [h4, F_cod (D.zB _ (D.BB lB)) h1]⟩
  have valB : ∀ a ∈ B, ∀ m ∈ Q, ω ^ ζ ≤ m → m < ω ^ a → ω ^ a < u → ∀ n, n = 0 ∨ n ∈ N → ω ^ a + (m + n) < u →
      W (ω ^ a + (m + n)) = ω ^ ex a + ρ (m + n) := fun a ha m hm l ma au n hn lu => by
    obtain ⟨c1, c2, c3, c4, c5⟩ := cdJ m hm l n hn
    have lB := D.ql m hm l
    have m0 : m ≠ 0 := ((o0 ζ).trans_le l).ne'
    have la : log ω m < a := (lt_opow_iff_log_lt one_lt_omega0 m0).1 ma
    have ra : m + n < ω ^ a := c1.trans_le (pow_mono (Order.add_one_le_of_lt la))
    have cu : cod (m + n) < u := (cod_lt (fun e => m0 (le_antisymm (le_self_add.trans e.le) zero_le)) ra).trans au
    exact val1 a ha _ c4 ra lu _ (eF _ c3 cu) (by
      rw [c5]; exact (cod_nx (rem_bd' D g c4.1 lB c1)).trans_le (pow_mono (Order.add_one_le_of_lt (g.bm _ (D.BB lB) a ha la)))) (by
      rw [c5]; exact lN_code (rem_bd' D g c4.1 lB c1))
  have rho : ∀ a ∈ B, ∀ m ∈ Q, ω ^ ζ ≤ m → m < ω ^ a → ω ^ a < u → ρ m % ε₀ = 0 ∧ ∀ n, n = 0 ∨ n ∈ N → ρ m + n ≤ ρ (m + n) := fun a ha m hm l ma au => by
    have lB := D.ql m hm l
    have lB' := D.BB lB
    have m0 : m ≠ 0 := ((o0 ζ).trans_le l).ne'
    have la : log ω m < a := (lt_opow_iff_log_lt one_lt_omega0 m0).1 ma
    have la' : ω ^ (log ω m + 1) ≤ ω ^ a := pow_mono (Order.add_one_le_of_lt la)
    have sB := D.su _ lB
    have su := la'.trans_lt au
    have C := cdJ m hm l
    have cz : ∀ n, n = 0 ∨ n ∈ N → cod (m + n) < ω ^ (log ω m + 1) := fun n hn => by rw [(C n hn).2.1]; exact cod_nx (C n hn).1
    have c0 := C 0 (.inl rfl)
    rw [add_zero] at c0
    have cz0 := cz 0 (.inl rfl)
    rw [add_zero] at cz0
    have cu := cz0.trans su
    have k1 : R (cod m) (ω ^ (log ω m + 1)) := by
      rw [c0.2.1]; exact (pos_end h (zb _ lB') (pos_iff_ne_zero.2 m0) c0.1).2 (D.qm m hm)
    have k2 := WR _ _ c0.2.2.1 (Jp _ sB) cu su k1
    have l2 := Wlt _ _ c0.2.2.1 (Jp _ sB) cu su cz0
    have fb : ω ^ b₀ < F ζ β κ (cod m) := by rw [c0.2.2.2.2]; exact (pow_lt (g.bh _ lB')).trans (cod_ge _ _)
    have np := Wpow _ c0.2.2.1 cu fb
    have np1 : W (cod m) ∉ Label.Pow := fun q => cod_pow (rem_bd' D g c0.2.2.2.1.1 lB c0.1) (by have := np.2.2 q; rwa [c0.2.2.2.2] at this)
    have pz : W (ω ^ (log ω m + 1)) ∈ Label.Pow := by rw [Wv _ sB su]; exact pow_mem (b1.trans (exb _ sB su).le)
    obtain ⟨e, s, e1, hs, x1, x2, s0, sm⟩ := big_form h (((by simpa using pow_mono b1 : (ω : O) ≤ ω ^ b₀)).trans np.1.le) np1 l2 pz k2
    have es : ρ m = s := by show lN (W (cod m)) = s; rw [x1]; exact lN_code hs
    refine ⟨es ▸ sm, fun n hn => ?_⟩
    rcases hn with rfl | hn
    · rw [add_zero, add_zero]
    -- the positions behind
    have pc : ∀ n ∈ N, ∃ t, 0 < t ∧ s + t < ω ^ (e + 1) ∧ W (cod (m + n)) = ω ^ e * 2 + (s + t) ∧ ρ (m + n) = s + t := fun n hn => by
      have cn := C n (.inr hn)
      have czn := cz n (.inr hn)
      have l3 : cod m < cod (m + n) := by rw [c0.2.1, cn.2.1]; exact (add_lt_add_iff_left _).2 (lt_add_of_pos_right _ (D.nn n hn).1)
      have l4 := Wlt _ _ c0.2.2.1 cn.2.2.1 cu (czn.trans su) l3
      have l5 := Wlt _ _ cn.2.2.1 (Jp _ sB) (czn.trans su) su czn
      rw [x1] at l4
      rw [x2] at l5
      obtain ⟨t, ht⟩ := exists_add_of_le l4.le
      have t0 : 0 < t := by rw [ht] at l4; exact (lt_add_iff_pos_right _).1 l4
      have st : s + t < ω ^ (e + 1) := by rw [ht, add_assoc] at l5; exact lt_of_le_of_lt le_add_self l5
      exact ⟨t, t0, st, by rw [ht, add_assoc], by show lN (W (cod (m + n))) = _; rw [ht, add_assoc]; exact lN_code st⟩
    choose! t t1 t2 t3 t4 using pc
    rw [es, t4 n hn]
    refine add_le_add_right (D.np n hn t ⟨fun a ha b hb l => ?_, fun a ha => t1 a ha.1, fun a ha b hb kk => ?_⟩) s
    · have ca := C a (.inr ha.1)
      have cb := C b (.inr hb.1)
      have := Wlt _ _ ca.2.2.1 cb.2.2.1 ((cz a (.inr ha.1)).trans su) ((cz b (.inr hb.1)).trans su)
        (by rw [ca.2.1, cb.2.1]; exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 l))
      rw [t3 a ha.1, t3 b hb.1] at this
      exact (add_lt_add_iff_left _).1 ((add_lt_add_iff_left _).1 this)
    · have ca := C a (.inr ha.1)
      have cb := C b (.inr hb.1)
      have a0 := (D.nn a ha.1).1
      have p : ∀ {t : O}, 0 < t → 0 < s + t := fun h => h.trans_le le_add_self
      have k3 : R (cod (m + a)) (cod (m + b)) := by
        rw [ca.2.1, cb.2.1]
        exact (pos_iff h (zb _ lB') (a0.trans_le le_add_self) ca.1 cb.1).2 ((all_shift (D.qm m hm) a0.ne').2 kk)
      have := WR _ _ ca.2.2.1 cb.2.2.1 ((cz a (.inr ha.1)).trans su) ((cz b (.inr hb.1)).trans su) k3
      rw [t3 a ha.1, t3 b hb.1, pos_iff h e1 (p (t1 a ha.1)) (t2 a ha.1) (t2 b hb.1)] at this
      exact (all_shift sm (t1 a ha.1).ne').1 this
  -- the new labels
  let j : O → ℕ := fun m => (D.fQ.toFinset.filter (· < m)).card
  have jm : ∀ m ∈ Q, ∀ m', m < m' → j m < j m' := fun m hm m' l => Finset.card_lt_card (by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans l⟩
    · have : m ∈ D.fQ.toFinset.filter (· < m') := by simp [hm, l]
      rw [← e] at this; simp at this)
  let tied : O → Prop := fun m => ∃ a ∈ B, q ≤ a ∧ m < ω ^ a ∧ ω ^ a + m < u
  let tt : O → O := fun m => if tied m then ρ m else κ m
  let hh : O → O := fun m => ω ^ β' (log ω m) * ((j m + 1 : ℕ) : O)
  let κ' : O → O := fun m => if m < ω ^ ζ then m else min (tt m) (hh m)
  have κs : ∀ {m}, m < ω ^ ζ → κ' m = m := fun l => if_pos l
  have κb : ∀ {m}, ω ^ ζ ≤ m → κ' m = min (tt m) (hh m) := fun l => if_neg (not_lt.2 l)
  have tval : ∀ a ∈ B, ∀ m ∈ Q, ω ^ ζ ≤ m → m < ω ^ a → ω ^ a + m < u → W (ω ^ a + m) = ω ^ ex a + ρ m := fun a ha m hm l ma lu => by
    have := valB a ha m hm l ma (le_self_add.trans_lt lu) 0 (.inl rfl) (by rwa [add_zero])
    rwa [add_zero] at this
  have tκ : ∀ m ∈ Q, ω ^ ζ ≤ m → tt m ≤ κ m := fun m hm l => by
    by_cases ht : tied m
    · rw [show tt m = ρ m from if_pos ht]
      obtain ⟨a, ha, qa, ma, lu⟩ := ht
      have cu : cod m < u := ((cod_lt ((o0 ζ).trans_le l).ne' ma).trans_le le_self_add).trans lu
      have cJ := (cdJ m hm l 0 (.inl rfl)).2.2.1
      rw [add_zero] at cJ
      rcases lt_or_ge (κ m) (ω ^ β q) with r | r
      · have k0 : κ m ≠ 0 := (zero_le.trans_lt (big hm l)).ne'
        have xE : cod (κ m) ∈ E := .inr (.inr (.inl ⟨κ m, ⟨⟨m, hm, rfl⟩, k0, r⟩, rfl⟩))
        have qa' : ω ^ β q ≤ ω ^ β a := pow_mono (by rcases qa.eq_or_lt with rfl | q'; exacts [le_rfl, (g.bm q qB a ha q').le])
        have := val1 a ha m (Rsm hm).1 ma lu _ xE ((cod_lt k0 r).trans_le qa') (by rw [lN_cod, remm hm])
        rw [f3 _ xE (cod_lt k0 r), lN_cod, tval a ha m hm l ma lu] at this
        exact (add_left_cancel this).le
      · exact ((lN_le _).trans (Wq _ cJ cu).le).trans r
    · exact (show tt m = κ m from if_neg ht).le
  have tm : ∀ m ∈ Q, ω ^ ζ ≤ m → ∀ m' ∈ Q, m < m' → tt m < tt m' := fun m hm l m' hm' mm => by
    by_cases ht : tied m'
    · obtain ⟨a, ha, qa, ma, lu⟩ := id ht
      have l1 : ω ^ a + m < ω ^ a + m' := (add_lt_add_iff_left _).2 mm
      rw [show tt m' = ρ m' from if_pos ht, show tt m = ρ m from if_pos ⟨a, ha, qa, mm.trans ma, l1.trans lu⟩]
      have := Wlt _ _ (.val a m ha (Rsm hm).1 (mm.trans ma)) (.val a m' ha (Rsm hm').1 ma) (l1.trans lu) lu l1
      rw [tval a ha m hm l (mm.trans ma) (l1.trans lu), tval a ha m' hm' (l.trans mm.le) ma lu] at this
      exact (add_lt_add_iff_left _).1 this
    · rw [show tt m' = κ m' from if_neg ht]
      exact (tκ m hm l).trans_lt (g.km m hm m' hm' mm)
  have tb : ∀ m ∈ Q, ω ^ ζ ≤ m → ω ^ b₀ < tt m := fun m hm l => by
    by_cases ht : tied m
    · obtain ⟨a, ha, qa, ma, lu⟩ := id ht
      have mm := z0.trans_le l
      have l1 : ω ^ a + ω ^ b₀ < ω ^ a + m := (add_lt_add_iff_left _).2 mm
      rw [show tt m = ρ m from if_pos ht]
      have := Wlt _ _ (.val a _ ha (Rsm D.qb).1 (mm.trans ma)) (.val a m ha (Rsm hm).1 ma) (l1.trans lu) lu l1
      rw [valS a ha _ (Rsm D.qb).1 (mm.trans ma) (l1.trans lu) z0, tval a ha m hm l ma lu] at this
      exact (add_lt_add_iff_left _).1 this
    · rw [show tt m = κ m from if_neg ht]; exact big hm l
  have hlt : ∀ m, hh m < ω ^ (β' (log ω m) + 1) := fun m => by
    have := mul_lt (a := β' (log ω m)) (j m + 1) (o0 _); rwa [add_zero] at this
  have hge : ∀ m, ω ^ β' (log ω m) ≤ hh m := fun m => le_mul_of_one_le_right zero_le (by exact_mod_cast Nat.le_add_left 1 (j m))
  have hm' : ∀ m ∈ Q, ω ^ ζ ≤ m → ∀ m' ∈ Q, m < m' → hh m < hh m' := fun m hm l m' hm' mm => by
    have b1 := D.BB (D.ql m hm l)
    have b2 := D.BB (D.ql m' hm' (l.trans mm.le))
    rcases (log_mono_right ω mm.le).lt_or_eq with e | e
    · exact ((hlt m).trans_le (pow_mono (Order.add_one_le_of_lt (n5 _ b2 _ b1 e)))).trans_le (hge m')
    · show ω ^ β' (log ω m) * _ < ω ^ β' (log ω m') * _
      rw [e]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right (jm m hm m' mm) 1) (o0 _)
  have g' : Gd ζ b₀ B₀ B Q β' κ' := by
    refine ⟨fun a ha b hb l => n5 b hb a ha l, n4, fun b hb => nn hb, fun m hm m' hm'' mm => ?_, fun m _ l => κs l, fun m hm => ?_, fun m hm b hb l => ?_⟩
    · rcases lt_or_ge m' (ω ^ ζ) with r | r
      · rw [κs r, κs (mm.trans r)]; exact mm
      · rw [κb r]
        rcases lt_or_ge m (ω ^ ζ) with r' | r'
        · rw [κs r']
          have := D.qz m hm r'
          exact lt_min (this.trans_lt (tb m' hm'' r)) (this.trans_lt ((pow_lt (n4 _ (D.BB (D.ql m' hm'' r)))).trans_le (hge m')))
        · rw [κb r']; exact lt_min ((min_le_left _ _).trans_lt (tm m hm r' m' hm'' mm)) ((min_le_right _ _).trans_lt (hm' m hm r' m' hm'' mm))
    · rcases lt_or_ge m (ω ^ ζ) with r | r
      · rw [κs r]; exact D.qm m hm
      · rw [κb r]
        rcases min_choice (tt m) (hh m) with e | e <;> rw [e]
        · by_cases ht : tied m
          · rw [show tt m = ρ m from if_pos ht]
            obtain ⟨a, ha, qa, ma, lu⟩ := ht
            exact (rho a ha m hm r ma (le_self_add.trans_lt lu)).1
          · rw [show tt m = κ m from if_neg ht]; exact g.ke m hm
        · exact mult_two (D.eb.trans (n4 _ (D.BB (D.ql m hm r))).le) _
    · rcases lt_or_ge m (ω ^ ζ) with r | r
      · rw [κs r]; exact (D.qz m hm r).trans_lt (pow_lt (n4 b hb))
      · rw [κb r]
        have lb : log ω m < b := (lt_opow_iff_log_lt one_lt_omega0 ((o0 ζ).trans_le r).ne').1 l
        exact (min_le_right _ _).trans_lt ((hlt m).trans_le (pow_mono (Order.add_one_le_of_lt (n5 b hb _ (D.BB (D.ql m hm r)) lb))))
  have κle : ∀ m ∈ Q, κ' m ≤ κ m := fun m hm => by
    rcases lt_or_ge m (ω ^ ζ) with r | r
    · rw [κs r, g.kl m hm r]
    · rw [κb r]; exact (min_le_left _ _).trans (tκ m hm r)
  have rle : ∀ r, mu r ∈ Q → rem κ' r ≤ rem κ r := fun r hr => add_le_add_left (κle _ hr) _
  have κ0' : rem κ' 0 = 0 := (rem_zero D g' r0'.1).1 rfl
  have Fp' : ∀ b ∈ B, F ζ β' κ' (ω ^ b) = ω ^ β' b := fun b hb => by
    have := F_val (β := β') (κ := κ') (D.zB b hb) (o0 b); rwa [add_zero, κ0', add_zero] at this
  refine ⟨β', κ', g', fun x hx => ?_, ?_, fun b hb hs hbq => ?_, fun q₁ hq₁ qq y hy l1 l2 kb => ?_⟩
  · cases hx with
    | low x a hx => rw [F_low (hx.trans z0), F_low (hx.trans z0)]
    | val b r hb hr hx =>
      rw [F_val (D.zB b hb) hx, F_val (D.zB b hb) hx]
      exact add_le_add (pow_mono (n3 b hb)) (rle r hr.1)
    | cod b r hb hr hx =>
      rw [F_cod (D.zB b (D.BB hb)) hx, F_cod (D.zB b (D.BB hb)) hx]
      exact add_le_add (mul_le_mul_left (pow_mono (n3 b (D.BB hb))) 2) (rle r hr.1)
  · rw [Fp' q qB, Fp q qB]; exact pow_lt ((n2 q qB pu).trans_lt (exq q qB pu))
  · rw [Fp' b hb, Fp b hb, nt hs fun hm => hbq.elim (fun q => q.not_ge hm.1) fun q => q.not_gt hm.2]
  -- what the powers reach
  have u1 : ω ^ q₁ < u := l1.trans l2
  have ns1 : ¬ ∃ a, a ∈ B₀ ∧ q₁ = a + 1 := by
    rintro ⟨a, -, rfl⟩
    obtain ⟨v, v1, v2, v3⟩ := (power_lim h lN_le (pow_mem le_add_self) l1 kb).2 (ω ^ a) (pow_lt (lt_add_one a))
    exact no_pow v2 v3 v1
  have e1 : β' q₁ = ex q₁ := ns ns1 ⟨qq, u1⟩
  have lo : ω ^ β' q₁ < F ζ β' κ' y := by rw [← Fp' q₁ hq₁]; exact F_lt D g' (Jp q₁ hq₁).pnt hy.pnt l1
  rw [Fp' q₁ hq₁]
  suffices H : ∃ z, J z ∧ z < u ∧ R (ω ^ q₁) z ∧ F ζ β' κ' y ≤ W z by
    obtain ⟨z, z1, z2, z3, z4⟩ := H
    have := WR _ _ (Jp q₁ hq₁) z1 u1 z2 z3
    rw [Wv q₁ hq₁ u1, ← e1] at this
    exact h.mid this lo.le z4
  have kq : R (ω ^ q) (ω ^ q₁) := first _ (Jp q₁ hq₁) (pow_mono qq) u1
  have stop : ∀ {z}, R (ω ^ q₁) z → z < u := fun {z} kz => by
    by_contra c
    exact nu (h.mid (trans h kq kz) pu.le (not_lt.1 c))
  cases hy with
  | low y a hy => exact absurd (hy.trans (z0.trans_le (pow_mono (D.zB q₁ hq₁)))) l1.not_gt
  | val b r hb hr hy =>
    refine ⟨_, .val b r hb hr hy, l2, kb, ?_⟩
    have bu : ω ^ b < u := le_self_add.trans_lt l2
    have qb : q ≤ b := qq.trans ((blk_cmp le_rfl (pow_lt (lt_add_one q₁)) le_self_add (val_nx' hy)).2 l1.le)
    rw [F_val (D.zB b hb) hy]
    rcases lt_or_ge r (ω ^ ζ) with s | s
    · rw [valS b hb r hr hy l2 s, rem_low g' hr.1 s]; exact add_le_add_left (pow_mono (n2 b hb bu)) _
    · have mz : ω ^ ζ ≤ mu r := by
        have := mu_mono s
        have e := (mu_of (m := ω ^ ζ) (n := 0) (mult_pow (D.eb.trans D.bz.le)) (epsilon_pos 0)).1
        rw [add_zero] at e; rwa [e] at this
      have ma : mu r < ω ^ b := (mu_le r).trans_lt hy
      have e := valB b hb _ hr.1 mz ma bu _ hr.2 (by rwa [mu_add])
      rw [mu_add] at e
      rw [e]
      refine add_le_add (pow_mono (n2 b hb bu)) ?_
      have ht : tied (mu r) := ⟨b, hb, qb, ma, lt_of_le_of_lt ((add_le_add_iff_left _).2 (mu_le r)) l2⟩
      have h1 : κ' (mu r) ≤ ρ (mu r) := by rw [κb mz, show tt (mu r) = ρ (mu r) from if_pos ht]; exact min_le_left _ _
      have h2 := (rho b hb _ hr.1 mz ma bu).2 _ hr.2
      rw [mu_add] at h2
      exact (add_le_add_left h1 _).trans h2
  | cod b r hb hr hy =>
    have hB := D.BB hb
    have qb1 : q₁ ≤ b := (blk_cmp le_rfl (pow_lt (lt_add_one q₁)) (cod_ge _ _).le (cod_nx hy)).2 l1.le
    have tow : ∀ {s : O}, s ≤ r → R (ω ^ q₁) (ω ^ b * 2 + s) := fun {s} hs =>
      h.mid kb ((pow_mono qb1).trans (cod_ge _ _).le) ((add_le_add_iff_left _).2 hs)
    by_cases m0 : mu r = 0
    swap
    · -- then the end of the block is reached
      have k1 := tow (mu_le r)
      have k2 : R (ω ^ q₁) (ω ^ (b + 1)) := trans h k1 ((pos_end h (zb b hB) (pos_iff_ne_zero.2 m0) ((mu_le r).trans_lt hy)).2 (mu_mod r))
      have sB := D.su b hb
      refine ⟨_, Jp _ sB, stop k2, k2, ?_⟩
      rw [F_cod (D.zB b hB) hy, Wv _ sB (stop k2)]
      exact (cod_nx (rem_bd' D g' hr.1 hb hy)).le.trans (pow_mono (by rw [← nn hb]; exact n2 _ sB (stop k2)))
    · -- small positions
      refine ⟨_, .cod b r hb hr hy, l2, kb, ?_⟩
      have rε : r < ε₀ := by rw [← mu_add r, m0, zero_add]; exact rest_lt r
      have rr : r % ε₀ = r := mod_eq_of_lt rε
      have bu : ω ^ b < u := (cod_ge _ _).trans l2
      have εb : (ε₀ : O) < ω ^ (b + 1) := (eps_le_pow (eb b hB)).trans_lt (pow_lt (lt_add_one b))
      have rz : r < ω ^ ζ := rε.trans ((eps_le_pow D.eb).trans_lt z0)
      rw [F_cod (D.zB b hB) hy, rem_low g' hr.1 rz]
      have JN : ∀ n, n = 0 ∨ n ∈ N → J (ω ^ b * 2 + n) := fun n hn => by
        have nε : n < ε₀ := by rcases hn with rfl | hn; exacts [epsilon_pos 0, (D.nn n hn).2]
        refine .cod b n hb ⟨?_, by rw [mod_eq_of_lt nε]; exact hn⟩ (nε.trans εb)
        rw [mu, div_eq_zero_of_lt nε, mul_zero]; exact D.q0
      have k0 : R (ω ^ q₁) (ω ^ b * 2 + 0) := tow zero_le
      have k1 : R (ω ^ q₁) (ω ^ b * 2 + 1) := trans h k0 (by rw [add_zero]; exact st_next h (zb b hB))
      have J0 := JN 0 (.inl rfl)
      have J1 := JN 1 (.inr D.n1)
      have st : ω ^ β' b * 2 ≤ W (ω ^ b * 2 + 0) := by
        have k3 := WR _ _ J0 J1 (stop k0) (stop k1) (by rw [add_zero]; exact st_next h (zb b hB))
        have l3 := Wlt _ _ J0 J1 (stop k0) (stop k1) ((add_lt_add_iff_left _).2 zero_lt_one)
        have l4 := Wlt _ _ (Jp b hB) J0 bu (stop k0) (cod_ge _ _)
        rw [Wv b hB bu] at l4
        exact (mul_le_mul_left (pow_mono (n2 b hB bu)) 2).trans (behind h (b1.trans (exb b hB bu).le) l4 l3 k3)
      by_cases r0 : r = 0
      · subst r0; exact (add_zero _).le.trans st
      have rN : r ∈ N := by have := hr.2; rw [rr] at this; exact this.resolve_left r0
      have up : ∀ e ∈ Up N r, R (ω ^ q₁) (ω ^ b * 2 + e) := fun e he => by
        rcases he.2 with l | ⟨m, m1, m2, m3⟩
        · exact tow l
        · exact trans h (tow m2) ((pos_iff h (zb b hB) (D.nn m m1).1 ((D.nn m m1).2.trans εb) ((D.nn e he.1).2.trans εb)).2 m3)
      let gg : O → O := fun e => W (ω ^ b * 2 + e) - ω ^ β' b * 2
      have W0 : ∀ e ∈ Up N r, ω ^ β' b * 2 < W (ω ^ b * 2 + e) := fun e he =>
        st.trans_lt (Wlt _ _ J0 (JN e (.inr he.1)) (stop k0) (stop (up e he)) ((add_lt_add_iff_left _).2 (D.nn e he.1).1))
      have C : Cvr (Up N r) gg := by
        refine ⟨fun e he e' he' l => sub_mono (W0 e he).le (Wlt _ _ (JN e (.inr he.1)) (JN e' (.inr he'.1)) (stop (up e he)) (stop (up e' he')) ((add_lt_add_iff_left _).2 l)),
          fun e he => ?_, fun e he e' he' kk => ?_⟩
        · have := sub_mono le_rfl (W0 e he); rwa [Ordinal.sub_self] at this
        · have k3 := WR _ _ (JN e (.inr he.1)) (JN e' (.inr he'.1)) (stop (up e he)) (stop (up e' he'))
            ((pos_iff h (zb b hB) (D.nn e he.1).1 ((D.nn e he.1).2.trans εb) ((D.nn e' he'.1).2.trans εb)).2 kk)
          refine dist_all h (D.eb.trans (n4 b hB).le) (W0 e he) (fun hP => ?_) k3
          have eε := (D.nn e he.1).2.trans εb
          have Fe := F_cod (β := β) (κ := κ) (D.zB b hB) eε
          have mq : mu e ∈ Q := by rw [mu, div_eq_zero_of_lt (D.nn e he.1).2, mul_zero]; exact D.q0
          have := (Wpow _ (JN e (.inr he.1)) (stop (up e he)) (by rw [Fe]; exact (pow_lt (g.bh b hB)).trans (cod_ge _ _))).2.2 hP
          rw [Fe] at this
          exact cod_pow (rem_bd' D g mq hb eε) this
      have := D.np r rN gg C
      have rU : r ∈ Up N r := ⟨rN, .inl le_rfl⟩
      calc ω ^ β' b * 2 + r ≤ ω ^ β' b * 2 + gg r := (add_le_add_iff_left _).2 this
        _ = W (ω ^ b * 2 + r) := Ordinal.add_sub_cancel_of_le (W0 r rU).le

end LogicUnity.CrossRepo.RoadFoothillBase.Rest

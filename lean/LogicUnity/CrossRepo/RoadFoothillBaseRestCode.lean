import LogicUnity.CrossRepo.RoadFoothillBaseRestCover

/-!
# Rule N: a power with all costs reaches everything

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.
Rule N is `p (x, y) = y + lN x` (`RoadFoothillBaseRest`); no marks.

* `code`: each finite set of names over a power has a way, and where the way leads from another power, there is a map of the names.
* `real_reach`: a limit of powers that have all smaller costs has the cost.
* `full_of_real`: **a power that has all costs with labels below it reaches everything.**
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.RoadFoothillBase.Rest

open Ordinal
open Jump (Cp ResP Gr)
open Region (refl le trans)
open Free
open RoadFoothillsPlaceMod (All eps_ne)
open RoadFoothillsRule (O add_pow pow_mono pow_lt)
open Pins (Cvr Up)

variable {R : O → O → Prop} {Λ ζ b₀ : O} {B₀ B Q N : Set O} {κ : O → O}

/-- Labels that go below `ω ^ (b₀ + 1)`. -/
structure Kd (ζ b₀ : O) (Q : Set O) (κ : O → O) : Prop where
  km : ∀ m ∈ Q, ∀ m' ∈ Q, m < m' → κ m < κ m'
  kl : ∀ m ∈ Q, m < ω ^ ζ → κ m = m
  ke : ∀ m ∈ Q, κ m % ε₀ = 0
  kb : ∀ m ∈ Q, κ m < ω ^ (b₀ + 1)
  kd : ∀ m ∈ Q, κ m ≤ m

theorem mk_kd (D : Dt ζ b₀ B₀ B Q N) : ∃ κ, Kd ζ b₀ Q κ := by
  classical
  let j : O → ℕ := fun m => (D.fQ.toFinset.filter (· < m)).card
  have jm : ∀ m ∈ Q, ∀ m', m < m' → j m < j m' := fun m hm m' l => Finset.card_lt_card (by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans l⟩
    · have : m ∈ D.fQ.toFinset.filter (· < m') := by simp [hm, l]
      rw [← e] at this; simp at this)
  have p0 : (0 : O) < ω ^ b₀ := opow_pos _ omega0_pos
  have z0 : ω ^ b₀ < ω ^ ζ := pow_lt D.bz
  have hb : ∀ n : ℕ, ω ^ b₀ * (n : O) < ω ^ (b₀ + 1) := fun n => by
    have := mul_lt (a := b₀) (r := 0) n (opow_pos _ omega0_pos); rwa [add_zero] at this
  have lz : ω ^ (b₀ + 1) ≤ ω ^ ζ := pow_mono (Order.add_one_le_of_lt D.bz)
  let κ : O → O := fun m => if m < ω ^ ζ then m else ω ^ b₀ * ((j m + 1 : ℕ) : O)
  have k1 : ∀ {m}, m < ω ^ ζ → κ m = m := fun l => if_pos l
  have k2 : ∀ {m}, ω ^ ζ ≤ m → κ m = ω ^ b₀ * ((j m + 1 : ℕ) : O) := fun l => if_neg (not_lt.2 l)
  refine ⟨κ, fun m hm m' hm' l => ?_, fun m _ l => k1 l, fun m hm => ?_, fun m hm => ?_, fun m _ => ?_⟩
  · rcases lt_or_ge m' (ω ^ ζ) with r | r
    · rw [k1 r, k1 (l.trans r)]; exact l
    · rw [k2 r]
      rcases lt_or_ge m (ω ^ ζ) with r' | r'
      · rw [k1 r']
        have := jm _ D.qb m' (z0.trans_le r)
        refine (D.qz m hm r').trans_lt ?_
        calc ω ^ b₀ = ω ^ b₀ * 1 := (mul_one _).symm
          _ < _ := mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : 1 < j m' + 1)) p0
      · rw [k2 r']; exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right (jm m hm m' l) 1) p0
  · rcases lt_or_ge m (ω ^ ζ) with r | r
    · rw [k1 r]; exact D.qm m hm
    · rw [k2 r]; exact mult_two D.eb _
  · rcases lt_or_ge m (ω ^ ζ) with r | r
    · rw [k1 r]; exact (D.qz m hm r).trans_lt (pow_lt (lt_add_one _))
    · rw [k2 r]; exact hb _
  · rcases lt_or_ge m (ω ^ ζ) with r | r
    · rw [k1 r]
    · rw [k2 r]; exact (hb _).le.trans (lz.trans r)

theorem Kd.gd (D : Dt ζ b₀ B₀ B Q N) (K : Kd ζ b₀ Q κ) : Gd ζ b₀ B₀ B Q id κ :=
  ⟨fun _ _ _ _ l => l, fun b hb => D.bz.trans_le (D.zB b hb), fun _ _ => rfl, K.km, K.kl, K.ke, fun m hm _ _ l => (K.kd m hm).trans_lt l⟩

theorem Kd.rb (D : Dt ζ b₀ B₀ B Q N) (K : Kd ζ b₀ Q κ) {r : O} (hr : mu r ∈ Q) : rem κ r < ω ^ (b₀ + 1) :=
  add_pow (K.kb _ hr) ((rest_lt r).trans_le (eps_le_pow (D.eb.trans (lt_add_one _).le)))

theorem Kd.rle (K : Kd ζ b₀ Q κ) {r : O} (hr : mu r ∈ Q) : rem κ r ≤ r := by
  conv_rhs => rw [← mu_add r]
  exact add_le_add_left (K.kd _ hr) _

/-- Blocks next to a used block are put next to its image. -/
theorem mk_gd (D : Dt ζ b₀ B₀ B Q N) (K : Kd ζ b₀ Q κ) (lim : ∀ a < ζ, a + 1 < ζ) (β : O → O) (X : O → Prop)
    (dn : ∀ a ∈ B, ∀ b ∈ B, a < b → X b → X a) (nx : ∀ b ∈ B, (¬ ∃ a, a ∈ B₀ ∧ b = a + 1) → X b)
    (mo : ∀ a ∈ B, ∀ b ∈ B, a < b → X b → β a < β b) (lo : ∀ b ∈ B, X b → b₀ < β b) (hi : ∀ b ∈ B, X b → β b < ζ) :
    ∃ β', Gd ζ b₀ B₀ B Q β' κ ∧ (∀ b ∈ B, β' b < ζ) ∧ (∀ b ∈ B, (¬ ∃ a, a ∈ B₀ ∧ b = a + 1) → β' b = β b) ∧ ∀ b ∈ B, X b → β' b ≤ β b := by
  let β' : O → O := nb B₀ (fun _ => False) β β
  have ns : ∀ {b}, (¬ ∃ a, a ∈ B₀ ∧ b = a + 1) → β' b = β b := fun h1 => nb_st h1 id
  have nn : ∀ {a}, a ∈ B₀ → β' (a + 1) = β' a + 1 := fun h1 => nb_succ h1
  have n3 : ∀ b, b ∈ B → X b → β' b ≤ β b := fun b => by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    intro hb xb
    by_cases hs : ∃ a, a ∈ B₀ ∧ b = a + 1
    · obtain ⟨a, ha, rfl⟩ := hs
      have la := lt_add_one a
      rw [nn ha]
      exact Order.add_one_le_of_lt ((ih a la (D.BB ha) (dn a (D.BB ha) _ hb la xb)).trans_lt (mo a (D.BB ha) _ hb la xb))
    · exact (ns hs).le
  have n4 : ∀ b, b ∈ B → b₀ < β' b ∧ β' b < ζ := fun b => by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    intro hb
    by_cases hs : ∃ a, a ∈ B₀ ∧ b = a + 1
    · obtain ⟨a, ha, rfl⟩ := hs
      have := ih a (lt_add_one a) (D.BB ha)
      rw [nn ha]; exact ⟨this.1.trans (lt_add_one _), lim _ this.2⟩
    · rw [ns hs]; exact ⟨lo b hb (nx b hb hs), hi b hb (nx b hb hs)⟩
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
    · have xb := nx b hb hs
      rw [ns hs]; exact (n3 a ha (dn a ha b hb l xb)).trans_lt (mo a ha b hb l xb)
  exact ⟨β', ⟨fun a ha b hb l => n5 b hb a ha l, fun b hb => (n4 b hb).1, fun b hb => nn hb, K.km, K.kl, K.ke,
    fun m hm b hb _ => (K.kb m hm).trans_le (pow_mono (Order.add_one_le_of_lt (n4 b hb).1))⟩, fun b hb => (n4 b hb).2, fun b _ hs => ns hs, n3⟩

/-! ### Points with a place -/

/-- Points that ways can end at, and their places. -/
inductive Kp (κ : O → O) (B₀ B Q N : Set O) : O → Pl → Prop
  | pw (b : O) (hb : b ∈ B) : Kp κ B₀ B Q N (ω ^ b) (b, none)
  | val (b r : O) (hb : b ∈ B) (hr : Rs Q N r) (r0 : r ≠ 0) (h : r < ω ^ b) : Kp κ B₀ B Q N (ω ^ b + r) (b, some (.lb (rem κ r)))
  | cod (b d : O) (hb : b ∈ B₀) (hd : d ∈ N) (top : ∀ e ∈ Up N d, e ≤ d) : Kp κ B₀ B Q N (ω ^ b * 2 + d) (b, some (.g d))

def im (β : O → O) (y : Pl) : Pl := (β y.1, y.2)

section places
variable (D : Dt ζ b₀ B₀ B Q N) (K : Kd ζ b₀ Q κ)
include D

theorem eps_next {b : O} (hb : b ∈ B) : (ε₀ : O) < ω ^ (b + 1) := eps_lt ((D.eb.trans_lt D.bz).trans_le (D.zB b hb))

theorem Kp.blk {x : O} {y : Pl} (h : Kp κ B₀ B Q N x y) : y.1 ∈ B ∧ ω ^ y.1 ≤ x ∧ x < ω ^ (y.1 + 1) := by
  cases h with
  | pw b hb => exact ⟨hb, le_rfl, pow_lt (lt_add_one b)⟩
  | val b r hb hr r0 h => exact ⟨hb, le_self_add, val_nx' h⟩
  | cod b d hb hd top => exact ⟨D.BB hb, (cod_ge _ _).le, cod_nx ((D.nn d hd).2.trans (eps_next D (D.BB hb)))⟩

theorem Kp.fin : {x | ∃ y, Kp κ B₀ B Q N x y}.Finite := by
  refine ((D.fB.image fun b => ω ^ b).union (((D.fB.prod (Rs_fin D.fQ D.fN)).image fun p : O × O => ω ^ p.1 + p.2).union
    (((D.fB.subset D.BB).prod D.fN).image fun p : O × O => ω ^ p.1 * 2 + p.2))).subset ?_
  rintro x ⟨y, hx⟩
  cases hx with
  | pw b hb => exact .inl ⟨b, hb, rfl⟩
  | val b r hb hr r0 h => exact .inr (.inl ⟨(b, r), ⟨hb, hr⟩, rfl⟩)
  | cod b d hb hd top => exact .inr (.inr ⟨(b, d), ⟨hb, hd⟩, rfl⟩)

include K

theorem rem_pos {r : O} (hr : mu r ∈ Q) (r0 : r ≠ 0) : rem κ r ≠ 0 := fun e => r0 ((rem_zero D (K.gd D) hr).2 e)

theorem Kp.vle {x : O} {y : Pl} (h : Kp κ B₀ B Q N x y) : vl y ≤ x := by
  cases h with
  | pw b hb => exact le_rfl
  | val b r hb hr r0 h => exact (add_le_add_iff_left _).2 (K.rle hr.1)
  | cod b d hb hd top => exact le_rfl

theorem Kp.ok {x : O} {y : Pl} (h : Kp κ B₀ B Q N x y) {b : O} (hb : b₀ < b) : Okp b y.2 := by
  cases h with
  | pw b hb => trivial
  | val b r hb' hr r0 h => exact ⟨rem_pos D K hr.1 r0, (K.rb D hr.1).trans_le (pow_mono (Order.add_one_le_of_lt hb))⟩
  | cod b d hb hd top => exact D.nn d hd

variable (hΛ : ω ^ (b₀ + 1) ≤ Λ)
include hΛ

theorem Kp.pok {x : O} {y : Pl} (h : Kp κ B₀ B Q N x y) : ∀ π, y.2 = some π → Pok Λ π := by
  cases h with
  | pw b hb => intro π e; cases e
  | val b r hb hr r0 h => intro π e; cases e; exact ⟨rem_pos D K hr.1 r0, (K.rb D hr.1).trans_le hΛ⟩
  | cod b d hb hd top =>
    intro π e; cases e
    exact ⟨(D.nn d hd).1, (D.nn d hd).2, Up N d, D.fN.subset fun e he => he.1, ⟨hd, .inl le_rfl⟩, fun e he => ⟨(D.nn e he.1).1, top e he⟩,
      fun g g1 g2 g3 => D.np d hd g ⟨g1, g2, g3⟩⟩

/-- Points of one block have the order of their positions. -/
theorem Kp.cmp {x x' : O} {y y' : Pl} (h : Kp κ B₀ B Q N x y) (h' : Kp κ B₀ B Q N x' y') (e : y.1 = y'.1) :
    (x < x' → ex Λ y.2 < ex Λ y'.2) ∧ (x = x' → y = y') := by
  have rΛ : ∀ {r}, mu r ∈ Q → rem κ r < Λ := fun hr => (K.rb D hr).trans_le hΛ
  cases h with
  | pw b hb =>
    cases h' with
    | pw b' hb' => simp only at e; subst e; exact ⟨fun l => absurd l (lt_irrefl _), fun _ => rfl⟩
    | val b' r hb' hr r0 h =>
      simp only at e; subst e
      exact ⟨fun _ => pos_iff_ne_zero.2 (rem_pos D K hr.1 r0), fun q => absurd q (lt_add_of_pos_right _ (pos_iff_ne_zero.2 r0)).ne⟩
    | cod b' d hb' hd top => simp only at e; subst e; exact ⟨fun _ => (D.nn d hd).1.trans_le le_add_self, fun q => absurd q (cod_ge _ _).ne⟩
  | val b r hb hr r0 h =>
    cases h' with
    | pw b' hb' =>
      simp only at e; subst e
      exact ⟨fun l => absurd l (not_lt.2 le_self_add), fun q => absurd q (lt_add_of_pos_right _ (pos_iff_ne_zero.2 r0)).ne'⟩
    | val b' r' hb' hr' r0' h' =>
      simp only at e; subst e
      exact ⟨fun l => rem_lt (K.gd D) hr.1 hr'.1 ((add_lt_add_iff_left _).1 l), fun q => by rw [add_left_cancel q]⟩
    | cod b' d hb' hd top =>
      simp only at e; subst e
      exact ⟨fun _ => (rΛ hr.1).trans_le le_self_add, fun q => absurd q ((val_nx h).trans_le le_self_add).ne⟩
  | cod b d hb hd top =>
    cases h' with
    | pw b' hb' => simp only at e; subst e; exact ⟨fun l => absurd l (cod_ge _ _).not_gt, fun q => absurd q (cod_ge _ _).ne'⟩
    | val b' r' hb' hr' r0' h' =>
      simp only at e; subst e
      have := (val_nx h').trans_le (le_self_add (a := ω ^ b * 2) (b := d))
      exact ⟨fun l => absurd l this.not_gt, fun q => absurd q this.ne'⟩
    | cod b' d' hb' hd' top' =>
      simp only at e; subst e
      exact ⟨fun l => (add_lt_add_iff_left Λ).2 ((add_lt_add_iff_left _).1 l), fun q => by rw [add_left_cancel q]⟩

theorem Kp.blk_le {x x' : O} {y y' : Pl} (h : Kp κ B₀ B Q N x y) (h' : Kp κ B₀ B Q N x' y') (l : x ≤ x') : y.1 ≤ y'.1 :=
  (blk_cmp (h.blk D).2.1 (h.blk D).2.2 (h'.blk D).2.1 (h'.blk D).2.2).2 l

theorem Kp.uniq {x : O} {y y' : Pl} (h : Kp κ B₀ B Q N x y) (h' : Kp κ B₀ B Q N x y') : y = y' :=
  (h.cmp D K hΛ h' (le_antisymm (h.blk_le D K hΛ h' le_rfl) (h'.blk_le D K hΛ h le_rfl))).2 rfl

theorem Kp.mono {x x' : O} {y y' : Pl} (h : Kp κ B₀ B Q N x y) (h' : Kp κ B₀ B Q N x' y') (l : x ≤ x') {β : O → O}
    (mo : y.1 < y'.1 → β y.1 < β y'.1) (l1 : b₀ < β y.1) (l2 : b₀ < β y'.1) : vl (im β y) ≤ vl (im β y') := by
  rcases l.eq_or_lt with rfl | l
  · rw [h.uniq D K hΛ h']
  rcases (h.blk_le D K hΛ h' l.le).lt_or_eq with e | e
  · exact (lt_blk (y := im β y) (y' := im β y') (h.ok D K l1) (D.eb.trans_lt l1) (mo e)).le
  · have := (h.cmp D K hΛ h' e).1 l
    have o := h.ok D K l1
    show vl (β y.1, y.2) ≤ vl (β y'.1, y'.2)
    rw [e] at o ⊢
    exact (vl_lt (fun x q => lab_of (h'.pok D K hΛ _ q) x rfl) o (h'.ok D K l2) this).le
end places

/-- Each point has a point with a place that is reached with it. -/
theorem red (h : ResP (Gr Label.Pow fun x y => y + lN x) R) (D : Dt ζ b₀ B₀ B Q N) {A : Set O} {x : O} (hx : Jt A b₀ B₀ B Q N x)
    (zx : ω ^ ζ ≤ x) : ∃ z w, Kp κ B₀ B Q N z w ∧ x ≤ z ∧ (∀ a : O, ω ^ a ≤ x → R (ω ^ a) x → R (ω ^ a) z) ∧
      ∀ β β' : O → O, Gd ζ b₀ B₀ B Q β' κ → β' w.1 ≤ β w.1 → F ζ β' κ x ≤ vl (im β w) := by
  classical
  have ε1 : (1 : O) ≤ ε₀ := Order.one_le_iff_pos.2 (epsilon_pos 0)
  have zb : ∀ b ∈ B, 1 ≤ b := fun b hb => ((ε1.trans D.eb).trans D.bz.le).trans (D.zB b hb)
  cases hx with
  | low x a hx => exact absurd zx (not_le.2 (hx.trans (pow_lt D.bz)))
  | val b r hb hr hx =>
    by_cases r0 : r = 0
    · subst r0
      refine ⟨_, _, .pw b hb, (add_zero _).le, fun a _ k => by rwa [add_zero] at k, fun β β' g l => ?_⟩
      rw [F_val (D.zB b hb) hx, (rem_zero D g hr.1).1 rfl, add_zero]; exact pow_mono l
    · refine ⟨_, _, .val b r hb hr r0 hx, le_rfl, fun a _ k => k, fun β β' g l => ?_⟩
      rw [F_val (D.zB b hb) hx]; exact add_le_add_left (pow_mono l) _
  | cod b r hb hr hx =>
    have hB := D.BB hb
    by_cases m0 : mu r = 0
    swap
    · have sB := D.su b hb
      refine ⟨_, _, .pw _ sB, (cod_nx hx).le, fun a l k => ?_, fun β β' g l => ?_⟩
      · have ab : a ≤ b := (blk_cmp le_rfl (pow_lt (lt_add_one a)) (cod_ge _ _).le (cod_nx hx)).2 l
        have k1 := h.mid k (γ := ω ^ b * 2 + mu r) ((pow_mono ab).trans (cod_ge _ _).le) ((add_le_add_iff_left _).2 (mu_le r))
        exact trans h k1 ((pos_end h (zb b hB) (pos_iff_ne_zero.2 m0) ((mu_le r).trans_lt hx)).2 (mu_mod r))
      · rw [F_cod (D.zB b hB) hx]
        exact (cod_nx (rem_bd' D g hr.1 hb hx)).le.trans (pow_mono (by rw [← g.bn b hb]; exact l))
    · have rε : r < ε₀ := by rw [← mu_add r, m0, zero_add]; exact rest_lt r
      have rr : r % ε₀ = r := mod_eq_of_lt rε
      have εb := eps_next D hB
      have rz : r < ω ^ ζ := rε.trans ((eps_le_pow D.eb).trans_lt (pow_lt D.bz))
      -- the position, at least `1`
      obtain ⟨n, nN, rn, kn⟩ : ∃ n ∈ N, r ≤ n ∧ ∀ a : O, R (ω ^ a) (ω ^ b * 2 + r) → R (ω ^ a) (ω ^ b * 2 + n) := by
        by_cases r0 : r = 0
        · subst r0; exact ⟨1, D.n1, zero_le, fun a k => trans h k (by rw [add_zero]; exact st_next h (zb b hB))⟩
        · exact ⟨r, by have := hr.2; rw [rr] at this; exact this.resolve_left r0, le_rfl, fun a k => k⟩
      have fU : (Up N n).Finite := D.fN.subset fun e he => he.1
      obtain ⟨d, hd, hmax⟩ := Set.exists_max_image (Up N n) id fU ⟨n, nN, .inl le_rfl⟩
      have nd : n ≤ d := hmax n ⟨nN, .inl le_rfl⟩
      have src : ∃ m ∈ N, m ≤ n ∧ All 0 m d := by
        rcases hd.2 with q | q
        · exact ⟨n, nN, le_rfl, by rw [le_antisymm nd q]; exact refl Free.all_res _⟩
        · exact q
      obtain ⟨m, m1, m2, m3⟩ := src
      have top : ∀ e ∈ Up N d, e ≤ d := fun e he => by
        rcases he.2 with q | ⟨m', q1, q2, q3⟩
        · exact q
        · refine hmax e ⟨he.1, ?_⟩
          rcases le_total m' n with q | q
          · exact .inr ⟨m', q1, q, q3⟩
          · exact .inr ⟨m, m1, m2, Pins.all_trans (Pins.all_mid m3 (m2.trans q) q2) q3⟩
      refine ⟨_, _, .cod b d hb hd.1 top, (add_le_add_iff_left _).2 (rn.trans nd), fun a l k => ?_, fun β β' g l => ?_⟩
      · have ab : a ≤ b := (blk_cmp le_rfl (pow_lt (lt_add_one a)) (cod_ge _ _).le (cod_nx hx)).2 l
        have k1 := h.mid (kn a k) (γ := ω ^ b * 2 + m) ((pow_mono ab).trans (cod_ge _ _).le) ((add_le_add_iff_left _).2 m2)
        exact trans h k1 ((pos_iff h (zb b hB) (D.nn m m1).1 ((D.nn m m1).2.trans εb) ((D.nn d hd.1).2.trans εb)).2 m3)
      · rw [F_cod (D.zB b hB) hx, rem_low g hr.1 rz]
        exact add_le_add (mul_le_mul_left (pow_mono l) 2) (rn.trans nd)

/-! ### Ways for finite sets -/

set_option maxHeartbeats 1000000 in
/-- **Each finite set over a power has a cost.** -/
theorem code (h : ResP (Gr Label.Pow fun x y => y + lN x) R) (D : Dt ζ b₀ B₀ B Q N) (K : Kd ζ b₀ Q κ) (hΛ : ω ^ (b₀ + 1) ≤ Λ) :
    ∀ γ y, Kp κ B₀ B Q N γ y → ∀ m : ℕ, ∀ c ∈ B, ω ^ c ≤ γ → (∃ s : Finset O, (∀ b ∈ B, c ≤ b → b ∈ s) ∧ s.card ≤ m) → ∃ t, Wf Λ t ∧ (∀ k, b₀ < k → Lab t k) ∧
      Ev R c y t ∧ ((γ = ω ^ c ∨ ∃ x ∈ B, c < x ∧ R (ω ^ x) γ) → NP t) ∧ ∀ c' y', b₀ < c' → Ev R c' y' t → ∃ β : O → O, β c = c' ∧ y' = im β y ∧
        (∀ a ∈ B, ∀ b ∈ B, c ≤ a → a < b → ω ^ b ≤ γ → β a < β b) ∧
        ∀ a ∈ B, c < a → ∀ x w, Kp κ B₀ B Q N x w → x ≤ γ → ω ^ a ≤ x → R (ω ^ a) x → R (ω ^ β a) (vl (im β w)) := by
  classical
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ihγ =>
  intro y hy m
  induction m with
  | zero =>
    rintro c hc _ ⟨s, s1, s2⟩
    exact absurd s2 (not_le.2 (Finset.card_pos.2 ⟨c, s1 c hc le_rfl⟩))
  | succ m ihm =>
  rintro c hc cγ ⟨s, s1, s2⟩
  have pl : ∀ {a b : O}, ω ^ a ≤ ω ^ b ↔ a ≤ b := fun {a b} => opow_le_opow_iff_right one_lt_omega0
  have ptl : ∀ {a b : O}, ω ^ a < ω ^ b ↔ a < b := fun {a b} => opow_lt_opow_iff_right one_lt_omega0
  have big : ∀ c, ∃ s : Finset O, (∀ b ∈ B, c ≤ b → b ∈ s) ∧ s.card ≤ D.fB.toFinset.card := fun c => ⟨D.fB.toFinset, fun b hb _ => D.fB.mem_toFinset.2 hb, le_rfl⟩
  have fK := Kp.fin (κ := κ) D
  rcases cγ.eq_or_lt with e0 | cγ'
  · -- nothing
    subst e0
    obtain rfl := hy.uniq D K hΛ (.pw c hc)
    refine ⟨.o, trivial, fun _ _ => trivial, rfl, fun _ => trivial, ?_⟩
    rintro c' y' _ rfl
    exact ⟨fun _ => c', rfl, rfl, fun a _ b _ q1 q2 q3 => absurd (q1.trans_lt q2) (not_lt.2 (pl.1 q3)),
      fun a _ q x w _ q1 q2 _ => absurd (pl.1 (q2.trans q1)) (not_le.2 q)⟩
  by_cases src : ∃ x ∈ B, c < x ∧ R (ω ^ x) γ
  · -- over a later power
    obtain ⟨x, ⟨xB, cx, kx⟩, xmin⟩ := (wellFounded_lt (α := O)).has_min {x | x ∈ B ∧ c < x ∧ R (ω ^ x) γ} src
    have xγ := le h kx
    obtain ⟨γ₀, ⟨⟨y₀, hy₀⟩, g2⟩, g3⟩ := Set.exists_max_image {p | (∃ w, Kp κ B₀ B Q N p w) ∧ p < ω ^ x} id (fK.subset fun p hp => hp.1)
      ⟨ω ^ c, ⟨_, .pw c hc⟩, ptl.2 cx⟩
    have vlow : ∀ a ∈ B, a < x → ω ^ a ≤ γ₀ := fun a ha q => g3 _ ⟨⟨_, .pw a ha⟩, ptl.2 q⟩
    obtain ⟨t1, w1, l1, e1, -, d1⟩ := ihγ γ₀ (g2.trans_le xγ) y₀ hy₀ _ c hc (vlow c hc cx) (big c)
    obtain ⟨t2, w2, l2, e2, -, d2⟩ := ihm x xB xγ ⟨s.erase c, fun b hb q => Finset.mem_erase.2 ⟨(cx.trans_le q).ne', s1 b hb (cx.le.trans q)⟩, by
      rw [Finset.card_erase_of_mem (s1 c hc le_rfl)]; omega⟩
    have y0x : y₀.1 < x := ptl.1 ((hy₀.blk D).2.1.trans_lt g2)
    have xy : x ≤ y.1 := (Kp.pw (κ := κ) (B₀ := B₀) (Q := Q) (N := N) x xB).blk_le D K hΛ hy xγ
    refine ⟨.ext t1 t2, ⟨w1, w2⟩, fun k hk => ⟨l1 k hk, l2 k hk⟩, ⟨y₀, x, e1, y0x, e2, h.mid kx ((pow_mono xy).trans (vl_ge y)) (hy.vle D K)⟩, fun _ => trivial, ?_⟩
    rintro c' y' hc' ⟨y1', b', f1, f2, f3, f4⟩
    obtain ⟨β1, a1, a2, a3, a4⟩ := d1 c' y1' hc' f1
    have cb' : c' < b' := f1.le.trans_lt f2
    obtain ⟨β2, b1, b2, b3, b4⟩ := d2 b' y' (hc'.trans cb') f3
    let β : O → O := fun a => if a < x then β1 a else β2 a
    have β1' : ∀ a, a < x → β a = β1 a := fun a ha => if_pos ha
    have β2' : ∀ a, x ≤ a → β a = β2 a := fun a ha => if_neg (not_lt.2 ha)
    have i1 : ∀ w : Pl, w.1 < x → im β w = im β1 w := fun w q => by rw [im, im, β1' _ q]
    have i2 : ∀ w : Pl, x ≤ w.1 → im β w = im β2 w := fun w q => by rw [im, im, β2' _ q]
    have β1le : ∀ a ∈ B, c ≤ a → a < x → β1 a < b' := fun a ha q q' => by
      have q0 := (Kp.pw (κ := κ) (B₀ := B₀) (Q := Q) (N := N) a ha).blk_le D K hΛ hy₀ (vlow a ha q')
      have : β1 y₀.1 < b' := by have := f2; rw [a2] at this; exact this
      rcases q0.lt_or_eq with q1 | q1
      · exact (a3 a ha _ (hy₀.blk D).1 q q1 (hy₀.blk D).2.1).trans this
      · simp only at q1; rw [q1]; exact this
    have β2le : ∀ b ∈ B, x ≤ b → ω ^ b ≤ γ → b' ≤ β2 b := fun b hb q q' => by
      rcases q.eq_or_lt with rfl | q
      · exact b1.ge
      · exact b1 ▸ (b3 x xB b hb le_rfl q q').le
    refine ⟨β, by rw [β1' c cx, a1], by rw [i2 y xy]; exact b2, fun a ha b hb q1 q2 q3 => ?_, fun a ha q1 p w hp q2 q3 k => ?_⟩
    · rcases lt_or_ge b x with q | q
      · rw [β1' a (q2.trans q), β1' b q]; exact a3 a ha b hb q1 q2 (vlow b hb q)
      · rcases lt_or_ge a x with q' | q'
        · rw [β1' a q', β2' b q]; exact (β1le a ha q1 q').trans_le (β2le b hb q q3)
        · rw [β2' a q', β2' b q]; exact b3 a ha b hb q' q2 q3
    · rcases lt_or_ge a x with q | q
      · have pl' : p < ω ^ x := by
          by_contra q'
          exact xmin a ⟨ha, q1, trans h (h.mid k (pl.2 q.le) (not_lt.1 q')) kx⟩ q
        rw [β1' a q, i1 w (ptl.1 ((hp.blk D).2.1.trans_lt pl'))]
        exact a4 a ha q1 p w hp (g3 p ⟨⟨w, hp⟩, pl'⟩) q3 k
      · have xw : x ≤ w.1 := (Kp.pw (κ := κ) (B₀ := B₀) (Q := Q) (N := N) x xB).blk_le D K hΛ hp ((pl.2 q).trans q3)
        rw [β2' a q, i2 w xw]
        rcases q.eq_or_lt with rfl | q
        · rw [b1]
          have lb := β2le _ (hp.blk D).1 xw ((hp.blk D).2.1.trans q2)
          have ly := β2le _ (hy.blk D).1 xy (hy.blk D).2.1
          have b0' := hc'.trans cb'
          refine h.mid f4 ((pow_mono lb).trans (vl_ge (im β2 w))) ?_
          rw [b2]
          exact hp.mono D K hΛ hy q2 (fun q => b3 _ (hp.blk D).1 _ (hy.blk D).1 xw q (hy.blk D).2.1) (b0'.trans_le lb) (b0'.trans_le ly)
        · exact b4 a ha q p w hp q2 q3 k
  · -- one position more
    push Not at src
    have aB := (hy.blk D).1
    have aγ := (hy.blk D).2.1
    have ca : c ≤ y.1 := (Kp.pw (κ := κ) (B₀ := B₀) (Q := Q) (N := N) c hc).blk_le D K hΛ hy cγ
    have np : γ ≠ ω ^ y.1 := fun e => by
      rcases ca.eq_or_lt with q | q
      · rw [q, ← e] at cγ'; exact lt_irrefl _ cγ'
      · exact src _ aB q (by rw [← e]; exact refl h _)
    obtain ⟨π, hπ⟩ : ∃ π, y.2 = some π := by
      cases hy with
      | pw b hb => exact absurd rfl np
      | val b r hb hr r0 h => exact ⟨_, rfl⟩
      | cod b d hb hd top => exact ⟨_, rfl⟩
    obtain ⟨γ₁, ⟨⟨y₁, hy₁⟩, g2, g3⟩, g4⟩ := Set.exists_max_image {p | (∃ w, Kp κ B₀ B Q N p w) ∧ p < γ ∧ (p = ω ^ c ∨ ∃ b ∈ B, c < b ∧ R (ω ^ b) p)} id
      (fK.subset fun p hp => hp.1) ⟨ω ^ c, ⟨_, .pw c hc⟩, cγ', .inl rfl⟩
    have aγ₁ : ω ^ y.1 ≤ γ₁ := g4 _ ⟨⟨_, .pw _ aB⟩, lt_of_le_of_ne aγ np.symm, by
      rcases ca.eq_or_lt with q | q
      · exact .inl (by rw [q])
      · exact .inr ⟨_, aB, q, refl h _⟩⟩
    have eb : y₁.1 = y.1 := le_antisymm (hy₁.blk_le D K hΛ hy g2.le) ((Kp.pw (κ := κ) (B₀ := B₀) (Q := Q) (N := N) _ aB).blk_le D K hΛ hy₁ aγ₁)
    obtain ⟨t1, w1, l1, e1, n1, d1⟩ := ihγ γ₁ g2 y₁ hy₁ _ c hc ((pl.2 ca).trans aγ₁) (big c)
    have hx := (hy₁.cmp D K hΛ hy eb).1 g2
    rw [hπ, e1.eq] at hx
    have hp := hy.pok D K hΛ π hπ
    have ye : y = (y.1, some π) := by rw [← hπ]
    have labπ : ∀ k, b₀ < k → ∀ x, π = .lb x → x < ω ^ k := fun k hk x e => by
      have := hy.ok D K hk; rw [hπ, e] at this; exact this.2
    refine ⟨.pos t1 π, ⟨w1, n1 g3, hx, hp⟩, fun k hk => ⟨l1 k hk, labπ k hk⟩, ⟨y₁, e1, by rw [eb]; exact ye, ?_⟩, ?_, ?_⟩
    · exact hy.ok D K (D.bz.trans_le (D.zB _ aB))
    · rintro (q | ⟨b, hb, cb, k⟩)
      · exact absurd q cγ'.ne'
      · exact absurd k (src b hb cb)
    rintro c' y' hc' ⟨y1', f1, rfl, -⟩
    obtain ⟨β, a1, a2, a3, a4⟩ := d1 c' y1' hc' f1
    refine ⟨β, a1, by rw [a2, im, im, eb, hπ], fun a ha b hb q1 q2 q3 => a3 a ha b hb q1 q2 ((pl.2 ?_).trans aγ₁), fun a ha q1 p w hp q2 q3 k => ?_⟩
    · exact (Kp.pw (κ := κ) (B₀ := B₀) (Q := Q) (N := N) b hb).blk_le D K hΛ hy q3
    · have l : p < γ := lt_of_le_of_ne q2 fun e => src a ha q1 (e ▸ k)
      exact a4 a ha q1 p w hp (g4 p ⟨⟨w, hp⟩, l, .inr ⟨a, ha, q1, k⟩⟩) q3 k

/-! ### Powers with all costs -/

/-- If cofinally many powers below `ω ^ c` reach `ω ^ c`, it reaches everything. -/
theorem full_of_cofinal (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {c : O} (hc : ε₀ < c)
    (H : ∀ p < c, ∃ c', p < c' ∧ c' < c ∧ R (ω ^ c') (ω ^ c)) : ∀ y, ω ^ c ≤ y → R (ω ^ c) y := by
  classical
  by_contra q
  push Not at q
  obtain ⟨u, ⟨u2, u3⟩, umin⟩ := (wellFounded_lt (α := O)).has_min {u | ω ^ c ≤ u ∧ ¬ R (ω ^ c) u} q
  have first : ∀ x, ω ^ c ≤ x → x < u → R (ω ^ c) x := fun x a1 a2 => by by_contra k; exact umin x ⟨a1, k⟩ a2
  have lim : ∀ a < c, a + 1 < c := fun a ha => by obtain ⟨c', a1, a2, -⟩ := H a ha; exact (Order.add_one_le_of_lt a1).trans_lt a2
  refine u3 (reach_of_cover h hc lim (lt_of_le_of_ne u2 fun e => u3 (e ▸ refl h _)) first ?_)
  intro γ cγ γu b₀ B₀ B Q N A D fA cB B₀γ _ Jγ
  obtain ⟨κ, K⟩ := mk_kd D
  have : ∀ q, ∃ c', q < c → q < c' ∧ c' < c ∧ R (ω ^ c') (ω ^ c) := fun q => by
    by_cases hq : q < c
    · obtain ⟨c', hc⟩ := H q hq; exact ⟨c', fun _ => hc⟩
    · exact ⟨0, fun q' => absurd q' hq⟩
  choose nx hn using this
  let σ : ℕ → O := fun i => nx^[i + 1] b₀
  have bs : ∀ i, σ (i + 1) = nx (σ i) := fun i => Function.iterate_succ_apply' nx (i + 1) b₀
  have key : ∀ i, b₀ < σ i ∧ σ i < c ∧ R (ω ^ σ i) (ω ^ c) := fun i => by
    induction i with
    | zero => exact hn b₀ D.bz
    | succ i ih => rw [bs]; have := hn _ ih.2.1; exact ⟨ih.1.trans this.1, this.2⟩
  have mm : StrictMono σ := strictMono_nat_of_lt_succ fun i => by rw [bs]; exact (hn _ (key i).2.1).1
  let j : O → ℕ := fun m => (D.fB.toFinset.filter (· < m)).card
  have jm : ∀ m ∈ B, ∀ m', m < m' → j m < j m' := fun m hm m' l => Finset.card_lt_card (by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans l⟩
    · have : m ∈ D.fB.toFinset.filter (· < m') := by simp [hm, l]
      rw [← e] at this; simp at this)
  obtain ⟨β', g, g1, g2, -⟩ := mk_gd D K lim (fun b => σ (j b)) (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun a ha b _ l _ => mm (jm a ha b l)) (fun b _ _ => (key _).1) (fun b _ _ => (key _).2.1)
  refine ⟨β', κ, g, g1, fun a ha ns y hy l1 l2 k => ?_⟩
  rw [g2 a ha ns]
  refine h.mid (key (j a)).2.2 ?_ (F_below D g g1 hy).le
  have r0 : Rs Q N 0 := ⟨by simp [mu]; exact D.q0, .inl (by simp)⟩
  have p0 : (0 : O) < ω ^ a := opow_pos _ omega0_pos
  have := F_lt D g (.val a 0 ha r0.1 p0) hy.pnt (by rwa [add_zero])
  rw [F_val (D.zB a ha) p0, g2 a ha ns] at this
  exact le_self_add.trans this.le

inductive Real (Λ : O) : O → Nm → Prop
  | mk {c t} (f : Nm → O → O) (h : ∀ s, Wf Λ s → Lab s c → V Λ s < V Λ t → ∀ p < c, p < f s p ∧ f s p < c ∧ Lab s (f s p))
      (r : ∀ s, Wf Λ s → Lab s c → V Λ s < V Λ t → ∀ p < c, Real Λ (f s p) s) : Real Λ c t

theorem Real.inv {c t} (h : Real Λ c t) {s : Nm} (h1 : Wf Λ s) (h2 : Lab s c) (h3 : V Λ s < V Λ t) {p} (hp : p < c) :
    ∃ c', p < c' ∧ c' < c ∧ Lab s c' ∧ Real Λ c' s := by
  cases h with
  | mk f h r =>
    have := h s h1 h2 h3 p hp
    exact ⟨_, this.1, this.2.1, this.2.2, r s h1 h2 h3 p hp⟩

theorem Real.intro {c t} (h : ∀ s, Wf Λ s → Lab s c → V Λ s < V Λ t → ∀ p < c, ∃ c', p < c' ∧ c' < c ∧ Lab s c' ∧ Real Λ c' s) : Real Λ c t := by
  have : ∀ s p, ∃ c', Wf Λ s → Lab s c → V Λ s < V Λ t → p < c → p < c' ∧ c' < c ∧ Lab s c' ∧ Real Λ c' s := fun s p => by
    by_cases q : Wf Λ s ∧ Lab s c ∧ V Λ s < V Λ t ∧ p < c
    · obtain ⟨c', hc⟩ := h s q.1 q.2.1 q.2.2.1 p q.2.2.2
      exact ⟨c', fun _ _ _ _ => hc⟩
    · exact ⟨0, fun a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ q⟩
  choose f hf using this
  exact .mk f (fun s a1 a2 a3 p a4 => ⟨(hf s p a1 a2 a3 a4).1, (hf s p a1 a2 a3 a4).2.1, (hf s p a1 a2 a3 a4).2.2.1⟩)
    fun s a1 a2 a3 p a4 => (hf s p a1 a2 a3 a4).2.2.2

/-- **The step**: the first loss of `ω ^ c` lies at a way that is not found below `ω ^ c`. -/
theorem step (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {c u : O} (hc : ε₀ < c) (cΛ : ω ^ c ≤ Λ) (lim : ∀ a < c, a + 1 < c)
    (cu : ω ^ c < u) (nu : ¬ R (ω ^ c) u) (first : ∀ x, ω ^ c ≤ x → x < u → R (ω ^ c) x)
    (H : ∀ t y, Wf Λ t → Lab t c → Ev R c y t → vl y < u → ∀ p < c, ∃ c' y', p < c' ∧ c' < c ∧ Ev R c' y' t ∧ R (ω ^ c') (vl y') ∧ vl y' < ω ^ c) : False := by
  classical
  refine nu (reach_of_cover h hc lim cu first ?_)
  intro γ cγ γu b₀ B₀ B Q N A D fA cB B₀γ Bs Jγ
  obtain ⟨κ, K⟩ := mk_kd D
  have pl : ∀ {a b : O}, ω ^ a ≤ ω ^ b ↔ a ≤ b := fun {a b} => opow_le_opow_iff_right one_lt_omega0
  have cB' := D.BB cB
  have hΛ : ω ^ (b₀ + 1) ≤ Λ := (pow_mono (Order.add_one_le_of_lt D.bz)).trans cΛ
  obtain ⟨γ', ⟨⟨y₁, hy₁⟩, kγ⟩, hmax⟩ := Set.exists_max_image {z | (∃ w, Kp κ B₀ B Q N z w) ∧ R (ω ^ c) z} id ((Kp.fin (κ := κ) D).subset fun z hz => hz.1)
    ⟨ω ^ c, ⟨_, .pw c cB'⟩, refl h _⟩
  have cγ' := le h kγ
  have nsγ : ∀ b ∈ B, (¬ ∃ a, a ∈ B₀ ∧ b = a + 1) → ω ^ b ≤ γ' := fun b hb ns => by
    have l := B₀γ b ((Bs b hb).resolve_right ns)
    exact hmax _ ⟨⟨_, .pw b hb⟩, first _ (pl.2 (D.zB b hb)) (l.trans_lt γu)⟩
  obtain ⟨t, w, l, e, -, dec⟩ := code h D K hΛ γ' y₁ hy₁ _ c cB' cγ' ⟨D.fB.toFinset, fun b hb _ => D.fB.mem_toFinset.2 hb, le_rfl⟩
  have k1 : R (ω ^ c) (vl y₁) := h.mid kγ e.ge (hy₁.vle D K)
  have yu : vl y₁ < u := by
    by_contra q; exact nu (h.mid k1 cu.le (not_lt.1 q))
  obtain ⟨c', y', a1, a2, a3, a4, a5⟩ := H t y₁ w (l c D.bz) e yu b₀ D.bz
  obtain ⟨β, d1, rfl, d3, d4⟩ := dec c' y' a1 a3
  have cb : ∀ b ∈ B, c ≤ b := D.zB
  have lo : ∀ b ∈ B, ω ^ b ≤ γ' → b₀ < β b := fun b hb q => by
    rcases (cb b hb).eq_or_lt with rfl | q'
    · rwa [d1]
    · exact (d1.symm ▸ a1).trans (d3 c cB' b hb le_rfl q' q)
  have yB := (hy₁.blk D).1
  have yγ := (hy₁.blk D).2.1
  have hy1 : β y₁.1 < c := (opow_lt_opow_iff_right one_lt_omega0).1 ((vl_ge (im β y₁)).trans_lt a5)
  obtain ⟨β', g, g1, g2, g3⟩ := mk_gd D K lim β (fun b => ω ^ b ≤ γ') (fun a _ b _ q q' => (pow_mono q.le).trans q') nsγ
    (fun a ha b hb q q' => d3 a ha b hb (cb a ha) q q') lo (fun b hb q => by
      rcases ((Kp.pw (κ := κ) (B₀ := B₀) (Q := Q) (N := N) b hb).blk_le D K hΛ hy₁ q).lt_or_eq with q' | q'
      · exact (d3 b hb _ yB (cb b hb) q' yγ).trans hy1
      · simp only at q'; rw [q']; exact hy1)
  refine ⟨β', κ, g, g1, fun a ha ns y hy l1 l2 k => ?_⟩
  have ca := cb a ha
  have cy : ω ^ c ≤ y := (pl.2 ca).trans l1.le
  obtain ⟨z, w', hz, z1, z2, z3⟩ := red (κ := κ) h D hy cy
  have zγ : z ≤ γ' := hmax z ⟨⟨w', hz⟩, z2 c cy (first y cy (l2.trans_lt γu))⟩
  have wB := (hz.blk D).1
  have wγ := (hz.blk D).2.1.trans zγ
  have F1 := z3 β β' g (g3 _ wB wγ)
  have F0 : ω ^ β a ≤ F c β' κ y := by
    have r0 : Rs Q N 0 := ⟨by simp [mu]; exact D.q0, .inl (by simp)⟩
    have p0 : (0 : O) < ω ^ a := opow_pos _ omega0_pos
    have := F_lt D g (.val a 0 ha r0.1 p0) hy.pnt (by rwa [add_zero])
    rw [F_val (D.zB a ha) p0, g2 a ha ns] at this
    exact le_self_add.trans this.le
  rw [g2 a ha ns]
  rcases ca.eq_or_lt with rfl | ca
  · rw [d1] at F0 ⊢
    exact h.mid a4 F0 (F1.trans (hz.mono D K hΛ hy₁ zγ (fun q => d3 _ wB _ yB (cb _ wB) q yγ) (lo _ wB wγ) (lo _ yB yγ)))
  · exact h.mid (d4 a ha ca z w' hz zγ (l1.le.trans z1) (z2 a l1.le k)) F0 F1

/-- From `Real` to a way below `ω ^ c`, if smaller ways are settled. -/
theorem alt (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {c : O} (hc : ε₀ < c) {t s : Nm} (ht : Real Λ c t) (hw : Wf Λ s) (hl : Lab s c)
    (l : V Λ s < V Λ t) (IH : ∀ c' < c, ε₀ < c' → Lab s c' → Real Λ c' s → ∃ y, Ev R c' y s ∧ R (ω ^ c') (vl y)) {p : O} (hp : p < c) :
    (∃ c' y', p < c' ∧ c' < c ∧ Ev R c' y' s ∧ R (ω ^ c') (vl y') ∧ vl y' < ω ^ c) ∨ ∀ y, ω ^ c ≤ y → R (ω ^ c) y := by
  by_contra q
  push Not at q
  obtain ⟨q1, y, q3, q4⟩ := q
  refine q4 (full_of_cofinal h hc (fun p' hp' => ?_) y q3)
  obtain ⟨c', a1, a2, a3, a4⟩ := ht.inv hw hl l (max_lt (max_lt hp hp') hc)
  obtain ⟨y', b1, b2⟩ := IH c' a2 ((le_max_right _ _).trans_lt a1) a3 a4
  have a1' := (le_max_left _ _).trans_lt a1
  exact ⟨c', (le_max_right _ _).trans_lt a1', a2, h.mid b2 (pow_mono a2.le) (q1 c' y' ((le_max_left _ _).trans_lt a1') a2 b1 b2)⟩

theorem Real.lim {c t} (hr : Real Λ c t) (t0 : V Λ t ≠ 0) : ∀ p < c, p + 1 < c := fun p hp => by
  obtain ⟨c', a1, a2, -⟩ := hr.inv (s := .o) trivial trivial (pos_iff_ne_zero.2 t0) hp
  exact (Order.add_one_le_of_lt a1).trans_lt a2

/-- **A limit of powers that have all smaller costs has the cost.** -/
theorem real_reach (h : ResP (Gr Label.Pow fun x y => y + lN x) R) : ∀ ν : O, ∀ t : Nm, V Λ t = ν → ∀ c, ε₀ < c → ω ^ c ≤ Λ → Wf Λ t → Lab t c →
    Real Λ c t → ∃ y, Ev R c y t ∧ R (ω ^ c) (vl y) := by
  classical
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  rintro t rfl c hc cΛ hw hl hr
  by_cases t0 : V Λ t = 0
  · cases t with
    | o => exact ⟨_, rfl, refl h _⟩
    | pos t π => exact absurd t0 (zero_le.trans_lt (lt_step _ _)).ne'
    | ext t r => exact absurd t0 (zero_le.trans_lt (lt_step _ _)).ne'
  obtain ⟨y₀, hy₀⟩ := exists_ev h t c hw hl
  obtain ⟨_, ⟨y, hy, rfl⟩, ymin⟩ := (wellFounded_lt (α := O)).has_min {v | ∃ y, Ev R c y t ∧ vl y = v} ⟨_, y₀, hy₀, rfl⟩
  refine ⟨y, hy, ?_⟩
  by_contra ny
  obtain ⟨u, ⟨u2, u3⟩, umin⟩ := (wellFounded_lt (α := O)).has_min {u | ω ^ c ≤ u ∧ ¬ R (ω ^ c) u} ⟨vl y, hy.ge, ny⟩
  have uy : u ≤ vl y := not_lt.1 (umin _ ⟨hy.ge, ny⟩)
  have cu : ω ^ c < u := lt_of_le_of_ne u2 fun e => u3 (e ▸ refl h _)
  refine step h hc cΛ (hr.lim t0) cu u3 (fun x a1 a2 => by by_contra k; exact umin x ⟨a1, k⟩ a2) fun t' y1 w' l' e' y1u p hp => ?_
  have small : V Λ t' < V Λ t := by
    by_contra q
    obtain ⟨y2, a1, a2, -⟩ := (mn h _ t le_rfl hw).1 t' w' c y1 hc hl e' (not_lt.1 q)
    exact ymin _ ⟨y2, a1, rfl⟩ (a2.trans_lt (y1u.trans_le uy))
  exact (alt h hc hr w' l' small (fun c' hc' c0' hl' hr' => ih _ small t' rfl c' c0' ((pow_mono hc'.le).trans cΛ) w' hl' hr') hp).resolve_right fun q => u3 (q u u2)

/-- **A power that has all costs with labels below it reaches everything.** -/
theorem full_of_real (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {c : O} (hc : ε₀ < c) (cΛ : ω ^ c ≤ Λ)
    (H : ∀ t, Wf Λ t → Lab t c → Real Λ c t) : ∀ y, ω ^ c ≤ y → R (ω ^ c) y := by
  by_contra q
  push Not at q
  obtain ⟨u, ⟨u2, u3⟩, umin⟩ := (wellFounded_lt (α := O)).has_min {u | ω ^ c ≤ u ∧ ¬ R (ω ^ c) u} q
  have cu : ω ^ c < u := lt_of_le_of_ne u2 fun e => u3 (e ▸ refl h _)
  have up : ∀ t : Nm, V Λ t < V Λ (.ext t .o) := fun t => lt_step _ _
  refine step h hc cΛ ((H (.ext .o .o) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩).lim (zero_le.trans_lt (up .o)).ne') cu u3
    (fun x a1 a2 => by by_contra k; exact umin x ⟨a1, k⟩ a2) fun t' y1 w' l' _ _ p hp => ?_
  exact (alt h hc (H (.ext t' .o) ⟨w', trivial⟩ ⟨l', trivial⟩) w' l' (up t') (fun c' hc' c0' hl' hr' =>
    real_reach h _ t' rfl c' c0' ((pow_mono hc'.le).trans cΛ) w' hl' hr') hp).resolve_right fun q => u3 (q u u2)

end LogicUnity.CrossRepo.RoadFoothillBase.Rest

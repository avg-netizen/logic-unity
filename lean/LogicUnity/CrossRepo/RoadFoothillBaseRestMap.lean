import LogicUnity.CrossRepo.RoadFoothillBaseRest
import LogicUnity.CrossRepo.RoadFoothillBasePins

/-!
# Rule N: maps that move blocks and labels are exact, except at powers

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.
Rule N is `p (x, y) = y + lN x` (`RoadFoothillBaseRest`).

A label is `mu r + r % ε₀`, `mu r` a multiple of `ε₀`. `F β κ` moves blocks by `β`, the multiples of `ε₀` by `κ`, and keeps the rest `r % ε₀`;
below `ω ^ ζ` it is the identity. `Dt` are the finite sets of blocks, of multiples and of rests, `Gd` what is needed of the map.
* `F_lt`, `F_P`: the map keeps the order and the relation of rule N.
* `F_free`: it keeps `≤₁`, in both directions, from each point that is neither below `ω ^ ζ` nor a power, and from the powers next to a used block.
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

variable {R : O → O → Prop} {β κ : O → O} {r s b b' x y z : O}

/-! ### Labels -/

theorem and_ctx {a b c d : Prop} (h : a ↔ b) (k : a → (c ↔ d)) : a ∧ c ↔ b ∧ d :=
  ⟨fun q => ⟨h.1 q.1, (k q.1).1 q.2⟩, fun q => ⟨h.2 q.1, (k (h.2 q.1)).2 q.2⟩⟩

noncomputable def mu (r : O) : O := ε₀ * (r / ε₀)

noncomputable def rem (κ : O → O) (r : O) : O := κ (mu r) + r % ε₀

theorem mu_add (r : O) : mu r + r % ε₀ = r := div_add_mod r ε₀
theorem mu_mod (r : O) : mu r % ε₀ = 0 := by simp [mu]
theorem mu_le (r : O) : mu r ≤ r := mul_div_le r ε₀
theorem rest_lt (r : O) : r % ε₀ < ε₀ := mod_lt r eps_ne

theorem mu_of {m n : O} (hm : m % ε₀ = 0) (hn : n < ε₀) : mu (m + n) = m ∧ (m + n) % ε₀ = n := by
  obtain ⟨ν, rfl⟩ : ∃ ν, m = ε₀ * ν := dvd_iff_mod_eq_zero.2 hm
  rw [mu, RoadFoothillsPlaceMod.div_eq hn, RoadFoothillsPlaceMod.mod_eq hn]; exact ⟨rfl, rfl⟩

theorem mu_mono (h : r ≤ s) : mu r ≤ mu s := by
  by_contra q
  have q := not_le.1 q
  have : s / ε₀ < r / ε₀ := by
    by_contra q'; exact q.not_ge (mul_le_mul_right (not_lt.1 q') _)
  exact ((lt_mul_iff_div_lt eps_ne).2 this).not_ge ((mu_le r).trans h)

theorem mu_lt (h : r < s) : mu r < mu s ∨ (mu r = mu s ∧ r % ε₀ < s % ε₀) := by
  rcases (mu_mono h.le).lt_or_eq with q | q
  · exact .inl q
  · refine .inr ⟨q, ?_⟩
    rw [← mu_add r, ← mu_add s, q] at h
    exact (add_lt_add_iff_left _).1 h

theorem mu_eq : mu r = mu s ↔ r / ε₀ = s / ε₀ := mul_right_inj' eps_ne

theorem mult_pow (hb : ε₀ ≤ b) : (ω : O) ^ b % ε₀ = 0 := by
  obtain ⟨ν, hν, -⟩ := Move.eps_pow hb; rw [hν]; simp

theorem eps_le_pow (hb : ε₀ ≤ b) : (ε₀ : O) ≤ ω ^ b := by
  conv_lhs => rw [← omega0_opow_epsilon 0]
  exact pow_mono hb

/-- The finite sets. -/
structure Dt (ζ b₀ : O) (B₀ B Q N : Set O) : Prop where
  eb : ε₀ ≤ b₀
  bz : b₀ < ζ
  fB : B.Finite
  fQ : Q.Finite
  fN : N.Finite
  zB : ∀ b ∈ B, ζ ≤ b
  BB : B₀ ⊆ B
  su : ∀ b ∈ B₀, b + 1 ∈ B
  q0 : 0 ∈ Q
  qb : ω ^ b₀ ∈ Q
  qm : ∀ m ∈ Q, m % ε₀ = 0
  ql : ∀ m ∈ Q, ω ^ ζ ≤ m → log ω m ∈ B₀
  qz : ∀ m ∈ Q, m < ω ^ ζ → m ≤ ω ^ b₀
  n1 : 1 ∈ N
  nn : ∀ n ∈ N, 0 < n ∧ n < ε₀
  np : ∀ n ∈ N, ∀ g, Cvr (Up N n) g → n ≤ g n

/-- What a map does. -/
structure Gd (ζ b₀ : O) (B₀ B Q : Set O) (β κ : O → O) : Prop where
  bm : ∀ a ∈ B, ∀ b ∈ B, a < b → β a < β b
  bh : ∀ b ∈ B, b₀ < β b
  bn : ∀ b ∈ B₀, β (b + 1) = β b + 1
  km : ∀ m ∈ Q, ∀ m' ∈ Q, m < m' → κ m < κ m'
  kl : ∀ m ∈ Q, m < ω ^ ζ → κ m = m
  ke : ∀ m ∈ Q, κ m % ε₀ = 0
  ks : ∀ m ∈ Q, ∀ b ∈ B, m < ω ^ b → κ m < ω ^ β b

variable {ζ b₀ : O} {B₀ B Q N : Set O}

section labels
variable (D : Dt ζ b₀ B₀ B Q N) (g : Gd ζ b₀ B₀ B Q β κ)
include D g

omit D in
theorem rem_mod (hr : mu r ∈ Q) : mu (rem κ r) = κ (mu r) ∧ rem κ r % ε₀ = r % ε₀ := mu_of (g.ke _ hr) (rest_lt r)

omit D in
theorem rem_lt (hr : mu r ∈ Q) (hs : mu s ∈ Q) (h : r < s) : rem κ r < rem κ s := by
  rcases mu_lt h with q | ⟨q, q'⟩
  · have := g.km _ hr _ hs q
    by_contra c
    have := mu_mono (not_lt.1 c)
    rw [(rem_mod g hr).1, (rem_mod g hs).1] at this
    exact this.not_gt (g.km _ hr _ hs q)
  · rw [rem, rem, q]; exact (add_lt_add_iff_left _).2 q'

theorem rem_inj (hr : mu r ∈ Q) (hs : mu s ∈ Q) : r = s ↔ rem κ r = rem κ s := by
  refine ⟨fun e => by rw [e], fun e => ?_⟩
  rcases lt_trichotomy r s with q | q | q
  · exact absurd e (rem_lt g hr hs q).ne
  · exact q
  · exact absurd e (rem_lt g hs hr q).ne'

omit D in
theorem rem_low (hr : mu r ∈ Q) (h : r < ω ^ ζ) : rem κ r = r := by
  rw [rem, g.kl _ hr ((mu_le r).trans_lt h), mu_add]

omit g in
theorem pow_z : (ε₀ : O) < ω ^ ζ := (eps_le_pow D.eb).trans_lt (pow_lt D.bz)

theorem rem_high (hr : mu r ∈ Q) (h : ω ^ ζ ≤ r) : ω ^ b₀ ≤ rem κ r := by
  have h1 : ω ^ ζ ≤ mu r := by
    have := mu_mono h
    have e : mu (ω ^ ζ) = ω ^ ζ := by
      have := (mu_of (m := ω ^ ζ) (n := 0) (mult_pow (D.eb.trans D.bz.le)) (epsilon_pos 0)).1
      rwa [add_zero] at this
    rwa [e] at this
  have := g.km _ D.qb _ hr ((pow_lt D.bz).trans_le h1)
  rw [g.kl _ D.qb (pow_lt D.bz)] at this
  exact this.le.trans le_self_add

/-- Small labels stay, and only they become small. -/
theorem rem_small (hr : mu r ∈ Q) (hs : s < ω ^ b₀) : r = s ↔ rem κ r = s := by
  constructor
  · rintro rfl; exact rem_low g hr (hs.trans (pow_lt D.bz))
  · intro e
    rcases lt_or_ge r (ω ^ ζ) with q | q
    · rw [← rem_low g hr q, e]
    · exact absurd (rem_high D g hr q) (not_le.2 (e ▸ hs))

theorem rem_zero (hr : mu r ∈ Q) : r = 0 ↔ rem κ r = 0 := rem_small D g hr (opow_pos _ omega0_pos)

theorem rem_bd (hr : mu r ∈ Q) (hb : b ∈ B) (h : r < ω ^ b) : rem κ r < ω ^ β b :=
  add_pow (g.ks _ hr b hb ((mu_le r).trans_lt h)) ((rest_lt r).trans_le (eps_le_pow (D.eb.trans (g.bh b hb).le)))

theorem rem_bd' (hr : mu r ∈ Q) (hb : b ∈ B₀) (h : r < ω ^ (b + 1)) : rem κ r < ω ^ (β b + 1) := by
  rw [← g.bn b hb]; exact rem_bd D g hr (D.su b hb) h

theorem rem_all (hr : mu r ∈ Q) (hs : mu s ∈ Q) (r0 : r ≠ 0) : All 0 r s ↔ All 0 (rem κ r) (rem κ s) := by
  have a1 : r ≤ s ↔ rem κ r ≤ rem κ s := by
    refine ⟨fun l => ?_, fun l => not_lt.1 fun q => (rem_lt g hs hr q).not_ge l⟩
    rcases l.eq_or_lt with rfl | l
    exacts [le_rfl, (rem_lt g hr hs l).le]
  have a2 : r / ε₀ = s / ε₀ ↔ rem κ r / ε₀ = rem κ s / ε₀ := by
    rw [← mu_eq, ← mu_eq, (rem_mod g hr).1, (rem_mod g hs).1]
    refine ⟨fun e => by rw [e], fun e => ?_⟩
    rcases lt_trichotomy (mu r) (mu s) with q | q | q
    · exact absurd e (g.km _ hr _ hs q).ne
    · exact q
    · exact absurd e (g.km _ hs _ hr q).ne'
  have a3 := rem_zero D g hr
  rw [All, All, a1, rem_inj D g hr hs, a2, (rem_mod g hr).2, (rem_mod g hs).2, ne_eq, a3]
end labels

/-! ### Points -/

theorem in_block (h1 : ω ^ b ≤ x) (h2 : x < ω ^ (b + 1)) : log ω x = b := by
  have h0 : x ≠ 0 := ((opow_pos b omega0_pos).trans_le h1).ne'
  exact le_antisymm (Order.lt_add_one_iff.1 ((lt_opow_iff_log_lt one_lt_omega0 h0).1 h2)) ((opow_le_iff_le_log one_lt_omega0 h0).1 h1)

theorem val_nx (h : r < ω ^ b) : ω ^ b + r < ω ^ b * 2 := by rw [two_eq]; exact (add_lt_add_iff_left _).2 h
theorem cod_nx (h : r < ω ^ (b + 1)) : ω ^ b * 2 + r < ω ^ (b + 1) := mul_lt 2 h
theorem val_nx' (h : r < ω ^ b) : ω ^ b + r < ω ^ (b + 1) := add_pow (pow_lt (lt_add_one b)) (h.trans (pow_lt (lt_add_one b)))
theorem cod_ge (b r : O) : ω ^ b < ω ^ b * 2 + r := (two_gt b).trans_le le_self_add

/-- The map. -/
noncomputable def F (ζ : O) (β κ : O → O) (x : O) : O :=
  if x < ω ^ ζ then x else if x < ω ^ log ω x * 2 then ω ^ β (log ω x) + rem κ (x - ω ^ log ω x) else ω ^ β (log ω x) * 2 + rem κ (x - ω ^ log ω x * 2)

theorem F_low (h : x < ω ^ ζ) : F ζ β κ x = x := if_pos h

theorem F_val (hb : ζ ≤ b) (h : r < ω ^ b) : F ζ β κ (ω ^ b + r) = ω ^ β b + rem κ r := by
  have e := in_block (le_self_add) (val_nx' h)
  rw [F, if_neg (not_lt.2 ((pow_mono hb).trans le_self_add)), e, if_pos (val_nx h), Ordinal.add_sub_cancel]

theorem F_cod (hb : ζ ≤ b) (h : r < ω ^ (b + 1)) : F ζ β κ (ω ^ b * 2 + r) = ω ^ β b * 2 + rem κ r := by
  have e := in_block (cod_ge b r).le (cod_nx h)
  rw [F, if_neg (not_lt.2 ((pow_mono hb).trans (cod_ge b r).le)), e, if_neg (not_lt.2 le_self_add), Ordinal.add_sub_cancel]

/-- The points of the finite sets. -/
inductive Pnt (b₀ : O) (B₀ B Q : Set O) : O → Prop
  | low (x : O) (h : x < ω ^ b₀) : Pnt b₀ B₀ B Q x
  | val (b r : O) (hb : b ∈ B) (hr : mu r ∈ Q) (h : r < ω ^ b) : Pnt b₀ B₀ B Q (ω ^ b + r)
  | cod (b r : O) (hb : b ∈ B₀) (hr : mu r ∈ Q) (h : r < ω ^ (b + 1)) : Pnt b₀ B₀ B Q (ω ^ b * 2 + r)

theorem lN_val (h : r < ω ^ b) : lN (ω ^ b + r) = 0 := by
  rw [lN, in_block le_self_add (val_nx' h)]
  exact Ordinal.sub_eq_zero_iff_le.2 (val_nx h).le

/-- Comparison of blocks. -/
theorem blk_cmp (h1 : ω ^ b ≤ x) (h2 : x < ω ^ (b + 1)) (h1' : ω ^ b' ≤ y) (h2' : y < ω ^ (b' + 1)) : (b < b' → x < y) ∧ (x ≤ y → b ≤ b') := by
  have : ∀ {b b' x y : O}, x < ω ^ (b + 1) → ω ^ b' ≤ y → b < b' → x < y := fun h2 h1' l =>
    (h2.trans_le (pow_mono (Order.add_one_le_of_lt l))).trans_le h1'
  exact ⟨this h2 h1', fun l => not_lt.1 fun q => (this h2' h1 q).not_ge l⟩

theorem pow_ne {a b : O} : (ω : O) ^ a = ω ^ b ↔ a = b := opow_right_inj one_lt_omega0

section points
variable (D : Dt ζ b₀ B₀ B Q N) (g : Gd ζ b₀ B₀ B Q β κ)
include D g

omit D in
theorem low_lt (hb : b ∈ B) : ω ^ b₀ < ω ^ β b := pow_lt (g.bh b hb)

theorem F_lt (hx : Pnt b₀ B₀ B Q x) (hy : Pnt b₀ B₀ B Q y) (h : x < y) : F ζ β κ x < F ζ β κ y := by
  have z0 : ω ^ b₀ < ω ^ ζ := pow_lt D.bz
  have zb : ∀ b ∈ B, ω ^ ζ ≤ ω ^ b := fun b hb => pow_mono (D.zB b hb)
  cases hx with
  | low x hx =>
    rw [F_low (hx.trans z0)]
    cases hy with
    | low y hy => rwa [F_low (hy.trans z0)]
    | val b r hb hr hy => rw [F_val (D.zB b hb) hy]; exact (hx.trans (low_lt g hb)).trans_le le_self_add
    | cod b r hb hr hy => rw [F_cod (D.zB b (D.BB hb)) hy]; exact (hx.trans (low_lt g (D.BB hb))).trans (cod_ge _ _)
  | val b r hb hr hx =>
    rw [F_val (D.zB b hb) hx]
    cases hy with
    | low y hy => exact absurd ((hy.trans z0).trans_le (zb b hb)) (h.le.trans' le_self_add).not_gt
    | val b' r' hb' hr' hy =>
      rw [F_val (D.zB b' hb') hy]
      rcases ((blk_cmp le_self_add (val_nx' hx) le_self_add (val_nx' hy)).2 h.le).lt_or_eq with q | rfl
      · exact (blk_cmp le_self_add (val_nx' (rem_bd D g hr hb hx)) le_self_add (val_nx' (rem_bd D g hr' hb' hy))).1 (g.bm b hb b' hb' q)
      · exact (add_lt_add_iff_left _).2 (rem_lt g hr hr' ((add_lt_add_iff_left _).1 h))
    | cod b' r' hb' hr' hy =>
      rw [F_cod (D.zB b' (D.BB hb')) hy]
      rcases ((blk_cmp le_self_add (val_nx' hx) (cod_ge _ _).le (cod_nx hy)).2 h.le).lt_or_eq with q | rfl
      · exact (blk_cmp le_self_add (val_nx' (rem_bd D g hr hb hx)) (cod_ge _ _).le (cod_nx (rem_bd' D g hr' hb' hy))).1 (g.bm b hb b' (D.BB hb') q)
      · exact (val_nx (rem_bd D g hr hb hx)).trans_le le_self_add
  | cod b r hb hr hx =>
    rw [F_cod (D.zB b (D.BB hb)) hx]
    cases hy with
    | low y hy => exact absurd ((hy.trans z0).trans_le (zb b (D.BB hb))) (h.trans' (cod_ge _ _)).le.not_gt
    | val b' r' hb' hr' hy =>
      rw [F_val (D.zB b' hb') hy]
      rcases ((blk_cmp (cod_ge _ _).le (cod_nx hx) le_self_add (val_nx' hy)).2 h.le).lt_or_eq with q | rfl
      · exact (blk_cmp (cod_ge _ _).le (cod_nx (rem_bd' D g hr hb hx)) le_self_add (val_nx' (rem_bd D g hr' hb' hy))).1 (g.bm b (D.BB hb) b' hb' q)
      · exact absurd h ((val_nx hy).trans_le le_self_add).not_gt
    | cod b' r' hb' hr' hy =>
      rw [F_cod (D.zB b' (D.BB hb')) hy]
      rcases ((blk_cmp (cod_ge _ _).le (cod_nx hx) (cod_ge _ _).le (cod_nx hy)).2 h.le).lt_or_eq with q | rfl
      · exact (blk_cmp (cod_ge _ _).le (cod_nx (rem_bd' D g hr hb hx)) (cod_ge _ _).le (cod_nx (rem_bd' D g hr' hb' hy))).1 (g.bm b (D.BB hb) b' (D.BB hb') q)
      · exact (add_lt_add_iff_left _).2 (rem_lt g hr hr' ((add_lt_add_iff_left _).1 h))

theorem F_iff (hx : Pnt b₀ B₀ B Q x) (hy : Pnt b₀ B₀ B Q y) : (x < y ↔ F ζ β κ x < F ζ β κ y) ∧ (x = y ↔ F ζ β κ x = F ζ β κ y) := by
  rcases lt_trichotomy x y with q | rfl | q
  · have := F_lt D g hx hy q; exact ⟨iff_of_true q this, iff_of_false q.ne this.ne⟩
  · simp
  · have := F_lt D g hy hx q; exact ⟨iff_of_false q.not_gt this.not_gt, iff_of_false q.ne' this.ne'⟩

omit D g in
theorem val_pow (hb : 1 ≤ b) (h : r < ω ^ b) : ω ^ b + r ∈ Label.Pow ↔ r = 0 := by
  constructor
  · intro q
    by_contra r0
    exact no_pow (lt_add_of_pos_right _ (pos_iff_ne_zero.2 r0)) (val_nx' h) q
  · rintro rfl; rw [add_zero]; exact pow_mem hb

omit D g in
theorem cod_pow (h : r < ω ^ (b + 1)) : ω ^ b * 2 + r ∉ Label.Pow := no_pow (cod_ge _ _) (cod_nx h)

omit D g in
/-- The value over a power, for a label below the power. -/
theorem P_pow {l : O} (hl : l < ω ^ b) : (∀ b' r' : O, r' < ω ^ b' → (ω ^ b' + r' = ω ^ b + l ↔ b' = b ∧ r' = l)) ∧
    ∀ b' r' : O, r' < ω ^ (b' + 1) → ω ^ b' * 2 + r' ≠ ω ^ b + l := by
  refine ⟨fun b' r' hr => ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩, fun b' r' hr e => ?_⟩
  · have h1 := in_block le_self_add (val_nx' hr)
    rw [e, in_block le_self_add (val_nx' hl)] at h1
    subst h1; exact ⟨rfl, add_left_cancel e⟩
  · have h1 := in_block (cod_ge b' r').le (cod_nx hr)
    rw [e, in_block le_self_add (val_nx' hl)] at h1
    subst h1; exact absurd e ((val_nx hl).trans_le le_self_add).ne'

/-- **The relation of rule N is kept.** -/
theorem F_P (hx : Pnt b₀ B₀ B Q x) (hy : Pnt b₀ B₀ B Q y) (hz : Pnt b₀ B₀ B Q z) :
    Gr Label.Pow (fun x y => y + lN x) x y z ↔ Gr Label.Pow (fun x y => y + lN x) (F ζ β κ x) (F ζ β κ y) (F ζ β κ z) := by
  have z0 : ω ^ b₀ < ω ^ ζ := pow_lt D.bz
  have ζ1 : 1 ≤ ζ := Order.one_le_iff_pos.2 (zero_le.trans_lt D.bz)
  refine and_ctx (F_iff D g hx hy).1 fun xy => ?_
  have xy' := F_lt D g hx hy xy
  cases hy with
  | low y hy =>
    have hx' : x < ω ^ b₀ := xy.trans hy
    have : y + lN x < ω ^ b₀ := add_pow hy ((lN_le x).trans_lt hx')
    rw [F_low (hy.trans z0), F_low (hx'.trans z0)]
    refine and_congr_right fun _ => ?_
    show z = y + lN x ↔ F ζ β κ z = y + lN x
    cases hz with
    | low z hz => rw [F_low (hz.trans z0)]
    | val b r hb hr hz =>
      rw [F_val (D.zB b hb) hz]
      exact iff_of_false (fun e => (z0.trans_le ((pow_mono (D.zB b hb)).trans le_self_add)).not_gt (e ▸ this))
        fun e => ((low_lt g hb).trans_le le_self_add).not_gt (e ▸ this)
    | cod b r hb hr hz =>
      rw [F_cod (D.zB b (D.BB hb)) hz]
      exact iff_of_false (fun e => (z0.trans_le ((pow_mono (D.zB b (D.BB hb))).trans (cod_ge _ _).le)).not_gt (e ▸ this))
        fun e => ((low_lt g (D.BB hb)).trans (cod_ge _ _)).not_gt (e ▸ this)
  | cod b r hb hr hy =>
    rw [F_cod (D.zB b (D.BB hb)) hy]
    exact iff_of_false (fun q => cod_pow hy q.1) fun q => cod_pow (rem_bd' D g hr hb hy) q.1
  | val b r hb hr hy =>
    rw [F_val (D.zB b hb) hy, val_pow (ζ1.trans (D.zB b hb)) hy, val_pow ((Order.one_le_iff_pos.2 (zero_le.trans_lt (g.bh b hb)))) (rem_bd D g hr hb hy), rem_zero D g hr]
    refine and_congr_right fun r0 => ?_
    rw [F_val (D.zB b hb) hy, r0, add_zero] at xy'
    have r0 := (rem_zero D g hr).2 r0
    subst r0
    rw [add_zero] at xy
    rw [(rem_zero D g hr).1 rfl, add_zero, add_zero]
    show z = ω ^ b + lN x ↔ F ζ β κ z = ω ^ β b + lN (F ζ β κ x)
    have l1 : lN x < ω ^ b := (lN_le x).trans_lt xy
    have l2 : lN (F ζ β κ x) < ω ^ β b := (lN_le _).trans_lt xy'
    cases hz with
    | low z hz =>
      rw [F_low (hz.trans z0)]
      exact iff_of_false (fun e => (z0.trans_le ((pow_mono (D.zB b hb)).trans le_self_add)).not_gt (e ▸ hz))
        fun e => ((low_lt g hb).trans_le le_self_add).not_gt (e ▸ hz)
    | cod b' r' hb' hr' hz =>
      rw [F_cod (D.zB b' (D.BB hb')) hz]
      exact iff_of_false ((P_pow l1).2 b' r' hz) ((P_pow l2).2 _ _ (rem_bd' D g hr' hb' hz))
    | val b' r' hb' hr' hz =>
      rw [F_val (D.zB b' hb') hz, (P_pow l1).1 b' r' hz, (P_pow l2).1 _ _ (rem_bd D g hr' hb' hz)]
      refine and_congr (Move.mono_iff g.bm hb' hb).2 ?_
      cases hx with
      | low x hx => rw [F_low (hx.trans z0)]; exact rem_small D g hr' ((lN_le x).trans_lt hx)
      | val a s ha hs hx => rw [F_val (D.zB a ha) hx, lN_val hx, lN_val (rem_bd D g hs ha hx)]; exact rem_zero D g hr'
      | cod a s ha hs hx => rw [F_cod (D.zB a (D.BB ha)) hx, lN_code hx, lN_code (rem_bd' D g hs ha hx)]; exact rem_inj D g hr' hs
end points

/-! ### `≤₁` from the points that are no powers -/

variable (h : ResP (Gr Label.Pow fun x y => y + lN x) R)
include h

/-- `y * 2` reaches the next point and no more. -/
theorem start_top (hb : 1 ≤ b) (k : R (ω ^ b * 2) y) : y ≤ ω ^ b * 2 + 1 := by
  by_contra hq
  have hq := not_le.1 hq
  have l2 := two_gt b
  have l1 : ω ^ b * 2 < ω ^ b * 2 + 1 := lt_add_one _
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (G := {ω ^ b, ω ^ b * 2, ω ^ b * 2 + 1}) (by simp)
    (by rintro x (rfl | rfl | rfl); exacts [(l2.trans l1).trans hq, l1.trans hq, hq])
  have g1 := (f1.1 (ω ^ b) (by simp) (ω ^ b * 2) (by simp)).1 l2
  rw [f3 (ω ^ b) (by simp) l2] at g1
  exact (f2 (ω ^ b * 2) (by simp)).not_ge (behind h hb g1 ((f1.1 (ω ^ b * 2) (by simp) (ω ^ b * 2 + 1) (by simp)).1 l1)
    ((f1.2.2 (ω ^ b * 2) (by simp) (ω ^ b * 2 + 1) (by simp)).1 (st_next h hb)))

/-- What the points behind `y * 2` reach. -/
theorem cod_R (hb : 1 ≤ b) (hr : r < ω ^ (b + 1)) : (∀ s < ω ^ (b + 1), R (ω ^ b * 2 + r) (ω ^ b * 2 + s) ↔ (r = 0 ∧ s ≤ 1) ∨ (r ≠ 0 ∧ All 0 r s)) ∧
    ∀ y, ω ^ (b + 1) ≤ y → (R (ω ^ b * 2 + r) y ↔ y = ω ^ (b + 1) ∧ r ≠ 0 ∧ r % ε₀ = 0) := by
  have o1 : (1 : O) < ω ^ (b + 1) := by simpa using pow_lt (zero_lt_one.trans_le (le_add_self : 1 ≤ b + 1))
  by_cases r0 : r = 0
  · subst r0
    simp only [add_zero, true_and, ne_eq, not_true, false_and, or_false, and_false, iff_false]
    refine ⟨fun s hs => ⟨fun k => (add_le_add_iff_left _).1 (start_top h hb k), fun l => ?_⟩, fun y hy k => ?_⟩
    · exact h.mid (st_next h hb) le_self_add ((add_le_add_iff_left _).2 l)
    · exact ((cod_nx (b := b) o1).trans_le hy).not_ge (start_top h hb k)
  · simp only [r0, false_and, false_or, ne_eq, not_false_iff, true_and]
    have p0 := pos_iff_ne_zero.2 r0
    refine ⟨fun s hs => pos_iff h hb p0 hr hs, fun y hy => ?_⟩
    rcases hy.eq_or_lt with rfl | q
    · simpa using pos_end h hb p0 hr
    · exact iff_of_false (not_past h lN_le (cod_ge _ _) (cod_nx hr) q) fun e => q.ne' e.1

theorem F_free (D : Dt ζ b₀ B₀ B Q N) (g : Gd ζ b₀ B₀ B Q β κ) (hx : Pnt b₀ B₀ B Q x) (hy : Pnt b₀ B₀ B Q y) (zx : ω ^ ζ ≤ x)
    (np : ∀ b ∈ B, x = ω ^ b → ∃ a ∈ B₀, b = a + 1) : R x y ↔ R (F ζ β κ x) (F ζ β κ y) := by
  have z0 : ω ^ b₀ < ω ^ ζ := pow_lt D.bz
  have ζ1 : 1 ≤ ζ := Order.one_le_iff_pos.2 (zero_le.trans_lt D.bz)
  have β1 : ∀ b ∈ B, 1 ≤ β b := fun b hb => Order.one_le_iff_pos.2 (zero_le.trans_lt (g.bh b hb))
  have E := (F_iff D g hx hy)
  cases hx with
  | low x hx => exact absurd zx (not_le.2 (hx.trans z0))
  | val b r hb hr hx =>
    have key : (∀ q, R (ω ^ b + r) q → q = ω ^ b + r) ∧ ∀ q, R (F ζ β κ (ω ^ b + r)) q → q = F ζ β κ (ω ^ b + r) := by
      rw [F_val (D.zB b hb) hx]
      by_cases r0 : r = 0
      · subst r0
        rw [(rem_zero D g hr).1 rfl, add_zero, add_zero]
        obtain ⟨a, ha, rfl⟩ := np b hb (add_zero _)
        rw [g.bn a ha]
        have T : ∀ c q : O, R (ω ^ (c + 1)) q → q = ω ^ (c + 1) := fun c q k => by
          by_contra n
          have := (power_lim h lN_le (pow_mem le_add_self) (lt_of_le_of_ne (le h k) (Ne.symm n)) k).2 (ω ^ c) (pow_lt (lt_add_one c))
          obtain ⟨v, v1, v2, v3⟩ := this
          exact no_pow v2 v3 v1
        exact ⟨T a, T _⟩
      · exact ⟨fun q k => val_tied h (ζ1.trans (D.zB b hb)) r0 hx k, fun q k => val_tied h (β1 b hb) (fun e => r0 ((rem_zero D g hr).2 e)) (rem_bd D g hr hb hx) k⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [key.1 _ k]; exact refl h _
    · rw [← E.2.2 (key.2 _ k).symm]; exact refl h _
  | cod b r hb hr hx =>
    have bB := D.BB hb
    have b1 := ζ1.trans (D.zB b bB)
    rw [F_cod (D.zB b bB) hx] at E ⊢
    have C := cod_R h b1 hx
    have C' := cod_R h (β1 b bB) (rem_bd' D g hr hb hx)
    by_cases yx : y < ω ^ b * 2 + r
    · refine iff_of_false (fun k => (le h k).not_gt yx) fun k => (le h k).not_gt ?_
      have := (F_iff D g hy (.cod b r hb hr hx)).1.1 yx
      rwa [F_cod (D.zB b bB) hx] at this
    -- later blocks
    have later : ∀ b' ∈ B, b ≤ b' → ∀ s, mu s ∈ Q → s < ω ^ b' → ω ^ b' + s = y → F ζ β κ y = ω ^ β b' + rem κ s →
        (R (ω ^ b * 2 + r) y ↔ R (ω ^ β b * 2 + rem κ r) (F ζ β κ y)) := by
      rintro b' hb' l s hs hs' rfl e
      rw [e]
      rcases l.eq_or_lt with rfl | l
      · exact absurd ((val_nx hs').trans_le le_self_add) yx
      have l1 : ω ^ (b + 1) ≤ ω ^ b' + s := (pow_mono (Order.add_one_le_of_lt l)).trans le_self_add
      have l2 : ω ^ (β b + 1) ≤ ω ^ β b' + rem κ s := (pow_mono (Order.add_one_le_of_lt (g.bm b bB b' hb' l))).trans le_self_add
      rw [C.2 _ l1, C'.2 _ l2]
      refine and_congr ?_ (and_congr (not_congr (rem_zero D g hr)) (by rw [(rem_mod g hr).2]))
      have e1 := (P_pow (b := b + 1) (l := 0) (opow_pos _ omega0_pos)).1 b' s hs'
      have e2 := (P_pow (b := β b + 1) (l := 0) (opow_pos _ omega0_pos)).1 _ _ (rem_bd D g hs hb' hs')
      rw [add_zero] at e1 e2
      rw [e1, e2, ← g.bn b hb]
      exact and_congr (Move.mono_iff g.bm hb' (D.su b hb)).2 (rem_zero D g hs)
    cases hy with
    | low y hy => exact absurd ((hy.trans z0).trans_le ((pow_mono (D.zB b bB)).trans (cod_ge _ _).le)) yx
    | val b' s hb' hs hy =>
      have l := (blk_cmp (cod_ge _ _).le (cod_nx hx) le_self_add (val_nx' hy)).2 (not_lt.1 yx)
      exact later b' hb' l s hs hy rfl (F_val (D.zB b' hb') hy)
    | cod b' s hb' hs hy =>
      have l := (blk_cmp (cod_ge _ _).le (cod_nx hx) (cod_ge _ _).le (cod_nx hy)).2 (not_lt.1 yx)
      rw [F_cod (D.zB b' (D.BB hb')) hy]
      rcases l.eq_or_lt with rfl | l
      · rw [C.1 s hy, C'.1 _ (rem_bd' D g hs hb' hy), ← rem_zero D g hr]
        refine or_congr (and_congr_right fun _ => ?_) (and_ctx (not_congr (rem_zero D g hr)) fun r0 => rem_all D g hr hs r0)
        have o1 : (1 : O) < ω ^ b₀ := by simpa using pow_lt (zero_le.trans_lt (epsilon_pos 0) |>.trans_le D.eb)
        rcases lt_or_ge s (ω ^ ζ) with q | q
        · rw [rem_low g hs q]
        · exact iff_of_false ((o1.trans z0).trans_le q).not_ge (o1.trans_le (rem_high D g hs q)).not_ge
      · have l1 : ω ^ (b + 1) ≤ ω ^ b' * 2 + s := (pow_mono (Order.add_one_le_of_lt l)).trans (cod_ge _ _).le
        have l2 : ω ^ (β b + 1) ≤ ω ^ β b' * 2 + rem κ s := (pow_mono (Order.add_one_le_of_lt (g.bm b bB b' (D.BB hb') l))).trans (cod_ge _ _).le
        rw [C.2 _ l1, C'.2 _ l2]
        have e1 := (P_pow (b := b + 1) (l := 0) (opow_pos _ omega0_pos)).2 b' s hy
        have e2 := (P_pow (b := β b + 1) (l := 0) (opow_pos _ omega0_pos)).2 _ _ (rem_bd' D g hs hb' hy)
        rw [add_zero] at e1 e2
        exact iff_of_false (fun q => e1 q.1) fun q => e2 q.1

end LogicUnity.CrossRepo.RoadFoothillBase.Rest

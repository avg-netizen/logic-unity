import LogicUnity.CrossRepo.DeepTermCompare2
import LogicUnity.TrackA.MarkerBound

/-! # The fragment `InF2` has supremum exactly Γ₀

`DeepTermCompare2` left the supremum of its fragment `InF2` as a conjecture (only the
bound `< smallVeblenOrdinal` was used). Here:

* `InF2_lt_gamma0`: every `InF2` term has value below Γ₀. Structural induction on the
  term, carrying for forests that the symbolic operator `FOp` has parameters below Γ₀;
  the unit value is `stepAt`/`hA` of the notation, a binary Veblen value `φ_o(ι + ω^c)`
  with `o ∈ {1, 2, ω^v}` and `ι ≤ x + 1` (`iotaAt_spec`), and Γ₀ is closed under `+`,
  `ω^·` and binary `φ`.
* `tt`: the explicit `InF2` sequence `tt 0 = node nil nil`,
  `tt (n+1) = unit nil (mark nil (node nil (tt n)))`, with
  `val (tt (n+1)) = φ(ω^(ω^(val (tt n))), 0)` (`val_tt_succ`, through `least_pow` and
  `least_form`), so `(φ(·,0))^[n] 0 ≤ val (tt n)` and the sequence is cofinal in Γ₀.
* `sup_eq_gamma0`: the supremum of the values of `InF2` items is Γ₀. -/
namespace LogicUnity.CrossRepo.DeepTermCompare2

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code less plus power one two pred1 phiAt iotaAt
  plus_spec power_spec one_spec two_spec pred1_spec phiAt_spec iotaAt_least good_zero
  less_spec eq_spec eval_zero eval_eq_zero_iff pre_of_good)

/-! ## 1. Every fragment value lies below Γ₀ -/

theorem iota_le {o x : Code} (ho : o.Good) (o0 : o ≠ .zero) (hx : x.Good) :
    cv (iotaAt o x) ≤ cv x + 1 :=
  ((FiniteArityVeblenCode.iotaAt_spec ho o0 x hx).2 (cv x + 1)).1
    ((lt_add_one _).trans_le (right_le_veblen _ _))

theorem succ_lt_gam {x : O} (h : x < Γ₀) : x + 1 < Γ₀ := prin_gam h one_lt_gam

theorem two_lt_gam : (2 : O) < Γ₀ := by
  have : (1 : O) + 1 < Γ₀ := prin_gam one_lt_gam one_lt_gam
  rwa [one_add_one_eq_two] at this

theorem stepAt_lt {o c x : Code} (ho : o.Good) (o0 : o ≠ .zero) (hc : c.Good) (hx : x.Good)
    (lo : cv o < Γ₀) (lc : cv c < Γ₀) (lx : cv x < Γ₀) : cv (stepAt o c x) < Γ₀ := by
  have gi := (FiniteArityVeblenCode.iotaAt_spec ho o0 x hx).1
  have li : cv (iotaAt o x) < Γ₀ := (iota_le ho o0 hx).trans_lt (succ_lt_gam lx)
  unfold stepAt
  split
  · rw [(phiAt_spec ho o0 gi).2]
    exact veblen_lt_gam lo li
  · obtain ⟨pg, pv⟩ := power_spec hc
    obtain ⟨sg, sv⟩ := plus_spec _ _ gi pg
    rw [(phiAt_spec ho o0 sg).2, sv, pv]
    exact veblen_lt_gam lo (prin_gam li (opow_lt_gam lc))

theorem pred1_lt {c : Code} (hc : c.Good) (c0 : c ≠ .zero) (lc : cv c < Γ₀) :
    cv (pred1 c) < Γ₀ := by
  obtain ⟨-, e1, -⟩ := pred1_spec hc c0
  exact le_add_self.trans_lt (e1 ▸ lc)

theorem hA_lt {c x : Code} (hc : c.Good) (hx : x.Good) (lc : cv c < Γ₀) (lx : cv x < Γ₀) :
    cv (hA c x) < Γ₀ := by
  unfold hA
  split
  · obtain ⟨pg, pv⟩ := power_spec hx
    rw [(plus_spec x _ hx pg).2, pv]
    exact prin_gam lx (opow_lt_gam lx)
  · next c0 =>
    obtain ⟨g1, -, -⟩ := pred1_spec hc c0
    exact stepAt_lt one_spec.1 FiniteArityVeblenCode.one_ne_zero' g1 hx
      (one_spec.2 ▸ one_lt_gam) (pred1_lt hc c0 lc) lx

/-- The parameters of a symbolic operator lie below Γ₀. -/
def FOp.Below : FOp → Prop
  | .A c => cv c < Γ₀
  | .B c => cv c < Γ₀
  | .C v c => cv v < Γ₀ ∧ cv c < Γ₀

theorem FOp.apply_lt {f : FOp} {x : Code} (hf : f.Good) (hb : f.Below) (hx : x.Good)
    (lx : cv x < Γ₀) : cv (f.apply x) < Γ₀ := by
  cases f with
  | A c => exact hA_lt hf hx hb lx
  | B c =>
    simp only [FOp.apply]
    split
    · obtain ⟨pg, pv⟩ := power_spec hx
      exact hA_lt pg hx (pv ▸ opow_lt_gam lx) lx
    · next c0 =>
      obtain ⟨g1, -, -⟩ := pred1_spec hf c0
      exact stepAt_lt two_spec.1 FiniteArityVeblenCode.two_ne_zero' g1 hx
        (two_spec.2 ▸ two_lt_gam) (pred1_lt hf c0 hb) lx
  | C w c =>
    obtain ⟨gw, w0, gc⟩ := hf
    obtain ⟨pg, pv⟩ := power_spec gw
    have p0 : power w ≠ .zero := by
      intro e
      cases w <;> simp [FiniteArityVeblenCode.power] at e
    exact stepAt_lt pg p0 gc hx (pv ▸ opow_lt_gam hb.1) hb.2 lx

theorem FOp.add_below {f : FOp} {k : Code} (hf : f.Good) (hb : f.Below) (hk : k.Good)
    (lk : cv k < Γ₀) : (f.add k).Below := by
  cases f with
  | A c =>
    change cv (plus c k) < Γ₀
    rw [(plus_spec c k hf hk).2]; exact prin_gam hb lk
  | B c =>
    change cv (plus c k) < Γ₀
    rw [(plus_spec c k hf hk).2]; exact prin_gam hb lk
  | C w c =>
    obtain ⟨-, -, gc⟩ := hf
    refine ⟨hb.1, ?_⟩
    rw [(plus_spec c k gc hk).2]; exact prin_gam hb.2 lk

theorem below_gamma : ∀ {z} (t : Term z), InF2 t = true →
    cv (nfp t).1 < Γ₀ ∧ (z = .forest → (nfp t).2.Below) := by
  intro z t
  induction t with
  | nil =>
    intro _
    refine ⟨?_, fun _ => ?_⟩
    · change cv Code.zero < Γ₀; rw [eval_zero]; exact gam_pos
    · change cv Code.zero < Γ₀; rw [eval_zero]; exact gam_pos
  | node i k hi hk =>
    intro h
    simp only [InF2, Bool.and_eq_true] at h
    obtain ⟨li, bi⟩ := hi h.1
    obtain ⟨lk, -⟩ := hk h.2
    have si := nfp_spec i h.1
    have sk := nfp_spec k h.2
    obtain ⟨pg, pv⟩ := power_spec sk.1
    have lp : cv (power (nfp k).1) < Γ₀ := pv ▸ opow_lt_gam lk
    refine ⟨?_, fun hz => ?_⟩
    · change cv (plus (nfp i).1 (power (nfp k).1)) < Γ₀
      rw [(plus_spec _ _ si.1 pg).2]
      exact prin_gam li lp
    · change ((nfp i).2.add (power (nfp k).1)).Below
      exact FOp.add_below (si.2.2.2 hz).1 (bi hz) pg lp
  | unit i l hi hl =>
    intro h
    simp only [InF2, Bool.and_eq_true] at h
    obtain ⟨li, -⟩ := hi h.1
    obtain ⟨-, bl⟩ := hl h.2
    have si := nfp_spec i h.1
    have sl := nfp_spec l h.2
    refine ⟨?_, fun hz => absurd hz (by decide)⟩
    change cv ((nfp l).2.apply (nfp i).1) < Γ₀
    exact FOp.apply_lt (sl.2.2.2 rfl).1 (bl rfl) si.1 li
  | mark l b hl hb =>
    intro h
    cases l with
    | nil =>
      simp only [InF2] at h
      obtain ⟨lb, -⟩ := hb h
      refine ⟨?_, fun _ => ?_⟩
      · change cv Code.zero < Γ₀; rw [eval_zero]; exact gam_pos
      · change (if (nfp b).1 = .zero then FOp.B .zero else FOp.C (nfp b).1 .zero).Below
        split
        · change cv Code.zero < Γ₀; rw [eval_zero]; exact gam_pos
        · exact ⟨lb, by rw [eval_zero]; exact gam_pos⟩
    | _ => simp [InF2] at h
  | copy => intro h; simp [InF2] at h
  | omega => intro h; simp [InF2] at h
  | om => intro h; simp [InF2] at h
  | kf => intro h; simp [InF2] at h

/-- **Upper half.** Every `InF2` term has value below Γ₀. -/
theorem InF2_lt_gamma0 {t : Term z} (h : InF2 t = true) : t.eval.val < Γ₀ := by
  rw [← nf2_val h]
  exact (below_gamma t h).1

/-! ## 2. A cofinal sequence -/

/-- `tt 0 = node nil nil` (value 1), `tt (n+1) = unit nil (mark nil (node nil (tt n)))`. -/
def tt : ℕ → Items
  | 0 => .node .nil .nil
  | n+1 => .unit .nil (.mark .nil (.node .nil (tt n)))

theorem tt_in (n : ℕ) : InF2 (tt n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tt, InF2]; exact ih

theorem val_tt_succ (n : ℕ) :
    (tt (n+1)).eval.val = veblen (ω ^ (ω ^ (tt n).eval.val)) 0 := by
  set b : Body := .node .nil (tt n) with hb
  have bin : InF2 b = true := by simp [hb, InF2]; exact tt_in n
  have sb := (nfp_spec b bin).2.2.1
  have op : (Term.mark .nil b).eval.op = MH (action 0) (ω ^ b.eval.val) := by
    change it b.eval.stem (ω ^ b.eval.val) (action 0) = _
    rw [sb]
    rfl
  have bv : b.eval.val = ω ^ (tt n).eval.val := by
    change (0 : O) + ω ^ (tt n).eval.val = _
    rw [zero_add]
  change (Term.mark .nil b).eval.op 0 = _
  rw [op, bv]
  have v0 : (ω : O) ^ (tt n).eval.val ≠ 0 := (opow_pos _ omega0_pos).ne'
  have o0 : (ω : O) ^ (ω ^ (tt n).eval.val) ≠ 0 := (opow_pos _ omega0_pos).ne'
  have hι : IsLeast {β | (0 : O) < veblen (ω ^ (ω ^ (tt n).eval.val)) β} 0 :=
    ⟨veblen_pos, fun _ _ => zero_le⟩
  exact (least_form o0 (least_pow v0) hι).1

theorem iterate_le_tt (n : ℕ) : (fun a => veblen a 0)^[n] 0 ≤ (tt n).eval.val := by
  induction n with
  | zero => exact zero_le
  | succ n ih =>
    rw [Function.iterate_succ_apply', val_tt_succ]
    refine veblen_left_monotone 0 (ih.trans ?_)
    exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

/-- **Lower half.** The `InF2` items `tt n` are cofinal in Γ₀. -/
theorem cofinal (β : O) (hβ : β < Γ₀) : ∃ n, β < (tt n).eval.val := by
  obtain ⟨n, hn⟩ := lt_gamma_zero.1 hβ
  exact ⟨n, hn.trans_le (iterate_le_tt n)⟩

/-- **The supremum of `InF2` is Γ₀**: every value is below Γ₀, and the values are cofinal. -/
theorem sup_eq_gamma0 : ⨆ t : {t : Items // InF2 t = true}, t.1.eval.val = Γ₀ := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun t => (InF2_lt_gamma0 t.2).le
  · refine le_of_forall_lt fun β hβ => ?_
    obtain ⟨n, hn⟩ := cofinal β hβ
    exact hn.trans_le (Ordinal.le_iSup (fun t : {t : Items // InF2 t = true} => t.1.eval.val)
      ⟨tt n, tt_in n⟩)

end LogicUnity.CrossRepo.DeepTermCompare2

#print axioms LogicUnity.CrossRepo.DeepTermCompare2.InF2_lt_gamma0
#print axioms LogicUnity.CrossRepo.DeepTermCompare2.cofinal
#print axioms LogicUnity.CrossRepo.DeepTermCompare2.sup_eq_gamma0

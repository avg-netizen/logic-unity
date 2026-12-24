import RoadWeakBaseLoeMap
import LogicUnity.CrossRepo.RoadWeakBaseLgsStd
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# WEAK BASE: on ℕ the notations are exactly the Cantor normal forms below ε₀

* `nf_std`: a number is a notation (`NF`) iff it is the code of a normal `ONote` of mathlib. `nLt_std`: the order is the order of the ordinals denoted.
* `note_lt_eps`, `note_ex`: the ordinals denoted are exactly those below ε₀.
* **`eps_type`**: the notations of the model ℕ with their order have the order type ε₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase Ordinal
open scoped Ordinal

set_option autoImplicit false

theorem repr_lt_eps : ∀ a : ONote, a.repr < ε₀
  | .zero => epsilon_pos 0
  | .oadd e n a => by
    have p := repr_lt_eps e; have q := repr_lt_eps a
    have w : ω ^ (ε₀ : Ordinal.{0}) = ε₀ := omega0_opow_epsilon 0
    have k : IsPrincipal (· + ·) (ε₀ : Ordinal.{0}) := by rw [← w]; exact isPrincipal_add_omega0_opow _
    have m : IsPrincipal (· * ·) (ε₀ : Ordinal.{0}) := by rw [← w, ← w]; exact isPrincipal_mul_omega0_opow_opow _
    exact k (m (by rw [← w]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr p) ((natCast_lt_omega0 _).trans (omega0_lt_epsilon 0))) q

/-- Every ordinal below ε₀ has a normal notation. -/
theorem note_ex (o : Ordinal.{0}) : o < ε₀ → ∃ a : NONote, a.repr = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro h
    by_cases o0 : o = 0
    · exact ⟨0, by rw [o0]; rfl⟩
    have le : ω ^ log ω o ≤ o := opow_log_le_self ω o0
    have l1 : log ω o < o := lt_of_le_of_ne (log_le_self ω o) fun e => absurd (epsilon_zero_le_of_omega0_opow_le (by rwa [e] at le)) (not_le.mpr h)
    have l2 : o % ω ^ log ω o < ω ^ log ω o := mod_lt _ (opow_pos _ omega0_pos).ne'
    obtain ⟨e, he⟩ := ih _ l1 (l1.trans h)
    obtain ⟨r, hr⟩ := ih _ (l2.trans_le le) ((l2.trans_le le).trans h)
    obtain ⟨k, hk⟩ := lt_omega0.mp (div_opow_log_lt o one_lt_omega0)
    have k0 : 0 < k := Nat.pos_of_ne_zero fun z => by
      have := div_opow_log_pos ω o0; rw [hk, z] at this; simp at this
    have b : ONote.NFBelow r.val e.val.repr := ONote.NF.below_of_lt' (by change r.repr < ω ^ e.repr; rw [hr, he]; exact l2) r.2
    refine ⟨⟨.oadd e.val ⟨k, k0⟩ r.val, ONote.NF.oadd e.2 _ b⟩, ?_⟩
    change ω ^ e.repr * (k : Ordinal) + r.repr = o
    rw [he, hr, ← hk, div_add_mod]

/-- **On ℕ a notation is the code of a normal form of mathlib.** -/
theorem nf_std (x : standard.N) : NF x ↔ ∃ a : NONote, cn a.val = x := by
  constructor
  · refine Nat.strong_induction_on (p := fun x : ℕ => NF (𝔐 := standard) x → ∃ a : NONote, cn a.val = x) x fun x ih h => ?_
    rcases nf_iff.mp h with rfl | ⟨e, h1, h2, h3⟩
    · exact ⟨0, rfl⟩
    have x0 : (show standard.N from x) ≠ 0 := by rw [e]; exact om_ne _ _ _
    obtain ⟨p, hp⟩ := ih _ (ex_lt x0) h1
    obtain ⟨r, hr⟩ := ih _ (re_lt x0) h2
    haveI := p.2
    have b : ONote.NFBelow r.val p.val.repr := ONote.nfBelow_iff_topBelow.mpr ⟨r.2, by
      rw [← hp, ← hr] at h3
      rcases hv : r.val with _ | ⟨f, m, c⟩
      · trivial
      · rw [hv] at h3
        rcases h3 with h3 | h3
        · exact absurd h3 (cons_ne _ _)
        · rw [cn, ex, hd_cons, cN_cmp] at h3; exact h3⟩
    refine ⟨⟨.oadd p.val (Nat.succPNat (co (show standard.N from x))) r.val, ONote.NF.oadd p.2 _ b⟩, ?_⟩
    change cn (.oadd p.val _ r.val) = _
    rw [cn_oadd, hp, hr]; exact e.symm
  · rintro ⟨⟨a, h⟩, rfl⟩
    change NF (cn a)
    induction a with
    | zero => exact nf_zero
    | oadd e n r p q =>
      haveI := h.fst
      rw [cn_oadd]
      refine nf_om.mpr ⟨p h.fst, q h.snd, ?_⟩
      have := (ONote.nfBelow_iff_topBelow.mp h.snd').2
      rcases r with _ | ⟨f, m, c⟩
      · exact .inl rfl
      · refine .inr ?_
        rw [cn, ex, hd_cons, cN_cmp]; exact this
/-- **On ℕ the order is the order of the ordinals denoted.** -/
theorem nLt_std (a b : NONote) : nLt (cn a.val) (cn b.val) ↔ a.repr < b.repr := by
  rw [nLt, cN_cmp]; exact (RoadFiniteProof.Nota.lt_iff a b).symm

/-- The ordinal of a notation of the model ℕ. -/
noncomputable def ordN (x : {x : standard.N // NF x}) : Set.Iio (ε₀ : Ordinal.{0}) := ⟨((nf_std x.1).mp x.2).choose.repr, repr_lt_eps _⟩
theorem ordN_lt (x y : {x : standard.N // NF x}) : ordN x < ordN y ↔ nLt x.1 y.1 := by
  have a := ((nf_std x.1).mp x.2).choose_spec; have b := ((nf_std y.1).mp y.2).choose_spec
  conv_rhs => rw [← a, ← b]
  exact (nLt_std _ _).symm
/-- **The notations of the model ℕ, with their order, are the ordinals below ε₀.** -/
noncomputable def eps_iso : (fun x y : {x : standard.N // NF x} => nLt x.1 y.1) ≃r ((· < ·) : Set.Iio (ε₀ : Ordinal.{0}) → Set.Iio (ε₀ : Ordinal.{0}) → Prop) where
  toEquiv := Equiv.ofBijective ordN ⟨fun x y h => by
      have a := ((nf_std x.1).mp x.2).choose_spec; have b := ((nf_std y.1).mp y.2).choose_spec
      have k : ((nf_std x.1).mp x.2).choose.repr = ((nf_std y.1).mp y.2).choose.repr := congrArg Subtype.val h
      have k : ((nf_std x.1).mp x.2).choose = ((nf_std y.1).mp y.2).choose := by
        haveI := ((nf_std x.1).mp x.2).choose.2; haveI := ((nf_std y.1).mp y.2).choose.2
        exact Subtype.ext (ONote.repr_inj.mp k)
      exact Subtype.ext (by rw [← a, ← b, k]), fun ⟨o, h⟩ => by
      obtain ⟨a, e⟩ := note_ex o h
      have n : NF (cn a.val) := (nf_std _).mpr ⟨a, rfl⟩
      refine ⟨⟨_, n⟩, Subtype.ext ?_⟩
      have k := cn_inj ((nf_std _).mp n).choose_spec
      change ((nf_std _).mp n).choose.val.repr = o
      rw [k]; exact e⟩
  map_rel_iff' := ordN_lt _ _
instance : IsWellOrder {x : standard.N // NF x} fun x y => nLt x.1 y.1 := eps_iso.toRelEmbedding.isWellOrder
/-- **The order type is ε₀.** -/
theorem eps_type : Ordinal.type (fun x y : {x : standard.N // NF x} => nLt x.1 y.1) = ε₀ :=
  (RelIso.ordinalType_congr (eps_iso.trans (ToType.mk (o := (ε₀ : Ordinal.{0}))).toRelIsoLT)).trans (type_toType _)

end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.eps_type
#print axioms LogicUnity.CrossRepo.WeakBase.Std.nf_std

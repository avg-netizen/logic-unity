import LogicUnity.CrossRepo.RoadWeakBaseMifFun
import LogicUnity.CrossRepo.RoadWeakBaseResMulUp
/-! audit-combined-9, controls for the definitions of `Mif` and `Res` -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.Aud9
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]
set_option autoImplicit false

/-- `InfO` is infinity: the domain of the order is unbounded among the numbers. -/
theorem inf_iff {D L : Set 𝔐.N} (l : Lin D L) : Mif.InfO D L ↔ ∀ b, ∃ x, x ∈ D ∧ b ≤ x := by
  constructor
  · intro H b
    obtain ⟨e, h⟩ := H (b + 1)
    by_contra q
    have q (x) (hx : x ∈ D) : x < b := not_le.mp fun k => q ⟨x, hx, k⟩
    exact absurd (inj_le (r := e) (b := b) (fun i hi => q _ (h.dom i hi)) fun i hi j hj k => (h.eq_iff l hi hj).mp k) (lt_succ_self b).not_ge
  · intro H m
    refine RCA0.induction (fun m => ∃ e, Tup D L m e) (Sig1.mk (R := fun v e => Tup D L (v 0) e) (by bdd [Fn0.tup l])) ⟨0, isSeq_zero, len_zero, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd hi (not_lt_zero i)⟩ ?_ m
    rintro m ⟨e, h⟩
    obtain ⟨x, hx, big⟩ := H (e + 1)
    have out (i) (hi : i < m) : ¬ ent e i = x := fun k => by
      have := (ent_le e i).trans_lt ((lt_succ_self e).trans_le big)
      exact absurd k this.ne
    have hD := l.dom
    obtain ⟨s, s1, s2⟩ := sort_ex l (P := fun d => d ∈ D ∧ (d = x ∨ ∃ i, i < m ∧ ent e i = d)) (by bdd [Fn0.memF hD, Fn0.ent]) (fun _ h => h.1) (x + 1)
    obtain ⟨r, r1, r2, r3⟩ := exists_seq (R := fun i p => p < len s ∧ ((i < m ∧ ent s p = ent e i) ∨ (i = m ∧ ent s p = x))) (by bdd [Fn0.len, Fn0.ent]) (m + 1) fun i hi => by
      rcases lt_or_eq_of_le ((lt_succ_le _ _).mp hi) with k | rfl
      · obtain ⟨p, hp, e'⟩ := (s2 (ent e i)).mpr ⟨(ent_le e i).trans_lt ((lt_succ_self e).trans_le (big.trans (lt_succ_self x).le)), h.dom i k, .inr ⟨i, k, rfl⟩⟩
        exact ⟨p, hp, .inl ⟨k, e'⟩⟩
      · obtain ⟨p, hp, e'⟩ := (s2 x).mpr ⟨lt_succ_self x, hx, .inl rfl⟩
        exact ⟨p, hp, .inr ⟨rfl, e'⟩⟩
    have big' : m + 1 ≤ len s := inj_le (r := r) (fun i hi => (r3 i hi).1) fun i hi j hj q => by
      obtain ⟨-, a⟩ := r3 i hi
      obtain ⟨-, b⟩ := r3 j hj
      rw [q] at a
      rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact (h.eq_iff l a1 b1).mp (a2.symm.trans b2)
      · exact absurd (a2.symm.trans b2) (out i a1)
      · exact absurd (b2.symm.trans a2) (out j b1)
      · exact a1.trans b1.symm
    obtain ⟨t, t1, t2, t3⟩ := seq_fn (g := fun p => ent s p) (.ent (.const _) (.var 0)) (m + 1)
    exact ⟨t, t1, t2, fun i hi => by rw [t3 i hi]; exact s1.dom i (hi.trans_le big'), fun i hi j hj => by rw [t3 i hi, t3 j (hj.trans hi)]; exact s1.inc i (hi.trans_le big') j hj⟩

section
open Res
/-- **What a type is**: two tuples of points, in two worlds, have the same type iff they come from one tuple κ over the numbers by putting increasing lists of exponents in place of 0, …, r - 1. -/
theorem typ_plain {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {m s s' : 𝔐.N} (hs : Pts D L m s) (hs' : Pts D' L' m s') :
    (∃ t, Typ D L s t ∧ Typ D' L' s' t) ↔ ∃ e e' κ, Tup D L (len e) e ∧ Tup D' L' (len e) e' ∧ Res.Can m (len e) κ ∧ Img m e κ s ∧ Img m e' κ s' := by
  constructor
  · rintro ⟨t, h, h'⟩
    obtain ⟨e, κ, a1, a2, a3⟩ := Res.can_ex l hs
    obtain ⟨e', κ', b1, b2, b3⟩ := Res.can_ex l' hs'
    have q := Res.can_uniq a2 b2 ((can_typ l hs a1 a2.1 a3).mp h) ((can_typ l' hs' b1 b2.1 b3).mp h')
    subst q
    have r : len e = len e' := le_antisymm (a2.lt b2) (b2.lt a2)
    exact ⟨e, e', κ, a1, r ▸ b1, a2, a3, b3⟩
  · rintro ⟨e, e', κ, a1, b1, c, a3, b3⟩
    obtain ⟨t, ht⟩ := typ_ex (nlt_lin (𝔐 := 𝔐)) c.1
    have r := b1.len
    exact ⟨t, (can_typ l hs a1 c.1 a3).mpr ht, (can_typ l' hs' (r.symm ▸ b1) c.1 b3).mpr ht⟩
/-- The same for ω·ξ: the finite exponents are fixed, those of Y are only ordered. -/
theorem typM_plain {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {m s s' : 𝔐.N} (hs : Pts (FD D) (FL L) m s) (hs' : Pts (FD D') (FL L') m s') :
    (∃ t, TypM D L s t ∧ TypM D' L' s' t) ↔ ∃ e e' κ, Tup D L (len e) e ∧ Tup D' L' (len e) e' ∧ CanM m (len e) κ ∧ ImgM m e κ s ∧ ImgM m e' κ s' := by
  constructor
  · rintro ⟨t, h, h'⟩
    obtain ⟨e, κ, a1, a2, a3⟩ := canM_ex l hs
    obtain ⟨e', κ', b1, b2, b3⟩ := canM_ex l' hs'
    have q := canM_uniq a2 b2 ((canM_typ l hs a1 a2.1 a3).mp h) ((canM_typ l' hs' b1 b2.1 b3).mp h')
    subst q
    have r : len e = len e' := le_antisymm (a2.lt b2) (b2.lt a2)
    exact ⟨e, e', κ, a1, r ▸ b1, a2, a3, b3⟩
  · rintro ⟨e, e', κ, a1, b1, c, a3, b3⟩
    obtain ⟨t, ht⟩ := typM_ex (nlt_lin (𝔐 := 𝔐)) c.1
    have r := b1.len
    exact ⟨t, (canM_typ l hs a1 c.1 a3).mpr ht, (canM_typ l' hs' (r.symm ▸ b1) c.1 b3).mpr ht⟩

/-- `prop_iff` with the hypothesis for well-orders only, as on paper. -/
theorem prop_wo {m : 𝔐.N} {Φ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop}
    (inv : ∀ (D L D' L' : Set 𝔐.N) (P y y' s s' σ : 𝔐.N), WO D L → WO D' L' → ClosedB D L 0 y → ClosedB D' L' 0 y' → DatB D L 0 P y → DatB D' L' 0 P y' → Pts D L m s → Pts D' L' m s' → Plc y s σ → Plc y' s' σ → Φ D L s → Φ D' L' s')
    {D L : Set 𝔐.N} (w : WO D L) {s : 𝔐.N} (hs : Pts D L m s) : Φ D L s ↔ TypIn D L {t | ∃ D L s, WO D L ∧ Pts D L m s ∧ Typ D L s t ∧ Φ D L s} s := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := typ_ex w.toLin hs
    exact ⟨t, ⟨D, L, s, w, hs, ht, h⟩, ht⟩
  · rintro ⟨t, ⟨D', L', s', w', hs', ⟨y', k1, -, k2, k3⟩, h⟩, y, h1, -, h2, h3⟩
    exact inv _ _ _ _ _ _ _ _ _ _ w' w k1.1.1 h1.1.1 k2 h2 hs' hs k3 h3 h
end
#print axioms inf_iff
#print axioms typ_plain
#print axioms typM_plain
#print axioms prop_wo
end LogicUnity.CrossRepo.WeakBase.Aud9

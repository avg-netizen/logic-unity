import LogicUnity.CrossRepo.RoadWeakBaseClrSho

/-!
# WEAK BASE: the closed set of short names is small, in every model of RCA₀

* `hull_of`: as `hull` (`RoadWeakBaseCltHull`), with the form of the members as a further conclusion. The proof is the proof of `hull`; the module there is not changed.
* `hull_few`: if n names have at most b1 terms, and the terms at most b2 exponents, their closed set has at most `hb n b1 b2` members.
* `few_le`: the data with at most K places are bounded, with an explicit certificate.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {D L : Set 𝔐.N} (l : Lin D L) {v : 𝔐.N} (hv : ∀ q, q < len v → ent v q ∈ NmD D L)
include l hv

/-- **Every finite set of names lies in a closed set of names**, whose members are beginnings, terms with a beginning of their exponents, and marks from the given names. -/
theorem hull_of (v0 : ∃ q, q < len v) : ∃ y, Pat D L y ∧ (∀ p, p < len y → HullP v (ent y p)) ∧ (∀ q, q < len v → ∃ p, p < len y ∧ ent y p = ent v q) ∧ ∀ p s, p < len y → SeedAt s (ent y p) → ∃ q, q < len v ∧ ∃ i, i < len (ent v q) ∧ fst (ent (ent v q) i) = s + 1 := by
  have o := names_lin l
  have hD := o.dom
  obtain ⟨b, hb⟩ := hull_bd l hv
  obtain ⟨y, T, h⟩ := sort_ex o (P := fun z => z ∈ NmD D L ∧ HullP v z) (by unfold HullP; bdd [Fn0.memF hD, Fn0.one, sig_preR, sig_trmR, Fn0.mrk, Fn0.snd, Fn0.len, Fn0.ent]) (fun _ h => h.1) b
  have put {z : 𝔐.N} (hz : z ∈ NmD D L) (q : HullP v z) : ∃ p, p < len y ∧ ent y p = z := (h z).mpr ⟨hb z hz q, hz, q⟩
  have get {p : 𝔐.N} (hp : p < len y) : ent y p ∈ NmD D L ∧ HullP v (ent y p) := ((h _).mp ⟨p, hp, rfl⟩).2
  obtain ⟨u, u1, u2⟩ := one_ex (D := D) (L := L)
  obtain ⟨q0, hq0⟩ := v0
  have nil : ∃ p, p < len y ∧ len (ent y p) = 0 := by
    obtain ⟨p, hp, e⟩ := put pw_nil (.inr (.inl ⟨q0, hq0, 0, (lt_succ_le _ _).mpr zero_le, len_zero, fun i hi => absurd hi (not_lt_zero i)⟩))
    exact ⟨p, hp, by rw [e, len_zero]⟩
  have un : ∃ p, p < len y ∧ One (ent y p) := by obtain ⟨p, hp, e⟩ := put u1 (.inl u2); exact ⟨p, hp, e ▸ u2⟩
  refine ⟨y, ⟨T, nil, un, fun p hp k _ ek => ?_, fun p hp e k _ ek => ?_⟩, fun p hp => (get hp).2, fun q hq => ?_, fun p s hp hs => ?_⟩
  · -- beginnings and last terms
    obtain ⟨hz, H⟩ := get hp
    have short (e : len (ent y p) = 1) : (∃ a, a < len y ∧ (len (ent y a) = k ∧ ∀ i, i < k → ent (ent y a) i = ent (ent y p) i)) ∧ ∃ b, b < len y ∧ (len (ent y b) = 1 ∧ ent (ent y b) 0 = ent (ent y p) k) := by
      obtain rfl : k = 0 := succ_inj _ _ (by rw [← ek, e, zero_add])
      obtain ⟨a, ha, a1⟩ := nil
      exact ⟨⟨a, ha, a1, fun i hi => absurd hi (not_lt_zero i)⟩, p, hp, e, rfl⟩
    rcases H with c | ⟨q, hq, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩
    · exact short c.1
    · obtain rfl : k' = k + 1 := c.1.symm.trans ek
      have kq : k < len (ent v q) := (succ_le _ _).mp ((lt_succ_le _ _).mp hk')
      constructor
      · obtain ⟨a, a1, a2, a3⟩ := pre_ex (ent v q) k
        obtain ⟨p', hp', e'⟩ := put (preR_mem (hv q hq) kq.le a1 ⟨a2, a3⟩) (.inr (.inl ⟨q, hq, k, kq.trans (lt_succ_self _), a2, a3⟩))
        exact ⟨p', hp', e' ▸ a2, fun i hi => by rw [e', a3 i hi, c.2 i (hi.trans (lt_succ_self k))]⟩
      · have ht := (hv q hq).2.1 k kq
        obtain ⟨z, z1, z2, z3, z4, z5⟩ := trmR_ex (L := L) ht le_rfl
        obtain ⟨p', hp', e'⟩ := put z1 (.inr (.inr (.inl ⟨q, hq, k, kq, _, lt_succ_self _, z2, z3, z4, z5⟩)))
        refine ⟨p', hp', e' ▸ z2, ?_⟩
        rw [e', c.2 k (lt_succ_self k), (nm_term z1 z2).1, ht.1, z3, seq_ext (nm_exp z1 z2).1 ht.2.2.1 z4 fun i hi => z5 i (z4 ▸ hi)]
    · exact short c.1
    · exact short c.1
  · -- products
    obtain ⟨hz, H⟩ := get hp
    have done {t k' : 𝔐.N} {q i : 𝔐.N} (hq : q < len v) (hi : i < len (ent v q)) (et : t = ent (ent v q) i) (hk' : k' ≤ len (snd t)) (c : TrmR t k' (ent y p)) :
        (∃ a, a < len y ∧ (len (ent y a) = 1 ∧ (fst (ent (ent y a) 0) = fst (ent (ent y p) 0) ∧ (len (snd (ent (ent y a) 0)) = k ∧ ∀ i, i < k → ent (snd (ent (ent y a) 0)) i = ent (snd (ent (ent y p) 0)) i)))) ∧
          ∃ m, m < len y ∧ Mrk (ent (snd (ent (ent y p) 0)) k) (ent y m) := by
      subst et
      obtain rfl : k' = k + 1 := c.2.2.1.symm.trans ek
      have kt : k < len (snd (ent (ent v q) i)) := (succ_le _ _).mp hk'
      have ht := (hv q hq).2.1 i hi
      constructor
      · obtain ⟨z, z1, z2, z3, z4, z5⟩ := trmR_ex (L := L) ht kt.le
        obtain ⟨p', hp', e'⟩ := put z1 (.inr (.inr (.inl ⟨q, hq, i, hi, k, kt.trans (lt_succ_self _), z2, z3, z4, z5⟩)))
        exact ⟨p', hp', e' ▸ z2, by rw [e', z3, c.2.1], by rw [e', z4], fun i hi => by rw [e', z5 i hi, c.2.2.2 i (hi.trans (lt_succ_self k))]⟩
      · obtain ⟨z, z1, z2⟩ := mrk_ex (D := D) (L := L) (ent (snd (ent (ent v q) i)) k)
        obtain ⟨p', hp', e'⟩ := put z1 (.inr (.inr (.inr ⟨q, hq, i, hi, k, kt, z2⟩)))
        exact ⟨p', hp', by rw [e', c.2.2.2 k (lt_succ_self k)]; exact z2⟩
    rcases H with c | ⟨q, hq, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩
    · exact absurd (c.2.2.symm.trans ek) (succ_ne_zero k).symm
    · obtain rfl : k' = 1 := c.1.symm.trans e
      have q1 : 0 < len (ent v q) := (succ_le _ _).mp (by rw [zero_add]; exact (lt_succ_le _ _).mp hk')
      have t := c.2 0 zero_lt_one'
      exact done hq q1 rfl le_rfl ⟨e, by rw [t], by rw [t], fun i _ => by rw [t]⟩
    · exact done hq hi rfl ((lt_succ_le _ _).mp hk') c
    · obtain rfl : k = 0 := succ_inj _ _ (by rw [← ek, c.2.2.1, zero_add])
      obtain ⟨a, ha, a1, a2, a3⟩ := un
      exact ⟨⟨a, ha, a1, a2.trans c.2.1.symm, a3, fun i hi => absurd hi (not_lt_zero i)⟩, p, hp, by rw [c.2.2.2]; exact c⟩
  · exact put (hv q hq) (.inr (.inl ⟨q, hq, _, lt_succ_self _, rfl, fun _ _ => rfl⟩))
  · obtain ⟨hz, H⟩ := get hp
    rcases H with c | ⟨q, hq, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩ | ⟨q, hq, i, hi, k', hk', c⟩
    · exact absurd (hs.2.1.symm.trans c.2.1) (succ_ne_zero s)
    · obtain rfl : k' = 1 := c.1.symm.trans hs.1
      exact ⟨q, hq, 0, (succ_le _ _).mp (by rw [zero_add]; exact (lt_succ_le _ _).mp hk'), by rw [← c.2 0 zero_lt_one', hs.2.1]⟩
    · exact ⟨q, hq, i, hi, c.2.1.symm.trans hs.2.1⟩
    · exact absurd (hs.2.1.symm.trans c.2.1) (succ_ne_zero s)
end

/-- The bound for the number of members. -/
def hb (n b1 b2 : 𝔐.N) : 𝔐.N := pair (1 + 1 + 1) (pair n (pair b1 b2)) + 1

theorem hull_few {D L : Set 𝔐.N} (l : Lin D L) {n b1 b2 v y : 𝔐.N} (hn : len v = n) (h1 : ∀ q, q < n → len (ent v q) ≤ b1) (h2 : ∀ q, q < n → ∀ i, i < len (ent v q) → len (snd (ent (ent v q) i)) ≤ b2) (T : Tup (NmD D L) (NmL L) (len y) y)
    (H : ∀ p, p < len y → HullP v (ent y p)) : len y ≤ hb n b1 b2 := by
  subst hn
  have n1 : ¬ (0 : 𝔐.N) = 1 := zero_lt_one'.ne
  have n2 : ¬ (0 : 𝔐.N) = 1 + 1 := (succ_ne_zero 1).symm
  have n3 : ¬ (1 : 𝔐.N) = 1 + 1 := (lt_succ_self 1).ne
  have n4 : ¬ (0 : 𝔐.N) = 1 + 1 + 1 := (succ_ne_zero _).symm
  have n5 : ¬ (1 : 𝔐.N) = 1 + 1 + 1 := ((lt_succ_self 1).trans (lt_succ_self _)).ne
  have n6 : ¬ (1 + 1 : 𝔐.N) = 1 + 1 + 1 := (lt_succ_self _).ne
  let R (p z : 𝔐.N) : Prop := (z = pair 0 0 ∧ One (ent y p)) ∨ ((∃ q, q < len v ∧ ∃ k, k < len (ent v q) + 1 ∧ (z = pair 1 (pair q k) ∧ PreR (ent v q) k (ent y p))) ∨
    ((∃ q, q < len v ∧ ∃ i, i < len (ent v q) ∧ ∃ k, k < len (snd (ent (ent v q) i)) + 1 ∧ (z = pair (1 + 1) (pair q (pair i k)) ∧ TrmR (ent (ent v q) i) k (ent y p))) ∨
      ∃ q, q < len v ∧ ∃ i, i < len (ent v q) ∧ ∃ k, k < len (snd (ent (ent v q) i)) ∧ (z = pair (1 + 1 + 1) (pair q (pair i k)) ∧ Mrk (ent (snd (ent (ent v q) i)) k) (ent y p))))
  obtain ⟨r, -, -, hr⟩ := exists_seq (R := R) (by bdd [Fn0.one, sig_preR, sig_trmR, Fn0.mrk, Fn0.len, Fn0.ent, Fn0.snd]) (len y) fun p hp => by
    rcases H p hp with h | ⟨q, hq, k, hk, h⟩ | ⟨q, hq, i, hi, k, hk, h⟩ | ⟨q, hq, i, hi, k, hk, h⟩
    exacts [⟨_, .inl ⟨rfl, h⟩⟩, ⟨_, .inr (.inl ⟨q, hq, k, hk, rfl, h⟩)⟩, ⟨_, .inr (.inr (.inl ⟨q, hq, i, hi, k, hk, rfl, h⟩))⟩, ⟨_, .inr (.inr (.inr ⟨q, hq, i, hi, k, hk, rfl, h⟩))⟩]
  have o := names_lin l
  refine inj_le (r := r) (fun p hp => (lt_succ_le _ _).mpr ?_) fun p hp p' hp' e => (T.eq_iff o hp hp').mp ?_
  · rcases hr p hp with ⟨e, -⟩ | ⟨q, hq, k, hk, e, -⟩ | ⟨q, hq, i, hi, k, hk, e, -⟩ | ⟨q, hq, i, hi, k, hk, e, -⟩ <;> rw [e]
    · exact pair_mono zero_le zero_le
    · exact pair_mono ((lt_succ_self 1).trans (lt_succ_self _)).le (pair_mono hq.le ((((lt_succ_le _ _).mp hk).trans (h1 q hq)).trans (fst_le_pair _ _)))
    · exact pair_mono (lt_succ_self _).le (pair_mono hq.le (pair_mono (hi.le.trans (h1 q hq)) (((lt_succ_le _ _).mp hk).trans (h2 q hq i hi))))
    · exact pair_mono le_rfl (pair_mono hq.le (pair_mono (hi.le.trans (h1 q hq)) (hk.le.trans (h2 q hq i hi))))
  · have m := T.dom p hp; have m' := T.dom p' hp'
    rcases hr p hp with ⟨e1, h⟩ | ⟨q, hq, k, hk, e1, h⟩ | ⟨q, hq, i, hi, k, hk, e1, h⟩ | ⟨q, hq, i, hi, k, hk, e1, h⟩ <;>
    rcases hr p' hp' with ⟨e2, h'⟩ | ⟨q', hq', k', hk', e2, h'⟩ | ⟨q', hq', i', hi', k', hk', e2, h'⟩ | ⟨q', hq', i', hi', k', hk', e2, h'⟩ <;>
    (have e3 := pair_inj (e1.symm.trans (e.trans e2)))
    · exact one_uniq m m' h h'
    · exact absurd e3.1 n1
    · exact absurd e3.1 n2
    · exact absurd e3.1 n4
    · exact absurd e3.1.symm n1
    · obtain ⟨rfl, rfl⟩ := pair_inj e3.2
      exact seq_ext m.1 m'.1 (h.1.trans h'.1.symm) fun i hi => (h.2 i (h.1 ▸ hi)).trans (h'.2 i (h.1 ▸ hi)).symm
    · exact absurd e3.1 n3
    · exact absurd e3.1 n5
    · exact absurd e3.1.symm n2
    · exact absurd e3.1.symm n3
    · obtain ⟨rfl, e4⟩ := pair_inj e3.2; obtain ⟨rfl, rfl⟩ := pair_inj e4; exact trmR_uniq m m' h h'
    · exact absurd e3.1 n6
    · exact absurd e3.1.symm n4
    · exact absurd e3.1.symm n5
    · exact absurd e3.1.symm n6
    · obtain ⟨rfl, e4⟩ := pair_inj e3.2; obtain ⟨rfl, rfl⟩ := pair_inj e4; exact mrk_uniq m m' h h'

/-- The bound for data with at most K places. -/
def fb (K w : 𝔐.N) : 𝔐.N := mkD K w w w w w w w + 1
theorem few_le {K w : 𝔐.N} (C : Cert (tri K K K + 1) (1 + 1) w) {E : 𝔐.N} (A : AxD E) (h : fst E ≤ K) : E < fb K w := by
  obtain ⟨-, e, ⟨c1, c2, c3, c4, c5, c6, c7⟩, -⟩ := A.1
  have bd {s : 𝔐.N} (c : Chr (fst E) s) : s ≤ w := by
    refine (C.bd c.1 (c.2.1.le.trans (add_le_add (pair_mono h (pair_mono h h)) le_rfl)) fun i hi => ?_).le
    rcases c.2.2 i hi with q | ⟨q, -⟩
    · rw [q]; exact (zero_lt_one').trans (lt_succ_self _)
    · rw [q]; exact lt_succ_self _
  refine (lt_succ_le _ _).mpr ?_
  rw [e]
  exact pair_mono h (pair_mono (bd c1) (pair_mono (bd c2) (pair_mono (bd c3) (pair_mono (bd c4) (pair_mono (bd c5) (pair_mono (bd c6) (bd c7)))))))

end LogicUnity.CrossRepo.WeakBase.Clr

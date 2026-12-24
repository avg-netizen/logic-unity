import LogicUnity.CrossRepo.RoadWeakBaseRetOne
import LogicUnity.CrossRepo.RoadWeakBaseCltRec
import LogicUnity.CrossRepo.RoadWeakBaseCltOcc

/-!
# WEAK BASE: the restriction theorem at the level of the closed sets of names with sums and marks

In every model of RCA₀. The names over an order (D, L) are the names `NmD D L` of the calculus with order, sums and marks; a term is a seed or "no seed" with a list of marks. `Pat D L y`: y lists a closed set of names.

* `hull_own`, `hull_min`: the least closed set that contains the points of a tuple s consists of 0, 1, the beginnings of the points, the beginnings of their terms, and the marks that occur.
* `Hl D L s y`: y is the least closed set that contains the points of s. **`Tyc D L s t`**: t is the type of s: the datum of this closed set and the places of the points. `tyc_ex`, `tyc_uniq`. `tyc_copy`: the points at the same places of a copy have the same type.
* **`ResC 𝔐 m`**: the restriction theorem for m points: for each set Θ of types there is a finite list T of elements of Θ such that over every well-order the minimal tuples with a type in Θ are the least tuples of the types in T, and below each tuple with a type in Θ there is one of these.
* **`resC_of_good`**: good pairs for m-tuples of names over ω give `ResC 𝔐 m`, for each m ≥ 1 of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The least closed set of a tuple -/

section
variable {D L : Set 𝔐.N} (l : Lin D L) {v : 𝔐.N} (hv : ∀ q, q < len v → ent v q ∈ NmD D L)
include l hv

theorem hull_own (v0 : ∃ q, q < len v) : ∃ y, Pat D L y ∧ (∀ q, q < len v → ∃ p, p < len y ∧ ent y p = ent v q) ∧ ∀ p, p < len y → HullP v (ent y p) := by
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
  refine ⟨y, ⟨T, nil, un, fun p hp k _ ek => ?_, fun p hp e k _ ek => ?_⟩, fun q hq => ?_, fun p hp => (get hp).2⟩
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
end

section
variable {D L : Set 𝔐.N} (l : Lin D L) {y : 𝔐.N} (hy : Pat D L y)
include l hy

/-- With a name, a closed set contains its beginnings. -/
theorem occ_pre : ∀ p, p < len y → ∀ k, k < len (ent y p) + 1 → ∃ q, q < len y ∧ PreR (ent y p) k (ent y q) := by
  refine strong1 (by bdd [sig_preR, Fn0.len, Fn0.ent]) fun p ih hp k hk => ?_
  rcases ((lt_succ_le _ _).mp hk).eq_or_lt with e | h
  · exact ⟨p, hp, e.symm, fun _ _ => rfl⟩
  obtain ⟨n, en⟩ := (zero_or_succ (len (ent y p))).resolve_left fun e => not_lt_zero k (e ▸ h)
  obtain ⟨⟨a, ha, a1, a2⟩, -⟩ := hy.2.sum p hp n (en ▸ lt_succ_self n) en
  have ap := (hy.1.lt_iff (names_lin l) ha hp).mp (lexL.mpr (lexS_prefix en a1 a2))
  obtain ⟨q, hq, q1, q2⟩ := ih a ap ha k (by rw [a1, ← en]; exact h)
  exact ⟨q, hq, q1, fun i hi => (q2 i hi).trans (a2 i (hi.trans_le ((lt_succ_le _ _).mp (en ▸ h))))⟩

/-- With a term, a closed set contains its beginnings. -/
theorem occ_trm : ∀ p, p < len y → len (ent y p) = 1 → ∀ k, k < len (snd (ent (ent y p) 0)) + 1 → ∃ q, q < len y ∧ TrmR (ent (ent y p) 0) k (ent y q) := by
  refine strong1 (by bdd [sig_trmR, Fn0.len, Fn0.ent, Fn0.snd]) fun p ih hp e1 k hk => ?_
  rcases ((lt_succ_le _ _).mp hk).eq_or_lt with e | h
  · exact ⟨p, hp, e1, rfl, e.symm, fun _ _ => rfl⟩
  obtain ⟨n, en⟩ := (zero_or_succ (len (snd (ent (ent y p) 0)))).resolve_left fun e => not_lt_zero k (e ▸ h)
  obtain ⟨⟨a, ha, a1, a2, a3, a4⟩, -⟩ := hy.2.mul p hp e1 n (en ▸ lt_succ_self n) en
  have ap : a < p := (hy.1.lt_iff (names_lin l) ha hp).mp (lexL.mpr ((lexS_one a1 e1).mpr (tl_iff.mpr (.inr ⟨a2, lexL.mpr (lexS_prefix en a3 a4)⟩))))
  obtain ⟨q, hq, q0, q1, q2, q3⟩ := ih a ap ha a1 k (by rw [a3, ← en]; exact h)
  exact ⟨q, hq, q0, q1.trans a2, q2, fun i hi => (q3 i hi).trans (a4 i (hi.trans_le ((lt_succ_le _ _).mp (en ▸ h))))⟩

/-- **A closed set that contains the points of v contains the names of `HullP v`.** -/
theorem hull_min {v : 𝔐.N} (has : Has y v) {z : 𝔐.N} (hz : z ∈ NmD D L) (h : HullP v z) : ∃ p, p < len y ∧ ent y p = z := by
  have mem {p : 𝔐.N} (hp : p < len y) : ent y p ∈ NmD D L := hy.1.dom p hp
  rcases h with h | ⟨q, hq, k, hk, h⟩ | ⟨q, hq, i, hi, k, hk, h⟩ | ⟨q, hq, i, hi, k, hk, h⟩
  · obtain ⟨p, hp, o⟩ := hy.2.one
    exact ⟨p, hp, one_uniq (mem hp) hz o h⟩
  · obtain ⟨p, hp, e⟩ := has q hq
    obtain ⟨r, hr, r1, r2⟩ := occ_pre l hy p hp k (e.symm ▸ hk)
    exact ⟨r, hr, seq_ext (mem hr).1 hz.1 (r1.trans h.1.symm) fun i hi => by have hi := r1 ▸ hi; rw [r2 i hi, h.2 i hi, e]⟩
  all_goals
    obtain ⟨p, hp, e⟩ := has q hq
    obtain ⟨p', hp', e1, e2⟩ := occ_term l hy p hp i (e.symm ▸ hi)
    rw [e] at e2
  · obtain ⟨r, hr, k'⟩ := occ_trm l hy p' hp' e1 k (e2.symm ▸ hk)
    exact ⟨r, hr, trmR_uniq (mem hr) hz (e2 ▸ k') h⟩
  · obtain ⟨r, hr, k'⟩ := (occ_seed l hy p' hp' e1).1 k (e2.symm ▸ hk)
    exact ⟨r, hr, mrk_uniq (mem hr) hz (e2 ▸ k') h⟩
end

/-- **y is the least closed set of names that contains the points of s.** -/
def Hl (D L : Set 𝔐.N) (s y : 𝔐.N) : Prop := (Pat D L y ∧ Has y s) ∧ ∀ y', Pat D L y' → Has y' s → ∀ p, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p
/-- **t is the type of the tuple s of names**: the datum of its closed set, and the places of the points. -/
def Tyc (D L : Set 𝔐.N) (s t : 𝔐.N) : Prop := ∃ y, Hl D L s y ∧ (t = pair (fst t) (snd t) ∧ (AxD (fst t) ∧ CopD D L (fst t) y) ∧ Plc y s (snd t))
/-- s is an m-tuple of names over (D, L). -/
def Ptn (D L : Set 𝔐.N) (m s : 𝔐.N) : Prop := Pts (TD D) (TL L) m s

section
variable {D L : Set 𝔐.N} (l : Lin D L) {m s : 𝔐.N}
include l

theorem hl_iff (m0 : 0 < m) (hs : Ptn D L m s) {y : 𝔐.N} : Hl D L s y ↔ (Pat D L y ∧ Has y s) ∧ ∀ p, p < len y → HullP s (ent y p) := by
  have hs' : ∀ q, q < len s → ent s q ∈ NmD D L := fun q hq => hs.2.2 q (hs.2.1 ▸ hq)
  refine and_congr_right fun ⟨h1, h2⟩ => ⟨fun h p hp => ?_, fun h y' k1 k2 p hp => hull_min l k1 k2 (h1.1.dom p hp) (h p hp)⟩
  obtain ⟨y', k1, k2, k3⟩ := hull_own l hs' ⟨0, hs.2.1.symm ▸ m0⟩
  obtain ⟨q, hq, e⟩ := h y' k1 k2 p hp
  exact e ▸ k3 q hq

theorem hl_ex (m0 : 0 < m) (hs : Ptn D L m s) : ∃ y, Hl D L s y := by
  have hs' : ∀ q, q < len s → ent s q ∈ NmD D L := fun q hq => hs.2.2 q (hs.2.1 ▸ hq)
  obtain ⟨y, k1, k2, k3⟩ := hull_own l hs' ⟨0, hs.2.1.symm ▸ m0⟩
  exact ⟨y, (hl_iff l m0 hs).mpr ⟨⟨k1, k2⟩, k3⟩⟩

theorem plc_ex {y : 𝔐.N} (h : Has y s) : ∃ σ, Plc y s σ := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_seq (R := fun i p => p < len y ∧ ent y p = ent s i) (by bdd [Fn0.ent]) (len s) h
  exact ⟨σ, h1, h2, h3⟩

/-- **Every tuple has a type.** -/
theorem tyc_ex (m0 : 0 < m) (hs : Ptn D L m s) : ∃ t, Tyc D L s t := by
  obtain ⟨y, hy⟩ := hl_ex l m0 hs
  obtain ⟨E, h1, -⟩ := ax_of_closed l hy.1.1
  obtain ⟨σ, h2⟩ := plc_ex l hy.1.2
  exact ⟨pair E σ, y, hy, by rw [fst_pair, snd_pair], by rwa [fst_pair], by rwa [snd_pair]⟩

/-- **The type is unique.** -/
theorem tyc_uniq {t t' : 𝔐.N} (h : Tyc D L s t) (h' : Tyc D L s t') : t = t' := by
  obtain ⟨y, a, e, b, c⟩ := h; obtain ⟨y', a', e', b', c'⟩ := h'
  have ln := b.2.1.len; have ln' := b'.2.1.len
  obtain ⟨u1, rfl⟩ := uniq_names l b.1.1 b'.1.1 b.2 b'.2 fun z => by
    rw [← ln, ← ln']
    constructor
    · rintro ⟨i, hi, rfl⟩; exact a.2 y' a'.1.1 a'.1.2 i hi
    · rintro ⟨i, hi, rfl⟩; exact a'.2 y a.1.1 a.1.2 i hi
  rw [e, e', u1]
  refine congrArg _ (seq_ext c.1 c'.1 (c.2.1.trans c'.2.1.symm) fun i hi => ?_)
  have hi := c.2.1 ▸ hi
  obtain ⟨p1, p2⟩ := c.2.2 i hi; obtain ⟨q1, q2⟩ := c'.2.2 i hi
  exact (a.1.1.1.eq_iff (names_lin l) p1 q1).mp (p2.trans q2.symm)
end

/-! ### The same type along a copy -/

section
variable {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L')

/-- Renaming keeps `HullP`. -/
theorem hull_nr {S M : 𝔐.N → 𝔐.N → Prop} (kS : PI L L' S) (kM : PI (NLt 𝔐) (NLt 𝔐) M) {s ρ z z' : 𝔐.N} (e : len ρ = len s) (R : ∀ q, q < len s → NR S M (ent s q) (ent ρ q)) (r : NR S M z z') (h : HullP s z) : HullP ρ z' := by
  have kT := kS.term kM
  -- the marks at the same places of a term
  have mk {q i : 𝔐.N} (hq : q < len s) (hi : i < len (ent s q)) := (R q hq).2.2.2 i hi
  rcases h with h | ⟨q, hq, k, hk, h1, h2⟩ | ⟨q, hq, i, hi, k, hk, h0, h1, h2, h3⟩ | ⟨q, hq, i, hi, k, hk, h⟩
  · exact .inl (r.one h)
  · refine .inr (.inl ⟨q, e.symm ▸ hq, k, (R q hq).2.2.1 ▸ hk, r.2.2.1.symm.trans h1, fun i hi => ?_⟩)
    exact (kT _ _ _ _ (r.2.2.2 i (h1.symm ▸ hi)) (mk hq (hi.trans_le ((lt_succ_le _ _).mp hk)))).2.mp (h2 i hi)
  · have t := mk hq hi
    have f := r.first h0
    refine .inr (.inr (.inl ⟨q, e.symm ▸ hq, i, (R q hq).2.2.1 ▸ hi, k, t.2.2.2.2.2.1 ▸ hk, r.2.2.1.symm.trans h0, TR.fst_eq kS f t h1, f.2.2.2.2.2.1.symm.trans h2, fun j hj => ?_⟩))
    exact (kM _ _ _ _ (f.2.2.2.2.2.2 j (h2.symm ▸ hj)) (t.2.2.2.2.2.2 j (hj.trans_le ((lt_succ_le _ _).mp hk)))).2.mp (h3 j hj)
  · have t := mk hq hi
    obtain ⟨j, j1, j2⟩ := r.mrk h
    refine .inr (.inr (.inr ⟨q, e.symm ▸ hq, i, (R q hq).2.2.1 ▸ hi, k, t.2.2.2.2.2.1 ▸ hk, ?_⟩))
    exact (kM _ _ _ _ j2 (t.2.2.2.2.2.2 k hk)).2.mp rfl ▸ j1

include l l'
/-- The points at the places σ of a copy d. -/
theorem at_ex {d σ m E : 𝔐.N} (hd : CopD D' L' E d) (h : ∀ i, i < m → ent σ i < fst E) : ∃ ρ, Ptn D' L' m ρ ∧ ∀ i, i < m → ent ρ i = ent d (ent σ i) := by
  obtain ⟨ρ, h1, h2, h3⟩ := seq_fn (g := fun i => ent d (ent σ i)) (by bdd [Fn0.ent]) m
  exact ⟨ρ, ⟨h1, h2, fun i hi => h3 i hi ▸ hd.1.dom _ (h i hi)⟩, h3⟩

/-- The closed set of the points at the same places of a copy is the copy. -/
theorem copy_hl {m s t y d ρ : 𝔐.N} (m0 : 0 < m) (hs : Ptn D L m s) (a : Hl D L s y) (A : AxD (fst t)) (c : CopD D L (fst t) y) (g : Plc y s (snd t)) (hd : CopD D' L' (fst t) d) (hρ : Ptn D' L' m ρ)
    (e : ∀ i, i < m → ent ρ i = ent d (ent (snd t) i)) : Hl D' L' ρ d ∧ Plc d ρ (snd t) := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := (hl_iff l m0 hs).mp a
  have C := (copD_iff c).mp hd
  have R := copy_ren l l' a1 C
  have n1 := c.1.len; have n2 := hd.1.len
  obtain ⟨kM, -⟩ := C.mark_ok l l' a1.1 a1.2.one
  have pl {i : 𝔐.N} (hi : i < m) := g.2.2 i (hs.2.1.symm ▸ hi)
  have g' : Plc d ρ (snd t) := by
    refine ⟨g.1, g.2.1.trans (hs.2.1.trans hρ.2.1.symm), fun i hi => ?_⟩
    have hi := hρ.2.1 ▸ hi
    exact ⟨n2.trans n1.symm ▸ (pl hi).1, (e i hi).symm⟩
  refine ⟨(hl_iff l' m0 hρ).mpr ⟨⟨copD_closed l' A hd, fun i hi => ⟨_, g'.2.2 i hi⟩⟩, fun p hp => ?_⟩, g'⟩
  have hp : p < len y := n1.symm ▸ n2 ▸ hp
  refine hull_nr (C.seed_PI l l' a1.1) kM (hρ.2.1.trans hs.2.1.symm) (fun q hq => ?_) (R p hp) (a3 p hp)
  have hq := hs.2.1 ▸ hq
  rw [e q hq, ← (pl hq).2]; exact R _ (pl hq).1

/-- **The points at the same places of a copy have the same type.** -/
theorem tyc_copy {m s t d ρ : 𝔐.N} (m0 : 0 < m) (hs : Ptn D L m s) (h : Tyc D L s t) (hd : CopD D' L' (fst t) d) (hρ : Ptn D' L' m ρ) (e : ∀ i, i < m → ent ρ i = ent d (ent (snd t) i)) : Tyc D' L' ρ t := by
  obtain ⟨y, a, b, ⟨A, c⟩, g⟩ := h
  obtain ⟨h1, h2⟩ := copy_hl l l' m0 hs a A c g hd hρ e
  exact ⟨d, h1, b, ⟨A, hd⟩, h2⟩
end

end LogicUnity.CrossRepo.WeakBase.Ret

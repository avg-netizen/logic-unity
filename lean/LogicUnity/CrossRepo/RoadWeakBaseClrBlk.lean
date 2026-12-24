import LogicUnity.CrossRepo.RoadWeakBaseClrDio

/-!
# WEAK BASE: one term less often, in nonincreasing lists

`Blk L s t p v`: in the nonincreasing list s the first p entries are above t, the next v are t, the others are below t. `Del s p w δ s'`: s' is s without δ entries after the place p + w.
Let several lists be given, and let v be changed to w for one t, in each list, in such a way that equal, smaller numbers and sums stay (`w` may be 0). Then for the lists:

* `del_lt`: the order stays, * `del_le`: no list becomes larger, * `del_add`: sums a + b = c stay.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

structure Blk (L : Set 𝔐.N) (s t p v : 𝔐.N) : Prop where
  le : p + v ≤ len s
  up : ∀ i, i < p → Less L t (ent s i)
  eq : ∀ i, i < p + v → p ≤ i → ent s i = t
  dn : ∀ i, i < len s → p + v ≤ i → Less L (ent s i) t
structure Del (s p w δ s' : 𝔐.N) : Prop where
  seq : IsSeq s'
  len : WeakBase.len s = WeakBase.len s' + δ
  lo : ∀ i, i < p + w → ent s' i = ent s i
  hi : ∀ i, i < WeakBase.len s' → p + w ≤ i → ent s' i = ent s (i + δ)

theorem sig_blk {L : Set 𝔐.N} (hL : L ∈ 𝔐.sets) {n : ℕ} {a b c d : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => Blk L (a v) (b v) (c v) (d v) := by
  refine Sig0.app4 (P := Blk L) ?_ ha hb hc hd
  refine Sig0.of_iff (P := fun v : Fin 4 → 𝔐.N => v 2 + v 3 ≤ len (v 0) ∧ (∀ i, i < v 2 → Less L (v 1) (ent (v 0) i)) ∧ (∀ i, i < v 2 + v 3 → v 2 ≤ i → ent (v 0) i = v 1) ∧ ∀ i, i < len (v 0) → v 2 + v 3 ≤ i → Less L (ent (v 0) i) (v 1))
    (by bdd [Fn0.less hL, Fn0.len, Fn0.ent]) fun v => ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
theorem sig_del {n : ℕ} {a b c d e : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) (he : Fn0 e) : Sig0 𝔐 fun v => Del (a v) (b v) (c v) (d v) (e v) :=
  Sig0.of_iff (P := fun v => IsSeq (e v) ∧ len (a v) = len (e v) + d v ∧ (∀ i, i < b v + c v → ent (e v) i = ent (a v) i) ∧ ∀ i, i < len (e v) → b v + c v ≤ i → ent (e v) i = ent (a v) (i + d v))
    (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent, ha.up_pre, hb.up_pre, hc.up_pre, hd.up_pre, he.up_pre]) fun v => ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

section
variable {D L : Set 𝔐.N} (l : Lin D L) {t : 𝔐.N} (ht : t ∈ D)
include l ht

theorem blk_ex {s : 𝔐.N} (hs : s ∈ Pw D L) : ∃ p v, Blk L s t p v := by
  have hL := l.graph
  obtain ⟨p, hp, mp⟩ := sig_least (P := fun k => k = len s ∨ (k < len s ∧ ¬ Less L t (ent s k))) (Sig0.sig1 (by bdd [Fn0.less hL, Fn0.len, Fn0.ent])) (.inl rfl)
  obtain ⟨q, hq, mq⟩ := sig_least (P := fun k => k = len s ∨ (k < len s ∧ Less L (ent s k) t)) (Sig0.sig1 (by bdd [Fn0.less hL, Fn0.len, Fn0.ent])) (.inl rfl)
  have pl : p ≤ len s := hp.elim le_of_eq fun h => h.1.le
  have ql : q ≤ len s := hq.elim le_of_eq fun h => h.1.le
  have pq : p ≤ q := by
    rcases hq with e | ⟨h1, h2⟩
    · exact e ▸ pl
    · exact not_lt.mp fun c => mp q c (.inr ⟨h1, l.asymm (hs.2.1 q h1) ht h2⟩)
  obtain ⟨v, rfl⟩ := (RCA0.le_iff _ _).mp pq
  have up (i) (hi : i < p) : Less L t (ent s i) := by by_contra c; exact mp i hi (.inr ⟨hi.trans_le pl, c⟩)
  refine ⟨p, v, ql, up, fun i hi hpi => ?_, fun i hi hqi => ?_⟩
  · have il := hi.trans_le ql
    have n1 : ¬ Less L (ent s i) t := fun c => mq i hi (.inr ⟨il, c⟩)
    have n2 : ¬ Less L t (ent s i) := by
      rcases hp with e | ⟨h1, h2⟩
      · exact absurd (hpi.trans_lt il) (e ▸ RCA0.irrefl _)
      · intro c
        rcases hpi.lt_or_eq with k | rfl
        · have n3 := hs.2.2 i il p k
          rcases l.tot _ _ (hs.2.1 p h1) (hs.2.1 i il) with z | z | z
          exacts [n3 z, h2 (z ▸ c), h2 (l.tr _ _ _ ht (hs.2.1 i il) (hs.2.1 p h1) c z)]
        · exact h2 c
    rcases l.tot _ _ (hs.2.1 i il) ht with z | z | z
    exacts [absurd z n1, z, absurd z n2]
  · rcases hq with e | ⟨h1, h2⟩
    · exact absurd (hqi.trans_lt hi) (e ▸ RCA0.irrefl _)
    · rcases hqi.lt_or_eq with k | rfl
      · rcases l.tot _ _ (hs.2.1 i hi) (hs.2.1 _ h1) with z | z | z
        exacts [l.tr _ _ _ (hs.2.1 i hi) (hs.2.1 _ h1) ht z h2, z ▸ h2, absurd z (hs.2.2 i hi _ k)]
      · exact h2

section
variable {s p v : 𝔐.N} (hs : s ∈ Pw D L) (h : Blk L s t p v)
include hs h
/-- Where an entry stands is read off its order with t. -/
theorem Blk.i_up {i : 𝔐.N} (hi : i < len s) (k : Less L t (ent s i)) : i < p := by
  by_contra c
  rcases lt_or_ge i (p + v) with q | q
  · rw [h.eq i q (not_lt.mp c)] at k; exact l.irr _ ht k
  · exact l.asymm ht (hs.2.1 i hi) k (h.dn i hi q)
theorem Blk.i_eq {i : 𝔐.N} (hi : i < len s) (k : ent s i = t) : p ≤ i ∧ i < p + v :=
  ⟨not_lt.mp fun c => l.irr _ ht (by have := h.up i c; rwa [k] at this), not_le.mp fun c => l.irr _ ht (by have := h.dn i hi c; rwa [k] at this)⟩
theorem Blk.i_dn {i : 𝔐.N} (hi : i < len s) (k : Less L (ent s i) t) : p + v ≤ i := by
  by_contra c
  have c := not_le.mp c
  rcases lt_or_ge i p with q | q
  · exact l.asymm ht (hs.2.1 i hi) (h.up i q) k
  · rw [h.eq i c q] at k; exact l.irr _ ht k
end

theorem Blk.uniq {s p v p' v' : 𝔐.N} (hs : s ∈ Pw D L) (h : Blk L s t p v) (k : Blk L s t p' v') : p = p' ∧ v = v' := by
  have key {p v p' v' : 𝔐.N} (h : Blk L s t p v) (k : Blk L s t p' v') : p ≤ p' ∧ p + v ≤ p' + v' := by
    constructor
    · by_contra c
      have c := not_le.mp c
      exact RCA0.irrefl _ (Blk.i_up l ht hs k (c.trans_le (le_self_add.trans h.le)) (h.up _ c))
    · by_contra c
      have c := not_le.mp c
      have il := c.trans_le h.le
      rcases lt_or_ge (p' + v') p with q | q
      · exact absurd (Blk.i_up l ht hs k il (h.up _ q)) (not_lt.mpr le_self_add)
      · exact absurd (Blk.i_eq l ht hs k il (h.eq _ c q)).2 (RCA0.irrefl _)
  obtain ⟨a1, a2⟩ := key h k
  obtain ⟨b1, b2⟩ := key k h
  obtain rfl := le_antisymm a1 b1
  exact ⟨rfl, RCA0.cancel _ _ _ (le_antisymm a2 b2)⟩

section
variable {s p w δ s' : 𝔐.N}
omit l ht in
theorem del_ex (s p w δ : 𝔐.N) (h : p + (w + δ) ≤ len s) : ∃ s', Del s p w δ s' := by
  obtain ⟨r, e⟩ := (RCA0.le_iff _ _).mp h
  obtain ⟨s', h1, h2, h3⟩ := exists_seq (R := fun i y => (i < p + w ∧ y = ent s i) ∨ (p + w ≤ i ∧ y = ent s (i + δ))) (by bdd [Fn0.ent]) (p + w + r) fun i _ => by
    rcases lt_or_ge i (p + w) with q | q
    exacts [⟨_, .inl ⟨q, rfl⟩⟩, ⟨_, .inr ⟨q, rfl⟩⟩]
  exact ⟨s', h1, by rw [h2, e]; ring, fun i hi => ((h3 i (hi.trans_le le_self_add)).resolve_right fun q => absurd hi (not_lt.mpr q.1)).2, fun i hi k => ((h3 i (h2 ▸ hi)).resolve_left fun q => absurd q.1 (not_lt.mpr k)).2⟩

variable (hs : s ∈ Pw D L) (h : Blk L s t p (w + δ)) (d : Del s p w δ s')
include h d
omit l ht in
theorem del_len : p + w ≤ len s' := by
  have := h.le; rw [d.len, show p + (w + δ) = p + w + δ by ring] at this
  exact le_of_add_le_add_right this
/-- Every entry of s' is an entry of s, at the same place or δ further. -/
theorem del_ent {i : 𝔐.N} (hi : i < len s') : i < len s ∧ i + δ < len s ∧ ((i < p + w ∧ ent s' i = ent s i) ∨ (p + w ≤ i ∧ ent s' i = ent s (i + δ) ∧ Less L (ent s' i) t)) := by
  have h1 : i + δ < len s := by rw [d.len]; exact add_lt_add_left hi δ
  refine ⟨le_self_add.trans_lt h1, h1, ?_⟩
  rcases lt_or_ge i (p + w) with q | q
  · exact .inl ⟨q, d.lo i q⟩
  · refine .inr ⟨q, d.hi i hi q, ?_⟩
    rw [d.hi i hi q]
    exact h.dn _ h1 (by rw [show p + (w + δ) = p + w + δ by ring]; exact add_le_add q le_rfl)
include hs
theorem del_mem : s' ∈ Pw D L := by
  refine ⟨d.seq, fun i hi => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨a, b, ⟨-, e⟩ | ⟨-, e, -⟩⟩ := del_ent l ht h d hi <;> rw [e]
    exacts [hs.2.1 _ a, hs.2.1 _ b]
  · obtain ⟨a, b, H⟩ := del_ent l ht h d hi
    rcases H with ⟨q, e⟩ | ⟨q, e, -⟩ <;> rcases lt_or_ge j (p + w) with c | c
    · rw [e, d.lo j c]; exact hs.2.2 i a j hj
    · exact absurd (c.trans_lt hj) (not_lt.mpr q.le)
    · rw [e, d.lo j c]; exact hs.2.2 _ b j (hj.trans_le le_self_add)
    · rw [e, d.hi j (hj.trans hi) c]; exact hs.2.2 _ b _ (add_lt_add_left hj δ)
theorem del_blk : Blk L s' t p w where
  le := del_len h d
  up i hi := by rw [d.lo i (hi.trans_le le_self_add)]; exact h.up i hi
  eq i hi k := by rw [d.lo i hi]; exact h.eq i (hi.trans_le (by rw [show p + (w + δ) = p + w + δ by ring]; exact le_self_add)) k
  dn i hi k := ((del_ent l ht h d hi).2.2.resolve_left fun q => absurd q.1 (not_lt.mpr k)).2.2
/-- **The list does not become larger.** -/
theorem del_le : ¬ Less (LexL L) s s' := by
  intro z
  obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp z
  obtain ⟨a, b, H⟩ := del_ent l ht h d k1
  rcases k4 with rfl | ⟨-, k4⟩
  · exact RCA0.irrefl _ a
  · rcases H with ⟨-, e⟩ | ⟨-, e, -⟩
    · rw [e] at k4; exact l.irr _ (hs.2.1 _ a) k4
    · rw [e] at k4
      rcases (le_self_add : k ≤ k + δ).lt_or_eq with q | q
      · exact hs.2.2 _ b k q k4
      · rw [← q] at k4; exact l.irr _ (hs.2.1 _ a) k4
end

/-- **The order stays.** -/
theorem del_lt {a b pa pb wa wb da db a' b' : 𝔐.N} (ha : a ∈ Pw D L) (hb : b ∈ Pw D L) (Ba : Blk L a t pa (wa + da)) (Bb : Blk L b t pb (wb + db)) (da' : Del a pa wa da a') (db' : Del b pb wb db b')
    (E : wa + da = wb + db → wa = wb) (W : pa = pb → wa + da < wb + db → (∀ i, i < pa → ent a i = ent b i) → wa < wb) (lt : Less (LexL L) a b) : Less (LexL L) a' b' := by
  obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp lt
  have ha' := del_mem l ht ha Ba da'
  have Ba' := del_blk l ht ha Ba da'
  have la := del_len Ba da'
  have lb := del_len Bb db'
  refine lexL.mpr ?_
  rcases lt_or_ge k pb with c | c
  · -- the difference is above t
    have up := Bb.up k c
    have kp : k ≤ pa := not_lt.mp fun q => by
      have q1 := q.trans_le k2
      have := Blk.i_up l ht ha Ba q1 (by rw [k3 _ q]; exact Bb.up _ (q.trans c))
      exact RCA0.irrefl _ this
    have kb : k < pb + wb := c.trans_le le_self_add
    refine ⟨k, kb.trans_le lb, kp.trans (le_self_add.trans la), fun i hi => ?_, ?_⟩
    · rw [da'.lo i (hi.trans_le (kp.trans le_self_add)), db'.lo i (hi.trans kb)]; exact k3 i hi
    · rcases kp.lt_or_eq with q | rfl
      · have q1 := q.trans_le (le_self_add.trans Ba.le)
        refine .inr ⟨q.trans_le (le_self_add.trans la), ?_⟩
        rw [da'.lo k (q.trans_le le_self_add), db'.lo k kb]
        exact (k4.resolve_left q1.ne).2
      · rcases (le_self_add.trans la).lt_or_eq with q | q
        · refine .inr ⟨q, ?_⟩
          rw [db'.lo k kb]
          have hk := ha'.2.1 k q
          rcases l.tot _ _ hk ht with z | z | z
          · exact l.tr _ _ _ hk ht (hb.2.1 k k1) z up
          · rw [z]; exact up
          · exact absurd (Blk.i_up l ht ha' Ba' q z) (RCA0.irrefl _)
        · exact .inl q
  · -- both lists have the same entries above t
    have bk : ∀ {i}, i < k → i < len b := fun hi => hi.trans k1
    have ek : ¬ Less L t (ent b k) := fun z => absurd (Blk.i_up l ht hb Bb k1 z) (not_lt.mpr c)
    -- in both cases a k (if it exists) is below t
    have ak (q : k < len a) : Less L (ent a k) t := by
      have q4 := (k4.resolve_left q.ne).2
      rcases l.tot _ _ (hb.2.1 k k1) ht with z | z | z
      exacts [l.tr _ _ _ (ha.2.1 k q) (hb.2.1 k k1) ht q4 z, z ▸ q4, absurd z ek]
    have pp : pa = pb := by
      refine le_antisymm (not_lt.mp fun q => ?_) (not_lt.mp fun q => ?_)
      · rcases c.lt_or_eq with r | r
        · have := Ba.up pb q; rw [k3 pb r] at this
          exact absurd (Blk.i_up l ht hb Bb (r.trans k1) this) (RCA0.irrefl _)
        · have ql : pb < len a := q.trans_le (le_self_add.trans Ba.le)
          exact l.asymm ht (ha.2.1 _ ql) (Ba.up pb q) (r ▸ ak (r ▸ ql))
      · have q1 := q.trans_le c
        have := Bb.up pa q; rw [← k3 pa q1] at this
        exact absurd (Blk.i_up l ht ha Ba (q1.trans_le k2) this) (RCA0.irrefl _)
    subst pp
    have pre (i) (hi : i < pa) : ent a i = ent b i := k3 i (hi.trans_le c)
    -- a has no t at the place k or later
    have av : pa + (wa + da) ≤ k := not_lt.mp fun q => by
      have ql := q.trans_le Ba.le
      have := ak ql; rw [Ba.eq k q c] at this; exact l.irr _ ht this
    rcases lt_or_ge k (pa + (wb + db)) with q | q
    · -- the difference is t
      have va : k = pa + (wa + da) := by
        refine le_antisymm (not_lt.mp fun r => ?_) av
        have := Blk.i_eq l ht ha Ba (r.trans_le k2) (by rw [k3 _ r]; exact Bb.eq _ (r.trans q) le_self_add)
        exact RCA0.irrefl _ this.2
      have ww := W rfl (lt_of_add_lt_add_left (va ▸ q)) pre
      have q' : pa + wa < pa + wb := add_lt_add_right ww _
      refine ⟨pa + wa, q'.trans_le lb, la, fun i hi => ?_, ?_⟩
      · rw [da'.lo i hi, db'.lo i (hi.trans q')]
        exact k3 i (hi.trans_le (va ▸ by rw [show pa + (wa + da) = pa + wa + da by ring]; exact le_self_add))
      · rcases la.lt_or_eq with r | r
        · refine .inr ⟨r, ?_⟩
          rw [(del_blk l ht hb Bb db').eq _ q' le_self_add]
          exact Ba'.dn _ r le_rfl
        · exact .inl r
    · -- the difference is below t
      have vv : wa + da = wb + db := by
        refine RCA0.cancel pa _ _ (le_antisymm (not_lt.mp fun r => ?_) (not_lt.mp fun r => ?_))
        · have r1 := r.trans_le av
          have := Ba.eq _ r le_self_add; rw [k3 _ r1] at this
          exact absurd (Blk.i_eq l ht hb Bb (r1.trans k1) this).2 (RCA0.irrefl _)
        · have r1 := r.trans_le q
          have := Bb.eq _ r le_self_add; rw [← k3 _ r1] at this
          exact absurd (Blk.i_eq l ht ha Ba (r1.trans_le k2) this).2 (RCA0.irrefl _)
      obtain rfl := E vv
      obtain rfl := RCA0.cancel _ _ _ vv
      rw [show pa + (wa + da) = pa + wa + da by ring] at q
      obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp q
      have ej : pa + wa + da + j = pa + wa + j + da := by ring
      have pj : pa + wa ≤ pa + wa + j := le_self_add
      rw [ej] at k1 k2 k4
      have j1 : pa + wa + j < len b' := by rw [db'.len] at k1; exact lt_of_add_lt_add_right k1
      have j2 : pa + wa + j ≤ len a' := by rw [da'.len] at k2; exact le_of_add_le_add_right k2
      refine ⟨pa + wa + j, j1, j2, fun i hi => ?_, ?_⟩
      · rcases lt_or_ge i (pa + wa) with r | r
        · rw [da'.lo i r, db'.lo i r]; exact k3 i (r.trans_le (by rw [add_assoc (pa + wa)]; exact le_self_add))
        · rw [da'.hi i (hi.trans_le j2) r, db'.hi i (hi.trans j1) r]; exact k3 _ (by rw [ej]; exact add_lt_add_left hi da)
      · rcases k4 with r | ⟨r, r'⟩
        · rw [da'.len] at r; exact .inl (add_right_cancel r)
        · have r1 : pa + wa + j < len a' := by rw [da'.len] at r; exact lt_of_add_lt_add_right r
          exact .inr ⟨r1, by rw [da'.hi _ r1 pj, db'.hi _ j1 pj]; exact r'⟩

/-- **Sums stay.** -/
theorem del_add {a b c pa pb pc wa wb wc da db dc a' b' c' : 𝔐.N} (ha : a ∈ Pw D L) (hb : b ∈ Pw D L) (hc : c ∈ Pw D L) (Ba : Blk L a t pa (wa + da)) (Bb : Blk L b t pb (wb + db)) (Bc : Blk L c t pc (wc + dc))
    (da' : Del a pa wa da a') (db' : Del b pb wb db b') (dc' : Del c pc wc dc c') (E1 : wa + da = wc + dc → wa = wc) (E2 : wb + db = wc + dc → wb = wc) (S : wa + da + (wb + db) = wc + dc → wa + wb = wc)
    (H : pb = 0 → wb + db ≠ 0 → wb ≠ 0) (k : AddR L a b c) : AddR L a' b' c' := by
  have la := del_len Ba da'
  have lb := del_len Bb db'
  have lc := del_len Bc dc'
  have ha' := del_mem l ht ha Ba da'
  have Ba' := del_blk l ht ha Ba da'
  rcases k with ⟨k1, rfl⟩ | ⟨k1, k, -, k3, k4, k5, k6⟩
  · obtain ⟨rfl, e⟩ := Blk.uniq l ht hc Ba Bc
    obtain rfl := E1 e
    obtain rfl := RCA0.cancel _ _ _ e
    refine .inl ⟨?_, seq_ext dc'.seq da'.seq (add_right_cancel (dc'.len.symm.trans da'.len)) fun i hi => ?_⟩
    · have := db'.len; rw [k1] at this; exact (add_eq_zero.mp this.symm).1
    · rcases lt_or_ge i (pa + wa) with q | q
      · rw [dc'.lo i q, da'.lo i q]
      · rw [dc'.hi i hi q, da'.hi i (by rwa [← add_right_cancel (dc'.len.symm.trans da'.len)]) q]
  · have b0 : 0 < len b := pos_iff_ne_zero.mpr k1
    have hb0 := hb.2.1 0 b0
    have ca (i) (hi : i < k) : i < len a := hi.trans_le k3.1
    rcases l.tot _ _ ht hb0 with z | z | z
    · -- the first entry of b is above t
      have p0 := Blk.i_up l ht hb Bb b0 z
      have ka : k ≤ pa := not_lt.mp fun q => by
        have ql := q.trans_le k3.1
        have n := k3.2.1 pa q
        rcases l.tot _ _ (ha.2.1 pa ql) hb0 with y | y | y
        · exact n y
        · exact absurd (Blk.i_up l ht ha Ba ql (y ▸ z)) (RCA0.irrefl _)
        · exact absurd (Blk.i_up l ht ha Ba ql (l.tr _ _ _ ht hb0 (ha.2.1 pa ql) z y)) (RCA0.irrefl _)
      have Bc2 : Blk L c t (k + pb) (wb + db) := by
        refine ⟨by rw [k4, add_assoc]; exact add_le_add le_rfl Bb.le, fun i hi => ?_, fun i hi q => ?_, fun i hi q => ?_⟩
        · rcases lt_or_ge i k with r | r
          · rw [k5 i r]; exact Ba.up i (r.trans_le ka)
          · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp r
            have hj := lt_of_add_lt_add_left hi
            rw [k6 j (hj.trans_le (le_self_add.trans Bb.le))]; exact Bb.up j hj
        · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp ((le_self_add : k ≤ k + pb).trans q)
          rw [add_assoc] at hi
          have hj := lt_of_add_lt_add_left hi
          rw [k6 j (hj.trans_le Bb.le)]; exact Bb.eq j hj (le_of_add_le_add_left q)
        · rw [add_assoc] at q
          obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp ((le_self_add : k ≤ k + (pb + (wb + db))).trans q)
          have hj : j < len b := lt_of_add_lt_add_left (k4 ▸ hi)
          rw [k6 j hj]; exact Bb.dn j hj (le_of_add_le_add_left q)
      obtain ⟨rfl, e⟩ := Blk.uniq l ht hc Bc Bc2
      obtain rfl := E2 e.symm
      obtain rfl := RCA0.cancel _ _ _ e
      have b0' : 0 < len b' := (p0.trans_le le_self_add).trans_le lb
      have e0 : ent b' 0 = ent b 0 := db'.lo 0 (p0.trans_le le_self_add)
      refine .inr ⟨b0'.ne', k, (lt_succ_le _ _).mpr (ka.trans (le_self_add.trans la)), ⟨ka.trans (le_self_add.trans la), fun i hi => ?_, fun i hi q => ?_⟩, ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [e0, da'.lo i (hi.trans_le (ka.trans le_self_add))]; exact k3.2.1 i hi
      · rw [e0]
        obtain ⟨x, y, ⟨-, e⟩ | ⟨-, e, -⟩⟩ := del_ent l ht Ba da' hi <;> rw [e]
        exacts [k3.2.2 i x q, k3.2.2 _ y (q.trans le_self_add)]
      · have := dc'.len; rw [k4, db'.len, ← add_assoc] at this; exact (add_right_cancel this).symm
      · rw [dc'.lo i (hi.trans_le (by rw [add_assoc]; exact le_self_add)), da'.lo i (hi.trans_le (ka.trans le_self_add))]; exact k5 i hi
      · have hc' : k + i < len c' := by have := dc'.len; rw [k4, db'.len, ← add_assoc] at this; rw [← add_right_cancel this]; exact add_lt_add_right hi k
        obtain ⟨x, y, ⟨q, e⟩ | ⟨q, e, -⟩⟩ := del_ent l ht Bb db' hi <;> rw [e]
        · rw [dc'.lo _ (by rw [add_assoc]; exact add_lt_add_right q k)]; exact k6 i x
        · rw [dc'.hi _ hc' (by rw [add_assoc]; exact add_le_add le_rfl q), add_assoc]; exact k6 _ y
    · -- the first entry of b is t
      obtain ⟨p0, v0⟩ := Blk.i_eq l ht hb Bb b0 z.symm
      obtain rfl : pb = 0 := le_antisymm p0 zero_le
      rw [zero_add] at v0 lb
      have w0 := pos_iff_ne_zero.mpr (H rfl v0.ne')
      have ka : k = pa + (wa + da) := by
        refine le_antisymm (not_lt.mp fun q => ?_) (not_lt.mp fun q => ?_)
        · have ql := q.trans_le k3.1
          exact k3.2.1 _ q (z ▸ Ba.dn _ ql le_rfl)
        · have ql := q.trans_le Ba.le
          have y := k3.2.2 k ql le_rfl; rw [← z] at y
          exact absurd (Blk.i_dn l ht ha Ba ql y) (not_le.mpr q)
      have Bc2 : Blk L c t pa (wa + da + (wb + db)) := by
        have bl := Bb.le; rw [zero_add] at bl
        refine ⟨by rw [k4, ka, ← add_assoc]; exact add_le_add le_rfl bl, fun i hi => ?_, fun i hi q => ?_, fun i hi q => ?_⟩
        · rw [k5 i (hi.trans_le (ka ▸ le_self_add))]; exact Ba.up i hi
        · rcases lt_or_ge i k with r | r
          · rw [k5 i r]; exact Ba.eq i (ka ▸ r) q
          · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp r
            rw [← add_assoc, ← ka] at hi
            have hj := lt_of_add_lt_add_left hi
            rw [k6 j (hj.trans_le bl)]; exact Bb.eq j (by rwa [zero_add]) zero_le
        · rw [← add_assoc, ← ka] at q
          obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp ((le_self_add : k ≤ k + (wb + db)).trans q)
          have hj : j < len b := lt_of_add_lt_add_left (k4 ▸ hi)
          rw [k6 j hj]; exact Bb.dn j hj (by rw [zero_add]; exact le_of_add_le_add_left q)
      obtain ⟨e', e⟩ := Blk.uniq l ht hc Bc Bc2
      subst e'
      obtain rfl := S e.symm
      obtain rfl : dc = da + db := RCA0.cancel (wa + wb) _ _ (by rw [e]; ring)
      have b0' : 0 < len b' := w0.trans_le lb
      have e0 : ent b' 0 = t := (db'.lo 0 (by rwa [zero_add])).trans z.symm
      have lc' : len c' = pc + wa + len b' := by
        have := dc'.len; rw [k4, ka, db'.len, show pc + (wa + da) + (len b' + db) = pc + wa + len b' + (da + db) by ring] at this
        exact (add_right_cancel this).symm
      refine .inr ⟨b0'.ne', pc + wa, (lt_succ_le _ _).mpr la, ⟨la, fun i hi q => ?_, fun i hi q => ?_⟩, lc', fun i hi => ?_, fun i hi => ?_⟩
      · rw [e0] at q; exact absurd (Blk.i_dn l ht ha' Ba' (hi.trans_le la) q) (not_le.mpr hi)
      · rw [e0]; exact Ba'.dn i hi q
      · rw [dc'.lo i (hi.trans_le (by rw [← add_assoc]; exact le_self_add)), da'.lo i hi]
        exact k5 i (hi.trans_le (by rw [ka, ← add_assoc]; exact le_self_add))
      · have hc' : pc + wa + i < len c' := by rw [lc']; exact add_lt_add_right hi _
        obtain ⟨x, y, ⟨q, e⟩ | ⟨q, e, -⟩⟩ := del_ent l ht Bb db' hi <;> rw [e] <;> rw [zero_add] at q
        · rw [dc'.lo _ (by rw [← add_assoc]; exact add_lt_add_right q _), Bb.eq i (by rw [zero_add]; exact q.trans_le le_self_add) zero_le]
          exact Bc.eq _ ((by rw [← add_assoc]; exact add_lt_add_right q _ : pc + wa + i < pc + (wa + wb)).trans_le (by rw [← add_assoc pc (wa + wb)]; exact le_self_add)) (by rw [add_assoc]; exact le_self_add)
        · rw [dc'.hi _ hc' (by rw [← add_assoc]; exact add_le_add le_rfl q), show pc + wa + i + (da + db) = k + (i + db) by rw [ka]; ring]; exact k6 _ y
    · -- the first entry of b is below t
      have q0 := Blk.i_dn l ht hb Bb b0 z
      obtain ⟨rfl, q1⟩ := add_eq_zero.mp (le_antisymm q0 zero_le)
      obtain ⟨rfl, rfl⟩ := add_eq_zero.mp q1
      have ka : pa + (wa + da) ≤ k := not_lt.mp fun q => by
        have ql := q.trans_le Ba.le
        exact absurd (Blk.i_dn l ht ha Ba ql (l.tr _ _ _ (ha.2.1 k ql) hb0 ht (k3.2.2 k ql le_rfl) z)) (not_le.mpr q)
      have Bc2 : Blk L c t pa (wa + da) := by
        refine ⟨ka.trans (k4 ▸ le_self_add), fun i hi => ?_, fun i hi q => ?_, fun i hi q => ?_⟩
        · rw [k5 i (hi.trans_le (le_self_add.trans ka))]; exact Ba.up i hi
        · rw [k5 i (hi.trans_le ka)]; exact Ba.eq i hi q
        · rcases lt_or_ge i k with r | r
          · rw [k5 i r]; exact Ba.dn i (ca i r) q
          · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp r
            have hj : j < len b := lt_of_add_lt_add_left (k4 ▸ hi)
            rw [k6 j hj]; exact Bb.dn j hj (q0.trans zero_le)
      obtain ⟨rfl, e⟩ := Blk.uniq l ht hc Bc Bc2
      obtain rfl := E1 e.symm
      obtain rfl := RCA0.cancel _ _ _ e
      have lbb : len b = len b' := by rw [db'.len, RCA0.add_zero]
      have ebb (i) (hi : i < len b) : ent b' i = ent b i := by rw [db'.hi i (lbb ▸ hi) (by rw [zero_add]; exact zero_le), RCA0.add_zero]
      rw [← add_assoc] at ka
      obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp ka
      have ej : pc + wa + dc + j = pc + wa + j + dc := by ring
      rw [ej] at k3 k4 k5 k6
      have jl : pc + wa + j ≤ len a' := by have := k3.1; rw [da'.len] at this; exact le_of_add_le_add_right this
      have lc' : len c' = pc + wa + j + len b' := by
        have := dc'.len; rw [k4, lbb, show pc + wa + j + dc + len b' = pc + wa + j + len b' + dc by ring] at this
        exact (add_right_cancel this).symm
      refine .inr ⟨lbb ▸ k1, pc + wa + j, (lt_succ_le _ _).mpr jl, ⟨jl, fun i hi => ?_, fun i hi q => ?_⟩, lc', fun i hi => ?_, fun i hi => ?_⟩
      · rw [ebb 0 b0]
        rcases lt_or_ge i (pc + wa) with r | r
        · rw [da'.lo i r]; exact k3.2.1 i (hi.trans_le le_self_add)
        · rw [da'.hi i (hi.trans_le jl) r]; exact k3.2.1 _ (add_lt_add_left hi dc)
      · rw [ebb 0 b0, da'.hi i hi (le_self_add.trans q)]
        exact k3.2.2 _ (by rw [da'.len]; exact add_lt_add_left hi dc) (add_le_add q le_rfl)
      · rcases lt_or_ge i (pc + wa) with r | r
        · rw [da'.lo i r, dc'.lo i r]; exact k5 i (hi.trans_le le_self_add)
        · rw [da'.hi i (hi.trans_le jl) r, dc'.hi i (lc' ▸ hi.trans_le le_self_add) r]; exact k5 _ (add_lt_add_left hi dc)
      · rw [ebb i (lbb ▸ hi), dc'.hi _ (lc' ▸ add_lt_add_right hi _) (by rw [add_assoc]; exact le_self_add), show pc + wa + j + i + dc = pc + wa + j + dc + i by ring]
        exact k6 i (lbb ▸ hi)
end

end LogicUnity.CrossRepo.WeakBase.Clr

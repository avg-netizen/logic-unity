import LogicUnity.CrossRepo.RoadWeakBaseClrBlk

/-!
# WEAK BASE: short lists with the same order and the same sums, in every model of RCA₀

A family is a sequence x of n nonincreasing lists over a linear order (D, L). `Red D L n x y`: the lists of y are not larger and not longer than those of x, begin with the same entry, have only entries that occur in x, and the order, equalities and sums a + b = c in x hold in y, too.

* **`red_ex`**: for every family x there is such a y whose lists have at most `bk n w` entries, where w depends only on n (`Cert n 8 w`), not on x or on the order.

The proof takes a y with the fewest entries. Every entry t is then needed: it is the first entry of a list, or the place where two lists differ; otherwise t can be left out everywhere. And t occurs less than 4w times in a list, by `shrink_num`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

structure Red (D L : Set 𝔐.N) (n x y : 𝔐.N) : Prop where
  seq : IsSeq y
  len : len y = n
  mem : ∀ a, a < n → ent y a ∈ Pw D L
  le : ∀ a, a < n → ¬ Less (LexL L) (ent x a) (ent y a)
  ln : ∀ a, a < n → WeakBase.len (ent y a) ≤ WeakBase.len (ent x a)
  hd : ∀ a, a < n → ¬ WeakBase.len (ent x a) = 0 → ¬ WeakBase.len (ent y a) = 0 ∧ ent (ent y a) 0 = ent (ent x a) 0
  sub : ∀ a, a < n → ∀ i, i < WeakBase.len (ent y a) → ∃ j, j < WeakBase.len (ent x a) ∧ ent (ent y a) i = ent (ent x a) j
  lt : ∀ a, a < n → ∀ b, b < n → Less (LexL L) (ent x a) (ent x b) → Less (LexL L) (ent y a) (ent y b)
  eq : ∀ a, a < n → ∀ b, b < n → ent x a = ent x b → ent y a = ent y b
  add : ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → AddR L (ent x a) (ent x b) (ent x c) → AddR L (ent y a) (ent y b) (ent y c)

theorem sig_red {D L : Set 𝔐.N} (l : Lin D L) {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Red D L (a v) (b v) (c v) := by
  have hP := pw_mem l
  have hL := l.graph
  have hX := lexL_mem hL
  refine Sig0.app3 (P := Red D L) ?_ ha hb hc
  refine Sig0.of_iff (P := fun v : Fin 3 → 𝔐.N => IsSeq (v 2) ∧ len (v 2) = v 0 ∧ (∀ a, a < v 0 → ent (v 2) a ∈ Pw D L) ∧ (∀ a, a < v 0 → ¬ Less (LexL L) (ent (v 1) a) (ent (v 2) a)) ∧ (∀ a, a < v 0 → len (ent (v 2) a) ≤ len (ent (v 1) a)) ∧
      (∀ a, a < v 0 → ¬ len (ent (v 1) a) = 0 → ¬ len (ent (v 2) a) = 0 ∧ ent (ent (v 2) a) 0 = ent (ent (v 1) a) 0) ∧ (∀ a, a < v 0 → ∀ i, i < len (ent (v 2) a) → ∃ j, j < len (ent (v 1) a) ∧ ent (ent (v 2) a) i = ent (ent (v 1) a) j) ∧
      (∀ a, a < v 0 → ∀ b, b < v 0 → Less (LexL L) (ent (v 1) a) (ent (v 1) b) → Less (LexL L) (ent (v 2) a) (ent (v 2) b)) ∧ (∀ a, a < v 0 → ∀ b, b < v 0 → ent (v 1) a = ent (v 1) b → ent (v 2) a = ent (v 2) b) ∧
      ∀ a, a < v 0 → ∀ b, b < v 0 → ∀ c, c < v 0 → AddR L (ent (v 1) a) (ent (v 1) b) (ent (v 1) c) → AddR L (ent (v 2) a) (ent (v 2) b) (ent (v 2) c))
    (by bdd [Fn0.addR hL, Fn0.less hX, Fn0.memF hP, Fn0.isSeq, Fn0.len, Fn0.ent])
    fun v => ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

/-- m is the number of all entries; p lists the partial sums. -/
def Tot (n y p m : 𝔐.N) : Prop := ent p 0 = 0 ∧ (∀ a, a < n → ent p (a + 1) = ent p a + len (ent y a)) ∧ ent p n = m
theorem tot_ex (n y : 𝔐.N) : ∃ p m, Tot n y p m := by
  have : ∃ p, ent p 0 = 0 ∧ ∀ a, a < n → ent p (a + 1) = ent p a + len (ent y a) := by
    refine induction (fun n => ∃ p, ent p 0 = 0 ∧ ∀ a, a < n → ent p (a + 1) = ent p a + len (ent y a)) (Sig1.mk (R := fun v p => ent p 0 = 0 ∧ ∀ a, a < v 0 → ent p (a + 1) = ent p a + len (ent y a)) (by bdd [Fn0.len, Fn0.ent])) ?_ ?_ n
    · obtain ⟨p, -, h, -⟩ := snoc (0 : 𝔐.N) 0 0
      exact ⟨p, h, fun a ha => absurd ha (not_lt_zero a)⟩
    · rintro n ⟨p, h0, h⟩
      obtain ⟨p', -, h1, h2⟩ := snoc p (n + 1) (ent p n + len (ent y n))
      refine ⟨p', (h2 0 (pos_iff_ne_zero.mpr (succ_ne_zero n))).trans h0, fun a ha => ?_⟩
      rcases (lt_succ _ _).mp ha with q | rfl
      · rw [h2 _ (add_lt_add_left q 1), h2 a (q.trans (lt_succ_self n))]; exact h a q
      · rw [h1, h2 a (lt_succ_self a)]
  obtain ⟨p, h, k⟩ := this
  exact ⟨p, _, h, k, rfl⟩
theorem tot_lt {n y y' p p' m m' a : 𝔐.N} (h : Tot n y p m) (h' : Tot n y' p' m') (le : ∀ a, a < n → len (ent y' a) ≤ len (ent y a)) (ha : a < n) (lt : len (ent y' a) < len (ent y a)) : m' < m := by
  have key : ∀ k, k ≤ n → ent p' k ≤ ent p k ∧ (a < k → ent p' k < ent p k) := by
    refine indF (by bdd [Fn0.ent]) (fun _ => ⟨by rw [h.1, h'.1], fun h => absurd h (not_lt_zero a)⟩) fun k ih hk => ?_
    have hk := (succ_le _ _).mp hk
    obtain ⟨i1, i2⟩ := ih hk.le
    rw [h.2.1 k hk, h'.2.1 k hk]
    refine ⟨add_le_add i1 (le k hk), fun q => ?_⟩
    rcases (lt_succ _ _).mp q with q | rfl
    exacts [add_lt_add_of_lt_of_le (i2 q) (le k hk), add_lt_add_of_le_of_lt i1 lt]
  rw [← h.2.2, ← h'.2.2]; exact (key n le_rfl).2 ha

section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l

theorem Red.refl {n x : 𝔐.N} (s : IsSeq x) (e : WeakBase.len x = n) (m : ∀ a, a < n → ent x a ∈ Pw D L) : Red D L n x x where
  seq := s
  len := e
  mem := m
  le a ha := (pw_lin l).irr _ (m a ha)
  ln _ _ := le_rfl
  hd _ _ h := ⟨h, rfl⟩
  sub _ _ i hi := ⟨i, hi, rfl⟩
  lt _ _ _ _ h := h
  eq _ _ _ _ h := h
  add _ _ _ _ _ _ h := h

theorem Red.trans {n x y z : 𝔐.N} (m : ∀ a, a < n → ent x a ∈ Pw D L) (h : Red D L n x y) (k : Red D L n y z) : Red D L n x z where
  seq := k.seq
  len := k.len
  mem := k.mem
  le a ha q := by
    have o := pw_lin l
    rcases o.tot _ _ (h.mem a ha) (k.mem a ha) with c | c | c
    · exact k.le a ha c
    · exact h.le a ha (c ▸ q)
    · exact h.le a ha (o.tr _ _ _ (m a ha) (k.mem a ha) (h.mem a ha) q c)
  ln a ha := (k.ln a ha).trans (h.ln a ha)
  hd a ha q := by obtain ⟨q1, e1⟩ := h.hd a ha q; obtain ⟨q2, e2⟩ := k.hd a ha q1; exact ⟨q2, e2.trans e1⟩
  sub a ha i hi := by obtain ⟨j, hj, e⟩ := k.sub a ha i hi; obtain ⟨j', hj', e'⟩ := h.sub a ha j hj; exact ⟨j', hj', e.trans e'⟩
  lt a ha b hb q := k.lt a ha b hb (h.lt a ha b hb q)
  eq a ha b hb q := k.eq a ha b hb (h.eq a ha b hb q)
  add a ha b hb c hc q := k.add a ha b hb c hc (h.add a ha b hb c hc q)

/-- **One term less often**, in all lists of a family. -/
theorem red_step {n x t P V V' U m : 𝔐.N} (ht : t ∈ D) (mem : ∀ a, a < n → ent x a ∈ Pw D L) (B : ∀ a, a < n → Blk L (ent x a) t (ent P a) (ent V a)) (e : ∀ a, a < n → ent V a = ent V' a + ent U a) (hm : m < n) (um : 0 < ent U m)
    (E : ∀ a, a < n → ∀ b, b < n → ent V a = ent V b → ent V' a = ent V' b)
    (W : ∀ a, a < n → ∀ b, b < n → ent P a = ent P b → ent V a < ent V b → (∀ i, i < ent P a → ent (ent x a) i = ent (ent x b) i) → ent V' a < ent V' b)
    (S : ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ent V a + ent V b = ent V c → ent V' a + ent V' b = ent V' c) (H : ∀ a, a < n → ent P a = 0 → ent V a ≠ 0 → ent V' a ≠ 0) :
    ∃ y, Red D L n x y ∧ len (ent y m) < len (ent x m) := by
  have B' (a) (ha : a < n) : Blk L (ent x a) t (ent P a) (ent V' a + ent U a) := e a ha ▸ B a ha
  obtain ⟨y, y1, y2, y3⟩ := exists_seq (R := fun a s => Del (ent x a) (ent P a) (ent V' a) (ent U a) s) (by bdd [sig_del, Fn0.ent]) n fun a ha => del_ex _ _ _ _ (B' a ha).le
  refine ⟨y, ⟨y1, y2, fun a ha => del_mem l ht (mem a ha) (B' a ha) (y3 a ha), fun a ha => del_le l ht (mem a ha) (B' a ha) (y3 a ha), fun a ha => (y3 a ha).len ▸ le_self_add, fun a ha h => ?_, fun a ha i hi => ?_, fun a ha b hb h => ?_,
    fun a ha b hb h => ?_, fun a ha b hb c hc h => ?_⟩, ?_⟩
  · have h0 : 0 < len (ent x a) := pos_iff_ne_zero.mpr h
    have d := y3 a ha
    by_cases q : ent P a + ent V' a = 0
    · obtain ⟨q1, q2⟩ := add_eq_zero.mp q
      have v0 : ent V a = 0 := by_contra fun c => H a ha q1 c q2
      have u0 : ent U a = 0 := (add_eq_zero.mp ((e a ha).symm.trans v0)).2
      have el := d.len; rw [u0, RCA0.add_zero] at el
      refine ⟨el ▸ h, ?_⟩
      rw [d.hi 0 (el ▸ h0) (q ▸ le_rfl), u0, RCA0.add_zero]
    · have q := pos_iff_ne_zero.mpr q
      exact ⟨(q.trans_le (del_len (B' a ha) d)).ne', d.lo 0 q⟩
  · obtain ⟨p, q, ⟨-, r⟩ | ⟨-, r, -⟩⟩ := del_ent l ht (B' a ha) (y3 a ha) hi
    exacts [⟨i, p, r⟩, ⟨_, q, r⟩]
  · exact del_lt l ht (mem a ha) (mem b hb) (B' a ha) (B' b hb) (y3 a ha) (y3 b hb) (fun q => E a ha b hb (by rw [e a ha, e b hb, q])) (fun q r => W a ha b hb q (by rwa [e a ha, e b hb])) h
  · have hb' := B' b hb; rw [← h] at hb'
    obtain ⟨p, q⟩ := Blk.uniq l ht (mem a ha) (B' a ha) hb'
    have r := E a ha b hb (by rw [e a ha, e b hb, q])
    have d1 := y3 a ha; have d2 := y3 b hb
    rw [← h, ← p, ← r, show ent U b = ent U a from (RCA0.cancel _ _ _ (by rw [q, r])).symm] at d2
    have el : len (ent y a) = len (ent y b) := add_right_cancel (d1.len.symm.trans d2.len)
    refine seq_ext d1.seq d2.seq el fun i hi => ?_
    rcases lt_or_ge i (ent P a + ent V' a) with c | c
    · rw [d1.lo i c, d2.lo i c]
    · rw [d1.hi i hi c, d2.hi i (el ▸ hi) c]
  · exact del_add l ht (mem a ha) (mem b hb) (mem c hc) (B' a ha) (B' b hb) (B' c hc) (y3 a ha) (y3 b hb) (y3 c hc) (fun q => E a ha c hc (by rw [e a ha, e c hc, q])) (fun q => E b hb c hc (by rw [e b hb, e c hc, q]))
      (fun q => S a ha b hb c hc (by rw [e a ha, e b hb, e c hc, q])) (fun q r => H b hb q (by rwa [e b hb])) h
  · rw [(y3 m hm).len]; have := add_lt_add_right um (len (ent y m)); rwa [RCA0.add_zero] at this

/-- c is a reason to keep t: t is the first entry of the list a, or the entry of the list b at the first place where it is not as a. -/
def Nd (n y c t : 𝔐.N) : Prop :=
  (∃ a, a < n ∧ (c = tri 0 a 0 ∧ ¬ len (ent y a) = 0 ∧ t = ent (ent y a) 0)) ∨
  ∃ a, a < n ∧ ∃ b, b < n ∧ (c = tri 1 a b ∧ ∃ k, k < len (ent y b) ∧ (k ≤ len (ent y a) ∧ (∀ i, i < k → ent (ent y a) i = ent (ent y b) i) ∧ (k = len (ent y a) ∨ ¬ ent (ent y a) k = ent (ent y b) k) ∧ t = ent (ent y b) k))
omit l in
theorem sig_nd {k : ℕ} {a b c d : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => Nd (a v) (b v) (c v) (d v) := by
  refine Sig0.app4 (P := Nd) ?_ ha hb hc hd; unfold Nd; bdd [Fn0.len, Fn0.ent, Fn0.tri]
omit l in
theorem Nd.lt {n y c t : 𝔐.N} (h : Nd n y c t) : c < tri 1 n n + 1 := by
  rcases h with ⟨a, ha, rfl, -⟩ | ⟨a, ha, b, hb, rfl, -⟩
  · exact (lt_succ_le _ _).mpr (pair_mono zero_le (pair_mono ha.le zero_le))
  · exact (lt_succ_le _ _).mpr (pair_mono le_rfl (pair_mono ha.le hb.le))
omit l in
theorem Nd.fn {n y c t t' : 𝔐.N} (h : Nd n y c t) (h' : Nd n y c t') : t = t' := by
  rcases h with ⟨a, ha, rfl, -, e⟩ | ⟨a, ha, b, hb, rfl, k, k1, k2, k3, k4, e⟩ <;> rcases h' with ⟨a', ha', q, -, e'⟩ | ⟨a', ha', b', hb', q, k', k1', k2', k3', k4', e'⟩
  · rw [e, e', (tri_inj q).2.1]
  · exact absurd (tri_inj q).1 zero_lt_one'.ne
  · exact absurd (tri_inj q).1 zero_lt_one'.ne'
  · obtain ⟨-, rfl, rfl⟩ := tri_inj q
    have : k = k' := by
      rcases lt_trichotomy k k' with c | c | c
      · exact absurd (k3' k c) (k4.resolve_left (c.trans_le k2').ne)
      · exact c
      · exact absurd (k3 k' c) (k4'.resolve_left (c.trans_le k2).ne)
    rw [e, e', this]

/-- The bound for the lengths. -/
def bk (n w : 𝔐.N) : 𝔐.N := pair (tri 1 n n) (4 * w) + 1

/-- **Every family of n nonincreasing lists can be replaced by one with short lists**: the same order, the same sums, no list larger. The bound does not depend on the lists nor on the linear order. -/
theorem red_ex {n w x : 𝔐.N} (C : Cert n 8 w) (hx : IsSeq x) (ex : len x = n) (mem : ∀ a, a < n → ent x a ∈ Pw D L) : ∃ y, Red D L n x y ∧ ∀ a, a < n → len (ent y a) ≤ bk n w := by
  have hL := l.graph
  obtain ⟨p, m, h0⟩ := tot_ex n x
  obtain ⟨m, ⟨z, hr, ht⟩, least⟩ := sig_least (P := fun m => ∃ z, Red D L n x (fst z) ∧ Tot n (fst z) (snd z) m) (Sig1.mk (R := fun v z => Red D L n x (fst z) ∧ Tot n (fst z) (snd z) (v 0)) (by unfold Tot; bdd [sig_red l, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]))
    (a := m) ⟨pair x p, by rw [fst_pair, snd_pair]; exact ⟨Red.refl l hx ex mem, h0⟩⟩
  generalize fst z = y at hr ht
  generalize snd z = p at ht
  have no {y'} (h : Red D L n y y') {a} (ha : a < n) : ¬ len (ent y' a) < len (ent y a) := fun q => by
    obtain ⟨p', m', h'⟩ := tot_ex n y'
    exact least m' (tot_lt ht h' h.ln ha q) ⟨pair y' p', by rw [fst_pair, snd_pair]; exact ⟨Red.trans l mem hr h, h'⟩⟩
  refine ⟨y, hr, fun a ha => ?_⟩
  -- the blocks of a term
  have blocks {t} (hD : t ∈ D) : ∃ P V, ∀ a, a < n → Blk L (ent y a) t (ent P a) (ent V a) := by
    obtain ⟨s, -, -, h⟩ := exists_seq (R := fun a s => Blk L (ent y a) t (fst s) (snd s)) (by bdd [sig_blk hL, Fn0.ent, Fn0.fst, Fn0.snd]) n fun a ha => by
      obtain ⟨p, v, h⟩ := blk_ex l hD (hr.mem a ha); exact ⟨pair p v, by rwa [fst_pair, snd_pair]⟩
    obtain ⟨P, -, -, h1⟩ := seq_fn (g := fun a => fst (ent s a)) (by bdd [Fn0.ent, Fn0.fst]) n
    obtain ⟨V, -, -, h2⟩ := seq_fn (g := fun a => snd (ent s a)) (by bdd [Fn0.ent, Fn0.snd]) n
    exact ⟨P, V, fun a ha => by rw [h1 a ha, h2 a ha]; exact h a ha⟩
  -- every entry is needed
  have need (i) (hi : i < len (ent y a)) : ∃ c, Nd n y c (ent (ent y a) i) := by
    by_contra no'
    have hD := (hr.mem a ha).2.1 i hi
    obtain ⟨P, V, B⟩ := blocks hD
    obtain ⟨O, -, -, hO⟩ := seq_fn (𝔐 := 𝔐) (g := fun _ => 0) (by bdd) n
    have ia := Blk.i_eq l hD (hr.mem a ha) (B a ha) hi rfl
    refine Exists.elim (red_step l (V' := O) (U := V) hD hr.mem B (fun a ha => by rw [hO a ha, zero_add]) ha (pos_iff_ne_zero.mpr fun c => by rw [c, RCA0.add_zero] at ia; exact absurd ia.2 (not_lt.mpr ia.1))
      (fun a ha b hb _ => by rw [hO a ha, hO b hb]) (fun a ha b hb e lt pre => ?_) (fun a ha b hb c hc _ => by rw [hO a ha, hO b hb, hO c hc, RCA0.add_zero]) fun b hb p0 v0 => ?_) fun y' h => no h.1 ha h.2
    · refine absurd (.inr ⟨a, ha, b, hb, rfl, ent P b + ent V a, ?_, ?_, fun i hi => ?_, ?_, ?_⟩) (not_exists.mp no' (tri 1 a b))
      · exact (add_lt_add_right lt _).trans_le (B b hb).le
      · exact e ▸ (B a ha).le
      · rcases lt_or_ge i (ent P a) with r | r
        · exact pre i r
        · rw [(B a ha).eq i (e ▸ hi) r, (B b hb).eq i (hi.trans (add_lt_add_right lt _)) (e ▸ r)]
      · refine (e ▸ (B a ha).le : ent P b + ent V a ≤ _).eq_or_lt.imp id fun r c => ?_
        have := (B a ha).dn _ r (e ▸ le_rfl)
        rw [c, (B b hb).eq _ (add_lt_add_right lt _) le_self_add] at this
        exact l.irr _ hD this
      · exact ((B b hb).eq _ (add_lt_add_right lt _) le_self_add).symm
    · have q0 : 0 < ent P b + ent V b := by rw [p0, zero_add]; exact pos_iff_ne_zero.mpr v0
      exact absurd (.inl ⟨b, hb, rfl, (q0.trans_le (B b hb).le).ne', ((B b hb).eq 0 q0 (p0 ▸ le_rfl)).symm⟩) (not_exists.mp no' (tri 0 b 0))
  -- no term occurs often
  have few {t} (hD : t ∈ D) {p v} (h : Blk L (ent y a) t p v) (v0 : 0 < v) : v < 4 * w := by
    by_contra c
    obtain ⟨P, V, B⟩ := blocks hD
    obtain ⟨-, rfl⟩ := Blk.uniq l hD (hr.mem a ha) h (B a ha)
    obtain ⟨V', U, h1, h2, h3, h4, h5, h6⟩ := shrink_num C ha (not_lt.mp c) v0
    obtain ⟨y', h, q⟩ := red_step l hD hr.mem B h1 ha h2 h4 (fun a ha b hb _ lt _ => h5 a ha b hb lt) h6 fun a ha _ => h3 a ha
    exact no h ha q
  -- count
  obtain ⟨r, -, -, hr'⟩ := exists_seq (R := fun i z => ∃ c, c < z + 1 ∧ ∃ j, j < 4 * w ∧ (z = pair c j ∧ Nd n y c (ent (ent y a) i) ∧ ∃ p, p < len (ent y a) ∧ (i = p + j ∧ ent (ent y a) p = ent (ent y a) i ∧ ∀ i', i' < p → ¬ ent (ent y a) i' = ent (ent y a) i)))
    (by bdd [sig_nd, Fn0.len, Fn0.ent]) (len (ent y a)) fun i hi => by
      obtain ⟨c, hc⟩ := need i hi
      have hD := (hr.mem a ha).2.1 i hi
      obtain ⟨p, v, B⟩ := blk_ex l hD (hr.mem a ha)
      obtain ⟨q1, q2⟩ := Blk.i_eq l hD (hr.mem a ha) B hi rfl
      obtain ⟨j, e⟩ := (RCA0.le_iff _ _).mp q1
      have hj : j < v := by rw [e] at q2; exact lt_of_add_lt_add_left q2
      refine ⟨pair c j, c, (lt_succ_le _ _).mpr (fst_le_pair _ _), j, hj.trans (few hD B (zero_le.trans_lt hj)), rfl, hc, p, q1.trans_lt hi, e, B.eq p (q1.trans_lt q2) le_rfl, fun i' hi' q => ?_⟩
      have := B.up i' hi'; rw [q] at this; exact l.irr _ hD this
  refine inj_le (r := r) (fun i hi => ?_) fun i hi i' hi' e => ?_
  · obtain ⟨c, -, j, hj, e, h, -⟩ := hr' i hi
    rw [e]; exact (lt_succ_le _ _).mpr (pair_mono ((lt_succ_le _ _).mp h.lt) hj.le)
  · obtain ⟨c, -, j, -, e1, h, p, hp, e2, e3, e4⟩ := hr' i hi
    obtain ⟨c', -, j', -, e1', h', p', hp', e2', e3', e4'⟩ := hr' i' hi'
    obtain ⟨rfl, rfl⟩ := pair_inj (e1.symm.trans (e.trans e1'))
    have t := h.fn h'
    have : p = p' := by
      rcases lt_trichotomy p p' with q | q | q
      exacts [absurd (e3.trans t) (e4' p q), q, absurd (e3'.trans t.symm) (e4 p' q)]
    rw [e2, e2', this]
end

end LogicUnity.CrossRepo.WeakBase.Clr

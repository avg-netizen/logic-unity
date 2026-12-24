import LogicUnity.CrossRepo.RoadWeakBaseNamCmp

/-!
# WEAK BASE: tools for the converse, from IΣ⁰₂ to one comparing set

* `sbd`: IΣ⁰₂ gives, for a Σ⁰₂ formula and a bound a, the finite list of all j < a that satisfy it, and one bound for the witnesses. `bnd_of_isig`: hence BΣ⁰₂.
* `unb_tup`: a set without a bound has increasing tuples of every length. `idx`: positions in an increasing tuple do not go down.
* `Cert`: a bounded condition that certifies a bound for all codes of sequences with given length and entries.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Bounded Σ⁰₂ comprehension with a bound for the witnesses.** -/
theorem sbd (H : ISig2 𝔐) {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (a : 𝔐.N) :
    ∃ s M, ∀ j, j < a → ((∃ i, i < len s ∧ ent s i = j) ↔ ∃ y, ∀ z, R j y z) ∧ ((∃ i, i < len s ∧ ent s i = j) → ∃ y, y < M ∧ ∀ z, R j y z) := by
  by_contra no
  let S (k p z : 𝔐.N) : Prop := Tup Set.univ (NLt 𝔐) k (fst p) ∧ ∀ i, i < k → ent (fst p) i < a ∧ R (ent (fst p) i) (ent (snd p) (ent (fst p) i)) z
  have hS : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => S (v 0) (v 1) (v 2) := by simp only [S]; bdd [Fn0.tup nlt_lin, hR.app3, Fn0.fst, Fn0.snd, Fn0.ent]
  have start : ∃ p, ∀ z, S 0 p z := ⟨pair 0 0, fun z => ⟨by rw [fst_pair]; exact ⟨isSeq_zero, len_zero, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd hi (not_lt_zero i)⟩, fun i hi => absurd hi (not_lt_zero i)⟩⟩
  have step (k : 𝔐.N) (h : ∃ p, ∀ z, S k p z) : ∃ p, ∀ z, S (k + 1) p z := by
    obtain ⟨p, hp⟩ := h
    have T := (hp 0).1
    have q (i : 𝔐.N) (hi : i < k) (z : 𝔐.N) := (hp z).2 i hi
    by_contra c
    refine no ⟨fst p, snd p + 1, fun j hj => ?_⟩
    have fw : (∃ i, i < len (fst p) ∧ ent (fst p) i = j) → ∃ y, y < snd p + 1 ∧ ∀ z, R j y z := by
      rintro ⟨i, hi, rfl⟩
      exact ⟨_, (lt_succ_le _ _).mpr (ent_le _ _), fun z => (q i (T.len ▸ hi) z).2⟩
    refine ⟨⟨fun h => by obtain ⟨y, -, h⟩ := fw h; exact ⟨y, h⟩, fun ⟨y, hy⟩ => ?_⟩, fw⟩
    by_contra new
    push Not at new
    rw [T.len] at new
    obtain ⟨e, T', he⟩ := tup_insert nlt_lin T (Set.mem_univ j) new
    obtain ⟨w, -, -, w3⟩ := exists_seq (R := fun i x => (i = j ∧ x = y) ∨ (¬ i = j ∧ x = ent (snd p) i)) (by bdd [Fn0.ent]) a fun i _ => by
      by_cases e : i = j
      exacts [⟨_, .inl ⟨e, rfl⟩⟩, ⟨_, .inr ⟨e, rfl⟩⟩]
    refine c ⟨pair e w, fun z => ⟨by rw [fst_pair]; exact T', fun i hi => ?_⟩⟩
    rw [fst_pair, snd_pair]
    rcases (he _).mp ⟨i, hi, rfl⟩ with h | ⟨i', hi', h⟩
    · rw [h]; exact ⟨hj, by rw [((w3 j hj).resolve_right fun q => q.1 rfl).2]; exact hy z⟩
    · have h1 := (q i' hi' z).1
      rw [← h]; exact ⟨h1, by rw [((w3 _ h1).resolve_left fun q => new i' hi' q.1).2]; exact (q i' hi' z).2⟩
  obtain ⟨p, hp⟩ := H S hS start step (a + 1)
  obtain ⟨T, h⟩ := hp 0
  have grow : ∀ i, i < a + 1 → i ≤ ent (fst p) i := by
    refine indF (P := fun i => i < a + 1 → i ≤ ent (fst p) i) (by bdd [Fn0.ent]) (fun _ => zero_le) fun i ih hi => ?_
    exact (succ_le _ _).mpr ((ih ((lt_succ_self i).trans hi)).trans_lt (nlt.mp (T.inc _ hi i (lt_succ_self i))))
  exact absurd (h a (lt_succ_self a)).1 (not_lt.mpr (grow a (lt_succ_self a)))

/-- IΣ⁰₂ gives BΣ⁰₂. -/
theorem bnd_of_isig (H : ISig2 𝔐) : BPi1 𝔐 := by
  intro R hR a t
  obtain ⟨s, M, h⟩ := sbd H hR a
  exact ⟨M, fun j hj => (h j hj).2 ((h j hj).1.mpr (t j hj))⟩

section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l

/-- A set without a bound has increasing tuples of every length. -/
theorem unb_tup (h : ∀ b, ∃ z, z ∈ D ∧ b < z) : ∀ k, ∃ e, Tup D L k e := by
  refine induction _ (Sig1.mk (R := fun v e => Tup D L (v 0) e) (by bdd [Fn0.tup l])) ⟨0, isSeq_zero, len_zero, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd hi (not_lt_zero i)⟩ ?_
  rintro k ⟨e, T⟩
  obtain ⟨z, z1, z2⟩ := h e
  obtain ⟨e', T', -⟩ := tup_insert l T z1 fun i _ q => absurd z2 (not_lt.mpr (q ▸ ent_le _ _))
  exact ⟨e', T'⟩

/-- Positions do not go down. -/
theorem idx {a b k e Z : 𝔐.N} (T : Tup D L a e) (T' : Tup D L b Z) (hk : k ≤ a) (h : ∀ i, i < k → ∃ i', i' < b ∧ ent Z i' = ent e i) : ∀ i, i < k → ∀ i', i' < b → ent Z i' = ent e i → i ≤ i' := by
  refine indF (P := fun i => i < k → ∀ i', i' < b → ent Z i' = ent e i → i ≤ i') (by bdd [Fn0.ent]) (fun _ _ _ _ => zero_le) fun i ih hi i' hi' q => ?_
  have hi0 := (lt_succ_self i).trans hi
  obtain ⟨j, hj, r⟩ := h i hi0
  have := T.inc _ (hi.trans_le hk) i (lt_succ_self i)
  rw [← q, ← r] at this
  exact (succ_le _ _).mpr ((ih hi0 j hj r).trans_lt ((T'.lt_iff l hj hi').mp this))

/-- Everything below an element of a least tuple is in the tuple. -/
theorem LeastTup.ini {a e i u : 𝔐.N} (h : LeastTup D L a e) (hi : i < a) (hu : u ∈ D) (q : Less L u (ent e i)) : ∃ j, j < i ∧ ent e j = u := by
  have hL := l.graph
  obtain ⟨T, le⟩ := h
  obtain ⟨j, j1, j2⟩ := sig_least (P := fun j => j < a ∧ Less L u (ent e j)) (Sig0.sig1 (by bdd [Fn0.less hL, Fn0.ent])) ⟨hi, q⟩
  have ji : j ≤ i := not_lt.mp fun c => j2 i c ⟨hi, q⟩
  by_contra no
  push Not at no
  obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun p x => (p = j ∧ x = u) ∨ (¬ p = j ∧ x = ent e p)) (by bdd [Fn0.ent]) a fun p _ => by
    by_cases e : p = j
    exacts [⟨_, .inl ⟨e, rfl⟩⟩, ⟨_, .inr ⟨e, rfl⟩⟩]
  have sj : ent s j = u := ((s3 j j1.1).resolve_right fun q => q.1 rfl).2
  have sn {p : 𝔐.N} (hp : p < a) (ne : ¬ p = j) : ent s p = ent e p := ((s3 p hp).resolve_left fun q => ne q.1).2
  refine le s ⟨s1, s2, fun p hp => ?_, fun p hp p' hp' => ?_⟩ j j1.1 (by rw [sj]; exact j1.2)
  · by_cases e : p = j
    · rw [e, sj]; exact hu
    · rw [sn hp e]; exact T.dom p hp
  · have inc := T.inc p hp p' hp'
    by_cases e : p = j
    · subst e
      rw [sj, sn (hp'.trans hp) hp'.ne]
      rcases l.tot _ _ (T.dom _ (hp'.trans hp)) hu with z | z | z
      · exact z
      · exact absurd z (no p' (hp'.trans_le ji))
      · exact absurd ⟨hp'.trans hp, z⟩ (j2 p' hp')
    · rw [sn hp e]
      by_cases e' : p' = j
      · subst e'; rw [sj]; exact l.tr _ _ _ hu (T.dom _ (hp'.trans hp)) (T.dom p hp) j1.2 inc
      · rw [sn (hp'.trans hp) e']; exact inc
end

/-! ### Bounds for codes -/

/-- The numbers `ent w i` bound the codes of the sequences of length i with entries below e, for i ≤ u. -/
def Cert (u e w : 𝔐.N) : Prop := 0 < ent w 0 ∧ ∀ i, i < u → ∀ s, s < ent w i → ∀ x, x < e → ∃ t, t < ent w (i + 1) ∧ (IsSeq t ∧ len t = i + 1 ∧ (∀ j, j < i → ent t j = ent s j) ∧ ent t i = x)

theorem Cert.sig {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Cert (a v) (b v) (c v) := by
  refine Sig0.app3 (P := Cert) ?_ ha hb hc; unfold Cert; bdd [Fn0.isSeq, Fn0.len, Fn0.ent]

theorem cert_ex (e u : 𝔐.N) : ∃ w, Cert u e w := by
  refine induction (fun u => ∃ w, Cert u e w) (Sig1.mk (R := fun v w => Cert (v 0) e w) (by bdd [Cert.sig])) ?_ ?_ u
  · obtain ⟨w, -, h1, -⟩ := snoc (0 : 𝔐.N) 0 1
    exact ⟨w, h1.symm ▸ zero_lt_one', fun i hi => absurd hi (not_lt_zero i)⟩
  · rintro u ⟨w, h0, h⟩
    obtain ⟨b, hb⟩ := bounding (R := fun x t => IsSeq t ∧ len t = u + 1 ∧ (∀ j, j < u → ent t j = ent (fst x) j) ∧ ent t u = snd x) (Sig0.sig1 (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd])) (pair (ent w u) e + 1) fun x _ => by
      obtain ⟨t, t1, t2, t3⟩ := exists_seq (R := fun j y => (j < u ∧ y = ent (fst x) j) ∨ (j = u ∧ y = snd x)) (by bdd [Fn0.ent, Fn0.fst, Fn0.snd]) (u + 1) fun j hj => by
        rcases (lt_succ _ _).mp hj with q | q
        exacts [⟨_, .inl ⟨q, rfl⟩⟩, ⟨_, .inr ⟨q, rfl⟩⟩]
      exact ⟨t, t1, t2, fun j hj => ((t3 j (hj.trans (lt_succ_self u))).resolve_right fun q => hj.ne q.1).2, ((t3 u (lt_succ_self u)).resolve_left fun q => RCA0.irrefl _ q.1).2⟩
    obtain ⟨w', -, w2, w3⟩ := snoc w (u + 1) b
    refine ⟨w', by rw [w3 0 (pos_iff_ne_zero.mpr (succ_ne_zero u))]; exact h0, fun i hi s hs x hx => ?_⟩
    rw [w3 i hi] at hs
    rcases (lt_succ _ _).mp hi with q | rfl
    · rw [w3 (i + 1) (add_lt_add_left q 1)]; exact h i q s hs x hx
    · obtain ⟨t, t1, t2⟩ := hb (pair s x) ((lt_succ_le _ _).mpr (pair_mono hs.le hx.le))
      rw [fst_pair, snd_pair] at t2
      rw [w2]; exact ⟨t, t1, t2⟩

theorem Cert.bd {u e w s : 𝔐.N} (h : Cert u e w) (hs : IsSeq s) (hu : len s ≤ u) (he : ∀ i, i < len s → ent s i < e) : s < w := by
  have key : ∀ i, i ≤ len s → ∃ t, t < ent w i ∧ (IsSeq t ∧ (len t = i ∧ ∀ j, j < i → ent t j = ent s j)) := by
    refine indF (P := fun i => i ≤ len s → ∃ t, t < ent w i ∧ (IsSeq t ∧ (len t = i ∧ ∀ j, j < i → ent t j = ent s j))) (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (fun _ => ⟨0, h.1, isSeq_zero, len_zero, fun j hj => absurd hj (not_lt_zero j)⟩) fun i ih hi => ?_
    have hi := (succ_le _ _).mp hi
    obtain ⟨t, t1, t2, t3, t4⟩ := ih hi.le
    obtain ⟨t', a1, a2, a3, a4, a5⟩ := h.2 i (hi.trans_le hu) t t1 _ (he i hi)
    refine ⟨t', a1, a2, a3, fun j hj => ?_⟩
    rcases (lt_succ _ _).mp hj with q | rfl
    · exact (a4 j q).trans (t4 j q)
    · exact a5
  obtain ⟨t, t1, t2, t3, t4⟩ := key _ le_rfl
  rw [← seq_ext t2 hs t3 fun j hj => t4 j (t3 ▸ hj)]; exact t1.trans_le (ent_le _ _)

end LogicUnity.CrossRepo.WeakBase

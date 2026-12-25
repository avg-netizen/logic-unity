import RoadWeakBaseClrMin

/-!
# WEAK BASE: the order of the names by recursion on the linear order, in every model of RCA₀

On ℕ the names over a linear order X of type α have type ω^(ω^ω·(1+α)) (`type_nor`). In a model there are no ordinals, but the three clauses of a recursion for this type can be stated for the orders themselves. `Pw D L` is "ω to the power (D, L)": the nonincreasing sequences, ordered lexicographically.

* `ord_zero`: the names without seeds are isomorphic to ω^(ω^ω), that is to `Pw (Pw ω)`.
* **`ord_succ`**: if (D, L) has a greatest element z, the names over (D, L) are isomorphic to the lexicographic product "names without seeds" × "names over D without z", with the first factor more important: N(X + 1) = N(X)·N(∅).
* `ord_lim`: the names over the elements below s form an initial part of the names over (D, L), and if there is no greatest element, each name lies in such a part.

The isomorphisms are functions of the model. (D, L) is any linear order; no well-order is used.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- F is an isomorphism of (D, L) onto (E, M). -/
def Iso (D L E M F : Set 𝔐.N) : Prop := ∃ f : IsFun F, (∀ x, x ∈ D → f.val x ∈ E) ∧ (∀ y, y ∈ E → ∃ x, x ∈ D ∧ f.val x = y) ∧ ∀ x, x ∈ D → ∀ y, y ∈ D → (Less L x y ↔ Less M (f.val x) (f.val y))
/-- The lexicographic product; the first place counts more. -/
def PrD (D E : Set 𝔐.N) : Set 𝔐.N := {p | p = pair (fst p) (snd p) ∧ fst p ∈ D ∧ snd p ∈ E}
def PrL (L M : Set 𝔐.N) : Set 𝔐.N := relSet fun p q => Less L (fst p) (fst q) ∨ fst p = fst q ∧ Less M (snd p) (snd q)

theorem no_seed (x : 𝔐.N) (h : x ∈ (∅ : Set 𝔐.N)) : False := h
theorem empty_set : (∅ : Set 𝔐.N) ∈ 𝔐.sets := by
  have e : ({x | ¬ x = x} : Set 𝔐.N) = ∅ := Set.eq_empty_of_forall_notMem fun x h => h rfl
  rw [← e]; exact set0 (by bdd)
theorem empty_lin {D L : Set 𝔐.N} (l : Lin D L) : Lin (∅ : Set 𝔐.N) L := l.sub empty_set fun x h => (no_seed x h).elim
theorem td_empty {t : 𝔐.N} (h : t ∈ TD (∅ : Set 𝔐.N)) : t = pair 0 (snd t) ∧ snd t ∈ Pw Set.univ (NLt 𝔐) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h2 with e | ⟨x, -, -, hx⟩
  · exact ⟨by rw [← e]; exact h1, h3⟩
  · exact (no_seed x hx).elim
theorem td_none {D : Set 𝔐.N} {l : 𝔐.N} (h : l ∈ Pw Set.univ (NLt 𝔐)) : pair 0 l ∈ TD D := ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact .inl rfl, by rw [snd_pair]; exact h⟩

/-- Terms with the same first part compare as their exponents. -/
theorem same_fst {L : Set 𝔐.N} {a l l' : 𝔐.N} (h : ¬ OLt L a a) : Less (TL L) (pair a l) (pair a l') ↔ Less (LexL (NLt 𝔐)) l l' := by
  rw [tl]; unfold TLt; rw [fst_pair, fst_pair, snd_pair, snd_pair]
  exact ⟨fun h' => (h'.resolve_left h).2, fun h' => .inr ⟨rfl, h'⟩⟩

/-- **Names without seeds: ω^(ω^ω).** -/
theorem ord_zero (L : Set 𝔐.N) : ∃ F, Iso (NmD ∅ L) (NmL L) (Pw (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐))) (LexL (LexL (NLt 𝔐))) F := by
  obtain ⟨f, hf⟩ := fun1 (𝔐 := 𝔐) (R := fun x y => IsSeq y ∧ len y = len x ∧ ∀ i, i < len x → ent y i = snd (ent x i)) (Sig0.sig1 (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.snd]))
    (fun x => seq_fn (g := fun i => snd (ent x i)) (by bdd [Fn0.ent, Fn0.snd]) _) fun x y z h k => seq_ext h.1 k.1 (h.2.1.trans k.2.1.symm) fun i hi => (h.2.2 i (h.2.1 ▸ hi)).trans (k.2.2 i (h.2.1 ▸ hi)).symm
  let R (t l : 𝔐.N) : Prop := t = pair 0 l
  have pR : PI (TL L) (LexL (NLt 𝔐)) R := by
    rintro t l t' l' rfl rfl
    exact ⟨same_fst (olt_zero 0), fun e => (pair_inj e).2, fun e => by rw [e]⟩
  have sR {x : 𝔐.N} (hx : x ∈ NmD ∅ L) : SeqR R x (f.val x) := ⟨hx.1, (hf x).1, (hf x).2.1.symm, fun i hi => by rw [(hf x).2.2 i hi]; exact (td_empty (hx.2.1 i hi)).1⟩
  refine ⟨_, f, fun x hx => ⟨(hf x).1, fun i hi => ?_, fun i hi j hj => ?_⟩, fun y hy => ?_, fun x hx y hy => (pR.seq _ _ _ _ (sR hx) (sR hy)).1⟩
  · have hi := (hf x).2.1 ▸ hi
    rw [(hf x).2.2 i hi]; exact (td_empty (hx.2.1 i hi)).2
  · have hi := (hf x).2.1 ▸ hi
    exact fun h => hx.2.2 i hi j hj ((pR _ _ _ _ ((sR hx).2.2.2 j (hj.trans hi)) ((sR hx).2.2.2 i hi)).1.mpr h)
  · obtain ⟨x, x1, x2, x3⟩ := seq_fn (g := fun i => pair 0 (ent y i)) (by bdd [Fn0.ent]) (len y)
    have hx : x ∈ NmD ∅ L := ⟨x1, fun i hi => by rw [x3 i (x2 ▸ hi)]; exact td_none (hy.2.1 i (x2 ▸ hi)), fun i hi j hj => by
      rw [x3 i (x2 ▸ hi), x3 j (hj.trans (x2 ▸ hi)), same_fst (olt_zero 0)]; exact hy.2.2 i (x2 ▸ hi) j hj⟩
    refine ⟨x, hx, seq_ext (hf x).1 hy.1 ((hf x).2.1.trans x2) fun i hi => ?_⟩
    have hi := (hf x).2.1 ▸ hi
    rw [(hf x).2.2 i hi, x3 i (x2 ▸ hi), snd_pair]

section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l

/-- **The names over the elements below s are an initial part of all names.** -/
theorem ord_init {s : 𝔐.N} (hs : s ∈ D) {x y : 𝔐.N} (hx : x ∈ NmD {a | a ∈ D ∧ Less L a s} L) (hy : y ∈ NmD D L) (h : Less (NmL L) y x) : y ∈ NmD {a | a ∈ D ∧ Less L a s} L := by
  refine ⟨hy.1, fun i hi => ?_, hy.2.2⟩
  -- the first entry of y is not above the first entry of x
  obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp h
  have hi0 : 0 < len y := zero_le.trans_lt hi
  have hx0 : 0 < len x := zero_le.trans_lt k1
  have t0 := hx.2.1 0 hx0
  have first : ¬ Less (TL L) (ent x 0) (ent y 0) := by
    rcases zero_or_succ k with rfl | ⟨k, rfl⟩
    · have := (k4.resolve_left hi0.ne).2
      have hD : ent x 0 ∈ TD D := ⟨t0.1, t0.2.1.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, d.1⟩, t0.2.2⟩
      exact (td_lin l).asymm (hy.2.1 0 hi0) hD this
    · rw [k3 0 (pos_iff_ne_zero.mpr (succ_ne_zero k))]
      have hD : ent x 0 ∈ TD D := ⟨t0.1, t0.2.1.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, d.1⟩, t0.2.2⟩
      exact (td_lin l).irr _ hD
  have hD : ent x 0 ∈ TD D := ⟨t0.1, t0.2.1.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, d.1⟩, t0.2.2⟩
  have hyi := hy.2.1 i hi
  have le : ¬ Less (TL L) (ent x 0) (ent y i) := by
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · exact first
    · exact nlt_trans (td_lin l) hyi (hy.2.1 0 hi0) hD (hy.2.2 _ hi 0 (pos_iff_ne_zero.mpr (succ_ne_zero i))) first
  refine ⟨hyi.1, ?_, hyi.2.2⟩
  rcases hyi.2.1 with e | ⟨a, a1, a2, a3⟩
  · exact .inl e
  · refine .inr ⟨a, a1, a2, a3, ?_⟩
    by_contra c
    refine le (tl.mpr (.inl ?_))
    rw [a2]
    rcases t0.2.1 with e | ⟨b, -, b2, b3, b4⟩
    · rw [e]; exact zero_olt _
    · rw [b2]; refine olt_succ.mpr ?_
      rcases l.tot a s a3 hs with q | q | q
      · exact absurd q c
      · rw [q]; exact b4
      · exact l.tr _ _ _ b3 hs a3 b4 q

/-- **Without a greatest element every name lies in such a part.** -/
theorem ord_lim (no : ∀ x, x ∈ D → ∃ y, y ∈ D ∧ Less L x y) (ne : ∃ x, x ∈ D) {x : 𝔐.N} (hx : x ∈ NmD D L) : ∃ s, s ∈ D ∧ x ∈ NmD {a | a ∈ D ∧ Less L a s} L := by
  by_cases x0 : 0 < len x
  · obtain ⟨s, hs, lt⟩ : ∃ s, s ∈ D ∧ (fst (ent x 0) = 0 ∨ ∃ a, fst (ent x 0) = a + 1 ∧ Less L a s) := by
      rcases (hx.2.1 0 x0).2.1 with e | ⟨a, -, a2, a3⟩
      · obtain ⟨s, hs⟩ := ne; exact ⟨s, hs, .inl e⟩
      · obtain ⟨s, hs, h⟩ := no a a3; exact ⟨s, hs, .inr ⟨a, a2, h⟩⟩
    refine ⟨s, hs, hx.1, fun i hi => ?_, hx.2.2⟩
    have hi' := hx.2.1 i hi
    refine ⟨hi'.1, ?_, hi'.2.2⟩
    rcases hi'.2.1 with e | ⟨b, b1, b2, b3⟩
    · exact .inl e
    · refine .inr ⟨b, b1, b2, b3, ?_⟩
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · rcases lt with e | ⟨a, a2, a3⟩
        · exact absurd (b2.symm.trans e) (succ_ne_zero b)
        · rw [succ_inj _ _ (b2.symm.trans a2)]; exact a3
      · have le := hx.2.2 _ hi 0 (pos_iff_ne_zero.mpr (succ_ne_zero i))
        rcases lt with e | ⟨a, a2, a3⟩
        · exact absurd (tl.mpr (.inl (by rw [e, b2]; exact zero_olt b))) le
        · have ha : a ∈ D := by
            rcases (hx.2.1 0 x0).2.1 with e | ⟨a', -, e, h⟩
            · exact absurd (a2.symm.trans e) (succ_ne_zero a)
            · rw [succ_inj _ _ (a2.symm.trans e)]; exact h
          rcases l.tot b a b3 ha with q | q | q
          · exact l.tr _ _ _ b3 ha hs q a3
          · exact q ▸ a3
          · exact absurd (tl.mpr (.inl (by rw [a2, b2]; exact olt_succ.mpr q))) le
  · obtain ⟨s, hs⟩ := ne
    exact ⟨s, hs, hx.1, fun i hi => absurd (zero_le.trans_lt hi) x0, hx.2.2⟩

/-- **One more element on top: N(X + 1) = N(X)·N(∅).** z is the greatest element of (D, L). -/
theorem ord_succ {z : 𝔐.N} (hz : z ∈ D) (top : ∀ x, x ∈ D → ¬ Less L z x) :
    ∃ F, Iso (NmD D L) (NmL L) (PrD (NmD ∅ L) (NmD {a | a ∈ D ∧ ¬ a = z} L)) (PrL (NmL L) (NmL L)) F := by
  have hD := l.dom
  set D0 : Set 𝔐.N := {a | a ∈ D ∧ ¬ a = z}
  have hD0 : D0 ∈ 𝔐.sets := set0 (by bdd [Fn0.memF hD])
  have l0 : Lin D0 L := l.sub hD0 fun x h => h.1
  have le := empty_lin l
  have lT := td_lin l
  have m0 := (names_lin l0).dom
  have me := (names_lin le).dom
  have m := (names_lin l).dom
  have oz : ¬ OLt L (z + 1) (z + 1) := fun h => l.irr z hz (olt_succ.mp h)
  -- a term is of the form (z, …) or below all of these
  have low {t : 𝔐.N} (ht : t ∈ TD D) (h : ¬ fst t = z + 1) : t ∈ TD D0 ∧ ∀ t', fst t' = z + 1 → Less (TL L) t t' := by
    rcases ht.2.1 with e | ⟨a, a1, a2, a3⟩
    · exact ⟨⟨ht.1, .inl e, ht.2.2⟩, fun t' e' => tl.mpr (.inl (by rw [e, e']; exact zero_olt z))⟩
    · have n : ¬ a = z := fun e => h (by rw [a2, e])
      refine ⟨⟨ht.1, .inr ⟨a, a1, a2, a3, n⟩, ht.2.2⟩, fun t' e' => tl.mpr (.inl ?_)⟩
      rw [a2, e']; refine olt_succ.mpr ?_
      rcases l.tot a z a3 hz with q | q | q
      exacts [q, absurd q n, absurd q (top a a3)]
  have low' {t : 𝔐.N} (ht : t ∈ TD D0) : t ∈ TD D ∧ ¬ fst t = z + 1 := by
    rcases ht.2.1 with e | ⟨a, a1, a2, a3⟩
    · exact ⟨⟨ht.1, .inl e, ht.2.2⟩, fun h => succ_ne_zero z (h.symm.trans e)⟩
    · exact ⟨⟨ht.1, .inr ⟨a, a1, a2, a3.1⟩, ht.2.2⟩, fun h => a3.2 (succ_inj _ _ (a2.symm.trans h))⟩
  -- x consists of the terms of a, with the seed z, and of the terms of b
  let Sp (x a b : 𝔐.N) : Prop := len x = len a + len b ∧ (∀ i, i < len a → ent x i = pair (z + 1) (snd (ent a i))) ∧ ∀ i, i < len b → ent x (len a + i) = ent b i
  have sp_ex {x : 𝔐.N} (hx : x ∈ NmD D L) : ∃ a b, a ∈ NmD ∅ L ∧ b ∈ NmD D0 L ∧ Sp x a b := by
    obtain ⟨k, hk, mk⟩ := sig_least (P := fun k => k = len x ∨ (k < len x ∧ ¬ fst (ent x k) = z + 1)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent, Fn0.fst])) (.inl rfl)
    have kl : k ≤ len x := hk.elim le_of_eq fun h => h.1.le
    have up (i) (hi : i < k) : fst (ent x i) = z + 1 := by by_contra c; exact mk i hi (.inr ⟨hi.trans_le kl, c⟩)
    have dn (i) (hi : i < len x) (q : k ≤ i) : ¬ fst (ent x i) = z + 1 := by
      have h := hk.resolve_left fun e => absurd (q.trans_lt hi) (e ▸ RCA0.irrefl _)
      rcases q.lt_or_eq with q | rfl
      · exact fun e => hx.2.2 i hi k q ((low (hx.2.1 k h.1) h.2).2 _ e)
      · exact h.2
    obtain ⟨n, e⟩ := (RCA0.le_iff _ _).mp kl
    obtain ⟨a, a1, a2, a3⟩ := seq_fn (g := fun i => pair 0 (snd (ent x i))) (by bdd [Fn0.ent, Fn0.snd]) k
    obtain ⟨b, b1, b2, b3⟩ := seq_fn (g := fun i => ent x (k + i)) (by bdd [Fn0.ent]) n
    refine ⟨a, b, ⟨a1, fun i hi => ?_, fun i hi j hj => ?_⟩, ⟨b1, fun i hi => ?_, fun i hi j hj => ?_⟩, by rw [a2, b2]; exact e, fun i hi => ?_, fun i hi => ?_⟩
    · have hi := a2 ▸ hi; rw [a3 i hi]; exact td_none (hx.2.1 i (hi.trans_le kl)).2.2
    · have hi := a2 ▸ hi
      rw [a3 i hi, a3 j (hj.trans hi)]
      intro h
      have h := (same_fst (L := L) (olt_zero 0)).mp h
      refine hx.2.2 i (hi.trans_le kl) j hj ?_
      rw [(hx.2.1 i (hi.trans_le kl)).1, (hx.2.1 j ((hj.trans hi).trans_le kl)).1, up i hi, up j (hj.trans hi)]; exact (same_fst oz).mpr h
    · have hi := b2 ▸ hi; have q : k + i < len x := e ▸ add_lt_add_right hi k
      rw [b3 i hi]; exact (low (hx.2.1 _ q) (dn _ q le_self_add)).1
    · have hi := b2 ▸ hi; have q : k + i < len x := e ▸ add_lt_add_right hi k
      rw [b3 i hi, b3 j (hj.trans hi)]; exact hx.2.2 _ q _ (add_lt_add_right hj k)
    · have hi := a2 ▸ hi; rw [a3 i hi, snd_pair, ← up i hi]; exact (hx.2.1 i (hi.trans_le kl)).1
    · rw [a2, b3 i (b2 ▸ hi)]
  -- the order
  have cmp {x y a b a' b' : 𝔐.N} (ha : a ∈ NmD ∅ L) (ha' : a' ∈ NmD ∅ L) (hb : b ∈ NmD D0 L) (hb' : b' ∈ NmD D0 L) (h : Sp x a b) (h' : Sp y a' b') (k : Less (NmL L) x y) : Less (NmL L) a a' ∨ a = a' ∧ Less (NmL L) b b' := by
    obtain ⟨e1, e2, e3⟩ := h
    obtain ⟨e1', e2', e3'⟩ := h'
    obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp k
    have tx (i) (hi : i < len x) : (i < len a ∧ fst (ent x i) = z + 1) ∨ (len a ≤ i ∧ ¬ fst (ent x i) = z + 1 ∧ ∀ t', fst t' = z + 1 → Less (TL L) (ent x i) t') := by
      rcases lt_or_ge i (len a) with q | q
      · exact .inl ⟨q, by rw [e2 i q, fst_pair]⟩
      · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp q
        have hj : j < len b := lt_of_add_lt_add_left (e1 ▸ hi)
        have := low' (hb.2.1 j hj)
        exact .inr ⟨q, by rw [e3 j hj]; exact this.2, by rw [e3 j hj]; exact (low this.1 this.2).2⟩
    have ty (i) (hi : i < len y) : (i < len a' ∧ fst (ent y i) = z + 1) ∨ (len a' ≤ i ∧ ¬ fst (ent y i) = z + 1) := by
      rcases lt_or_ge i (len a') with q | q
      · exact .inl ⟨q, by rw [e2' i q, fst_pair]⟩
      · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp q
        have hj : j < len b' := lt_of_add_lt_add_left (e1' ▸ hi)
        exact .inr ⟨q, by rw [e3' j hj]; exact (low' (hb'.2.1 j hj)).2⟩
    have aa {i} (hi : i < len a) (hi' : i < len a') (e : ent x i = ent y i) : ent a i = ent a' i := by
      rw [e2 i hi, e2' i hi'] at e
      rw [(td_empty (ha.2.1 i hi)).1, (td_empty (ha'.2.1 i hi')).1, (pair_inj e).2]
    rcases lt_or_ge k (len a') with q | q
    · refine .inl (lexL.mpr ?_)
      have ka : k ≤ len a := not_lt.mp fun c => by
        have h1 := (tx (len a) (c.trans_le k2)).resolve_left fun h => RCA0.irrefl _ h.1
        rw [k3 _ c, e2' _ (c.trans q), fst_pair] at h1; exact h1.2.1 rfl
      refine ⟨k, q, ka, fun i hi => aa (hi.trans_le ka) (hi.trans q) (k3 i hi), ?_⟩
      rcases ka.lt_or_eq with c | c
      · refine .inr ⟨c, ?_⟩
        have h4 := (k4.resolve_left (c.trans_le (e1 ▸ le_self_add)).ne).2
        rw [e2 k c, e2' k q] at h4
        rw [(td_empty (ha.2.1 k c)).1, (td_empty (ha'.2.1 k q)).1]
        exact (same_fst (olt_zero 0)).mpr ((same_fst oz).mp h4)
      · exact .inl c
    · -- the terms with the seed z are the same
      have h1 : ¬ fst (ent y k) = z + 1 := ((ty k k1).resolve_left fun h => absurd h.1 (not_lt.mpr q)).2
      have ea : len a = len a' := by
        refine le_antisymm (not_lt.mp fun c => ?_) (not_lt.mp fun c => ?_)
        · have t1 : fst (ent x (len a')) = z + 1 := by rw [e2 _ c, fst_pair]
          have cx : len a' < len x := c.trans_le (e1 ▸ le_self_add)
          rcases q.lt_or_eq with r | r
          · rw [k3 _ r] at t1
            exact ((ty _ (r.trans k1)).resolve_left fun h => RCA0.irrefl _ h.1).2 t1
          · have h4 := (k4.resolve_left (r ▸ cx).ne).2
            have yk : ent y k ∈ TD D := by
              obtain ⟨j, e⟩ := (RCA0.le_iff _ _).mp q
              have hj : j < len b' := lt_of_add_lt_add_left (by rw [← e, ← e1']; exact k1)
              rw [e, e3' j hj]; exact (low' (hb'.2.1 j hj)).1
            have xk : ent x k ∈ TD D := by
              have c' : k < len a := r ▸ c
              rw [e2 k c']; exact ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact .inr ⟨z, lt_succ_self z, rfl, hz⟩, by rw [snd_pair]; exact (ha.2.1 k c').2.2⟩
            exact lT.asymm xk yk h4 ((low yk h1).2 _ (r ▸ t1))
        · have r := c.trans_le q
          have := ((tx _ (r.trans_le k2)).resolve_left fun h => RCA0.irrefl _ h.1).2.1
          rw [k3 _ r, e2' _ c, fst_pair] at this; exact this rfl
      refine .inr ⟨seq_ext ha.1 ha'.1 ea fun i hi => aa hi (ea ▸ hi) (k3 i ((ea ▸ hi : i < len a').trans_le q)), lexL.mpr ?_⟩
      obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp q
      have j1 : j < len b' := lt_of_add_lt_add_left (e1' ▸ k1)
      have j2 : j ≤ len b := le_of_add_le_add_left (by rw [← ea, ← e1] at *; exact k2 : len a' + j ≤ len a' + len b)
      refine ⟨j, j1, j2, fun i hi => ?_, ?_⟩
      · rw [← e3 i (hi.trans_le j2), ← e3' i (hi.trans j1), ea]; exact k3 _ (add_lt_add_right hi _)
      · rcases k4 with r | ⟨r, r'⟩
        · exact .inl (RCA0.cancel (len a') _ _ (by rw [r, e1, ea]))
        · have r1 : j < len b := by rw [e1, ea] at r; exact lt_of_add_lt_add_left r
          exact .inr ⟨r1, by rw [← e3 j r1, ← e3' j j1, ea]; exact r'⟩
  have o := names_lin l
  have oe := names_lin le
  have o0 := names_lin l0
  have mk {a b : 𝔐.N} (ha : a ∈ NmD ∅ L) (hb : b ∈ NmD D0 L) : ∃ x, x ∈ NmD D L ∧ Sp x a b := by
    obtain ⟨x, x1, x2, x3⟩ := exists_seq (R := fun i y => (i < len a ∧ y = pair (z + 1) (snd (ent a i))) ∨ ∃ j, j < len b ∧ (i = len a + j ∧ y = ent b j)) (by bdd [Fn0.len, Fn0.ent, Fn0.snd]) (len a + len b) fun i hi => by
      rcases lt_or_ge i (len a) with q | q
      · exact ⟨_, .inl ⟨q, rfl⟩⟩
      · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp q; exact ⟨_, .inr ⟨j, lt_of_add_lt_add_left hi, rfl, rfl⟩⟩
    have e1 (i) (hi : i < len a) : ent x i = pair (z + 1) (snd (ent a i)) := ((x3 i (hi.trans_le le_self_add)).resolve_right fun ⟨j, _, e, _⟩ => absurd hi (not_lt.mpr (e ▸ le_self_add))).2
    have e2 (j) (hj : j < len b) : ent x (len a + j) = ent b j := by
      obtain ⟨j', -, e, h⟩ := (x3 _ (add_lt_add_right hj _)).resolve_left fun q => absurd q.1 (not_lt.mpr le_self_add)
      rw [h, RCA0.cancel _ _ _ e]
    refine ⟨x, ⟨x1, fun i hi => ?_, fun i hi j hj => ?_⟩, x2, e1, e2⟩
    · rcases lt_or_ge i (len a) with q | q
      · rw [e1 i q]; exact ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact .inr ⟨z, lt_succ_self z, rfl, hz⟩, by rw [snd_pair]; exact (ha.2.1 i q).2.2⟩
      · obtain ⟨j, rfl⟩ := (RCA0.le_iff _ _).mp q
        have hj := lt_of_add_lt_add_left (x2 ▸ hi); rw [e2 j hj]; exact (low' (hb.2.1 j hj)).1
    · rcases lt_or_ge i (len a) with q | q
      · rw [e1 i q, e1 j (hj.trans q), same_fst oz]
        intro h
        refine ha.2.2 i q j hj ?_
        rw [(td_empty (ha.2.1 i q)).1, (td_empty (ha.2.1 j (hj.trans q))).1]; exact (same_fst (olt_zero 0)).mpr h
      · obtain ⟨i', rfl⟩ := (RCA0.le_iff _ _).mp q
        have hi' := lt_of_add_lt_add_left (x2 ▸ hi)
        rw [e2 i' hi']
        have hh := low' (hb.2.1 i' hi')
        rcases lt_or_ge j (len a) with r | r
        · rw [e1 j r]
          refine lT.asymm hh.1 ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact .inr ⟨z, lt_succ_self z, rfl, hz⟩, by rw [snd_pair]; exact (ha.2.1 j r).2.2⟩ ((low hh.1 hh.2).2 _ (fst_pair _ _))
        · obtain ⟨j', rfl⟩ := (RCA0.le_iff _ _).mp r
          have hj' := lt_of_add_lt_add_left hj
          rw [e2 j' (hj'.trans hi')]; exact hb.2.2 i' hi' j' hj'
  have uni {x a b a' b' : 𝔐.N} (hx : x ∈ NmD D L) (ha : a ∈ NmD ∅ L) (ha' : a' ∈ NmD ∅ L) (hb : b ∈ NmD D0 L) (hb' : b' ∈ NmD D0 L) (h : Sp x a b) (h' : Sp x a' b') : a = a' ∧ b = b' := by
    have key {a b a' b' : 𝔐.N} (hb : b ∈ NmD D0 L) (h : Sp x a b) (h' : Sp x a' b') : ¬ len a < len a' := fun c => by
      have t : fst (ent x (len a)) = z + 1 := by rw [h'.2.1 _ c, fst_pair]
      have hj : 0 < len b := by
        have := c.trans_le (h'.1 ▸ le_self_add : len a' ≤ len x); rw [h.1] at this
        exact lt_of_add_lt_add_left (a := len a) (by rwa [RCA0.add_zero])
      have := h.2.2 0 hj; rw [RCA0.add_zero] at this; rw [this] at t
      exact (low' (hb.2.1 0 hj)).2 t
    have ea := le_antisymm (not_lt.mp (key hb' h' h)) (not_lt.mp (key hb h h'))
    have eb : len b = len b' := RCA0.cancel (len a) _ _ (by rw [← h.1, h'.1, ea])
    refine ⟨seq_ext ha.1 ha'.1 ea fun i hi => ?_, seq_ext hb.1 hb'.1 eb fun i hi => ?_⟩
    · have e := (h.2.1 i hi).symm.trans (h'.2.1 i (ea ▸ hi))
      rw [(td_empty (ha.2.1 i hi)).1, (td_empty (ha'.2.1 i (ea ▸ hi))).1, (pair_inj e).2]
    · rw [← h.2.2 i hi, ← h'.2.2 i (eb ▸ hi), ea]
  obtain ⟨f, hf⟩ := fun1 (𝔐 := 𝔐) (R := fun x p => (x ∈ NmD D L ∧ (p = pair (fst p) (snd p) ∧ fst p ∈ NmD ∅ L ∧ snd p ∈ NmD D0 L ∧ Sp x (fst p) (snd p))) ∨ (¬ x ∈ NmD D L ∧ p = 0))
    (Sig0.sig1 (by bdd [Fn0.memF m, Fn0.memF me, Fn0.memF m0, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd])) (fun x => by
      by_cases hx : x ∈ NmD D L
      · obtain ⟨a, b, ha, hb, h⟩ := sp_ex hx
        exact ⟨pair a b, .inl ⟨hx, by rw [fst_pair, snd_pair], by rwa [fst_pair], by rwa [snd_pair], by rwa [fst_pair, snd_pair]⟩⟩
      · exact ⟨0, .inr ⟨hx, rfl⟩⟩) (by
      rintro x p q (⟨hx, p1, p2, p3, p4⟩ | h) (⟨hx', q1, q2, q3, q4⟩ | h')
      · obtain ⟨e, e'⟩ := uni hx p2 q2 p3 q3 p4 q4; rw [p1, q1, e, e']
      · exact absurd hx h'.1
      · exact absurd hx' h.1
      · exact h.2.trans h'.2.symm)
  have hf {x : 𝔐.N} (hx : x ∈ NmD D L) := ((hf x).resolve_right fun h => h.1 hx).2
  refine ⟨_, f, fun x hx => ⟨(hf hx).1, (hf hx).2.1, (hf hx).2.2.1⟩, fun p ⟨p1, p2, p3⟩ => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨x, hx, h⟩ := mk p2 p3
    obtain ⟨e, e'⟩ := uni hx (hf hx).2.1 p2 (hf hx).2.2.1 p3 (hf hx).2.2.2 h
    exact ⟨x, hx, by rw [(hf hx).1, e, e', ← p1]⟩
  · obtain ⟨x1, x2, x3, x4⟩ := hf hx
    obtain ⟨y1, y2, y3, y4⟩ := hf hy
    refine Iff.trans ?_ mem_relSet.symm
    refine ⟨cmp x2 y2 x3 y3 x4 y4, fun h => ?_⟩
    rcases o.tot x y hx hy with c | c | c
    · exact c
    · subst c; rcases h with h | h
      exacts [absurd h (oe.irr _ x2), absurd h.2 (o0.irr _ x3)]
    · exfalso
      rcases cmp y2 x2 y3 x3 y4 x4 c with q | ⟨q, q'⟩ <;> rcases h with h | ⟨h, h'⟩
      · exact oe.asymm x2 y2 h q
      · exact oe.irr _ x2 (h ▸ q)
      · exact oe.irr _ x2 (q ▸ h)
      · exact o0.asymm x3 y3 h' q'
end

end LogicUnity.CrossRepo.WeakBase.Clr

#print axioms LogicUnity.CrossRepo.WeakBase.Clr.ord_zero
#print axioms LogicUnity.CrossRepo.WeakBase.Clr.ord_init
#print axioms LogicUnity.CrossRepo.WeakBase.Clr.ord_lim
#print axioms LogicUnity.CrossRepo.WeakBase.Clr.ord_succ

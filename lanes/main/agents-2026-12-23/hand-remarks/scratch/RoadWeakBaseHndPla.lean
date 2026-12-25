import LogicUnity.CrossRepo.RoadWeakBaseOccUp

/-!
# WEAK BASE: minimal elements of sets of copies in ω^X are IΣ⁰₂, not BΣ⁰₂

For closed sets of names in N(X) every seed of a copy is a member of the copy, and minimal elements of sets of copies cost BΣ⁰₂ (`min_iff`). In the worlds ω^X the exponents of the members are in general not members, only the partial sums are. If ω^a + ω^b goes down, a may go down and b up. So the exponents become constant one after the other, and not each by itself.

* `MinAtB D L B`: along (D, L), for ξ ↦ B + ξ, each nonempty set of the model that consists of copies of one closed tuple has a minimal element for the order place by place. `MinB 𝔐`: this for all well-orders and all B.
* **`minB_iff`**: in every model of RCA₀, `MinB 𝔐 ↔ ISig2 𝔐`. **`min0_iff`**: B = 0, the level without a named map, is enough.
* **`minB_fix`**: for closed tuples with a standard number of members RCA₀ is enough, for every B.

From IΣ⁰₂: go through all exponents, one after the other, and each time take the least value; "there is a copy in C that is best up to the exponent number N" is Σ⁰₂.
To IΣ⁰₂: let the induction fail for `P x = ∃ y ∀ z, R x y z` at n. Let g i s be the least y that is not refuted for i at the stage s. In the block i of the well-order, of i ≤ n, put a new point at each stage at which some g j with j ≤ i changes: below the last point if only g i has changed, else above all former points of the block. A descending sequence in one block i would show that all g j with j < i are bounded and g i is not; but P is inductive.
The last points in the blocks n, …, 0 form a decreasing sequence, and its partial sums form a closed tuple. At each later stage where g i changes, i least, the point in the block i goes down and those in the blocks before it stay. This happens after every stage, since g n is not bounded.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Hnd
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Minimal elements in all nonempty sets of copies**, for the order place by place, along one order and for one map ξ ↦ B + ξ. -/
def MinAtB (D L : Set 𝔐.N) (B : 𝔐.N) : Prop := ∀ y, ClosedB D L B y → ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopB D L B y c) →
  ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS L (ent c p) (ent c' p)) → c' = c
variable (𝔐) in
/-- The same for all well-orders and all B. -/
def MinB : Prop := ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → MinAtB D L B

/-! ### From IΣ⁰₂ to minimal elements -/

/-- k is the number of an exponent of y. -/
def Vx (y k : 𝔐.N) : Prop := k = pair (fst k) (snd k) ∧ (fst k < len y ∧ snd k < len (ent y (fst k)))
/-- The exponent number k. -/
noncomputable def xp (c k : 𝔐.N) : 𝔐.N := ent (ent c (fst k)) (snd k)
/-- c' is lexicographically below c, with a difference before N. -/
def Low (L : Set 𝔐.N) (y N c c' : 𝔐.N) : Prop := ∃ k, k < N ∧ (Vx y k ∧ ((∀ j, j < k → Vx y j → xp c' j = xp c j) ∧ Less L (xp c' k) (xp c k)))

theorem Vx.sig {n : ℕ} {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Vx (a v) (b v) := by
  refine Sig0.app2 (P := Vx) ?_ ha hb; unfold Vx; bdd [Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem xp_fn {n : ℕ} {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Fn0 fun v => xp (a v) (b v) := .ent (.ent ha (.fst hb)) (.snd hb)

section
variable {D L : Set 𝔐.N} (w : WO D L) {B y : 𝔐.N} (hB : B ∈ Pw D L) (hy : ClosedB D L B y) {C : Set 𝔐.N} (hC : C ∈ 𝔐.sets) (sub : ∀ c, c ∈ C → CopB D L B y c)
include w hB hy hC sub

/-- One more exponent. -/
theorem low_step {N c : 𝔐.N} (hc : c ∈ C) (h : ∀ c', c' ∈ C → ¬ Low L y N c c') : ∃ c₁, c₁ ∈ C ∧ ∀ c', c' ∈ C → ¬ Low L y (N + 1) c₁ c' := by
  have l := w.toLin
  by_cases v : Vx y N
  · have dm {c : 𝔐.N} (h : c ∈ C) : xp c N ∈ D := (((sub c h).form l hB hy).dom _ v.2.1).2.2 _ v.2.2
    obtain ⟨c₁, ⟨h1, h2⟩, h3⟩ := w.min_val (S := fun c' => c' ∈ C ∧ ∀ j, j < N → Vx y j → xp c' j = xp c j) (by bdd [Vx.sig, xp_fn]) (g := fun c' => xp c' N) (xp_fn (.var 0) (.const N)) (fun c h => dm h.1) (a := c) ⟨hc, fun _ _ _ => rfl⟩
    refine ⟨c₁, h1, fun c' h' ⟨k, kN, vk, a1, a2⟩ => ?_⟩
    rcases (lt_succ _ _).mp kN with q | rfl
    · exact h c' h' ⟨k, q, vk, fun j hj vj => (a1 j hj vj).trans (h2 j (hj.trans q) vj), h2 k q vk ▸ a2⟩
    · exact h3 c' ⟨h', fun j hj vj => (a1 j hj vj).trans (h2 j hj vj)⟩ a2
  · refine ⟨c, hc, fun c' h' ⟨k, kN, vk, a⟩ => ?_⟩
    rcases (lt_succ _ _).mp kN with q | rfl
    exacts [h c' h' ⟨k, q, vk, a⟩, v vk]

omit hC in
/-- A copy that is best for all exponents is minimal. -/
theorem low_min {N c : 𝔐.N} (hN : ∀ k, Vx y k → k < N) (hc : c ∈ C) (h : ∀ c', c' ∈ C → ¬ Low L y N c c') : ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS L (ent c p) (ent c' p)) → c' = c := by
  have l := w.toLin
  intro c' h' le
  have F := (sub c hc).form l hB hy
  have F' := (sub c' h').form l hB hy
  suffices e : ∀ k, Vx y k → xp c' k = xp c k by
    refine seq_ext F'.seq.1 F.seq.1 (F'.seq.2.trans F.seq.2.symm) fun p hp => ?_
    have hp := F'.seq.2 ▸ hp
    obtain ⟨a1, a2, -⟩ := F'.dom p hp; obtain ⟨b1, b2, -⟩ := F.dom p hp
    refine seq_ext a1 b1 (a2.trans b2.symm) fun i hi => ?_
    have := e (pair p i) (by unfold Vx; rw [fst_pair, snd_pair]; exact ⟨rfl, hp, a2 ▸ hi⟩)
    simpa only [xp, fst_pair, snd_pair] using this
  by_contra no
  push Not at no
  obtain ⟨k₀, v₀, n₀⟩ := no
  obtain ⟨k, ⟨v, ne⟩, mk⟩ := sig_least (P := fun k => Vx y k ∧ ¬ xp c' k = xp c k) (Sig0.sig1 (by bdd [Vx.sig, xp_fn])) ⟨v₀, n₀⟩
  have same (j : 𝔐.N) (hj : j < k) (vj : Vx y j) : xp c' j = xp c j := by by_contra q; exact mk j hj ⟨vj, q⟩
  obtain ⟨b1, b2, b3⟩ := F.dom _ v.2.1; obtain ⟨a1, a2, a3⟩ := F'.dom _ v.2.1
  rcases l.tot _ _ (a3 _ v.2.2) (b3 _ v.2.2) with q | q | q
  · exact h c' h' ⟨k, hN k v, v, same, q⟩
  · exact ne q
  · refine le _ v.2.1 ⟨snd k, a2.symm ▸ v.2.2, (b2.symm ▸ v.2.2).le, fun i hi => ?_, .inr ⟨b2.symm ▸ v.2.2, q⟩⟩
    have := same (pair (fst k) i) (by
      conv_rhs => rw [v.1]
      exact lt_of_le_of_ne (pair_mono le_rfl hi.le) fun e => hi.ne (pair_inj e).2) (by unfold Vx; rw [fst_pair, snd_pair]; exact ⟨rfl, v.2.1, hi.trans v.2.2⟩)
    simp only [xp, fst_pair, snd_pair] at this
    exact this.symm
end

theorem vx_lt {D L : Set 𝔐.N} (l : Lin D L) {B y k : 𝔐.N} (hy : ClosedB D L B y) (h : Vx y k) : k < pair (len y) (len y) + 1 := by
  rw [h.1]; exact (lt_succ_le _ _).mpr (pair_mono h.2.1.le (h.2.2.trans (mem_len l hy h.2.1)).le)

/-- **IΣ⁰₂ gives minimal elements.** -/
theorem minB_of_isig (H : ISig2 𝔐) : MinB 𝔐 := by
  intro D L w B hB y hy C hC ⟨c₀, h₀⟩ sub
  have hL := w.toLin.graph
  obtain ⟨c, h⟩ := H (fun N c c' => c ∈ C ∧ (c' ∈ C → ¬ Low L y N c c')) (by unfold Low; bdd [Vx.sig, xp_fn, Fn0.less hL]) ⟨c₀, fun c' => ⟨h₀, fun _ ⟨k, hk, _⟩ => not_lt_zero k hk⟩⟩
    (fun N ⟨c, h⟩ => by obtain ⟨c₁, h1, h2⟩ := low_step w hB hy hC sub (h 0).1 fun c' => (h c').2; exact ⟨c₁, fun c' => ⟨h1, h2 c'⟩⟩) (pair (len y) (len y) + 1)
  exact ⟨c, (h 0).1, low_min w hB hy sub (fun _ => vx_lt w.toLin hy) (h 0).1 fun c' => (h c').2⟩

/-- **For closed tuples with a standard number of members RCA₀ is enough**, for every B. -/
theorem minB_fix (n : ℕ) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) {y : 𝔐.N} (hy : ClosedB D L B y) (hn : len y = (n : 𝔐.N)) {C : Set 𝔐.N} (hC : C ∈ 𝔐.sets) (ne : ∃ c, c ∈ C)
    (sub : ∀ c, c ∈ C → CopB D L B y c) : ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < len y → ¬ LexS L (ent c p) (ent c' p)) → c' = c := by
  have key : ∀ N : ℕ, ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → ¬ Low L y (N : 𝔐.N) c c' := by
    intro N
    induction N with
    | zero => obtain ⟨c, h⟩ := ne; exact ⟨c, h, fun _ _ ⟨k, hk, _⟩ => absurd (Nat.cast_zero (R := 𝔐.N) ▸ hk) (not_lt_zero k)⟩
    | succ N ih => obtain ⟨c, h1, h2⟩ := ih; rw [Nat.cast_succ]; exact low_step w hB hy hC sub h1 h2
  obtain ⟨c, h1, h2⟩ := key ((n + n) * (n + n) + n + 1)
  refine ⟨c, h1, low_min w hB hy sub (fun k v => ?_) h1 h2⟩
  have := vx_lt w.toLin hy v
  rw [hn] at this
  simpa only [pair, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using this

/-! ### From minimal elements to IΣ⁰₂ -/

section
variable {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) {g : 𝔐.N → 𝔐.N → 𝔐.N} (G : Appr R g)

/-- The first i approximations are the same at the stages s and t. -/
def EqT (g : 𝔐.N → 𝔐.N → 𝔐.N) (i s t : 𝔐.N) : Prop := ∀ j, j < i → g j s = g j t
/-- r is the first stage with the same approximations as s up to the number i. -/
def Fst (g : 𝔐.N → 𝔐.N → 𝔐.N) (i r s : 𝔐.N) : Prop := EqT g (i + 1) r s ∧ ∀ r', r' < r → ¬ EqT g (i + 1) r' s
/-- The order of the points (i, r): larger i first; in one block earlier stages first, but later stages first if only the approximation for i has changed between. -/
def BlL (g : 𝔐.N → 𝔐.N → 𝔐.N) (p q : 𝔐.N) : Prop :=
  fst q < fst p ∨ (fst p = fst q ∧ ((snd p < snd q ∧ ¬ EqT g (fst p) (snd p) (snd q)) ∨ (snd q < snd p ∧ EqT g (fst p) (snd p) (snd q))))
def BlX (g : 𝔐.N → 𝔐.N → 𝔐.N) (n p : 𝔐.N) : Prop := p = pair (fst p) (snd p) ∧ (fst p < n + 1 ∧ Fst g (fst p) (snd p) (snd p))

theorem EqT.symm {i s t : 𝔐.N} (h : EqT g i s t) : EqT g i t s := fun j hj => (h j hj).symm
theorem EqT.trans {i s t r : 𝔐.N} (h : EqT g i s t) (k : EqT g i t r) : EqT g i s r := fun j hj => (h j hj).trans (k j hj)
theorem EqT.down {i i' s t : 𝔐.N} (h : EqT g i s t) (q : i' ≤ i) : EqT g i' s t := fun j hj => h j (hj.trans_le q)
theorem Fst.uniq {i r r' s : 𝔐.N} (h : Fst g i r s) (k : Fst g i r' s) : r = r' := by
  rcases lt_trichotomy r r' with q | q | q
  exacts [absurd h.1 (k.2 _ q), q, absurd k.1 (h.2 _ q)]
theorem Fst.le {i r s : 𝔐.N} (h : Fst g i r s) : r ≤ s := not_lt.mp fun q => h.2 s q fun _ _ => rfl
theorem Fst.congr {i r s s' : 𝔐.N} (h : Fst g i r s) (e : EqT g (i + 1) s s') : Fst g i r s' := ⟨h.1.trans e, fun r' hr k => h.2 r' hr (k.trans e.symm)⟩
theorem Fst.self {i r s : 𝔐.N} (h : Fst g i r s) : Fst g i r r := h.congr h.1.symm

include G
/-- The stages with the same approximations form an interval. -/
theorem EqT.mid {i r s t : 𝔐.N} (h : EqT g i r t) (a : r ≤ s) (b : s ≤ t) : EqT g i r s := fun j hj => le_antisymm (G.mono a) (h j hj ▸ G.mono b)
theorem EqT.mid' {i r s t : 𝔐.N} (h : EqT g i r t) (a : r ≤ s) (b : s ≤ t) : EqT g i s t := (EqT.mid G h a b).symm.trans h

theorem eqT_sig {n : ℕ} {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => EqT g (a v) (b v) (c v) := by
  refine Sig0.app3 (P := EqT g) ?_ ha hb hc; unfold EqT; bdd [G.sig]
theorem fst_sig {n : ℕ} {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => Fst g (a v) (b v) (c v) := by
  refine Sig0.app3 (P := Fst g) ?_ ha hb hc; unfold Fst; bdd [eqT_sig G]
theorem fst_ex (i s : 𝔐.N) : ∃ r, Fst g i r s := sig_least (P := fun r => EqT g (i + 1) r s) (Sig0.sig1 (by bdd [eqT_sig G])) (a := s) fun _ _ => rfl

include hR in
/-- Bounded approximations have a limit. -/
theorem lim_ex {i b : 𝔐.N} (h : ∀ u, g i u ≤ b) : ∃ y, ∀ z, R i y z := by
  by_contra no
  push Not at no
  obtain ⟨u, hu⟩ := G.grow hR (b := b + 1) fun y _ => no y
  exact absurd ((lt_succ_self b).trans_le hu) (not_lt.mpr (h u))

theorem bl_lin (n : 𝔐.N) : Lin {p | BlX g n p} (relSet (BlL g)) where
  dom := set0 (by unfold BlX; bdd [fst_sig G, Fn0.fst, Fn0.snd])
  graph := relSet_mem (by unfold BlL; bdd [eqT_sig G, Fn0.fst, Fn0.snd])
  irr x _ h := by rcases mem_relSet.mp h with k | ⟨-, ⟨k, -⟩ | ⟨k, -⟩⟩ <;> exact RCA0.irrefl _ k
  tr x y z _ _ _ h k := by
    refine mem_relSet.mpr ?_
    rcases mem_relSet.mp h with h | ⟨e, h⟩ <;> rcases mem_relSet.mp k with k | ⟨e', k⟩
    · exact .inl (k.trans h)
    · exact .inl (e' ▸ h)
    · exact .inl (e ▸ k)
    · refine .inr ⟨e.trans e', ?_⟩
      rw [← e] at k
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases k with ⟨k, k'⟩ | ⟨k, k'⟩
      · exact .inl ⟨h.trans k, fun q => h' (EqT.mid G q h.le k.le)⟩
      · refine .inl ⟨not_le.mp fun c => h' ((EqT.mid G k'.symm c h.le).symm.trans k'.symm), fun q => h' (q.trans k'.symm)⟩
      · refine .inl ⟨not_le.mp fun c => k' ((EqT.mid G h'.symm k.le c)), fun q => k' (h'.symm.trans q)⟩
      · exact .inr ⟨k.trans h, h'.trans k'⟩
  tot x y hx hy := by
    rcases lt_trichotomy (fst x) (fst y) with h | h | h
    · exact .inr (.inr (mem_relSet.mpr (.inl h)))
    · rcases lt_trichotomy (snd x) (snd y) with q | q | q
      · by_cases c : EqT g (fst x) (snd x) (snd y)
        · exact .inr (.inr (mem_relSet.mpr (.inr ⟨h.symm, .inr ⟨q, h ▸ c.symm⟩⟩)))
        · exact .inl (mem_relSet.mpr (.inr ⟨h, .inl ⟨q, c⟩⟩))
      · exact .inr (.inl (by rw [hx.1, hy.1, h, q]))
      · by_cases c : EqT g (fst x) (snd x) (snd y)
        · exact .inl (mem_relSet.mpr (.inr ⟨h, .inr ⟨q, c⟩⟩))
        · exact .inr (.inr (mem_relSet.mpr (.inr ⟨h.symm, .inl ⟨q, fun k => c (h ▸ k.symm)⟩⟩)))
    · exact .inl (mem_relSet.mpr (.inl h))

include hR in
/-- **This is a well-order**, if the property ∃ y ∀ z, R x y z is inductive. -/
theorem bl_wo (h0 : ∃ y, ∀ z, R 0 y z) (hs : ∀ x, (∃ y, ∀ z, R x y z) → ∃ y, ∀ z, R (x + 1) y z) (n : 𝔐.N) : WO {p | BlX g n p} (relSet (BlL g)) where
  toLin := bl_lin G n
  nd := by
    rintro ⟨F, f, hd, hl⟩
    have hl (k) : BlL g (f.val (k + 1)) (f.val k) := mem_relSet.mp (hl k)
    have mn {K : 𝔐.N → 𝔐.N → Prop} (hK : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => K (v 0) (v 1)) {k x : 𝔐.N} (h : K (f.val k) x) : ∃ x k, K (f.val k) x ∧ ∀ x', x' < x → ∀ k', ¬ K (f.val k') x' := by
      obtain ⟨x, ⟨w, h1, h2⟩, h3⟩ := sig_least (P := fun x => ∃ w, f.val (fst w) = snd w ∧ K (snd w) x) (Sig1.mk (R := fun v w => f.val (fst w) = snd w ∧ K (snd w) (v 0)) (by bdd [f.graph, hK.app2, Fn0.fst, Fn0.snd])) ⟨pair k (f.val k), by rw [fst_pair, snd_pair], by rw [snd_pair]; exact h⟩
      exact ⟨x, fst w, h1 ▸ h2, fun x' hx k' q => h3 x' hx ⟨pair k' (f.val k'), by rw [fst_pair, snd_pair], by rw [snd_pair]; exact q⟩⟩
    -- the last block
    obtain ⟨d₀, hd₀⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp (hd 0).2.1)
    obtain ⟨d, k₀, h1, m1⟩ := mn (K := fun c x => n = fst c + x) (by bdd [Fn0.fst]) (k := 0) hd₀
    obtain ⟨i, hi⟩ : ∃ i, fst (f.val k₀) = i := ⟨_, rfl⟩
    rw [hi] at h1
    have e1 {k : 𝔐.N} (h : fst (f.val k) = i) : fst (f.val (k + 1)) = i := by
      rcases hl k with q | ⟨q, -⟩
      · obtain ⟨d', h'⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp (hd (k + 1)).2.1)
        refine absurd h' (m1 d' (not_le.mp fun c => ?_) (k + 1))
        have := add_lt_add_of_lt_of_le (h ▸ q) c
        rw [← h1, ← h'] at this; exact RCA0.irrefl _ this
      · exact q.trans h
    -- the least stage in it
    obtain ⟨s, k₁, ⟨h2, h3⟩, m2⟩ := mn (K := fun c x => fst c = i ∧ snd c = x) (by bdd [Fn0.fst, Fn0.snd]) (k := k₀) ⟨hi, rfl⟩
    have climb : ∀ m, ∃ c, f.val (k₁ + m) = c ∧ (fst c = i ∧ (EqT g i (snd c) s ∧ (m ≤ snd c ∧ m ≤ g i (snd c)))) := by
      refine induction _ (Sig1.mk (R := fun v c => f.val (k₁ + v 0) = c ∧ (fst c = i ∧ (EqT g i (snd c) s ∧ (v 0 ≤ snd c ∧ v 0 ≤ g i (snd c))))) (by bdd [f.graph, eqT_sig G, G.sig, Fn0.fst, Fn0.snd])) ⟨_, rfl, ?_⟩ ?_
      · rw [RCA0.add_zero]; exact ⟨h2, h3 ▸ fun _ _ => rfl, zero_le, zero_le⟩
      · rintro m ⟨_, rfl, a1, a2, a3, a4⟩
        have b1 := e1 a1
        refine ⟨_, rfl, ?_⟩
        rw [← add_assoc]
        have F := (hd (k₁ + m + 1)).2.2
        rcases hl (k₁ + m) with q | ⟨-, ⟨q, q'⟩ | ⟨q, q'⟩⟩
        · rw [a1, b1] at q; exact absurd q (RCA0.irrefl _)
        · rw [b1] at q'
          exact absurd (EqT.mid' G a2.symm (not_lt.mp fun c => m2 _ c _ ⟨b1, rfl⟩) q.le) q'
        · rw [b1] at q' F
          refine ⟨b1, q'.trans a2, (succ_le _ _).mpr (a3.trans_lt q), (succ_le _ _).mpr (a4.trans_lt (lt_of_le_of_ne (G.mono q.le) fun e => F.2 _ q fun j hj => ?_))⟩
          rcases (lt_succ _ _).mp hj with z | rfl
          exacts [(q' j z).symm, e]
    -- so the approximations before i are bounded
    have lm (j : 𝔐.N) (hj : j < i) : ∃ y, ∀ z, R j y z := lim_ex hR G (b := g j s) fun u => by
      obtain ⟨c, -, -, a2, a3, -⟩ := climb u
      exact (G.mono a3).trans (a2 j hj).le
    have : ∃ y, ∀ z, R i y z := by
      rcases zero_or_succ i with rfl | ⟨j, rfl⟩
      exacts [h0, hs j (lm j (lt_succ_self j))]
    obtain ⟨y, hy⟩ := this
    obtain ⟨c, -, -, -, -, a4⟩ := climb (y + 1)
    exact absurd ((lt_succ_self y).trans_le a4) (not_lt.mpr (G.bound hy _))

omit G in
/-- y lists the partial sums of the points of the stage s. -/
def BlT (g : 𝔐.N → 𝔐.N → 𝔐.N) (n s y : 𝔐.N) : Prop :=
  IsSeq y ∧ (len y = n + 1 + 1 ∧ ∀ p, p < n + 1 + 1 → IsSeq (ent y p) ∧ (len (ent y p) = p ∧ ∀ i, i < p → ∃ r, r < s + 1 ∧ (Fst g i r s ∧ ent (ent y p) i = pair i r)))
theorem blT_sig {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => BlT g (a v) (b v) (c v) := by
  refine Sig0.app3 (P := BlT g) ?_ ha hb hc; unfold BlT; bdd [fst_sig G, Fn0.isSeq, Fn0.len, Fn0.ent]

theorem blT_ex (n s : 𝔐.N) : ∃ y, BlT g n s y := by
  have h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ∃ r, r < s + 1 ∧ (Fst g (v 0) r s ∧ v 1 = pair (v 0) r) := by bdd [fst_sig G]
  exact exists_seq (R := fun p e => IsSeq e ∧ (len e = p ∧ ∀ i, i < p → ∃ r, r < s + 1 ∧ (Fst g i r s ∧ ent e i = pair i r))) (by bdd [h.app2 (P := fun i x => ∃ r, r < s + 1 ∧ (Fst g i r s ∧ x = pair i r)), Fn0.isSeq, Fn0.len, Fn0.ent]) (n + 1 + 1) fun p _ =>
    exists_seq (R := fun i x => ∃ r, r < s + 1 ∧ (Fst g i r s ∧ x = pair i r)) h p fun i _ => by
      obtain ⟨r, hr⟩ := fst_ex G i s; exact ⟨_, r, (lt_succ_le _ _).mpr hr.le, hr, rfl⟩

omit G in
/-- The stage can be bounded by the code. -/
theorem blT_stage {n s y : 𝔐.N} (h : BlT g n s y) : ∃ s', s' < y + 1 ∧ BlT g n s' y := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨r, -, a1, a2⟩ := (h3 _ (lt_succ_self _)).2.2 n (lt_succ_self n)
  refine ⟨r, (lt_succ_le _ _).mpr (((snd_le_pair n r).trans a2.ge).trans ((ent_le _ _).trans (ent_le _ _))), h1, h2, fun p hp => ⟨(h3 p hp).1, (h3 p hp).2.1, fun i hi => ?_⟩⟩
  obtain ⟨r', -, b1, b2⟩ := (h3 p hp).2.2 i hi
  have := b1.congr (a1.1.symm.down (add_le_add_left ((lt_succ_le _ _).mp (hi.trans_le ((lt_succ_le _ _).mp hp))) 1))
  exact ⟨r', (lt_succ_le _ _).mpr this.le, this, b2⟩

omit G in
theorem bl_less {i j r r' s : 𝔐.N} (h : Fst g i r s) (k : Fst g j r' s) : Less (relSet (BlL g)) (pair i r) (pair j r') ↔ j < i := by
  refine mem_relSet.trans ?_
  unfold BlL
  rw [fst_pair, fst_pair, snd_pair, snd_pair]
  refine ⟨?_, .inl⟩
  rintro (q | ⟨rfl, q⟩)
  · exact q
  · obtain rfl := h.uniq k
    rcases q with ⟨q, -⟩ | ⟨q, -⟩ <;> exact absurd q (RCA0.irrefl _)

section
variable {n s y : 𝔐.N} (h : BlT g n s y)
include h

theorem blT_pw {p : 𝔐.N} (hp : p < n + 1 + 1) : ent y p ∈ Pw {p | BlX g n p} (relSet (BlL g)) := by
  obtain ⟨h1, h2, h3⟩ := h.2.2 p hp
  refine ⟨h1, fun i hi => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨r, -, a, e⟩ := h3 i (h2 ▸ hi)
    rw [e]; show BlX g n (pair i r)
    unfold BlX; rw [fst_pair, snd_pair]
    exact ⟨rfl, (h2 ▸ hi).trans_le ((lt_succ_le _ _).mp hp), a.self⟩
  · obtain ⟨r, -, a, e⟩ := h3 i (h2 ▸ hi)
    obtain ⟨r', -, a', e'⟩ := h3 j (h2 ▸ hj.trans hi)
    rw [e, e', bl_less a' a]; exact lt_asymm hj
omit G in
/-- The members are beginnings of each other. -/
theorem blT_pre {p q : 𝔐.N} (hp : p < n + 1 + 1) (hq : q < p) : ∀ i, i < q → ent (ent y q) i = ent (ent y p) i := fun i hi => by
  obtain ⟨r, -, a, e⟩ := (h.2.2 q (hq.trans hp)).2.2 i hi
  obtain ⟨r', -, a', e'⟩ := (h.2.2 p hp).2.2 i (hi.trans hq)
  rw [e, e', a.uniq a']
omit G in
theorem blT_eq {p q : 𝔐.N} (hp : p < n + 1 + 1) (hq : q < n + 1 + 1) : ent y p = ent y q ↔ p = q := ⟨fun e => by rw [← (h.2.2 p hp).2.1, ← (h.2.2 q hq).2.1, e], fun e => e ▸ rfl⟩
omit G in
theorem blT_add {p q : 𝔐.N} (hp : p < n + 1 + 1) (hq : q < n + 1 + 1) : AddR (relSet (BlL g)) 0 (ent y p) (ent y q) ↔ q = p := (nil_add len_zero isSeq_zero (h.2.2 p hp).1 (h.2.2 q hq).1).trans (blT_eq h hq hp)

/-- The tuple is closed. -/
theorem blT_closed : ClosedB {p | BlX g n p} (relSet (BlL g)) 0 y := by
  have ln := h.2.1
  refine (closed_iff (bl_lin G n) pw_nil).mpr ⟨⟨h.1, rfl, fun p hp => blT_pw G h (ln ▸ hp), fun p hp q hq => lexL.mpr ?_⟩, ⟨0, ln ▸ zero_le.trans_lt (lt_succ_self _), (h.2.2 0 (zero_le.trans_lt (lt_succ_self _))).2.1⟩, fun p hp k hk => ?_, fun q hq _ => ⟨q, hq, (blT_add h (ln ▸ hq) (ln ▸ hq)).mpr rfl⟩⟩
  · have hp := ln ▸ hp
    have a := (h.2.2 p hp).2.1; have b := (h.2.2 q (hq.trans hp)).2.1
    exact ⟨q, a.symm ▸ hq, b.ge, blT_pre h hp hq, .inl b.symm⟩
  · have hp := ln ▸ hp
    rw [(h.2.2 p hp).2.1] at hk
    have kn := (lt_succ_le _ _).mp hk
    refine ⟨k, ln ▸ kn.trans_lt hp, (h.2.2 k (kn.trans_lt hp)).2.1, ?_⟩
    rcases kn.eq_or_lt with rfl | kn
    exacts [fun _ _ => rfl, blT_pre h hp kn]

/-- The tuples of all stages are copies of each other. -/
theorem blT_cop {s' y' : 𝔐.N} (h' : BlT g n s' y') : CopF {p | BlX g n p} (relSet (BlL g)) 0 y y' := by
  have ln := h.2.1
  refine ⟨⟨h'.1, h'.2.1.trans ln.symm⟩, fun p hp => ?_, fun p hp i hi q hq j hj => ?_, fun p hp q hq => ?_, fun q hq => iff_of_false (lexS_nil len_zero) (lexS_nil len_zero)⟩
  · have hp := ln ▸ hp
    have e := (h.2.2 p hp).2.1; have e' := (h'.2.2 p hp).2.1
    exact ⟨(h'.2.2 p hp).1, e'.trans e.symm, fun i hi => (blT_pw G h' hp).2.1 i (by rw [e] at hi; rw [e']; exact hi)⟩
  · have hp := ln ▸ hp; have hq := ln ▸ hq
    have hi := (h.2.2 p hp).2.1 ▸ hi; have hj := (h.2.2 q hq).2.1 ▸ hj
    obtain ⟨_, -, a1, e1⟩ := (h.2.2 p hp).2.2 i hi; obtain ⟨_, -, a2, e2⟩ := (h.2.2 q hq).2.2 j hj
    obtain ⟨_, -, a3, e3⟩ := (h'.2.2 p hp).2.2 i hi; obtain ⟨_, -, a4, e4⟩ := (h'.2.2 q hq).2.2 j hj
    rw [e1, e2, e3, e4]; exact (bl_less a1 a2).trans (bl_less a3 a4).symm
  · exact (blT_add h (ln ▸ hp) (ln ▸ hq)).trans (blT_add h' (ln ▸ hp) (ln ▸ hq)).symm
end
end

/-- **Minimal elements give IΣ⁰₂.** Only the level without a named map is used. -/
theorem isig_of_min0 (H : ∀ D L : Set 𝔐.N, WO D L → MinAtB D L 0) : ISig2 𝔐 := by
  intro R hR h0 hs n
  by_contra no
  obtain ⟨g, G⟩ := appr_ex hR
  have w := bl_wo hR G h0 hs n
  have l := w.toLin
  have hL := l.graph
  obtain ⟨y₀, hy₀⟩ := blT_ex G n 0
  obtain ⟨y, ⟨s, -, hy⟩, my⟩ := H _ _ w y₀ (blT_closed G hy₀) {y | ∃ s, s < y + 1 ∧ BlT g n s y} (set0 (by bdd [blT_sig G])) ⟨y₀, blT_stage hy₀⟩ fun y ⟨s, _, h⟩ => (blT_cop G hy₀ h).cop l (blT_closed G hy₀).tup pw_nil
  -- a later stage at which the approximation for n has changed
  obtain ⟨u, hu⟩ : ∃ u, g n s < g n u := by
    by_contra c
    push Not at c
    exact no (lim_ex hR G c)
  have su : s ≤ u := not_lt.mp fun c => absurd hu (not_lt.mpr (G.mono c.le))
  obtain ⟨i, ⟨i1, i2⟩, i3⟩ := sig_least (P := fun i => i < n + 1 ∧ ¬ g i s = g i u) (Sig0.sig1 (by bdd [G.sig])) ⟨lt_succ_self n, hu.ne⟩
  have E : EqT g i s u := fun j hj => by by_contra q; exact i3 j hj ⟨hj.trans i1, q⟩
  obtain ⟨y', hy'⟩ := blT_ex G n u
  -- the entries before i stay
  have same {p j : 𝔐.N} (hp : p < n + 1 + 1) (hj : j < p) (ji : j < i) : ent (ent y' p) j = ent (ent y p) j := by
    obtain ⟨r, -, a, e⟩ := (hy.2.2 p hp).2.2 j hj; obtain ⟨r', -, a', e'⟩ := (hy'.2.2 p hp).2.2 j hj
    rw [e, e', (a.congr (E.down ((succ_le _ _).mpr ji))).uniq a']
  -- the entry i goes down
  have down {p : 𝔐.N} (hp : p < n + 1 + 1) (ip : i < p) : Less (relSet (BlL g)) (ent (ent y' p) i) (ent (ent y p) i) := by
    obtain ⟨r, -, a, e⟩ := (hy.2.2 p hp).2.2 i ip; obtain ⟨r', -, a', e'⟩ := (hy'.2.2 p hp).2.2 i ip
    rw [e, e']
    refine mem_relSet.mpr (.inr ⟨by rw [fst_pair, fst_pair], .inr ?_⟩)
    rw [fst_pair, snd_pair, snd_pair]
    refine ⟨not_le.mp fun c => ?_, (a'.1.down (lt_succ_self i).le).trans (E.symm.trans (a.1.symm.down (lt_succ_self i).le))⟩
    have := G.mono (i := i) c
    rw [a'.1 i (lt_succ_self i), a.1 i (lt_succ_self i)] at this
    exact i2 (le_antisymm (G.mono su) this)
  have dn {p : 𝔐.N} (hp : p < n + 1 + 1) (ip : i < p) : LexS (relSet (BlL g)) (ent y' p) (ent y p) :=
    ⟨i, (hy.2.2 p hp).2.1.symm ▸ ip, ((hy'.2.2 p hp).2.1.symm ▸ ip).le, fun j hj => same hp (hj.trans ip) hj, .inr ⟨(hy'.2.2 p hp).2.1.symm ▸ ip, down hp ip⟩⟩
  have o := pw_lin l
  have := my y' (blT_stage hy') fun p hp q => by
    have hp := hy₀.2.1 ▸ hp
    have P := blT_pw G hy hp; have P' := blT_pw G hy' hp
    rcases lt_or_ge i p with c | c
    · exact o.asymm P P' (lexL.mpr q) (lexL.mpr (dn hp c))
    · have : ent y' p = ent y p := seq_ext (hy'.2.2 p hp).1 (hy.2.2 p hp).1 ((hy'.2.2 p hp).2.1.trans (hy.2.2 p hp).2.1.symm) fun j hj => by
        have hj := (hy'.2.2 p hp).2.1 ▸ hj; exact same hp hj (hj.trans_le c)
      rw [this] at q; exact o.irr _ P (lexL.mpr q)
  subst this
  exact o.irr _ (blT_pw G hy (lt_succ_self _)) (lexL.mpr (dn (lt_succ_self _) i1))

/-- **Minimal elements in sets of copies, for ξ ↦ β + ξ and all β, have exactly the strength of IΣ⁰₂**, in every model of RCA₀. -/
theorem minB_iff : MinB 𝔐 ↔ ISig2 𝔐 := ⟨fun H => isig_of_min0 fun D L w => H D L w 0 pw_nil, minB_of_isig⟩
/-- **The same without a named map** (β = 0). -/
theorem min0_iff : (∀ D L : Set 𝔐.N, WO D L → MinAtB D L 0) ↔ ISig2 𝔐 := ⟨isig_of_min0, fun H D L w => minB_of_isig H D L w 0 pw_nil⟩

end LogicUnity.CrossRepo.WeakBase.Hnd
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.minB_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.min0_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.minB_fix

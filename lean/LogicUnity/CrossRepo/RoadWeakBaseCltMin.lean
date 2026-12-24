import LogicUnity.CrossRepo.RoadWeakBaseCltCmp

/-!
# WEAK BASE: minimal elements of sets of copies, and BΣ⁰₂

* `BSig2`: the scheme BΣ⁰₂ for the relations of the model, `BPi1`: the scheme BΠ⁰₁. `bsig2_iff`: they are equivalent in every model of RCA₀.
* `MinCop`: for every well-order, every pattern D and every nonempty set C of the model that consists of copies of D, C has a minimal element for the order place by place.
* `min_of_bnd`: BΣ⁰₂ implies this. Otherwise there is a descending sequence of copies. At each place of a seed or a mark it is constant from some stage on, and BΠ⁰₁ gives a common stage.
* `bnd_of_min`: the converse. If BΠ⁰₁ fails for a relation, the approximations to the least witnesses give a well-order and a set of copies of a pattern with only 0, 1 and seeds that has no minimal element.
* **`min_iff`**: the equivalence.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The scheme -/

variable (𝔐) in
/-- **BΣ⁰₂**: `(∀ x < a, ∃ y, φ x y) → ∃ b, ∀ x < a, ∃ y < b, φ x y` for φ of the form `∃ z, ∀ w, R x y z w` with R bounded, with numbers and sets of the model as parameters. -/
def BSig2 : Prop := ∀ R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 4 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3)) → ∀ a, (∀ x, x < a → ∃ y z, ∀ w, R x y z w) → ∃ b, ∀ x, x < a → ∃ y, y < b ∧ ∃ z, ∀ w, R x y z w
variable (𝔐) in
/-- BΠ⁰₁: the same for φ of the form `∀ w, R x y w`. -/
def BPi1 : Prop := ∀ R : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) → ∀ a, (∀ x, x < a → ∃ y, ∀ w, R x y w) → ∃ b, ∀ x, x < a → ∃ y, y < b ∧ ∀ w, R x y w

theorem bsig2_iff : BSig2 𝔐 ↔ BPi1 𝔐 := by
  constructor
  · intro H R hR a t
    obtain ⟨b, hb⟩ := H (fun x y _ w => R x y w) (by bdd [hR.app3]) a fun x hx => by obtain ⟨y, h⟩ := t x hx; exact ⟨y, 0, h⟩
    exact ⟨b, fun x hx => by obtain ⟨y, hy, _, h⟩ := hb x hx; exact ⟨y, hy, h⟩⟩
  · intro H R hR a t
    obtain ⟨b, hb⟩ := H (fun x p w => R x (fst p) (snd p) w) (by bdd [hR.app4, Fn0.fst, Fn0.snd]) a fun x hx => by obtain ⟨y, z, h⟩ := t x hx; exact ⟨pair y z, by simpa only [fst_pair, snd_pair] using h⟩
    exact ⟨b, fun x hx => by obtain ⟨p, hp, h⟩ := hb x hx; exact ⟨fst p, (fst_le p).trans_lt hp, _, h⟩⟩

variable (𝔐) in
/-- **Every nonempty set of copies of one pattern along a well-order has a minimal element.** -/
def MinCop : Prop := ∀ D' L : Set 𝔐.N, WO D' L → ∀ D, AxD D → ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopD D' L D c) →
  ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent c' p)) → c' = c

/-! ### From BΣ⁰₂ to minimal elements -/

/-- Copies that agree at the seeds and the marks are equal. -/
theorem cop_eq {D' L : Set 𝔐.N} (l : Lin D' L) {D c c' : 𝔐.N} (A : AxD D) (hc : CopD D' L D c) (hc' : CopD D' L D c') (h : ∀ p, p < fst D → IsSd (ent c p) ∨ IsM (ent c p) → ent c p = ent c' p) : c = c' := by
  have hP := copD_closed l A hc
  refine seq_ext hc.1.seq hc'.1.seq (hc.1.len.trans hc'.1.len.symm) fun p hp => ?_
  have R := copy_ren l l hP ((copD_iff hc).mp hc') p hp
  have R' : NR (fun x y => x = y) (fun x y => x = y) (ent c p) (ent c' p) := by
    refine R.mono ?_ ?_
    · rintro s x ⟨q, hq, a, b⟩
      rw [← h q (hc.1.len ▸ hq) (.inl ⟨s, a.lt, a⟩)] at b; exact a.uniq b
    · rintro s x ⟨q, hq, a, b⟩
      rw [← h q (hc.1.len ▸ hq) (.inr ⟨s, a.lt, a⟩)] at b; exact a.uniq b
  have e : PI L L fun x y : 𝔐.N => x = y := by rintro a a' b b' rfl rfl; exact ⟨Iff.rfl, Iff.rfl⟩
  exact ((e.term eq_PI).seq _ _ _ _ (nr_self (hc.1.dom p (hc.1.len ▸ hp))) R').2.mp rfl

theorem min_of_bnd (H : BPi1 𝔐) : MinCop 𝔐 := by
  intro D' L w D A C hC ⟨c₀, h₀⟩ hcop
  have l := w.toLin
  have o := names_lin l
  have hL := o.graph
  by_contra no
  push Not at no
  obtain ⟨F, f, -, hf⟩ := rec_ex (R := fun _ c c' => (∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent c' p)) ∧ ¬ c' = c) (by bdd [Fn0.less hL, Fn0.ent]) (P := fun c => c ∈ C) (by bdd) h₀ fun _ c hc => by
    obtain ⟨c', h1, h2, h3⟩ := no c hc; exact ⟨c', h1, h2, h3⟩
  have cp (k : 𝔐.N) : CopD D' L D (f.val k) := hcop _ (hf k).1
  -- the values at one place do not increase
  have mono (p k : 𝔐.N) (hp : p < fst D) (d : 𝔐.N) : ¬ Less (NmL L) (ent (f.val k) p) (ent (f.val (k + d)) p) := by
    have key : ∀ d, ∃ c, f.val (k + d) = c ∧ ¬ Less (NmL L) (ent (f.val k) p) (ent c p) := by
      refine induction _ (Sig1.mk (R := fun v c => f.val (k + v 0) = c ∧ ¬ Less (NmL L) (ent (f.val k) p) (ent c p)) (by bdd [f.graph, Fn0.less hL, Fn0.ent])) ⟨_, rfl, by rw [RCA0.add_zero]; exact o.irr _ ((cp k).1.dom p hp)⟩ ?_
      rintro d ⟨c, rfl, h⟩
      refine ⟨_, rfl, fun q => ?_⟩
      have h' := (hf (k + d)).2.1 p hp
      rw [add_assoc] at h'
      rcases o.tot _ _ ((cp k).1.dom p hp) ((cp (k + d)).1.dom p hp) with e | e | e
      · exact h e
      · rw [e] at q; exact h' q
      · exact h' (o.tr _ _ _ ((cp _).1.dom p hp) ((cp k).1.dom p hp) ((cp _).1.dom p hp) e q)
    obtain ⟨c, rfl, h⟩ := key d; exact h
  -- each place of a seed or a mark becomes constant
  have stab (p : 𝔐.N) (hp : p < fst D) : ∃ K, ∀ w, f.val (fst w) = fst (snd w) → f.val K = snd (snd w) → K ≤ fst w → (IsSd (ent (snd (snd w)) p) ∨ IsM (ent (snd (snd w)) p)) → ent (fst (snd w)) p = ent (snd (snd w)) p := by
    suffices h : ∃ K, ∀ k, K ≤ k → (IsSd (ent (f.val K) p) ∨ IsM (ent (f.val K) p)) → ent (f.val k) p = ent (f.val K) p by
      obtain ⟨K, h⟩ := h
      exact ⟨K, fun w h1 h2 h3 h4 => by rw [← h2] at h4; rw [← h1, ← h2]; exact h _ h3 h4⟩
    have dm (k) := (cp k).1.dom p hp
    have up {K k : 𝔐.N} (h : K ≤ k) : ¬ Less (NmL L) (ent (f.val K) p) (ent (f.val k) p) := by
      obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h; exact mono p K hp d
    by_cases s : Sdp (datR D) p
    · have sd (k) := (cp k).seed l hp s (A.2.one p hp)
      obtain ⟨x, h1, h2⟩ := w.min_val (S := fun x => f.val (fst x) = snd x) (f.graph (.fst (.var 0)) (.snd (.var 0))) (g := fun x => sv (ent (snd x) p)) (.sv (.ent (.snd (.var 0)) (.const p)))
        (fun x hx => by obtain ⟨t, ht, k⟩ := sd (fst x); rw [hx] at k; rw [k.sv]; exact ht) (a := pair 0 (f.val 0)) (by rw [fst_pair, snd_pair])
      refine ⟨fst x, fun k hk _ => ?_⟩
      obtain ⟨t, ht, k1⟩ := sd k
      obtain ⟨t', ht', k2⟩ := sd (fst x)
      have a1 := h2 (pair k (f.val k)) (by rw [fst_pair, snd_pair])
      rw [snd_pair, ← h1, k1.sv, k2.sv] at a1
      have a2 := up hk
      rw [seedAt_lt k2 k1] at a2
      obtain rfl : t = t' := by rcases l.tot _ _ ht ht' with q | q | q; exacts [absurd q a1, q, absurd q a2]
      exact nm_one (dm _) (dm _) k1.1 k2.1 (k1.2.1.trans k2.2.1.symm) (by rw [eq_nil (nm_exp (dm _) k1.1).1 k1.2.2, eq_nil (nm_exp (dm _) k2.1).1 k2.2.2])
    by_cases mm : (datR D).M p
    · have mk (k) : ∃ j, Mrk j (ent (f.val k) p) := by obtain ⟨j, -, h⟩ := ((cp k).2.mark p hp).mp mm; exact ⟨j, h⟩
      obtain ⟨j₀, h₀⟩ := mk 0
      obtain ⟨j, ⟨x, h1, h2⟩, h3⟩ := sig_least (P := fun j => ∃ x, f.val (fst x) = snd x ∧ Mrk j (ent (snd x) p)) (Sig1.mk (R := fun v x => f.val (fst x) = snd x ∧ Mrk (v 0) (ent (snd x) p)) (by bdd [f.graph, Fn0.mrk, Fn0.fst, Fn0.snd, Fn0.ent]))
        ⟨pair 0 (f.val 0), by rw [fst_pair, snd_pair], by rw [snd_pair]; exact h₀⟩
      rw [← h1] at h2
      refine ⟨fst x, fun k hk _ => ?_⟩
      obtain ⟨i, k1⟩ := mk k
      have a1 : ¬ i < j := fun q => h3 i q ⟨pair k (f.val k), by rw [fst_pair, snd_pair], by rw [snd_pair]; exact k1⟩
      have a2 := up hk
      rw [mrk_lt h2 k1] at a2
      obtain rfl : i = j := le_antisymm (not_lt.mp a2) (not_lt.mp a1)
      exact mrk_uniq (dm _) (dm _) k1 h2
    · refine ⟨0, fun k _ h => absurd h ?_⟩
      rintro (⟨t, -, h⟩ | h)
      · exact s ((cp 0).sdp hp h (A.2.one p hp))
      · exact mm (((cp 0).2.mark p hp).mpr h)
  -- a common stage
  obtain ⟨b, hb⟩ := H (fun p K w => f.val (fst w) = fst (snd w) → f.val K = snd (snd w) → K ≤ fst w → (IsSd (ent (snd (snd w)) p) ∨ IsM (ent (snd (snd w)) p)) → ent (fst (snd w)) p = ent (snd (snd w)) p)
    (by bdd [f.graph, Fn0.isSd, Fn0.isM, Fn0.fst, Fn0.snd, Fn0.ent]) (fst D) stab
  refine (hf b).2.2 (cop_eq l A (cp b) (cp (b + 1)) fun p hp q => ?_).symm
  obtain ⟨K, hK, h⟩ := hb p hp
  have val {k : 𝔐.N} (hk : K ≤ k) (q : IsSd (ent (f.val K) p) ∨ IsM (ent (f.val K) p)) : ent (f.val k) p = ent (f.val K) p := by
    have := h (pair k (pair (f.val k) (f.val K)))
    simp only [fst_pair, snd_pair] at this
    exact this trivial trivial hk q
  have q' : IsSd (ent (f.val K) p) ∨ IsM (ent (f.val K) p) := by
    rcases q with ⟨t, -, h⟩ | h
    · obtain ⟨x, -, k⟩ := (cp K).seed l hp ((cp b).sdp hp h (A.2.one p hp)) (A.2.one p hp)
      exact .inl ⟨x, k.lt, k⟩
    · exact .inr (((cp K).2.mark p hp).mp (((cp b).2.mark p hp).mpr h))
  rw [val hK.le q', val (hK.le.trans (lt_succ_self b).le) q']

/-! ### From minimal elements to BΣ⁰₂ -/

section
variable {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2))

/-- y is not refuted at the stage u. -/
def Alive (R : 𝔐.N → 𝔐.N → 𝔐.N → Prop) (i u y : 𝔐.N) : Prop := y = u ∨ ∀ z, z < u + 1 → R i y z
/-- g i u is the least number that is not refuted at the stage u. -/
structure Appr (R : 𝔐.N → 𝔐.N → 𝔐.N → Prop) (g : 𝔐.N → 𝔐.N → 𝔐.N) : Prop where
  fn : Fn0 fun v : Fin 2 → 𝔐.N => g (v 0) (v 1)
  ok : ∀ i u, Alive R i u (g i u)
  least : ∀ i u y, y < g i u → ¬ Alive R i u y

include hR in
theorem appr_ex : ∃ g, Appr R g := by
  have hA : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Alive R (v 0) (v 1) (v 2) := by unfold Alive; bdd [hR.app3]
  have t (i u : 𝔐.N) : ∃ y, Alive R i u y ∧ ∀ y', y' < y → ¬ Alive R i u y' := sig_least (P := fun y => Alive R i u y) (Sig0.sig1 (by bdd [hA.app3])) (a := u) (.inl rfl)
  choose g h1 h2 using t
  refine ⟨g, ⟨_, .var 1, fun v => not_lt.mp fun h => h2 _ _ _ h (.inl rfl), ?_⟩, h1, h2⟩
  have : Sig0 𝔐 fun w : Fin 3 → 𝔐.N => Alive R (w 1) (w 2) (w 0) ∧ ∀ y', y' < w 0 → ¬ Alive R (w 1) (w 2) y' := by bdd [hA.app3]
  refine this.of_iff fun w => ?_
  constructor
  · intro e
    change w 0 = g (w 1) (w 2) at e
    rw [e]; exact ⟨h1 _ _, h2 _ _⟩
  · rintro ⟨a, b⟩
    exact le_antisymm (not_lt.mp fun h => b _ h (h1 _ _)) (not_lt.mp fun h => h2 _ _ _ h a)

variable {g : 𝔐.N → 𝔐.N → 𝔐.N} (G : Appr R g)
include G

theorem Appr.le (i u : 𝔐.N) : g i u ≤ u := not_lt.mp fun h => G.least i u u h (.inl rfl)
theorem Appr.mono {i u v : 𝔐.N} (h : u ≤ v) : g i u ≤ g i v := not_lt.mp fun c => by
  have cu := c.trans_le (G.le i u)
  refine G.least i u _ c (.inr fun z hz => ?_)
  exact ((G.ok i v).resolve_left (cu.trans_le h).ne) z (hz.trans_le (add_le_add_left h 1))
theorem Appr.bound {i y : 𝔐.N} (h : ∀ z, R i y z) (u : 𝔐.N) : g i u ≤ y := not_lt.mp fun c => G.least i u y c (.inr fun z _ => h z)
include hR in
theorem Appr.grow {i b : 𝔐.N} (h : ∀ y, y < b → ∃ z, ¬ R i y z) : ∃ u, b ≤ g i u := by
  obtain ⟨u, hu⟩ := bounding (R := fun y z => ¬ R i y z) (Sig0.sig1 (by bdd [hR.app3])) b h
  refine ⟨u + b, not_lt.mp fun c => ?_⟩
  obtain ⟨z, hz, k⟩ := hu _ c
  exact k (((G.ok i (u + b)).resolve_left (c.trans_le le_add_self).ne) z ((hz.trans_le le_self_add).trans (lt_succ_self _)))

omit G in
/-- The order of the approximations: first the number i, then larger values first, then the stages. -/
def ApL (g : 𝔐.N → 𝔐.N → 𝔐.N) (p q : 𝔐.N) : Prop := fst p < fst q ∨ (fst p = fst q ∧ (g (fst q) (snd q) < g (fst p) (snd p) ∨ (g (fst q) (snd q) = g (fst p) (snd p) ∧ snd p < snd q)))
omit G in
def ApX (a p : 𝔐.N) : Prop := p = pair (fst p) (snd p) ∧ fst p < a

theorem Appr.sig {k : ℕ} {a b : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Fn0 fun v => g (a v) (b v) := G.fn.app2 ha hb

/-- **This is a well-order**, if for each i the values are bounded. -/
theorem ap_wo {a : 𝔐.N} (t : ∀ i, i < a → ∃ y, ∀ z, R i y z) : WO {p | ApX a p} (relSet (ApL g)) where
  dom := set0 (by unfold ApX; bdd [Fn0.fst, Fn0.snd])
  graph := relSet_mem (by unfold ApL; bdd [G.sig, Fn0.fst, Fn0.snd])
  irr x _ h := by
    rcases mem_relSet.mp h with k | ⟨-, k | ⟨-, k⟩⟩ <;> exact RCA0.irrefl _ k
  tr x y z _ _ _ h k := by
    refine mem_relSet.mpr ?_
    rcases mem_relSet.mp h with h | ⟨e, h⟩ <;> rcases mem_relSet.mp k with k | ⟨e', k⟩
    · exact .inl (h.trans k)
    · exact .inl (e' ▸ h)
    · exact .inl (e ▸ k)
    · refine .inr ⟨e.trans e', ?_⟩
      rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
      exacts [.inl (k.trans h), .inl (k ▸ h), .inl (h ▸ k), .inr ⟨k.trans h, h'.trans k'⟩]
  tot x y hx hy := by
    rcases lt_trichotomy (fst x) (fst y) with h | h | h
    · exact .inl (mem_relSet.mpr (.inl h))
    · rcases lt_trichotomy (g (fst x) (snd x)) (g (fst y) (snd y)) with k | k | k
      · exact .inr (.inr (mem_relSet.mpr (.inr ⟨h.symm, .inl k⟩)))
      · rcases lt_trichotomy (snd x) (snd y) with q | q | q
        · exact .inl (mem_relSet.mpr (.inr ⟨h, .inr ⟨k.symm, q⟩⟩))
        · exact .inr (.inl (by rw [hx.1, hy.1, h, q]))
        · exact .inr (.inr (mem_relSet.mpr (.inr ⟨h.symm, .inr ⟨k, q⟩⟩)))
      · exact .inl (mem_relSet.mpr (.inr ⟨h, .inl k⟩))
    · exact .inr (.inr (mem_relSet.mpr (.inl h)))
  nd := by
    rintro ⟨F, f, hd, hl⟩
    have hl (k) : ApL g (f.val (k + 1)) (f.val k) := mem_relSet.mp (hl k)
    -- least values of a bounded relation along the sequence
    have mn {K : 𝔐.N → 𝔐.N → Prop} (hK : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => K (v 0) (v 1)) {k x : 𝔐.N} (h : K (f.val k) x) : ∃ x k, K (f.val k) x ∧ ∀ x', x' < x → ∀ k', ¬ K (f.val k') x' := by
      obtain ⟨x, ⟨w, h1, h2⟩, h3⟩ := sig_least (P := fun x => ∃ w, f.val (fst w) = snd w ∧ K (snd w) x) (Sig1.mk (R := fun v w => f.val (fst w) = snd w ∧ K (snd w) (v 0)) (by bdd [f.graph, hK.app2, Fn0.fst, Fn0.snd])) ⟨pair k (f.val k), by rw [fst_pair, snd_pair], by rw [snd_pair]; exact h⟩
      exact ⟨x, fst w, h1 ▸ h2, fun x' hx k' q => h3 x' hx ⟨pair k' (f.val k'), by rw [fst_pair, snd_pair], by rw [snd_pair]; exact q⟩⟩
    obtain ⟨i, k, rfl, m1⟩ := mn (K := fun c x => fst c = x) (by bdd [Fn0.fst]) (k := 0) rfl
    set i := fst (f.val k)
    obtain ⟨y, hy⟩ := t i (hd k).2
    have e1 {k : 𝔐.N} (h : fst (f.val k) = i) : fst (f.val (k + 1)) = i := by
      rcases hl k with q | ⟨q, -⟩
      · exact absurd rfl (m1 _ (h ▸ q) (k + 1))
      · exact q.trans h
    obtain ⟨d, hd'⟩ := le_iff_exists_add.mp (G.bound hy (snd (f.val k)))
    obtain ⟨e, k₁, ⟨h1, h2⟩, m2⟩ := mn (K := fun c x => fst c = i ∧ y = g i (snd c) + x) (by bdd [G.sig, Fn0.fst, Fn0.snd]) (k := k) (x := d) ⟨rfl, hd'⟩
    have e2 {k : 𝔐.N} (h : fst (f.val k) = i) (q : y = g i (snd (f.val k)) + e) : y = g i (snd (f.val (k + 1))) + e := by
      rcases hl k with z | ⟨-, z | ⟨z, -⟩⟩
      · exact absurd rfl (m1 _ (h ▸ z) (k + 1))
      · rw [h, e1 h] at z
        obtain ⟨d', h'⟩ := le_iff_exists_add.mp (G.bound hy (snd (f.val (k + 1))))
        refine absurd ⟨e1 h, h'⟩ (m2 d' (not_le.mp fun c => ?_) (k + 1))
        have := add_lt_add_of_lt_of_le z c
        rw [← q, ← h'] at this; exact RCA0.irrefl _ this
      · rw [h, e1 h] at z; rw [← z]; exact q
    obtain ⟨u, k₂, ⟨a1, a2, a3⟩, m3⟩ := mn (K := fun c x => fst c = i ∧ (y = g i (snd c) + e ∧ snd c = x)) (by bdd [G.sig, Fn0.fst, Fn0.snd]) (k := k₁) ⟨h1, h2, rfl⟩
    subst a3
    rcases hl k₂ with z | ⟨-, z | ⟨-, z⟩⟩
    · exact absurd rfl (m1 _ (a1 ▸ z) (k₂ + 1))
    · rw [a1, e1 a1] at z
      have b := e2 a1 a2
      rw [a2] at b
      exact z.ne (add_right_cancel b)
    · exact m3 _ z (k₂ + 1) ⟨e1 a1, e2 a1 a2, rfl⟩

/-! ### The copies of the stages -/

omit G in
/-- x is the point (i, u) where u is the first stage with the value of the stage s. -/
def ApP (g : 𝔐.N → 𝔐.N → 𝔐.N) (i s x : 𝔐.N) : Prop := x = pair i (snd x) ∧ (g i (snd x) = g i s ∧ ∀ u, u < snd x → ¬ g i u = g i s)
theorem apP_sig {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => ApP g (a v) (b v) (c v) := by
  refine Sig0.app3 (P := ApP g) ?_ ha hb hc; unfold ApP; bdd [G.sig, Fn0.snd]
theorem apP_ex (i s : 𝔐.N) : ∃ x, ApP g i s x := by
  obtain ⟨u, h1, h2⟩ := sig_least (P := fun u => g i u = g i s) (Sig0.sig1 (by bdd [G.sig])) rfl
  exact ⟨pair i u, by rw [snd_pair], by rw [snd_pair]; exact ⟨h1, h2⟩⟩
omit G in
theorem ApP.uniq {i s x y : 𝔐.N} (h : ApP g i s x) (k : ApP g i s y) : x = y := by
  have : snd x = snd y := by
    rcases lt_trichotomy (snd x) (snd y) with q | q | q
    exacts [absurd h.2.1 (k.2.2 _ q), q, absurd k.2.1 (h.2.2 _ q)]
  rw [h.1, k.1, this]
omit G in
theorem ApP.fst {i s x : 𝔐.N} (h : ApP g i s x) : fst x = i := by rw [h.1, fst_pair]
omit G in
theorem ApP.le {i s x : 𝔐.N} (h : ApP g i s x) : snd x ≤ s := not_lt.mp fun c => h.2.2 s c rfl
omit G in
theorem ApP.congr {i s s' x : 𝔐.N} (h : ApP g i s x) (e : g i s = g i s') : ApP g i s' x := ⟨h.1, h.2.1.trans e, fun u hu q => h.2.2 u hu (q.trans e.symm)⟩

/-- Later stages do not give larger points. -/
theorem ApP.down {i s s' x y : 𝔐.N} (h : ApP g i s x) (k : ApP g i s' y) (le : s ≤ s') : x = y ∨ Less (relSet (ApL g)) y x := by
  rcases (G.mono (i := i) le).eq_or_lt with e | e
  · exact .inl (h.uniq (k.congr e.symm))
  · exact .inr (mem_relSet.mpr (.inr ⟨k.fst.trans h.fst.symm, .inl (by rw [h.fst, k.fst, h.2.1, k.2.1]; exact e)⟩))

omit G in
/-- c is the flat tuple 0, 1, and the points of the stage s. -/
def ApC (g : 𝔐.N → 𝔐.N → 𝔐.N) (a s c : 𝔐.N) : Prop :=
  IsSeq c ∧ (len c = a + 1 + 1 ∧ ∀ i, i < a + 1 + 1 → IsSeq (ent c i) ∧ ((i = 0 ∧ len (ent c i) = 0) ∨ ((i = 1 ∧ (len (ent c i) = 1 ∧ ent (ent c i) 0 = pair 0 0)) ∨
    ∃ k, k < i ∧ (i = k + 1 + 1 ∧ (len (ent c i) = 1 ∧ ∃ x, x < c + 1 ∧ (ApP g k s x ∧ ent (ent c i) 0 = pair (x + 1) 0))))))

theorem apC_sig {k : ℕ} {a b c : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => ApC g (a v) (b v) (c v) := by
  refine Sig0.app3 (P := ApC g) ?_ ha hb hc; unfold ApC; bdd [apP_sig G, Fn0.isSeq, Fn0.len, Fn0.ent]

/-- The tuple of the stage s, and its flat copy. -/
theorem apC_iff {a s c : 𝔐.N} : ApC g a s c ↔ ∃ e, (IsSeq e ∧ len e = a ∧ ∀ i, i < a → ApP g i s (ent e i)) ∧ Flat a e c := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨e, e1, e2, e3⟩ := exists_seq (R := fun i x => ApP g i s x) (apP_sig G (.var 0) (.const s) (.var 1)) a fun i _ => apP_ex G i s
    refine ⟨e, ⟨e1, e2, e3⟩, h1, h2, fun i hi => ⟨(h3 i hi).1, (h3 i hi).2.imp id (Or.imp id ?_)⟩⟩
    rintro ⟨k, k1, rfl, k2, x, -, k3, k4⟩
    exact ⟨k, k1, rfl, k2, by rw [k4, k3.uniq (e3 k (lt_of_add_lt_add_right (lt_of_add_lt_add_right hi)))]⟩
  · rintro ⟨e, ⟨e1, e2, e3⟩, h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi => ⟨(h3 i hi).1, (h3 i hi).2.imp id (Or.imp id ?_)⟩⟩
    rintro ⟨k, k1, rfl, k2, k3⟩
    refine ⟨k, k1, rfl, k2, ent e k, ?_, e3 k (lt_of_add_lt_add_right (lt_of_add_lt_add_right hi)), k3⟩
    refine ((lt_succ_self _).trans_le ((fst_le_pair (ent e k + 1) 0).trans ?_)).trans (lt_succ_self c)
    rw [← k3]; exact (ent_le _ _).trans (ent_le _ _)

theorem ap_tup {a s e : 𝔐.N} (h : IsSeq e ∧ len e = a ∧ ∀ i, i < a → ApP g i s (ent e i)) : Tup {p | ApX a p} (relSet (ApL g)) a e :=
  ⟨h.1, h.2.1, fun i hi => ⟨by rw [(h.2.2 i hi).fst]; exact (h.2.2 i hi).1, by rw [(h.2.2 i hi).fst]; exact hi⟩, fun i hi j hj => mem_relSet.mpr (.inl (by rw [(h.2.2 i hi).fst, (h.2.2 j (hj.trans hi)).fst]; exact hj))⟩

/-- The stage can be bounded by the code of the copy. -/
theorem apC_stage {a s c : 𝔐.N} (a0 : 0 < a) (h : ApC g a s c) : ∃ s', s' < c + 1 ∧ ApC g a s' c := by
  obtain ⟨e, he, hc⟩ := (apC_iff G).mp h
  obtain ⟨u, hu, ⟨i, hi, e1⟩, mu⟩ := exists_max (P := fun u => ∃ i, i < a ∧ snd (ent e i) = u) (by bdd [Fn0.snd, Fn0.ent]) (s + 1) ⟨_, (lt_succ_le _ _).mpr (he.2.2 0 a0).le, 0, a0, rfl⟩
  refine ⟨u, ?_, (apC_iff G).mpr ⟨e, ⟨he.1, he.2.1, fun j hj => (he.2.2 j hj).congr ?_⟩, hc⟩⟩
  · rw [← e1]
    exact lt_of_le_of_lt (snd_le _) ((hc.seed hi).lt.trans_le (add_le_add_left (ent_le _ _) 1))
  · have k := he.2.2 j hj
    have ju : snd (ent e j) ≤ u := not_lt.mp fun q => mu _ ((lt_succ_le _ _).mpr k.le) q ⟨j, hj, rfl⟩
    exact le_antisymm (k.2.1 ▸ G.mono ju) (G.mono ((lt_succ_le _ _).mp hu))
end

theorem bnd_of_min (H : MinCop 𝔐) : BPi1 𝔐 := by
  intro R hR a t
  by_contra no
  push Not at no
  obtain ⟨g, G⟩ := appr_ex hR
  have w := ap_wo G t
  have l := w.toLin
  have a0 : 0 < a := by obtain ⟨x, hx, -⟩ := no 0; exact lt_of_le_of_lt zero_le hx
  have cp (s : 𝔐.N) : ∃ e c, (IsSeq e ∧ len e = a ∧ ∀ i, i < a → ApP g i s (ent e i)) ∧ Flat a e c := by
    obtain ⟨e, h⟩ := exists_seq (R := fun i x => ApP g i s x) (apP_sig G (.var 0) (.const s) (.var 1)) a fun i _ => apP_ex G i s
    obtain ⟨c, hc⟩ := flat_ex a e
    exact ⟨e, c, h, hc⟩
  obtain ⟨e₀, c₀, h₀, hc₀⟩ := cp 0
  obtain ⟨D, ⟨A, hD⟩, -⟩ := ax_of_closed l (flat_pat (ap_tup G h₀) hc₀)
  have lD : fst D = a + 1 + 1 := hD.1.len.symm.trans hc₀.2.1
  obtain ⟨c, ⟨s, -, hs⟩, mc⟩ := H _ _ w D A {c | ∃ s, s < c + 1 ∧ ApC g a s c} (set0 (by bdd [apC_sig G])) ⟨c₀, apC_stage G a0 ((apC_iff G).mpr ⟨e₀, h₀, hc₀⟩)⟩ fun c ⟨s, _, h⟩ => by
    obtain ⟨e, he, hc⟩ := (apC_iff G).mp h
    exact (copD_iff hD).mpr (flat_cop l l (ap_tup G h₀) (ap_tup G he) hc₀ hc)
  obtain ⟨e, he, hc⟩ := (apC_iff G).mp hs
  -- a later stage with a larger value
  obtain ⟨i, hi, hn⟩ := no (s + 1)
  obtain ⟨u, hu⟩ := G.grow hR hn
  have lt : g i s < g i (s + u) := ((lt_succ_le _ _).mpr (G.le i s)).trans_le (hu.trans (G.mono le_add_self))
  obtain ⟨e', c', he', hc'⟩ := cp (s + u)
  have := mc c' (apC_stage G a0 ((apC_iff G).mpr ⟨e', he', hc'⟩)) fun p hp q => by
    rcases place_lt (lD ▸ hp) with rfl | rfl | ⟨k, hk, rfl⟩
    · exact lexS_nil hc'.zero (lexL.mp q)
    · have := (one_lt hc.one.1 hc'.one.1).mp q
      rw [hc.one_ent.2, hc'.one_ent.2] at this
      rcases this with z | ⟨-, z⟩
      · rw [fst_pair] at z; exact olt_zero _ z
      · rw [snd_pair] at z; exact lexS_nil len_zero (lexL.mp z)
    · rw [seedAt_lt (hc.seed hk) (hc'.seed hk)] at q
      have T := (ap_tup G he).dom k hk
      have T' := (ap_tup G he').dom k hk
      rcases (he.2.2 k hk).down G (he'.2.2 k hk) le_self_add with z | z
      · rw [z] at q; exact l.irr _ T' q
      · exact l.asymm T T' q z
  subst this
  have k1 := hc.seed hi
  have k2 := hc'.seed hi
  have e1 := k1.uniq k2
  have b1 := (he.2.2 i hi).2.1
  have b2 := (he'.2.2 i hi).2.1
  rw [e1, b2] at b1
  exact lt.ne b1.symm

/-- **Minimal elements of sets of copies have exactly the strength of BΣ⁰₂**, in every model of RCA₀. -/
theorem min_iff : MinCop 𝔐 ↔ BSig2 𝔐 := ⟨fun H => bsig2_iff.mpr (bnd_of_min H), fun H => min_of_bnd (bsig2_iff.mp H)⟩

end LogicUnity.CrossRepo.WeakBase

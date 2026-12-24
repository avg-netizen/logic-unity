import LogicUnity.CrossRepo.RoadWeakBaseCltOcc

/-!
# WEAK BASE: the shifts are recovered, in every model of RCA₀

`Shf D σ`: the renaming of the seeds in D by σ, with the marks unchanged, as a relation between names. For an increasing map σ this is the graph of a function on names (`shf_ex`, `shf_uniq`), the shift of names.

* `rec_names`: **a function g of the model sends copies of patterns to copies of the same patterns if and only if it is the shift of names by an increasing map σ of the model**, along any two linear orders. σ is read off from g at the seeds; the marks are fixed by one Σ⁰₁ induction.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- An increasing map of the model from (D₁, L₁) to (D₂, L₂). -/
structure Inc (D₁ L₁ D₂ L₂ : Set 𝔐.N) {F : Set 𝔐.N} (σ : IsFun F) : Prop where
  dom : ∀ s, s ∈ D₁ → σ.val s ∈ D₂
  lt : ∀ s, s ∈ D₁ → ∀ t, t ∈ D₁ → Less L₁ s t → Less L₂ (σ.val s) (σ.val t)

/-- **y is the shift of the name x by σ.** -/
def Shf (D₁ : Set 𝔐.N) {F : Set 𝔐.N} (σ : IsFun F) (x y : 𝔐.N) : Prop := NR (fun s t => s ∈ D₁ ∧ σ.val s = t) (fun i j => i = j) x y

theorem NR.mono {S M S' M' : 𝔐.N → 𝔐.N → Prop} (h : ∀ x y, S x y → S' x y) (k : ∀ x y, M x y → M' x y) {x y : 𝔐.N} (a : NR S M x y) : NR S' M' x y :=
  ⟨a.1, a.2.1, a.2.2.1, fun i hi => by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := a.2.2.2 i hi
    exact ⟨t1, t2, t3.imp id fun ⟨s, a, x, b, c, d, e⟩ => ⟨s, a, x, b, c, d, h _ _ e⟩, t4, t5, t6, fun i hi => k _ _ (t7 i hi)⟩⟩

section
variable {D₁ L₁ D₂ L₂ : Set 𝔐.N} (l₁ : Lin D₁ L₁) (l₂ : Lin D₂ L₂)

theorem eq_PI : PI (NLt 𝔐) (NLt 𝔐) fun i j : 𝔐.N => i = j := by rintro a a' b b' rfl rfl; exact ⟨Iff.rfl, Iff.rfl⟩
theorem eq_MC : MC fun i j : 𝔐.N => i = j := by rintro j j' i i' rfl rfl; exact ⟨Iff.rfl, Iff.rfl⟩

include l₁ l₂

/-- A map that increases keeps the order in both directions. -/
theorem inc_PI {S : 𝔐.N → 𝔐.N → Prop} (d1 : ∀ s t, S s t → s ∈ D₁) (d2 : ∀ s t, S s t → t ∈ D₂) (u : ∀ s t t', S s t → S s t' → t = t') (inc : ∀ s t x y, S s x → S t y → Less L₁ s t → Less L₂ x y) : PI L₁ L₂ S := by
  intro s x t y hs ht
  rcases l₁.tot _ _ (d1 _ _ hs) (d1 _ _ ht) with q | rfl | q
  · have k := inc _ _ _ _ hs ht q
    exact ⟨iff_of_true q k, iff_of_false (fun e => l₁.irr _ (d1 _ _ ht) (by rwa [e] at q)) fun e => l₂.irr _ (d2 _ _ ht) (by rwa [e] at k)⟩
  · obtain rfl := u _ _ _ hs ht
    exact ⟨iff_of_false (l₁.irr _ (d1 _ _ hs)) (l₂.irr _ (d2 _ _ hs)), iff_of_true rfl rfl⟩
  · have k := inc _ _ _ _ ht hs q
    exact ⟨iff_of_false (l₁.asymm (d1 _ _ ht) (d1 _ _ hs) q) (l₂.asymm (d2 _ _ ht) (d2 _ _ hs) k), iff_of_false (fun e => l₁.irr _ (d1 _ _ ht) (by rwa [e] at q)) fun e => l₂.irr _ (d2 _ _ ht) (by rwa [e] at k)⟩

variable {F : Set 𝔐.N} {σ : IsFun F} (I : Inc D₁ L₁ D₂ L₂ σ)
include I

theorem shf_PI : PI L₁ L₂ fun s t => s ∈ D₁ ∧ σ.val s = t := inc_PI l₁ l₂ (fun _ _ h => h.1) (fun _ _ h => h.2 ▸ I.dom _ h.1) (fun _ _ _ h k => h.2.symm.trans k.2) fun _ _ _ _ h k q => h.2 ▸ k.2 ▸ I.lt _ h.1 _ k.1 q

/-- The shift is a function on names. -/
theorem shf_uniq {x y z : 𝔐.N} (h : Shf D₁ σ x y) (k : Shf D₁ σ x z) : y = z := (((shf_PI l₁ l₂ I).term eq_PI).seq _ _ _ _ h k).2.mp rfl

/-- The shift of a copy is a copy, with the same pattern. -/
theorem shf_copy {D c : 𝔐.N} (A : AxD D) (hc : CopD D₁ L₁ D c) : ∃ z, CopD D₂ L₂ D z ∧ ∀ p, p < fst D → Shf D₁ σ (ent c p) (ent z p) := by
  have hy := copD_closed l₁ A hc
  have h1 := l₁.dom
  obtain ⟨z, h, k⟩ := ren_copy l₁ l₂ hy (S := fun s t => s ∈ D₁ ∧ σ.val s = t) (M := fun i j => i = j) (by bdd [Fn0.memF h1, σ.graph]) (by bdd) (shf_PI l₁ l₂ I) eq_PI eq_MC
    (fun p s hp hs => ⟨_, ((seedAt_dom hy.1 hp hs)), rfl⟩) (fun s x h => h.2 ▸ I.dom _ h.1) fun p j _ _ => ⟨j, rfl⟩
  exact ⟨z, (copD_iff hc).mpr h, fun p hp => k p (hc.1.len.symm ▸ hp)⟩
where
  seedAt_dom {y : 𝔐.N} (T : Tup (NmD D₁ L₁) (NmL L₁) (len y) y) {p s : 𝔐.N} (hp : p < len y) (h : SeedAt s (ent y p)) : s ∈ D₁ := by
    rcases (nm_term (T.dom p hp) h.1).2.1 with e | ⟨x, -, e, hx⟩
    · exact absurd (h.2.1.symm.trans e) (succ_ne_zero s)
    · exact succ_inj _ _ (h.2.1.symm.trans e) ▸ hx

omit l₂ I in
/-- Every name lies in a copy of a pattern, and so do any two names. -/
theorem two_names {a b : 𝔐.N} (ha : a ∈ NmD D₁ L₁) (hb : b ∈ NmD D₁ L₁) : ∃ D y, AxD D ∧ Pat D₁ L₁ y ∧ CopD D₁ L₁ D y ∧ (∃ p, p < fst D ∧ ent y p = a) ∧ ∃ q, q < fst D ∧ ent y q = b := by
  obtain ⟨v, -, v2, v3⟩ := exists_seq (R := fun i y => (i = 0 ∧ y = a) ∨ (¬ i = 0 ∧ y = b)) (by bdd) (1 + 1) fun i _ => (Classical.em (i = 0)).elim (fun h => ⟨a, .inl ⟨h, rfl⟩⟩) fun h => ⟨b, .inr ⟨h, rfl⟩⟩
  have h0 : (0 : 𝔐.N) < 1 + 1 := zero_lt_one'.trans (lt_succ_self _)
  have e0 : ent v 0 = a := by rcases v3 0 h0 with h | h; exacts [h.2, absurd rfl h.1]
  have e1 : ent v 1 = b := by rcases v3 1 (lt_succ_self _) with h | h; exacts [absurd h.1 zero_lt_one'.ne', h.2]
  obtain ⟨y, h1, h2, -⟩ := hull l₁ (v := v) fun q hq => by rcases v3 q (v2 ▸ hq) with h | h <;> rw [h.2]; exacts [ha, hb]
  obtain ⟨D, ⟨k1, k2⟩, -⟩ := ax_of_closed l₁ h1
  obtain ⟨p, hp, e⟩ := h2 0 (v2.symm ▸ h0)
  obtain ⟨q, hq, e'⟩ := h2 1 (v2.symm ▸ lt_succ_self _)
  rw [k2.1.len] at hp hq
  exact ⟨D, y, k1, h1, k2, ⟨p, hp, e.trans e0⟩, q, hq, e'.trans e1⟩
end

/-- g sends every copy of a pattern to a copy of this pattern. -/
def KeepsD (D₁ L₁ D₂ L₂ : Set 𝔐.N) {G : Set 𝔐.N} (g : IsFun G) : Prop :=
  ∀ D c, AxD D → CopD D₁ L₁ D c → ∃ d, CopD D₂ L₂ D d ∧ ∀ p, p < fst D → ent d p = g.val (ent c p)

section
variable {D₁ L₁ D₂ L₂ : Set 𝔐.N} (l₁ : Lin D₁ L₁) (l₂ : Lin D₂ L₂) {G : Set 𝔐.N} {g : IsFun G} (H : KeepsD D₁ L₁ D₂ L₂ g)
include l₁ l₂ H

/-- Marks are fixed. -/
theorem keeps_mark (j : 𝔐.N) : ∃ z, z ∈ NmD D₁ L₁ ∧ Mrk j z ∧ Mrk j (g.val z) := by
  have hD := (names_lin l₁).dom
  have hN {a b : 𝔐.N} (ha : a ∈ NmD D₁ L₁) (hb : b ∈ NmD D₁ L₁) : (One a → One (g.val a)) ∧ (Nxt a b → Nxt (g.val a) (g.val b)) := by
    obtain ⟨D, y, A, -, hy, ⟨p, hp, rfl⟩, q, hq, rfl⟩ := two_names l₁ ha hb
    obtain ⟨d, hd, e⟩ := H D y A hy
    have S := hy.2.symm.trans hd.2
    rw [← e p hp, ← e q hq]
    exact ⟨(S.one p hp).mp, (S.next p hp q hq).mp⟩
  have key : ∀ j, ∃ x, fst x ∈ NmD D₁ L₁ ∧ (Mrk j (fst x) ∧ (g.val (fst x) = snd x ∧ Mrk j (snd x))) := by
    refine induction _ (Sig1.mk (R := fun v x => fst x ∈ NmD D₁ L₁ ∧ (Mrk (v 0) (fst x) ∧ (g.val (fst x) = snd x ∧ Mrk (v 0) (snd x)))) (by bdd [Fn0.memF hD, Fn0.mrk, g.graph, Fn0.fst, Fn0.snd])) ?_ ?_
    · obtain ⟨o, o1, o2⟩ := one_ex (D := D₁) (L := L₁)
      obtain ⟨z, z1, z2⟩ := mrk_ex (D := D₁) (L := L₁) 0
      obtain ⟨h1, h2⟩ := hN o1 z1
      refine ⟨pair z (g.val z), ?_⟩
      rw [fst_pair, snd_pair]
      refine ⟨z1, z2, rfl, ?_⟩
      rcases h2 (.inl ⟨o2, z2⟩) with h | ⟨j, -, h, -⟩
      · exact h.2
      · exact absurd ((h1 o2).2.2.symm.trans h.2.2.1) zero_lt_one'.ne
    · rintro j ⟨x, x1, x2, x3, x4⟩
      obtain ⟨z, z1, z2⟩ := mrk_ex (D := D₁) (L := L₁) (j + 1)
      refine ⟨pair z (g.val z), ?_⟩
      rw [fst_pair, snd_pair]
      refine ⟨z1, z2, rfl, ?_⟩
      have := (hN x1 z1).2 (.inr ⟨j, x2.lt, x2, z2⟩)
      rw [x3] at this
      rcases this with ⟨h, -⟩ | ⟨i, -, h, h'⟩
      · exact absurd (h.2.2.symm.trans x4.2.2.1) zero_lt_one'.ne
      · exact h.uniq x4 ▸ h'
  obtain ⟨x, x1, x2, x3, x4⟩ := key j
  exact ⟨_, x1, x2, x3 ▸ x4⟩

/-- **g is the shift by a map σ of the model.** -/
theorem keeps_shift : ∃ F, ∃ σ : IsFun F, Inc D₁ L₁ D₂ L₂ σ ∧ ∀ x, x ∈ NmD D₁ L₁ → Shf D₁ σ x (g.val x) := by
  have hD := (names_lin l₁).dom
  have h1 := l₁.dom
  -- what g does with the seeds of a closed tuple
  have sd {s z : 𝔐.N} (hz : z ∈ NmD D₁ L₁) (h : SeedAt s z) : ∃ t, t ∈ D₂ ∧ SeedAt t (g.val z) := by
    obtain ⟨D, y, A, hP, hy, ⟨p, hp, rfl⟩, -⟩ := two_names l₁ hz hz
    obtain ⟨d, hd, e⟩ := H D y A hy
    rw [← e p hp]; exact hd.seed l₂ hp (hy.sdp hp h (A.2.one p hp)) (A.2.one p hp)
  have nm (s : 𝔐.N) (hs : s ∈ D₁) : ∃ z, z ∈ NmD D₁ L₁ ∧ SeedAt s z := by
    obtain ⟨z, z1, z2, z3⟩ := one_mk (L := L₁) (t := pair (s + 1) 0) (show pair (s + 1) 0 ∈ TD D₁ from ⟨by rw [fst_pair, snd_pair], .inr ⟨s, by rw [fst_pair]; exact lt_succ_self s, fst_pair _ _, hs⟩, by rw [snd_pair]; exact pw_nil⟩)
    exact ⟨z, z1, z2, by rw [z3, fst_pair], by rw [z3, snd_pair, len_zero]⟩
  have su {s z z' : 𝔐.N} (hz : z ∈ NmD D₁ L₁) (hz' : z' ∈ NmD D₁ L₁) (h : SeedAt s z) (h' : SeedAt s z') : z = z' :=
    nm_one hz hz' h.1 h'.1 (h.2.1.trans h'.2.1.symm) (by rw [eq_nil (nm_exp hz h.1).1 h.2.2, eq_nil (nm_exp hz' h'.1).1 h'.2.2])
  obtain ⟨σ, hσ⟩ := fun1 (R := fun s t => ∃ x, (¬ s ∈ D₁ ∧ t = 0) ∨ (fst x ∈ NmD D₁ L₁ ∧ (SeedAt s (fst x) ∧ (g.val (fst x) = snd x ∧ SeedAt t (snd x)))))
    (Sig1.mk (R := fun v x => (¬ v 0 ∈ D₁ ∧ v 1 = 0) ∨ (fst x ∈ NmD D₁ L₁ ∧ (SeedAt (v 0) (fst x) ∧ (g.val (fst x) = snd x ∧ SeedAt (v 1) (snd x))))) (by bdd [Fn0.memF hD, Fn0.memF h1, Fn0.seedAt, g.graph, Fn0.fst, Fn0.snd])) (fun s => by
      by_cases hs : s ∈ D₁
      · obtain ⟨z, z1, z2⟩ := nm s hs
        obtain ⟨t, -, ht⟩ := sd z1 z2
        exact ⟨t, pair z (g.val z), .inr (by rw [fst_pair, snd_pair]; exact ⟨z1, z2, rfl, ht⟩)⟩
      · exact ⟨0, 0, .inl ⟨hs, rfl⟩⟩) (by
      rintro s t t' ⟨x, h | ⟨a1, a2, a3, a4⟩⟩ ⟨x', h' | ⟨b1, b2, b3, b4⟩⟩
      · exact h.2.trans h'.2.symm
      · exact absurd (seed_mem b1 b2) h.1
      · exact absurd (seed_mem a1 a2) h'.1
      · rw [← a3] at a4; rw [← b3, ← su a1 b1 a2 b2] at b4; exact a4.uniq b4)
  have vl {s z t : 𝔐.N} (hz : z ∈ NmD D₁ L₁) (h : SeedAt s z) (k : SeedAt t (g.val z)) : σ.val s = t := by
    rcases hσ s with ⟨x, c | ⟨a1, a2, a3, a4⟩⟩
    · exact absurd (seed_mem hz h) c.1
    · rw [← a3, ← su hz a1 h a2] at a4; exact a4.uniq k
  refine ⟨_, σ, ⟨fun s hs => ?_, fun s hs t ht q => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨z, z1, z2⟩ := nm s hs
    obtain ⟨t, h, k⟩ := sd z1 z2
    exact vl z1 z2 k ▸ h
  · obtain ⟨a, a1, a2⟩ := nm s hs
    obtain ⟨b, b1, b2⟩ := nm t ht
    obtain ⟨s', -, k1⟩ := sd a1 a2
    obtain ⟨t', -, k2⟩ := sd b1 b2
    rw [vl a1 a2 k1, vl b1 b2 k2]
    have lt := (seedAt_lt (L := L₁) a2 b2).mpr q
    obtain ⟨D, y, A, hP, hy, ⟨p, hp, rfl⟩, r, hr, rfl⟩ := two_names l₁ a1 b1
    obtain ⟨d, hd, e⟩ := H D y A hy
    rw [← e p hp] at k1; rw [← e r hr] at k2
    exact (seedAt_lt k1 k2).mp (hd.1.inc r hr p ((hy.1.lt_iff (names_lin l₁) hp hr).mp lt))
  · obtain ⟨D, y, A, hP, hy, ⟨p, hp, rfl⟩, -⟩ := two_names l₁ hx hx
    obtain ⟨d, hd, e⟩ := H D y A hy
    have R := copy_ren l₁ l₂ hP ((copD_iff hy).mp hd) p (hy.1.len.symm ▸ hp)
    rw [e p hp] at R
    refine R.mono ?_ ?_
    · rintro s t ⟨q, hq, a, b⟩
      have hq := hy.1.len ▸ hq
      rw [e q hq] at b
      exact ⟨seed_mem (hy.1.dom q hq) a, vl (hy.1.dom q hq) a b⟩
    · rintro i j ⟨q, hq, a, b⟩
      have hq := hy.1.len ▸ hq
      rw [e q hq] at b
      obtain ⟨z, z1, z2, z3⟩ := keeps_mark l₁ l₂ H i
      rw [mrk_uniq (hy.1.dom q hq) z1 a z2] at b
      exact z3.uniq b
where
  seed_mem {z s : 𝔐.N} (hz : z ∈ NmD D₁ L₁) (h : SeedAt s z) : s ∈ D₁ := by
    rcases (nm_term hz h.1).2.1 with e | ⟨x, -, e, hx⟩
    · exact absurd (h.2.1.symm.trans e) (succ_ne_zero s)
    · exact succ_inj _ _ (h.2.1.symm.trans e) ▸ hx
end

/-- **Recovery of the shifts, in every model of RCA₀.** For linear orders (D₁, L₁) and (D₂, L₂) and a function g of the model: g sends copies of patterns to copies of the same patterns if and only if g is, on names, the shift by an increasing map σ of the model. -/
theorem rec_names {D₁ L₁ D₂ L₂ : Set 𝔐.N} (l₁ : Lin D₁ L₁) (l₂ : Lin D₂ L₂) {G : Set 𝔐.N} (g : IsFun G) :
    KeepsD D₁ L₁ D₂ L₂ g ↔ ∃ F, ∃ σ : IsFun F, Inc D₁ L₁ D₂ L₂ σ ∧ ∀ x, x ∈ NmD D₁ L₁ → Shf D₁ σ x (g.val x) := by
  refine ⟨keeps_shift l₁ l₂, ?_⟩
  rintro ⟨F, σ, I, h⟩ D c A hc
  obtain ⟨z, h1, h2⟩ := shf_copy l₁ l₂ I A hc
  exact ⟨z, h1, fun p hp => shf_uniq l₁ l₂ I (h2 p hp) (h _ (hc.1.dom p hp))⟩

/-- The map σ is determined by g. -/
theorem shift_uniq {D₁ L₁ : Set 𝔐.N} {F F' : Set 𝔐.N} {σ : IsFun F} {σ' : IsFun F'} {f : 𝔐.N → 𝔐.N} (h : ∀ x, x ∈ NmD D₁ L₁ → Shf D₁ σ x (f x)) (h' : ∀ x, x ∈ NmD D₁ L₁ → Shf D₁ σ' x (f x)) (s : 𝔐.N) (hs : s ∈ D₁) : σ.val s = σ'.val s := by
  obtain ⟨z, z1, z2, z3⟩ := one_mk (L := L₁) (t := pair (s + 1) 0) (show pair (s + 1) 0 ∈ TD D₁ from ⟨by rw [fst_pair, snd_pair], .inr ⟨s, by rw [fst_pair]; exact lt_succ_self s, fst_pair _ _, hs⟩, by rw [snd_pair]; exact pw_nil⟩)
  have k : SeedAt s z := ⟨z2, by rw [z3, fst_pair], by rw [z3, snd_pair, len_zero]⟩
  obtain ⟨t, a, b⟩ := (h z z1).seed k
  obtain ⟨t', a', b'⟩ := (h' z z1).seed k
  rw [b.2, b'.2]; exact a.uniq a'

end LogicUnity.CrossRepo.WeakBase

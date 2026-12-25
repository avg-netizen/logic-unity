import RoadWeakBaseClrHul
import LogicUnity.CrossRepo.RoadWeakBaseCltMore

/-!
# WEAK BASE: minimal copies of patterns that are not closed, in every model of RCA₀

Here D is any table of the relations on n > 0 places; the list `AxD` of the conditions for closed sets is not asked. `CopD D' L D c`: c is an increasing tuple of names with this table. `MinD D' L D c`: c is a copy, and no other copy is below c at each place.

* **`min_ex`**: along every well-order (D', L), below every copy of D there is a minimal one. For all D at once, also with a nonstandard number of places. No principle beyond RCA₀ is used.
* **`min_fun`**: along ω one function of the model gives a minimal copy for every D that has a copy.

The proof. Below each copy there is a part of the least copy of a closed pattern E with E and the chosen places below a bound that depends on n only (`low_ex`, from `short_ex` and `hull_few`). Least copies compare as their canonical copies along ω, so among the finitely many
(E, s) that give a copy of D one is minimal, and it is found without looking at the order.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- c is a copy of D such that no other copy is place by place below or equal to c. -/
def MinD (D' L : Set 𝔐.N) (D c : 𝔐.N) : Prop := CopD D' L D c ∧ ∀ c', CopD D' L D c' → (∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent c' p)) → c' = c

/-- d consists of the entries of y at the places in s. -/
def Pck (n s y d : 𝔐.N) : Prop := IsSeq d ∧ (len d = n ∧ ∀ p, p < n → ent d p = ent y (ent s p))
theorem pck_ex (n s y : 𝔐.N) : ∃ d, Pck n s y d := seq_fn (g := fun p => ent y (ent s p)) (by bdd [Fn0.ent]) n

/-- **Chosen places of a closed pattern**: if they give a copy of D in one copy, then in every copy, along every order. -/
theorem pick_copy {D₁ L₁ D₂ L₂ : Set 𝔐.N} (l₁ : Lin D₁ L₁) (l₂ : Lin D₂ L₂) {E D s y y' d d' : 𝔐.N} (hy : CopD D₁ L₁ E y) (hy' : CopD D₂ L₂ E y') (hs : ∀ p, p < fst D → ent s p < fst E)
    (h : Pck (fst D) s y d) (h' : Pck (fst D) s y' d') (c : CopD D₁ L₁ D d) : CopD D₂ L₂ D d' := by
  obtain ⟨-, -, e⟩ := h
  obtain ⟨k1, k2, e'⟩ := h'
  refine ⟨⟨k1, k2, fun p hp => e' p hp ▸ hy'.1.dom _ (hs p hp), fun p hp q hq => ?_⟩, c.2.trans ⟨fun a ha b hb x hx => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha b hb x hx => ?_, fun a ha => ?_, fun a ha b hb => ?_⟩⟩
  · have hq' := hq.trans hp
    have := c.1.inc p hp q hq
    rw [e p hp, e q hq'] at this
    rw [e' p hp, e' q hq']
    exact (hy'.1.lt_iff (names_lin l₂) (hs q hq') (hs p hp)).mpr ((hy.1.lt_iff (names_lin l₁) (hs q hq') (hs p hp)).mp this)
  · show AddR _ (ent d a) (ent d b) (ent d x) ↔ AddR _ (ent d' a) (ent d' b) (ent d' x)
    rw [e a ha, e b hb, e x hx, e' a ha, e' b hb, e' x hx]
    exact (hy.2.sum _ (hs a ha) _ (hs b hb) _ (hs x hx)).symm.trans (hy'.2.sum _ (hs a ha) _ (hs b hb) _ (hs x hx))
  · show ClP (ent d a) ↔ ClP (ent d' a); rw [e a ha, e' a ha]; exact (hy.2.closed _ (hs a ha)).symm.trans (hy'.2.closed _ (hs a ha))
  · show One (ent d a) ↔ One (ent d' a); rw [e a ha, e' a ha]; exact (hy.2.one _ (hs a ha)).symm.trans (hy'.2.one _ (hs a ha))
  · show len (ent d a) = 1 ↔ len (ent d' a) = 1; rw [e a ha, e' a ha]; exact (hy.2.ind _ (hs a ha)).symm.trans (hy'.2.ind _ (hs a ha))
  · show TimesR (ent d a) (ent d b) (ent d x) ↔ TimesR (ent d' a) (ent d' b) (ent d' x)
    rw [e a ha, e b hb, e x hx, e' a ha, e' b hb, e' x hx]
    exact (hy.2.times _ (hs a ha) _ (hs b hb) _ (hs x hx)).symm.trans (hy'.2.times _ (hs a ha) _ (hs b hb) _ (hs x hx))
  · show IsM (ent d a) ↔ IsM (ent d' a); rw [e a ha, e' a ha]; exact (hy.2.mark _ (hs a ha)).symm.trans (hy'.2.mark _ (hs a ha))
  · show Nxt (ent d a) (ent d b) ↔ Nxt (ent d' a) (ent d' b); rw [e a ha, e b hb, e' a ha, e' b hb]
    exact (hy.2.next _ (hs a ha) _ (hs b hb)).symm.trans (hy'.2.next _ (hs a ha) _ (hs b hb))

/-- b bounds the pairs (closed pattern, chosen places) that are needed for n places. -/
def Bnd (n b : 𝔐.N) : Prop := ∃ b1 b2 w w', Bds n b1 b2 ∧ Cert (tri (hb n b1 b2) (hb n b1 b2) (hb n b1 b2) + 1) (1 + 1) w ∧ Cert n (hb n b1 b2) w' ∧ b = pair (fb (hb n b1 b2) w) w' + 1
theorem bnd_ex (n : 𝔐.N) : ∃ b, Bnd n b := by
  obtain ⟨b1, b2, h⟩ := bds_ex n
  obtain ⟨w, hw⟩ := cert_ex (1 + 1 : 𝔐.N) (tri (hb n b1 b2) (hb n b1 b2) (hb n b1 b2) + 1)
  obtain ⟨w', hw'⟩ := cert_ex (hb n b1 b2) n
  exact ⟨_, b1, b2, w, w', h, hw, hw', rfl⟩

/-- **Below every copy of D there is a part of a copy of a small closed pattern that is a copy of D.** -/
theorem low_ex {D' L : Set 𝔐.N} (l : Lin D' L) {D c b : 𝔐.N} (n0 : 0 < fst D) (B : Bnd (fst D) b) (hc : CopD D' L D c) :
    ∃ E s, pair E s < b ∧ AxD E ∧ IsSeq s ∧ len s = fst D ∧ (∀ p, p < fst D → ent s p < fst E) ∧ ∃ y d, CopD D' L E y ∧ Pck (fst D) s y d ∧ CopD D' L D d ∧ ∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent d p) := by
  obtain ⟨b1, b2, w, w', H, C, C', rfl⟩ := B
  obtain ⟨d, T, S, le, sh⟩ := short_ex l H hc.1
  have hd : CopD D' L D d := ⟨T, hc.2.trans (same_iff.mp S)⟩
  obtain ⟨y, hy, form, has, -⟩ := hull_of l (v := d) (fun q hq => T.dom q (T.len ▸ hq)) ⟨0, T.len.symm ▸ n0⟩
  have small := hull_few l T.len (fun q hq => (sh q hq).1) (fun q hq => (sh q hq).2) hy.1 form
  obtain ⟨E, ⟨A, hE⟩, -⟩ := ax_of_closed l hy
  have eE := hE.1.len
  obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun p q => q < len y ∧ ent y q = ent d p) (by bdd [Fn0.len, Fn0.ent]) (fst D) fun p hp => has p (T.len.symm ▸ hp)
  have hs (p) (hp : p < fst D) : ent s p < fst E := eE ▸ (s3 p hp).1
  refine ⟨E, s, (lt_succ_le _ _).mpr (pair_mono (few_le C A (eE ▸ small)).le (C'.bd s1 s2.le fun p hp => ((s3 p (s2 ▸ hp)).1.trans_le small)).le), A, s1, s2, hs, y, d, hE, ⟨T.seq, T.len, fun p hp => (s3 p hp).2.symm⟩, hd, le⟩

/-- A finite nonempty set has a minimal element for every transitive relation without loops. -/
theorem fin_min {Q : 𝔐.N → Prop} {R : 𝔐.N → 𝔐.N → Prop} (hQ : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Q (v 0)) (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (ir : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z) {b a : 𝔐.N} (ha : Q a) (ab : a < b)
    : ∃ m, m < b ∧ Q m ∧ ∀ z, z < b → Q z → ¬ R z m := by
  have key : ∀ k, k ≤ b → ∃ m, m < b ∧ (Q m ∧ ∀ z, z < k → Q z → ¬ R z m) := by
    refine indF (by bdd [hQ.app1, hR.app2]) (fun _ => ⟨a, ab, ha, fun z hz => absurd hz (not_lt_zero z)⟩) fun k ih hk => ?_
    have hk := (succ_le _ _).mp hk
    obtain ⟨m, m1, m2, m3⟩ := ih hk.le
    by_cases c : Q k ∧ R k m
    · refine ⟨k, hk, c.1, fun z hz q r => ?_⟩
      rcases (lt_succ _ _).mp hz with h | rfl
      exacts [m3 z h q (tr _ _ _ r c.2), ir _ r]
    · refine ⟨m, m1, m2, fun z hz q r => ?_⟩
      rcases (lt_succ _ _).mp hz with h | rfl
      exacts [m3 z h q r, c ⟨q, r⟩]
  exact key b le_rfl

theorem nlt_trans {D L : Set 𝔐.N} (l : Lin D L) {a b c : 𝔐.N} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (h : ¬ Less L b a) (k : ¬ Less L c b) : ¬ Less L c a := fun q => by
  rcases l.tot b c hb hc with z | z | z
  exacts [h (l.tr _ _ _ hb hc ha z q), h (z ▸ q), k z]
theorem nlt_antisymm {D L : Set 𝔐.N} (l : Lin D L) {a b : 𝔐.N} (ha : a ∈ D) (hb : b ∈ D) (h : ¬ Less L b a) (k : ¬ Less L a b) : a = b := by
  rcases l.tot a b ha hb with z | z | z
  exacts [absurd z k, z, absurd z h]

/-! ### The search -/

variable (𝔐) in
/-- The picks from the canonical copies: a function of the model. -/
theorem pick_fun : ∃ G, ∃ g : IsFun (𝔐 := 𝔐) G, ∀ E s, AxD E → ∃ e, Can E e ∧ LeaD Set.univ (NLt 𝔐) E e ∧ Pck (len s) s e (g.val (pair E s)) := by
  obtain ⟨g, hg⟩ := fun1 (𝔐 := 𝔐) (R := fun z d => (AxD (fst z) ∧ ∃ e, Can (fst z) e ∧ Pck (len (snd z)) (snd z) e d) ∨ (¬ AxD (fst z) ∧ d = 0))
    ((Sig1.mk (R := fun v e => (AxD (fst (v 0)) ∧ (Can (fst (v 0)) e ∧ Pck (len (snd (v 0))) (snd (v 0)) e (v 1))) ∨ (¬ AxD (fst (v 0)) ∧ v 1 = 0)) (by unfold Pck; bdd [sig_axD, sig_can, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd])).of_iff fun v => by
      constructor
      · rintro (⟨A, e, h⟩ | h)
        exacts [⟨e, .inl ⟨A, h⟩⟩, ⟨0, .inr h⟩]
      · rintro ⟨e, ⟨A, h⟩ | h⟩
        exacts [.inl ⟨A, e, h⟩, .inr h]) (fun z => by
      by_cases A : AxD (fst z)
      · obtain ⟨e, h⟩ := can_ex A; obtain ⟨d, k⟩ := pck_ex (len (snd z)) (snd z) e; exact ⟨d, .inl ⟨A, e, h, k⟩⟩
      · exact ⟨0, .inr ⟨A, rfl⟩⟩) (by
      rintro z d d' (⟨A, e, h, k⟩ | h) (⟨A', e', h', k'⟩ | h')
      · obtain rfl := can_uniq A h h'
        exact seq_ext k.1 k'.1 (k.2.1.trans k'.2.1.symm) fun p hp => (k.2.2 p (k.2.1 ▸ hp)).trans (k'.2.2 p (k.2.1 ▸ hp)).symm
      · exact absurd A h'.1
      · exact absurd A' h.1
      · exact h.2.trans h'.2.symm)
  refine ⟨_, g, fun E s A => ?_⟩
  obtain ⟨-, e, h, k⟩ := (hg (pair E s)).resolve_right fun h => h.1 (by rwa [fst_pair])
  rw [fst_pair] at h; rw [snd_pair] at k
  exact ⟨e, h, can_least A h, k⟩

section
variable {G : Set 𝔐.N} (g : IsFun G)
/-- z = (E, s): E is a closed pattern, and the places s in its canonical copy give a copy of D. -/
def Gd (D z : 𝔐.N) : Prop := AxD (fst z) ∧ (z = pair (fst z) (snd z) ∧ IsSeq (snd z) ∧ len (snd z) = fst D ∧ (∀ p, p < fst D → ent (snd z) p < fst (fst z))) ∧ CopD Set.univ (NLt 𝔐) D (g.val z)
/-- The pick z is not above the pick z'. -/
def Bl (n z z' : 𝔐.N) : Prop := ∀ p, p < n → ¬ Less (NmL (NLt 𝔐)) (ent (g.val z') p) (ent (g.val z) p)
/-- z is minimal among the picks below b that occur, where occurrence is given by O. -/
def Bst (O : Set 𝔐.N) (D b z : 𝔐.N) : Prop := (z < b ∧ Gd g D z ∧ fst z ∈ O) ∧ ∀ z', z' < b → Gd g D z' → fst z' ∈ O → Bl g (fst D) z' z → Bl g (fst D) z z'

/-- The same with a bound B for the values of g. -/
def GdB (B D z : 𝔐.N) : Prop := AxD (fst z) ∧ (z = pair (fst z) (snd z) ∧ IsSeq (snd z) ∧ len (snd z) = fst D ∧ (∀ p, p < fst D → ent (snd z) p < fst (fst z))) ∧ ∃ d, d < B ∧ (g.val z = d ∧ CopD Set.univ (NLt 𝔐) D d)
def BlB (B n z z' : 𝔐.N) : Prop := ∃ d, d < B ∧ (g.val z = d ∧ ∃ d', d' < B ∧ (g.val z' = d' ∧ ∀ p, p < n → ¬ Less (NmL (NLt 𝔐)) (ent d' p) (ent d p)))
theorem sig_gd {m : ℕ} {B a c : (Fin m → 𝔐.N) → 𝔐.N} (hB : Fn0 B) (ha : Fn0 a) (hc : Fn0 c) : Sig0 𝔐 fun v => GdB g (B v) (a v) (c v) := by
  refine Sig0.app3 (P := GdB g) ?_ hB ha hc
  unfold GdB; bdd [sig_axD, sig_copD nlt_lin, g.graph, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem sig_bl {m : ℕ} {B n a c : (Fin m → 𝔐.N) → 𝔐.N} (hB : Fn0 B) (hn : Fn0 n) (ha : Fn0 a) (hc : Fn0 c) : Sig0 𝔐 fun v => BlB g (B v) (n v) (a v) (c v) := by
  have hL := (names_lin (nlt_lin (𝔐 := 𝔐))).graph
  refine Sig0.app4 (P := BlB g) ?_ hB hn ha hc
  unfold BlB; bdd [g.graph, Fn0.less hL, Fn0.ent]
theorem gd_iff {B D z : 𝔐.N} (h : g.val z < B) : GdB g B D z ↔ Gd g D z :=
  and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨_, _, e, k⟩ => e ▸ k, fun k => ⟨_, h, rfl, k⟩⟩
theorem bl_iff {B n z z' : 𝔐.N} (h : g.val z < B) (h' : g.val z' < B) : BlB g B n z z' ↔ Bl g n z z' :=
  ⟨fun ⟨_, _, e, _, _, e', k⟩ => by subst e; subst e'; exact k, fun k => ⟨_, h, rfl, _, h', rfl, k⟩⟩

theorem val_bd (b : 𝔐.N) : ∃ B, ∀ z, z < b → g.val z < B := by
  obtain ⟨B, h⟩ := bounding (R := fun z d => g.val z = d) (Sig0.sig1 (by bdd [g.graph])) b fun z _ => ⟨_, rfl⟩
  exact ⟨B, fun z hz => by obtain ⟨d, h1, h2⟩ := h z hz; exact h2 ▸ h1⟩

theorem bl_trans {D x y z : 𝔐.N} (hx : Gd g D x) (hy : Gd g D y) (hz : Gd g D z) (h : Bl g (fst D) x y) (k : Bl g (fst D) y z) : Bl g (fst D) x z :=
  fun p hp => nlt_trans (names_lin nlt_lin) (hx.2.2.1.dom p hp) (hy.2.2.1.dom p hp) (hz.2.2.1.dom p hp) (h p hp) (k p hp)

/-- Below every pick there is a minimal one. -/
theorem bst_ex {O : Set 𝔐.N} (hO : O ∈ 𝔐.sets) {D b a : 𝔐.N} (ab : a < b) (ha : Gd g D a) (oa : fst a ∈ O) : ∃ z, Bst g O D b z ∧ Bl g (fst D) z a := by
  obtain ⟨B, hB⟩ := val_bd g b
  have bd {z} (hz : z < b) := hB z hz
  obtain ⟨m, m1, ⟨-, m2, m3, m4⟩, m5⟩ := fin_min (𝔐 := 𝔐) (Q := fun z => z < b ∧ Gd g D z ∧ fst z ∈ O ∧ Bl g (fst D) z a) (R := fun z z' => (z < b ∧ z' < b) ∧ (Gd g D z ∧ Gd g D z') ∧ Bl g (fst D) z z' ∧ ¬ Bl g (fst D) z' z)
    (Sig0.of_iff (Sig0.and (Fn0.ltF (.var 0) (.const b)) (Sig0.and (sig_gd g (.const B) (.const D) (.var 0)) (Sig0.and (Fn0.memF hO (.fst (.var 0))) (sig_bl g (.const B) (.const (fst D)) (.var 0) (.const a))))) fun v =>
      and_congr_right fun h => and_congr (gd_iff g (bd h)).symm (and_congr_right fun _ => (bl_iff g (bd h) (bd ab)).symm))
    (Sig0.of_iff (Sig0.and (Sig0.and (Fn0.ltF (.var 0) (.const b)) (Fn0.ltF (.var 1) (.const b))) (Sig0.and (Sig0.and (sig_gd g (.const B) (.const D) (.var 0)) (sig_gd g (.const B) (.const D) (.var 1))) (Sig0.and (sig_bl g (.const B) (.const (fst D)) (.var 0) (.var 1)) (Sig0.not (sig_bl g (.const B) (.const (fst D)) (.var 1) (.var 0)))))) fun v =>
      and_congr_right fun h => and_congr (and_congr (gd_iff g (bd h.1)).symm (gd_iff g (bd h.2)).symm) (and_congr (bl_iff g (bd h.1) (bd h.2)).symm (not_congr (bl_iff g (bd h.2) (bd h.1)).symm)))
    (fun x h => h.2.2.2 h.2.2.1) (fun x y z ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩ => ⟨⟨h1.1, k1.2⟩, ⟨h2.1, k2.2⟩, bl_trans g h2.1 h2.2 k2.2 h3 k3, fun q => h4 (bl_trans g h2.2 k2.2 h2.1 k3 q)⟩)
    (b := b) (a := a) ⟨ab, ha, oa, fun p hp => (names_lin nlt_lin).irr _ (ha.2.2.1.dom p hp)⟩ ab
  refine ⟨m, ⟨⟨m1, m2, m3⟩, fun z hz h o k => ?_⟩, m4⟩
  by_contra c
  exact m5 z hz ⟨hz, h, o, bl_trans g h m2 ha k m4⟩ ⟨⟨hz, m1⟩, ⟨h, m2⟩, k, c⟩
end

section
variable {G : Set 𝔐.N} {g : IsFun G} (hg : ∀ E s, AxD E → ∃ e, Can E e ∧ LeaD Set.univ (NLt 𝔐) E e ∧ Pck (len s) s e (g.val (pair E s)))
variable {D' L : Set 𝔐.N} (l : Lin D' L) (lea : ∀ E, AxD E → (∃ c, CopD D' L E c) → ∃ d, LeaD D' L E d) {D b : 𝔐.N} (n0 : 0 < fst D) (B : Bnd (fst D) b)
include hg l

/-- Least copies compare as the canonical ones. -/
theorem bl_tr {E s E' s' y y' d d' : 𝔐.N} (A : AxD E) (A' : AxD E') (hs : len s = fst D ∧ ∀ p, p < fst D → ent s p < fst E) (hs' : len s' = fst D ∧ ∀ p, p < fst D → ent s' p < fst E') (hy : LeaD D' L E y) (hy' : LeaD D' L E' y') (h : Pck (fst D) s y d) (h' : Pck (fst D) s' y' d') :
    Bl g (fst D) (pair E s) (pair E' s') ↔ ∀ p, p < fst D → ¬ Less (NmL L) (ent d' p) (ent d p) := by
  obtain ⟨e, -, e1, e2⟩ := hg E s A
  obtain ⟨e', -, e1', e2'⟩ := hg E' s' A'
  rw [hs.1] at e2; rw [hs'.1] at e2'
  refine forall_congr' fun p => imp_congr_right fun hp => not_congr ?_
  rw [e2.2.2 p hp, e2'.2.2 p hp, h.2.2 p hp, h'.2.2 p hp]
  exact agree_names nlt_lin l A A' e1 e1' hy hy' (hs.2 p hp) (hs'.2 p hp)

include lea n0 B
/-- **A minimal pick gives a minimal copy.** -/
theorem bst_min {E s y d : 𝔐.N} (h : Bst g {E | AxD E ∧ ∃ c, CopD D' L E c} D b (pair E s)) (hy : LeaD D' L E y) (hd : Pck (fst D) s y d) : MinD D' L D d := by
  have o := names_lin l
  obtain ⟨⟨-, ⟨A, ⟨-, -, s2, s3⟩, c⟩, -⟩, best⟩ := h
  rw [fst_pair] at A s3; rw [snd_pair] at s2 s3
  obtain ⟨e, -, e1, e2⟩ := hg E s A
  have hc : CopD D' L D d := pick_copy nlt_lin l e1.1 hy.1 s3 (s2 ▸ e2) hd c
  refine ⟨hc, fun c' h' le => ?_⟩
  obtain ⟨E', s', bd, A', t1, t2, t3, y', d', k1, k2, k3, k4⟩ := low_ex l n0 B h'
  obtain ⟨z, hz⟩ := lea E' A' ⟨y', k1⟩
  obtain ⟨r, hr⟩ := pck_ex (fst D) s' z
  have cr := pick_copy l l k1 hz.1 t3 k2 hr k3
  obtain ⟨e', -, e1', e2'⟩ := hg E' s' A'
  have rd (p) (hp : p < fst D) : ¬ Less (NmL L) (ent d' p) (ent r p) := by rw [k2.2.2 p hp, hr.2.2 p hp]; exact hz.2 y' k1 _ (t3 p hp)
  have rc (p) (hp : p < fst D) : ¬ Less (NmL L) (ent c' p) (ent r p) := nlt_trans o (cr.1.dom p hp) (k3.1.dom p hp) (h'.1.dom p hp) (rd p hp) (k4 p hp)
  have m := best (pair E' s') bd ⟨by rwa [fst_pair], by rw [fst_pair, snd_pair]; exact ⟨rfl, t1, t2, t3⟩, pick_copy l nlt_lin k1 e1'.1 t3 k2 (t2 ▸ e2') k3⟩ (by rw [fst_pair]; exact ⟨A', y', k1⟩)
    ((bl_tr hg l A' A ⟨t2, t3⟩ ⟨s2, s3⟩ hz hy hr hd).mpr fun p hp => nlt_trans o (cr.1.dom p hp) (h'.1.dom p hp) (hc.1.dom p hp) (rc p hp) (le p hp))
  have m := (bl_tr hg l A A' ⟨s2, s3⟩ ⟨t2, t3⟩ hy hz hd hr).mp m
  refine seq_ext h'.1.seq hc.1.seq (h'.1.len.trans hc.1.len.symm) fun p hp => ?_
  have hp := h'.1.len ▸ hp
  exact nlt_antisymm o (h'.1.dom p hp) (hc.1.dom p hp) (le p hp) (nlt_trans o (hc.1.dom p hp) (cr.1.dom p hp) (h'.1.dom p hp) (m p hp) (rc p hp))
end

/-- **Along every well-order, below every copy of D there is a minimal copy**, for every table D of relations on at least one place. In every model of RCA₀. -/
theorem min_ex {D' L : Set 𝔐.N} (w : WO D' L) {D c : 𝔐.N} (n0 : 0 < fst D) (hc : CopD D' L D c) : ∃ d, MinD D' L D d ∧ ∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent d p) := by
  have l := w.toLin
  have o := names_lin l
  obtain ⟨G, g, hg⟩ := pick_fun 𝔐
  obtain ⟨b, B⟩ := bnd_ex (fst D)
  have lea (E) (A : AxD E) (h : ∃ c, CopD D' L E c) : ∃ d, LeaD D' L E d := h.elim fun _ h => leaD_ex w A h
  obtain ⟨E, s, bd, A, s1, s2, s3, y, d, k1, k2, k3, k4⟩ := low_ex l n0 B hc
  obtain ⟨e, -, e1, e2⟩ := hg E s A
  obtain ⟨z, hz, le⟩ := bst_ex g (More.occ_set l) bd (D := D) ⟨by rwa [fst_pair], by rw [fst_pair, snd_pair]; exact ⟨rfl, s1, s2, s3⟩, pick_copy l nlt_lin k1 e1.1 s3 k2 (s2 ▸ e2) k3⟩ (by rw [fst_pair]; exact ⟨A, y, k1⟩)
  obtain ⟨E', s', rfl⟩ : ∃ E' s', z = pair E' s' := ⟨_, _, hz.1.2.1.2.1.1⟩
  have occ := hz.1.2.2
  have good := hz.1.2.1.2.1
  rw [fst_pair] at occ good; rw [snd_pair] at good
  obtain ⟨y', hy'⟩ := lea E' occ.1 occ.2
  obtain ⟨y1, hy1⟩ := lea E A ⟨y, k1⟩
  obtain ⟨d', hd'⟩ := pck_ex (fst D) s' y'
  obtain ⟨r, hr⟩ := pck_ex (fst D) s y1
  have M := bst_min hg l lea n0 B hz hy' hd'
  have R := pick_copy l l k1 hy1.1 s3 k2 hr k3
  refine ⟨d', M, fun p hp => nlt_trans o (M.1.1.dom p hp) (R.1.dom p hp) (hc.1.dom p hp) ((bl_tr hg l occ.1 A good.2.2 ⟨s2, s3⟩ hy' hy1 hd' hr).mp le p hp) ?_⟩
  refine nlt_trans o (R.1.dom p hp) (k3.1.dom p hp) (hc.1.dom p hp) ?_ (k4 p hp)
  rw [k2.2.2 p hp, hr.2.2 p hp]; exact hy1.2 y k1 _ (s3 p hp)

/-! ### One function along ω -/

/-- A total relation with a Σ⁰₁ graph contains a function of the model. -/
theorem uniformize {R : 𝔐.N → 𝔐.N → Prop} (h : Sig1 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (t : ∀ x, ∃ y, R x y) : ∃ F, ∃ f : IsFun (𝔐 := 𝔐) F, ∀ x, R x (f.val x) := by
  obtain ⟨T, hT, e⟩ := h.mat2
  obtain ⟨f, hf⟩ := fun1 (𝔐 := 𝔐) (R := fun x y => ∃ w, (T (snd w) x (fst w) ∧ ∀ w', w' < w → ¬ T (snd w') x (fst w')) ∧ y = fst w)
    (Sig1.mk (R := fun v w => (T (snd w) (v 0) (fst w) ∧ ∀ w', w' < w → ¬ T (snd w') (v 0) (fst w')) ∧ v 1 = fst w) (by bdd [hT.app3, Fn0.fst, Fn0.snd])) (fun x => by
      obtain ⟨y, hy⟩ := t x
      obtain ⟨z, hz⟩ := (e x y).mp hy
      obtain ⟨w, h1, h2⟩ := sig_least (P := fun w => T (snd w) x (fst w)) (Sig0.sig1 (by bdd [hT.app3, Fn0.fst, Fn0.snd])) (a := pair y z) (by rwa [fst_pair, snd_pair])
      exact ⟨_, w, ⟨h1, h2⟩, rfl⟩) (by
      rintro x _ _ ⟨w, ⟨h1, h2⟩, rfl⟩ ⟨w', ⟨h1', h2'⟩, rfl⟩
      rcases lt_trichotomy w w' with c | rfl | c
      exacts [absurd h1 (h2' w c), rfl, absurd h1' (h2 w' c)])
  refine ⟨_, f, fun x => ?_⟩
  obtain ⟨w, ⟨h, -⟩, e'⟩ := hf x
  rw [e']; exact (e _ _).mpr ⟨_, h⟩

/-- The bound with its certificates. -/
def BndC (n b b1 b2 w w' w1 w2 : 𝔐.N) : Prop := (Cert (ex n) 8 w1 ∧ b1 = bk (ex n) w1 ∧ Cert (ex (pair n b1 + 1)) 8 w2 ∧ b2 = bk (ex (pair n b1 + 1)) w2) ∧ Cert (tri (hb n b1 b2) (hb n b1 b2) (hb n b1 b2) + 1) (1 + 1) w ∧ Cert n (hb n b1 b2) w' ∧ b = pair (fb (hb n b1 b2) w) w' + 1
def BndU (n b u : 𝔐.N) : Prop := BndC n b (fst u) (fst (snd u)) (fst (snd (snd u))) (fst (snd (snd (snd u)))) (fst (snd (snd (snd (snd u))))) (snd (snd (snd (snd (snd u)))))
theorem bndU_iff (n b : 𝔐.N) : Bnd n b ↔ ∃ u, BndU n b u := by
  constructor
  · rintro ⟨b1, b2, w, w', ⟨w1, w2, h⟩, k⟩
    exact ⟨pair b1 (pair b2 (pair w (pair w' (pair w1 w2)))), by unfold BndU; simp only [fst_pair, snd_pair]; exact ⟨h, k⟩⟩
  · rintro ⟨u, h, k⟩; exact ⟨_, _, _, _, ⟨_, _, h⟩, k⟩
theorem sig_bndU {m : ℕ} {a b c : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => BndU (a v) (b v) (c v) := by
  refine Sig0.app3 (P := BndU) ?_ ha hb hc
  unfold BndU BndC ex bk Clr.hb fb mkD; bdd [Cert.sig, Fn0.fst, Fn0.snd, Fn0.tri]

/-- **Along ω one function of the model gives a minimal copy of every D that has a copy.** -/
theorem min_fun : ∃ F, ∃ f : IsFun (𝔐 := 𝔐) F, ∀ D, 0 < fst D → (∃ c, CopD Set.univ (NLt 𝔐) D c) → MinD Set.univ (NLt 𝔐) D (f.val D) := by
  have l := nlt_lin (𝔐 := 𝔐)
  obtain ⟨G, g, hg⟩ := pick_fun 𝔐
  have lea (E : 𝔐.N) (A : AxD E) (_ : ∃ c, CopD Set.univ (NLt 𝔐) E c) : ∃ d, LeaD Set.univ (NLt 𝔐) E d := by obtain ⟨c, h⟩ := can_ex A; exact ⟨c, can_least A h⟩
  have hO := More.occ_set l
  have all {E : 𝔐.N} (A : AxD E) : E ∈ {E : 𝔐.N | AxD E ∧ ∃ c, CopD Set.univ (NLt 𝔐) E c} := by obtain ⟨c, h⟩ := can_ex A; exact ⟨A, c, h.1⟩
  -- u is a certificate for the bound b, and B bounds the values of g below b
  let S (D y b B u : 𝔐.N) : Prop := BndU (fst D) b u ∧ (∀ z, z < b → ∃ d, d < B ∧ g.val z = d) ∧
    ((∃ m, m < b ∧ (g.val m = y ∧ GdB g B D m ∧ ∀ z, z < b → GdB g B D z → BlB g B (fst D) z m → BlB g B (fst D) m z)) ∨ (y = 0 ∧ ∀ m, m < b → ¬ GdB g B D m))
  obtain ⟨F, f, hf⟩ := uniformize (𝔐 := 𝔐) (R := fun D y => ∃ x, S D y (fst x) (fst (snd x)) (snd (snd x)))
    (Sig1.mk (R := fun v x => S (v 0) (v 1) (fst x) (fst (snd x)) (snd (snd x))) (by bdd [sig_bndU, sig_gd g, sig_bl g, g.graph, Fn0.fst, Fn0.snd])) fun D => by
      obtain ⟨b, hb⟩ := bnd_ex (fst D)
      obtain ⟨u, hu⟩ := (bndU_iff _ _).mp hb
      obtain ⟨B, hB⟩ := val_bd g b
      have fin {y} (h : S D y b B u) : ∃ x, S D y (fst x) (fst (snd x)) (snd (snd x)) := ⟨pair b (pair B u), by simp only [fst_pair, snd_pair]; exact h⟩
      by_cases c : ∃ m, m < b ∧ GdB g B D m
      · obtain ⟨m, m1, m2⟩ := c
        have m2 := (gd_iff g (hB m m1)).mp m2
        obtain ⟨z, ⟨⟨z1, z2, -⟩, z3⟩, -⟩ := bst_ex g hO m1 m2 (all m2.1)
        exact ⟨g.val z, fin ⟨hu, fun z hz => ⟨_, hB z hz, rfl⟩, .inl ⟨z, z1, rfl, (gd_iff g (hB z z1)).mpr z2, fun z' h h' k => (bl_iff g (hB z z1) (hB z' h)).mpr (z3 z' h ((gd_iff g (hB z' h)).mp h') (all h'.1) ((bl_iff g (hB z' h) (hB z z1)).mp k))⟩⟩⟩
      · exact ⟨0, fin ⟨hu, fun z hz => ⟨_, hB z hz, rfl⟩, .inr ⟨rfl, fun m m1 m2 => c ⟨m, m1, m2⟩⟩⟩⟩
  refine ⟨F, f, fun D n0 ⟨c, hc⟩ => ?_⟩
  obtain ⟨x, h1, h2, h3⟩ := hf D
  generalize fst x = b at h1 h2 h3
  generalize fst (snd x) = B at h2 h3
  have hB (z) (hz : z < b) : g.val z < B := by obtain ⟨d, h, e⟩ := h2 z hz; exact e ▸ h
  have Bn := (bndU_iff _ _).mpr ⟨_, h1⟩
  rcases h3 with ⟨m, m1, m2, m3, m4⟩ | ⟨-, no⟩
  · have m3 := (gd_iff g (hB m m1)).mp m3
    obtain ⟨E, s, rfl⟩ : ∃ E s, m = pair E s := ⟨_, _, m3.2.1.1⟩
    have A := m3.1; have sl := m3.2.1.2.2.1
    rw [fst_pair] at A; rw [snd_pair] at sl
    obtain ⟨e, -, e1, e2⟩ := hg E s A
    rw [← m2]
    exact bst_min hg l lea n0 Bn ⟨⟨m1, m3, all m3.1⟩, fun z' h h' _ k => (bl_iff g (hB _ m1) (hB z' h)).mp (m4 z' h ((gd_iff g (hB z' h)).mpr h') ((bl_iff g (hB z' h) (hB _ m1)).mpr k))⟩ e1 (sl ▸ e2)
  · obtain ⟨E, s, bd, A, s1, s2, s3, y, d, k1, k2, k3, -⟩ := low_ex l n0 Bn hc
    obtain ⟨e, -, e1, e2⟩ := hg E s A
    exact absurd ((gd_iff g (hB _ bd)).mpr ⟨by rwa [fst_pair], by rw [fst_pair, snd_pair]; exact ⟨rfl, s1, s2, s3⟩, pick_copy l l k1 e1.1 s3 k2 (s2 ▸ e2) k3⟩) (no _ bd)

end LogicUnity.CrossRepo.WeakBase.Clr

#print axioms LogicUnity.CrossRepo.WeakBase.Clr.min_ex
#print axioms LogicUnity.CrossRepo.WeakBase.Clr.min_fun

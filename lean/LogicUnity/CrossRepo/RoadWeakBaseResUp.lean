import LogicUnity.CrossRepo.RoadWeakBaseResTyp

/-!
# WEAK BASE: the restriction theorem without named maps from WO(ω^ω), in every model of RCA₀

A property of m points that depends only on a closed set around them and their places in it is given by a set Θ of types (`typ_inv`): Φ(s) says that the type of s is in Θ, in all worlds at once.

* **`ResB 𝔐 m`, the restriction theorem for m points**: for each set Θ of the model there is a finite list T of types in Θ, one list for all worlds, such that in ω^X, for each well-order X of the model:
  the minimal tuples of the property are exactly the least tuples of the types in T, and each tuple of the property is above the least tuple of a type in T.
* `lea_img`: over a well-order X the least tuple of a type with r exponents is the canonical tuple with the first r elements of X as exponents.
* **`res_of_good`**: `ResB 𝔐 m` follows from good pairs for sequences of m-tuples of names below ω^ω, for each m of the model.
* **`res_up`**: WO(ω^ω) gives `ResB 𝔐 m` for each standard m.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Res
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The statement -/

/-- ρ ≤ s at each of the m places. -/
def Abv (L : Set 𝔐.N) (m ρ s : 𝔐.N) : Prop := ∀ i, i < m → ¬ LexS L (ent s i) (ent ρ i)
/-- The tuple s has the property given by the set Θ of types. -/
def TypIn (D L Θ : Set 𝔐.N) (s : 𝔐.N) : Prop := ∃ t, t ∈ Θ ∧ Typ D L s t
/-- ρ is a minimal tuple of the property. -/
def MinP (D L : Set 𝔐.N) (m : 𝔐.N) (Θ : Set 𝔐.N) (ρ : 𝔐.N) : Prop := (Pts D L m ρ ∧ TypIn D L Θ ρ) ∧ ∀ s, Pts D L m s → TypIn D L Θ s → Abv L m s ρ → s = ρ
/-- ρ is the least tuple of the type t. -/
def Lea (D L : Set 𝔐.N) (m t ρ : 𝔐.N) : Prop := (Pts D L m ρ ∧ Typ D L ρ t) ∧ ∀ s, Pts D L m s → Typ D L s t → Abv L m ρ s
variable (𝔐) in
/-- **The restriction theorem for m points, without named maps, in the model.** -/
def ResB (m : 𝔐.N) : Prop := ∀ Θ : Set 𝔐.N, Θ ∈ 𝔐.sets → ∃ T : 𝔐.N, (∀ a, a < len T → ent T a ∈ Θ) ∧ ∀ D L : Set 𝔐.N, WO D L →
  (∀ ρ, MinP D L m Θ ρ ↔ ∃ a, a < len T ∧ Lea D L m (ent T a) ρ) ∧ ∀ s, Pts D L m s → TypIn D L Θ s → ∃ a, a < len T ∧ ∃ ρ, Lea D L m (ent T a) ρ ∧ Abv L m ρ s
variable (𝔐) in
/-- Each sequence of the model of m-tuples of names below ω^ω has a good pair. -/
def GoodP (m : 𝔐.N) : Prop := ∀ κ : 𝔐.N → 𝔐.N, Fn (fun w : Fin 1 → 𝔐.N => κ (w 0)) → (∀ n, Pts Set.univ (NLt 𝔐) m (κ n)) → ∃ i j, i < j ∧ Abv (NLt 𝔐) m (κ i) (κ j)

/-- The hypothesis of the theorem on paper: Φ depends only on the datum of a closed tuple around the points and on their places in it. -/
def Inv (m : 𝔐.N) (Φ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop) : Prop := ∀ (D L D' L' : Set 𝔐.N) (P y y' s s' σ : 𝔐.N), Lin D L → Lin D' L' → ClosedB D L 0 y → ClosedB D' L' 0 y' → DatB D L 0 P y → DatB D' L' 0 P y' →
  Pts D L m s → Pts D' L' m s' → Plc y s σ → Plc y' s' σ → Φ D L s → Φ D' L' s'
/-- The types of the tuples with the property Φ. -/
def TypOf (m : 𝔐.N) (Φ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop) : Set 𝔐.N := {t | ∃ D L s, Lin D L ∧ Pts D L m s ∧ Typ D L s t ∧ Φ D L s}
/-- **Such a property is given by the class of its types**: the theorem in the model speaks of those Φ for which this class is a set of the model. -/
theorem prop_iff {m : 𝔐.N} {Φ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop} (inv : Inv m Φ) {D L : Set 𝔐.N} (l : Lin D L) {s : 𝔐.N} (hs : Pts D L m s) : Φ D L s ↔ TypIn D L (TypOf m Φ) s := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := typ_ex l hs
    exact ⟨t, ⟨D, L, s, l, hs, ht, h⟩, ht⟩
  · rintro ⟨t, ⟨D', L', s', l', hs', ⟨y', k1, -, k2, k3⟩, h⟩, y, h1, -, h2, h3⟩
    exact inv _ _ _ _ _ _ _ _ _ _ l' l k1.1.1 h1.1.1 k2 h2 hs' hs k3 h3 h
/-- Conversely each set of types is such a property. -/
theorem typIn_inv (m : 𝔐.N) (Θ : Set 𝔐.N) : Inv m fun D L s => TypIn D L Θ s := fun _ _ _ _ _ _ _ _ _ _ l l' h1 h2 h3 h4 h5 h6 h7 h8 ⟨t, ht, k⟩ => ⟨t, ht, typ_inv l l' h1 h2 h3 h4 h5 h6 h7 h8 k⟩

/-! ### The order of tuples -/

section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l
theorem abv_sig2 (m : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Abv L m (v 0) (v 1) := by
  have hL := l.graph
  unfold Abv; bdd [Fn0.lexS hL, Fn0.ent]
theorem abv_refl {m s : 𝔐.N} (h : Pts D L m s) : Abv L m s s := fun i hi q => (pw_lin l).irr _ (h.2.2 i hi) (lexL.mpr q)
theorem abv_tr {m a b c : 𝔐.N} (ha : Pts D L m a) (hb : Pts D L m b) (hc : Pts D L m c) (h : Abv L m a b) (k : Abv L m b c) : Abv L m a c := fun i hi =>
  lexL.not.mp (nl_tr (pw_lin l) (ha.2.2 i hi) (hb.2.2 i hi) (hc.2.2 i hi) (lexL.not.mpr (k i hi)) (lexL.not.mpr (h i hi)))
theorem abv_anti {m a b : 𝔐.N} (ha : Pts D L m a) (hb : Pts D L m b) (h : Abv L m a b) (k : Abv L m b a) : a = b := by
  refine seq_ext ha.1 hb.1 (ha.2.1.trans hb.2.1.symm) fun i hi => ?_
  have hi := ha.2.1 ▸ hi
  rcases (pw_lin l).tot _ _ (ha.2.2 i hi) (hb.2.2 i hi) with q | q | q
  exacts [absurd (lexL.mp q) (k i hi), q, absurd (lexL.mp q) (h i hi)]
theorem lea_uniq {m t a b : 𝔐.N} (h : Lea D L m t a) (k : Lea D L m t b) : a = b := abv_anti l h.1.1 k.1.1 (h.2 b k.1.1 k.1.2) (k.2 a h.1.1 h.1.2)

/-- Beginnings of tuples. -/
theorem tup_pre {e r : 𝔐.N} (h : Tup D L (len e) e) (hr : r ≤ len e) : ∃ e', Tup D L r e' ∧ ∀ i, i < r → ent e' i = ent e i := by
  obtain ⟨e', h1, h2, h3⟩ := seq_fn (g := fun i => ent e i) (.ent (.const _) (.var 0)) r
  exact ⟨e', ⟨h1, h2, fun i hi => by rw [h3 i hi]; exact h.dom i (hi.trans_le hr), fun i hi j hj => by rw [h3 i hi, h3 j (hj.trans hi)]; exact h.inc i (hi.trans_le hr) j hj⟩, h3⟩

/-- **Least tuples of two lengths agree.** -/
theorem least_agree {r r' u u' : 𝔐.N} (h : LeastTup D L r u) (h' : LeastTup D L r' u') (le : r ≤ r') : ∀ i, i < r → ent u i = ent u' i := by
  intro i hi
  have hi' := hi.trans_le le
  obtain ⟨v, v1, v2⟩ := tup_pre l (e := u') (h'.1.len.symm ▸ h'.1) (h'.1.len.symm ▸ le)
  have a : ¬ Less L (ent u' i) (ent u i) := v2 i hi ▸ h.2 v v1 i hi
  rcases l.tot _ _ (h.1.dom i hi) (h'.1.dom i hi') with q | q | q
  · -- the first i + 1 elements of u, then those of u'
    obtain ⟨f, f1, f2, f3⟩ := exists_seq (R := fun j z => (j ≤ i ∧ z = ent u j) ∨ (i < j ∧ z = ent u' j)) (by bdd [Fn0.ent]) r' fun j _ => by
      rcases le_or_gt j i with c | c
      exacts [⟨_, .inl ⟨c, rfl⟩⟩, ⟨_, .inr ⟨c, rfl⟩⟩]
    have g1 {j : 𝔐.N} (hj : j ≤ i) : ent f j = ent u j := by
      rcases f3 j (hj.trans_lt hi') with ⟨-, e⟩ | ⟨c, -⟩
      exacts [e, absurd c (not_lt.mpr hj)]
    have g2 {j : 𝔐.N} (hj : i < j) (hj' : j < r') : ent f j = ent u' j := by
      rcases f3 j hj' with ⟨c, -⟩ | ⟨-, e⟩
      exacts [absurd hj (not_lt.mpr c), e]
    have T : Tup D L r' f := by
      refine ⟨f1, f2, fun j hj => ?_, fun j hj k hk => ?_⟩
      · rcases le_or_gt j i with c | c
        · rw [g1 c]; exact h.1.dom j (c.trans_lt hi)
        · rw [g2 c hj]; exact h'.1.dom j hj
      · rcases le_or_gt j i with c | c
        · rw [g1 c, g1 (hk.le.trans c)]; exact h.1.inc j (c.trans_lt hi) k hk
        · rw [g2 c hj]
          rcases le_or_gt k i with d | d
          · rw [g1 d]
            have x : Less L (ent u i) (ent u' j) := l.tr _ _ _ (h.1.dom i hi) (h'.1.dom i hi') (h'.1.dom j hj) q (h'.1.inc j hj i c)
            rcases d.eq_or_lt with rfl | d
            · exact x
            · exact l.tr _ _ _ (h.1.dom k (d.trans hi)) (h.1.dom i hi) (h'.1.dom j hj) (h.1.inc i hi k d) x
          · rw [g2 d (hk.trans hj)]; exact h'.1.inc j hj k hk
    exact absurd (g1 le_rfl ▸ q) (h'.2 f T i hi')
  · exact q
  · exact absurd q a
end

/-! ### Canonical tuples over a well-order -/

theorem Can.lt {m r r' κ : 𝔐.N} (h : Can m r κ) (h' : Can m r' κ) : r ≤ r' := not_lt.mp fun q => by
  obtain ⟨i, hi, j, hj, e⟩ := h.2.2 r' q
  exact RCA0.irrefl _ (e ▸ h'.2.1 i hi j hj)
theorem Can.bd {m r κ : 𝔐.N} (h : Can m r κ) : r < κ + 1 + 1 := by
  by_contra c
  obtain ⟨i, -, j, -, e⟩ := h.2.2 (κ + 1) ((lt_succ_self _).trans_le (not_lt.mp c))
  have : κ + 1 ≤ κ := e ▸ (ent_le _ _).trans (ent_le _ _)
  exact RCA0.irrefl _ ((lt_succ_self κ).trans_le this)

/-- A smaller canonical tuple has no more exponents. -/
theorem can_le {m r n c κ : 𝔐.N} (h : Can m r c) (b : ∀ i, i < m → ∀ j, j < len (ent κ i) → ent (ent κ i) j < n) (a : Abv (NLt 𝔐) m c κ) : r ≤ n := by
  by_contra q
  obtain ⟨i, hi, j, hj, e⟩ := h.2.2 n (not_le.mp q)
  have c0 : 0 < len (ent c i) := zero_le.trans_lt hj
  have n0 : n ≤ ent (ent c i) 0 := by
    rcases zero_or_succ j with rfl | ⟨j, rfl⟩
    · exact e.ge
    · exact e ▸ not_lt.mp fun k => (h.1.2.2 i hi).2.2 _ hj 0 (pos_iff_ne_zero.mpr (succ_ne_zero _)) (nlt.mpr k)
  refine a i hi ⟨0, c0, zero_le, fun x hx => absurd hx (not_lt_zero x), ?_⟩
  rcases zero_or_succ (len (ent κ i)) with z | ⟨k, z⟩
  · exact .inl z.symm
  · have p : 0 < len (ent κ i) := z ▸ pos_iff_ne_zero.mpr (succ_ne_zero _)
    exact .inr ⟨p, nlt.mpr ((b i hi 0 p).trans_le n0)⟩

section
variable {D L : Set 𝔐.N}
theorem LeastTup.self {r u : 𝔐.N} (h : LeastTup D L r u) : Tup D L (len u) u := h.1.len.symm ▸ h.1

/-- **The least tuple of a type**: the canonical tuple with the first elements of the well-order as exponents. -/
theorem lea_img (l : Lin D L) {m r c t u ρ : 𝔐.N} (h : Can m r c) (k : Typ Set.univ (NLt 𝔐) c t) (hu : LeastTup D L r u) (hρ : Pts D L m ρ) (i : Img m u c ρ) : Lea D L m t ρ := by
  refine ⟨⟨hρ, (can_typ l hρ (LeastTup.self hu) h.1 i).mpr k⟩, fun s hs ts j hj => ?_⟩
  obtain ⟨e, κ, e1, e2, e3⟩ := can_ex l hs
  obtain rfl := can_uniq e2 h ((can_typ l hs e1 e2.1 e3).mp ts) k
  have er : len e = r := le_antisymm (e2.lt h) (h.lt e2)
  refine lexL.not.mp (seq_le (fun x a b ha hb => ?_) (i j hj) (e3 j hj))
  rw [← ha.2, ← hb.2]
  exact hu.2 e (er ▸ e1) x (hu.1.len ▸ ha.1)

/-- **A canonical tuple below the canonical tuple of s gives a tuple below s.** -/
theorem low_ex (w : WO D L) {m r c e κ s : 𝔐.N} (h : Can m r c) (e1 : Tup D L (len e) e) (e2 : Can m (len e) κ) (hs : Pts D L m s) (e3 : Img m e κ s) (a : Abv (NLt 𝔐) m c κ) :
    ∃ u ρ, LeastTup D L r u ∧ Pts D L m ρ ∧ Img m u c ρ ∧ Abv L m ρ s := by
  have l := w.toLin
  have rl : r ≤ len e := can_le h e2.2.1 a
  obtain ⟨e', t1, t2⟩ := tup_pre l e1 rl
  obtain ⟨u, hu⟩ := first_tuple w t1
  obtain ⟨ρ, r1, r2⟩ := pts_img l (LeastTup.self hu) h.1 fun i hi j hj => hu.1.len.symm ▸ h.2.1 i hi j hj
  obtain ⟨σ, s1, s2⟩ := pts_img l e1 h.1 fun i hi j hj => (h.2.1 i hi j hj).trans_le rl
  refine ⟨u, ρ, hu, r1, r2, abv_tr l r1 s1 hs (fun j hj => lexL.not.mp (seq_le (fun x a b ha hb => ?_) (r2 j hj) (s2 j hj))) fun j hj q => a j hj ?_⟩
  · rw [← ha.2, ← hb.2, ← t2 x (hu.1.len ▸ ha.1)]
    exact hu.2 e' t1 x (hu.1.len ▸ ha.1)
  · exact lexL.mp (((at_PI l e1).seq _ _ _ _ (e3 j hj) (s2 j hj)).1.mpr (lexL.mpr q))
end

/-! ### The type as a function of the model -/

theorem fn_ch {R : 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (h : ∀ x, ∃ y, R x y) : ∃ g : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => g (v 0)) ∧ ∀ x, R x (g x) := by
  obtain ⟨g, hg, -, hs⟩ := rec_fn (R := fun n _ y' => R n y') (by bdd [hR.app2]) (P := fun y => y = y) (by bdd) (a := 0) rfl fun n _ _ => by obtain ⟨y, hy⟩ := h n; exact ⟨y, rfl, hy⟩
  exact ⟨fun x => g (x + 1), by rdd [hg.app1], fun x => (hs x).2⟩

/-- Canonical, for some number of exponents. -/
def Cn (m κ : 𝔐.N) : Prop := ∃ r, r < κ + 1 + 1 ∧ Can m r κ
theorem Can.cn {m r κ : 𝔐.N} (h : Can m r κ) : Cn m κ := ⟨r, h.bd, h⟩
theorem cn_sig (m : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cn m (v 0) := by
  have hD := (pw_lin (nlt_lin (𝔐 := 𝔐))).dom
  unfold Cn Can Pts; bdd [Fn0.memF hD, Fn0.isSeq, Fn0.len, Fn0.ent]

/-- **The type of a canonical tuple, as a function of the model.** -/
theorem tau_ex (m : 𝔐.N) : ∃ τ : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => τ (v 0)) ∧ ∀ κ, Cn m κ → Typ Set.univ (NLt 𝔐) κ (τ κ) := by
  have l := nlt_lin (𝔐 := 𝔐)
  obtain ⟨T, hT, e⟩ := dat_sig l (B := (0 : 𝔐.N)) pw_nil
  have key : ∀ κ, ∃ x, Cn m κ → (ClsF Set.univ (NLt 𝔐) 0 (snd x) ∧ Has (snd x) κ ∧ Own κ (snd x)) ∧ (fst x = pair (fst (fst x)) (snd (fst x)) ∧ T (fst (fst x)) (snd x) ∧ Plc (snd x) κ (snd (fst x))) := by
    intro κ
    by_cases h : Cn m κ
    · obtain ⟨r, -, h⟩ := id h
      obtain ⟨t, y, h1, h2, h3, h4⟩ := typ_ex l h.1
      obtain ⟨k1, k2, k3⟩ := (hull_iff l h.1).mp h1
      exact ⟨pair t y, fun _ => by rw [fst_pair, snd_pair]; exact ⟨⟨(closed_iff l pw_nil).mp k1, k2, k3⟩, h2, (e y k1.tup.dom _).mp h3, h4⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  obtain ⟨g, hg, hs⟩ := fn_ch (by unfold Has Own Beg Plc; bdd [(cn_sig m).app1, clsF_sig l 0, hT.app2, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) key
  refine ⟨fun κ => fst (g κ), by rdd [hg.app1], fun κ h => ?_⟩
  obtain ⟨⟨k1, k2, k3⟩, h2, h3, h4⟩ := hs κ h
  obtain ⟨r, -, h⟩ := h
  have k1 := (closed_iff l pw_nil).mpr k1
  exact ⟨snd (g κ), (hull_iff l h.1).mpr ⟨k1, k2, k3⟩, h2, (e _ k1.tup.dom _).mpr h3, h4⟩

/-! ### Finitely many minimal canonical tuples -/

section
variable {m : 𝔐.N} {C : 𝔐.N → Prop} (hC : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0)) (sub : ∀ κ, C κ → Pts Set.univ (NLt 𝔐) m κ)
include hC sub

theorem basis (G : GoodP 𝔐 m) : ∃ b, ∀ κ, C κ → ∃ κ', κ' ≤ b ∧ C κ' ∧ Abv (NLt 𝔐) m κ' κ := by
  by_contra c
  have c (b : 𝔐.N) : ∃ κ, C κ ∧ ∀ κ', κ' < b + 1 → C κ' → ¬ Abv (NLt 𝔐) m κ' κ := by
    by_contra d
    refine c ⟨b, fun κ h => ?_⟩
    by_contra e
    exact d ⟨κ, h, fun κ' h1 h2 h3 => e ⟨κ', (lt_succ_le _ _).mp h1, h2, h3⟩⟩
  obtain ⟨a, ha, -⟩ := c 0
  have ab := abv_sig2 (nlt_lin (𝔐 := 𝔐)) m
  obtain ⟨g, hg, -, gs⟩ := rec_fn (R := fun _ b κ => ∀ κ', κ' < b + 1 → C κ' → ¬ Abv (NLt 𝔐) m κ' κ) (by bdd [hC.app1, ab.app2]) hC ha fun _ b _ => c b
  have up (n : 𝔐.N) : g n < g (n + 1) := by
    by_contra q
    exact (gs n).2 _ ((lt_succ_le _ _).mpr (not_lt.mp q)) (gs (n + 1)).1 (abv_refl nlt_lin (sub _ (gs (n + 1)).1))
  have mo := mono hg up
  obtain ⟨i, j, ij, h⟩ := G g hg fun n => sub _ (gs n).1
  obtain ⟨j, rfl⟩ := (zero_or_succ j).resolve_left fun e => not_lt_zero i (e ▸ ij)
  refine (gs j).2 _ ((lt_succ_le _ _).mpr ?_) (gs i).1 h
  rcases (lt_succ _ _).mp ij with q | rfl
  exacts [(mo j i q).le, le_rfl]

/-- κ is minimal in C. -/
def MinC (m : 𝔐.N) (C : 𝔐.N → Prop) (κ : 𝔐.N) : Prop := C κ ∧ ∀ κ', C κ' → Abv (NLt 𝔐) m κ' κ → κ' = κ

theorem min_below {b : 𝔐.N} (hb : ∀ κ, C κ → ∃ κ', κ' ≤ b ∧ C κ' ∧ Abv (NLt 𝔐) m κ' κ) {κ : 𝔐.N} (h : C κ) : ∃ c, MinC m C c ∧ Abv (NLt 𝔐) m c κ := by
  have l := nlt_lin (𝔐 := 𝔐)
  by_contra no
  have ab := abv_sig2 l m
  obtain ⟨a, a1, a2, a3⟩ := hb κ h
  obtain ⟨g, hg, -, gs⟩ := rec_fn (R := fun _ y y' => Abv (NLt 𝔐) m y' y ∧ ¬ y' = y) (by bdd [ab.app2]) (P := fun y => y ≤ b ∧ C y ∧ Abv (NLt 𝔐) m y κ) (by bdd [hC.app1, ab.app2]) ⟨a1, a2, a3⟩ fun _ y ⟨_, y2, y3⟩ => by
    have : ∃ z, C z ∧ Abv (NLt 𝔐) m z y ∧ ¬ z = y := by
      by_contra q
      exact no ⟨y, ⟨y2, fun z h1 h2 => by by_contra h3; exact q ⟨z, h1, h2, h3⟩⟩, y3⟩
    obtain ⟨z, z1, z2, z3⟩ := this
    obtain ⟨x, x1, x2, x3⟩ := hb z z1
    have xy := abv_tr l (sub _ x2) (sub _ z1) (sub _ y2) x3 z2
    exact ⟨x, ⟨x1, x2, abv_tr l (sub _ x2) (sub _ y2) (sub _ h) xy y3⟩, xy, fun e => z3 (abv_anti l (sub _ z1) (sub _ y2) z2 (e ▸ x3))⟩
  have S (n : 𝔐.N) := sub _ (gs n).1.2.1
  have key : ∀ j i, i < j → Abv (NLt 𝔐) m (g j) (g i) ∧ ¬ g j = g i := by
    refine indF (P := fun j => ∀ i, i < j → Abv (NLt 𝔐) m (g j) (g i) ∧ ¬ g j = g i) (by rdd [ab.ap2, hg.app1]) (fun i hi => absurd hi (not_lt_zero i)) fun j ih i hi => ?_
    rcases (lt_succ _ _).mp hi with q | rfl
    · obtain ⟨p1, p2⟩ := ih i q
      exact ⟨abv_tr l (S _) (S _) (S _) (gs j).2.1 p1, fun e => p2 (abv_anti l (S _) (S _) p1 (e ▸ (gs j).2.1))⟩
    · exact (gs i).2
  obtain ⟨-, -, s3⟩ := mkS_spec hg (b + 1 + 1)
  have := inj_le (r := mkS (b + 1 + 1) g) (a := b + 1 + 1) (b := b + 1) (fun i hi => by rw [s3 i hi]; exact (lt_succ_le _ _).mpr (gs i).1.1) fun i hi j hj e => by
    rw [s3 i hi, s3 j hj] at e
    rcases lt_trichotomy i j with q | q | q
    exacts [absurd e.symm (key j i q).2, q, absurd e (key i j q).2]
  exact RCA0.irrefl _ ((lt_succ_self _).trans_le this)

theorem min_sig {b : 𝔐.N} (hb : ∀ κ, C κ → ∃ κ', κ' ≤ b ∧ C κ' ∧ Abv (NLt 𝔐) m κ' κ) : (∀ κ, MinC m C κ → κ < b + 1) ∧ Sig0 𝔐 fun v : Fin 1 → 𝔐.N => MinC m C (v 0) := by
  have l := nlt_lin (𝔐 := 𝔐)
  have ab := abv_sig2 l m
  refine ⟨fun κ h => ?_, ?_⟩
  · obtain ⟨κ', h1, h2, h3⟩ := hb κ h.1
    exact (lt_succ_le _ _).mpr (h.2 κ' h2 h3 ▸ h1)
  · refine (show Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0) ∧ ∀ κ', κ' < b + 1 → C κ' → Abv (NLt 𝔐) m κ' (v 0) → κ' = v 0 by bdd [hC.app1, ab.app2]).of_iff fun v => ?_
    refine and_congr_right fun c0 => ⟨fun h κ' _ => h κ', fun h κ' h1 h2 => ?_⟩
    obtain ⟨x, x1, x2, x3⟩ := hb κ' h1
    have e := h x ((lt_succ_le _ _).mpr x1) x2 (abv_tr l (sub _ x2) (sub _ h1) (sub _ c0) x3 h2)
    exact abv_anti l (sub _ h1) (sub _ c0) h2 (e ▸ x3)
end

/-! ### The restriction theorem -/

/-- **Good pairs give the restriction theorem**, for each m of the model. -/
theorem res_of_good {m : 𝔐.N} (G : GoodP 𝔐 m) : ResB 𝔐 m := by
  intro Θ hΘ
  have ln := nlt_lin (𝔐 := 𝔐)
  obtain ⟨τ, hτ, τs⟩ := tau_ex m
  let C (κ : 𝔐.N) : Prop := Cn m κ ∧ τ κ ∈ Θ
  have hC : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0) := by
    have h1 := cn_sig m
    have h2 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ Θ := Fn0.memF hΘ (.var 0)
    simp only [C]; rdd [h1.app1, h2.ap1, hτ.app1]
  have sub (κ : 𝔐.N) (h : C κ) : Pts Set.univ (NLt 𝔐) m κ := by obtain ⟨⟨r, -, h⟩, -⟩ := h; exact h.1
  obtain ⟨b, hb⟩ := basis hC sub G
  obtain ⟨bd, hM⟩ := min_sig hC sub hb
  obtain ⟨N, -, hN⟩ := sort_ex ln hM (fun _ _ => Set.mem_univ _) (b + 1)
  have hf : Fn fun v : Fin 1 → 𝔐.N => τ (ent N (v 0)) := by rdd [hτ.app1]
  obtain ⟨-, T1, T2⟩ := mkS_spec (g := fun a => τ (ent N a)) hf (len N)
  generalize mkS (len N) (fun a => τ (ent N a)) = T at T1 T2
  have ofT {a : 𝔐.N} (ha : a < len T) : ∃ c, MinC m C c ∧ ent T a = τ c := ⟨_, ((hN _).mp ⟨a, T1 ▸ ha, rfl⟩).2, T2 a (T1 ▸ ha)⟩
  have toT {c : 𝔐.N} (h : MinC m C c) : ∃ a, a < len T ∧ ent T a = τ c := by
    obtain ⟨a, ha, e⟩ := (hN c).mpr ⟨bd c h, h⟩
    exact ⟨a, T1 ▸ ha, by rw [T2 a ha, e]⟩
  have inT {a : 𝔐.N} (ha : a < len T) : ent T a ∈ Θ := by obtain ⟨c, h, e⟩ := ofT ha; rw [e]; exact h.1.2
  refine ⟨T, fun a ha => inT ha, fun D L w => ?_⟩
  have l := w.toLin
  -- a minimal canonical tuple and a tuple below s
  have low {s : 𝔐.N} (hs : Pts D L m s) (ts : TypIn D L Θ s) : ∃ c r u ρ, MinC m C c ∧ Can m r c ∧ LeastTup D L r u ∧ Pts D L m ρ ∧ Img m u c ρ ∧ Abv L m ρ s := by
    obtain ⟨t, t1, t2⟩ := ts
    obtain ⟨e, κ, e1, e2, e3⟩ := can_ex l hs
    have hκ : C κ := ⟨e2.cn, typ_uniq ln ((can_typ l hs e1 e2.1 e3).mp t2) (τs κ e2.cn) ▸ t1⟩
    obtain ⟨c, c1, c2⟩ := min_below hC sub hb hκ
    obtain ⟨r, -, hr⟩ := c1.1.1
    obtain ⟨u, ρ, h1, h2, h3, h4⟩ := low_ex w hr e1 e2 hs e3 c2
    exact ⟨c, r, u, ρ, c1, hr, h1, h2, h3, h4⟩
  have P3 (s : 𝔐.N) (hs : Pts D L m s) (ts : TypIn D L Θ s) : ∃ a, a < len T ∧ ∃ ρ, Lea D L m (ent T a) ρ ∧ Abv L m ρ s := by
    obtain ⟨c, r, u, ρ, h1, h2, h3, h4, h5, h6⟩ := low hs ts
    obtain ⟨a, ha, e⟩ := toT h1
    exact ⟨a, ha, ρ, e ▸ lea_img l h2 (τs c h2.cn) h3 h4 h5, h6⟩
  refine ⟨fun ρ => ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ?_⟩, P3⟩
  · obtain ⟨a, ha, ρ', h1, h2⟩ := P3 ρ h.1.1 h.1.2
    exact ⟨a, ha, h.2 ρ' h1.1.1 ⟨_, inT ha, h1.1.2⟩ h2 ▸ h1⟩
  · refine ⟨⟨h.1.1, _, inT ha, h.1.2⟩, fun s hs ts le => ?_⟩
    obtain ⟨c, c1, c2⟩ := ofT ha
    obtain ⟨r, -, hr⟩ := id c1.1.1
    -- ρ is the image of c under the least tuple
    obtain ⟨e, κ, e1, e2, e3⟩ := can_ex l h.1.1
    obtain rfl := can_uniq e2 hr ((can_typ l h.1.1 e1 e2.1 e3).mp (c2 ▸ h.1.2)) (τs c hr.cn)
    obtain ⟨u, hu⟩ := first_tuple w e1
    obtain ⟨ρ0, r1, r2⟩ := pts_img l (LeastTup.self hu) e2.1 fun i hi j hj => hu.1.len.symm ▸ e2.2.1 i hi j hj
    obtain rfl := lea_uniq l h (c2 ▸ lea_img l e2 (τs _ hr.cn) hu r1 r2)
    obtain ⟨c', r', u', ρ', k1, k2, k3, k4, k5, k6⟩ := low hs ts
    have le' := abv_tr l k4 hs h.1.1 k6 le
    -- one list for both
    have both : ∃ v, Tup D L (len v) v ∧ Img m v κ ρ ∧ Img m v c' ρ' := by
      have ext {a b r r' x y : 𝔐.N} (ha : LeastTup D L r a) (hb : LeastTup D L r' b) (q : r ≤ r') (h : Img m a x y) : Img m b x y := fun i hi => by
        obtain ⟨p1, p2, p3, p4⟩ := h i hi
        refine ⟨p1, p2, p3, fun j hj => ?_⟩
        obtain ⟨q1, q2⟩ := p4 j hj
        have q1 := ha.1.len ▸ q1
        exact ⟨hb.1.len.symm ▸ q1.trans_le q, (least_agree l ha hb q _ q1).symm.trans q2⟩
      rcases le_total (len e) r' with q | q
      · exact ⟨u', LeastTup.self k3, ext hu k3 q r2, k5⟩
      · exact ⟨u, LeastTup.self hu, r2, ext k3 hu q k5⟩
    obtain ⟨v, v1, v2, v3⟩ := both
    have Q := at_PI l v1
    obtain rfl := c1.2 c' k1.1 fun i hi q => le' i hi (lexL.mp ((Q.seq _ _ _ _ (v2 i hi) (v3 i hi)).1.mp (lexL.mpr q)))
    obtain rfl : ρ' = ρ := seq_ext k4.1 h.1.1.1 (k4.2.1.trans h.1.1.2.1.symm) fun i hi => Q.eq (v3 i (k4.2.1 ▸ hi)) (v2 i (k4.2.1 ▸ hi)) rfl
    exact abv_anti l hs k4 le k6

/-- **WO(ω^ω) gives the restriction theorem for each standard number of points.** -/
theorem res_up (W : WOo 𝔐) (m : ℕ) : ResB 𝔐 (m : 𝔐.N) := by
  refine res_of_good fun κ hκ h => ?_
  obtain ⟨i, j, ij, a, -⟩ := prod W m 0 (v := fun _ => 0) hκ (.const 0) fun n c hc => (h n).2.2 c hc
  exact ⟨i, j, ij, a⟩

end LogicUnity.CrossRepo.WeakBase.Res

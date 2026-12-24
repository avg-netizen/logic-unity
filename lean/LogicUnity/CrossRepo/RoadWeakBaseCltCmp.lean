import LogicUnity.CrossRepo.RoadWeakBaseCltRec

/-!
# WEAK BASE: one comparison for all orders, in every model of RCA₀

* `Can D c`: c is a copy of D along ω whose seeds are 0, 1, …, without a gap, and whose marks leave out at most one number at a time. This is a bounded condition. Every D with the list has exactly one such copy (`can_ex`, `can_uniq`), and it is the least copy along ω (`can_least`). So the names of the places are a function of the model (`can_fun`).
* `can_ren`: along any linear order the least copy of D, if it exists, arises from this copy by putting in the first elements of the order.
* **`cmp_names`**: one set `CmpS` of the model, defined without any order, compares the names of the least copies of any two patterns along every linear order that has these least copies. `cmp_wo`: in particular along every well-order in which the patterns occur.
* **`agree_names`**: so two orders agree.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- c is the least copy of the datum D. -/
def LeaD (D' L : Set 𝔐.N) (D c : 𝔐.N) : Prop := CopD D' L D c ∧ ∀ c', CopD D' L D c' → ∀ p, p < fst D → ¬ Less (NmL L) (ent c' p) (ent c p)

theorem LeaD.uniq {D' L : Set 𝔐.N} (l : Lin D' L) {D c c' : 𝔐.N} (h : LeaD D' L D c) (k : LeaD D' L D c') : c = c' := by
  refine seq_ext h.1.1.seq k.1.1.seq (h.1.1.len.trans k.1.1.len.symm) fun p hp => ?_
  have hp := h.1.1.len ▸ hp
  rcases (names_lin l).tot _ _ (h.1.1.dom p hp) (k.1.1.dom p hp) with q | q | q
  exacts [absurd q (k.2 c h.1 p hp), q, absurd q (h.2 c' k.1 p hp)]

/-- **Along a well-order every pattern with a copy has a least copy.** -/
theorem leaD_ex {D' L : Set 𝔐.N} (w : WO D' L) {D c : 𝔐.N} (A : AxD D) (hc : CopD D' L D c) : ∃ d, LeaD D' L D d := by
  have hP := copD_closed w.toLin A hc
  obtain ⟨d, h1, h2⟩ := least_copy w.toLin w hP ((copD_iff hc).mp hc)
  exact ⟨d, (copD_iff hc).mpr h1, fun c' h' p hp => h2 c' ((copD_iff hc).mp h') p (hc.1.len.symm ▸ hp)⟩

/-! ### The names of the places -/

/-- The seeds have no gap; the marks leave out at most one number at a time. -/
def Low (n c : 𝔐.N) : Prop :=
  (∀ p, p < n → ∀ s, s < ent c p + 1 → SeedAt s (ent c p) → ∀ t, t < s → ∃ q, q < n ∧ SeedAt t (ent c q)) ∧
    ∀ p, p < n → ∀ j, j < ent c p + 1 → Mrk j (ent c p) → ∀ i, i < j → i + 1 < j → (∃ q, q < n ∧ Mrk i (ent c q)) ∨ ∃ q, q < n ∧ Mrk (i + 1) (ent c q)
theorem sig_low {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Low (a v) (b v) := by refine Sig0.app2 (P := Low) ?_ ha hb; unfold Low; bdd [Fn0.seedAt, Fn0.mrk, Fn0.ent]

/-- **c is the tuple of the names of the places of D.** -/
def Can (D c : 𝔐.N) : Prop := CopD Set.univ (NLt 𝔐) D c ∧ Low (fst D) c

attribute [local irreducible] datR in
theorem sig_agree {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) {L : Set 𝔐.N} (hL : TL L ∈ 𝔐.sets) : Sig0 𝔐 fun v => Agree (fst (a v)) (datR (a v)) (relT L (b v)) := by
  refine Sig0.app2 (P := fun D c => Agree (fst D) (datR D) (relT L c)) ?_ ha hb
  have e (D c : 𝔐.N) : Agree (fst D) (datR D) (relT L c) ↔ (∀ a, a < fst D → ∀ b, b < fst D → ∀ d, d < fst D → ((datR D).S a b d ↔ AddR (TL L) (ent c a) (ent c b) (ent c d))) ∧ (∀ a, a < fst D → ((datR D).C a ↔ ClP (ent c a))) ∧
      (∀ a, a < fst D → ((datR D).O a ↔ One (ent c a))) ∧ (∀ a, a < fst D → ((datR D).I a ↔ len (ent c a) = 1)) ∧ (∀ a, a < fst D → ∀ b, b < fst D → ∀ d, d < fst D → ((datR D).T a b d ↔ TimesR (ent c a) (ent c b) (ent c d))) ∧
      (∀ a, a < fst D → ((datR D).M a ↔ IsM (ent c a))) ∧ ∀ a, a < fst D → ∀ b, b < fst D → ((datR D).X a b ↔ Nxt (ent c a) (ent c b)) :=
    ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
  simp only [e]
  bdd [sig_datS, sig_datT, sig_datC, sig_datO, sig_datI, sig_datM, sig_datX, Fn0.addR hL, Fn0.clP, Fn0.one, Fn0.isM, Fn0.timesR, Fn0.nxt, Fn0.fst, Fn0.snd, Fn0.len, Fn0.ent]

theorem sig_copD {D' L : Set 𝔐.N} (l : Lin D' L) {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => CopD D' L (a v) (b v) :=
  (Fn0.tup (names_lin l) ha.fst hb).and (sig_agree ha hb (td_lin l).graph)
theorem sig_can {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Can (a v) (b v) := (sig_copD nlt_lin ha hb).and (sig_low ha.fst hb)

theorem can_ex {D : 𝔐.N} (A : AxD D) : ∃ c, Can D c := by
  have B := datR_bd D
  -- seeds: the number of the seed places before
  obtain ⟨m, ⟨e, he⟩, -⟩ := sdN_ex D
  obtain ⟨u, U⟩ := mu_ex B A.2.pos
  have pl {i : 𝔐.N} (hi : i < m) := (he.iff _).mp ⟨i, hi, rfl⟩
  have T : SdOk (datR D) Set.univ (NLt 𝔐) (fst D) fun p s => s < m ∧ ent e s = p :=
    { bd := by bdd [Fn0.ent]
      ex := fun p hp s => by obtain ⟨i, hi, h⟩ := (he.iff p).mpr ⟨hp, s⟩; exact ⟨i, hi, h⟩
      dom := fun _ _ _ _ => trivial
      mono := fun p _ q _ _ _ pq s t ⟨hs, e1⟩ ⟨ht, e2⟩ => nlt.mpr ((he.1.lt_iff nlt_lin hs ht).mp (nlt.mpr (by rw [e1, e2]; exact pq))) }
  obtain ⟨x, h1, h2, H⟩ := main_ex nlt_lin B A.2 U T
  have X := main_tup nlt_lin B A.2 U h1 h2 H
  have hc : CopD Set.univ (NLt 𝔐) D x := ⟨X, main_agree nlt_lin B A.2 U h1 h2 H⟩
  have sd {p s : 𝔐.N} (hp : p < fst D) (h : SeedAt s (ent x p)) : s < m ∧ ent e s = p := by
    obtain ⟨t, -, k, h'⟩ := (H p hp).spec.sd (hc.sdp hp h (A.2.one p hp)); exact h.uniq h' ▸ k
  have mk {p j : 𝔐.N} (hp : p < fst D) (h : Mrk j (ent x p)) : (datR D).M p ∧ ent u p = j + 1 := by
    have q := (hc.2.mark p hp).mpr ⟨j, h.lt, h⟩
    exact ⟨q, by rw [mu_prd B A.2 U hp q, (main_mark nlt_lin B A.2 U H hp q).uniq h]⟩
  refine ⟨x, hc, fun p hp s _ hs t ts => ?_, fun p hp j _ hj i _ ij => ?_⟩
  · have tm := ts.trans (sd hp hs).1
    obtain ⟨r, -, ⟨k1, k2⟩, k3⟩ := (H _ (pl tm).1).spec.sd (pl tm).2
    obtain rfl := (he.1.eq_iff nlt_lin k1 tm).mp k2
    exact ⟨_, (pl tm).1, k3⟩
  · -- the greatest place below p with a number at most i + 1
    obtain ⟨mp, ep⟩ := mk hp hj
    by_contra no
    have no1 (q) (hq : q < fst D) (mq : (datR D).M q) (h : ent u q = i + 1 ∨ ent u q = i + 1 + 1) : False := by
      have k := main_mark nlt_lin B A.2 U H hq mq
      rcases h with h | h <;> rw [h, prd_succ] at k
      exacts [no (.inl ⟨q, hq, k⟩), no (.inr ⟨q, hq, k⟩)]
    obtain ⟨q, hq, ⟨q1, q2⟩, q3⟩ := exists_max (P := fun q => q < p ∧ ent u q ≤ i + 1) (by bdd [Fn0.ent]) (fst D) ⟨0, A.2.pos, pos_of fun h => A.2.iz (A.2.mark_ind hp mp) h, by rw [U.1]; exact zero_le⟩
    obtain ⟨d, rfl⟩ := (zero_or_succ p).resolve_left fun h => not_lt_zero q (h ▸ q1)
    have dn := (lt_succ_self d).trans hp
    have up : i + 1 < ent u (q + 1) := by
      rcases ((lt_succ_le _ _).mp q1).eq_or_lt with rfl | c
      · rw [ep]; exact ij.trans (lt_succ_self j)
      · have c' : q + 1 ≤ d := (succ_le _ _).mpr c
        exact not_le.mp fun h => q3 (q + 1) (c'.trans_lt dn) (lt_succ_self q) ⟨c'.trans_lt (lt_succ_self d), h⟩
    have qn : q + 1 < fst D := lt_of_le_of_lt ((succ_le _ _).mpr q1) hp
    rcases U.2 q qn with ⟨-, h⟩ | ⟨mq, -, h⟩ | ⟨mq, -, h⟩
    · rw [h] at up; exact not_lt.mpr q2 up
    · refine no1 _ qn mq (.inr ?_)
      rw [h] at up ⊢
      exact congrArg (· + 1) (le_antisymm q2 ((lt_succ_le _ _).mp up))
    · have lo : i ≤ ent u q := (lt_succ_le _ _).mp (lt_of_add_lt_add_right (by rw [h] at up; exact up))
      rcases lo.eq_or_lt with h' | h'
      · exact no1 _ qn mq (.inr (by rw [h, ← h']))
      · -- the number i + 1 is taken at q or before, by a mark
        have hq' : ent u q = i + 1 := le_antisymm q2 ((succ_le _ _).mpr h')
        obtain ⟨r, r1, r2⟩ := sig_least (P := fun r => ent u r = i + 1) (Sig0.sig1 (by bdd [Fn0.ent])) hq'
        have rq : r ≤ q := not_lt.mp fun c => r2 q c hq'
        obtain ⟨r, rfl⟩ := (zero_or_succ r).resolve_left fun h => succ_ne_zero i (by rw [← r1, h, U.1])
        have rn := rq.trans_lt hq
        rcases U.2 r rn with ⟨-, h⟩ | ⟨mr, -⟩ | ⟨mr, -⟩
        · exact r2 r (lt_succ_self r) (h ▸ r1)
        · exact no1 _ rn mr (.inl r1)
        · exact no1 _ rn mr (.inl r1)

/-- Seeds of a tuple without gaps are the least ones. -/
theorem low_seed {D' L : Set 𝔐.N} (l : Lin D' L) {n' c c' e m' : 𝔐.N} (hc : Tup (NmD Set.univ (NLt 𝔐)) (NmL (NLt 𝔐)) n' c) (hc' : Tup (NmD D' L) (NmL L) n' c') (S : ∀ p, p < n' → ((∃ s, SeedAt s (ent c p)) ↔ ∃ s, SeedAt s (ent c' p)))
    (g : Low n' c) (he : LeastTup D' L m' e) {p s x : 𝔐.N} (hp : p < n') (hs : SeedAt s (ent c p)) (hx : SeedAt x (ent c' p)) (sm : s < m') : ¬ Less L x (ent e s) := by
  have hL := l.graph
  -- the seeds of c' at the places of the seeds 0, …, s
  have pl (t : 𝔐.N) (ht : t < s + 1) : ∃ q, q < n' ∧ SeedAt t (ent c q) := by
    rcases (lt_succ _ _).mp ht with h | rfl
    exacts [g.1 p hp s hs.lt hs t h, ⟨p, hp, hs⟩]
  obtain ⟨f, f1, f2, f3⟩ := exists_seq (R := fun t y => (t < s + 1 ∧ ∃ q, q < n' ∧ (SeedAt t (ent c q) ∧ SeedAt y (ent c' q))) ∨ (¬ t < s + 1 ∧ y = ent e t)) (by bdd [Fn0.seedAt, Fn0.ent]) m' fun t _ => by
    by_cases ht : t < s + 1
    · obtain ⟨q, hq, h⟩ := pl t ht
      obtain ⟨y, hy⟩ := (S q hq).mp ⟨t, h⟩
      exact ⟨y, .inl ⟨ht, q, hq, h, hy⟩⟩
    · exact ⟨_, .inr ⟨ht, rfl⟩⟩
  have f4 {t q y : 𝔐.N} (ht : t < s + 1) (hq : q < n') (h : SeedAt t (ent c q)) (h' : SeedAt y (ent c' q)) : ent f t = y := by
    rcases f3 t (ht.trans_le ((succ_le _ _).mpr sm)) with ⟨-, r, hr, k1, k2⟩ | k
    · obtain rfl : r = q := (hc.eq_iff (names_lin nlt_lin) hr hq).mp (nm_one (hc.dom r hr) (hc.dom q hq) k1.1 h.1 (k1.2.1.trans h.2.1.symm) (by rw [eq_nil (nm_exp (hc.dom r hr) k1.1).1 k1.2.2, eq_nil (nm_exp (hc.dom q hq) h.1).1 h.2.2]))
      exact k2.uniq h'
    · exact absurd ht k.1
  have inc {t t' : 𝔐.N} (ht : t < s + 1) (tt : t' < t) : Less L (ent f t') (ent f t) := by
    obtain ⟨q, hq, h⟩ := pl t ht
    obtain ⟨r, hr, k⟩ := pl t' (tt.trans ht)
    obtain ⟨y, hy⟩ := (S q hq).mp ⟨t, h⟩
    obtain ⟨z, hz⟩ := (S r hr).mp ⟨t', k⟩
    rw [f4 ht hq h hy, f4 (tt.trans ht) hr k hz]
    exact (seedAt_lt hz hy).mp (hc'.inc q hq r ((hc.lt_iff (names_lin nlt_lin) hr hq).mp ((seedAt_lt k h).mpr (nlt.mpr tt))))
  have dom (t : 𝔐.N) (ht : t < s + 1) : ent f t ∈ D' := by
    obtain ⟨q, hq, h⟩ := pl t ht
    obtain ⟨y, hy⟩ := (S q hq).mp ⟨t, h⟩
    rw [f4 ht hq h hy]; exact seed_dom (hc'.dom q hq) hy
  rw [← f4 (lt_succ_self s) hp hs hx]
  intro bad
  -- otherwise exchange the first part of e
  have hf : Tup D' L m' f := by
    refine ⟨f1, f2, fun i hi => ?_, fun i hi j hj => ?_⟩
    · by_cases h : i < s + 1
      · exact dom i h
      · rcases f3 i hi with k | k
        exacts [absurd k.1 h, k.2 ▸ he.1.dom i hi]
    · by_cases h : i < s + 1
      · exact inc h hj
      · have ei : ent f i = ent e i := by rcases f3 i hi with k | k; exacts [absurd k.1 h, k.2]
        by_cases h' : j < s + 1
        · have a1 : ¬ Less L (ent e s) (ent f j) := by
            rcases ((lt_succ_le _ _).mp h').eq_or_lt with rfl | c
            · exact l.asymm (dom _ h') (he.1.dom _ sm) bad
            · have := inc (lt_succ_self s) c
              exact l.asymm (dom _ h') (he.1.dom _ sm) (l.tr _ _ _ (dom _ h') (dom _ (lt_succ_self s)) (he.1.dom _ sm) this bad)
          have a2 := he.1.inc i hi s ((succ_le _ _).mp (not_lt.mp h))
          rw [ei]
          rcases l.tot _ _ (dom _ h') (he.1.dom _ sm) with c | c | c
          exacts [l.tr _ _ _ (dom _ h') (he.1.dom _ sm) (he.1.dom _ hi) c a2, c ▸ a2, absurd c a1]
        · have ej : ent f j = ent e j := by rcases f3 j (hj.trans hi) with k | k; exacts [absurd k.1 h', k.2]
          rw [ei, ej]; exact he.1.inc i hi j hj
  exact he.2 f hf s sm bad
where
  seed_dom {z t : 𝔐.N} (hz : z ∈ NmD D' L) (h : SeedAt t z) : t ∈ D' := by
    rcases (nm_term hz h.1).2.1 with e | ⟨x, -, e, hx⟩
    · exact absurd (h.2.1.symm.trans e) (succ_ne_zero t)
    · exact succ_inj _ _ (h.2.1.symm.trans e) ▸ hx

/-- Marks that leave out at most one number at a time are the least ones. -/
theorem low_mark {D' L : Set 𝔐.N} (l : Lin D' L) {D c c' : 𝔐.N} (A : AxD D) (hc : Can D c) (hc' : CopD D' L D c') : ∀ j, ∀ p, p < fst D → Mrk j (ent c p) → ∀ j', j' < ent c' p + 1 → Mrk j' (ent c' p) → ¬ j' < j := by
  have hP := copD_closed nlt_lin A hc.1
  have hk := (copD_iff hc.1).mp hc'
  obtain ⟨f1, f2⟩ := hk.mark_facts nlt_lin l hP.1
  have f2 := f2 hP.2.one
  rw [hc.1.1.len] at f1 f2
  have o := names_lin (nlt_lin (𝔐 := 𝔐))
  refine strongF (by bdd [Fn0.mrk, Fn0.ent, Fn0.fst]) fun j ih p hp hj j' _ hj' bad => ?_
  rcases zero_or_succ j with rfl | ⟨i, rfl⟩
  · exact not_lt_zero _ bad
  have mk {q i : 𝔐.N} (hq : q < fst D) (h : Mrk i (ent c q)) : ∃ i', Mrk i' (ent c' q) := hk.mark nlt_lin l hP.1 (hc.1.1.len.symm ▸ hq) h
  have lt {q i i' : 𝔐.N} (hq : q < fst D) (h : Mrk i (ent c q)) (h' : i < i') (k : Mrk i' (ent c p)) : q < p := (hc.1.1.lt_iff o hq hp).mp ((mrk_lt h k).mpr h')
  by_cases c0 : ∃ q, q < fst D ∧ Mrk i (ent c q)
  · obtain ⟨q, hq, h⟩ := c0
    obtain ⟨i', h'⟩ := mk hq h
    have a := ih i (lt_succ_self i) q hq h i' h'.lt h'
    have b := (f1 q p i (i + 1) i' j' (lt hq h (lt_succ_self i) hj) hp h hj h' hj').1
    exact not_lt.mpr ((succ_le _ _).mpr (lt_of_le_of_lt (not_lt.mp a) b)) bad
  rcases zero_or_succ i with rfl | ⟨r, rfl⟩
  · have := (f2 p _ _ hp hj hj').mpr (le_antisymm ((lt_succ_le _ _).mp bad) zero_le)
    exact succ_ne_zero _ this
  · have rl : r < r + 1 + 1 := (lt_succ_self r).trans (lt_succ_self _)
    obtain ⟨q, hq, h⟩ := (hc.2.2 p hp _ hj.lt hj r rl (lt_succ_self _)).resolve_right c0
    obtain ⟨i', h'⟩ := mk hq h
    have a := ih r rl q hq h i' h'.lt h'
    obtain ⟨b1, b2⟩ := f1 q p r _ i' j' (lt hq h rl hj) hp h hj h' hj'
    have b3 : j' ≠ i' + 1 := fun e => (lt_succ_self (r + 1)).ne' (b2.mpr e)
    have b4 : i' + 1 < j' := lt_of_le_of_ne ((succ_le _ _).mpr b1) (Ne.symm b3)
    exact not_lt.mpr ((succ_le _ _).mpr (lt_of_le_of_lt (add_le_add_left (not_lt.mp a) 1) b4)) bad

/-- Renaming the seeds by the entries of a tuple. -/
def EnR (e m s x : 𝔐.N) : Prop := s < m ∧ ent e s = x

section
variable {D' L : Set 𝔐.N} (l : Lin D' L)
include l

theorem enR_PI {e m' : 𝔐.N} (he : Tup D' L m' e) : PI (NLt 𝔐) L (EnR e m') := by
  rintro s x t y ⟨h1, rfl⟩ ⟨h2, rfl⟩
  exact ⟨nlt.trans (he.lt_iff l h1 h2).symm, (he.eq_iff l h1 h2).symm⟩

/-- **The least copy along any linear order arises from the names of the places**: the seeds 0, 1, … become the first elements of the order. -/
theorem can_ren {D c d e m' : 𝔐.N} (A : AxD D) (hc : Can D c) (hd : LeaD D' L D d) (he : LeastTup D' L m' e) (hm : ∀ p s, p < fst D → SeedAt s (ent c p) → s < m') : ∀ p, p < fst D → NR (EnR e m') (fun i j => i = j) (ent c p) (ent d p) := by
  have hP := copD_closed nlt_lin A hc.1
  obtain ⟨z, h1, h2⟩ := ren_copy nlt_lin l hP (S := EnR e m') (M := fun i j => i = j) (by unfold EnR; bdd [Fn0.ent]) (by bdd) (enR_PI l he.1) eq_PI eq_MC
    (fun p s hp hs => ⟨_, hm p s (hc.1.1.len ▸ hp) hs, rfl⟩) (fun s x h => h.2 ▸ he.1.dom s h.1) fun p j _ _ => ⟨j, rfl⟩
  have hz := (copD_iff hc.1).mpr h1
  rw [hc.1.1.len] at h2
  have sd {c' : 𝔐.N} (hc' : CopD D' L D c') (p : 𝔐.N) (hp : p < fst D) : (∃ s, SeedAt s (ent c p)) ↔ ∃ s, SeedAt s (ent c' p) := by
    constructor
    · rintro ⟨s, h⟩; obtain ⟨x, -, h'⟩ := hc'.seed l hp (hc.1.sdp hp h (A.2.one p hp)) (A.2.one p hp); exact ⟨x, h'⟩
    · rintro ⟨s, h⟩; obtain ⟨x, -, h'⟩ := hc.1.seed nlt_lin hp (hc'.sdp hp h (A.2.one p hp)) (A.2.one p hp); exact ⟨x, h'⟩
  have lz : LeaD D' L D z := by
    refine ⟨hz, fun c' hc' p hp => ?_⟩
    refine ren_le ?_ ?_ (h2 p hp) (copy_ren nlt_lin l hP ((copD_iff hc.1).mp hc') p (hc.1.1.len.symm ▸ hp))
    · rintro s u v ⟨a, rfl⟩ ⟨q, hq, b, b'⟩
      exact low_seed l hc.1.1 hc'.1 (sd hc') hc.2 he (hc.1.1.len ▸ hq) b b' a
    · rintro j u v rfl ⟨q, hq, b, b'⟩
      exact low_mark l A hc hc' j q (hc.1.1.len ▸ hq) b v b'.lt b'
  rw [hd.uniq l lz]; exact h2

/-- The first m elements of the order are read off from a least copy. -/
theorem lea_first {D c d : 𝔐.N} (A : AxD D) (hc : Can D c) (hd : LeaD D' L D d) : ∃ m' e, LeastTup D' L m' e ∧ ∀ p s, p < fst D → SeedAt s (ent c p) → s < m' := by
  have hL := l.graph
  have hP := copD_closed l A hd.1
  -- the bound of the seeds of c
  obtain ⟨m', hm, lm⟩ := sig_least (P := fun m' => ∀ p, p < fst D → ∀ s, s < c + 1 → SeedAt s (ent c p) → s < m') (Sig0.sig1 (by bdd [Fn0.seedAt, Fn0.ent])) (a := c + 1) fun p _ s h _ => h
  have hm' (p s : 𝔐.N) (hp : p < fst D) (h : SeedAt s (ent c p)) : s < m' := hm p hp s (h.lt.trans_le (add_le_add_left (ent_le _ _) 1)) h
  have pl (s : 𝔐.N) (hs : s < m') : ∃ p, p < fst D ∧ SeedAt s (ent c p) := by
    by_contra no
    refine lm s hs fun p hp t _ ht => not_le.mp fun st => ?_
    rcases st.eq_or_lt with rfl | st
    · exact no ⟨p, hp, ht⟩
    · exact no (hc.2.1 p hp t ht.lt ht s st)
  have o := names_lin (nlt_lin (𝔐 := 𝔐))
  have pos {s t p q : 𝔐.N} (hp : p < fst D) (hq : q < fst D) (h : SeedAt s (ent c p)) (k : SeedAt t (ent c q)) : (p < q ↔ s < t) ∧ (p = q ↔ s = t) := by
    refine ⟨(hc.1.1.lt_iff o hp hq).symm.trans ((seedAt_lt h k).trans nlt), ?_, fun e => ?_⟩
    · rintro rfl; exact h.uniq k
    · subst e
      exact (hc.1.1.eq_iff o hp hq).mp (nm_one (hc.1.1.dom p hp) (hc.1.1.dom q hq) h.1 k.1 (h.2.1.trans k.2.1.symm) (by rw [eq_nil (nm_exp (hc.1.1.dom p hp) h.1).1 h.2.2, eq_nil (nm_exp (hc.1.1.dom q hq) k.1).1 k.2.2]))
  have sd {d' s p : 𝔐.N} (h : CopD D' L D d') (hp : p < fst D) (k : SeedAt s (ent c p)) : ∃ x, x ∈ D' ∧ SeedAt x (ent d' p) := h.seed l hp (hc.1.sdp hp k (A.2.one p hp)) (A.2.one p hp)
  obtain ⟨e, e1, e2, e3⟩ := exists_seq (R := fun s x => ∃ p, p < fst D ∧ (SeedAt s (ent c p) ∧ SeedAt x (ent d p))) (by bdd [Fn0.seedAt, Fn0.ent]) m' fun s hs => by
    obtain ⟨p, hp, h⟩ := pl s hs
    obtain ⟨x, -, hx⟩ := sd hd.1 hp h
    exact ⟨x, p, hp, h, hx⟩
  have he : Tup D' L m' e := by
    refine ⟨e1, e2, fun i hi => ?_, fun i hi j hj => ?_⟩
    · obtain ⟨p, hp, h, k⟩ := e3 i hi
      obtain ⟨x, hx, k'⟩ := sd hd.1 hp h
      exact k.uniq k' ▸ hx
    · obtain ⟨p, hp, h, k⟩ := e3 i hi
      obtain ⟨q, hq, h', k'⟩ := e3 j (hj.trans hi)
      exact (seedAt_lt k' k).mp (hd.1.1.inc p hp q ((pos hq hp h' h).1.mpr hj))
  have least : ∀ f, Tup D' L m' f → ∀ i, i < m' → ¬ Less L (ent f i) (ent e i) := by
    intro f hf i hi bad
    -- the copy with the seeds f and the marks of d
    let S (x y : 𝔐.N) : Prop := ∃ s, s < m' ∧ (ent e s = x ∧ ent f s = y)
    have kS : PI L L S := by
      rintro x y x' y' ⟨s, hs, rfl, rfl⟩ ⟨t, ht, rfl, rfl⟩
      exact ⟨(he.lt_iff l hs ht).trans (hf.lt_iff l hs ht).symm, (he.eq_iff l hs ht).trans (hf.eq_iff l hs ht).symm⟩
    obtain ⟨z, h1, h2⟩ := ren_copy l l hP (S := S) (M := fun i j => i = j) (by simp only [S]; bdd [Fn0.ent]) (by bdd) kS eq_PI eq_MC (fun p x hp hx => by
        have hp := hd.1.1.len ▸ hp
        obtain ⟨s, -, hs⟩ := hc.1.seed nlt_lin hp (hd.1.sdp hp hx (A.2.one p hp)) (A.2.one p hp)
        have sm := hm' p s hp hs
        obtain ⟨q, hq, a, b⟩ := e3 s sm
        obtain rfl := (pos hq hp a hs).2.mpr rfl
        exact ⟨_, s, sm, b.uniq hx, rfl⟩) (fun x y ⟨s, hs, _, h⟩ => h ▸ hf.dom s hs) fun p j _ _ => ⟨j, rfl⟩
    obtain ⟨p, hp, a, b⟩ := e3 i hi
    obtain ⟨y, hy, s, hs, k1, k2⟩ := (h2 p (hd.1.1.len.symm ▸ hp)).seed b
    obtain rfl := (he.eq_iff l hs hi).mp k1
    refine hd.2 z ((copD_iff hd.1).mpr h1) p hp ((seedAt_lt hy b).mpr ?_)
    rw [← k2]; exact bad
  exact ⟨m', e, ⟨he, least⟩, hm'⟩
end

/-- The first m numbers are the least tuple along ω. -/
theorem id_first (m : 𝔐.N) : ∃ e, LeastTup Set.univ (NLt 𝔐) m e ∧ ∀ i, i < m → ent e i = i := by
  obtain ⟨e, e1, e2, e3⟩ := seq_fn (g := fun i : 𝔐.N => i) (.var _) m
  refine ⟨e, ⟨⟨e1, e2, fun _ _ => trivial, fun i hi j hj => ?_⟩, fun f hf => ?_⟩, e3⟩
  · rw [e3 i hi, e3 j (hj.trans hi)]; exact nlt.mpr hj
  · refine indF (P := fun i => i < m → ¬ Less (NLt 𝔐) (ent f i) (ent e i)) (by have := (nlt_lin (𝔐 := 𝔐)).graph; bdd [Fn0.less, Fn0.ent]) (fun h k => ?_) fun i ih hi k => ?_
    · rw [e3 _ h] at k; exact not_lt_zero _ (nlt.mp k)
    · have hi' := (lt_succ_self i).trans hi
      have a := ih hi'
      rw [e3 _ hi'] at a
      rw [e3 _ hi] at k
      have b := nlt.mp (hf.inc (i + 1) hi i (lt_succ_self i))
      exact a (nlt.mpr (lt_of_lt_of_le b ((lt_succ_le _ _).mp (nlt.mp k))))

theorem nr_self {x : 𝔐.N} {D' L : Set 𝔐.N} (h : x ∈ NmD D' L) : NR (fun x y => x = y) (fun x y => x = y) x x :=
  ⟨h.1, h.1, rfl, fun i hi => by
    obtain ⟨t1, t2, t3⟩ := h.2.1 i hi
    exact ⟨t1, t1, t2.imp (fun h => ⟨h, h⟩) fun ⟨s, a, b, _⟩ => ⟨s, a, s, a, b, b, rfl⟩, t3.1, t3.1, rfl, fun _ _ => rfl⟩⟩

/-- **The tuple of the names of the places is the least copy along ω.** -/
theorem can_least {D c : 𝔐.N} (A : AxD D) (h : Can D c) : LeaD Set.univ (NLt 𝔐) D c := by
  have hP := copD_closed nlt_lin A h.1
  obtain ⟨e, id, e3⟩ := id_first (c + 1)
  refine ⟨h.1, fun d hd p hp => ?_⟩
  refine ren_le (S := fun x y => x = y) (M := fun x y => x = y) (S' := SR c d) (M' := MR c d) ?_ ?_ (nr_self (h.1.1.dom p hp)) (copy_ren nlt_lin nlt_lin hP ((copD_iff h.1).mp hd) p (h.1.1.len.symm ▸ hp))
  · rintro s u v rfl ⟨q, hq, b, b'⟩
    have hq := h.1.1.len ▸ hq
    have sm : s < c + 1 := b.lt.trans_le (add_le_add_left (ent_le _ _) 1)
    have := low_seed nlt_lin h.1.1 hd.1 (fun p hp => ⟨fun ⟨s, h'⟩ => (hd.seed nlt_lin hp (h.1.sdp hp h' (A.2.one p hp)) (A.2.one p hp)).imp fun _ => And.right, fun ⟨s, h'⟩ => (h.1.seed nlt_lin hp (hd.sdp hp h' (A.2.one p hp)) (A.2.one p hp)).imp fun _ => And.right⟩) h.2 id hq b b' sm
    rwa [e3 s sm] at this
  · rintro j u v rfl ⟨q, hq, b, b'⟩
    exact low_mark nlt_lin A h hd j q (h.1.1.len ▸ hq) b v b'.lt b'

theorem can_uniq {D c c' : 𝔐.N} (A : AxD D) (h : Can D c) (k : Can D c') : c = c' := (can_least A h).uniq nlt_lin (can_least A k)

/-- **The names of the places are a function of the model**; along ω this one function gives the least copies of all patterns. -/
theorem can_fun : ∃ K, ∃ f : IsFun (𝔐 := 𝔐) K, ∀ D, AxD D → Can D (f.val D) ∧ LeaD Set.univ (NLt 𝔐) D (f.val D) := by
  obtain ⟨f, hf⟩ := fun1 (𝔐 := 𝔐) (R := fun D c => (AxD D ∧ Can D c) ∨ (¬ AxD D ∧ c = 0)) (Sig0.sig1 (by bdd [sig_axD, sig_can])) (fun D => by
      by_cases A : AxD D
      · obtain ⟨c, h⟩ := can_ex A; exact ⟨c, .inl ⟨A, h⟩⟩
      · exact ⟨0, .inr ⟨A, rfl⟩⟩) (by
      rintro D c c' (h | h) (k | k)
      exacts [can_uniq h.1 h.2 k.2, absurd h.1 k.1, absurd k.1 h.1, h.2.trans k.2.symm])
  exact ⟨_, f, fun D A => by
    have := (hf D).resolve_right fun h => h.1 A
    exact ⟨this.2, can_least A this.2⟩⟩

/-! ### The comparison -/

variable (𝔐) in
/-- **The comparison of places**: the pairs ((D, i), (E, j)) such that the name of the place i of D is not after the name of the place j of E. No order occurs. -/
def CmpS : Set 𝔐.N := {x | (AxD (fst (fst x)) ∧ AxD (fst (snd x))) ∧ ∃ c d, Can (fst (fst x)) c ∧ Can (fst (snd x)) d ∧ ¬ Less (NmL (NLt 𝔐)) (ent d (snd (snd x))) (ent c (snd (fst x)))}

/-- The comparison is decidable in the model. -/
theorem cmpS_mem : CmpS 𝔐 ∈ 𝔐.sets := by
  have hL := (names_lin (nlt_lin (𝔐 := 𝔐))).graph
  refine comprehension (fun x : 𝔐.N => (AxD (fst (fst x)) ∧ AxD (fst (snd x))) ∧ ∃ c d, Can (fst (fst x)) c ∧ Can (fst (snd x)) d ∧ ¬ Less (NmL (NLt 𝔐)) (ent d (snd (snd x))) (ent c (snd (fst x)))) ?_ ?_
  · refine (Sig1.mk (R := fun v w => (AxD (fst (fst (v 0))) ∧ AxD (fst (snd (v 0)))) ∧ (Can (fst (fst (v 0))) (fst w) ∧ (Can (fst (snd (v 0))) (snd w) ∧ ¬ Less (NmL (NLt 𝔐)) (ent (snd w) (snd (snd (v 0)))) (ent (fst w) (snd (fst (v 0))))))) ?_).of_iff fun v => ?_
    · bdd [sig_axD, sig_can, Fn0.less hL, Fn0.fst, Fn0.snd, Fn0.ent]
    · exact ⟨fun ⟨a, c, d, h⟩ => ⟨pair c d, a, by rwa [fst_pair, snd_pair]⟩, fun ⟨w, a, h⟩ => ⟨a, _, _, h⟩⟩
  · refine (Pi1.mk (R := fun v w => (AxD (fst (fst (v 0))) ∧ AxD (fst (snd (v 0)))) ∧ (Can (fst (fst (v 0))) (fst w) → Can (fst (snd (v 0))) (snd w) → ¬ Less (NmL (NLt 𝔐)) (ent (snd w) (snd (snd (v 0)))) (ent (fst w) (snd (fst (v 0)))))) ?_).of_iff fun v => ?_
    · bdd [sig_axD, sig_can, Fn0.less hL, Fn0.fst, Fn0.snd, Fn0.ent]
    · constructor
      · rintro ⟨⟨A, B⟩, c, d, h, k, q⟩ w
        exact ⟨⟨A, B⟩, fun h' k' => by rw [← can_uniq A h h', ← can_uniq B k k']; exact q⟩
      · intro h
        obtain ⟨A, B⟩ := (h 0).1
        obtain ⟨c, hc⟩ := can_ex A
        obtain ⟨d, hd⟩ := can_ex B
        have := (h (pair c d)).2
        rw [fst_pair, snd_pair] at this
        exact ⟨⟨A, B⟩, c, d, hc, hd, this hc hd⟩

/-- **One comparison for all orders**: along every linear order the least copies of two patterns, if they exist, compare as `CmpS` says. -/
theorem cmp_names {D' L : Set 𝔐.N} (l : Lin D' L) {D E c d : 𝔐.N} (A : AxD D) (B : AxD E) (hc : LeaD D' L D c) (hd : LeaD D' L E d) {i j : 𝔐.N} (hi : i < fst D) (hj : j < fst E) :
    pair (pair D i) (pair E j) ∈ CmpS 𝔐 ↔ ¬ Less (NmL L) (ent d j) (ent c i) := by
  obtain ⟨x, hx⟩ := can_ex A
  obtain ⟨y, hy⟩ := can_ex B
  have key : pair (pair D i) (pair E j) ∈ CmpS 𝔐 ↔ ¬ Less (NmL (NLt 𝔐)) (ent y j) (ent x i) := by
    unfold CmpS
    rw [Set.mem_setOf_eq]
    simp only [fst_pair, snd_pair]
    exact ⟨fun ⟨_, a, b, h, k, q⟩ => by rwa [can_uniq A h hx, can_uniq B k hy] at q, fun q => ⟨⟨A, B⟩, x, y, hx, hy, q⟩⟩
  obtain ⟨m1, e1, f1, b1⟩ := lea_first l A hx hc
  obtain ⟨m2, e2, f2, b2⟩ := lea_first l B hy hd
  obtain ⟨m', e, f, h1, h2⟩ : ∃ m' e, LeastTup D' L m' e ∧ (∀ p s, p < fst D → SeedAt s (ent x p) → s < m') ∧ ∀ p s, p < fst E → SeedAt s (ent y p) → s < m' := by
    rcases le_total m1 m2 with h | h
    exacts [⟨m2, e2, f2, fun p s hp k => (b1 p s hp k).trans_le h, b2⟩, ⟨m1, e1, f1, b1, fun p s hp k => (b2 p s hp k).trans_le h⟩]
  rw [key]
  exact not_congr ((((enR_PI l f.1).term eq_PI).seq _ _ _ _ (can_ren l B hy hd f h2 j hj) (can_ren l A hx hc f h1 i hi)).1)

/-- **Along every well-order**: patterns with a copy have least copies, and these compare as `CmpS` says. -/
theorem cmp_wo {D' L : Set 𝔐.N} (w : WO D' L) {D E c₀ d₀ : 𝔐.N} (A : AxD D) (B : AxD E) (h : CopD D' L D c₀) (k : CopD D' L E d₀) :
    ∃ c d, LeaD D' L D c ∧ LeaD D' L E d ∧ ∀ i j, i < fst D → j < fst E → (pair (pair D i) (pair E j) ∈ CmpS 𝔐 ↔ ¬ Less (NmL L) (ent d j) (ent c i)) := by
  obtain ⟨c, hc⟩ := leaD_ex w A h
  obtain ⟨d, hd⟩ := leaD_ex w B k
  exact ⟨c, d, hc, hd, fun i j hi hj => cmp_names w.toLin A B hc hd hi hj⟩

/-- **Agreement**: the least copies of two patterns compare in the same way along any two linear orders in which they exist. -/
theorem agree_names {D₁ L₁ D₂ L₂ : Set 𝔐.N} (l₁ : Lin D₁ L₁) (l₂ : Lin D₂ L₂) {D E c d c' d' : 𝔐.N} (A : AxD D) (B : AxD E) (hc : LeaD D₁ L₁ D c) (hd : LeaD D₁ L₁ E d) (hc' : LeaD D₂ L₂ D c') (hd' : LeaD D₂ L₂ E d')
    {i j : 𝔐.N} (hi : i < fst D) (hj : j < fst E) : Less (NmL L₁) (ent d j) (ent c i) ↔ Less (NmL L₂) (ent d' j) (ent c' i) :=
  not_iff_not.mp ((cmp_names l₁ A B hc hd hi hj).symm.trans (cmp_names l₂ A B hc' hd' hi hj))

end LogicUnity.CrossRepo.WeakBase

import LogicUnity.CrossRepo.RoadWeakBaseNamRel

/-!
# WEAK BASE: least copies for ξ ↦ β + ξ give BΣ⁰₂

* `LeaB 𝔐`: for every well-order X of the model, every name B over X and every closed tuple y of names, among the copies of y there is a least one, at each place.
* **`bnd_of_lea`**: this implies BΣ⁰₂. This is the unexpected direction: for the calculus with order alone, and for sums without constants, least copies need nothing beyond RCA₀.

The proof. Let each x < a have a y that is never refuted. The well-order has 2a blocks: block 2i is one point b i; block 2i + 1 lists the stages, larger approximations of the i-th number first.
B is the sum of the ω^(b i), and one closed tuple contains 0, the partial sums of B, all ω^(b i), and one ω^e with e in block 2i + 1 for each i. In every copy B stays, so all b i stay, and e stays between its neighbours.
In the least copy e is the first element of its block, for all i at once, and this shows the final approximation.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- c is the least copy of y, at each place. -/
def LeastB (D L : Set 𝔐.N) (B y c : 𝔐.N) : Prop := CopB D L B y c ∧ ∀ c', CopB D L B y c' → ∀ p, p < len y → ¬ LexS L (ent c' p) (ent c p)

variable (𝔐) in
/-- **For every β each pattern with a copy has a least copy**, along every well-order. -/
def LeaB : Prop := ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → ∀ y, ClosedB D L B y → ∃ c, LeastB D L B y c

/-! ### Small facts -/

theorem WO.sub {D D' L : Set 𝔐.N} (w : WO D L) (h : D' ∈ 𝔐.sets) (s : ∀ x, x ∈ D' → x ∈ D) : WO D' L :=
  { toLin := w.toLin.sub h s, nd := fun ⟨F, f, hd, hl⟩ => w.nd ⟨F, f, fun n => s _ (hd n), hl⟩ }

theorem dbl_lt {i j : 𝔐.N} (h : i < j) : i + i + 1 < j + j := lt_of_lt_of_le (by rw [show i + 1 + (i + 1) = i + i + 1 + 1 by ring]; exact lt_succ_self _) (add_le_add ((succ_le _ _).mpr h) ((succ_le _ _).mpr h))
theorem dbl_inj {i j : 𝔐.N} (h : i + i = j + j) : i = j := by
  rcases lt_trichotomy i j with q | q | q
  · exact absurd ((lt_succ_self _).trans (dbl_lt q)) (h ▸ RCA0.irrefl _)
  · exact q
  · exact absurd ((lt_succ_self _).trans (dbl_lt q)) (h ▸ RCA0.irrefl _)
theorem dbl_ne {i j : 𝔐.N} : i + i ≠ j + j + 1 := fun h => by
  rcases lt_trichotomy i j with q | rfl | q
  · have := (dbl_lt q).trans (lt_succ_self _); rw [← h] at this; exact RCA0.irrefl _ ((lt_succ_self _).trans this)
  · exact (lt_succ_self _).ne h
  · have := dbl_lt q; rw [h] at this; exact RCA0.irrefl _ this
theorem parity (x : 𝔐.N) : ∃ i, i < x + 1 ∧ (x = i + i ∨ x = i + i + 1) := by
  refine indF (P := fun x => ∃ i, i < x + 1 ∧ (x = i + i ∨ x = i + i + 1)) (by bdd) ⟨0, lt_succ_self 0, .inl (by rw [RCA0.add_zero])⟩ (fun x ih => ?_) x
  obtain ⟨i, hi, rfl | rfl⟩ := ih
  · exact ⟨i, hi.trans (lt_succ_self _), .inr rfl⟩
  · exact ⟨i + 1, add_lt_add_left (show i < i + i + 1 + 1 from ((lt_succ_le _ _).mpr le_self_add).trans (lt_succ_self _)) 1, .inl (by ring)⟩

/-- The stop between x and y is a beginning of y. -/
theorem stop_pre {D L : Set 𝔐.N} {x y z : 𝔐.N} (h : StopR D L x y z) : ∃ k, k < len y ∧ (len z = k + 1 ∧ ∀ i, i < k + 1 → ent z i = ent y i) := by
  obtain ⟨d, t, -, d0, a, -, t1, e, a'⟩ := h
  obtain ⟨-, k, k2, k3, k4, k5, k6⟩ := a.resolve_left fun q => d0 q.1
  obtain ⟨-, j, j2, j3, j4, j5, j6⟩ := a'.resolve_left fun q => zero_lt_one'.ne' (t1.symm.trans q.1)
  rw [e] at j3
  obtain rfl := cut_unique k3 j3
  refine ⟨k, by rw [k4]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr d0), by rw [j4, t1], fun i hi => ?_⟩
  rcases (lt_succ _ _).mp hi with q | rfl
  · exact (j5 i q).trans (k5 i q).symm
  · have h1 := j6 0 (t1 ▸ zero_lt_one'); have h2 := k6 0 (pos_iff_ne_zero.mpr d0)
    rw [RCA0.add_zero] at h1 h2
    rw [h1, h2, e]

/-- The members of the closed set: the partial sums of B, and names with one term whose second part is 0. -/
def MemQ (a B z : 𝔐.N) : Prop := (len z ≤ a ∧ ∀ i, i < len z → ent z i = ent B i) ∨ (len z = 1 ∧ snd (ent z 0) = 0)

/-! ### The proof -/

theorem bnd_of_lea (H : LeaB 𝔐) : BPi1 𝔐 := by
  intro R hR a t
  rcases zero_or_succ a with rfl | ⟨a', ha'⟩
  · exact ⟨0, fun x hx => absurd hx (not_lt_zero x)⟩
  -- the approximations for the odd numbers
  let R' (j y z : 𝔐.N) : Prop := ∀ i, i < j + 1 → j = i + i + 1 → R i y z
  have hR' : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R' (v 0) (v 1) (v 2) := by simp only [R']; bdd [hR.app3]
  obtain ⟨g, G⟩ := appr_ex hR'
  have t' (j : 𝔐.N) (hj : j < a + a) : ∃ y, ∀ z, R' j y z := by
    obtain ⟨i, -, rfl | rfl⟩ := parity j
    · exact ⟨0, fun z i' _ e => absurd e dbl_ne⟩
    · have hi : i < a := by
        by_contra c
        have := add_le_add (not_lt.mp c) (not_lt.mp c)
        exact RCA0.irrefl _ ((hj.trans_le this).trans (lt_succ_self _))
      obtain ⟨y, hy⟩ := t i hi
      exact ⟨y, fun z i' _ e => by obtain rfl := dbl_inj (succ_inj _ _ e); exact hy z⟩
  -- the well-order
  let D : Set 𝔐.N := {p | ApX (a + a) p ∧ ∀ i, i < fst p + 1 → fst p = i + i → snd p = 0}
  let L := relSet (ApL g)
  have hD : D ∈ 𝔐.sets := set0 (by unfold ApX; bdd [Fn0.fst, Fn0.snd])
  have w : WO D L := (ap_wo G t').sub hD fun x h => h.1
  have l := w.toLin
  have hL := l.graph
  have o := pw_lin l
  have ltf {x y : 𝔐.N} (h : fst x < fst y) : Less L x y := mem_relSet.mpr (.inl h)
  have fle {x y : 𝔐.N} (h : Less L x y) : fst x ≤ fst y := (mem_relSet.mp h).elim (fun h => h.le) fun h => h.1.le
  have even {x i : 𝔐.N} (hx : x ∈ D) (e : fst x = i + i) : x = pair (i + i) 0 := by
    have := hx.2 i (e ▸ (lt_succ_le _ _).mpr le_self_add) e
    rw [hx.1.1, e, this]
  have mD {j : 𝔐.N} (hj : j < a + a) : pair j 0 ∈ D := ⟨⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact hj⟩, fun _ _ _ => snd_pair _ _⟩
  have mE {i u : 𝔐.N} (hi : i < a) : pair (i + i + 1) u ∈ D := ⟨⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact dbl_lt hi⟩, fun k _ e => by rw [fst_pair] at e; exact absurd e.symm dbl_ne⟩
  have hbd {i : 𝔐.N} (hi : i < a) : i + i < a + a := (lt_succ_self _).trans (dbl_lt hi)
  -- the number β
  obtain ⟨B, B1, B2, B3⟩ := exists_seq (R := fun k x => ∃ c, c < a ∧ (k + c + 1 = a ∧ x = pair (c + c) 0)) (by bdd) a fun k hk => by
    obtain ⟨c, hc⟩ := (lt_iff _ _).mp hk
    exact ⟨_, c, by rw [hc]; exact (lt_succ_le _ _).mpr le_add_self, hc.symm, rfl⟩
  have hB : B ∈ Pw D L := by
    refine ⟨B1, fun i hi => ?_, fun i hi j hj z => ?_⟩
    · obtain ⟨c, hc, -, e⟩ := B3 i (B2 ▸ hi); rw [e]; exact mD (hbd hc)
    · obtain ⟨c, hc, e1, e⟩ := B3 i (B2 ▸ hi)
      obtain ⟨c', hc', e1', e'⟩ := B3 j (hj.trans (B2 ▸ hi))
      rw [e, e'] at z
      have := fle z
      rw [fst_pair, fst_pair] at this
      have q : c < c' := by
        by_contra q
        have := add_lt_add_of_lt_of_le hj (not_lt.mp q)
        have := add_lt_add_left this 1
        rw [e1, e1'] at this; exact RCA0.irrefl _ this
      exact absurd ((lt_succ_self _).trans (dbl_lt q)) (not_lt.mpr this)
  have Bat {i : 𝔐.N} (hi : i < a) : ∃ k, k < len B ∧ ent B k = pair (i + i) 0 := by
    obtain ⟨k, hk⟩ := (lt_iff _ _).mp hi
    have ka : k < a := by rw [hk]; exact (lt_succ_le _ _).mpr le_add_self
    obtain ⟨c, -, e1, e⟩ := B3 k ka
    obtain rfl : c = i := add_left_cancel (a := k) (succ_inj _ _ (e1.trans (hk.trans (by ring))))
    exact ⟨k, B2.symm ▸ ka, e⟩
  -- the members of the closed set
  obtain ⟨b1, hb1⟩ := fam_bd (G := fun _ => True) (R := fun k z => IsSeq z ∧ (len z = k ∧ ∀ i, i < k → ent z i = ent B i)) ((show Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 = v 0 by bdd).of_iff fun _ => by simp) (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (a + 1)
    (fun k _ _ => by obtain ⟨z, h1, h2, h3⟩ := seq_fn (g := fun i => ent B i) (.ent (.const B) (.var 0)) k; exact ⟨z, h1, h2, h3⟩)
    (fun k z z' h h' => seq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun i hi => (h.2.2 i (h.2.1 ▸ hi)).trans (h'.2.2 i (h.2.1 ▸ hi)).symm)
  obtain ⟨b2, hb2⟩ := fam_bd (G := fun _ => True) (R := fun j z => IsSeq z ∧ (len z = 1 ∧ ent z 0 = pair j 0)) ((show Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 = v 0 by bdd).of_iff fun _ => by simp) (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (a + a)
    (fun j _ _ => one_term _)
    (fun j z z' h h' => seq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun i hi => by obtain rfl := lt_one (h.2.1 ▸ hi); exact h.2.2.trans h'.2.2.symm)
  obtain ⟨y, y1, y2⟩ := sort_ex o (P := fun z => z ∈ Pw D L ∧ MemQ a B z) (by unfold MemQ; bdd [Fn0.memF o.dom, Fn0.len, Fn0.ent, Fn0.snd]) (fun _ h => h.1) (b1 + b2)
  have mem {z : 𝔐.N} (hz : z ∈ Pw D L) (q : MemQ a B z) : ∃ p, p < len y ∧ ent y p = z := by
    refine (y2 z).mpr ⟨?_, hz, q⟩
    rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact (hb1 (len z) ((lt_succ_le _ _).mpr q1) trivial z ⟨hz.1, rfl, q2⟩).trans_le le_self_add
    · have h0 := hz.2.1 0 (q1 ▸ zero_lt_one')
      exact (hb2 (fst (ent z 0)) h0.1.2 trivial z ⟨hz.1, q1, by conv_lhs => rw [h0.1.1, q2]⟩).trans_le le_add_self
  have bw {p : 𝔐.N} (hp : p < len y) : ent y p ∈ Pw D L ∧ MemQ a B (ent y p) := ((y2 _).mp ⟨p, hp, rfl⟩).2
  have C : ClosedB D L B y := by
    refine ⟨y1, ?_, fun p hp q hq z hz s => ?_, fun z hz q hq s => ?_⟩
    · obtain ⟨p, hp, e⟩ := mem (z := 0) pw_nil (.inl ⟨len_zero.trans_le zero_le, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩)
      exact ⟨p, hp, by rw [e, len_zero]⟩
    · refine mem hz ?_
      obtain ⟨k, k1, k2, k3⟩ := stop_pre s
      rcases (bw hq).2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact .inl ⟨k2 ▸ ((succ_le _ _).mpr k1).trans q1, fun i hi => (k3 i (k2 ▸ hi)).trans (q2 i ((k2 ▸ hi).trans_le ((succ_le _ _).mpr k1)))⟩
      · obtain rfl := lt_one (q1 ▸ k1)
        exact .inr ⟨by rw [k2, zero_add], by rw [k3 0 (lt_succ_self _)]; exact q2⟩
    · refine mem hz ?_
      by_cases z0 : len z = 0
      · exact .inl ⟨z0.trans_le zero_le, fun i hi => absurd (z0 ▸ hi) (not_lt_zero i)⟩
      obtain ⟨-, k, k2, k3, k4, k5, k6⟩ := s.resolve_left fun q => z0 q.1
      have e0 := k6 0 (pos_iff_ne_zero.mpr z0)
      rw [RCA0.add_zero] at e0
      have ky : k < len (ent y q) := by rw [k4]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr z0)
      rcases (bw hq).2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · have kb : k < len B := B2.symm ▸ ky.trans_le q1
        have := k3.2.2 k kb le_rfl
        rw [← e0, q2 k ky] at this
        exact absurd this (l.irr _ (hB.2.1 k kb))
      · obtain rfl := lt_one (q1 ▸ ky)
        exact .inr ⟨by rw [← q1, k4, zero_add], by rw [← e0]; exact q2⟩
  obtain ⟨c, hc, mc⟩ := H D L w B hB y C
  have F := hc.form l hB C
  have P := F.PI l C.tup
  -- the places
  obtain ⟨p0, hp0, z0⟩ := C.zero
  obtain ⟨pb, hpb, eb⟩ := mem (z := B) hB (.inl ⟨B2.le, fun _ _ => rfl⟩)
  have cb : ent c pb = B := by
    have := (F.map p0 hp0 pb hpb).mp (.inl ⟨z0, eb⟩)
    exact (add_nil ((F.dom p0 hp0).2.1.trans z0)).mp this
  have one {j : 𝔐.N} (hj : j < a + a) : ∃ p, p < len y ∧ (len (ent y p) = 1 ∧ ent (ent y p) 0 = pair j 0) := by
    obtain ⟨z, h1, h2, h3⟩ := one_term (pair j 0)
    obtain ⟨p, hp, e⟩ := mem (z := z) ⟨h1, fun i hi => by obtain rfl := lt_one (h2 ▸ hi); rw [h3]; exact mD hj, fun i hi k hk => by obtain rfl := lt_one (h2 ▸ hi); exact absurd hk (not_lt_zero k)⟩ (.inr ⟨h2, by rw [h3, snd_pair]⟩)
    exact ⟨p, hp, by rw [e]; exact ⟨h2, h3⟩⟩
  -- related exponents
  have erel {i : 𝔐.N} (hi : i < a) {v : 𝔐.N} (h : ExpR y c (pair (i + i) 0) v) : v = pair (i + i) 0 := by
    obtain ⟨k, hk, e⟩ := Bat hi
    have : ExpR y c (pair (i + i) 0) (pair (i + i) 0) := ⟨pb, hpb, k, by rw [eb]; exact hk, by rw [eb]; exact e, by rw [cb]; exact e⟩
    exact ((P _ _ _ _ h this).2).mp rfl
  have orel {i : 𝔐.N} (hi : i < a) {v : 𝔐.N} (hv : v ∈ D) (h : ExpR y c (pair (i + i + 1) 0) v) : fst v = i + i + 1 := by
    have rl (j : 𝔐.N) (hj : j < a) : ExpR y c (pair (j + j) 0) (pair (j + j) 0) := by
      obtain ⟨k, hk, e⟩ := Bat hj
      exact ⟨pb, hpb, k, by rw [eb]; exact hk, by rw [eb]; exact e, by rw [cb]; exact e⟩
    have h1 := (P _ _ _ _ (rl i hi) h).1.mp (ltf (by rw [fst_pair, fst_pair]; exact lt_succ_self _))
    have h2 : i + i < fst v := by
      refine lt_of_le_of_ne (by have := fle h1; rwa [fst_pair] at this) fun e => ?_
      rw [even hv e.symm] at h1; exact l.irr _ (mD (hbd hi)) h1
    refine le_antisymm ((lt_succ_le _ _).mp ?_) ((succ_le _ _).mpr h2)
    rcases ((succ_le _ _).mpr hi).eq_or_lt with e | e
    · have := hv.1.2; rwa [← e, show i + 1 + (i + 1) = i + i + 1 + 1 by ring] at this
    · have h3 := (P _ _ _ _ h (rl (i + 1) e)).1.mp (ltf (by rw [fst_pair, fst_pair]; exact dbl_lt (lt_succ_self i)))
      have := fle h3
      rw [fst_pair] at this
      refine lt_of_le_of_ne (this.trans_eq (by ring)) fun q => ?_
      rw [even hv (q.trans (show i + i + 1 + 1 = i + 1 + (i + 1) by ring))] at h3
      exact l.irr _ (mD (hbd e)) h3
  -- all exponents of y
  have snd0 {p k : 𝔐.N} (hp : p < len y) (hk : k < len (ent y p)) : ent (ent y p) k = pair (fst (ent (ent y p) k)) 0 := by
    have hd := (bw hp).1.2.1 k hk
    have : snd (ent (ent y p) k) = 0 := by
      rcases (bw hp).2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · obtain ⟨c, -, -, e⟩ := B3 k (hk.trans_le q1); rw [q2 k hk, e, snd_pair]
      · obtain rfl := lt_one (q1 ▸ hk); exact q2
    conv_lhs => rw [hd.1.1, this]
  have half {i j : 𝔐.N} (hj : j < a + a) (e : j = i + i ∨ j = i + i + 1) : i < a := by
    by_contra q
    have := add_le_add (not_lt.mp q) (not_lt.mp q)
    exact absurd hj (not_lt.mpr (this.trans (e.elim (fun e => e.ge) fun e => e ▸ (lt_succ_self _).le)))
  have fsame {p k : 𝔐.N} (hp : p < len y) (hk : k < len (ent y p)) : fst (ent (ent c p) k) = fst (ent (ent y p) k) := by
    have hd := (bw hp).1.2.1 k hk
    have hd' := (F.dom p hp).2.2 k hk
    have r : ExpR y c (ent (ent y p) k) (ent (ent c p) k) := ⟨p, hp, k, hk, rfl, rfl⟩
    rw [snd0 hp hk] at r
    obtain ⟨i, -, e⟩ := parity (fst (ent (ent y p) k))
    have hi := half hd.1.2 e
    rcases e with e | e
    · rw [e] at r ⊢; rw [erel hi r, fst_pair]
    · rw [e] at r ⊢; exact orel hi hd' r
  -- the exponent in block 2i + 1 is the first one there
  have first (i : 𝔐.N) (hi : i < a) : ∃ e, e < c + 1 ∧ (fst e = i + i + 1 ∧ ∀ u, ¬ Less L (pair (i + i + 1) u) e) := by
    obtain ⟨r, hr, r1, r2⟩ := one (dbl_lt hi)
    have r0 : (0 : 𝔐.N) < len (ent y r) := r1 ▸ zero_lt_one'
    refine ⟨ent (ent c r) 0, (lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _)), by rw [fsame hr r0, r2, fst_pair], fun u bad => ?_⟩
    obtain ⟨z, h1, h2, h3⟩ := one_term (pair (i + i + 1) u)
    -- replace it
    obtain ⟨c', c1, c2, c3⟩ := exists_seq (R := fun q x => (q = r ∧ x = z) ∨ (¬ q = r ∧ x = ent c q)) (by bdd [Fn0.ent]) (len y) fun q _ => by
      by_cases e : q = r
      exacts [⟨_, .inl ⟨e, rfl⟩⟩, ⟨_, .inr ⟨e, rfl⟩⟩]
    have cr : ent c' r = z := ((c3 r hr).resolve_right fun q => q.1 rfl).2
    have cn {q : 𝔐.N} (hq : q < len y) (ne : ¬ q = r) : ent c' q = ent c q := ((c3 q hq).resolve_left fun e => ne e.1).2
    have dom (p : 𝔐.N) (hp : p < len y) : IsSeq (ent c' p) ∧ (len (ent c' p) = len (ent y p) ∧ ∀ i, i < len (ent y p) → ent (ent c' p) i ∈ D) := by
      by_cases e : p = r
      · subst e
        rw [cr]
        exact ⟨h1, h2.trans r1.symm, fun k hk => by obtain rfl := lt_one (r1 ▸ hk); rw [h3]; exact mE hi⟩
      · rw [cn hp e]; exact F.dom p hp
    have fs {p k : 𝔐.N} (hp : p < len y) (hk : k < len (ent y p)) : fst (ent (ent c' p) k) = fst (ent (ent y p) k) := by
      by_cases e : p = r
      · subst e
        obtain rfl := lt_one (r1 ▸ hk)
        rw [cr, h3, r2, fst_pair, fst_pair]
      · rw [cn hp e]; exact fsame hp hk
    have rone {p k : 𝔐.N} (hp : p < len y) (hk : k < len (ent y p)) (e : fst (ent (ent y p) k) = i + i + 1) : p = r := by
      have : ent y p = ent y r := by
        rcases (bw hp).2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · obtain ⟨c, -, -, e'⟩ := B3 k (hk.trans_le q1)
          rw [q2 k hk, e', fst_pair] at e; exact absurd e dbl_ne
        · obtain rfl := lt_one (q1 ▸ hk)
          exact seq_ext (bw hp).1.1 (bw hr).1.1 (q1.trans r1.symm) fun i hi => by obtain rfl := lt_one (q1 ▸ hi); rw [snd0 hp hk, e, r2]
      exact (y1.eq_iff o hp hr).mp this
    have X : CopX D L y c' := by
      refine ⟨⟨c1, c2⟩, dom, fun p hp k hk q hq j hj => ?_⟩
      have a1 := fs hp hk; have a2 := fs hq hj
      rcases lt_trichotomy (fst (ent (ent y p) k)) (fst (ent (ent y q) j)) with e | e | e
      · exact iff_of_true (ltf e) (ltf (by rw [a1, a2]; exact e))
      · refine iff_of_false (fun z => ?_) fun z => ?_
        · rw [snd0 hp hk, snd0 hq hj, e] at z
          exact l.irr _ (e ▸ snd0 hp hk ▸ (bw hp).1.2.1 k hk) z
        · have : ent (ent c' p) k = ent (ent c' q) j := by
            by_cases e1 : p = r
            · subst e1
              obtain rfl := lt_one (r1 ▸ hk)
              obtain rfl := rone hq hj (by rw [← e, r2, fst_pair])
              obtain rfl := lt_one (r1 ▸ hj); rfl
            · by_cases e2 : q = r
              · subst e2
                obtain rfl := lt_one (r1 ▸ hj)
                exact absurd (rone hp hk (by rw [e, r2, fst_pair])) e1
              · rw [cn hp e1, cn hq e2]
                exact ((P _ _ _ _ ⟨p, hp, k, hk, rfl, rfl⟩ ⟨q, hq, j, hj, rfl, rfl⟩).2).mp (by rw [snd0 hp hk, snd0 hq hj, e])
          rw [this] at z; exact l.irr _ ((dom q hq).2.2 j hj) z
      · refine iff_of_false (fun z => absurd e (not_lt.mpr (fle z))) fun z => ?_
        have := fle z
        rw [a1, a2] at this; exact absurd e (not_lt.mpr this)
    have br : ¬ pb = r := fun e => by
      subst e
      obtain ⟨c, -, -, e'⟩ := B3 0 (ha' ▸ lt_of_le_of_lt zero_le (lt_succ_self _))
      rw [eb, e'] at r2
      have := congrArg fst r2
      rw [fst_pair, fst_pair] at this; exact dbl_ne this
    refine mc c' ((X.form l y1 hpb eb ((cn hpb br).trans cb)).cop l y1 hB) r hr ?_
    rw [cr]
    exact (lexS_one h2 ((F.dom r hr).2.1.trans r1)).mpr (by rw [h3]; exact bad)
  -- it shows the final approximation
  refine ⟨c + 1, fun i hi => ?_⟩
  obtain ⟨e, ec, e1, e2⟩ := first i hi
  have top (u : 𝔐.N) : g (i + i + 1) u ≤ g (i + i + 1) (snd e) := not_lt.mp fun q => e2 u (mem_relSet.mpr (.inr ⟨by rw [fst_pair, e1], .inl (by rw [fst_pair, snd_pair, e1]; exact q)⟩))
  refine ⟨g (i + i + 1) (snd e), ((G.le _ _).trans (snd_le _)).trans_lt ec, fun w => ?_⟩
  set Y := g (i + i + 1) (snd e) with hY
  have E : g (i + i + 1) (snd e + (Y + 1 + w)) = Y := le_antisymm (top _) (G.mono le_self_add)
  have := G.ok (i + i + 1) (snd e + (Y + 1 + w))
  rw [E] at this
  rcases this with q | q
  · exact absurd q ((lt_succ_self Y).trans_le (le_self_add.trans le_add_self)).ne
  · exact q w ((lt_succ_le _ _).mpr (le_add_self.trans le_add_self)) i ((lt_succ_le _ _).mpr (le_self_add.trans le_self_add)) rfl

end LogicUnity.CrossRepo.WeakBase

import LogicUnity.CrossRepo.RoadWeakBaseMifFun
import LogicUnity.CrossRepo.RoadWeakBaseNamSbd

/-!
# WEAK BASE: one infinite order whose first ω elements are given as a sequence

Along all well-orders together, one function to the least copies of all closed patterns is ACA₀ (`ca_iff_closD`), and so is one function to the lists of all minimal copies (`lisF_iff`). For a single order this asks exactly for its first ω elements:

* `FstF D' L`: one function of the model gives for each m the first m elements of (D', L), as a tuple. `fst_of_enum`: it is enough that a function enumerates an initial part of the order in increasing order.
* **`lea_iff_fst`**: a linear order has `FstF` iff one function gives the least copy of every closed pattern.
* **`lis_iff_fst`**: the same with one function that gives, for every pattern, closed or not, the list of all its minimal copies; here the order is good (every occurring length has a least tuple; well-orders are) and has increasing m-tuples for all m.

So for an infinite well-order whose first ω elements are given as a sequence RCA₀ is enough. The least copies are the canonical copies with the seed i replaced by the element number i.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Hnd
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Clr LogicUnity.CrossRepo.WeakBase.Mif
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **The first ω elements are given**: one function gives for each m the least increasing m-tuple. -/
def FstF (D' L : Set 𝔐.N) : Prop := ∃ F, ∃ f : IsFun F, ∀ m, LeastTup D' L m (f.val m)
/-- One function gives the least copy of every closed pattern along (D', L). -/
def LeaF (D' L : Set 𝔐.N) : Prop := ∃ G, ∃ g : IsFun G, ∀ E, AxD E → LeaD D' L E (g.val E)
/-- One function gives for every pattern the list of all its minimal copies along (D', L). -/
def MinL (D' L : Set 𝔐.N) : Prop := ∃ G, ∃ g : IsFun G, ∀ D, 0 < fst D → LisD D' L D (g.val D)

section
variable {D' L : Set 𝔐.N} (l : Lin D' L)
include l

/-- **The first elements are below the entries of every tuple.** -/
theorem le_first {m k e t : 𝔐.N} (h : LeastTup D' L m e) (T : Tup D' L k t) (km : k ≤ m) : ∀ i, i < k → ¬ Less L (ent t i) (ent e i) := by
  intro i hi q
  have im := hi.trans_le km
  -- the entries of t up to i would be entries of e before the place i
  have all (j : 𝔐.N) (hj : j < i + 1) : ∃ j', j' < i ∧ ent e j' = ent t j := by
    have ji := (lt_succ_le _ _).mp hj
    have jk := ji.trans_lt hi
    refine h.ini l im (T.dom j jk) ?_
    rcases ji.eq_or_lt with rfl | r
    · exact q
    · exact l.tr _ _ _ (T.dom j jk) (T.dom i hi) (h.1.dom i im) (T.inc i hi j r) q
  obtain ⟨j', h1, h2⟩ := all i (lt_succ_self i)
  exact absurd h1 (not_lt.mpr (idx l T h.1 ((succ_le _ _).mpr hi) (fun j hj => by obtain ⟨j', a, b⟩ := all j hj; exact ⟨j', a.trans im, b⟩) i (lt_succ_self i) j' (h1.trans im) h2))

/-- A least tuple begins with the shorter least tuples. -/
theorem least_begin {m k e e' : 𝔐.N} (h : LeastTup D' L m e) (h' : LeastTup D' L k e') (km : k ≤ m) : ∀ i, i < k → ent e i = ent e' i := by
  intro i hi
  obtain ⟨c, c1, c2, c3⟩ := seq_fn (g := fun i => ent e i) (.ent (.const e) (.var 0)) k
  have T : Tup D' L k c := ⟨c1, c2, fun i hi => by rw [c3 i hi]; exact h.1.dom i (hi.trans_le km), fun i hi j hj => by rw [c3 i hi, c3 j (hj.trans hi)]; exact h.1.inc i (hi.trans_le km) j hj⟩
  rcases l.tot _ _ (h.1.dom i (hi.trans_le km)) (h'.1.dom i hi) with q | q | q
  · exact absurd (by rw [c3 i hi]; exact q) (h'.2 c T i hi)
  · exact q
  · exact absurd q (le_first l h h'.1 km i hi)

/-- An increasing enumeration of an initial part of the order is enough. -/
theorem fst_of_enum {H : Set 𝔐.N} (h : IsFun H) (h1 : ∀ i, h.val i ∈ D') (h2 : ∀ i j, j < i → Less L (h.val j) (h.val i)) (h3 : ∀ i u, u ∈ D' → Less L u (h.val i) → ∃ j, h.val j = u) : FstF D' L := by
  obtain ⟨F, f, hf⟩ := uniformize (𝔐 := 𝔐) (R := fun m e => IsSeq e ∧ (len e = m ∧ ∀ i, i < m → h.val i = ent e i)) (Sig0.sig1 (by bdd [h.graph, Fn0.isSeq, Fn0.len, Fn0.ent])) fun m =>
    exists_seq (R := fun i x => h.val i = x) (by bdd [h.graph]) m fun i _ => ⟨_, rfl⟩
  refine ⟨F, f, fun m => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hf m
  have T : Tup D' L m (f.val m) := ⟨e1, e2, fun i hi => e3 i hi ▸ h1 i, fun i hi j hj => by rw [← e3 i hi, ← e3 j (hj.trans hi)]; exact h2 i j hj⟩
  refine ⟨T, fun e' T' i hi q => ?_⟩
  -- the entries of e' up to i would be values before i
  have mono {i j : 𝔐.N} (q : Less L (h.val j) (h.val i)) : j < i := by
    rcases lt_trichotomy j i with r | rfl | r
    · exact r
    · exact absurd q (l.irr _ (h1 _))
    · exact absurd q (l.asymm (h1 _) (h1 _) (h2 _ _ r))
  have all (j : 𝔐.N) (hj : j < i + 1) : ∃ j', j' < i ∧ ent (f.val m) j' = ent e' j := by
    have ji := (lt_succ_le _ _).mp hj
    have jm := ji.trans_lt hi
    have q' : Less L (ent e' j) (ent (f.val m) i) := by
      rcases ji.eq_or_lt with rfl | r
      · exact q
      · exact l.tr _ _ _ (T'.dom j jm) (T'.dom i hi) (T.dom i hi) (T'.inc i hi j r) q
    rw [← e3 i hi] at q'
    obtain ⟨j', r⟩ := h3 i _ (T'.dom j jm) q'
    rw [← r] at q'
    have := mono q'
    exact ⟨j', this, by rw [← e3 j' (this.trans hi)]; exact r⟩
  obtain ⟨j', r1, r2⟩ := all i (lt_succ_self i)
  exact absurd r1 (not_lt.mpr (idx l T' T ((succ_le _ _).mpr hi) (fun j hj => by obtain ⟨j', a, b⟩ := all j hj; exact ⟨j', a.trans hi, b⟩) i (lt_succ_self i) j' (r1.trans hi) r2))

omit l in
theorem fst_inf (H : FstF D' L) : InfO D' L := fun m => by obtain ⟨_, f, h⟩ := H; exact ⟨_, (h m).1⟩
omit l in
theorem fst_good (H : FstF D' L) : GoodO D' L := fun m _ _ => by obtain ⟨_, f, h⟩ := H; exact ⟨_, h m⟩

/-- **The first ω elements give all least copies by one function.** -/
theorem lea_of_fst (H : FstF D' L) : LeaF D' L := by
  have G := fst_good H
  have I := fst_inf H
  obtain ⟨F, f, hf⟩ := H
  -- h i is the element number i
  obtain ⟨K, h, hh⟩ := uniformize (𝔐 := 𝔐) (R := fun i x => ∃ e, f.val (i + 1) = e ∧ ent e i = x) (Sig1.mk (R := fun v e => f.val (v 0 + 1) = e ∧ ent e (v 0) = v 1) (by bdd [f.graph, Fn0.ent])) fun i => ⟨_, _, rfl, rfl⟩
  have at' {m i : 𝔐.N} (hi : i < m) : h.val i = ent (f.val m) i := by
    obtain ⟨_, rfl, e⟩ := hh i
    rw [← e]; exact (least_begin l (hf m) (hf (i + 1)) ((succ_le _ _).mpr hi) i (lt_succ_self i)).symm
  let S (i x : 𝔐.N) : Prop := h.val i = x
  have hS : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => S (v 0) (v 1) := by simp only [S]; bdd [h.graph]
  have P : PI (NLt 𝔐) L S := by
    rintro i _ j _ rfl rfl
    have hi : i < i + j + 1 := (lt_succ_le _ _).mpr le_self_add
    have hj : j < i + j + 1 := (lt_succ_le _ _).mpr le_add_self
    rw [at' hi, at' hj]
    exact ⟨nlt.trans ((hf _).1.lt_iff l hi hj).symm, ((hf _).1.eq_iff l hi hj).symm⟩
  have hN := Fn0.seqR (Fn0.tr (S := S) (M := fun i j => i = j) hS (by bdd) (.var (𝔐 := 𝔐) (0 : Fin 2)) (.var 1)) (.var (𝔐 := 𝔐) (0 : Fin 2)) (.var 1)
  have PN := (P.term eq_PI).seq
  -- the canonical copy, renamed
  let R (E e y : 𝔐.N) : Prop := IsSeq y ∧ (len y = fst E ∧ ∀ p, p < fst E → NR S (fun i j => i = j) (ent e p) (ent y p))
  have hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2) := by simp only [R, NR]; bdd [hN.app2, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst]
  have lea {E e y : 𝔐.N} (A : AxD E) (he : Can E e) (hy : LeaD D' L E y) : R E e y := by
    refine ⟨hy.1.1.seq, hy.1.1.len, fun p hp => ?_⟩
    refine (can_ren l A he hy (hf (e + 1)) (fun q s hq hs => hs.lt.trans_le (add_le_add_left (ent_le _ _) 1)) p hp).mono ?_ fun _ _ h => h
    rintro s x ⟨h1, h2⟩; exact (at' h1).trans h2
  have ex {E : 𝔐.N} (A : AxD E) : ∃ y, LeaD D' L E y := by
    obtain ⟨m, hm, -⟩ := sdN_ex E
    obtain ⟨c, hc⟩ := (occ_names l A hm).mpr (I m); exact least_of_good l G A hc
  obtain ⟨Y, g, hg⟩ := uniformize (𝔐 := 𝔐) (R := fun E y => ∃ e, AxD E → Can E e ∧ R E e y) (Sig1.mk (R := fun v e => AxD (v 0) → Can (v 0) e ∧ R (v 0) e (v 1)) (by bdd [sig_axD, sig_can, hR.app3])) fun E => by
    by_cases A : AxD E
    · obtain ⟨e, he⟩ := can_ex A; obtain ⟨y, hy⟩ := ex A; exact ⟨y, e, fun _ => ⟨he, lea A he hy⟩⟩
    · exact ⟨0, 0, fun h => absurd h A⟩
  refine ⟨Y, g, fun E A => ?_⟩
  obtain ⟨e, h⟩ := hg E
  obtain ⟨he, r1, r2, r3⟩ := h A
  obtain ⟨y, hy⟩ := ex A
  obtain ⟨s1, s2, s3⟩ := lea A he hy
  have : g.val E = y := seq_ext r1 s1 (r2.trans s2.symm) fun p hp => (PN _ _ _ _ (r3 p (r2 ▸ hp)) (s3 p (r2 ▸ hp))).2.mp rfl
  rw [this]; exact hy

/-- The least copies of the patterns 0, 1, m seeds show the first m elements. -/
theorem fst_of_lea (H : LeaF D' L) : FstF D' L := by
  have l₀ := nlt_lin (𝔐 := 𝔐)
  obtain ⟨G, g, hg⟩ := H
  let Q (m i y E c : 𝔐.N) : Prop := (IsSeq i ∧ (len i = m ∧ ∀ j, j < m → ent i j = j)) ∧ (Flat m i y ∧ (AxD E ∧ (CopD Set.univ (NLt 𝔐) E y ∧ g.val E = c)))
  have hQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (fst (v 1)) (fst (snd (v 1))) (fst (snd (snd (v 1)))) (snd (snd (snd (v 1)))) := by
    simp only [Q]
    refine .and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))
    · bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst]
    · exact sig_flat (.var 0) (.fst (.var 1)) (.fst (.snd (.var 1)))
    · exact sig_axD (.fst (.snd (.snd (.var 1))))
    · exact sig_copD l₀ (.fst (.snd (.snd (.var 1)))) (.fst (.snd (.var 1)))
    · exact g.graph (.fst (.snd (.snd (.var 1)))) (.snd (.snd (.snd (.var 1))))
  have key {m i y E c : 𝔐.N} (h : Q m i y E c) : ∃ e, LeastTup D' L m e ∧ Flat m e c := by
    obtain ⟨⟨i1, i2, i3⟩, hy, A, hE, rfl⟩ := h
    have hi : Tup Set.univ (NLt 𝔐) m i := ⟨i1, i2, fun _ _ => trivial, fun j hj j' hj' => nlt.mpr (by rw [i3 j hj, i3 j' (hj'.trans hj)]; exact hj')⟩
    obtain ⟨p1, p2⟩ := hg E A
    obtain ⟨e, he, fe⟩ := cop_flat l₀ l hi hy ((copD_iff hE).mp p1)
    have ln : fst E = m + 1 + 1 := hE.1.len.symm.trans hy.2.1
    refine ⟨e, ⟨he, fun e' he' j hj lt => ?_⟩, fe⟩
    obtain ⟨c', hc'⟩ := flat_ex m e'
    exact p2 c' ((copD_iff hE).mpr (flat_cop l₀ l hi he' hy hc')) (j + 1 + 1) (ln ▸ add_lt_add_left (add_lt_add_left hj 1) 1) ((seedAt_lt (hc'.seed hj) (fe.seed hj)).mpr lt)
  obtain ⟨F, f, hf⟩ := uniformize (𝔐 := 𝔐) (R := fun m e => ∃ w, Q m (fst w) (fst (snd w)) (fst (snd (snd w))) (snd (snd (snd w))) ∧ ((IsSeq e ∧ len e = m) ∧ Flat m e (snd (snd (snd w)))))
    (Sig1.mk (R := fun v w => Q (v 0) (fst w) (fst (snd w)) (fst (snd (snd w))) (snd (snd (snd w))) ∧ ((IsSeq (v 1) ∧ len (v 1) = v 0) ∧ Flat (v 0) (v 1) (snd (snd (snd w))))) (.and (hQ.app2 (P := fun m w => Q m (fst w) (fst (snd w)) (fst (snd (snd w))) (snd (snd (snd w)))) (.var 1) (.var 0)) (by bdd [sig_flat, Fn0.isSeq, Fn0.len, Fn0.fst, Fn0.snd]))) fun m => by
      obtain ⟨i, i1, i2, i3⟩ := seq_fn (g := fun i : 𝔐.N => i) (.var 0) m
      have hi : Tup Set.univ (NLt 𝔐) m i := ⟨i1, i2, fun _ _ => trivial, fun j hj j' hj' => nlt.mpr (by rw [i3 j hj, i3 j' (hj'.trans hj)]; exact hj')⟩
      obtain ⟨y, hy⟩ := flat_ex m i
      obtain ⟨E, ⟨A, hE⟩, -⟩ := ax_of_closed l₀ (flat_pat hi hy)
      have q : Q m i y E (g.val E) := ⟨⟨i1, i2, i3⟩, hy, A, hE, rfl⟩
      obtain ⟨e, h1, h2⟩ := key q
      exact ⟨e, pair i (pair y (pair E (g.val E))), by simp only [fst_pair, snd_pair]; exact ⟨q, ⟨h1.1.seq, h1.1.len⟩, h2⟩⟩
  refine ⟨F, f, fun m => ?_⟩
  obtain ⟨w, q, ⟨h1, h2⟩, h3⟩ := hf m
  obtain ⟨e, k1, k2⟩ := key q
  have : f.val m = e := seq_ext h1 k1.1.seq (h2.trans k1.1.len.symm) fun i hi => (h3.seed (h2 ▸ hi)).uniq (k2.seed (h2 ▸ hi))
  rw [this]; exact k1

/-- **Along one infinite linear order: one function to all least copies iff the first ω elements are given.** -/
theorem lea_iff_fst : LeaF D' L ↔ FstF D' L := ⟨fst_of_lea l, lea_of_fst l⟩

/-- **The first ω elements give the lists of the minimal copies of all patterns by one function.** -/
theorem lis_of_fst (H : FstF D' L) : MinL D' L := by
  have Go := fst_good H
  have I := fst_inf H
  obtain ⟨Λ, lf, hl⟩ := lea_of_fst l H
  obtain ⟨Γ, g, hg, J, j, h⟩ := idx_ex 𝔐
  -- the part at the places s of the least copy of E, for the pair (E, s)
  obtain ⟨K, k, hk⟩ := uniformize (𝔐 := 𝔐) (R := fun z d => ∃ y, lf.val (fst z) = y ∧ Pck (len (snd z)) (snd z) y d) (Sig1.mk (R := fun v y => lf.val (fst (v 0)) = y ∧ Pck (len (snd (v 0))) (snd (v 0)) y (v 1)) (by unfold Pck; bdd [lf.graph, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd])) fun z => by
    obtain ⟨d, hd⟩ := pck_ex (len (snd z)) (snd z) (lf.val (fst z)); exact ⟨d, _, rfl, hd⟩
  obtain ⟨F, f, hf⟩ := uniformize (𝔐 := 𝔐) (R := fun D s => ∃ w, j.val D = w ∧ (len s = len w ∧ ∀ i, i < len w → k.val (ent w i) = ent s i)) (Sig1.mk (R := fun v w => j.val (v 0) = w ∧ (len (v 1) = len w ∧ ∀ i, i < len w → k.val (ent w i) = ent (v 1) i)) (by bdd [j.graph, k.graph, Fn0.len, Fn0.ent])) fun D => by
    obtain ⟨s, -, s2, s3⟩ := exists_seq (R := fun i x => k.val (ent (j.val D) i) = x) (by bdd [k.graph, Fn0.ent]) (len (j.val D)) fun i _ => ⟨_, rfl⟩
    exact ⟨s, _, rfl, s2, s3⟩
  refine ⟨F, f, fun D n0 d => ?_⟩
  obtain ⟨b, B, h⟩ := h D n0
  obtain ⟨_, rfl, f1, f2⟩ := hf D
  rw [idx_ok hg l Go I n0 B h d, f1]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [← f2 i hi]
  have q := (h _).mp ⟨i, hi, rfl⟩
  have e1 := hl _ q.1.2.1.1
  obtain ⟨_, rfl, e2⟩ := hk (ent (j.val D) i)
  rw [q.1.2.1.2.1.2.2.1] at e2
  refine ⟨fun r => ⟨_, e1, r ▸ e2⟩, fun ⟨y, h1, h2⟩ => ?_⟩
  obtain rfl := LeaD.uniq l e1 h1
  exact seq_ext e2.1 h2.1 (e2.2.1.trans h2.2.1.symm) fun p hp => (e2.2.2 p (e2.2.1 ▸ hp)).trans (h2.2.2 p (e2.2.1 ▸ hp)).symm

/-- The first entry of the list for a closed pattern is its least copy. -/
theorem lea_of_lis (Go : GoodO D' L) (I : InfO D' L) (H : MinL D' L) : LeaF D' L := by
  obtain ⟨F, f, hf⟩ := H
  obtain ⟨K, k, hk⟩ := uniformize (𝔐 := 𝔐) (R := fun D y => ∃ s, f.val D = s ∧ ent s 0 = y) (Sig1.mk (R := fun v s => f.val (v 0) = s ∧ ent s 0 = v 1) (by bdd [f.graph, Fn0.ent])) fun D => ⟨_, _, rfl, rfl⟩
  refine ⟨K, k, fun E A => ?_⟩
  obtain ⟨m, hm, -⟩ := sdN_ex E
  obtain ⟨c, hc⟩ := (occ_names l A hm).mpr (I m)
  obtain ⟨d, hd⟩ := least_of_good l Go A hc
  -- the least copy is minimal, and the only minimal copy
  have only {d' : 𝔐.N} (h : MinD D' L E d') : d' = d := (h.2 d hd.1 fun p hp => hd.2 d' h.1 p hp).symm
  have o := names_lin l
  have md : MinD D' L E d := ⟨hd.1, fun c' h' le => seq_ext h'.1.seq hd.1.1.seq (h'.1.len.trans hd.1.1.len.symm) fun p hp => by
    have hp := h'.1.len ▸ hp
    rcases o.tot _ _ (h'.1.dom p hp) (hd.1.1.dom p hp) with q | q | q
    exacts [absurd q (hd.2 c' h' p hp), q, absurd q (le p hp)]⟩
  obtain ⟨i, hi, -⟩ := (hf E A.1.1 d).mpr md
  obtain ⟨_, rfl, e⟩ := hk E
  rw [only ((hf E A.1.1 _).mp ⟨0, zero_le.trans_lt hi, e⟩)]; exact hd

/-- **Along one infinite good order: one function to the lists of all minimal copies iff the first ω elements are given.** -/
theorem lis_iff_fst (Go : GoodO D' L) (I : InfO D' L) : MinL D' L ↔ FstF D' L := ⟨fun H => fst_of_lea l (lea_of_lis l Go I H), lis_of_fst l⟩
end

end LogicUnity.CrossRepo.WeakBase.Hnd
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.lea_iff_fst
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.lis_iff_fst
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.fst_of_enum

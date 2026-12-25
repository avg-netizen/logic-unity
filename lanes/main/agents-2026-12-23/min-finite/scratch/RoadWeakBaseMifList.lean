import LogicUnity.CrossRepo.RoadWeakBaseClrAny
import LogicUnity.CrossRepo.RoadWeakBaseClrSee
import LogicUnity.CrossRepo.RoadWeakBaseCltGood

/-!
# WEAK BASE: each pattern has finitely many minimal copies, in every model of RCA₀

D is any table of relations on n > 0 places, closed or not; copies are `CopD`, minimal copies `MinD`.

* **`min_list`**: along every good order, so along every well-order, there is a coded list of all minimal copies of D. Its length is at most b for every b with `Bnd n b`; b depends on n only, not on the pattern or the order.
* `good_iff_min`: along a linear order every pattern with a copy has a minimal copy iff the order is good.

The proof. A minimal copy is a part of the least copy of a closed pattern E, at places s, with (E, s) < b (`min_pick`): below it there is such a part, and by minimality it is this part. To collect the least copies of all E < b no collection principle beyond RCA₀ is needed:
they are the canonical copies along ω, renamed by one least increasing tuple of the order, the longest that is needed (`top_tup`, `ren_lea`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Mif
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Clr
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Minimal copies are picks -/

section
variable {G : Set 𝔐.N} {g : IsFun G} (hg : ∀ E s, AxD E → ∃ e, Can E e ∧ LeaD Set.univ (NLt 𝔐) E e ∧ Pck (len s) s e (g.val (pair E s)))
variable {D' L : Set 𝔐.N} (l : Lin D' L) (lea : ∀ E, AxD E → (∃ c, CopD D' L E c) → ∃ d, LeaD D' L E d) {D b : 𝔐.N} (n0 : 0 < fst D) (B : Bnd (fst D) b)
include hg l lea n0 B

/-- **Each minimal copy is the part of a least copy that belongs to a minimal pick.** -/
theorem min_pick {d : 𝔐.N} (h : MinD D' L D d) : ∃ E s y, Bst g {E | AxD E ∧ ∃ c, CopD D' L E c} D b (pair E s) ∧ LeaD D' L E y ∧ Pck (fst D) s y d := by
  have o := names_lin l
  obtain ⟨E, s, bd, A, s1, s2, s3, y, d0, k1, k2, k3, k4⟩ := low_ex l n0 B h.1
  obtain rfl := h.2 d0 k3 k4
  obtain ⟨z, hz⟩ := lea E A ⟨y, k1⟩
  obtain ⟨r, hr⟩ := pck_ex (fst D) s z
  obtain rfl := h.2 r (pick_copy l l k1 hz.1 s3 k2 hr k3) fun p hp => by rw [k2.2.2 p hp, hr.2.2 p hp]; exact hz.2 y k1 _ (s3 p hp)
  obtain ⟨e, -, e1, e2⟩ := hg E s A
  refine ⟨E, s, z, ⟨⟨bd, ⟨by rwa [fst_pair], by rw [fst_pair, snd_pair]; exact ⟨rfl, s1, s2, s3⟩, pick_copy l nlt_lin k1 e1.1 s3 k2 (s2 ▸ e2) k3⟩, by rw [fst_pair]; exact ⟨A, y, k1⟩⟩, fun z' h1 h2 h3 h4 => ?_⟩, hz, hr⟩
  obtain ⟨E', s', rfl⟩ : ∃ E' s', z' = pair E' s' := ⟨_, _, h2.2.1.1⟩
  obtain ⟨-, ⟨-, -, t2, t3⟩, c⟩ := h2
  rw [fst_pair] at h3 t3; rw [snd_pair] at t2 t3
  obtain ⟨y', hy'⟩ := lea E' h3.1 h3.2
  obtain ⟨d', hd'⟩ := pck_ex (fst D) s' y'
  obtain ⟨e', -, e1', e2'⟩ := hg E' s' h3.1
  have c' : CopD D' L D d' := pick_copy nlt_lin l e1'.1 hy'.1 t3 (t2 ▸ e2') hd' c
  obtain rfl := h.2 d' c' ((bl_tr hg l h3.1 A ⟨t2, t3⟩ ⟨s2, s3⟩ hy' hz hd' hr).mp h4)
  exact (bl_tr hg l A h3.1 ⟨s2, s3⟩ ⟨t2, t3⟩ hz hy' hr hd').mpr fun p hp => o.irr _ (c'.1.dom p hp)

theorem min_iff_pick {d : 𝔐.N} : MinD D' L D d ↔ ∃ E s y, Bst g {E | AxD E ∧ ∃ c, CopD D' L E c} D b (pair E s) ∧ LeaD D' L E y ∧ Pck (fst D) s y d :=
  ⟨min_pick hg l lea n0 B, fun ⟨_, _, _, h1, h2, h3⟩ => bst_min hg l lea n0 B h1 h2 h3⟩
end

/-! ### One tuple for all least copies -/

/-- The seeds of the canonical copy are smaller than the number of seeds. -/
theorem seed_lt {D x m e p s : 𝔐.N} (A : AxD D) (hx : Can D x) (he : SdL D m e) (hp : p < fst D) (h : SeedAt s (ent x p)) : s < m := by
  obtain ⟨j, hj, e'⟩ := (he.iff p).mpr ⟨hp, hx.1.sdp hp h (A.2.one p hp)⟩
  have := can_seed A hx he j hj; rw [e'] at this
  exact this.uniq h ▸ hj
theorem sdL_le {D m e : 𝔐.N} (he : SdL D m e) : m ≤ fst D :=
  inj_le (r := e) (fun i hi => ((he.iff _).mp ⟨i, hi, rfl⟩).1) fun _ hi _ hj q => (he.1.eq_iff nlt_lin hi hj).mp q

/-- A least increasing tuple that is as long as any increasing tuple with at most b entries. -/
theorem top_tup {D' L : Set 𝔐.N} (l : Lin D' L) (G : GoodO D' L) (b : 𝔐.N) : ∃ M t, LeastTup D' L M t ∧ ∀ m, m ≤ b → (∃ e, Tup D' L m e) → m ≤ M := by
  by_cases h : ∃ e, Tup D' L b e
  · obtain ⟨e, he⟩ := h; obtain ⟨t, ht⟩ := G b e he; exact ⟨b, t, ht, fun m hm _ => hm⟩
  · obtain ⟨k, hk, mk⟩ := pi_least (P := fun m => ∀ e, ¬ Tup D' L m e) (Pi1.mk (R := fun v e => ¬ Tup D' L (v 0) e) (by bdd [Fn0.tup l])) (a := b) fun e he => h ⟨e, he⟩
    rcases zero_or_succ k with rfl | ⟨j, rfl⟩
    · exact absurd ⟨isSeq_zero, len_zero, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd hi (not_lt_zero i)⟩ (hk 0)
    · obtain ⟨e, he⟩ : ∃ e, Tup D' L j e := by by_contra c; exact mk j (lt_succ_self _) fun e he => c ⟨e, he⟩
      obtain ⟨t, ht⟩ := G j e he
      refine ⟨j, t, ht, fun m _ ⟨e', he'⟩ => not_lt.mp fun c => ?_⟩
      obtain ⟨e2, h2⟩ := More.tup_cut he' ((succ_le _ _).mpr c)
      exact hk e2 h2

/-- y is the canonical copy e of E with the seeds replaced by the entries of t. -/
def Ren (t M E e y : 𝔐.N) : Prop := IsSeq y ∧ (len y = fst E ∧ ∀ p, p < fst E → NR (EnR t M) (fun i j => i = j) (ent e p) (ent y p))
theorem sig_ren (t M : 𝔐.N) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Ren t M (v 0) (v 1) (v 2) := by
  have h := Fn0.seqR (Fn0.tr (S := EnR t M) (M := fun i j => i = j) (by unfold EnR; bdd [Fn0.ent]) (by bdd) (.var (𝔐 := 𝔐) (0 : Fin 2)) (.var 1)) (.var (𝔐 := 𝔐) (0 : Fin 2)) (.var 1)
  unfold Ren NR; bdd [h.app2, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst]

/-- **The least copies are the renamed canonical copies**, a bounded condition. -/
theorem ren_lea {D' L : Set 𝔐.N} (l : Lin D' L) (G : GoodO D' L) {E e M t y : 𝔐.N} (A : AxD E) (he : Can E e) (T : LeastTup D' L M t) (hm : ∀ p s, p < fst E → SeedAt s (ent e p) → s < M) (oc : ∃ c, CopD D' L E c) :
    Ren t M E e y ↔ LeaD D' L E y := by
  have mk {d : 𝔐.N} (hd : LeaD D' L E d) : Ren t M E e d := ⟨hd.1.1.seq, hd.1.1.len, can_ren l A he hd T hm⟩
  refine ⟨fun h => ?_, mk⟩
  obtain ⟨c, hc⟩ := oc
  obtain ⟨d, hd⟩ := least_of_good l G A hc
  have h' := mk hd
  have e' : y = d := seq_ext h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun p hp => (((enR_PI l T.1).term eq_PI).seq _ _ _ _ (h.2.2 p (h.2.1 ▸ hp)) (h'.2.2 p (h.2.1 ▸ hp))).2.mp rfl
  exact e' ▸ hd

/-! ### The search with bounds -/

section
variable {G : Set 𝔐.N} (g : IsFun G)
/-- `Bst` with a bound B for the values of g. -/
def BstB (O : Set 𝔐.N) (B D b z : 𝔐.N) : Prop := (z < b ∧ (GdB g B D z ∧ fst z ∈ O)) ∧ ∀ z', z' < b → GdB g B D z' → fst z' ∈ O → BlB g B (fst D) z' z → BlB g B (fst D) z z'
theorem bstB_iff {O : Set 𝔐.N} {B D b z : 𝔐.N} (hB : ∀ z, z < b → g.val z < B) : BstB g O B D b z ↔ Bst g O D b z := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, (gd_iff g (hB z h1)).mp h2, h3⟩, fun z' a b c d => (bl_iff g (hB z h1) (hB z' a)).mp (h4 z' a ((gd_iff g (hB z' a)).mpr b) c ((bl_iff g (hB z' a) (hB z h1)).mpr d))⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, (gd_iff g (hB z h1)).mpr h2, h3⟩, fun z' a b c d => (bl_iff g (hB z h1) (hB z' a)).mpr (h4 z' a ((gd_iff g (hB z' a)).mp b) c ((bl_iff g (hB z' a) (hB z h1)).mp d))⟩
theorem sig_bstB {O : Set 𝔐.N} (hO : O ∈ 𝔐.sets) {m : ℕ} {a b c d : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => BstB g O (a v) (b v) (c v) (d v) := by
  refine Sig0.app4 (P := BstB g O) ?_ ha hb hc hd
  unfold BstB; bdd [sig_gd g, sig_bl g, Fn0.memF hO, Fn0.fst]
end

/-! ### The list -/

/-- s is a list of all minimal copies of D. -/
def LisD (D' L : Set 𝔐.N) (D s : 𝔐.N) : Prop := ∀ d, (∃ i, i < len s ∧ ent s i = d) ↔ MinD D' L D d

/-- **Along every good order each pattern has only finitely many minimal copies**: there is a coded list s of them. It has at most b entries, where b depends on the number of places only. -/
theorem min_list {D' L : Set 𝔐.N} (l : Lin D' L) (G : GoodO D' L) {D b : 𝔐.N} (n0 : 0 < fst D) (Bn : Bnd (fst D) b) : ∃ s, IsSeq s ∧ len s ≤ b ∧ LisD D' L D s := by
  obtain ⟨Γ, g, hg⟩ := pick_fun 𝔐
  have lea (E : 𝔐.N) (A : AxD E) (h : ∃ c, CopD D' L E c) : ∃ d, LeaD D' L E d := h.elim fun _ h => least_of_good l G A h
  obtain ⟨B, hB⟩ := val_bd g b
  obtain ⟨M, t, T, top⟩ := top_tup l G b
  set O : Set 𝔐.N := {E | AxD E ∧ ∃ c, CopD D' L E c}
  have hO : O ∈ 𝔐.sets := More.occ_set l
  -- the seeds of the small patterns that occur are below M
  have sd {E e : 𝔐.N} (hE : E < b) (oc : E ∈ O) (he : Can E e) (p s : 𝔐.N) (hp : p < fst E) (h : SeedAt s (ent e p)) : s < M := by
    obtain ⟨m, ⟨q, hq⟩, -⟩ := sdN_ex E
    exact (seed_lt oc.1 he hq hp h).trans_le (top m ((sdL_le hq).trans ((fst_le E).trans hE.le)) ((occ_names l oc.1 ⟨q, hq⟩).mp oc.2))
  have fz {z : 𝔐.N} (h : z < b) : fst z < b := (fst_le z).trans_lt h
  -- w = (e, y, d): the canonical copy, the least copy and the part
  let W (z w : 𝔐.N) : Prop := Can (fst z) (fst w) ∧ (Ren t M (fst z) (fst w) (fst (snd w)) ∧ Pck (fst D) (snd z) (fst (snd w)) (snd (snd w)))
  have hW : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => W (v 0) (v 1) := by unfold W Pck; bdd [sig_can, (sig_ren t M).app3, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
  have W_iff {z d : 𝔐.N} (hz : z < b) (oc : fst z ∈ O) : (∃ w, W z w ∧ snd (snd w) = d) ↔ ∃ y, LeaD D' L (fst z) y ∧ Pck (fst D) (snd z) y d := by
    constructor
    · rintro ⟨w, ⟨w1, w2, w3⟩, rfl⟩; exact ⟨_, (ren_lea l G oc.1 w1 T (sd (fz hz) oc w1) oc.2).mp w2, w3⟩
    · rintro ⟨y, h1, h2⟩
      obtain ⟨e, he⟩ := can_ex oc.1
      exact ⟨pair e (pair y d), by simp only [W, fst_pair, snd_pair]; exact ⟨he, (ren_lea l G oc.1 he T (sd (fz hz) oc he) oc.2).mpr h1, h2⟩, by rw [snd_pair, snd_pair]⟩
  have W_uniq {z w w' : 𝔐.N} (hz : z < b) (oc : fst z ∈ O) (h : W z w) (h' : W z w') : snd (snd w) = snd (snd w') := by
    obtain ⟨y, a1, a2⟩ := (W_iff hz oc).mp ⟨w, h, rfl⟩
    obtain ⟨y', b1, b2⟩ := (W_iff hz oc).mp ⟨w', h', rfl⟩
    obtain rfl := LeaD.uniq l a1 b1
    exact seq_ext a2.1 b2.1 (a2.2.1.trans b2.2.1.symm) fun p hp => (a2.2.2 p (a2.2.1 ▸ hp)).trans (b2.2.2 p (a2.2.1 ▸ hp)).symm
  obtain ⟨Y, hY⟩ := bounding (R := fun z w => fst z ∈ O → W z w) (Sig0.sig1 (by bdd [Fn0.memF hO, hW.app2, Fn0.fst])) b fun z hz => by
    by_cases oc : fst z ∈ O
    · obtain ⟨y, hy⟩ := lea _ oc.1 oc.2
      obtain ⟨d, hd⟩ := pck_ex (fst D) (snd z) y
      obtain ⟨w, h, -⟩ := (W_iff hz oc).mpr ⟨y, hy, hd⟩; exact ⟨w, fun _ => h⟩
    · exact ⟨0, fun h => absurd h oc⟩
  have key (d : 𝔐.N) : (∃ z, z < b ∧ (BstB g O B D b z ∧ ∃ w, w < Y ∧ (W z w ∧ snd (snd w) = d))) ↔ MinD D' L D d := by
    rw [min_iff_pick hg l lea n0 Bn]
    constructor
    · rintro ⟨z, hz, h, w, -, h1, h2⟩
      have h := (bstB_iff g hB).mp h
      obtain ⟨y, a1, a2⟩ := (W_iff hz h.1.2.2).mp ⟨w, h1, h2⟩
      exact ⟨fst z, snd z, y, by rwa [← h.1.2.1.2.1.1], a1, a2⟩
    · rintro ⟨E, s, y, h, a1, a2⟩
      have hz := h.1.1
      obtain ⟨w, hw, h1⟩ := hY _ hz
      obtain ⟨w', h2, h3⟩ := (W_iff (d := d) hz h.1.2.2).mpr ⟨y, by rwa [fst_pair], by rwa [snd_pair]⟩
      exact ⟨_, hz, (bstB_iff g hB).mpr h, w, hw, h1 h.1.2.2, (W_uniq hz h.1.2.2 (h1 h.1.2.2) h2).trans h3⟩
  -- a bound for the parts
  obtain ⟨s, s1, s2⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) (P := fun d => ∃ z, z < b ∧ (BstB g O B D b z ∧ ∃ w, w < Y ∧ (W z w ∧ snd (snd w) = d))) (by bdd [sig_bstB g hO, hW.app2, Fn0.snd]) (fun _ _ => trivial) Y
  have s2 (d : 𝔐.N) : (∃ i, i < len s ∧ ent s i = d) ↔ MinD D' L D d := by
    refine (s2 d).trans ⟨fun h => (key d).mp h.2, fun h => ⟨?_, (key d).mpr h⟩⟩
    obtain ⟨z, -, -, w, hw, -, rfl⟩ := (key d).mpr h
    exact ((snd_le _).trans (snd_le _)).trans_lt hw
  refine ⟨s, s1.seq, ?_, s2⟩
  obtain ⟨r, r1, r2, r3⟩ := exists_seq (R := fun i z => z < b ∧ (BstB g O B D b z ∧ ∃ w, w < Y ∧ (W z w ∧ snd (snd w) = ent s i))) (by bdd [sig_bstB g hO, hW.app2, Fn0.snd, Fn0.ent]) (len s) fun i hi => by
    exact (key _).mpr ((s2 _).mp ⟨i, hi, rfl⟩)
  refine inj_le (r := r) (fun i hi => (r3 i hi).1) fun i hi j hj q => ?_
  obtain ⟨a1, a2, w, -, a3, a4⟩ := r3 i hi
  obtain ⟨-, -, w', -, b3, b4⟩ := r3 j hj
  rw [← q] at b3
  exact (s1.eq_iff nlt_lin hi hj).mp (a4.symm.trans ((W_uniq a1 ((bstB_iff g hB).mp a2).1.2.2 a3 b3).trans b4))

/-! ### Good orders -/

/-- Along a good order there is a minimal copy below every copy. -/
theorem min_ex_good {D' L : Set 𝔐.N} (l : Lin D' L) (G : GoodO D' L) {D c : 𝔐.N} (n0 : 0 < fst D) (hc : CopD D' L D c) : ∃ d, MinD D' L D d := by
  have o := names_lin l
  obtain ⟨Γ, g, hg⟩ := pick_fun 𝔐
  obtain ⟨b, B⟩ := bnd_ex (fst D)
  have lea (E : 𝔐.N) (A : AxD E) (h : ∃ c, CopD D' L E c) : ∃ d, LeaD D' L E d := h.elim fun _ h => least_of_good l G A h
  obtain ⟨E, s, bd, A, s1, s2, s3, y, d, k1, k2, k3, -⟩ := low_ex l n0 B hc
  obtain ⟨e, -, e1, e2⟩ := hg E s A
  obtain ⟨z, hz, -⟩ := bst_ex g (More.occ_set l) bd (D := D) ⟨by rwa [fst_pair], by rw [fst_pair, snd_pair]; exact ⟨rfl, s1, s2, s3⟩, pick_copy l nlt_lin k1 e1.1 s3 k2 (s2 ▸ e2) k3⟩ (by rw [fst_pair]; exact ⟨A, y, k1⟩)
  obtain ⟨E', s', rfl⟩ : ∃ E' s', z = pair E' s' := ⟨_, _, hz.1.2.1.2.1.1⟩
  have oc := hz.1.2.2
  rw [fst_pair] at oc
  obtain ⟨y', hy'⟩ := lea E' oc.1 oc.2
  obtain ⟨d', hd'⟩ := pck_ex (fst D) s' y'
  exact ⟨d', bst_min hg l lea n0 B hz hy' hd'⟩

/-- **The good orders are exactly the linear orders along which every pattern with a copy has a minimal copy.** -/
theorem good_iff_min {D' L : Set 𝔐.N} (l : Lin D' L) : (∀ D, 0 < fst D → (∃ c, CopD D' L D c) → ∃ d, MinD D' L D d) ↔ GoodO D' L := by
  refine ⟨fun H m a ha => ?_, fun G D n0 ⟨c, hc⟩ => min_ex_good l G n0 hc⟩
  have l₀ := nlt_lin (𝔐 := 𝔐)
  obtain ⟨i, hi, -⟩ := id_first m
  obtain ⟨y, hy⟩ := flat_ex m i
  obtain ⟨D, ⟨A, hD⟩, -⟩ := ax_of_closed l₀ (flat_pat hi.1 hy)
  obtain ⟨c, hc⟩ := flat_ex m a
  obtain ⟨d, p1, p2⟩ := H D A.1.1 ⟨c, (copD_iff hD).mpr (flat_cop l₀ l hi.1 ha hy hc)⟩
  obtain ⟨e, he, fe⟩ := cop_flat l₀ l hi.1 hy ((copD_iff hD).mp p1)
  have ln : fst D = m + 1 + 1 := hD.1.len.symm.trans hy.2.1
  refine ⟨e, he, fun e' he' j hj lt => ?_⟩
  -- the smaller entry at each place
  obtain ⟨t, t1, t2, t3⟩ := exists_seq (R := fun i x => (Less L (ent e' i) (ent e i) ∧ x = ent e' i) ∨ (¬ Less L (ent e' i) (ent e i) ∧ x = ent e i)) (by bdd [Fn0.less l.graph, Fn0.ent]) m fun i _ => by
    by_cases q : Less L (ent e' i) (ent e i)
    exacts [⟨_, .inl ⟨q, rfl⟩⟩, ⟨_, .inr ⟨q, rfl⟩⟩]
  have ht : Tup D' L m t := by
    refine ⟨t1, t2, fun i hi => ?_, fun i hi k hk => ?_⟩
    · rcases t3 i hi with ⟨-, q⟩ | ⟨-, q⟩ <;> rw [q]
      exacts [he'.dom i hi, he.dom i hi]
    · have hk' := hk.trans hi
      have m1 := he'.inc i hi k hk
      have m2 := he.inc i hi k hk
      have a1 := he'.dom k hk'; have a2 := he.dom k hk'; have b1 := he'.dom i hi; have b2 := he.dom i hi
      rcases t3 i hi with ⟨r, q⟩ | ⟨r, q⟩ <;> rcases t3 k hk' with ⟨r', q'⟩ | ⟨r', q'⟩ <;> rw [q, q']
      · exact m1
      · rcases l.tot _ _ a1 a2 with x | x | x
        exacts [absurd x r', x ▸ m1, l.tr _ _ _ a2 a1 b1 x m1]
      · exact l.tr _ _ _ a1 a2 b2 r' m2
      · exact m2
  obtain ⟨c', hc'⟩ := flat_ex m t
  have e1 : c' = d := p2 c' ((copD_iff hD).mpr (flat_cop l₀ l hi.1 ht hy hc')) fun p hp => by
    rcases place_lt (ln ▸ hp) with rfl | rfl | ⟨k, hk, rfl⟩
    · exact fun h => lexS_nil hc'.zero (lexL.mp h)
    · intro h
      have q := (lexS_one fe.one_ent.1 hc'.one_ent.1).mp (lexL.mp h)
      rw [hc'.one_ent.2, ← fe.one_ent.2] at q
      exact (td_lin l).irr _ ((p1.1.dom 1 hp).2.1 0 (by rw [fe.one_ent.1]; exact zero_lt_one')) q
    · refine fun h => ?_
      have := (seedAt_lt (fe.seed hk) (hc'.seed hk)).mp h
      rcases t3 k hk with ⟨r, q⟩ | ⟨r, q⟩ <;> rw [q] at this
      exacts [l.asymm (he.dom k hk) (he'.dom k hk) this r, l.irr _ (he.dom k hk) this]
  subst e1
  have := (hc'.seed hj).uniq (fe.seed hj)
  rcases t3 j hj with ⟨r, q⟩ | ⟨r, q⟩
  · rw [q] at this; exact l.irr _ (he.dom j hj) (this ▸ lt)
  · exact r lt

end LogicUnity.CrossRepo.WeakBase.Mif
#print axioms LogicUnity.CrossRepo.WeakBase.Mif.min_list
#print axioms LogicUnity.CrossRepo.WeakBase.Mif.good_iff_min

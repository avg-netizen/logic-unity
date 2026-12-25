import LogicUnity.CrossRepo.RoadWeakBaseOmrIso

/-!
# WEAK BASE: the patterns for ξ ↦ β + ξ are one set of the model

`rep_add` (`RoadWeakBaseOmrIso`) says: an increasing tuple is closed for ξ ↦ β + ξ iff its datum P is a pattern, `PatB P`: the datum of a closed tuple over the numbers for some β₀. Here β₀ may be bounded by a function of the number n of members. The reason:
* **`cut_ex`**: all members of a closed tuple have fewer than n terms (`mem_len`). The facts β + x = y and "y is a value" about members see only the first n terms of β. So β may be replaced by the sum of its first n terms (by itself, if it has at most n).
* `num_ex`: then the exponents of the members and of the new β are replaced by their numbers in increasing order. There are at most (n+1)² of them, so the names obtained lie below a bound (`BdN`) computed from n.
* **`patB_set`**: {P | PatB P} is a set of the model.
* **`rep_all`**: one set O such that over every linear order, for every β, an increasing tuple of names is closed iff its datum is in O.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Lsn
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Omr
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B y P : 𝔐.N}
include l

/-- A tuple that is closed for β + ξ is closed for ξ. -/
theorem cl_zero (hy : ClosedB D L B y) : ClosedB D L 0 y := ⟨hy.tup, hy.zero, hy.stop, fun _ hz q hq e => ⟨q, hq, (add0_eq l hz.1 (hy.tup.dom q hq).1 e).symm⟩⟩

/-- **Only the first n terms of β count**, n the number of members. -/
theorem cut_ex (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (d : DatB D L B P y) : ∃ B', B' ∈ Pw D L ∧ len B' ≤ len y ∧ ClosedB D L B' y ∧ DatB D L B' P y := by
  rcases le_or_gt (len B) (len y) with h | h
  · exact ⟨B, hB, h, hy, d⟩
  obtain ⟨C, c1, c2, c3⟩ := seq_fn (g := fun i => ent B i) (by bdd [Fn0.ent]) (len y)
  have hC : C ∈ Pw D L := pw_pre c1 hB (c2.trans_le h.le) fun i hi => c3 i (c2 ▸ hi)
  have ml {p : 𝔐.N} (hp : p < len y) : len (ent y p) < len y := mem_len l (cl_zero l hy) hp
  -- sums
  have cu {k t : 𝔐.N} (ht : t ∈ D) (hk : k < len y) : Cut L B t k ↔ Cut L C t k := by
    constructor
    · rintro ⟨-, h2, h3⟩
      exact ⟨c2.symm ▸ hk.le, fun i hi => by rw [c3 i (hi.trans hk)]; exact h2 i hi, fun i hi hk' => by have hi := c2 ▸ hi; rw [c3 i hi]; exact h3 i (hi.trans h) hk'⟩
    · rintro ⟨-, h2, h3⟩
      have low : Less L (ent B k) t := by have := h3 k (c2.symm ▸ hk) le_rfl; rwa [c3 k hk] at this
      refine ⟨(hk.trans h).le, fun i hi => by have := h2 i hi; rwa [c3 i (hi.trans hk)] at this, fun i hi hk' => ?_⟩
      rcases hk'.eq_or_lt with rfl | lt
      · exact low
      · have dk := hB.2.1 k (hk.trans h); have di := hB.2.1 i hi
        rcases l.tot _ _ di dk with q | q | q
        exacts [l.tr _ _ _ di dk ht q low, q ▸ low, absurd q (hB.2.2 i hi k lt)]
  have ad {a c : 𝔐.N} (ha : a ∈ Pw D L) (hc : len c < len y) : AddR L B a c ↔ AddR L C a c := by
    refine or_congr (and_congr_right fun _ => ⟨fun e => absurd (e ▸ hc) (not_lt.mpr h.le), fun e => absurd (e ▸ hc) (not_lt.mpr c2.ge)⟩) (and_congr_right fun a0 => exists_congr fun k => ?_)
    have a1 : ent a 0 ∈ D := ha.2.1 0 (pos_iff_ne_zero.mpr a0)
    have kn (e : len c = k + len a) : k < len y := lt_of_le_of_lt (le_self_add.trans_eq e.symm) hc
    constructor
    · rintro ⟨-, h1, h2, h3, h4⟩
      have k1 := kn h2
      exact ⟨c2.symm ▸ k1.trans (lt_succ_self _), (cu a1 k1).mp h1, h2, fun i hi => (h3 i hi).trans (c3 i (hi.trans k1)).symm, h4⟩
    · rintro ⟨-, h1, h2, h3, h4⟩
      have k1 := kn h2
      exact ⟨(k1.trans h).trans (lt_succ_self _), (cu a1 k1).mpr h1, h2, fun i hi => (h3 i hi).trans (c3 i (hi.trans k1)), h4⟩
  -- values
  have lx {x : 𝔐.N} (hx : len x < len y) : LexS L x B ↔ LexS L x C := by
    constructor
    · rintro ⟨k, -, h2, h3, h4⟩
      have k1 := h2.trans_lt hx
      exact ⟨k, c2.symm ▸ k1, h2, fun i hi => (h3 i hi).trans (c3 i (hi.trans k1)).symm, h4.imp id fun q => ⟨q.1, by rw [c3 k k1]; exact q.2⟩⟩
    · rintro ⟨k, -, h2, h3, h4⟩
      have k1 := h2.trans_lt hx
      exact ⟨k, k1.trans h, h2, fun i hi => (h3 i hi).trans (c3 i (hi.trans k1)), h4.imp id fun q => ⟨q.1, by have := q.2; rwa [c3 k k1] at this⟩⟩
  have va {q : 𝔐.N} (hq : q < len y) : ValR D L B (ent y q) ↔ ValR D L C (ent y q) :=
    (val_iff l hB (hy.tup.dom q hq)).trans ((not_congr (lx (ml hq))).trans (val_iff l hC (hy.tup.dom q hq)).symm)
  have am (p : 𝔐.N) (hp : p < len y) (q : 𝔐.N) (hq : q < len y) := ad (hy.tup.dom p hp) (ml hq)
  refine ⟨C, hC, c2.le, ⟨hy.tup, hy.zero, hy.stop, fun z hz q hq a => ?_⟩, (dat_sam d).mpr ⟨rfl, fun _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, am, fun q hq => va hq⟩⟩
  exact hy.pre z hz q hq ((ad hz (ml hq)).mpr a)

/-- **The same datum over the numbers, with small exponents.** -/
theorem num_ex (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (d : DatB D L B P y) (n : len B ≤ len y) : ∃ B₀ c, B₀ ∈ Pw Set.univ (NLt 𝔐) ∧ ClosedB Set.univ (NLt 𝔐) B₀ c ∧ DatB Set.univ (NLt 𝔐) B₀ P c ∧
    (len B₀ ≤ len y ∧ ∀ i, i < len B₀ → ent B₀ i < pair (len y) (len y) + 1) ∧ len c = len y ∧ ∀ p, p < len y → len (ent c p) ≤ len y ∧ ∀ i, i < len (ent c p) → ent (ent c p) i < pair (len y) (len y) + 1 := by
  have ln := nlt_lin (𝔐 := 𝔐)
  obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun p x => (p < len y ∧ x = ent y p) ∨ (¬ p < len y ∧ x = B)) (by bdd [Fn0.ent, Fn0.len]) (len y + 1) fun p _ => by
    by_cases k : p < len y
    exacts [⟨_, .inl ⟨k, rfl⟩⟩, ⟨_, .inr ⟨k, rfl⟩⟩]
  have t1 {p : 𝔐.N} (hp : p < len y) : ent s p = ent y p := ((s3 p (hp.trans (lt_succ_self _))).resolve_right fun k => k.1 hp).2
  have t2 : ent s (len y) = B := ((s3 _ (lt_succ_self _)).resolve_left fun k => lt_irrefl _ k.1).2
  have hs : Pts D L (len y + 1) s := ⟨s1, s2, fun p hp => by
    rcases s3 p hp with ⟨k, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [hy.tup.dom p k, hB]⟩
  have sl {p : 𝔐.N} (hp : p < len y + 1) : len (ent s p) ≤ len y := by
    rcases s3 p hp with ⟨k, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [(mem_len l (cl_zero l hy) k).le, n]
  obtain ⟨e, κ, e1, k1, k2⟩ := Res.can_ex l hs
  -- the number of exponents
  have re : len e ≤ pair (len y) (len y) + 1 := by
    obtain ⟨r, -, -, r3⟩ := exists_seq (R := fun v z => (fst z < len y + 1 ∧ snd z < len (ent κ (fst z))) ∧ (z = pair (fst z) (snd z) ∧ ent (ent κ (fst z)) (snd z) = v)) (by bdd [Fn0.ent, Fn0.len, Fn0.fst, Fn0.snd]) (len e) fun v hv => by
      obtain ⟨i, hi, j, hj, q⟩ := k1.2.2 v hv
      exact ⟨pair i j, by rw [fst_pair, snd_pair]; exact ⟨⟨hi, hj⟩, rfl, q⟩⟩
    refine inj_le (r := r) (fun v hv => ?_) fun v hv w hw q => ?_
    · obtain ⟨⟨a, b⟩, c, -⟩ := r3 v hv
      rw [c]
      exact (lt_succ_le _ _).mpr (pair_mono ((lt_succ_le _ _).mp a) ((b.trans_eq (k2 _ a).2.2.1).le.trans (sl a)))
    · rw [← (r3 v hv).2.2, ← (r3 w hw).2.2, q]
  obtain ⟨c, c1, c2, c3⟩ := seq_fn (g := fun p => ent κ p) (by bdd [Fn0.ent]) (len y)
  have Q := (at_PI l e1).symm
  have b : SeqR (fun u v => At e v u) B (ent κ (len y)) := by have := (k2 _ (lt_succ_self (len y))).symm; rwa [t2] at this
  have m (p : 𝔐.N) (hp : p < len y) : SeqR (fun u v => At e v u) (ent y p) (ent c p) := by
    have := (k2 p (hp.trans (lt_succ_self _))).symm
    rwa [t1 hp, ← c3 p hp] at this
  have w (p : 𝔐.N) (hp : p < len y) : ent c p ∈ Pw Set.univ (NLt 𝔐) := by rw [c3 p hp]; exact k1.1.2.2 p (hp.trans (lt_succ_self _))
  have hB₀ := k1.1.2.2 _ (lt_succ_self (len y))
  have T := tup_two Q hy.tup c1 c2 m w
  have d' : DatB Set.univ (NLt 𝔐) (ent κ (len y)) P c := by
    refine ⟨by rw [c2]; exact d.1, d.2.1, fun f => (d.2.2 f).trans ⟨fctB_two Q b c2 m w, ?_⟩⟩
    exact fctB_two Q.symm b.symm c2.symm (fun p hp => (m p (c2 ▸ hp)).symm) fun p hp => hy.tup.dom p (c2 ▸ hp)
  refine ⟨_, c, hB₀, two_closedB l ln hB₀ hy d T d', d', ⟨b.2.2.1.symm.trans_le n, fun i hi => (k1.2.1 _ (lt_succ_self _) i hi).trans_le re⟩, c2, fun p hp => ?_⟩
  have hp' := hp.trans (lt_succ_self (len y))
  exact ⟨(m p hp).2.2.1.symm.trans_le (mem_len l (cl_zero l hy) hp).le, fun i hi => by rw [c3 p hp] at hi ⊢; exact (k1.2.1 p hp' i hi).trans_le re⟩
end

/-! ### One set -/

/-- z = (w, w') bounds the names and the tuples in question, for n members. -/
def BdN (n z : 𝔐.N) : Prop := Cert n (pair n n + 1) (fst z) ∧ Cert n (fst z) (snd z)
theorem bdN_ex (n : 𝔐.N) : ∃ z, BdN n z := by
  obtain ⟨w, h⟩ := cert_ex (pair n n + 1) n
  obtain ⟨w', h'⟩ := cert_ex w n
  exact ⟨pair w w', by unfold BdN; rw [fst_pair, snd_pair]; exact ⟨h, h'⟩⟩

/-- "B is a name over the numbers, and c is a closed tuple for B with the datum P" is a bounded condition on P, B and c. -/
theorem occ_sig : ∃ K : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => K (v 0) (v 1) (v 2)) ∧
    ∀ P B c, (B ∈ Pw Set.univ (NLt 𝔐) ∧ ClosedB Set.univ (NLt 𝔐) B c ∧ DatB Set.univ (NLt 𝔐) B P c) ↔ K P B c := by
  have l := nlt_lin (𝔐 := 𝔐)
  have hL := l.graph
  have hD := (pw_lin l).dom
  obtain ⟨E, hE, e1⟩ := eas_set l
  obtain ⟨G, hG, g1⟩ := tig_set l
  let F (B y f : 𝔐.N) : Prop := (∃ p, p < len y ∧ (f = pair 0 p ∧ len (ent y p) = 0)) ∨
    ((∃ p, p < len y ∧ ∃ p', p' < len y ∧ ∃ q, q < len y ∧ ∃ q', q' < len y ∧ ((p ≤ p' ∧ q ≤ q') ∧ (f = pair 1 (pair (pair p p') (pair q q')) ∧ pair (pair (ent y p) (ent y p')) (pair (ent y q) (ent y q')) ∈ E))) ∨
    ((∃ p, p < len y ∧ ∃ q, q < len y ∧ (p < q ∧ (f = pair (1 + 1) (pair p q) ∧ pair (ent y p) (ent y q) ∈ G))) ∨
    ((∃ p, p < len y ∧ ∃ q, q < len y ∧ (f = pair (1 + 1 + 1) (pair p q) ∧ AddR (NLt 𝔐) B (ent y p) (ent y q))) ∨
    ∃ q, q < len y ∧ (f = pair (1 + 1 + 1 + 1) q ∧ ¬ LexS (NLt 𝔐) (ent y q) B))))
  have hF : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2) := by simp only [F]; bdd [Fn0.memF hE, Fn0.memF hG, Fn0.addR hL, Fn0.lexS hL, Fn0.len, Fn0.ent]
  have eF {B y f : 𝔐.N} (hB : B ∈ Pw Set.univ (NLt 𝔐)) (hy : ∀ p, p < len y → ent y p ∈ Pw Set.univ (NLt 𝔐)) : FctB Set.univ (NLt 𝔐) B y f ↔ F B y f := by
    refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr Iff.rfl ?_)))
    · refine exists_congr fun p => and_congr_right fun hp => exists_congr fun p' => and_congr_right fun hp' => exists_congr fun q => and_congr_right fun hq => exists_congr fun q' => and_congr_right fun hq' => ?_
      rw [e1 _ _ _ _ (hy p hp) (hy p' hp') (hy q hq) (hy q' hq')]
    · refine exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => ?_
      rw [g1 _ _ (hy p hp) (hy q hq)]
    · refine exists_congr fun q => and_congr_right fun hq => ?_
      rw [← val_iff l hB (hy q hq)]; rfl
  have hC : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ClsF Set.univ (NLt 𝔐) (v 0) (v 1) := by unfold ClsF; bdd [Fn0.tup (pw_lin l), Fn0.lexS hL, Fn0.addR hL, Fn0.len, Fn0.ent]
  refine ⟨fun P B y => B ∈ Pw Set.univ (NLt 𝔐) ∧ (ClsF Set.univ (NLt 𝔐) B y ∧ (P = pair (len y) (snd P) ∧ (Tup Set.univ (NLt 𝔐) (len (snd P)) (snd P) ∧ ∀ f, f < fbd (len y) + P + 1 → ((∃ i, i < len (snd P) ∧ ent (snd P) i = f) ↔ F B y f)))),
    by unfold fbd; bdd [Fn0.memF hD, hC.app2, hF.app3, Fn0.tup nlt_lin, Fn0.snd, Fn0.len, Fn0.ent], fun P B y => ?_⟩
  refine and_congr_right fun hB => ?_
  rw [← closed_iff l hB]
  refine and_congr_right fun hy => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h f _ => (h f).trans (eF hB hy.tup.dom), fun h f => ?_⟩
  by_cases q : f < fbd (len y) + P + 1
  · exact (h f q).trans (eF hB hy.tup.dom).symm
  · refine iff_of_false (fun ⟨i, hi, k⟩ => q ?_) fun k => q ?_
    · rw [← k]; exact (lt_succ_le _ _).mpr (((ent_le _ _).trans (snd_le _)).trans le_add_self)
    · exact (fct_lt k).trans_le (le_self_add.trans le_self_add)

/-- A pattern has a closed tuple and a β₀ below the bound. -/
theorem patB_bd {P z : 𝔐.N} (h : PatB P) (hz : BdN (fst P) z) : ∃ B, B < fst z ∧ ∃ c, c < snd z ∧ (B ∈ Pw Set.univ (NLt 𝔐) ∧ ClosedB Set.univ (NLt 𝔐) B c ∧ DatB Set.univ (NLt 𝔐) B P c) := by
  have l := nlt_lin (𝔐 := 𝔐)
  obtain ⟨B, hB, y, hy, d⟩ := h
  obtain ⟨B', hB', n, hy', d'⟩ := cut_ex l hB hy d
  obtain ⟨B₀, c, h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ := num_ex l hB' hy' d' n
  have e : fst P = len y := by rw [d.1, fst_pair]
  rw [e] at hz
  exact ⟨B₀, hz.1.bd h1.1 h4 h5, c, hz.2.bd h2.tup.seq h6.le fun p hp => hz.1.bd (h2.tup.dom p hp).1 (h7 p (h6 ▸ hp)).1 (h7 p (h6 ▸ hp)).2, h1, h2, h3⟩

/-- **The patterns for ξ ↦ β + ξ, for all β together, are a set of the model.** -/
theorem patB_set : {P : 𝔐.N | PatB P} ∈ 𝔐.sets := by
  obtain ⟨K, hK, e⟩ := occ_sig (𝔐 := 𝔐)
  refine comprehension (𝔐 := 𝔐) (fun P => PatB P)
    ((Sig1.mk (R := fun v z => ∃ B, B < z ∧ ∃ c, c < z ∧ K (v 0) B c) (by bdd [hK.app3])).of_iff fun v => ⟨fun ⟨B, hB, c, hc, d⟩ => ?_, fun ⟨z, B, _, c, _, k⟩ => ?_⟩)
    ((Pi1.mk (R := fun v z => BdN (fst (v 0)) z → ∃ B, B < fst z ∧ ∃ c, c < snd z ∧ K (v 0) B c) (by unfold BdN; bdd [hK.app3, Cert.sig, Fn0.fst, Fn0.snd])).of_iff fun v => ⟨fun h z hz => ?_, fun h => ?_⟩)
  · exact ⟨B + c + 1, B, (lt_succ_le _ _).mpr le_self_add, c, (lt_succ_le _ _).mpr le_add_self, (e _ _ _).mp ⟨hB, hc, d⟩⟩
  · obtain ⟨a, b, d⟩ := (e _ _ _).mpr k; exact ⟨B, a, c, b, d⟩
  · obtain ⟨B, hB, c, hc, k⟩ := patB_bd h hz; exact ⟨B, hB, c, hc, (e _ _ _).mp k⟩
  · obtain ⟨z, hz⟩ := bdN_ex (𝔐 := 𝔐) (fst (v 0))
    obtain ⟨B, _, c, _, k⟩ := h z hz
    obtain ⟨a, b, d⟩ := (e _ _ _).mpr k; exact ⟨B, a, c, b, d⟩

/-- **Representation for ξ ↦ β + ξ with one set O**, for all linear orders and all β: an increasing tuple of names is closed iff its datum is in O. -/
theorem rep_all : ∃ O : Set 𝔐.N, O ∈ 𝔐.sets ∧ (∀ P, P ∈ O ↔ PatB P) ∧
    ∀ D L : Set 𝔐.N, Lin D L → ∀ B y, B ∈ Pw D L → Tup (Pw D L) (LexL L) (len y) y → (ClosedB D L B y ↔ ∃ P, P ∈ O ∧ DatB D L B P y) :=
  ⟨_, patB_set, fun _ => Iff.rfl, fun _ _ l _ _ hB hy => rep_add l hB hy⟩

end LogicUnity.CrossRepo.WeakBase.Lsn

import RoadWeakBaseClosCopy

/-!
# WEAK BASE: a copy is determined by its seeds and marks, in every model of RCA₀

* `copy_ren`: **every copy of a closed tuple y arises from y by renaming the seeds and the marks.** Strong induction over the places, for a bounded formula; the number of places may be nonstandard.
* `ren_copy`: **conversely every renaming that respects the order of the seeds, the order of the marks, successive marks and the first mark gives a copy.**
* `ren_le`: smaller seeds and marks give smaller names.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem cut_unique {L : Set 𝔐.N} {a t k k' : 𝔐.N} (h : Cut L a t k) (h' : Cut L a t k') : k = k' := by
  rcases lt_trichotomy k k' with c | c | c
  · exact absurd (h.2.2 k (c.trans_le h'.1) le_rfl) (h'.2.1 k c)
  · exact c
  · exact absurd (h'.2.2 k' (c.trans_le h.1) le_rfl) (h.2.1 k' c)

/-- In a nonincreasing sequence nothing before the last entry is below it. -/
theorem cut_last {D L : Set 𝔐.N} {a b k : 𝔐.N} (hb : b ∈ Pw D L) (e : len b = k + 1) (e' : len a = k) (h : ∀ i, i < k → ent a i = ent b i) : Cut L a (ent b k) k :=
  ⟨e'.ge, fun i hi => h i hi ▸ hb.2.2 k (e ▸ lt_succ_self k) i hi, fun _ hi hk => absurd (e' ▸ hi) (not_lt.mpr hk)⟩

theorem lexS_prefix {L : Set 𝔐.N} {a b k : 𝔐.N} (e : len b = k + 1) (e' : len a = k) (h : ∀ i, i < k → ent a i = ent b i) : LexS L a b :=
  ⟨k, e ▸ lt_succ_self k, e'.ge, h, .inl e'.symm⟩

section
variable {D₀ L₀ D L : Set 𝔐.N} (l₀ : Lin D₀ L₀) (l : Lin D L) {y c : 𝔐.N} (hy : Pat D₀ L₀ y)
include l₀ l hy

/-- **Every copy is a renaming.** -/
theorem copy_ren (hc : Cop L₀ D L y c) : ∀ p, p < len y → NR (SR y c) (MR y c) (ent y p) (ent c p) := by
  have o := names_lin l₀
  obtain ⟨kM, hM⟩ := hc.mark_ok l₀ l hy.1 hy.2.one
  have kS := hc.seed_PI l₀ l hy.1
  have kT := kS.term kM
  have back {a p : 𝔐.N} (ha : a < len y) (hp : p < len y) (h : LexS (TL L₀) (ent y a) (ent y p)) : a < p := (hy.1.lt_iff o ha hp).mp (lexL.mpr h)
  refine strongF (by unfold NR; bdd [Fn0.seqR (Fn0.tr (sig_SR y c) (sig_MR y c) (.var 0) (.var 1)), Fn0.len, Fn0.ent]) fun p ih hp => ?_
  have dy := hy.1.dom p hp
  have dc := hc.1.dom p hp
  rcases zero_or_succ (len (ent y p)) with e0 | ⟨k, ek⟩
  · -- the empty name
    have : len (ent c p) = 0 := by
      rcases (hc.2.closed p hp).mp (.inl e0) with h | h
      · exact h
      · exact absurd ((hc.2.ind p hp).mpr h.1) (by rw [e0]; exact zero_lt_one'.ne)
    exact ⟨dy.1, dc.1, e0.trans this.symm, fun i hi => absurd (e0 ▸ hi) (not_lt_zero i)⟩
  rcases zero_or_succ k with rfl | ⟨k', rfl⟩
  · -- one term
    have e1 : len (ent y p) = 1 := by rw [ek, zero_add]
    have e2 : len (ent c p) = 1 := (hc.2.ind p hp).mp e1
    have ty := dy.2.1 0 (e1 ▸ zero_lt_one')
    have tc := dc.2.1 0 (e2 ▸ zero_lt_one')
    suffices T : TR (SR y c) (MR y c) (ent (ent y p) 0) (ent (ent c p) 0) from
      ⟨dy.1, dc.1, e1.trans e2.symm, fun i hi => by obtain rfl := lt_one (e1 ▸ hi); exact T⟩
    rcases zero_or_succ (len (snd (ent (ent y p) 0))) with z | ⟨k, z⟩
    · -- without exponents: 1 or a seed
      have z' : len (snd (ent (ent c p) 0)) = 0 := by
        rcases (hc.2.closed p hp).mp (.inr ⟨e1, z⟩) with h | h
        · exact absurd (h.symm.trans e2) zero_lt_one'.ne
        · exact h.2
      refine ⟨ty.1, tc.1, ?_, ty.2.2.1, tc.2.2.1, z.trans z'.symm, fun i hi => absurd (z ▸ hi) (not_lt_zero i)⟩
      rcases ty.2.1 with h | ⟨s, hs, h, -⟩
      · exact .inl ⟨h, ((hc.2.one p hp).mp ⟨e1, h, z⟩).2.1⟩
      · obtain ⟨x, -, hx⟩ := hc.seed l₀ l hy.1 hp ⟨e1, h, z⟩
        exact .inr ⟨s, hs, x, hx.2.1 ▸ lt_succ_self x, h, hx.2.1, p, hp, ⟨e1, h, z⟩, hx⟩
    · -- a last exponent: a product
      obtain ⟨⟨a, ha, a1, a2, a3, a4⟩, m, hm, hj⟩ := hy.2.mul p hp e1 k (z ▸ lt_succ_self k) z
      set j := ent (snd (ent (ent y p) 0)) k
      have cut : Cut (NLt 𝔐) (snd (ent (ent y a) 0)) j k := cut_last ty.2.2 z a3 a4
      have T : TimesR (ent y a) (ent y m) (ent y p) :=
        ⟨j, hj.lt, hj, .inr ⟨by rw [a1]; exact zero_lt_one'.ne', e1, a2.symm, k, a3 ▸ lt_succ_self k, cut, z, fun i hi => (a4 i hi).symm, rfl⟩⟩
      obtain ⟨j', -, hj', q⟩ := (hc.2.times a ha m hm p hp).mp T
      have ac : len (ent c a) = 1 := (hc.2.ind a ha).mp a1
      rcases q with ⟨q, -⟩ | ⟨-, -, q2, k', -, q3, q4, q5, q6⟩
      · exact absurd (q.symm.trans ac) zero_lt_one'.ne
      have ap : a < p := back ha hp ((lexS_one a1 e1).mpr (tl.mpr (.inr ⟨a2, lexL.mpr (lexS_prefix z a3 a4)⟩)))
      have R := (ih a ap ha).first a1
      have J : MR y c j j' := ⟨m, hm, hj, hj'⟩
      obtain rfl := cut_unique (cut_PI kM R.2.2.2 J cut) q3
      refine ⟨ty.1, tc.1, by rw [← a2, q2]; exact R.2.2.1, ty.2.2.1, tc.2.2.1, z.trans q4.symm, fun i hi => ?_⟩
      rcases (lt_succ _ _).mp (z ▸ hi) with h | rfl
      · rw [q5 i h, ← a4 i h]; exact R.2.2.2.2.2.2 i (a3 ▸ h)
      · rw [q6]; exact J
  · -- a sum
    obtain ⟨⟨a, ha, a1, a2⟩, b, hb, b1, b2⟩ := hy.2.sum p hp (k' + 1) (ek ▸ lt_succ_self _) ek
    have cut : Cut (TL L₀) (ent y a) (ent (ent y b) 0) (k' + 1) := by rw [b2]; exact cut_last dy ek a1 a2
    have A : AddR (TL L₀) (ent y a) (ent y b) (ent y p) := by
      refine .inr ⟨by rw [b1]; exact zero_lt_one'.ne', k' + 1, a1 ▸ lt_succ_self _, cut, by rw [ek, b1], fun i hi => (a2 i hi).symm, fun i hi => ?_⟩
      obtain rfl := lt_one (b1 ▸ hi)
      rw [RCA0.add_zero, b2]
    have ap : a < p := back ha hp (lexS_prefix ek a1 a2)
    have bp : b < p := by
      refine back hb hp ?_
      have p0 : 0 < len (ent y p) := by rw [ek]; exact (lt_succ_le _ _).mpr zero_le
      have k0 : 0 < k' + 1 := (lt_succ_le _ _).mpr zero_le
      have no := dy.2.2 (k' + 1) (ek ▸ lt_succ_self _) 0 k0
      rcases (td_lin l₀).tot _ _ (dy.2.1 (k' + 1) (ek ▸ lt_succ_self _)) (dy.2.1 0 p0) with h | h | h
      · exact ⟨0, p0, zero_le, fun i hi => absurd hi (not_lt_zero i), .inr ⟨b1 ▸ zero_lt_one', by rw [b2]; exact h⟩⟩
      · refine ⟨1, by rw [ek]; exact lt_of_le_of_lt (by have := (succ_le 0 (k' + 1)).mpr k0; rwa [zero_add] at this) (lt_succ_self _), b1.ge, fun i hi => ?_, .inl b1.symm⟩
        obtain rfl := lt_one hi
        rw [b2, h]
      · exact absurd h no
    have Ra := ih a ap ha
    have Rb := ih b bp hb
    have bc : len (ent c b) = 1 := (hc.2.ind b hb).mp b1
    rcases (hc.2.sum a ha b hb p hp).mp A with ⟨q, -⟩ | ⟨-, k, -, q3, q4, q5, q6⟩
    · exact absurd (q.symm.trans bc) zero_lt_one'.ne
    obtain rfl := cut_unique (cut_PI kT Ra (Rb.first b1) cut) q3
    refine ⟨dy.1, dc.1, by rw [ek, q4, bc], fun i hi => ?_⟩
    rcases (lt_succ _ _).mp (ek ▸ hi) with h | rfl
    · rw [q5 i h, ← a2 i h]; exact Ra.2.2.2 i (a1 ▸ h)
    · have := q6 0 (bc ▸ zero_lt_one')
      rw [RCA0.add_zero] at this
      rw [this, ← b2]; exact Rb.first b1

omit l in
/-- Each term of an entry is itself an entry. -/
theorem occ_term : ∀ p, p < len y → ∀ i, i < len (ent y p) → ∃ q, q < len y ∧ (len (ent y q) = 1 ∧ ent (ent y q) 0 = ent (ent y p) i) := by
  refine strongF (by bdd [Fn0.len, Fn0.ent]) fun p ih hp i hi => ?_
  rcases zero_or_succ (len (ent y p)) with e0 | ⟨k, ek⟩
  · exact absurd (e0 ▸ hi) (not_lt_zero i)
  obtain ⟨⟨a, ha, a1, a2⟩, b, hb, b1, b2⟩ := hy.2.sum p hp k (ek ▸ lt_succ_self k) ek
  rcases (lt_succ _ _).mp (ek ▸ hi) with h | rfl
  · obtain ⟨q, hq, q1, q2⟩ := ih a ((hy.1.lt_iff (names_lin l₀) ha hp).mp (lexL.mpr (lexS_prefix ek a1 a2))) ha i (a1 ▸ h)
    exact ⟨q, hq, q1, q2.trans (a2 i h)⟩
  · exact ⟨b, hb, b1, b2⟩

omit l in
/-- The seed and all marks of a term occur as entries. -/
theorem occ_seed : ∀ p, p < len y → len (ent y p) = 1 → (∀ i, i < len (snd (ent (ent y p) 0)) → ∃ q, q < len y ∧ Mrk (ent (snd (ent (ent y p) 0)) i) (ent y q)) ∧
    ∃ q, q < len y ∧ (len (ent y q) = 1 ∧ (fst (ent (ent y q) 0) = fst (ent (ent y p) 0) ∧ len (snd (ent (ent y q) 0)) = 0)) := by
  refine strongF (by bdd [Fn0.mrk, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) fun p ih hp e1 => ?_
  rcases zero_or_succ (len (snd (ent (ent y p) 0))) with z | ⟨k, z⟩
  · exact ⟨fun i hi => absurd (z ▸ hi) (not_lt_zero i), p, hp, e1, rfl, z⟩
  obtain ⟨⟨a, ha, a1, a2, a3, a4⟩, m, hm, hj⟩ := hy.2.mul p hp e1 k (z ▸ lt_succ_self k) z
  have ap : a < p := (hy.1.lt_iff (names_lin l₀) ha hp).mp (lexL.mpr ((lexS_one a1 e1).mpr (tl.mpr (.inr ⟨a2, lexL.mpr (lexS_prefix z a3 a4)⟩))))
  obtain ⟨h1, q, hq, h2, h3, h4⟩ := ih a ap ha a1
  refine ⟨fun i hi => ?_, q, hq, h2, h3.trans a2, h4⟩
  rcases (lt_succ _ _).mp (z ▸ hi) with h | rfl
  · obtain ⟨r, hr, k⟩ := h1 i (a3 ▸ h); exact ⟨r, hr, a4 i h ▸ k⟩
  · exact ⟨m, hm, hj⟩

/-- **Every renaming gives a copy.** -/
theorem ren_copy {S M : 𝔐.N → 𝔐.N → Prop} (hS : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => S (v 0) (v 1)) (hM : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => M (v 0) (v 1)) (kS : PI L₀ L S) (kM : PI (NLt 𝔐) (NLt 𝔐) M) (cM : MC M)
    (tS : ∀ p s, p < len y → SeedAt s (ent y p) → ∃ x, S s x) (dS : ∀ s x, S s x → x ∈ D) (tM : ∀ p j, p < len y → Mrk j (ent y p) → ∃ j', M j j') :
    ∃ z, Cop L₀ D L y z ∧ ∀ p, p < len y → NR S M (ent y p) (ent z p) := by
  have term (p i : 𝔐.N) (hp : p < len y) (hi : i < len (ent y p)) : ∃ t, TR S M (ent (ent y p) i) t := by
    obtain ⟨q, hq, q1, q2⟩ := occ_term l₀ hy p hp i hi
    rw [← q2]
    obtain ⟨h1, r, hr, r1, r2, r3⟩ := occ_seed l₀ hy q hq q1
    have ty := (hy.1.dom q hq).2.1 0 (q1 ▸ zero_lt_one')
    obtain ⟨u, u1, u2, u3⟩ := exists_seq (R := fun i j' => M (ent (snd (ent (ent y q) 0)) i) j') (by bdd [hM.app2, Fn0.snd, Fn0.ent]) (len (snd (ent (ent y q) 0))) fun i hi => by
      obtain ⟨m, hm, k⟩ := h1 i hi; exact tM m _ hm k
    have w : SeqR M (snd (ent (ent y q) 0)) u := ⟨ty.2.2.1, u1, u2.symm, u3⟩
    rcases ty.2.1 with h | ⟨s, hs, h, -⟩
    · exact ⟨pair 0 u, ty.1, by rw [fst_pair, snd_pair], .inl ⟨h, fst_pair _ _⟩, by rwa [snd_pair]⟩
    · obtain ⟨x, hx⟩ := tS r s hr ⟨r1, r2.trans h, r3⟩
      exact ⟨pair (x + 1) u, ty.1, by rw [fst_pair, snd_pair], .inr ⟨s, hs, x, by rw [fst_pair]; exact lt_succ_self x, h, fst_pair _ _, hx⟩, by rwa [snd_pair]⟩
  have hT := Fn0.tr hS hM (.var (𝔐 := 𝔐) (0 : Fin 2)) (.var 1)
  have name (p : 𝔐.N) (hp : p < len y) : ∃ z, NR S M (ent y p) z := by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i t => TR S M (ent (ent y p) i) t) (by bdd [hT.app2, Fn0.ent]) (len (ent y p)) fun i hi => term p i hp hi
    exact ⟨z, (hy.1.dom p hp).1, z1, z2.symm, z3⟩
  obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun p z => NR S M (ent y p) z) (by unfold NR; bdd [Fn0.seqR hT, Fn0.ent]) (len y) name
  have kT := kS.term kM
  refine ⟨z, ⟨⟨z1, z2, fun p hp => ?_, fun p hp q hq => ?_⟩, same_of_ren kS kM cM z3⟩, z3⟩
  · have R := z3 p hp
    refine ⟨R.2.1, fun i hi => ?_, fun i hi j hj => ?_⟩
    · have hi := R.2.2.1 ▸ hi
      have T := R.2.2.2 i hi
      refine ⟨T.2.1, T.2.2.1.imp And.right fun ⟨s, _, x, a, _, b, q⟩ => ⟨x, a, b, dS s x q⟩, T.2.2.2.2.1, fun _ _ => trivial, fun j hj j' hj' => ?_⟩
      have hj := T.2.2.2.2.2.1 ▸ hj
      exact fun k => ((hy.1.dom p hp).2.1 i hi).2.2.2.2 j hj j' hj' ((kM _ _ _ _ (T.2.2.2.2.2.2 j' (hj'.trans hj)) (T.2.2.2.2.2.2 j hj)).1.mpr k)
    · have hi := R.2.2.1 ▸ hi
      exact fun k => (hy.1.dom p hp).2.2 i hi j hj ((kT _ _ _ _ (R.2.2.2 j (hj.trans hi)) (R.2.2.2 i hi)).1.mpr k)
  · exact (kT.seq _ _ _ _ (z3 q (hq.trans hp)) (z3 p hp)).1.mp (hy.1.inc p hp q hq)
end

/-- **Smaller seeds and marks, smaller names.** -/
theorem ren_le {L : Set 𝔐.N} {S S' M M' : 𝔐.N → 𝔐.N → Prop} (h : ∀ x u v, S x u → S' x v → ¬ Less L v u) (k : ∀ x u v, M x u → M' x v → ¬ v < u) {s u v : 𝔐.N} (a : NR S M s u) (b : NR S' M' s v) :
    ¬ Less (NmL L) v u := seq_le (term_le h k) a b

#print axioms copy_ren
#print axioms ren_copy
end LogicUnity.CrossRepo.WeakBase

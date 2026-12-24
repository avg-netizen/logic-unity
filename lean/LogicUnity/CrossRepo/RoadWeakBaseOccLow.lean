import LogicUnity.CrossRepo.RoadWeakBaseOccDat

/-!
# WEAK BASE: one set that decides occurrence for ξ ↦ β + ξ gives IΣ⁰₂, in every model of RCA₀

* **`OccF 𝔐`**: for every well-order X of the model and every β there is one set F of the model with P ∈ F iff the datum P occurs, for all numbers P.
* `occ_two`: for a decreasing sequence s of exponents below the first exponent of β there is a closed tuple that contains β and s and has no other exponents.
* `occ_ren`: if s′ lies in the same gaps of β as s, there is a copy with s′ instead of s.
* **`isig_of_occ`: `OccF 𝔐` implies IΣ⁰₂.**

The proof. X has the blocks 0, …, 2x + 1. The block 2t + 1 is one point b t, and β is the sum of the ω^(b t); so β has x + 1 terms, a number that may be nonstandard. The block 2t lists the stages at which the approximation to "∃ y ∀ z, R t y z" gets worse; it is infinite iff the formula fails for t.
The question is the datum P of a closed tuple with β and k exponents in the block 2t. **This datum must be given also if the block has less than k elements.** For this the tuple is taken in the larger order X′, in which every block 2t contains all stages; the datum is computed there. A datum speaks only about places,
so it can be asked over X, and it occurs over X iff the block 2t of X has k elements. Hence the formula holds for t iff there is a k for which F says no, and this is Σ⁰₁ in F. Induction for Σ⁰₁ gives the rest.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (𝔐) in
/-- **One set of the model decides occurrence**, for every well-order and every β. -/
def OccF : Prop := ∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → ∃ F, F ∈ 𝔐.sets ∧ ∀ P, P ∈ F ↔ OccB D L B P

/-- s is strictly decreasing. -/
def Dec (L : Set 𝔐.N) (s : 𝔐.N) : Prop := ∀ i, i < len s → ∀ j, j < i → Less L (ent s i) (ent s j)

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B s : 𝔐.N} (hB : B ∈ Pw D L)
include l

theorem Dec.pw (h : Dec L s) (h1 : IsSeq s) (h2 : ∀ i, i < len s → ent s i ∈ D) : s ∈ Pw D L := ⟨h1, h2, fun i hi j hj => l.asymm (h2 i hi) (h2 j (hj.trans hi)) (h i hi j hj)⟩
theorem Dec.lt (h : Dec L s) (h2 : ∀ i, i < len s → ent s i ∈ D) {i j : 𝔐.N} (hi : i < len s) (hj : j < len s) : (Less L (ent s i) (ent s j) ↔ j < i) ∧ (ent s i = ent s j ↔ i = j) := by
  rcases lt_trichotomy j i with q | rfl | q
  · exact ⟨iff_of_true (h i hi j q) q, iff_of_false (fun e => l.irr _ (h2 j hj) (e ▸ h i hi j q)) q.ne'⟩
  · exact ⟨iff_of_false (l.irr _ (h2 _ hi)) (RCA0.irrefl _), iff_of_true rfl rfl⟩
  · exact ⟨iff_of_false (l.asymm (h2 j hj) (h2 i hi) (h j hj i q)) (not_lt.mpr q.le), iff_of_false (fun e => l.irr _ (h2 j hj) (e ▸ h j hj i q)) q.ne⟩

include hB
/-- **A closed tuple with β and s and no other exponents.** -/
theorem occ_two (b0 : 0 < len B) (hs : s ∈ Pw D L) (top : ∀ i, i < len s → Less L (ent s i) (ent B 0)) :
    ∃ y, ClosedB D L B y ∧ ((∃ p, p < len y ∧ ent y p = B) ∧ ((∃ p, p < len y ∧ ent y p = s) ∧ ∀ p, p < len y → ∀ i, i < len (ent y p) → InB B (ent (ent y p) i) ∨ InB s (ent (ent y p) i))) := by
  let S (z : 𝔐.N) : Prop := z ∈ Pw D L ∧ ((len z ≤ len B ∧ ∀ i, i < len z → ent z i = ent B i) ∨ (len z ≤ len s ∧ ∀ i, i < len z → ent z i = ent s i))
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0) := by simp only [S]; bdd [Fn0.memF (pw_lin l).dom, Fn0.len, Fn0.ent]
  obtain ⟨w, hw⟩ := cert_ex (B + s + 1) (B + s)
  have bd (z : 𝔐.N) (h : S z) : z < w := by
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h
    · exact hw.bd h1.1 (h2.trans ((len_le _).trans le_self_add)) fun j hj => by rw [h3 j hj]; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans le_self_add)
    · exact hw.bd h1.1 (h2.trans ((len_le _).trans le_add_self)) fun j hj => by rw [h3 j hj]; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans le_add_self)
  have S0 : S 0 := ⟨pw_nil, .inl ⟨len_zero.trans_le zero_le, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩⟩
  have pre (x z : 𝔐.N) (h : S x) (hz : IsSeq z) (le : len z ≤ len x) (e : ∀ i, i < len z → ent z i = ent x i) : S z := by
    obtain ⟨h1, h⟩ := h
    refine ⟨⟨hz, fun i hi => e i hi ▸ h1.2.1 i (hi.trans_le le), fun i hi j hj => ?_⟩, ?_⟩
    · rw [e i hi, e j (hj.trans hi)]; exact h1.2.2 i (hi.trans_le le) j hj
    · exact h.imp (fun h => ⟨le.trans h.1, fun i hi => (e i hi).trans (h.2 i (hi.trans_le le))⟩) fun h => ⟨le.trans h.1, fun i hi => (e i hi).trans (h.2 i (hi.trans_le le))⟩
  have inv (x z : 𝔐.N) (h : S x) (hz : z ∈ Pw D L) (a : AddR L B z x) : S z := by
    obtain ⟨h1, h⟩ := h
    have nb := (val_iff l hB h1).mp ⟨z, hz, a⟩
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rcases h2.eq_or_lt with e | e
      · obtain rfl : x = B := seq_ext h1.1 hB.1 e h3
        rw [add_canc l hB hz.1 isSeq_zero a (.inl ⟨len_zero, rfl⟩)]; exact S0
      · exact absurd ⟨len x, e, le_rfl, h3, .inl rfl⟩ nb
    · refine absurd ⟨0, b0, zero_le, fun i hi => absurd hi (not_lt_zero i), ?_⟩ nb
      by_cases e : len x = 0
      · exact .inl e.symm
      · have e := pos_iff_ne_zero.mpr e
        exact .inr ⟨e, by rw [h3 0 e]; exact top 0 (e.trans_le h2)⟩
  obtain ⟨y, y1, y2⟩ := closed_mk l hB hS (fun z h => h.1) bd S0 pre inv
  refine ⟨y, y1, (y2 B).mpr ⟨hB, .inl ⟨le_rfl, fun _ _ => rfl⟩⟩, (y2 s).mpr ⟨hs, .inr ⟨le_rfl, fun _ _ => rfl⟩⟩, fun p hp i hi => ?_⟩
  rcases ((y2 _).mp ⟨p, hp, rfl⟩).2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact .inl ⟨i, hi.trans_le h2, (h3 i hi).symm⟩
  · exact .inr ⟨i, hi.trans_le h2, (h3 i hi).symm⟩

/-- **A copy with s′ instead of s.** -/
theorem occ_ren {y s' : 𝔐.N} (hy : ClosedB D L B y) (ex : ∀ p, p < len y → ∀ i, i < len (ent y p) → InB B (ent (ent y p) i) ∨ InB s (ent (ent y p) i))
    (h1 : ∀ i, i < len s → ent s i ∈ D) (h2 : Dec L s) (k1 : ∀ i, i < len s' → ent s' i ∈ D) (k2 : Dec L s') (e : len s' = len s)
    (same : ∀ i, i < len s → ∀ k, k < len B → ((Less L (ent s i) (ent B k) ↔ Less L (ent s' i) (ent B k)) ∧ (Less L (ent B k) (ent s i) ↔ Less L (ent B k) (ent s' i))) ∧ (ent s i ≠ ent B k ∧ ent s' i ≠ ent B k)) :
    ∃ c, CopB D L B y c ∧ ∀ p, p < len y → ∀ i, i < len (ent c p) → InB B (ent (ent c p) i) ∨ InB s' (ent (ent c p) i) := by
  let ρ (u v : 𝔐.N) : Prop := (InB B u ∧ v = u) ∨ ∃ i, i < len s ∧ (ent s i = u ∧ ent s' i = v)
  have hρ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ρ (v 0) (v 1) := by simp only [ρ]; bdd [InB.sig, Fn0.len, Fn0.ent]
  have P : PI L L ρ := by
    rintro _ _ _ _ (⟨⟨k, hk, rfl⟩, rfl⟩ | ⟨i, hi, rfl, rfl⟩) (⟨⟨k', hk', rfl⟩, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨⟨-, a⟩, b, c⟩ := same j hj k hk; exact ⟨a, iff_of_false (Ne.symm b) (Ne.symm c)⟩
    · obtain ⟨⟨a, -⟩, b, c⟩ := same i hi k' hk'; exact ⟨a, iff_of_false b c⟩
    · have a := h2.lt l h1 hi hj; have b := k2.lt l k1 (e.symm ▸ hi) (e.symm ▸ hj)
      exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_seq (R := fun p z => SeqR ρ (ent y p) z) (by bdd [Fn0.seqR hρ, Fn0.ent]) (len y) fun p hp => by
    obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i b => ρ (ent (ent y p) i) b) (by bdd [hρ.app2, Fn0.ent]) (len (ent y p)) fun i hi => by
      rcases ex p hp i hi with q | ⟨j, hj, q⟩
      exacts [⟨_, .inl ⟨q, rfl⟩⟩, ⟨_, .inr ⟨j, hj, q, rfl⟩⟩]
    exact ⟨z, (hy.tup.dom p hp).1, z1, z2.symm, z3⟩
  have C := ren_cop l hB (copF_refl hy.tup) P (fun k hk => .inl ⟨⟨k, hk, rfl⟩, rfl⟩) (by rintro _ _ (⟨⟨k, hk, rfl⟩, rfl⟩ | ⟨i, hi, rfl, rfl⟩); exacts [hB.2.1 k hk, k1 i (e.symm ▸ hi)]) ⟨c1, c2⟩ c3
  refine ⟨c, C.cop l hy.tup hB, fun p hp i hi => ?_⟩
  rcases (c3 p hp).2.2.2 i ((c3 p hp).2.2.1.symm ▸ hi) with ⟨q, r⟩ | ⟨j, hj, -, q⟩
  · rw [r]; exact .inl q
  · exact .inr ⟨j, e.symm ▸ hj, q⟩
end

/-! ### The proof -/

/-- **The deciding set gives IΣ⁰₂.** -/
theorem isig_of_occ (H : OccF 𝔐) : ISig2 𝔐 := by
  intro R hR h0 hs x
  obtain ⟨g, G⟩ := appr_ex hR
  -- the orders X ⊆ X′: first the number of the block, then the stage
  obtain ⟨g0, G0⟩ := appr_ex (R := fun _ _ _ : 𝔐.N => (0 : 𝔐.N) = 0) (by bdd)
  have g00 (i u : 𝔐.N) : g0 i u = 0 := le_antisymm (G0.bound (fun _ => rfl) u) zero_le
  have w0 := ap_wo (a := (x + 1) + (x + 1)) G0 fun _ _ => ⟨0, fun _ => rfl⟩
  let D' : Set 𝔐.N := {p | ApX ((x + 1) + (x + 1)) p ∧ ∀ i, i < fst p + 1 → fst p = i + i + 1 → snd p = 0}
  let D : Set 𝔐.N := {p | (ApX ((x + 1) + (x + 1)) p ∧ ∀ i, i < fst p + 1 → fst p = i + i + 1 → snd p = 0) ∧ ∀ i, i < fst p + 1 → fst p = i + i → New g i (snd p)}
  let L := relSet (ApL g0)
  have hD' : D' ∈ 𝔐.sets := set0 (by unfold ApX; bdd [Fn0.fst, Fn0.snd])
  have hD : D ∈ 𝔐.sets := set0 (by unfold ApX New; bdd [G.sig, Fn0.fst, Fn0.snd])
  have w : WO D L := w0.sub hD fun x h => h.1.1
  have l := w.toLin
  have l' : Lin D' L := (w0.sub hD' fun x h => h.1).toLin
  have up (z : 𝔐.N) (h : z ∈ D) : z ∈ D' := h.1
  have hL := l.graph
  have ltL {p q : 𝔐.N} : Less L p q ↔ fst p < fst q ∨ (fst p = fst q ∧ snd p < snd q) := by
    refine mem_relSet.trans (or_congr Iff.rfl (and_congr_right fun _ => ?_))
    rw [g00, g00]
    exact ⟨fun h => (h.resolve_left (RCA0.irrefl _)).2, fun h => .inr ⟨rfl, h⟩⟩
  have mb {i : 𝔐.N} (hi : i < x + 1) : pair (i + i + 1) 0 ∈ D := ⟨⟨⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact dbl_lt hi⟩, fun j _ _ => snd_pair _ _⟩, fun j _ e => by rw [fst_pair] at e; exact absurd e.symm dbl_ne⟩
  have mn' {i s : 𝔐.N} (hi : i < x + 1) : pair (i + i) s ∈ D' := ⟨⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact (lt_succ_self _).trans (dbl_lt hi)⟩, fun j _ e => by rw [fst_pair] at e; exact absurd e dbl_ne⟩
  have mn {i s : 𝔐.N} (hi : i < x + 1) (hs : New g i s) : pair (i + i) s ∈ D := ⟨mn' hi, fun j _ e => by rw [fst_pair] at e; rw [snd_pair, ← dbl_inj e]; exact hs⟩
  have odd {p i : 𝔐.N} (hp : p ∈ D') (e : fst p = i + i + 1) : snd p = 0 := hp.2 i (by rw [e]; exact (lt_succ_le _ _).mpr (le_self_add.trans (lt_succ_self _).le)) e
  have evn {p i : 𝔐.N} (hp : p ∈ D) (e : fst p = i + i) : New g i (snd p) := hp.2 i (by rw [e]; exact (lt_succ_le _ _).mpr le_self_add) e
  have ltb {p i : 𝔐.N} (h : Less L p (pair (i + i + 1) 0)) : fst p < i + i + 1 := by
    rcases ltL.mp h with q | ⟨-, q⟩
    · rwa [fst_pair] at q
    · rw [snd_pair] at q; exact absurd q (not_lt_zero _)
  have gtb {p i : 𝔐.N} (hp : p ∈ D') (h : Less L (pair (i + i + 1) 0) p) : i + i + 1 < fst p := by
    rcases ltL.mp h with q | ⟨q, r⟩
    · rwa [fst_pair] at q
    · rw [fst_pair] at q; rw [snd_pair, odd hp q.symm] at r; exact absurd r (RCA0.irrefl _)
  -- the number β
  obtain ⟨B, B1, B2, B3⟩ := exists_seq (R := fun k p => ∃ c, c < x + 1 ∧ (k + c = x ∧ p = pair (c + c + 1) 0)) (by bdd) (x + 1) fun k hk => by
    obtain ⟨c, hc⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp hk)
    exact ⟨_, c, by rw [hc]; exact (lt_succ_le _ _).mpr le_add_self, hc.symm, rfl⟩
  have hB : B ∈ Pw D L := by
    refine ⟨B1, fun i hi => ?_, fun i hi j hj z => ?_⟩
    · obtain ⟨c, hc, -, e⟩ := B3 i (B2 ▸ hi); rw [e]; exact mb hc
    · obtain ⟨c, hc, e1, e⟩ := B3 i (B2 ▸ hi)
      obtain ⟨c', hc', e1', e'⟩ := B3 j (hj.trans (B2 ▸ hi))
      rw [e, e'] at z
      have := ltb z
      rw [fst_pair] at this
      have q : c < c' := by
        by_contra q
        have := add_lt_add_of_lt_of_le hj (not_lt.mp q)
        rw [e1, e1'] at this; exact RCA0.irrefl _ this
      exact absurd ((dbl_lt q).trans (lt_succ_self _)) (not_lt.mpr ((lt_succ_le _ _).mp (this.trans (lt_succ_self _))))
  have hB' : B ∈ Pw D' L := pw_up up hB
  have Bat {i : 𝔐.N} (hi : i < x + 1) : ∃ k, k < len B ∧ ent B k = pair (i + i + 1) 0 := by
    obtain ⟨k, hk⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp hi)
    have ka : k < x + 1 := (lt_succ_le _ _).mpr (hk ▸ le_add_self)
    obtain ⟨c, -, e1, e⟩ := B3 k ka
    obtain rfl : c = i := add_left_cancel (a := k) (e1.trans (hk.trans (add_comm _ _)))
    exact ⟨k, B2.symm ▸ ka, e⟩
  have b0 : 0 < len B := by rw [B2]; exact pos_iff_ne_zero.mpr (succ_ne_zero _)
  -- the elements of a block 2t against the exponents of β
  have side {p t c : 𝔐.N} (e : fst p = t + t) : (Less L p (pair (c + c + 1) 0) ↔ t < c + 1) ∧ (Less L (pair (c + c + 1) 0) p ↔ c < t) ∧ p ≠ pair (c + c + 1) 0 := by
    have ne : p ≠ pair (c + c + 1) 0 := fun q => dbl_ne (e.symm.trans (by rw [q, fst_pair]))
    have a (h : t < c + 1) : Less L p (pair (c + c + 1) 0) := ltL.mpr (.inl (by rw [e, fst_pair]; exact (lt_succ_le _ _).mpr (add_le_add ((lt_succ_le _ _).mp h) ((lt_succ_le _ _).mp h))))
    have b (h : c < t) : Less L (pair (c + c + 1) 0) p := ltL.mpr (.inl (by rw [e, fst_pair]; exact dbl_lt h))
    have as {u v : 𝔐.N} (h : Less L u v) (k : Less L v u) : False := by
      rcases ltL.mp h with h | ⟨h, h'⟩ <;> rcases ltL.mp k with k | ⟨k, k'⟩
      · exact RCA0.irrefl _ (h.trans k)
      · exact RCA0.irrefl _ (k ▸ h)
      · exact RCA0.irrefl _ (h ▸ k)
      · exact RCA0.irrefl _ (h'.trans k')
    refine ⟨⟨fun h => ?_, a⟩, ⟨fun h => ?_, b⟩, ne⟩
    · by_contra q; exact as h (b ((succ_le _ _).mp (not_lt.mp q)))
    · by_contra q; exact as h (a ((lt_succ_le _ _).mpr (not_lt.mp q)))
  obtain ⟨F, hF, dec⟩ := H D L w B hB
  obtain ⟨T, hT, dT⟩ := dat_sig l' hB'
  -- the question for t and k
  let Q (t s y P : 𝔐.N) : Prop := ((ClsF D' L B y ∧ T P y) ∧ ((∃ p, p < len y ∧ ent y p = B) ∧ ((∃ p, p < len y ∧ ent y p = s) ∧ ∀ p, p < len y → ∀ i, i < len (ent y p) → InB B (ent (ent y p) i) ∨ InB s (ent (ent y p) i)))) ∧
    ((∀ i, i < len s → ent s i ∈ D' ∧ fst (ent s i) = t + t) ∧ ∀ i, i < len s → ∀ j, j < i → Less L (ent s i) (ent s j))
  have hQ : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Q (v 0) (v 1) (v 2) (v 3) := by simp only [Q]; bdd [clsF_sig l' B, hT.app2, InB.sig, Fn0.memF hD', Fn0.less hL, Fn0.fst, Fn0.len, Fn0.ent]
  -- decreasing sequences in a block
  have rev {k : 𝔐.N} {f : 𝔐.N → 𝔐.N} (hf : Fn0 fun v : Fin 1 → 𝔐.N => f (v 0)) (inc : ∀ i, i < k → ∀ j, j < i → Less L (f j) (f i)) : ∃ s, IsSeq s ∧ len s = k ∧ (∀ i, i < k → ∃ j, j < k ∧ ent s i = f j) ∧ Dec L s := by
    obtain ⟨s, s1, s2, s3⟩ := exists_seq (R := fun i p => ∃ j, j < k ∧ (i + j + 1 = k ∧ p = f j)) (by bdd [hf.app1]) k fun i hi => by
      obtain ⟨j, hj⟩ := le_iff_exists_add.mp ((succ_le _ _).mpr hi)
      exact ⟨_, j, (succ_le _ _).mp (by rw [hj, add_right_comm]; exact add_le_add_left le_add_self _), by rw [hj, add_right_comm], rfl⟩
    refine ⟨s, s1, s2, fun i hi => by obtain ⟨j, hj, -, e⟩ := s3 i hi; exact ⟨j, hj, e⟩, fun i hi j hj => ?_⟩
    obtain ⟨a, ha, a1, a2⟩ := s3 i (s2 ▸ hi)
    obtain ⟨b, hb, b1, b2⟩ := s3 j (hj.trans (s2 ▸ hi))
    rw [a2, b2]
    refine inc b hb a (not_le.mp fun q => ?_)
    have := add_lt_add_of_lt_of_le hj q
    rw [add_right_cancel (a1.trans b1.symm)] at this; exact RCA0.irrefl _ this
  -- a formula that fails: every question is answered by yes
  have yes {t s y P : 𝔐.N} (ht : t < x + 1) (inf : ¬ ∃ y, ∀ z, R t y z) (q : Q t s y P) : P ∈ F := by
    obtain ⟨⟨⟨q1, q2⟩, q3, q4, q5⟩, q6, q7⟩ := q
    have tup : ∀ k, ∃ e, Tup D L k e ∧ ∀ i, i < k → fst (ent e i) = t + t := by
      refine induction _ (Sig1.mk (R := fun v e => Tup D L (v 0) e ∧ ∀ i, i < v 0 → fst (ent e i) = t + t) (by bdd [Fn0.tup l, Fn0.fst, Fn0.ent])) ⟨0, ⟨isSeq_zero, len_zero, fun i hi => absurd hi (not_lt_zero i), fun i hi => absurd hi (not_lt_zero i)⟩, fun i hi => absurd hi (not_lt_zero i)⟩ ?_
      rintro k ⟨e, T, he⟩
      obtain ⟨s, s1, s2⟩ := new_ex hR G inf e
      obtain ⟨e', c1, c2, c3⟩ := exists_seq (R := fun i p => (i < k ∧ p = ent e i) ∨ (i = k ∧ p = pair (t + t) s)) (by bdd [Fn0.ent]) (k + 1) fun i hi => by
        rcases (lt_succ _ _).mp hi with q | q
        exacts [⟨_, .inl ⟨q, rfl⟩⟩, ⟨_, .inr ⟨q, rfl⟩⟩]
      have v1 {i : 𝔐.N} (hi : i < k) : ent e' i = ent e i := ((c3 i (hi.trans (lt_succ_self k))).resolve_right fun q => hi.ne q.1).2
      have v2 : ent e' k = pair (t + t) s := ((c3 k (lt_succ_self k)).resolve_left fun q => RCA0.irrefl _ q.1).2
      refine ⟨e', ⟨c1, c2, fun i hi => ?_, fun i hi j hj => ?_⟩, fun i hi => ?_⟩ <;> rcases (lt_succ _ _).mp hi with q | rfl
      · rw [v1 q]; exact T.dom i q
      · rw [v2]; exact mn ht s2
      · rw [v1 q, v1 (hj.trans q)]; exact T.inc i q j hj
      · rw [v1 hj, v2]; exact ltL.mpr (.inr ⟨by rw [fst_pair]; exact he j hj, by rw [snd_pair]; exact ((snd_le _).trans (ent_le _ _)).trans_lt s1⟩)
      · rw [v1 q]; exact he i q
      · rw [v2, fst_pair]
    obtain ⟨e, E, he⟩ := tup (len s)
    obtain ⟨s', a1, a2, a3, a4⟩ := rev (f := fun i => ent e i) (.ent (.const e) (.var 0)) E.inc
    have a5 (i : 𝔐.N) (hi : i < len s') : ent s' i ∈ D ∧ fst (ent s' i) = t + t := by obtain ⟨j, hj, r⟩ := a3 i (a2 ▸ hi); rw [r]; exact ⟨E.dom j hj, he j hj⟩
    have cy := (closed_iff l' hB').mpr q1
    obtain ⟨c, c1, c2⟩ := occ_ren l' hB' cy q5 (fun i hi => (q6 i hi).1) q7 (fun i hi => up _ (a5 i hi).1) a4 a2 fun i hi k hk => by
      obtain ⟨d, -, -, r⟩ := B3 k (B2 ▸ hk)
      have u := side (c := d) (q6 i hi).2; have v := side (c := d) (a5 i (a2.symm ▸ hi)).2
      rw [r]; exact ⟨⟨u.1.trans v.1.symm, u.2.1.trans v.2.1.symm⟩, u.2.2, v.2.2⟩
    have dP := (dT y cy.tup.dom P).mpr q2
    obtain ⟨k1, k2⟩ := (occ_copy l' hB' cy dP).mpr c1
    have cl := c1.tup.len
    have cD (p : 𝔐.N) (hp : p < len c) : ent c p ∈ Pw D L := by
      have h := k1.tup.dom p hp
      refine ⟨h.1, fun i hi => ?_, h.2.2⟩
      rcases c2 p (cl ▸ hp) i hi with ⟨k, hk, r⟩ | ⟨k, hk, r⟩
      · rw [← r]; exact hB.2.1 k hk
      · rw [← r]; exact (a5 k hk).1
    exact (dec P).mpr ⟨c, (closed_iff l hB).mpr ((clsF_abs up cD).mpr ((closed_iff l' hB').mp k1)), (dat_abs up cD).mpr k2⟩
  -- a formula that holds: some question is answered by no
  have no {t : 𝔐.N} (ht : t < x + 1) (h : ∃ y, ∀ z, R t y z) : ∃ s y P, Q t s y P ∧ ¬ P ∈ F := by
    obtain ⟨b, hb⟩ := new_bd G h
    obtain ⟨s, a1, a2, a3, a4⟩ := rev (k := b + 1 + 1) (f := fun i => pair (t + t) i) (by bdd) fun i _ j hj => ltL.mpr (.inr ⟨by rw [fst_pair, fst_pair], by rw [snd_pair, snd_pair]; exact hj⟩)
    have a5 (i : 𝔐.N) (hi : i < len s) : ent s i ∈ D' ∧ fst (ent s i) = t + t := by obtain ⟨j, hj, r⟩ := a3 i (a2 ▸ hi); rw [r]; exact ⟨mn' ht, fst_pair _ _⟩
    have top (i : 𝔐.N) (hi : i < len s) : Less L (ent s i) (ent B 0) := by
      obtain ⟨c, -, e1, e⟩ := B3 0 (B2 ▸ b0)
      rw [zero_add] at e1; rw [e]
      exact (side (a5 i hi).2).1.mpr (e1 ▸ ht)
    obtain ⟨y, y1, ⟨pb, hpb, eb⟩, ⟨ps, hps, es⟩, y4⟩ := occ_two l' hB' b0 (a4.pw l' a1 fun i hi => (a5 i hi).1) top
    obtain ⟨P, hP⟩ := datB_ex l' hB' y1.tup.dom
    refine ⟨s, y, P, ⟨⟨⟨(closed_iff l' hB').mp y1, (dT y y1.tup.dom P).mp hP⟩, ⟨pb, hpb, eb⟩, ⟨ps, hps, es⟩, y4⟩, a5, a4⟩, fun hF => ?_⟩
    obtain ⟨c, c1, c2⟩ := (dec P).mp hF
    have K : CopB D' L B y c := (dat_iff hP ((tup_abs up c1.tup.dom).mp c1.tup)).mp ((dat_abs up c1.tup.dom).mp c2)
    have C := K.form l' hB' y1
    have cl := C.seq.2
    -- β goes to β
    obtain ⟨p0, hp0, z0⟩ := y1.zero
    have cb : ent c pb = B := (add_nil ((C.dom p0 hp0).2.1.trans z0)).mp ((C.map p0 hp0 pb hpb).mp (.inl ⟨z0, eb⟩))
    -- the image of s lies in the same block
    have ls : len (ent y ps) = b + 1 + 1 := by rw [es, a2]
    have here (i : 𝔐.N) (hi : i < b + 1 + 1) : ent (ent c ps) i ∈ D ∧ fst (ent (ent c ps) i) = t + t := by
      have d : ent (ent c ps) i ∈ D := (c1.tup.dom ps (cl.symm ▸ hps)).2.1 i (by rw [(C.dom ps hps).2.1, ls]; exact hi)
      have hi' : i < len (ent y ps) := ls.symm ▸ hi
      have si := (a5 i (a2.symm ▸ hi)).2
      refine ⟨d, le_antisymm ?_ ?_⟩
      · obtain ⟨k, hk, r⟩ := Bat ht
        have := (C.exp ps hps i hi' pb hpb k (by rw [eb]; exact hk)).mp (by rw [es, eb, r]; exact (side si).1.mpr (lt_succ_self t))
        rw [cb, r] at this; exact (lt_succ_le _ _).mp (ltb this)
      · rcases zero_or_succ t with rfl | ⟨u, rfl⟩
        · rw [zero_add]; exact zero_le
        · obtain ⟨k, hk, r⟩ := Bat ((lt_succ_self u).trans ht)
          have := (C.exp pb hpb k (by rw [eb]; exact hk) ps hps i hi').mp (by rw [es, eb, r]; exact (side si).2.1.mpr (lt_succ_self u))
          rw [cb, r] at this
          have := (succ_le _ _).mpr (gtb (up _ d) this)
          rwa [show u + 1 + (u + 1) = u + u + 1 + 1 by ring]
    -- so there are too many stages
    have grow : ∀ i, i < b + 1 + 1 → snd (ent (ent c ps) i) + i ≤ b := by
      refine indF (P := fun i => i < b + 1 + 1 → snd (ent (ent c ps) i) + i ≤ b) (by bdd [Fn0.snd, Fn0.ent]) (fun hi => ?_) fun i ih hi => ?_
      · obtain ⟨d, e⟩ := here 0 hi
        rw [RCA0.add_zero]; exact hb _ (evn d e)
      · have hi0 := (lt_succ_self i).trans hi
        have a := (C.exp ps hps (i + 1) (ls.symm ▸ hi) ps hps i (ls.symm ▸ hi0)).mp (by rw [es]; exact a4 (i + 1) (a2.symm ▸ hi) i (lt_succ_self i))
        rcases ltL.mp a with q | ⟨-, q⟩
        · rw [(here _ hi).2, (here i hi0).2] at q; exact absurd q (RCA0.irrefl _)
        · refine le_trans ?_ (ih hi0)
          rw [← _root_.add_assoc, add_right_comm]; exact add_le_add_left ((succ_le _ _).mpr q) i
    exact absurd ((lt_succ_self b).trans_le (le_add_self.trans (grow (b + 1) (lt_succ_self _)))) (RCA0.irrefl _)
  -- induction for Σ⁰₁
  have key : ∀ t, ∃ w, t < x + 1 → Q t (fst w) (fst (snd w)) (snd (snd w)) ∧ ¬ snd (snd w) ∈ F := by
    have pack {t : 𝔐.N} (h : ∃ s y P, Q t s y P ∧ ¬ P ∈ F) : ∃ w, t < x + 1 → Q t (fst w) (fst (snd w)) (snd (snd w)) ∧ ¬ snd (snd w) ∈ F := by
      obtain ⟨s, y, P, h⟩ := h; exact ⟨pair s (pair y P), fun _ => by simp only [fst_pair, snd_pair]; exact h⟩
    refine induction _ (Sig1.mk (R := fun v w => v 0 < x + 1 → Q (v 0) (fst w) (fst (snd w)) (snd (snd w)) ∧ ¬ snd (snd w) ∈ F) (by bdd [hQ.app4, Fn0.memF hF, Fn0.fst, Fn0.snd])) (pack (no (pos_iff_ne_zero.mpr (succ_ne_zero _)) h0)) ?_
    rintro t ⟨w, hw⟩
    by_cases ht : t + 1 < x + 1
    · have h1 := hw ((lt_succ_self t).trans ht)
      refine pack (no ht (hs t ?_))
      by_contra inf; exact h1.2 (yes ((lt_succ_self t).trans ht) inf h1.1)
    · exact ⟨0, fun h => absurd h ht⟩
  obtain ⟨w, hw⟩ := key x
  have h1 := hw (lt_succ_self x)
  by_contra inf; exact h1.2 (yes (lt_succ_self x) inf h1.1)

end LogicUnity.CrossRepo.WeakBase

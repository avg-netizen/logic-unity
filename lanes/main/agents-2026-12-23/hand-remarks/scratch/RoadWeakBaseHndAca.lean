import LogicUnity.CrossRepo.RoadWeakBaseCltOrd
import LogicUnity.CrossRepo.RoadWeakBaseNamLea
import LogicUnity.CrossRepo.RoadWeakBaseOccCls
import LogicUnity.CrossRepo.RoadWeakBaseMifFun

/-!
# WEAK BASE: ACA₀ at the level with one named map

The worlds are ω^X (`Pw D L`), the maps ξ ↦ β + ξ. As for closed sets of names in N(X) (`wo_iff`, `ca_iff_clos`), in every model of RCA₀:

* **`pw_iff`**: "ω^X is a well-order for every well-order X" is ACA₀. If this holds, it holds for ω^ω, so the terms of N(X) are well-ordered, and N(X) = ω^(terms) is; then `ca_of_wo`.
* **`leaFB_iff`**: "for every well-order X and every β one function gives the least copies of all closed tuples" is ACA₀. The converse uses only β = 0 and the tuples 0, ω^(x₀), …, ω^(x_(m−1)): their least copy shows the first m elements of X.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Hnd
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### ω^X as a well-order -/

/-- The terms are well-ordered, if ω^ω is a well-order. -/
theorem td_wo_of {D L : Set 𝔐.N} (w : WO D L) (w2 : WO (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐))) : WO (TD D) (TL L) := by
  have l := w.toLin
  have lt := td_lin l
  refine { toLin := lt, nd := ?_ }
  rintro ⟨F, f, hd, hl⟩
  -- the least first part
  obtain ⟨o, ⟨n, hn⟩, ho⟩ : ∃ o, (∃ n, fst (f.val n) = o) ∧ ∀ k, ¬ OLt L (fst (f.val k)) o := by
    by_cases z : ∃ n, fst (f.val n) = 0
    · exact ⟨0, z, fun k h => olt_zero _ h⟩
    have sc (k : 𝔐.N) : ∃ s, s ∈ D ∧ fst (f.val k) = s + 1 := by
      rcases (hd k).2.1 with e | ⟨s, -, e, hs⟩
      exacts [absurd ⟨k, e⟩ z, ⟨s, hs, e⟩]
    obtain ⟨p, p1, p2⟩ := w.min_val (S := fun p => f.val (fst p) = snd p) (f.graph (.fst (.var 0)) (.snd (.var 0))) (g := fun p => prd (fst (snd p))) (.prd (.fst (.snd (.var 0))))
      (fun p hp => by obtain ⟨s, hs, e⟩ := sc (fst p); rw [hp] at e; rw [e, prd_succ]; exact hs) (a := pair 0 (f.val 0)) (by rw [fst_pair, snd_pair])
    refine ⟨_, ⟨fst p, rfl⟩, fun k h => ?_⟩
    obtain ⟨s, -, e⟩ := sc (fst p)
    obtain ⟨t, -, e'⟩ := sc k
    have := p2 (pair k (f.val k)) (by rw [fst_pair, snd_pair])
    rw [snd_pair, ← p1, e, e', prd_succ, prd_succ] at this
    rw [e, e', olt_succ] at h; exact this h
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := w2.min_val (S := fun p => f.val (fst p) = snd p ∧ fst (snd p) = o) (by bdd [f.graph, Fn0.fst, Fn0.snd]) (g := fun p => snd (snd p)) (.snd (.snd (.var 0)))
    (fun p hp => by rw [← hp.1]; exact (hd _).2.2) (a := pair n (f.val n)) ⟨by rw [fst_pair, snd_pair], by rw [snd_pair]; exact hn⟩
  rw [← p1] at p2 p3
  rcases tl.mp (hl (fst p)) with h | ⟨h, h'⟩
  · rw [p2] at h; exact ho _ h
  · have := p3 (pair (fst p + 1) (f.val (fst p + 1))) ⟨by rw [fst_pair, snd_pair], by rw [snd_pair]; exact h.trans p2⟩
    rw [snd_pair] at this; exact this h'

/-- **"ω^X is a well-order for every well-order X" is ACA₀**, in every model of RCA₀. -/
theorem pw_iff : (∀ D L : Set 𝔐.N, WO D L → WO (Pw D L) (LexL L)) ↔ SigmaCA 𝔐 :=
  ⟨fun H => ca_of_wo fun _ _ w => H _ _ (td_wo_of w (H _ _ nat_wo)), fun A _ _ w => pw_wo A w⟩

/-! ### One function to all least copies -/

/-- One function gives the least copy of every closed tuple, for the one order (D, L) and the one B. -/
def LeaFB (D L : Set 𝔐.N) (B : 𝔐.N) : Prop := ∃ F, ∃ f : IsFun F, ∀ y, ClosedB D L B y → LeastB D L B y (f.val y)

theorem bnd_of_ca (A : SigmaCA 𝔐) : BPi1 𝔐 := fun R hR a t => by
  have h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ∀ w, R (v 1) (v 0) w := all_sig0 A (R := fun v w => R (v 1) (v 0) w) (by bdd [hR.app3])
  exact bounding (R := fun x y => ∀ w, R x y w) h.sig1 a t

/-- **ACA₀ gives this function**, for every well-order and every B. -/
theorem leaFB_of_ca (A : SigmaCA 𝔐) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) : LeaFB D L B := by
  have l := w.toLin
  have hc := sig_copF2 l B
  have hF : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => LeastF D L B (v 0) (v 1) :=
    hc.and (all_sig0 A (R := fun (v : Fin 2 → 𝔐.N) c' => CopF D L B (v 0) c' → ∀ p, p < len (v 0) → ¬ LexS L (ent c' p) (ent (v 1) p)) (by bdd [hc.app2, Fn0.lexS l.graph, Fn0.len, Fn0.ent]))
  obtain ⟨F, f, hf⟩ := Clr.uniformize (𝔐 := 𝔐) (R := fun y c => ClsF D L B y → LeastF D L B y c) (Sig0.sig1 (.imp (clsF_sig l B (.var 0)) hF)) fun y => by
    by_cases h : ClsF D L B y
    · have h' := (closed_iff l hB).mpr h
      obtain ⟨c, h1, h2⟩ := lea_of_bnd (bnd_of_ca A) D L w B hB y h'
      exact ⟨c, fun _ => ⟨h1.form l hB h', fun c' k => h2 c' (k.cop l h'.tup hB)⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  refine ⟨F, f, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hf y ((closed_iff l hB).mp hy)
  exact ⟨h1.cop l hy.tup hB, fun c' k => h2 c' (k.form l hB hy)⟩

/-- y is the tuple 0, ω^(a₀), …, ω^(a_(m−1)). -/
def FlB (m a y : 𝔐.N) : Prop :=
  IsSeq y ∧ (len y = m + 1 ∧ ∀ p, p < m + 1 → IsSeq (ent y p) ∧ ((p = 0 ∧ len (ent y p) = 0) ∨ ∃ k, k < p ∧ (p = k + 1 ∧ (len (ent y p) = 1 ∧ ent (ent y p) 0 = ent a k))))
theorem flB_sig {n : ℕ} {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => FlB (a v) (b v) (c v) := by
  refine Sig0.app3 (P := FlB) ?_ ha hb hc; unfold FlB; bdd [Fn0.isSeq, Fn0.len, Fn0.ent]

theorem flB_ex (m a : 𝔐.N) : ∃ y, FlB m a y :=
  exists_seq (R := fun p z => IsSeq z ∧ ((p = 0 ∧ len z = 0) ∨ ∃ k, k < p ∧ (p = k + 1 ∧ (len z = 1 ∧ ent z 0 = ent a k)))) (by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]) (m + 1) fun p _ => by
    rcases zero_or_succ p with rfl | ⟨k, rfl⟩
    · exact ⟨0, isSeq_zero, .inl ⟨rfl, len_zero⟩⟩
    · obtain ⟨z, h1, h2, h3⟩ := seq_fn (g := fun _ : 𝔐.N => ent a k) (.const _) 1
      exact ⟨z, h1, .inr ⟨k, lt_succ_self k, rfl, h2, h3 0 zero_lt_one'⟩⟩

theorem FlB.zero {m a y : 𝔐.N} (h : FlB m a y) : len (ent y 0) = 0 := by
  rcases (h.2.2 0 (zero_le.trans_lt (lt_succ_self m))).2 with q | ⟨k, -, q, -⟩
  exacts [q.2, absurd q.symm (succ_ne_zero k)]
theorem FlB.succ {m a y k : 𝔐.N} (h : FlB m a y) (hk : k < m) : len (ent y (k + 1)) = 1 ∧ ent (ent y (k + 1)) 0 = ent a k := by
  rcases (h.2.2 (k + 1) (add_lt_add_left hk 1)).2 with q | ⟨j, -, q, q'⟩
  · exact absurd q.1 (succ_ne_zero k)
  · obtain rfl := add_right_cancel q; exact q'

section
variable {D L : Set 𝔐.N} (l : Lin D L) {m a y : 𝔐.N} (T : Tup D L m a) (h : FlB m a y)
include l T h

theorem flB_tup : Tup (Pw D L) (LexL L) (len y) y := by
  refine ⟨h.1, rfl, fun p hp => ?_, fun p hp q hq => lexL.mpr ?_⟩
  · have hp := h.2.1 ▸ hp
    refine ⟨(h.2.2 p hp).1, ?_⟩
    rcases zero_or_succ p with rfl | ⟨k, rfl⟩
    · have no {i : 𝔐.N} (hi : i < len (ent y 0)) : False := not_lt_zero i (h.zero ▸ hi)
      exact ⟨fun i hi => (no hi).elim, fun i hi => (no hi).elim⟩
    · have hk := lt_of_add_lt_add_right hp
      obtain ⟨e1, e2⟩ := h.succ hk
      refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
      · obtain rfl := lt_one (e1 ▸ hi); rw [e2]; exact T.dom k hk
      · obtain rfl := lt_one (e1 ▸ hi); exact absurd hj (not_lt_zero j)
  · have hp := h.2.1 ▸ hp
    rcases zero_or_succ p with rfl | ⟨k, rfl⟩
    · exact absurd hq (not_lt_zero q)
    have hk := lt_of_add_lt_add_right hp
    obtain ⟨e1, e2⟩ := h.succ hk
    rcases zero_or_succ q with rfl | ⟨j, rfl⟩
    · exact ⟨0, by rw [e1]; exact zero_lt_one', zero_le, fun i hi => absurd hi (not_lt_zero i), .inl h.zero.symm⟩
    · have hj := lt_of_add_lt_add_right hq
      obtain ⟨f1, f2⟩ := h.succ (hj.trans hk)
      rw [lexS_one f1 e1, f2, e2]; exact T.inc k hk j hj

omit l T in
theorem flB_eq {p q : 𝔐.N} (hp : p < m + 1) (hq : q < m + 1) (T : Tup D L m a) (l : Lin D L) : ent y p = ent y q ↔ p = q := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have t := flB_tup l T h
  exact (t.eq_iff (pw_lin l) (h.2.1.symm ▸ hp) (h.2.1.symm ▸ hq)).mp e

theorem flB_add {p q : 𝔐.N} (hp : p < m + 1) (hq : q < m + 1) : AddR L 0 (ent y p) (ent y q) ↔ q = p :=
  (nil_add len_zero isSeq_zero (h.2.2 p hp).1 (h.2.2 q hq).1).trans (flB_eq h hq hp T l)

theorem flB_closed : ClosedB D L 0 y := by
  have ln := h.2.1
  refine (closed_iff l pw_nil).mpr ⟨flB_tup l T h, ⟨0, ln ▸ zero_le.trans_lt (lt_succ_self m), h.zero⟩, fun p hp k hk => ?_, fun q hq _ => ⟨q, hq, (flB_add l T h (ln ▸ hq) (ln ▸ hq)).mpr rfl⟩⟩
  rcases zero_or_succ k with rfl | ⟨j, rfl⟩
  · exact ⟨0, ln ▸ zero_le.trans_lt (lt_succ_self m), h.zero, fun i hi => absurd hi (not_lt_zero i)⟩
  · have kl := lt_of_add_lt_add_right hk
    rcases zero_or_succ p with rfl | ⟨i, rfl⟩
    · rw [h.zero] at kl; exact absurd kl (not_lt_zero j)
    · have e := (h.succ (lt_of_add_lt_add_right (ln ▸ hp))).1
      rw [e] at kl
      obtain rfl := lt_one kl
      exact ⟨i + 1, hp, by rw [e, zero_add], fun _ _ => rfl⟩

/-- All these tuples are copies of each other. -/
theorem flB_cop {a' y' : 𝔐.N} (T' : Tup D L m a') (h' : FlB m a' y') : CopF D L 0 y y' := by
  have ln := h.2.1
  refine ⟨⟨h'.1, h'.2.1.trans ln.symm⟩, fun p hp => ?_, fun p hp i hi q hq j hj => ?_, fun p hp q hq => ?_, fun q _ => iff_of_false (lexS_nil len_zero) (lexS_nil len_zero)⟩
  · have hp := ln ▸ hp
    have e : len (ent y' p) = len (ent y p) := by
      rcases zero_or_succ p with rfl | ⟨k, rfl⟩
      · rw [h.zero, h'.zero]
      · have hk := lt_of_add_lt_add_right hp; rw [(h.succ hk).1, (h'.succ hk).1]
    exact ⟨(h'.2.2 p hp).1, e, fun i hi => ((flB_tup l T' h').dom p (h'.2.1.symm ▸ hp)).2.1 i (e.symm ▸ hi)⟩
  · have hp := ln ▸ hp; have hq := ln ▸ hq
    rcases zero_or_succ p with rfl | ⟨k, rfl⟩
    · rw [h.zero] at hi; exact absurd hi (not_lt_zero i)
    rcases zero_or_succ q with rfl | ⟨k', rfl⟩
    · rw [h.zero] at hj; exact absurd hj (not_lt_zero j)
    have hk := lt_of_add_lt_add_right hp; have hk' := lt_of_add_lt_add_right hq
    obtain rfl := lt_one ((h.succ hk).1 ▸ hi); obtain rfl := lt_one ((h.succ hk').1 ▸ hj)
    rw [(h.succ hk).2, (h.succ hk').2, (h'.succ hk).2, (h'.succ hk').2]
    exact (T.lt_iff l hk hk').trans (T'.lt_iff l hk hk').symm
  · exact (flB_add l T h (ln ▸ hp) (ln ▸ hq)).trans (flB_add l T' h' (ln ▸ hp) (ln ▸ hq)).symm

/-- **The least copy shows the first m elements.** -/
theorem flB_least {c : 𝔐.N} (hc : LeastB D L 0 y c) : ∃ e, LeastTup D L m e ∧ FlB m e c := by
  have hy := flB_closed l T h
  have F := hc.1.form l pw_nil hy
  have ln := h.2.1
  obtain ⟨e, e1, e2, e3⟩ := seq_fn (g := fun k => ent (ent c (k + 1)) 0) (.ent (.ent (.const c) (.add (.var 0) (.const 1))) (.const 0)) m
  have pl {k : 𝔐.N} (hk : k < m) : k + 1 < len y := ln ▸ add_lt_add_left hk 1
  have E : Tup D L m e := by
    refine ⟨e1, e2, fun k hk => ?_, fun k hk j hj => ?_⟩
    · rw [e3 k hk]; exact (F.dom _ (pl hk)).2.2 0 ((h.succ hk).1.symm ▸ zero_lt_one')
    · rw [e3 k hk, e3 j (hj.trans hk)]
      refine (F.exp _ (pl (hj.trans hk)) 0 ((h.succ (hj.trans hk)).1.symm ▸ zero_lt_one') _ (pl hk) 0 ((h.succ hk).1.symm ▸ zero_lt_one')).mp ?_
      rw [(h.succ hk).2, (h.succ (hj.trans hk)).2]; exact T.inc k hk j hj
  have fc : FlB m e c := ⟨F.seq.1, F.seq.2.trans ln, fun p hp => by
    obtain ⟨a1, a2, -⟩ := F.dom p (ln ▸ hp)
    refine ⟨a1, ?_⟩
    rcases zero_or_succ p with rfl | ⟨k, rfl⟩
    · exact .inl ⟨rfl, a2.trans h.zero⟩
    · have hk := lt_of_add_lt_add_right hp
      exact .inr ⟨k, lt_succ_self k, rfl, a2.trans (h.succ hk).1, (e3 k hk).symm⟩⟩
  refine ⟨e, ⟨E, fun e' E' k hk q => ?_⟩, fc⟩
  obtain ⟨c', hc'⟩ := flB_ex m e'
  refine hc.2 c' ((flB_cop l T h E' hc').cop l hy.tup pw_nil) _ (pl hk) ?_
  rw [lexS_one (hc'.succ hk).1 (fc.succ hk).1, (hc'.succ hk).2, (fc.succ hk).2]; exact q
end

/-- For one infinite order: the function to the least copies, for β = 0, gives the first m elements for all m. -/
theorem first_of_leaFB {D L : Set 𝔐.N} (l : Lin D L) (inf : ∀ m, ∃ e, Tup D L m e) (H : LeaFB D L 0) : ∃ F, ∃ f : IsFun F, ∀ m, LeastTup D L m (f.val m) := by
  obtain ⟨G, g, hg⟩ := H
  let Q (m e w : 𝔐.N) : Prop := Tup D L m (fst w) ∧ (FlB m (fst w) (fst (snd w)) ∧ (g.val (fst (snd w)) = snd (snd w) ∧ (FlB m e (snd (snd w)) ∧ (IsSeq e ∧ len e = m))))
  obtain ⟨F, f, hf⟩ := Clr.uniformize (𝔐 := 𝔐) (R := fun m e => ∃ w, Q m e w) (Sig1.mk (R := fun v w => Q (v 0) (v 1) w) (by simp only [Q]; bdd [Fn0.tup l, flB_sig, g.graph, Fn0.isSeq, Fn0.len, Fn0.fst, Fn0.snd])) fun m => by
    obtain ⟨a, T⟩ := inf m
    obtain ⟨y, h⟩ := flB_ex m a
    obtain ⟨e, h1, h2⟩ := flB_least l T h (hg y (flB_closed l T h))
    exact ⟨e, pair a (pair y (g.val y)), by simp only [Q, fst_pair, snd_pair]; exact ⟨T, h, trivial, h2, h1.1.seq, h1.1.len⟩⟩
  refine ⟨F, f, fun m => ?_⟩
  obtain ⟨w, T, h, q, h2, h3, h4⟩ := hf m
  obtain ⟨e, k1, k2⟩ := flB_least l T h (hg _ (flB_closed l T h))
  rw [q] at k2
  have : f.val m = e := seq_ext h3 k1.1.seq (h4.trans k1.1.len.symm) fun k hk => (h2.succ (h4 ▸ hk)).2.symm.trans (k2.succ (h4 ▸ hk)).2
  rw [this]; exact k1

/-- **For ξ ↦ β + ξ: "along every well-order, for every β, one function gives the least copies of all closed tuples" is ACA₀**, in every model of RCA₀. -/
theorem leaFB_iff : (∀ D L : Set 𝔐.N, WO D L → ∀ B, B ∈ Pw D L → LeaFB D L B) ↔ SigmaCA 𝔐 :=
  ⟨fun H => ca_of_first fun D L w inf => first_of_leaFB w.toLin inf (H D L w 0 pw_nil), fun A _ _ w _ hB => leaFB_of_ca A w hB⟩

end LogicUnity.CrossRepo.WeakBase.Hnd
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.pw_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.leaFB_iff

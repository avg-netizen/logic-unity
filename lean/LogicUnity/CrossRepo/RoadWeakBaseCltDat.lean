import LogicUnity.CrossRepo.RoadWeakBaseCltReal

/-!
# WEAK BASE: patterns as finite data, in every model of RCA₀

* A datum is a number D: the number of places `fst D` and seven coded 0/1-sequences for the relations `datR D`. `Fm D`: these sequences have the fixed length and no superfluous 1. So a datum is determined by its relations (`dat_uniq`).
* **`AxD D`**: D is a datum and its relations satisfy the list `Axm`. This is a bounded condition on D (`sig_axD`).
* `ax_of_closed`: **the datum of a closed tuple of names satisfies the list**; `closed_of_ax`: **every D with `AxD D` is realized by a closed tuple of names**; together `axD_iff`.
* `cop_closed`: every copy of a closed tuple is closed. `CopD D' L D c`: c is a copy of the datum D.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Characteristic sequences -/

/-- The place of a triple. -/
def tri (a b c : 𝔐.N) : 𝔐.N := pair a (pair b c)
theorem Fn0.tri {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Fn0 fun v => WeakBase.tri (a v) (b v) (c v) := ha.pair (hb.pair hc)
theorem pair_mono {x y x' y' : 𝔐.N} (h : x ≤ x') (k : y ≤ y') : pair x y ≤ pair x' y' := add_le_add (mul_le _ _ _ _ (add_le_add h k) (add_le_add h k)) h
theorem tri_lt {a b c n : 𝔐.N} (ha : a < n) (hb : b < n) (hc : c < n) : tri a b c < tri n n n + 1 := (lt_succ_le _ _).mpr (pair_mono ha.le (pair_mono hb.le hc.le))
theorem tri_inj {a b c a' b' c' : 𝔐.N} (h : tri a b c = tri a' b' c') : a = a' ∧ b = b' ∧ c = c' := ⟨(pair_inj h).1, pair_inj (pair_inj h).2⟩

/-- s is a 0/1-sequence for a set of triples below n. -/
def Chr (n s : 𝔐.N) : Prop := IsSeq s ∧ (len s = tri n n n + 1 ∧ ∀ i, i < len s → ent s i = 0 ∨ (ent s i = 1 ∧ ∃ a, a < n ∧ ∃ b, b < n ∧ ∃ c, c < n ∧ i = tri a b c))
theorem sig_chr {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Chr (a v) (b v) := by refine Sig0.app2 (P := Chr) ?_ ha hb; unfold Chr; bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.tri]

theorem chr_ex {Q : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hQ : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Q (v 0) (v 1) (v 2)) (n : 𝔐.N) : ∃ s, Chr n s ∧ ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → (ent s (tri a b c) = 1 ↔ Q a b c) := by
  obtain ⟨s, h1, h2, h3⟩ := exists_seq (R := fun i y => (y = 1 ∧ ∃ a, a < n ∧ ∃ b, b < n ∧ ∃ c, c < n ∧ (i = tri a b c ∧ Q a b c)) ∨ (y = 0 ∧ ¬ ∃ a, a < n ∧ ∃ b, b < n ∧ ∃ c, c < n ∧ (i = tri a b c ∧ Q a b c)))
    (by bdd [Fn0.tri, hQ.app3]) (tri n n n + 1) fun i _ => (Classical.em _).elim (fun h => ⟨1, .inl ⟨rfl, h⟩⟩) fun h => ⟨0, .inr ⟨rfl, h⟩⟩
  refine ⟨s, ⟨h1, h2, fun i hi => ?_⟩, fun a ha b hb c hc => ?_⟩
  · rcases h3 i (h2 ▸ hi) with ⟨e, a, ha, b, hb, c, hc, e', -⟩ | ⟨e, -⟩
    exacts [.inr ⟨e, a, ha, b, hb, c, hc, e'⟩, .inl e]
  · rcases h3 _ (tri_lt ha hb hc) with ⟨e, a', -, b', -, c', -, e', q⟩ | ⟨e, q⟩
    · obtain ⟨rfl, rfl, rfl⟩ := tri_inj e'; exact iff_of_true e q
    · exact iff_of_false (fun h => zero_lt_one'.ne (e.symm.trans h)) fun h => q ⟨a, ha, b, hb, c, hc, rfl, h⟩

theorem chr_uniq {n s t : 𝔐.N} (h : Chr n s) (k : Chr n t) (e : ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → (ent s (tri a b c) = 1 ↔ ent t (tri a b c) = 1)) : s = t := by
  refine seq_ext h.1 k.1 (h.2.1.trans k.2.1.symm) fun i hi => ?_
  rcases h.2.2 i hi with p | ⟨p, a, ha, b, hb, c, hc, q⟩
  · rcases k.2.2 i (k.2.1 ▸ h.2.1 ▸ hi) with r | ⟨r, a, ha, b, hb, c, hc, q⟩
    · rw [p, r]
    · subst q; exact absurd (p.symm.trans ((e a ha b hb c hc).mpr r)) zero_lt_one'.ne
  · subst q; rw [p, (e a ha b hb c hc).mp p]

/-! ### Data -/

/-- The parts of a datum. -/
noncomputable def d1 (D : 𝔐.N) : 𝔐.N := fst (snd D)
noncomputable def d2 (D : 𝔐.N) : 𝔐.N := fst (snd (snd D))
noncomputable def d3 (D : 𝔐.N) : 𝔐.N := fst (snd (snd (snd D)))
noncomputable def d4 (D : 𝔐.N) : 𝔐.N := fst (snd (snd (snd (snd D))))
noncomputable def d5 (D : 𝔐.N) : 𝔐.N := fst (snd (snd (snd (snd (snd D)))))
noncomputable def d6 (D : 𝔐.N) : 𝔐.N := fst (snd (snd (snd (snd (snd (snd D))))))
noncomputable def d7 (D : 𝔐.N) : 𝔐.N := snd (snd (snd (snd (snd (snd (snd D))))))
/-- The datum with given parts. -/
def mkD (n a b c d e f g : 𝔐.N) : 𝔐.N := pair n (pair a (pair b (pair c (pair d (pair e (pair f g))))))

theorem mkD_parts (n a b c d e f g : 𝔐.N) : fst (mkD n a b c d e f g) = n ∧ d1 (mkD n a b c d e f g) = a ∧ d2 (mkD n a b c d e f g) = b ∧ d3 (mkD n a b c d e f g) = c ∧ d4 (mkD n a b c d e f g) = d ∧ d5 (mkD n a b c d e f g) = e ∧
    d6 (mkD n a b c d e f g) = f ∧ d7 (mkD n a b c d e f g) = g := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mkD, d1, d2, d3, d4, d5, d6, d7, fst_pair, snd_pair]

section
variable {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a)
include h
theorem fn_d1 : Fn0 fun v => d1 (a v) := h.snd.fst
theorem fn_d2 : Fn0 fun v => d2 (a v) := h.snd.snd.fst
theorem fn_d3 : Fn0 fun v => d3 (a v) := h.snd.snd.snd.fst
theorem fn_d4 : Fn0 fun v => d4 (a v) := h.snd.snd.snd.snd.fst
theorem fn_d5 : Fn0 fun v => d5 (a v) := h.snd.snd.snd.snd.snd.fst
theorem fn_d6 : Fn0 fun v => d6 (a v) := h.snd.snd.snd.snd.snd.snd.fst
theorem fn_d7 : Fn0 fun v => d7 (a v) := h.snd.snd.snd.snd.snd.snd.snd
end

/-- The relations of a datum. -/
noncomputable def datR (D : 𝔐.N) : RS 𝔐 where
  S a b c := ent (d1 D) (tri a b c) = 1
  T a b c := ent (d2 D) (tri a b c) = 1
  C a := ent (d3 D) (tri a 0 0) = 1
  O a := ent (d4 D) (tri a 0 0) = 1
  I a := ent (d5 D) (tri a 0 0) = 1
  M a := ent (d6 D) (tri a 0 0) = 1
  X a b := ent (d7 D) (tri a b 0) = 1

theorem datR_bd (D : 𝔐.N) : (datR D).Bd := by constructor <;> (unfold datR; bdd [Fn0.ent, Fn0.tri])

/-- The sequence s has no 1 at triples with a third (and second) part that is not 0. -/
def Uz (n s : 𝔐.N) : Prop := ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ent s (tri a b c) = 1 → c = 0
def Uy (n s : 𝔐.N) : Prop := ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ent s (tri a b c) = 1 → b = 0

/-- **D is a datum.** -/
def Fm (D : 𝔐.N) : Prop :=
  0 < fst D ∧ D = mkD (fst D) (d1 D) (d2 D) (d3 D) (d4 D) (d5 D) (d6 D) (d7 D) ∧ (Chr (fst D) (d1 D) ∧ Chr (fst D) (d2 D) ∧ Chr (fst D) (d3 D) ∧ Chr (fst D) (d4 D) ∧ Chr (fst D) (d5 D) ∧ Chr (fst D) (d6 D) ∧ Chr (fst D) (d7 D)) ∧
    (Uz (fst D) (d3 D) ∧ Uz (fst D) (d4 D) ∧ Uz (fst D) (d5 D) ∧ Uz (fst D) (d6 D) ∧ Uz (fst D) (d7 D)) ∧ (Uy (fst D) (d3 D) ∧ Uy (fst D) (d4 D) ∧ Uy (fst D) (d5 D) ∧ Uy (fst D) (d6 D))

theorem sig_fm {a : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) : Sig0 𝔐 fun v => Fm (a v) := by
  refine Sig0.app1 (P := Fm) ?_ ha
  unfold Fm mkD Uz Uy; bdd [sig_chr, fn_d1, fn_d2, fn_d3, fn_d4, fn_d5, fn_d6, fn_d7, Fn0.fst, Fn0.snd, Fn0.ent, Fn0.tri]

/-- **A datum is determined by its relations.** -/
theorem dat_uniq {D E : 𝔐.N} (h : Fm D) (k : Fm E) (e : fst D = fst E) (g : Agree (fst D) (datR D) (datR E)) : D = E := by
  obtain ⟨n0, h0, ⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨z3, z4, z5, z6, z7⟩, y3, y4, y5, y6⟩ := h
  obtain ⟨-, k0, ⟨k1, k2, k3, k4, k5, k6, k7⟩, ⟨w3, w4, w5, w6, w7⟩, v3, v4, v5, v6⟩ := k
  rw [← e] at k1 k2 k3 k4 k5 k6 k7 w3 w4 w5 w6 w7 v3 v4 v5 v6
  have un {s t : 𝔐.N} (zs : Uz (fst D) s) (zt : Uz (fst D) t) (ys : Uy (fst D) s) (yt : Uy (fst D) t) (q : ∀ a, a < fst D → (ent s (tri a 0 0) = 1 ↔ ent t (tri a 0 0) = 1)) :
      ∀ a, a < fst D → ∀ b, b < fst D → ∀ c, c < fst D → (ent s (tri a b c) = 1 ↔ ent t (tri a b c) = 1) := by
    intro a ha b hb c hc
    constructor <;> intro r
    · obtain rfl := zs a ha b hb c hc r; obtain rfl := ys a ha b hb _ hc r; exact (q a ha).mp r
    · obtain rfl := zt a ha b hb c hc r; obtain rfl := yt a ha b hb _ hc r; exact (q a ha).mpr r
  rw [h0, k0, ← e, chr_uniq h1 k1 g.sum, chr_uniq h2 k2 g.times, chr_uniq h3 k3 (un z3 w3 y3 v3 g.closed), chr_uniq h4 k4 (un z4 w4 y4 v4 g.one), chr_uniq h5 k5 (un z5 w5 y5 v5 g.ind),
    chr_uniq h6 k6 (un z6 w6 y6 v6 g.mark), chr_uniq h7 k7 ?_]
  intro a ha b hb c hc
  constructor <;> intro r
  · obtain rfl := z7 a ha b hb c hc r; exact (g.next a ha b hb).mp r
  · obtain rfl := w7 a ha b hb c hc r; exact (g.next a ha b hb).mpr r

/-- **Every structure with bounded relations has a datum.** -/
theorem dat_ex {R : RS 𝔐} (B : R.Bd) {n : 𝔐.N} (n0 : 0 < n) : ∃ D, Fm D ∧ fst D = n ∧ Agree n R (datR D) := by
  obtain ⟨s1, h1, k1⟩ := chr_ex B.S n
  obtain ⟨s2, h2, k2⟩ := chr_ex B.T n
  have un {P : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) : ∃ s, Chr n s ∧ (∀ a, a < n → (P a ↔ ent s (tri a 0 0) = 1)) ∧ Uz n s ∧ Uy n s := by
    obtain ⟨s, h, k⟩ := chr_ex (Q := fun a b c => P a ∧ (b = 0 ∧ c = 0)) (by bdd [h.app1]) n
    exact ⟨s, h, fun a ha => ((k a ha 0 n0 0 n0).trans ⟨And.left, fun p => ⟨p, rfl, rfl⟩⟩).symm, fun a ha b hb c hc r => ((k a ha b hb c hc).mp r).2.2, fun a ha b hb c hc r => ((k a ha b hb c hc).mp r).2.1⟩
  obtain ⟨s3, h3, k3, z3, y3⟩ := un B.C
  obtain ⟨s4, h4, k4, z4, y4⟩ := un B.O
  obtain ⟨s5, h5, k5, z5, y5⟩ := un B.I
  obtain ⟨s6, h6, k6, z6, y6⟩ := un B.M
  obtain ⟨s7, h7, k7⟩ := chr_ex (Q := fun a b c => R.X a b ∧ c = 0) (by bdd [B.X.app2]) n
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := mkD_parts n s1 s2 s3 s4 s5 s6 s7
  refine ⟨mkD n s1 s2 s3 s4 s5 s6 s7, ?_, e0, ?_⟩
  · unfold Fm; rw [e0, e1, e2, e3, e4, e5, e6, e7]
    exact ⟨n0, rfl, ⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨z3, z4, z5, z6, fun a ha b hb c hc r => ((k7 a ha b hb c hc).mp r).2⟩, y3, y4, y5, y6⟩
  · constructor <;> simp only [datR, e1, e2, e3, e4, e5, e6, e7]
    exacts [fun a ha b hb c hc => (k1 a ha b hb c hc).symm, k3, k4, k5, fun a ha b hb c hc => (k2 a ha b hb c hc).symm, k6, fun a ha b hb => ((k7 a ha b hb 0 n0).trans ⟨And.left, fun p => ⟨p, rfl⟩⟩).symm]

/-! ### The list depends only on the relations below n -/

section
variable {n : 𝔐.N} {R Q : RS 𝔐}
theorem Agree.N (g : Agree n R Q) {a b c : 𝔐.N} (ha : a < n) (hb : b < n) (hc : c < n) : R.N a b c ↔ Q.N a b c :=
  and_congr (g.sum a ha b hb c hc) (and_congr (g.ind b hb) (forall_congr' fun a' => forall_congr' fun h => not_congr (g.sum a' (h.trans ha) b hb c hc)))
theorem Agree.P (g : Agree n R Q) {a b c : 𝔐.N} (ha : a < n) (hb : b < n) (hc : c < n) : R.P a b c ↔ Q.P a b c :=
  and_congr (g.ind c hc) (and_congr (g.times a ha b hb c hc) (forall_congr' fun a' => forall_congr' fun h => not_congr (g.times a' (h.trans ha) b hb c hc)))
theorem Agree.sdp (g : Agree n R Q) {p : 𝔐.N} (hp : p < n) : Sdp R p ↔ Sdp Q p := and_congr (g.closed p hp) (and_congr (g.ind p hp) Iff.rfl)

theorem Axm.congr (A : Axm R n) (g : Agree n R Q) : Axm Q n := by
  have N {a b c : 𝔐.N} (ha : a < n) (hb : b < n) (hc : c < n) (h : Q.N a b c) : R.N a b c := (g.N ha hb hc).mpr h
  have P {a b c : 𝔐.N} (ha : a < n) (hb : b < n) (hc : c < n) (h : Q.P a b c) : R.P a b c := (g.P ha hb hc).mpr h
  have I {a : 𝔐.N} (ha : a < n) (h : Q.I a) : R.I a := (g.ind a ha).mpr h
  have M {a : 𝔐.N} (ha : a < n) (h : Q.M a) : R.M a := (g.mark a ha).mpr h
  have C {a : 𝔐.N} (ha : a < n) (h : Q.C a) : R.C a := (g.closed a ha).mpr h
  exact
    { two := A.two
      one := fun p hp => (g.one p hp).symm.trans (A.one p hp)
      oI := (g.ind 1 A.two).mp A.oI
      zI := fun h => A.zI (I A.pos h)
      zC := (g.closed 0 A.pos).mp A.zC
      oC := (g.closed 1 A.two).mp A.oC
      cut := fun p hp ne => by obtain ⟨a, ha, b, hb, h⟩ := A.cut p hp ne; exact ⟨a, ha, b, hb, (g.N ha hb hp).mp h⟩
      cut1 := fun p hp a ha b hb c hc d hd h k => A.cut1 p hp a ha b hb c hc d hd (N ha hb hp h) (N hc hd hp k)
      cutL := fun p hp a ha b hb h => A.cutL p hp a ha b hb (N ha hb hp h)
      cI := fun p hp h => (A.cI p hp (C hp h)).imp id (g.ind p hp).mp
      fac := fun p hp i => (not_congr (g.closed p hp)).symm.trans ((A.fac p hp (I hp i)).trans ⟨fun ⟨x, hx, m, hm, h⟩ => ⟨x, hx, m, hm, (g.P hx hm hp).mp h⟩, fun ⟨x, hx, m, hm, h⟩ => ⟨x, hx, m, hm, P hx hm hp h⟩⟩)
      fac1 := fun p hp x hx m hm y hy k hk h h' => A.fac1 p hp x hx m hm y hy k hk (P hx hm hp h) (P hy hk hp h')
      facL := fun p hp x hx m hm h => A.facL p hp x hx m hm (P hx hm hp h)
      sumL := fun p hp q hq a ha b hb c hc d hd h k => A.sumL p hp q hq a ha b hb c hc d hd (N ha hb hp h) (N hc hd hq k)
      sumE := fun p hp q hq a ha b hb d hd h k => A.sumE p hp q hq a ha b hb d hd (N ha hb hp h) (N ha hd hq k)
      mulL := fun p hp q hq x hx m hm y hy k hk h h' => A.mulL p hp q hq x hx m hm y hy k hk (P hx hm hp h) (P hy hk hq h')
      mulE := fun p hp q hq x hx m hm k hk h h' => A.mulE p hp q hq x hx m hm k hk (P hx hm hp h) (P hx hk hq h')
      mulC := fun p hp q hq x hx m hm h c => A.mulC p hp q hq x hx m hm (P hx hm hp h) (C hq c)
      s0 := fun a ha c hc => (g.sum a ha 0 A.pos c hc).symm.trans (A.s0 a ha c hc)
      s1 := fun b hb c hc i => (g.sum 0 A.pos b hb c hc).symm.trans (A.s1 b hb c hc (I hb i))
      s2 := fun a ha b hb c hc a' ha' e he i h l => (g.sum a ha b hb c hc).symm.trans ((A.s2 a ha b hb c hc a' ha' e he (I hb i) (N ha' he ha h) l).trans (g.sum a' ha' b hb c hc))
      s3 := fun a ha b hb c hc a' ha' e he i h l => (g.sum a ha b hb c hc).symm.trans ((A.s3 a ha b hb c hc a' ha' e he (I hb i) (N ha' he ha h) l).trans (g.N ha hb hc))
      s4 := fun a ha b hb c hc b' hb' f hf h ne => (g.sum a ha b hb c hc).symm.trans ((A.s4 a ha b hb c hc b' hb' f hf (N hb' hf hb h) ne).trans
        ⟨fun ⟨c', hc', h, k⟩ => ⟨c', hc', (g.N hc' hf hc).mp h, (g.sum a ha b' hb' c' hc').mp k⟩, fun ⟨c', hc', h, k⟩ => ⟨c', hc', N hc' hf hc h, (g.sum a ha b' hb' c' hc').mpr k⟩⟩)
      tM := fun x hx m hm y hy h => (g.mark m hm).mp (A.tM x hx m hm y hy ((g.times x hx m hm y hy).mpr h))
      t0 := fun m hm y hy h => (g.times 0 A.pos m hm y hy).symm.trans (A.t0 m hm y hy (M hm h))
      t1 := fun x hx m hm y hy a ha b hb h k ne => (g.times x hx m hm y hy).symm.trans ((A.t1 x hx m hm y hy a ha b hb (M hm h) (N ha hb hx k) ne).trans (g.times a ha m hm y hy))
      t2 := fun x hx m hm y hy h i c => (g.times x hx m hm y hy).symm.trans ((A.t2 x hx m hm y hy (M hm h) (I hx i) (C hx c)).trans (g.P hx hm hy))
      t3 := fun x hx m hm y hy x' hx' k hk h h' l => (g.times x hx m hm y hy).symm.trans ((A.t3 x hx m hm y hy x' hx' k hk (M hm h) (P hx' hk hx h') l).trans (g.times x' hx' m hm y hy))
      t4 := fun x hx m hm y hy x' hx' k hk h h' l => (g.times x hx m hm y hy).symm.trans ((A.t4 x hx m hm y hy x' hx' k hk (M hm h) (P hx' hk hx h') l).trans (g.P hx hm hy))
      mark := fun m hm h => (g.P A.two hm hm).mp (A.mark m hm (M hm h))
      nx := fun a ha b hb h => by
        obtain ⟨h1, h2, h3, h4⟩ := A.nx a ha b hb ((g.next a ha b hb).mpr h)
        exact ⟨h1.imp id (g.mark a ha).mp, (g.mark b hb).mp h2, h3, fun c hc k => h4 c hc (M hc k)⟩ }
end

/-- **D is a pattern**: a datum that satisfies the list. -/
def AxD (D : 𝔐.N) : Prop := Fm D ∧ Axm (datR D) (fst D)

/-- **c is a copy of the datum D over (D', L)**: an increasing tuple of names with the relations of D. -/
def CopD (D' L : Set 𝔐.N) (D c : 𝔐.N) : Prop := Tup (NmD D' L) (NmL L) (fst D) c ∧ Agree (fst D) (datR D) (relT L c)

section
variable {D' L : Set 𝔐.N} (l : Lin D' L)
include l

/-- **The datum of a closed tuple satisfies the list**; there is exactly one datum. -/
theorem ax_of_closed {y : 𝔐.N} (hy : Pat D' L y) : ∃ D, (AxD D ∧ CopD D' L D y) ∧ ∀ E, Fm E → CopD D' L E y → E = D := by
  have A := axm_of_closed l hy
  obtain ⟨D, h1, h2, h3⟩ := dat_ex (relT_bd (td_lin l).graph y) A.pos
  refine ⟨D, ⟨⟨h1, h2.symm ▸ A.congr h3⟩, ⟨h2.symm ▸ hy.1, h2.symm ▸ h3.symm⟩⟩, fun E k1 k2 => ?_⟩
  have e : fst E = fst D := k2.1.len.symm.trans h2.symm
  exact dat_uniq k1 h1 e (k2.2.trans (by rw [e, h2]; exact h3))

/-- **Every datum with the list is realized by a closed tuple of names**, with any increasing seeds. -/
theorem closed_of_ax {D : 𝔐.N} (A : AxD D) {τ : 𝔐.N → 𝔐.N → Prop} (T : SdOk (datR D) D' L (fst D) τ) :
    ∃ x, Pat D' L x ∧ CopD D' L D x ∧ ∀ p, p < fst D → Sdp (datR D) p → ∃ s, τ p s ∧ SeedAt s (ent x p) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := clt_real l (datR_bd D) A.2 T
  exact ⟨x, h2, ⟨h1 ▸ h2.1, h3⟩, h4⟩
end

/-- Seeds along ω. -/
theorem sdOk_nat (R : RS 𝔐) (n : 𝔐.N) : SdOk R Set.univ (NLt 𝔐) n fun p s => s = p :=
  ⟨by bdd, fun p _ _ => ⟨p, rfl⟩, fun _ _ _ _ => trivial, fun p _ q _ _ _ h s t hs ht => by rw [hs, ht]; exact nlt.mpr h⟩

/-- **A datum satisfies the list if and only if it is the datum of a closed tuple of names** (here with numbers as seeds). -/
theorem axD_iff {D : 𝔐.N} (h : Fm D) : Axm (datR D) (fst D) ↔ ∃ y, Pat Set.univ (NLt 𝔐) y ∧ CopD Set.univ (NLt 𝔐) D y := by
  constructor
  · intro A
    obtain ⟨x, h1, h2, -⟩ := closed_of_ax nlt_lin ⟨h, A⟩ (sdOk_nat _ _)
    exact ⟨x, h1, h2⟩
  · rintro ⟨y, h1, h2⟩
    have A := axm_of_closed nlt_lin h1
    rw [h2.1.len] at A
    exact A.congr h2.2.symm

/-- Copies of a datum are copies of its closed tuple. -/
theorem copD_iff {D₀ L₀ D' L : Set 𝔐.N} {D y c : 𝔐.N} (h : CopD D₀ L₀ D y) : CopD D' L D c ↔ Cop L₀ D' L y c := by
  unfold CopD Cop
  rw [same_iff, h.1.len]
  exact and_congr_right fun _ => ⟨fun k => h.2.symm.trans k, fun k => h.2.trans k⟩

/-- **Every copy of a closed tuple is closed.** -/
theorem cop_closed {D₀ L₀ D L : Set 𝔐.N} (l₀ : Lin D₀ L₀) (l : Lin D L) {y c : 𝔐.N} (hy : Pat D₀ L₀ y) (hc : Cop L₀ D L y c) : Pat D L c := by
  have R := copy_ren l₀ l hy hc
  obtain ⟨kM, -⟩ := hc.mark_ok l₀ l hy.1 hy.2.one
  have kS := hc.seed_PI l₀ l hy.1
  have kT := kS.term kM
  have e := hc.1.len
  refine ⟨e.symm ▸ hc.1, ?_⟩
  rw [e]
  obtain ⟨z, o, su, mu⟩ := hy.2
  refine ⟨?_, ?_, fun p hp k _ ek => ?_, fun p hp i k _ ek => ?_⟩
  · obtain ⟨p, hp, h⟩ := z; exact ⟨p, hp, (R p hp).2.2.1.symm.trans h⟩
  · obtain ⟨p, hp, h⟩ := o; exact ⟨p, hp, (R p hp).one h⟩
  · have ek' := (R p hp).2.2.1.trans ek
    obtain ⟨⟨a, ha, a1, a2⟩, b, hb, b1, b2⟩ := su p hp k (ek' ▸ lt_succ_self k) ek'
    refine ⟨⟨a, ha, (R a ha).2.2.1.symm.trans a1, fun i hi => ?_⟩, b, hb, (R b hb).2.2.1.symm.trans b1, ?_⟩
    · exact (kT _ _ _ _ ((R a ha).2.2.2 i (a1 ▸ hi)) ((R p hp).2.2.2 i (ek' ▸ hi.trans (lt_succ_self k)))).2.mp (a2 i hi)
    · exact (kT _ _ _ _ ((R b hb).first b1) ((R p hp).2.2.2 k (ek' ▸ lt_succ_self k))).2.mp b2
  · have i' := (R p hp).2.2.1.trans i
    have Rp := (R p hp).first i'
    have ek' := Rp.2.2.2.2.2.1.trans ek
    obtain ⟨⟨a, ha, a1, a2, a3, a4⟩, m, hm, j⟩ := mu p hp i' k (ek' ▸ lt_succ_self k) ek'
    have Ra := (R a ha).first a1
    refine ⟨⟨a, ha, (R a ha).2.2.1.symm.trans a1, TR.fst_eq kS Ra Rp a2, Ra.2.2.2.2.2.1.symm.trans a3, fun i hi => ?_⟩, m, hm, ?_⟩
    · exact (kM _ _ _ _ (Ra.2.2.2.2.2.2 i (a3 ▸ hi)) (Rp.2.2.2.2.2.2 i (ek' ▸ hi.trans (lt_succ_self k)))).2.mp (a4 i hi)
    · obtain ⟨j', h1, h2⟩ := (R m hm).mrk j
      exact (kM _ _ _ _ h2 (Rp.2.2.2.2.2.2 k (ek' ▸ lt_succ_self k))).2.mp rfl ▸ h1

/-- **Every copy of a datum with the list is a closed tuple.** -/
theorem copD_closed {D' L : Set 𝔐.N} (l : Lin D' L) {D c : 𝔐.N} (A : AxD D) (hc : CopD D' L D c) : Pat D' L c := by
  obtain ⟨y, h1, h2, -⟩ := closed_of_ax nlt_lin A (sdOk_nat _ _)
  exact cop_closed nlt_lin l h1 ((copD_iff h2).mp hc)

/-- The list as one formula. -/
theorem axm_iff (R : RS 𝔐) (n : 𝔐.N) : Axm R n ↔
      (1 < n ∧ (∀ p, p < n → (R.O p ↔ p = 1)) ∧ R.I 1 ∧ ¬ R.I 0 ∧ R.C 0 ∧ R.C 1) ∧
      ((∀ p, p < n → ¬ p = 0 → ∃ a, a < n ∧ ∃ b, b < n ∧ R.N a b p) ∧ (∀ p, p < n → ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ d, d < n → R.N a b p → R.N c d p → a = c ∧ b = d) ∧
        (∀ p, p < n → ∀ a, a < n → ∀ b, b < n → R.N a b p → a < p ∧ b ≤ p) ∧ (∀ p, p < n → R.C p → p = 0 ∨ R.I p) ∧ (∀ p, p < n → R.I p → (¬ R.C p ↔ ∃ x, x < n ∧ ∃ m, m < n ∧ R.P x m p)) ∧
        (∀ p, p < n → ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ k, k < n → R.P x m p → R.P y k p → x = y ∧ m = k) ∧ ∀ p, p < n → ∀ x, x < n → ∀ m, m < n → R.P x m p → x < p ∧ m ≤ p) ∧
      ((∀ p, p < n → ∀ q, q < n → ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ d, d < n → R.N a b p → R.N c d q → a < c → (p < q ↔ p ≤ c)) ∧
        (∀ p, p < n → ∀ q, q < n → ∀ a, a < n → ∀ b, b < n → ∀ d, d < n → R.N a b p → R.N a d q → (p < q ↔ b < d)) ∧
        (∀ p, p < n → ∀ q, q < n → ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ k, k < n → R.P x m p → R.P y k q → x < y → (p < q ↔ p ≤ y)) ∧
        (∀ p, p < n → ∀ q, q < n → ∀ x, x < n → ∀ m, m < n → ∀ k, k < n → R.P x m p → R.P x k q → (p < q ↔ m < k)) ∧
        ∀ p, p < n → ∀ q, q < n → ∀ x, x < n → ∀ m, m < n → R.P x m p → R.C q → ¬ q = 0 → (p < q ↔ x < q)) ∧
      ((∀ a, a < n → ∀ c, c < n → (R.S a 0 c ↔ c = a)) ∧ (∀ b, b < n → ∀ c, c < n → R.I b → (R.S 0 b c ↔ c = b)) ∧
        (∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ a', a' < n → ∀ e, e < n → R.I b → R.N a' e a → e < b → (R.S a b c ↔ R.S a' b c)) ∧
        (∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ a', a' < n → ∀ e, e < n → R.I b → R.N a' e a → b ≤ e → (R.S a b c ↔ R.N a b c)) ∧
        ∀ a, a < n → ∀ b, b < n → ∀ c, c < n → ∀ b', b' < n → ∀ f, f < n → R.N b' f b → ¬ b' = 0 → (R.S a b c ↔ ∃ c', c' < n ∧ (R.N c' f c ∧ R.S a b' c'))) ∧
      ((∀ x, x < n → ∀ m, m < n → ∀ y, y < n → R.T x m y → R.M m) ∧ (∀ m, m < n → ∀ y, y < n → R.M m → (R.T 0 m y ↔ y = 0)) ∧
        (∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ a, a < n → ∀ b, b < n → R.M m → R.N a b x → ¬ a = 0 → (R.T x m y ↔ R.T a m y)) ∧
        (∀ x, x < n → ∀ m, m < n → ∀ y, y < n → R.M m → R.I x → R.C x → (R.T x m y ↔ R.P x m y)) ∧
        (∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ x', x' < n → ∀ k, k < n → R.M m → R.P x' k x → k < m → (R.T x m y ↔ R.T x' m y)) ∧
        ∀ x, x < n → ∀ m, m < n → ∀ y, y < n → ∀ x', x' < n → ∀ k, k < n → R.M m → R.P x' k x → m ≤ k → (R.T x m y ↔ R.P x m y)) ∧
      (∀ m, m < n → R.M m → R.P 1 m m) ∧ ∀ a, a < n → ∀ b, b < n → R.X a b → (a = 1 ∨ R.M a) ∧ (R.M b ∧ (a < b ∧ ∀ c, c < n → R.M c → a < c → ¬ c < b)) :=
    ⟨fun A => ⟨⟨A.two, A.one, A.oI, A.zI, A.zC, A.oC⟩, ⟨A.cut, A.cut1, A.cutL, A.cI, A.fac, A.fac1, A.facL⟩, ⟨A.sumL, A.sumE, A.mulL, A.mulE, A.mulC⟩, ⟨A.s0, A.s1, A.s2, A.s3, A.s4⟩, ⟨A.tM, A.t0, A.t1, A.t2, A.t3, A.t4⟩, A.mark, A.nx⟩,
      fun ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, ⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4, d5⟩, ⟨e1, e2, e3, e4, e5, e6⟩, f1, f2⟩ =>
        ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, b7, c1, c2, c3, c4, c5, d1, d2, d3, d4, d5, e1, e2, e3, e4, e5, e6, f1, f2⟩⟩

section
variable {a b c d : (Fin n → 𝔐.N) → 𝔐.N}
theorem sig_datS (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).S (a v) (b v) (c v) := (Fn0.ent (fn_d1 hd) (.tri ha hb hc)).eqF (.const 1)
theorem sig_datT (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).T (a v) (b v) (c v) := (Fn0.ent (fn_d2 hd) (.tri ha hb hc)).eqF (.const 1)
theorem sig_datC (ha : Fn0 a) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).C (a v) := (Fn0.ent (fn_d3 hd) (.tri ha (.const 0) (.const 0))).eqF (.const 1)
theorem sig_datO (ha : Fn0 a) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).O (a v) := (Fn0.ent (fn_d4 hd) (.tri ha (.const 0) (.const 0))).eqF (.const 1)
theorem sig_datI (ha : Fn0 a) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).I (a v) := (Fn0.ent (fn_d5 hd) (.tri ha (.const 0) (.const 0))).eqF (.const 1)
theorem sig_datM (ha : Fn0 a) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).M (a v) := (Fn0.ent (fn_d6 hd) (.tri ha (.const 0) (.const 0))).eqF (.const 1)
theorem sig_datX (ha : Fn0 a) (hb : Fn0 b) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).X (a v) (b v) := (Fn0.ent (fn_d7 hd) (.tri ha hb (.const 0))).eqF (.const 1)
theorem sig_datN (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).N (a v) (b v) (c v) := Sig0.app4 (P := fun a b c d => (datR d).N a b c) (by unfold RS.N; bdd [sig_datS, sig_datI, Fn0.snd]) ha hb hc hd
theorem sig_datP (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) : Sig0 𝔐 fun v => (datR (d v)).P (a v) (b v) (c v) := Sig0.app4 (P := fun a b c d => (datR d).P a b c) (by unfold RS.P; bdd [sig_datT, sig_datI, Fn0.snd]) ha hb hc hd
end

attribute [local irreducible] datR in
/-- "D satisfies the list" is a bounded condition on the number D. -/
theorem sig_axD {a : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) : Sig0 𝔐 fun v => AxD (a v) := by
  refine Sig0.app1 (P := AxD) ?_ ha
  simp only [AxD, axm_iff]
  refine .and (sig_fm (.var 0)) (.and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))))
  · bdd [sig_datN, sig_datP, sig_datS, sig_datT, sig_datC, sig_datO, sig_datI, sig_datM, sig_datX, Fn0.fst, Fn0.snd]
  · bdd [sig_datN, sig_datP, sig_datS, sig_datT, sig_datC, sig_datO, sig_datI, sig_datM, sig_datX, Fn0.fst, Fn0.snd]
  · bdd [sig_datN, sig_datP, sig_datS, sig_datT, sig_datC, sig_datO, sig_datI, sig_datM, sig_datX, Fn0.fst, Fn0.snd]
  · bdd [sig_datN, sig_datP, sig_datS, sig_datT, sig_datC, sig_datO, sig_datI, sig_datM, sig_datX, Fn0.fst, Fn0.snd]
  · bdd [sig_datN, sig_datP, sig_datS, sig_datT, sig_datC, sig_datO, sig_datI, sig_datM, sig_datX, Fn0.fst, Fn0.snd]
  · bdd [sig_datN, sig_datP, sig_datS, sig_datT, sig_datC, sig_datO, sig_datI, sig_datM, sig_datX, Fn0.fst, Fn0.snd]

end LogicUnity.CrossRepo.WeakBase

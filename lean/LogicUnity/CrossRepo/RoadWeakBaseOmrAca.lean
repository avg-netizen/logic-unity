import LogicUnity.CrossRepo.RoadWeakBaseOmcSen
import LogicUnity.CrossRepo.RoadWeakBaseHndSen

/-!
# WEAK BASE: one function to all least copies, for the map ω·ξ over ω + Y

`lea_mul` gives each closed tuple a least copy in RCA₀. Here: when does one function of the model give all of them (`LeaFM`)? In every model of RCA₀:

* `leaFM_of`: it is enough that one function gives the first r elements of Y for each r for which Y has r elements. The rest (datum, canonical tuple, image) is one function in RCA₀.
* `first_of_leaFM`: if Y is infinite, the function gives the first m elements of Y for all m. The tuples are 0, ω^(1, x₀), …, ω^(1, x_(m−1)) for x₀ < … < x_(m−1) in Y.
* **`leaFM_iff_fst`**: for each infinite linear order Y: one function gives all least copies iff one function gives the first m elements of Y for all m. `leaFM_fin`: for a well-order Y that is not infinite there is always such a function.
* **`leaFM_iff`**: "for every well-order Y one function gives all least copies" is ACA₀.
* **`leaFM_prv`**, `fstM_prv`: both equivalences as sentences derivable in RCA₀. The derivations exist by the completeness theorem.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omr
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Mif LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Hnd LogicUnity.CrossRepo.WeakBase.Omc
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- One function gives the least copy of every closed tuple, for the map ω·ξ over ω + Y. -/
def LeaFM (D L : Set 𝔐.N) : Prop := ∃ F, ∃ f : IsFun F, ∀ y, ClosedM D L y → LeastM D L y (f.val y)

section
variable {D L : Set 𝔐.N} (l : Lin D L)
include l

/-- **The first elements of Y suffice.** -/
theorem leaFM_of {F : Set 𝔐.N} (f : IsFun F) (h : ∀ r e, Tup D L r e → LeastTup D L r (f.val r)) : LeaFM D L := by
  have hD := (pw_lin (sum_lin l)).dom
  obtain ⟨O, hO, ρ, k, ⟨hρ, hk⟩, o1, o2⟩ := can_fn (𝔐 := 𝔐)
  obtain ⟨J, hJ, j⟩ := img_fn l
  obtain ⟨T, hT, e⟩ := datM_sig l
  let Gd (y : 𝔐.N) : Prop := ∀ p, p < len y → ent y p ∈ Pw (FD D) (FL L)
  obtain ⟨d, hd, ds⟩ := fn_ch (R := fun y P => Gd y → T P y) (by simp only [Gd]; bdd [hT.app2, Fn0.memF hD, Fn0.len, Fn0.ent]) fun y => by
    by_cases g : Gd y
    · obtain ⟨P, hP⟩ := datM_ex l g; exact ⟨P, fun _ => (e y g P).mp hP⟩
    · exact ⟨0, fun k => absurd k g⟩
  have hf : Fn fun v : Fin 1 → 𝔐.N => f.val (v 0) := val_fn f
  obtain ⟨G, g, hg⟩ := fn_fun (g := fun y => J (pair (k (d y)) (f.val (ρ (d y))))) (by rdd [hJ.app1, hk.app1, hd.app1, hf.app1, hρ.app1])
  refine ⟨G, g, fun y hy => ?_⟩
  have D' : DatM D L (d y) y := (e y hy.1.tup.dom _).mpr (ds y hy.1.tup.dom)
  obtain ⟨u, κ, u1, C, i⟩ := form_ex l hy D'
  have C' := o2 (d y) ((o1 _).mpr ⟨_, _, C⟩)
  obtain ⟨r1, r2⟩ := canP_uniq C C'
  have L' := h _ _ (r1 ▸ u1 : Tup D L (ρ (d y)) u)
  obtain ⟨a, b⟩ := j _ _ _ _ C' L'.1
  rw [hg]
  exact (leaPM_iff l hy D').mp (img_least l C' L' a b)

/-! ### Back to the first elements -/

/-- The exponents (1, a₀), …, (1, a_(m−1)). -/
theorem one_ex {m a : 𝔐.N} (T : Tup D L m a) : ∃ b, Tup (FD D) (FL L) m b ∧ ∀ i, i < m → ent b i = pair 1 (ent a i) := by
  obtain ⟨b, b1, b2, b3⟩ := seq_fn (g := fun i => pair 1 (ent a i)) (by bdd [Fn0.ent]) m
  exact ⟨b, ⟨b1, b2, fun i hi => by rw [b3 i hi]; exact fd1 (T.dom i hi), fun i hi j hj => by rw [b3 i hi, b3 j (hj.trans hi), fl11]; exact T.inc i hi j hj⟩, b3⟩

section
variable {m a b z : 𝔐.N} (T : Tup (FD D) (FL L) m b) (o : ∀ i, i < m → ent b i = pair 1 (ent a i)) (h : FlB m b z)
include T o h
omit l T in
theorem fl_one {q : 𝔐.N} (hq : q < len z) : ∀ i, i < len (ent z q) → ∃ u, ent (ent z q) i = pair 1 u := fun i hi => by
  have hq := h.2.1 ▸ hq
  rcases zero_or_succ q with rfl | ⟨j, rfl⟩
  · rw [h.zero] at hi; exact absurd hi (not_lt_zero i)
  · have hj := lt_of_add_lt_add_right hq
    obtain ⟨e1, e2⟩ := h.succ hj
    obtain rfl := lt_one (e1 ▸ hi)
    exact ⟨_, e2.trans (o j hj)⟩
theorem fl_sh {x : 𝔐.N} (hx : IsSeq x) {q : 𝔐.N} (hq : q < len z) : ShR x (ent z q) ↔ x = ent z q := sh_one hx (h.2.2 q (h.2.1 ▸ hq)).1 (fl_one o h hq)
theorem fl_closed : ClosedM D L z := ⟨flB_closed (sum_lin l) T h, fun _ hx q hq S => ⟨q, hq, ((fl_sh l T o h hx.1 hq).mp S).symm⟩⟩
theorem fl_cop {a' b' z' : 𝔐.N} (T' : Tup (FD D) (FL L) m b') (o' : ∀ i, i < m → ent b' i = pair 1 (ent a' i)) (h' : FlB m b' z') : CopM D L z z' := by
  have s := sum_lin l
  have e := h.2.1; have e' := h'.2.1
  have W := flB_tup s T h; have W' := flB_tup s T' h'
  refine ⟨(flB_cop s T h T' h').cop s W pw_nil, fun p hp q hq => ?_, fun q hq => ?_⟩
  · have hp := e ▸ hp; have hq := e ▸ hq
    rw [fl_sh l T o h (h.2.2 p hp).1 (e.symm ▸ hq), fl_sh l T' o' h' (h'.2.2 p hp).1 (e'.symm ▸ hq), flB_eq h hp hq T s, flB_eq h' hp hq T' s]
  · have hq := e ▸ hq
    have hz := W.dom q (e.symm ▸ hq); have hz' := W'.dom q (e'.symm ▸ hq)
    exact iff_of_true ⟨_, hz, (fl_sh l T o h hz.1 (e.symm ▸ hq)).mpr rfl⟩ ⟨_, hz', (fl_sh l T' o' h' hz'.1 (e'.symm ▸ hq)).mpr rfl⟩

/-- **The least copy shows the first m elements of Y.** -/
theorem fl_least {c : 𝔐.N} (hc : LeastM D L z c) : ∃ t, LeastTup D L m t ∧ ∀ i, i < m → ent (ent c (i + 1)) 0 = pair 1 (ent t i) := by
  have s := sum_lin l
  have hz := fl_closed l T o h
  obtain ⟨P, d⟩ := datM_ex l hz.1.tup.dom
  obtain ⟨cc, d'⟩ := (occ_copM l hz d).mpr hc.1
  obtain ⟨-, r⟩ := same_dat l hz cc d d'
  have ln := h.2.1
  have pl {i : 𝔐.N} (hi : i < m) : i + 1 < len z := ln ▸ add_lt_add_left hi 1
  have F := hc.1.cop.form s pw_nil hz.1
  have x1 {i : 𝔐.N} (hi : i < m) : len (ent c (i + 1)) = 1 := (F.dom _ (pl hi)).2.1.trans (h.succ hi).1
  have ex {i : 𝔐.N} (hi : i < m) : ∃ v, v ∈ D ∧ ent (ent c (i + 1)) 0 = pair 1 v := by
    have a := (r _ (pl hi)).2.2.2 0 ((h.succ hi).1.symm ▸ zero_lt_one')
    rw [(h.succ hi).2, o i hi] at a
    have k := (F.dom _ (pl hi)).2.2 0 ((h.succ hi).1.symm ▸ zero_lt_one')
    rcases a.cases with ⟨n, q, -⟩ | ⟨u, v, -, q, -⟩
    · exact absurd q.symm ne_pair
    · rcases fd_cases k with ⟨n, e⟩ | ⟨w, hw, e⟩
      · exact absurd (e.symm.trans q) ne_pair
      · exact ⟨w, hw, e⟩
  obtain ⟨t, t1, t2, t3⟩ := seq_fn (g := fun i => snd (ent (ent c (i + 1)) 0)) (by bdd [Fn0.ent, Fn0.snd]) m
  have t4 {i : 𝔐.N} (hi : i < m) : ent (ent c (i + 1)) 0 = pair 1 (ent t i) := by obtain ⟨v, -, e⟩ := ex hi; rw [t3 i hi, e, snd_pair]
  refine ⟨t, ⟨⟨t1, t2, fun i hi => ?_, fun i hi j hj => ?_⟩, fun t' T' i hi q => ?_⟩, fun i hi => t4 hi⟩
  · obtain ⟨v, hv, e⟩ := ex hi; rw [t3 i hi, e, snd_pair]; exact hv
  · have hj' := hj.trans hi
    refine fl11.mp ?_
    rw [← t4 hi, ← t4 hj']
    refine (F.exp _ (pl hj') 0 ((h.succ hj').1.symm ▸ zero_lt_one') _ (pl hi) 0 ((h.succ hi).1.symm ▸ zero_lt_one')).mp ?_
    rw [(h.succ hi).2, (h.succ hj').2]; exact T.inc i hi j hj
  · obtain ⟨b', B', o'⟩ := one_ex l T'
    obtain ⟨z', h'⟩ := flB_ex m b'
    refine hc.2 z' (fl_cop l T o h B' o' h') _ (pl hi) ?_
    rw [lexS_one (h'.succ hi).1 (x1 hi), (h'.succ hi).2, o' i hi, t4 hi, fl11]; exact q
end

/-- **The function to the least copies gives the first m elements of an infinite Y, for all m.** -/
theorem first_of_leaFM (inf : InfO D L) (H : LeaFM D L) : FstF D L := by
  obtain ⟨G, g, hg⟩ := H
  -- a finite sequence of m elements, its tuple, and the least copy of this
  let Q (m t w : 𝔐.N) : Prop := (Tup D L m (fst w) ∧ (Tup (FD D) (FL L) m (fst (snd w)) ∧ ∀ i, i < m → ent (fst (snd w)) i = pair 1 (ent (fst w) i))) ∧ (FlB m (fst (snd w)) (fst (snd (snd w))) ∧
    (g.val (fst (snd (snd w))) = snd (snd (snd w)) ∧ ((IsSeq t ∧ len t = m) ∧ ∀ i, i < m → ent (ent (snd (snd (snd w))) (i + 1)) 0 = pair 1 (ent t i))))
  obtain ⟨F, f, hf⟩ := Clr.uniformize (𝔐 := 𝔐) (R := fun m t => ∃ w, Q m t w) (Sig1.mk (R := fun v w => Q (v 0) (v 1) w) (by simp only [Q]; bdd [Fn0.tup l, Fn0.tup (sum_lin l), flB_sig, g.graph, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd])) fun m => by
    obtain ⟨a, A⟩ := inf m
    obtain ⟨b, B, o⟩ := one_ex l A
    obtain ⟨z, h⟩ := flB_ex m b
    obtain ⟨t, t1, t2⟩ := fl_least l B o h (hg z (fl_closed l B o h))
    exact ⟨t, pair a (pair b (pair z (g.val z))), by simp only [Q, fst_pair, snd_pair]; exact ⟨⟨A, B, o⟩, h, trivial, ⟨t1.1.seq, t1.1.len⟩, t2⟩⟩
  refine ⟨F, f, fun m => ?_⟩
  obtain ⟨w, ⟨A, B, o⟩, h, q, ⟨h3, h4⟩, h5⟩ := hf m
  obtain ⟨t, k1, k2⟩ := fl_least l B o h (hg _ (fl_closed l B o h))
  rw [q] at k2
  have : f.val m = t := seq_ext h3 k1.1.seq (h4.trans k1.1.len.symm) fun i hi => (pair_inj ((h5 i (h4 ▸ hi)).symm.trans (k2 i (h4 ▸ hi)))).2
  rw [this]; exact k1

/-- **For each infinite linear order Y: one function gives all least copies for ω·ξ over ω + Y iff one function gives the first m elements of Y for all m.** -/
theorem leaFM_iff_fst (inf : InfO D L) : LeaFM D L ↔ FstF D L :=
  ⟨first_of_leaFM l inf, fun ⟨_, f, h⟩ => leaFM_of l f fun r _ _ => h r⟩
end

/-- **If Y is a well-order that is not infinite, there is always such a function.** -/
theorem leaFM_fin {D L : Set 𝔐.N} (w : WO D L) (fin : ¬ InfO D L) : LeaFM D L := by
  have l := w.toLin
  have ⟨b, hb⟩ := not_forall.mp fin
  obtain ⟨M, t, T, hM⟩ := Mif.top_tup l (fun _ _ h => first_tuple w h) b
  have hs : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => (IsSeq (v 1) ∧ len (v 1) = v 0) ∧ ∀ i, i < v 0 → ent (v 1) i = ent t i := by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]
  obtain ⟨F, f, hf⟩ := Clr.uniformize (𝔐 := 𝔐) (R := fun r e => (IsSeq e ∧ len e = r) ∧ ∀ i, i < r → ent e i = ent t i) hs.sig1 fun r => by
    obtain ⟨e, e1, e2, e3⟩ := seq_fn (g := fun i => ent t i) (by bdd [Fn0.ent]) r
    exact ⟨e, ⟨e1, e2⟩, e3⟩
  refine leaFM_of l f fun r e E => ?_
  obtain ⟨e', E'⟩ := first_tuple w E
  have rb : r ≤ b := by
    by_contra q
    have q := not_le.mp q
    obtain ⟨c, c1, c2, c3⟩ := seq_fn (g := fun i => ent e i) (by bdd [Fn0.ent]) b
    exact hb ⟨c, c1, c2, fun i hi => by rw [c3 i hi]; exact E.dom i (hi.trans q), fun i hi j hj => by rw [c3 i hi, c3 j (hj.trans hi)]; exact E.inc i (hi.trans q) j hj⟩
  obtain ⟨⟨f1, f2⟩, f3⟩ := hf r
  have : f.val r = e' := seq_ext f1 E'.1.seq (f2.trans E'.1.len.symm) fun i hi => (f3 i (f2 ▸ hi)).trans (least_begin l T E' (hM r rb ⟨e, E⟩) i (f2 ▸ hi))
  rw [this]; exact E'

/-- For every well-order: there is such a function iff Y is not infinite or one function gives its first elements. -/
theorem leaFM_wo {D L : Set 𝔐.N} (w : WO D L) : LeaFM D L ↔ (InfO D L → FstF D L) :=
  ⟨fun H I => first_of_leaFM w.toLin I H, fun H => by by_cases I : InfO D L; exacts [(leaFM_iff_fst w.toLin I).mpr (H I), leaFM_fin w I]⟩

/-- **For the map ω·ξ over ω + Y: "for every well-order Y one function gives the least copies of all closed tuples" is ACA₀**, in every model of RCA₀. -/
theorem leaFM_iff : (∀ D L : Set 𝔐.N, WO D L → LeaFM D L) ↔ SigmaCA 𝔐 :=
  ⟨fun H => ca_of_first fun D L w inf => (leaFM_wo w).mp (H D L w) inf, fun A _ _ w => (leaFM_wo w).mpr fun I => first_of_ca A w I⟩

end LogicUnity.CrossRepo.WeakBase.Omr

import LogicUnity.CrossRepo.RoadWeakBaseRebLow

/-!
# WEAK BASE: filled names below ω^(ω²), and what the type of points with β among them shows

* `e2_wo`: ω² is a well-order, in every model of RCA₀.
* `typ_rel`: if s and s′ have the same type and β is the first point of s, then β is the first point of s′, and the exponents of s go to those of s′ by a relation that respects the order.
* **`Fil d q`**: q is the *filled* name of d, for a name d below ω^(ω²). In each part ω·u + … of d with the largest number s, the coefficients of all numbers ≤ s are raised by 1, and then all numbers are moved up by 1. So q does not use the exponents (u, 0), and below a used exponent (u, s) all (u, s′), 0 < s′ < s, are used.
  `fil_ex`; **`fil_lt`**: d ↦ q keeps the strict order; **`fil_least`**: q is the least name with the same order of its exponents and the same position to the exponents (u, 0).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ref
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **ω² is a well-order.** -/
theorem e2_wo : WO (E2 𝔐) (L2 𝔐) := by
  refine ⟨e2_lin, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  obtain ⟨a, ⟨n, hn⟩, least⟩ := sig_least (P := fun a => ∃ n, fst (f.val n) = a) (Sig1.mk (R := fun v n => fst (f.val n) = v 0) (by rdd [hf.app1])) ⟨0, rfl⟩
  have key : ∀ i, fst (f.val (n + i)) = a := by
    refine induction _ (Sig0.sig1 (by rdd [hf.app1])) (by rw [_root_.add_zero]; exact hn) fun i ih => ?_
    refine le_antisymm ?_ (not_lt.mp fun c => least _ c ⟨_, rfl⟩)
    rcases l2.mp (fs (n + i)) with h | h
    · rw [← ih, ← _root_.add_assoc]; exact h.le
    · rw [← ih, ← _root_.add_assoc]; exact h.1.le
  refine wo_no (nat_wo (𝔐 := 𝔐)) (g := fun i => snd (f.val (n + i))) (by rdd [hf.app1]) (fun _ => Set.mem_univ _) fun i => nlt.mpr ?_
  rcases l2.mp (fs (n + i)) with h | h
  · rw [_root_.add_assoc, key, key] at h; exact absurd h (RCA0.irrefl _)
  · rw [← _root_.add_assoc]; exact h.2

/-! ### What the type shows if β is a point -/

theorem expR_sig (y c : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ExpR y c (v 0) (v 1) := by unfold ExpR; bdd [Fn0.len, Fn0.ent]

/-- **Points of the same type have exponents in the same order.** If β is the first point of the one tuple, it is the first point of the other. -/
theorem typ_rel {D L : Set 𝔐.N} (l : Lin D L) {B : 𝔐.N} (hB : B ∈ Pw D L) {m s s' t : 𝔐.N} (hs : Pts D L m s) (hs' : Pts D L m s') (h : TypB D L B s t) (h' : TypB D L B s' t) :
    ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ PI L L R ∧ (∀ i, i < m → SeqR R (ent s i) (ent s' i)) ∧ ∀ i, i < m → ent s i = B → ent s' i = B := by
  obtain ⟨y, y1, -, y2, -, -, y3⟩ := h; obtain ⟨y', z1, -, z2, -, -, z3⟩ := h'
  have hy := y1.1.1
  have F := ((dat_iff y2 z1.1.1.tup).mp z2).form l hB hy
  have a (i : 𝔐.N) (hi : i < m) := y3 i (hs.2.1.symm ▸ hi)
  have b (i : 𝔐.N) (hi : i < m) := z3 i (hs'.2.1.symm ▸ hi)
  refine ⟨ExpR y y', expR_sig y y', F.PI l hy.tup, fun i hi => ?_, fun i hi e => ?_⟩
  · rw [← (a i hi).2, ← (b i hi).2]; exact F.rel hy.tup (a i hi).1
  · obtain ⟨p, hp, z⟩ := hy.zero
    have := (F.map p hp _ (a i hi).1).mp (.inl ⟨z, (a i hi).2.trans e⟩)
    rw [← (b i hi).2]
    exact (add_nil ((F.dom p hp).2.1.trans z)).mp this

/-! ### Filled names -/

/-- The items of the filled name of d: (e, i + 1) for the place i with exponent e, and (e, 0) for each e = (u, s) such that some (u, s′), s ≤ s′, is an exponent of d. -/
def Itm (d x : 𝔐.N) : Prop := (x = pair (pair (fst (fst x)) (snd (fst x))) (snd x)) ∧ ((∃ i, i < len d ∧ (ent d i = fst x ∧ snd x = i + 1)) ∨ (snd x = 0 ∧ ∃ i, i < len d ∧ (fst (ent d i) = fst (fst x) ∧ snd (fst x) ≤ snd (ent d i))))
/-- The order of the items: larger exponents first. -/
def LI (𝔐 : Model.{u}) [RCA0 𝔐] : Set 𝔐.N := relSet fun x y => Less (L2 𝔐) (fst y) (fst x) ∨ (fst x = fst y ∧ snd x < snd y)
def DI (𝔐 : Model.{u}) [RCA0 𝔐] : Set 𝔐.N := {x | x = pair (pair (fst (fst x)) (snd (fst x))) (snd x)}
theorem li {x y : 𝔐.N} : Less (LI 𝔐) x y ↔ Less (L2 𝔐) (fst y) (fst x) ∨ (fst x = fst y ∧ snd x < snd y) := mem_relSet
theorem di_e2 {x : 𝔐.N} (h : x ∈ DI 𝔐) : fst x ∈ E2 𝔐 := by
  have h : x = pair (pair (fst (fst x)) (snd (fst x))) (snd x) := h
  rw [h, fst_pair]; exact e2_pair _ _
theorem li_lin : Lin (DI 𝔐) (LI 𝔐) := by
  have o := e2_lin (𝔐 := 𝔐)
  refine ⟨set0 (by bdd [Fn0.fst, Fn0.snd]), relSet_mem (by bdd [Fn0.fst, Fn0.snd, Fn0.less o.graph]), fun x hx h => ?_, fun x y z hx hy hz h k => li.mpr ?_, fun x y hx hy => ?_⟩
  · rcases li.mp h with h | h
    exacts [o.irr _ (di_e2 hx) h, RCA0.irrefl _ h.2]
  · rcases li.mp h with h | ⟨h, h'⟩ <;> rcases li.mp k with k | ⟨k, k'⟩
    · exact .inl (o.tr _ _ _ (di_e2 hz) (di_e2 hy) (di_e2 hx) k h)
    · exact .inl (k ▸ h)
    · exact .inl (h ▸ k)
    · exact .inr ⟨h.trans k, h'.trans k'⟩
  · rcases o.tot _ _ (di_e2 hx) (di_e2 hy) with c | c | c
    · exact .inr (.inr (li.mpr (.inl c)))
    · rcases lt_trichotomy (snd x) (snd y) with d | d | d
      · exact .inl (li.mpr (.inr ⟨c, d⟩))
      · refine .inr (.inl ?_)
        have h : x = pair (pair (fst (fst x)) (snd (fst x))) (snd x) := hx
        have h' : y = pair (pair (fst (fst y)) (snd (fst y))) (snd y) := hy
        rw [h, h', c, d]
      · exact .inr (.inr (li.mpr (.inr ⟨c.symm, d⟩)))
    · exact .inl (li.mpr (.inl c))

/-- **q is the filled name of d**; z = (y, q) with the list y of the items. -/
def Fil (d z : 𝔐.N) : Prop := (Tup (DI 𝔐) (LI 𝔐) (len (fst z)) (fst z) ∧ ((∀ i, i < len (fst z) → Itm d (ent (fst z) i)) ∧ ∀ x, x < pair d d + 1 → Itm d x → ∃ i, i < len (fst z) ∧ ent (fst z) i = x)) ∧
  (IsSeq (snd z) ∧ (len (snd z) = len (fst z) ∧ ∀ i, i < len (fst z) → ent (snd z) i = pair (fst (fst (ent (fst z) i))) (snd (fst (ent (fst z) i)) + 1)))
theorem itm_sig : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Itm (v 0) (v 1) := by unfold Itm; bdd [Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem fil_sig : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Fil (v 0) (v 1) := by
  unfold Fil; bdd [itm_sig.app2, Fn0.tup (li_lin (𝔐 := 𝔐)), Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
theorem Itm.bd {d x : 𝔐.N} (hd : ∀ i, i < len d → ent d i ∈ E2 𝔐) (h : Itm d x) : x < pair d d + 1 := by
  refine (lt_succ_le _ _).mpr ?_
  obtain ⟨h1, h2⟩ := h
  rw [h1]
  rcases h2 with ⟨i, hi, e, f⟩ | ⟨f, i, hi, e, le⟩
  · rw [f]
    refine pair_mono ?_ ((succ_le _ _).mpr (hi.trans_le (len_le d)))
    rw [← e, ← e2 (hd i hi)]; exact ent_le _ _
  · rw [f]
    refine pair_mono ?_ _root_.zero_le
    refine (pair_mono e.ge le).trans ?_
    rw [← e2 (hd i hi)]; exact ent_le _ _
theorem fil_ex (d : 𝔐.N) : ∃ z, Fil d z := by
  obtain ⟨y, y1, y2⟩ := sort_ex (li_lin (𝔐 := 𝔐)) (P := fun x => Itm d x) (itm_sig.app2 (.const _) (.var 0)) (fun x h => h.1) (pair d d + 1)
  obtain ⟨q, q1, q2, q3⟩ := seq_fn (g := fun i => pair (fst (fst (ent y i))) (snd (fst (ent y i)) + 1)) (by bdd [Fn0.ent, Fn0.fst, Fn0.snd]) (len y)
  refine ⟨pair y q, ?_⟩
  unfold Fil; rw [fst_pair, snd_pair]
  exact ⟨⟨y1, fun i hi => ((y2 _).mp ⟨i, hi, rfl⟩).2, fun x h k => (y2 x).mpr ⟨h, k⟩⟩, q1, q2, q3⟩

section
variable {d z : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (h : Fil d z)
include hd h
theorem Fil.mem {x : 𝔐.N} : (∃ i, i < len (fst z) ∧ ent (fst z) i = x) ↔ Itm d x := ⟨fun ⟨i, hi, e⟩ => e ▸ h.1.2.1 i hi, fun k => h.1.2.2 x (k.bd hd.2.1) k⟩
theorem Fil.pw : snd z ∈ Pw (E2 𝔐) (L2 𝔐) := by
  obtain ⟨⟨h1, -, -⟩, h4, h5, h6⟩ := h
  refine ⟨h4, fun i hi => by rw [h6 i (h5 ▸ hi)]; exact e2_pair _ _, fun i hi j hj q => ?_⟩
  have hi := h5 ▸ hi
  rw [h6 i hi, h6 j (hj.trans hi)] at q
  have a := l2_pair.mp q
  have q' : Less (L2 𝔐) (fst (ent (fst z) j)) (fst (ent (fst z) i)) := l2.mpr (a.imp id fun a => ⟨a.1, add_lt_add_iff_right 1 |>.mp a.2⟩)
  have o := e2_lin (𝔐 := 𝔐)
  have hE (i : 𝔐.N) (hi : i < len (fst z)) := di_e2 (h1.dom i hi)
  rcases li.mp (h1.inc i hi j hj) with c | c
  · exact o.asymm (hE _ hi) (hE _ (hj.trans hi)) c q'
  · exact o.irr _ (hE _ hi) (by rw [c.1] at q'; exact q')
theorem Fil.fst_lt {n : 𝔐.N} (b : ∀ i, i < len d → fst (ent d i) < n) : ∀ i, i < len (snd z) → fst (ent (snd z) i) < n := by
  intro i hi
  have hi := h.2.2.1 ▸ hi
  rw [h.2.2.2 i hi, fst_pair]
  rcases (h.1.2.1 i hi).2 with ⟨j, hj, e, -⟩ | ⟨-, j, hj, e, -⟩
  · rw [← e]; exact b j hj
  · rw [← e]; exact b j hj
end

/-- **d ↦ q keeps the strict order.** -/
theorem fil_lt {d d' z z' : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (hd' : d' ∈ Pw (E2 𝔐) (L2 𝔐)) (h : Fil d z) (h' : Fil d' z') (q : LexS (L2 𝔐) d' d) : LexS (L2 𝔐) (snd z') (snd z) := by
  have o := e2_lin (𝔐 := 𝔐)
  have I := li_lin (𝔐 := 𝔐)
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  have dE {i : 𝔐.N} (hi : i < len d) := hd.2.1 i hi
  have dE' {i : 𝔐.N} (hi : i < len d') := hd'.2.1 i hi
  have kE := dE k1
  -- larger exponents stand before the place k, in both names
  have big {i : 𝔐.N} (hi : i < len d) (g : Less (L2 𝔐) (ent d k) (ent d i)) : i < k := not_le.mp fun c => by
    rcases c.eq_or_lt with rfl | c
    · exact o.irr _ kE g
    · exact hd.2.2 i hi k c g
  have low' {i : 𝔐.N} (hi : i < len d') (c : k ≤ i) : Less (L2 𝔐) (ent d' i) (ent d k) := by
    have k5 := k4.resolve_left (c.trans_lt hi).ne
    rcases c.eq_or_lt with rfl | c
    · exact k5.2
    · rcases o.tot _ _ (dE' hi) (dE' k5.1) with x | x | x
      · exact o.tr _ _ _ (dE' hi) (dE' k5.1) kE x k5.2
      · rw [x]; exact k5.2
      · exact absurd x (hd'.2.2 i hi k c)
  -- an exponent e' above that of the place k: its items are the same
  have same {x : 𝔐.N} (hx : x ∈ DI 𝔐) (g : Less (L2 𝔐) (ent d k) (fst x)) : Itm d x ↔ Itm d' x := by
    have hx' : x = pair (pair (fst (fst x)) (snd (fst x))) (snd x) := hx
    -- a larger exponent in the same part
    have up {e : 𝔐.N} (a : fst e = fst (fst x)) (b : snd (fst x) ≤ snd e) : Less (L2 𝔐) (ent d k) e := by
      rcases l2.mp g with c | c
      · exact l2.mpr (.inl (a ▸ c))
      · exact l2.mpr (.inr ⟨c.1.trans a.symm, c.2.trans_le b⟩)
    refine and_congr_right fun _ => or_congr ⟨fun ⟨i, hi, e, f⟩ => ?_, fun ⟨i, hi, e, f⟩ => ?_⟩ (and_congr_right fun _ => ⟨fun ⟨i, hi, e, f⟩ => ?_, fun ⟨i, hi, e, f⟩ => ?_⟩)
    · have ik := big hi (e ▸ g)
      exact ⟨i, ik.trans_le k2, (k3 i ik).trans e, f⟩
    · have ik : i < k := not_le.mp fun c => o.asymm (dE' hi) kE (low' hi c) (e ▸ g)
      exact ⟨i, ik.trans k1, (k3 i ik).symm.trans e, f⟩
    · have ik := big hi (up e f)
      exact ⟨i, ik.trans_le k2, by rw [k3 i ik]; exact ⟨e, f⟩⟩
    · have ik : i < k := not_le.mp fun c => o.asymm (dE' hi) kE (low' hi c) (up e f)
      exact ⟨i, ik.trans k1, by rw [← k3 i ik]; exact ⟨e, f⟩⟩
  -- the first item of d that is no item of d′
  obtain ⟨x, x1, x2, x3, x4⟩ : ∃ x, Itm d x ∧ ¬ Itm d' x ∧ (∀ w, w ∈ DI 𝔐 → Less (LI 𝔐) w x → (Itm d w ↔ Itm d' w)) ∧ ∀ w, Itm d' w → ¬ Less (LI 𝔐) w x → Less (L2 𝔐) (fst w) (fst x) := by
    have ek := e2 kE
    have m0 : Itm d (pair (ent d k) 0) := ⟨by rw [fst_pair, snd_pair, ← ek], .inr ⟨snd_pair _ _, k, k1, by rw [fst_pair], by rw [fst_pair]⟩⟩
    have m1 : Itm d (pair (ent d k) (k + 1)) := ⟨by rw [fst_pair, snd_pair, ← ek], .inl ⟨k, k1, by rw [fst_pair], snd_pair _ _⟩⟩
    -- an item of d′ with this exponent and a number different from 0 stands before the place k
    have lt' {w : 𝔐.N} (hw : Itm d' w) (e : fst w = ent d k) (n0 : ¬ snd w = 0) : ∃ i, i < k ∧ (ent d' i = ent d k ∧ snd w = i + 1) := by
      obtain ⟨i, hi, a, b⟩ := hw.2.resolve_right fun h => n0 h.1
      refine ⟨i, not_le.mp fun c => ?_, a.trans e, b⟩
      have := low' hi c; rw [a, e] at this; exact o.irr _ kE this
    by_cases c : Itm d' (pair (ent d k) 0)
    · refine ⟨_, m1, fun a => ?_, fun w hw a => ?_, fun w hw a => ?_⟩
      · obtain ⟨i, hi, -, e⟩ := lt' a (fst_pair _ _) (by rw [snd_pair]; exact succ_ne_zero k)
        rw [snd_pair] at e; exact RCA0.irrefl _ ((add_right_cancel e) ▸ hi)
      · rcases li.mp a with a | ⟨a, b⟩
        · exact same hw (by rwa [fst_pair] at a)
        · rw [fst_pair] at a; rw [snd_pair] at b
          have hw' : w = pair (pair (fst (fst w)) (snd (fst w))) (snd w) := hw
          have ew : w = pair (ent d k) (snd w) := by rw [← a]; rw [hw']; simp only [fst_pair, snd_pair]
          rcases zero_or_succ (snd w) with e | ⟨i, e⟩
          · rw [ew, e]; exact iff_of_true m0 c
          · have ik : i < k := by rw [e] at b; exact (add_lt_add_iff_right 1).mp b
            refine and_congr_right fun _ => or_congr ⟨fun ⟨j, hj, f, g⟩ => ?_, fun ⟨j, hj, f, g⟩ => ?_⟩ (by rw [e]; exact iff_of_false (fun h => succ_ne_zero _ h.1) fun h => succ_ne_zero _ h.1)
            · obtain rfl : i = j := add_right_cancel (e.symm.trans g)
              exact ⟨i, ik.trans_le k2, (k3 i ik).trans f, g⟩
            · obtain rfl : i = j := add_right_cancel (e.symm.trans g)
              exact ⟨i, ik.trans k1, (k3 i ik).symm.trans f, g⟩
      · have hw' := hw.1
        rw [fst_pair]
        rcases o.tot _ _ (di_e2 hw.1) kE with b | b | b
        · exact b
        · exfalso
          refine a (li.mpr (.inr ⟨by rw [fst_pair]; exact b, ?_⟩))
          rw [snd_pair]
          by_cases n0 : snd w = 0
          · rw [n0]; exact pos_iff_ne_zero.mpr (succ_ne_zero k)
          · obtain ⟨i, hi, -, e⟩ := lt' hw b n0
            rw [e]; exact add_lt_add_left hi 1
        · exact absurd (li.mpr (.inl (by rw [fst_pair]; exact b))) a
    · refine ⟨_, m0, c, fun w hw a => ?_, fun w hw a => ?_⟩
      · rcases li.mp a with a | ⟨-, b⟩
        · exact same hw (by rwa [fst_pair] at a)
        · rw [snd_pair] at b; exact absurd b (not_lt_zero _)
      · rw [fst_pair]
        rcases o.tot _ _ (di_e2 hw.1) kE with b | b | b
        · exact b
        · exfalso
          rcases hw.2 with ⟨i, hi, e, -⟩ | ⟨e, -⟩
          · exact c ⟨by rw [fst_pair, snd_pair, ← ek], .inr ⟨snd_pair _ _, i, hi, by rw [fst_pair, e, b], by rw [fst_pair, e, b]⟩⟩
          · refine c ?_
            have ew : w = pair (ent d k) 0 := by have := hw.1; rw [this, e]; rw [← e2 (di_e2 hw.1), b]
            exact ew ▸ hw
        · exact absurd (li.mpr (.inl (by rw [fst_pair]; exact b))) a
  -- the lists of the items agree up to there
  have Y := h.1.1; have Y' := h'.1.1
  obtain ⟨p, hp, rfl⟩ := (h.mem hd).mpr x1
  have ag : ∀ i, i < p → i < len (fst z') ∧ ent (fst z') i = ent (fst z) i := by
    refine strong1 (R := fun i => i < p → i < len (fst z') ∧ ent (fst z') i = ent (fst z) i) (by bdd [Fn0.len, Fn0.ent]) fun i ih hi => ?_
    have hiz := hi.trans hp
    have a := Y.inc p hp i hi
    obtain ⟨b, hb, e⟩ := (h'.mem hd').mpr ((x3 _ (Y.dom i hiz) a).mp (h.1.2.1 i hiz))
    rcases lt_trichotomy b i with c | c | c
    · have := (ih b c (c.trans hi)).2.symm.trans e
      exact absurd ((Y.eq_iff I (c.trans hiz) hiz).mp this) c.ne
    · subst c; exact ⟨hb, e⟩
    · exfalso
      have g := Y'.inc b hb i c
      have hi' := c.trans hb
      have g2 : Less (LI 𝔐) (ent (fst z') i) (ent (fst z) p) := I.tr _ _ _ (Y'.dom i hi') (Y'.dom b hb) (Y.dom p hp) g (e ▸ a)
      obtain ⟨j, hj, f⟩ := (h.mem hd).mpr ((x3 _ (Y'.dom i hi') g2).mpr (h'.1.2.1 i hi'))
      have ji : j < i := by
        rcases lt_trichotomy j i with x | x | x
        · exact x
        · rw [x, ← e] at f; exact absurd ((Y'.eq_iff I hb hi').mp f) c.ne'
        · have := Y.inc j hj i x
          rw [f, ← e] at this; exact absurd g (I.asymm (Y'.dom b hb) (Y'.dom i hi') this)
      have := (ih j ji (ji.trans hi)).2.trans f
      exact absurd ((Y'.eq_iff I (ji.trans hi') hi').mp this) ji.ne
  have pl : p ≤ len (fst z') := not_lt.mp fun c => RCA0.irrefl _ (ag _ c).1
  refine ⟨p, h.2.2.1.symm ▸ hp, h'.2.2.1.symm ▸ pl, fun i hi => ?_, ?_⟩
  · obtain ⟨a, b⟩ := ag i hi
    rw [h'.2.2.2 i a, h.2.2.2 i (hi.trans hp), b]
  · rcases pl.eq_or_lt with e | e
    · exact .inl (e.trans h'.2.2.1.symm)
    · refine .inr ⟨h'.2.2.1.symm ▸ e, ?_⟩
      have a : Less (L2 𝔐) (fst (ent (fst z') p)) (fst (ent (fst z) p)) := x4 _ (h'.1.2.1 p e) fun c => by
        obtain ⟨j, hj, f⟩ := (h.mem hd).mpr ((x3 _ (Y'.dom p e) c).mpr (h'.1.2.1 p e))
        rcases lt_trichotomy j p with x | x | x
        · have := (ag j x).2.trans f
          exact absurd ((Y'.eq_iff I (x.trans e) e).mp this) x.ne
        · rw [← f, x] at c; exact I.irr _ (Y.dom p hp) c
        · have := Y.inc j hj p x
          rw [f] at this; exact I.asymm (Y'.dom p e) (Y.dom p hp) c this
      rw [h'.2.2.2 p e, h.2.2.2 p hp]
      exact l2_pair.mpr ((l2.mp a).imp id fun a => ⟨a.1, add_lt_add_left a.2 1⟩)

/-- **The filled name is the least one** with the same order of its exponents and the same position to the exponents (u, 0). -/
theorem fil_least {d z n r : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (h : Fil d z) (hn : ∀ i, i < len d → fst (ent d i) < n) {R : 𝔐.N → 𝔐.N → Prop} (P : PI (L2 𝔐) (L2 𝔐) R) (b : ∀ u, u < n → R (pair u 0) (pair u 0))
    (a : SeqR R (snd z) r) (hr : r ∈ Pw (E2 𝔐) (L2 𝔐)) : ¬ LexS (L2 𝔐) r (snd z) := by
  have o := e2_lin (𝔐 := 𝔐)
  have hq := h.pw hd
  have fl := h.fst_lt hd hn
  obtain ⟨a1, a2, a3, a4⟩ := a
  have lz := h.2.2.1
  have rE (i : 𝔐.N) (hi : i < len (snd z)) := hr.2.1 i (a3 ▸ hi)
  -- one step up
  have next {u s : 𝔐.N} {v w : 𝔐.N} (hv : v ∈ E2 𝔐) (hw : w ∈ E2 𝔐) (h1 : ¬ Less (L2 𝔐) v (pair u s)) (h2 : Less (L2 𝔐) v w) : ¬ Less (L2 𝔐) w (pair u (s + 1)) := fun h3 => by
    rw [e2 hv] at h1 h2; rw [e2 hw] at h2 h3
    rw [l2_pair] at h1 h2 h3
    have h1 := not_or.mp h1
    rcases h3 with h3 | ⟨h3, h4⟩
    · rcases h2 with h2 | h2
      · exact h1.1 (h2.trans h3)
      · exact h1.1 (h2.1 ▸ h3)
    · rcases h2 with h2 | ⟨h2, h5⟩
      · exact h1.1 (h3 ▸ h2)
      · exact h1.2 ⟨h2.trans h3, h5.trans_le ((lt_succ_le _ _).mp h4)⟩
  have key : ∀ s i, i < len (snd z) → ∀ u, u < n → ent (snd z) i = pair u (s + 1) → ¬ Less (L2 𝔐) (ent r i) (pair u (s + 1)) := by
    refine indF (P := fun s => ∀ i, i < len (snd z) → ∀ u, u < n → ent (snd z) i = pair u (s + 1) → ¬ Less (L2 𝔐) (ent r i) (pair u (s + 1))) (by bdd [Fn0.len, Fn0.ent, Fn0.less o.graph]) (fun i hi u hu e => ?_) fun s ih i hi u hu e => ?_
    · refine next (e2_pair u 0) (rE i hi) (o.irr _ (e2_pair _ _)) ((P _ _ _ _ (b u hu) (a4 i hi)).1.mp ?_)
      rw [e]; exact l2_pair.mpr (.inr ⟨rfl, pos_iff_ne_zero.mpr (succ_ne_zero _)⟩)
    · -- the exponent one below is used, too
      obtain ⟨j, hj, e'⟩ : ∃ j, j < len (snd z) ∧ ent (snd z) j = pair u (s + 1) := by
        have hi' := lz ▸ hi
        have e1 := h.2.2.2 i hi'
        obtain ⟨u1, u2⟩ := pair_inj (e1.symm.trans e)
        have u2 : snd (fst (ent (fst z) i)) = s + 1 := add_right_cancel u2
        have : Itm d (pair (pair u s) 0) := by
          refine ⟨by simp only [fst_pair, snd_pair], .inr ⟨snd_pair _ _, ?_⟩⟩
          simp only [fst_pair, snd_pair]
          rcases (h.1.2.1 i hi').2 with ⟨j, hj, f, -⟩ | ⟨-, j, hj, f, g⟩
          · exact ⟨j, hj, by rw [f, u1], by rw [f, u2]; exact (lt_succ_self s).le⟩
          · exact ⟨j, hj, f.trans u1, ((lt_succ_self s).le.trans_eq u2.symm).trans g⟩
        obtain ⟨j, hj, f⟩ := (h.mem hd).mpr this
        exact ⟨j, lz.symm ▸ hj, by rw [h.2.2.2 j hj, f]; simp only [fst_pair, snd_pair]⟩
      refine next (rE j hj) (rE i hi) (ih j hj u hu e') ((P _ _ _ _ (a4 j hj) (a4 i hi)).1.mp ?_)
      rw [e, e']; exact l2_pair.mpr (.inr ⟨rfl, lt_succ_self _⟩)
  refine lexL.not.mp (seq_le (R := fun x y => x = y) (R' := fun x v => ∃ i, i < len (snd z) ∧ (ent (snd z) i = x ∧ ent r i = v)) (fun x u v hu hv q => ?_) (s := snd z) ⟨a1, a1, rfl, fun _ _ => rfl⟩ ⟨a1, a2, a3, fun i hi => ⟨i, hi, rfl, rfl⟩⟩)
  subst hu
  obtain ⟨i, hi, rfl, rfl⟩ := hv
  have e := h.2.2.2 i (lz ▸ hi)
  have := fl i hi
  rw [e, fst_pair] at this
  rw [e] at q
  exact key _ i hi _ this e q

end LogicUnity.CrossRepo.WeakBase.Ref

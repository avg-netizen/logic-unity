import LogicUnity.CrossRepo.RoadWeakBaseLsnPat
import LogicUnity.CrossRepo.RoadWeakBaseOmcNam

/-!
# WEAK BASE: `Lies` and `Few` in the models, for ω·ξ and for ξ ↦ β + ξ

On ℕ, for a level: *Lies*: every finite set of points lies in a copy of a pattern, and the pattern determines what its copies look like, that is, which tuples of members are copies of which patterns. *Few*: for each n there are only finitely many patterns with n points, up to having the same copies.

* `Sub y u c`: c lists the members of y at the places u.
* **`LookM`, `LookB`**: y and y′, in two worlds, look the same: at the same places u they have closed tuples with the same data.
* **`lies_mul`, `lies_add`** (*Lies*): each list s of names lies in a closed tuple y, and every closed tuple y′ with the datum of y, in any world, looks the same as y. For ξ ↦ β + ξ the second world has its own β′.
* **`few_mul`, `few_add`** (*Few*): for each n of the model a number of the model lists the data of all closed tuples with n members, over all linear orders, and for all β. The datum is the pattern here, so "up to having the same copies" is not needed.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Lsn
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Mif LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Omr
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Members at given places -/

/-- c lists the members of y at the places u. -/
def Sub (y u c : 𝔐.N) : Prop := IsSeq c ∧ len c = len u ∧ ∀ i, i < len u → ent u i < len y ∧ ent c i = ent y (ent u i)
/-- **y over (D, L) and y′ over (D′, L′) look the same for ω·ξ**. -/
def LookM (D L D' L' : Set 𝔐.N) (y y' : 𝔐.N) : Prop := len y' = len y ∧ ∀ u c c' Q, Sub y u c → Sub y' u c' → ((ClosedM D L c ∧ DatM D L Q c) ↔ (ClosedM D' L' c' ∧ DatM D' L' Q c'))
/-- **The same for ξ ↦ B + ξ and ξ ↦ B′ + ξ.** -/
def LookB (D L : Set 𝔐.N) (B : 𝔐.N) (D' L' : Set 𝔐.N) (B' y y' : 𝔐.N) : Prop := len y' = len y ∧ ∀ u c c' Q, Sub y u c → Sub y' u c' → ((ClosedB D L B c ∧ DatB D L B Q c) ↔ (ClosedB D' L' B' c' ∧ DatB D' L' B' Q c'))

section
variable {D L D' L' : Set 𝔐.N} {B B' y y' u c c' P Q : 𝔐.N}

/-- The members at the places u increase in both worlds or in none; the places increase then. -/
theorem sub_tup (l : Lin D L) (l' : Lin D' L') (T : Tup (Pw D L) (LexL L) (len y) y) (T' : Tup (Pw D' L') (LexL L') (len y') y') (s : Sub y u c) (s' : Sub y' u c') (h : Tup (Pw D L) (LexL L) (len c) c) :
    Tup (Pw D' L') (LexL L') (len c') c' ∧ ∀ i, i < len u → ∀ j, j < i → ent u j < ent u i := by
  have lt {i j : 𝔐.N} (hi : i < len u) (hj : j < i) : ent u j < ent u i := by
    have := h.inc i (s.2.1.symm ▸ hi) j hj
    rw [(s.2.2 i hi).2, (s.2.2 j (hj.trans hi)).2] at this
    exact (T.lt_iff (pw_lin l) (s.2.2 j (hj.trans hi)).1 (s.2.2 i hi).1).mp this
  refine ⟨⟨s'.1, rfl, fun i hi => ?_, fun i hi j hj => ?_⟩, fun i hi j hj => lt hi hj⟩
  · have hi := s'.2.1 ▸ hi; rw [(s'.2.2 i hi).2]; exact T'.dom _ (s'.2.2 i hi).1
  · have hi := s'.2.1 ▸ hi
    rw [(s'.2.2 i hi).2, (s'.2.2 j (hj.trans hi)).2]
    exact (T'.lt_iff (pw_lin l') (s'.2.2 j (hj.trans hi)).1 (s'.2.2 i hi).1).mpr (lt hi hj)

/-- The same facts hold for the members at the places u. -/
theorem sub_sam (S : Sam D L B D' L' B' y y') (s : Sub y u c) (s' : Sub y' u c') (m : ∀ i, i < len u → ∀ j, j < i → ent u j < ent u i) : Sam D L B D' L' B' c c' := by
  have a {i : 𝔐.N} (hi : i < len c) : i < len u := s.2.1 ▸ hi
  have m' {i j : 𝔐.N} (hi : i < len u) (h : j ≤ i) : ent u j ≤ ent u i := h.eq_or_lt.elim (fun e => (congrArg (ent u) e).le) fun k => (m i hi j k).le
  have p {i : 𝔐.N} (hi : i < len c) := (s.2.2 i (a hi)).1
  have r {i : 𝔐.N} (hi : i < len c) := (s.2.2 i (a hi)).2
  have r' {i : 𝔐.N} (hi : i < len c) := (s'.2.2 i (a hi)).2
  refine ⟨s'.2.1.trans s.2.1.symm, fun i hi => ?_, fun i hi i' hi' j hj j' hj' h h' => ?_, fun i hi j hj h => ?_, fun i hi j hj => ?_, fun i hi => ?_⟩
  · rw [r hi, r' hi]; exact S.zero _ (p hi)
  · rw [r hi, r' hi, r hi', r' hi', r hj, r' hj, r hj', r' hj']; exact S.eas _ (p hi) _ (p hi') _ (p hj) _ (p hj') (m' (a hi') h) (m' (a hj') h')
  · rw [r hi, r' hi, r hj, r' hj]; exact S.tig _ (p hi) _ (p hj) (m _ (a hj) _ h)
  · rw [r hi, r' hi, r hj, r' hj]; exact S.map _ (p hi) _ (p hj)
  · rw [r hi, r' hi]; exact S.val _ (p hi)

theorem Sam.symm (S : Sam D L B D' L' B' y y') : Sam D' L' B' D L B y' y := by
  have e := S.len
  exact ⟨e.symm, fun p hp => (S.zero p (e ▸ hp)).symm, fun p hp p' hp' q hq q' hq' a b => (S.eas p (e ▸ hp) p' (e ▸ hp') q (e ▸ hq) q' (e ▸ hq') a b).symm, fun p hp q hq a => (S.tig p (e ▸ hp) q (e ▸ hq) a).symm,
    fun p hp q hq => (S.map p (e ▸ hp) q (e ▸ hq)).symm, fun q hq => (S.val q (e ▸ hq)).symm⟩

/-- **Closed tuples with one datum look the same**, for ξ ↦ β + ξ. -/
theorem lookB (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (hy : ClosedB D L B y) (d : DatB D L B P y) (hy' : ClosedB D' L' B' y') (d' : DatB D' L' B' P y') : LookB D L B D' L' B' y y' := by
  have key {D L D' L' : Set 𝔐.N} {B B' y y' u c c' Q : 𝔐.N} (l : Lin D L) (l' : Lin D' L') (hB' : B' ∈ Pw D' L') (hy : ClosedB D L B y) (hy' : ClosedB D' L' B' y') (S : Sam D L B D' L' B' y y') (s : Sub y u c) (s' : Sub y' u c')
      (h : ClosedB D L B c ∧ DatB D L B Q c) : ClosedB D' L' B' c' ∧ DatB D' L' B' Q c' := by
    obtain ⟨T, m⟩ := sub_tup l l' hy.tup hy'.tup s s' h.1.tup
    have k := (dat_sam h.2).mpr (sub_sam S s s' m)
    exact ⟨two_closedB l l' hB' h.1 h.2 T k, k⟩
  have S := (dat_sam d).mp d'
  exact ⟨S.len, fun u c c' Q s s' => ⟨key l l' hB' hy hy' S s s', key l' l hB hy' hy (Sam.symm S) s' s⟩⟩

/-- **Closed tuples with one datum look the same**, for ω·ξ. -/
theorem lookM (l : Lin D L) (l' : Lin D' L') (hy : ClosedM D L y) (d : DatM D L P y) (hy' : ClosedM D' L' y') (d' : DatM D' L' P y') : LookM D L D' L' y y' := by
  have key {D L D' L' : Set 𝔐.N} {y y' u c c' P Q : 𝔐.N} (l : Lin D L) (l' : Lin D' L') (hy : ClosedM D L y) (d : DatM D L P y) (hy' : ClosedM D' L' y') (d' : DatM D' L' P y') (s : Sub y u c) (s' : Sub y' u c')
      (h : ClosedM D L c ∧ DatM D L Q c) : ClosedM D' L' c' ∧ DatM D' L' Q c' := by
    obtain ⟨S, sh, va⟩ := (datM_sam d).mp d'
    obtain ⟨T, m⟩ := sub_tup (sum_lin l) (sum_lin l') hy.1.tup hy'.1.tup s s' h.1.1.tup
    have a {i : 𝔐.N} (hi : i < len c) : i < len u := s.2.1 ▸ hi
    have k := (datM_sam (D' := D') (L' := L') (c := c') h.2).mpr ⟨sub_sam S s s' m, fun i hi j hj => by
        rw [(s.2.2 i (a hi)).2, (s'.2.2 i (a hi)).2, (s.2.2 j (a hj)).2, (s'.2.2 j (a hj)).2]; exact sh _ (s.2.2 i (a hi)).1 _ (s.2.2 j (a hj)).1,
      fun i hi => by rw [(s.2.2 i (a hi)).2, (s'.2.2 i (a hi)).2]; exact va _ (s.2.2 i (a hi)).1⟩
    exact ⟨two_closed l l' h.1 h.2 T k, k⟩
  exact ⟨((datM_sam d).mp d').1.len, fun u c c' Q s s' => ⟨key l l' hy d hy' d' s s', key l' l hy' d' hy d s' s⟩⟩
end

/-! ### `Lies` -/

/-- **`Lies` for ω·ξ.** -/
theorem lies_mul {D L : Set 𝔐.N} (l : Lin D L) {s : 𝔐.N} (hs : ∀ i, i < len s → ent s i ∈ Pw (FD D) (FL L)) : ∃ P y σ, (ClosedM D L y ∧ DatM D L P y ∧ Plc y s σ) ∧
    ∀ D' L' : Set 𝔐.N, Lin D' L' → ∀ y', ClosedM D' L' y' → DatM D' L' P y' → LookM D L D' L' y y' := by
  obtain ⟨y, h⟩ := sup_ex l hs
  obtain ⟨P, d⟩ := datM_ex l h.1.1.1.tup.dom
  obtain ⟨σ, hσ⟩ := plc_ex l h.1.2
  exact ⟨P, y, σ, ⟨h.1.1, d, hσ⟩, fun D' L' l' y' hy' d' => lookM l l' h.1.1 d hy' d'⟩

/-- **`Lies` for ξ ↦ β + ξ.** -/
theorem lies_add {D L : Set 𝔐.N} (l : Lin D L) {B s : 𝔐.N} (hB : B ∈ Pw D L) (hs : ∀ i, i < len s → ent s i ∈ Pw D L) : ∃ P y σ, (ClosedB D L B y ∧ DatB D L B P y ∧ Plc y s σ) ∧
    ∀ D' L' : Set 𝔐.N, Lin D' L' → ∀ B' y', B' ∈ Pw D' L' → ClosedB D' L' B' y' → DatB D' L' B' P y' → LookB D L B D' L' B' y y' := by
  obtain ⟨y, h, h'⟩ := closed_sup l hB hs
  obtain ⟨P, d⟩ := datB_ex l hB h.tup.dom
  obtain ⟨σ, hσ⟩ := plc_ex l (y := y) (s := s) h'
  exact ⟨P, y, σ, ⟨h, d, hσ⟩, fun D' L' l' B' y' hB' hy' d' => lookB l l' hB hB' h d hy' d'⟩

/-! ### `Few` -/

/-- Increasing lists of numbers below b are bounded. -/
theorem inc_bd (b : 𝔐.N) : ∃ w, ∀ s, Tup Set.univ (NLt 𝔐) (len s) s → (∀ i, i < len s → ent s i < b) → s < w := by
  obtain ⟨w, hw⟩ := cert_ex b b
  exact ⟨w, fun s T h => hw.bd T.seq (inj_le h fun i hi j hj e => (T.eq_iff nlt_lin hi hj).mp e) h⟩

/-- The data of tuples with n members, for ξ ↦ β + ξ, are bounded. -/
theorem datB_bd (n : 𝔐.N) : ∃ w, ∀ (D L : Set 𝔐.N) (B P y : 𝔐.N), DatB D L B P y → len y = n → P < w := by
  obtain ⟨w, hw⟩ := inc_bd (fbd n)
  refine ⟨pair n w + 1, fun D L B P y d e => ?_⟩
  subst e
  rw [d.1]
  exact (lt_succ_le _ _).mpr (pair_mono le_rfl (hw _ d.2.1 fun i hi => fct_lt ((d.2.2 _).mp ⟨i, hi, rfl⟩)).le)

/-- The same for ω·ξ. -/
theorem datM_bd (n : 𝔐.N) : ∃ w, ∀ (D L : Set 𝔐.N) (P y : 𝔐.N), DatM D L P y → len y = n → P < w := by
  obtain ⟨w, hw⟩ := datB_bd n
  obtain ⟨v, hv⟩ := inc_bd (𝔐 := 𝔐) (pair 1 (pair n n) + 1)
  refine ⟨pair w v + 1, fun D L P y d e => ?_⟩
  rw [d.1]
  refine (lt_succ_le _ _).mpr (pair_mono (hw _ _ _ _ _ d.2.1 e).le (hv _ d.2.2.1 fun i hi => ?_).le)
  subst e
  refine (lt_succ_le _ _).mpr ?_
  rcases (d.2.2.2 _).mp ⟨i, hi, rfl⟩ with ⟨p, hp, q, hq, k, -⟩ | ⟨q, hq, k, -⟩ <;> rw [k]
  · exact pair_mono _root_.zero_le (pair_mono hp.le hq.le)
  · exact pair_mono le_rfl (hq.le.trans (fst_le_pair _ _))

/-- **`Few` for ω·ξ**: for each n one list of the data of all closed tuples with n members, over all linear orders Y. -/
theorem few_mul (n : 𝔐.N) : ∃ T, IsSeq T ∧ ∀ P, (∃ a, a < len T ∧ ent T a = P) ↔ ∃ D L : Set 𝔐.N, Lin D L ∧ ∃ y, ClosedM D L y ∧ DatM D L P y ∧ len y = n := by
  obtain ⟨O, hO, o, h⟩ := rep_mul (𝔐 := 𝔐)
  obtain ⟨w, hw⟩ := datM_bd n
  obtain ⟨T, t1, t2⟩ := sort_ex nlt_lin (P := fun P => P ∈ O ∧ fst (fst P) = n) (by bdd [Fn0.memF hO, Fn0.fst]) (fun _ _ => Set.mem_univ _) w
  refine ⟨T, t1.seq, fun P => (t2 P).trans ⟨fun ⟨_, a, e⟩ => ?_, fun ⟨D, L, l, y, hy, d, e⟩ => ⟨hw _ _ _ _ d e, ?_, (DatM.len d).trans e⟩⟩⟩
  · obtain ⟨y, hy, d⟩ := (o P).mp a; exact ⟨_, _, nlt_lin, y, hy, d, (DatM.len d).symm.trans e⟩
  · obtain ⟨P', a, d'⟩ := (h D L l y hy.1.tup).mp hy; rwa [datM_uniq d d']

/-- **`Few` for ξ ↦ β + ξ**: for each n one list of the data of all closed tuples with n members, over all linear orders and for all β. -/
theorem few_add (n : 𝔐.N) : ∃ T, IsSeq T ∧ ∀ P, (∃ a, a < len T ∧ ent T a = P) ↔ ∃ D L : Set 𝔐.N, Lin D L ∧ ∃ B y, B ∈ Pw D L ∧ ClosedB D L B y ∧ DatB D L B P y ∧ len y = n := by
  obtain ⟨O, hO, o, h⟩ := rep_all (𝔐 := 𝔐)
  obtain ⟨w, hw⟩ := datB_bd n
  have f {D L : Set 𝔐.N} {B P y : 𝔐.N} (d : DatB D L B P y) : fst P = len y := by rw [d.1, fst_pair]
  obtain ⟨T, t1, t2⟩ := sort_ex nlt_lin (P := fun P => P ∈ O ∧ fst P = n) (by bdd [Fn0.memF hO, Fn0.fst]) (fun _ _ => Set.mem_univ _) w
  refine ⟨T, t1.seq, fun P => (t2 P).trans ⟨fun ⟨_, a, e⟩ => ?_, fun ⟨D, L, l, B, y, hB, hy, d, e⟩ => ⟨hw _ _ _ _ _ d e, ?_, (f d).trans e⟩⟩⟩
  · obtain ⟨B, hB, y, hy, d⟩ := (o P).mp a; exact ⟨_, _, nlt_lin, B, y, hB, hy, d, (f d).symm.trans e⟩
  · obtain ⟨P', a, d'⟩ := (h D L l B y hB hy.tup).mp hy; rwa [datB_uniq d d']

end LogicUnity.CrossRepo.WeakBase.Lsn

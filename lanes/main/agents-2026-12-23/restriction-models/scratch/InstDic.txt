import LogicUnity.CrossRepo.RoadWeakBaseOccUp
import LogicUnity.CrossRepo.RoadWeakBaseFinRec

/-!
# WEAK BASE: if ω^ω is a well-order, sequences of k-tuples of names below ω^ω have good pairs, for each standard k

In every model of RCA₀; `WOo 𝔐` says that the names over the order of the numbers, in the lexicographic order, are a well-order of the model: this is WO(ω^ω).

* **`dickson`**: WO(ω^ω) gives: each sequence of the model of M-tuples of numbers has i < j with v_i ≤ v_j at each place, **for each M of the model**, also a nonstandard one.
  The proof lists boxes. A box fixes the values at some places. The tuples that are above no earlier one lie in finitely many boxes; when v_n is read, one box that contains it is replaced by boxes with one more fixed value. A box with c fixed values has the measure ω^(M − c), and the sum of these descends.
* `prod`: WO(ω^ω) gives the same for k-tuples of names below ω^ω together with N numbers, for each standard k and each N of the model. By induction on k, outside of the model: either one name of the sequence is above infinitely many later ones, and then the last name of these is given by a tuple of numbers, or the last names do not decrease along a subsequence.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Res
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (𝔐) in
/-- **WO(ω^ω) in the model**: no sequence of the model of nonincreasing sequences of numbers descends in the lexicographic order. -/
def WOo : Prop := WO (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐))

/-! ### Functions of the model -/

theorem fn_fun {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) : ∃ H : Set 𝔐.N, ∃ h : IsFun H, ∀ x, h.val x = g x := by
  have h : IsFun (relSet fun x y : 𝔐.N => y = g x) := ⟨relSet_mem (by rdd [hg.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  exact ⟨_, h, fun x => mem_relSet (R := fun x y => y = g x).mp (h.pair_val x)⟩
theorem val_fn {F : Set 𝔐.N} (f : IsFun F) : Fn fun v : Fin 1 → 𝔐.N => f.val (v 0) := ⟨(IsFun.graph f (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩
theorem wo_no {D L : Set 𝔐.N} (w : WO D L) {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (d : ∀ n, g n ∈ D) (h : ∀ n, Less L (g (n + 1)) (g n)) : False := by
  obtain ⟨H, f, e⟩ := fn_fun hg
  exact w.nd ⟨H, f, fun n => by rw [e]; exact d n, fun n => by rw [e, e]; exact h n⟩
theorem rec_fn {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) {a : 𝔐.N} (ha : P a)
    (t : ∀ n y, P y → ∃ y', P y' ∧ R n y y') : ∃ g : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => g (v 0)) ∧ g 0 = a ∧ ∀ n, P (g n) ∧ R n (g n) (g (n + 1)) := by
  obtain ⟨F, f, h1, h2⟩ := rec_ex hR hP ha t
  exact ⟨fun x => f.val x, val_fn f, h1, h2⟩
theorem mono {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (h : ∀ n, g n < g (n + 1)) : ∀ j i, i < j → g i < g j := by
  refine indF (P := fun j => ∀ i, i < j → g i < g j) (by rdd [hg.app1]) (fun i hi => absurd hi (not_lt_zero i)) fun j ih i hi => ?_
  rcases (lt_succ _ _).mp hi with q | rfl
  exacts [(ih i q).trans (h j), h i]

theorem sb_ex : ∃ S : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => S (v 0) (v 1)) ∧ ∀ a b, b ≤ a → b + S a b = a := by
  classical
  let S (a b : 𝔐.N) : 𝔐.N := if h : ∃ d, b + d = a then h.choose else 0
  have h1 {a b d : 𝔐.N} (h : b + d = a) : S a b = d := by
    have k : ∃ d, b + d = a := ⟨d, h⟩
    simp only [S, dif_pos k]; exact add_left_cancel (k.choose_spec.trans h.symm)
  refine ⟨S, ⟨(show Sig0 𝔐 fun w : Fin 3 → 𝔐.N => (w 2 ≤ w 1 → w 2 + w 0 = w 1) ∧ (¬ w 2 ≤ w 1 → w 0 = 0) by rdd).of_iff fun w => ?_⟩, fun a b h => ?_⟩
  · change w 0 = S (w 1) (w 2) ↔ _
    by_cases h : w 2 ≤ w 1
    · obtain ⟨d, hd⟩ := le_iff_exists_add.mp h
      rw [h1 hd.symm]
      exact ⟨fun e => ⟨fun _ => by rw [e]; exact hd.symm, fun k => absurd h k⟩, fun k => add_left_cancel ((k.1 h).trans hd)⟩
    · have : S (w 1) (w 2) = 0 := dif_neg fun ⟨d, hd⟩ => h (hd ▸ le_self_add)
      rw [this]; exact ⟨fun e => ⟨fun k => absurd k h, fun _ => e⟩, fun k => k.2 h⟩
  · obtain ⟨d, hd⟩ := le_iff_exists_add.mp h
    rw [h1 hd.symm]; exact hd.symm
/-- a − b, for b ≤ a. -/
noncomputable def sb (a b : 𝔐.N) : 𝔐.N := sb_ex.choose a b
theorem fn_sb : Fn fun v : Fin 2 → 𝔐.N => sb (v 0) (v 1) := sb_ex.choose_spec.1
theorem sb_add {a b : 𝔐.N} (h : b ≤ a) : b + sb a b = a := sb_ex.choose_spec.2 a b h
theorem sb_left (a b : 𝔐.N) : sb (a + b) a = b := add_left_cancel (sb_add le_self_add)

/-! ### Boxes -/

/-- b fixes the values at different places below M. -/
def Bx (M b : 𝔐.N) : Prop := (∀ k, k < len b → fst (ent b k) < M) ∧ ∀ k, k < len b → ∀ i, i < k → ¬ fst (ent b i) = fst (ent b k)
/-- The tuple x lies in the box b. -/
def Inb (b x : 𝔐.N) : Prop := ∀ k, k < len b → ent x (fst (ent b k)) = snd (ent b k)
/-- b′ is b with one more value w, at the place c. -/
def Ext (b c w b' : 𝔐.N) : Prop := len b' = len b + 1 ∧ (∀ k, k < len b → ent b' k = ent b k) ∧ ent b' (len b) = pair c w
/-- b does not fix the place c. -/
def Free (b c : 𝔐.N) : Prop := ∀ k, k < len b → ¬ fst (ent b k) = c

theorem Bx.len {M b : 𝔐.N} (h : Bx M b) : len b ≤ M := by
  obtain ⟨r, -, -, r1⟩ := seq_fn (g := fun k => fst (ent b k)) (by bdd [Fn0.fst, Fn0.ent]) (WeakBase.len b)
  refine inj_le (r := r) (fun i hi => by rw [r1 i hi]; exact h.1 i hi) fun i hi j hj e => ?_
  rw [r1 i hi, r1 j hj] at e
  rcases lt_trichotomy i j with q | q | q
  exacts [absurd e (h.2 j hj i q), q, absurd e.symm (h.2 i hi j q)]
theorem Ext.bx {M b c w b' : 𝔐.N} (h : Ext b c w b') (hb : Bx M b) (hc : c < M) (f : Free b c) : Bx M b' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun k hk => ?_, fun k hk i hi => ?_⟩ <;> rcases (lt_succ _ _).mp (h1 ▸ hk) with q | rfl
  · rw [h2 k q]; exact hb.1 k q
  · rw [h3, fst_pair]; exact hc
  · rw [h2 k q, h2 i (hi.trans q)]; exact hb.2 k q i hi
  · rw [h3, fst_pair, h2 i hi]; exact f i hi
theorem Ext.inb {b c w b' x : 𝔐.N} (h : Ext b c w b') (hb : Inb b x) (e : ent x c = w) : Inb b' x := by
  obtain ⟨h1, h2, h3⟩ := h
  intro k hk
  rcases (lt_succ _ _).mp (h1 ▸ hk) with q | rfl
  · rw [h2 k q]; exact hb k q
  · rw [h3, fst_pair, snd_pair]; exact e

/-- A list of boxes, those with fewer fixed values first. -/
def St (M l : 𝔐.N) : Prop := (∀ i, i < len l → Bx M (ent l i)) ∧ ∀ i, i < len l → ∀ j, j < i → len (ent l j) ≤ len (ent l i)
/-- Each box of l is in l′, or it contains x and the boxes with one more value, smaller than that of x, are in l′. -/
def Cov (M l x l' : 𝔐.N) : Prop := ∀ i, i < len l → (∃ i', i' < len l' ∧ ent l' i' = ent l i) ∨
  (Inb (ent l i) x ∧ ∀ c, c < M → Free (ent l i) c → ∀ w, w < ent x c → ∃ i', i' < len l' ∧ Ext (ent l i) c w (ent l' i'))
/-- The measure descends. -/
def Des (l l' : 𝔐.N) : Prop := ∃ q, q < len l ∧ (q ≤ len l' ∧ (∀ i, i < q → len (ent l' i) = len (ent l i)) ∧ (q = len l' ∨ (q < len l' ∧ len (ent l q) < len (ent l' q))))

/-- **One step.** -/
theorem step_ex {M l x p : 𝔐.N} (hl : St M l) (hp : p < len l) (hx : Inb (ent l p) x) : ∃ l', St M l' ∧ Cov M l x l' ∧ Des l l' := by
  obtain ⟨good, srt⟩ := hl
  obtain ⟨b, hb⟩ : ∃ b, b = ent l p := ⟨_, rfl⟩
  have gb : Bx M b := hb ▸ good p hp
  have srt' {i j : 𝔐.N} (hi : i < len l) (h : j ≤ i) : len (ent l j) ≤ len (ent l i) := by
    rcases h.eq_or_lt with rfl | h
    exacts [le_rfl, srt i hi j h]
  -- the first place after the boxes with as many fixed values as b
  obtain ⟨q1, h1, m1⟩ := sig_least (P := fun q => q = len l ∨ (q < len l ∧ len b < len (ent l q))) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (.inl rfl)
  have ql : q1 ≤ len l := h1.elim le_of_eq fun h => h.1.le
  have pq : p < q1 := by
    by_contra c
    have c := not_lt.mp c
    rcases h1 with h | ⟨-, h⟩
    · exact absurd (c.trans_lt hp) (h ▸ RCA0.irrefl _)
    · exact absurd (h.trans_le (srt' hp c)) (hb ▸ RCA0.irrefl _)
  obtain ⟨q, rfl⟩ := (zero_or_succ q1).resolve_left fun h => not_lt_zero p (h ▸ pq)
  have pq := (lt_succ_le _ _).mp pq
  have lo {i : 𝔐.N} (hi : i ≤ q) : len (ent l i) ≤ len b := by
    have hi := (lt_succ_le _ _).mpr hi
    by_contra c
    exact m1 i hi (.inr ⟨hi.trans_le ql, not_le.mp c⟩)
  have q0 : q < len l := (succ_le _ _).mp ql
  have eq0 {i : 𝔐.N} (h : p ≤ i) (hi : i ≤ q) : len (ent l i) = len b := le_antisymm (lo hi) (by rw [hb]; exact srt' (hi.trans_lt q0) h)
  obtain ⟨r, hr⟩ := le_iff_exists_add.mp ql
  have up {j : 𝔐.N} (hj : j < r) : q + 1 + j < len l := by rw [hr]; exact add_lt_add_right hj _
  have hi1 {j : 𝔐.N} (hj : j < r) : len b < len (ent l (q + 1 + j)) := by
    rcases h1 with h | ⟨-, h⟩
    · have := up hj; rw [← h] at this; exact absurd (le_self_add.trans_lt this) (RCA0.irrefl _)
    · exact h.trans_le (srt' (up hj) le_self_add)
  -- the new boxes
  obtain ⟨W, hW⟩ := cert_ex (b + pair M x + 1) (len b + 1)
  let P (z : 𝔐.N) : Prop := IsSeq z ∧ ∃ c, c < M ∧ (Free b c ∧ ∃ w, w < ent x c ∧ Ext b c w z)
  obtain ⟨N, -, hN⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) (P := P) (by simp only [P, Free, Ext]; bdd [Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst]) (fun _ _ => Set.mem_univ _) W
  have Ne {j : 𝔐.N} (hj : j < len N) : P (ent N j) := ((hN _).mp ⟨j, hj, rfl⟩).2
  have Nl {j : 𝔐.N} (hj : j < len N) : len (ent N j) = len b + 1 := by obtain ⟨-, c, -, -, w, -, h, -⟩ := Ne hj; exact h
  have idx {i : 𝔐.N} (hi : i < q + (len N + r)) : i < p ∨ (p ≤ i ∧ i < q) ∨ (∃ j, j < len N ∧ i = q + j) ∨ ∃ j, j < r ∧ i = q + (len N + j) := by
    rcases lt_or_ge i p with h | h
    · exact .inl h
    rcases lt_or_ge i q with h' | h'
    · exact .inr (.inl ⟨h, h'⟩)
    obtain ⟨j, rfl⟩ := le_iff_exists_add.mp h'
    have hi := (add_lt_add_iff_left q).mp hi
    rcases lt_or_ge j (len N) with k | k
    · exact .inr (.inr (.inl ⟨j, k, rfl⟩))
    obtain ⟨j', rfl⟩ := le_iff_exists_add.mp k
    exact .inr (.inr (.inr ⟨j', (add_lt_add_iff_left _).mp hi, rfl⟩))
  have no {j : 𝔐.N} : ¬ q + j < q := not_lt.mpr le_self_add
  obtain ⟨l', -, l1, l2⟩ := exists_seq (R := fun i z => (i < p ∧ z = ent l i) ∨ ((p ≤ i ∧ i < q) ∧ z = ent l (i + 1)) ∨ (∃ j, j < len N ∧ (i = q + j ∧ z = ent N j)) ∨ ∃ j, j < r ∧ (i = q + (len N + j) ∧ z = ent l (q + 1 + j)))
    (by bdd [Fn0.len, Fn0.ent]) (q + (len N + r)) fun i hi => by
      rcases idx hi with h | h | ⟨j, h, e⟩ | ⟨j, h, e⟩
      exacts [⟨_, .inl ⟨h, rfl⟩⟩, ⟨_, .inr (.inl ⟨h, rfl⟩)⟩, ⟨_, .inr (.inr (.inl ⟨j, h, e, rfl⟩))⟩, ⟨_, .inr (.inr (.inr ⟨j, h, e, rfl⟩))⟩]
  have qT : q ≤ q + (len N + r) := le_self_add
  have a1 {i : 𝔐.N} (h : i < p) : ent l' i = ent l i := by
    rcases l2 i ((h.trans_le pq).trans_le qT) with ⟨-, e⟩ | ⟨k, -⟩ | ⟨j, -, e, -⟩ | ⟨j, -, e, -⟩
    · exact e
    · exact absurd h (not_lt.mpr k.1)
    · exact absurd (e ▸ h.trans_le pq) no
    · exact absurd (e ▸ h.trans_le pq) no
  have a2 {i : 𝔐.N} (h : p ≤ i) (h' : i < q) : ent l' i = ent l (i + 1) := by
    rcases l2 i (h'.trans_le qT) with ⟨k, -⟩ | ⟨-, e⟩ | ⟨j, -, e, -⟩ | ⟨j, -, e, -⟩
    · exact absurd k (not_lt.mpr h)
    · exact e
    · exact absurd (e ▸ h') no
    · exact absurd (e ▸ h') no
  have a3 {j : 𝔐.N} (h : j < len N) : ent l' (q + j) = ent N j := by
    rcases l2 (q + j) (add_lt_add_right (h.trans_le le_self_add) q) with ⟨k, -⟩ | ⟨k, -⟩ | ⟨j', -, e, e'⟩ | ⟨j', -, e, -⟩
    · exact absurd (k.trans_le pq) no
    · exact absurd k.2 no
    · rw [e', add_left_cancel e]
    · exact absurd h (not_lt.mpr (add_left_cancel e ▸ le_self_add))
  have a4 {j : 𝔐.N} (h : j < r) : ent l' (q + (len N + j)) = ent l (q + 1 + j) := by
    rcases l2 (q + (len N + j)) (add_lt_add_right (add_lt_add_right h _) q) with ⟨k, -⟩ | ⟨k, -⟩ | ⟨j', k, e, -⟩ | ⟨j', -, e, e'⟩
    · exact absurd (k.trans_le pq) no
    · exact absurd k.2 no
    · exact absurd k (not_lt.mpr (add_left_cancel e ▸ le_self_add))
    · rw [e', add_left_cancel (add_left_cancel e)]
  have pre {i : 𝔐.N} (h : i < q) : len (ent l' i) = len (ent l i) := by
    rcases lt_or_ge i p with k | k
    · rw [a1 k]
    · rw [a2 k h, eq0 k h.le, eq0 (k.trans (lt_succ_self i).le) ((succ_le _ _).mpr h)]
  have hi {i : 𝔐.N} (h : q ≤ i) (h' : i < q + (len N + r)) : len b < len (ent l' i) := by
    rcases idx h' with k | k | ⟨j, k, rfl⟩ | ⟨j, k, rfl⟩
    · exact absurd (k.trans_le pq) (not_lt.mpr h)
    · exact absurd k.2 (not_lt.mpr h)
    · rw [a3 k, Nl k]; exact lt_succ_self _
    · rw [a4 k]; exact hi1 k
  refine ⟨l', ⟨fun i h => ?_, fun i h j ji => ?_⟩, fun i h => ?_, q, q0, l1 ▸ qT, fun i h => pre h, ?_⟩
  · rcases idx (l1 ▸ h) with k | ⟨k, k'⟩ | ⟨j, k, rfl⟩ | ⟨j, k, rfl⟩
    · rw [a1 k]; exact good i (k.trans hp)
    · rw [a2 k k']; exact good _ (((succ_le _ _).mpr k').trans_lt q0)
    · rw [a3 k]; obtain ⟨-, c, hc, f, w, -, e⟩ := Ne k; exact e.bx gb hc f
    · rw [a4 k]; exact good _ (up k)
  · rw [l1] at h
    rcases lt_or_ge i q with k | k
    · rw [pre k, pre (ji.trans k)]; exact srt i (k.trans q0) j ji
    rcases lt_or_ge j q with k' | k'
    · rw [pre k']; exact (lo k'.le).trans (hi k h).le
    rcases idx h with c | c | ⟨a, c, rfl⟩ | ⟨a, c, rfl⟩
    · exact absurd (c.trans_le pq) (not_lt.mpr k)
    · exact absurd c.2 (not_lt.mpr k)
    · rw [a3 c, Nl c]
      obtain ⟨j, rfl⟩ := le_iff_exists_add.mp k'
      have c' := ((add_lt_add_iff_left q).mp ji).trans c
      rw [a3 c', Nl c']
    · rcases idx (ji.trans h) with d | d | ⟨a', d, rfl⟩ | ⟨a', d, rfl⟩
      · exact absurd (d.trans_le pq) (not_lt.mpr k')
      · exact absurd d.2 (not_lt.mpr k')
      · rw [a3 d, Nl d, a4 c]; exact (succ_le _ _).mpr (hi1 c)
      · rw [a4 c, a4 d]; exact srt _ (up c) _ (add_lt_add_right ((add_lt_add_iff_left _).mp ((add_lt_add_iff_left _).mp ji)) _)
  · rcases lt_trichotomy i p with k | rfl | k
    · exact .inl ⟨i, l1 ▸ (k.trans_le pq).trans_le qT, a1 k⟩
    · rw [← hb] at hx ⊢
      refine .inr ⟨hx, fun c hc f w hw => ?_⟩
      obtain ⟨z0, z1, z2, z3⟩ := snoc b (len b) (pair c w)
      obtain ⟨z, y1, y2, y3⟩ := seq_code z0
      have E : Ext b c w z := ⟨y2.trans z1, fun k hk => (y3 k (z1 ▸ hk.trans (lt_succ_self _))).trans (z3 k hk), (y3 _ (z1 ▸ lt_succ_self _)).trans z2⟩
      have zW : z < W := hW.bd y1 E.1.le fun k hk => by
        rcases (lt_succ _ _).mp (E.1 ▸ hk) with q | rfl
        · rw [E.2.1 k q]; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans le_self_add)
        · rw [E.2.2]; exact (lt_succ_le _ _).mpr ((pair_mono hc.le (hw.le.trans (ent_le _ _))).trans le_add_self)
      obtain ⟨j, hj, e⟩ := (hN z).mpr ⟨zW, y1, c, hc, f, w, hw, E⟩
      exact ⟨q + j, l1 ▸ add_lt_add_right (hj.trans_le le_self_add) q, by rw [a3 hj, e]; exact E⟩
    · refine .inl ?_
      rcases lt_or_ge q i with k' | k'
      · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp ((succ_le _ _).mpr k')
        have hj : j < r := (add_lt_add_iff_left (q + 1)).mp (hr ▸ h)
        exact ⟨q + (len N + j), l1 ▸ add_lt_add_right (add_lt_add_right hj _) q, a4 hj⟩
      · obtain ⟨i, rfl⟩ := (zero_or_succ i).resolve_left fun h => not_lt_zero p (h ▸ k)
        have k' := (succ_le _ _).mp k'
        exact ⟨i, l1 ▸ k'.trans_le qT, a2 ((lt_succ_le _ _).mp k) k'⟩
  · rw [l1]
    rcases qT.eq_or_lt with h | h
    · exact .inl h
    · exact .inr ⟨h, (lo le_rfl).trans_lt (hi le_rfl h)⟩

/-- **WO(ω^ω) gives good pairs for M-tuples of numbers**, for each M of the model. -/
theorem dickson (W : WOo 𝔐) (M : 𝔐.N) {v : 𝔐.N → 𝔐.N} (hv : Fn fun w : Fin 1 → 𝔐.N => v (w 0)) : ∃ i j, i < j ∧ ∀ c, c < M → ent (v i) c ≤ ent (v j) c := by
  by_contra bad
  have bad (i j : 𝔐.N) (h : i < j) : ∃ c, c < M ∧ ent (v j) c < ent (v i) c := by
    by_contra k; exact bad ⟨i, j, h, fun c hc => not_lt.mp fun q => k ⟨c, hc, q⟩⟩
  have hSt : Sig0 𝔐 fun w : Fin 1 → 𝔐.N => St M (w 0) := by simp only [St, Bx]; bdd [Fn0.len, Fn0.ent, Fn0.fst]
  obtain ⟨a, -, a1, a2⟩ := one_term (0 : 𝔐.N)
  have z0 : len (0 : 𝔐.N) = 0 := len_zero
  have sta : St M a := by
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩ <;> obtain rfl := lt_one (a1 ▸ hi)
    · rw [a2]; exact ⟨fun k hk => absurd (z0 ▸ hk) (not_lt_zero k), fun k hk => absurd (z0 ▸ hk) (not_lt_zero k)⟩
    · exact absurd hj (not_lt_zero j)
  obtain ⟨g, hg, g0, gs⟩ := rec_fn (R := fun n l l' => (∃ p, p < len l ∧ Inb (ent l p) (v n)) → Cov M l (v n) l' ∧ Des l l') (by simp only [Cov, Des, Inb, Ext, Free]; rdd [hv.app1]) hSt sta fun n l hl => by
    by_cases h : ∃ p, p < len l ∧ Inb (ent l p) (v n)
    · obtain ⟨p, hp, hx⟩ := id h
      obtain ⟨l', h1, h2⟩ := step_ex hl hp hx
      exact ⟨l', h1, fun _ => h2⟩
    · exact ⟨l, hl, fun k => absurd k h⟩
  have inv : ∀ n, ∀ k, n ≤ k → ∃ p, p < len (g n) ∧ Inb (ent (g n) p) (v k) := by
    refine pi_induction (Pi1.mk (R := fun w k => w 0 ≤ k → ∃ p, p < len (g (w 0)) ∧ Inb (ent (g (w 0)) p) (v k)) (by simp only [Inb]; rdd [hv.app1, hg.app1])) (fun k _ => ?_) fun n ih k hk => ?_
    · rw [g0]; exact ⟨0, a1.symm ▸ zero_lt_one', by rw [a2]; exact fun k hk => absurd (z0 ▸ hk) (not_lt_zero k)⟩
    · have nk := (succ_le _ _).mp hk
      obtain ⟨cv, -⟩ := (gs n).2 (ih n le_rfl)
      obtain ⟨p, hp, hx⟩ := ih k nk.le
      rcases cv p hp with ⟨i', h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i', h1, by rw [h2]; exact hx⟩
      · obtain ⟨c, hc, q⟩ := bad n k nk
        obtain ⟨i', h3, h4⟩ := h2 c hc (fun j hj e => by have a := h1 j hj; have b := hx j hj; rw [e] at a b; rw [a, b] at q; exact RCA0.irrefl _ q) _ q
        exact ⟨i', h3, h4.inb hx rfl⟩
  -- the measures
  have hf (n : 𝔐.N) : Fn fun w : Fin 1 → 𝔐.N => sb M (len (ent (g n) (w 0))) := by rdd [fn_sb.app2]
  let A (n : 𝔐.N) : 𝔐.N := mkS (len (g n)) fun i => sb M (len (ent (g n) i))
  have hA : Fn fun w : Fin 1 → 𝔐.N => A (w 0) := Fn.mkS (B := fun w : Fin 1 → 𝔐.N => len (g (w 0))) (g := fun w i => sb M (len (ent (g (w 0)) i))) (by rdd [hg.app1]) (by rdd [fn_sb.app2, hg.app1])
  have As (n : 𝔐.N) := mkS_spec (g := fun i => sb M (len (ent (g n) i))) (hf n) (len (g n))
  have sbl {n i : 𝔐.N} (hi : i < len (g n)) : len (ent (g n) i) + sb M (len (ent (g n) i)) = M := sb_add ((gs n).1.1 i hi).len
  refine wo_no W hA (fun n => ⟨(As n).1, fun _ _ => Set.mem_univ _, fun i hi j hj k => ?_⟩) fun n => lexL.mpr ?_
  · have hi := (As n).2.1 ▸ hi
    have k := nlt.mp k
    rw [(As n).2.2 i hi, (As n).2.2 j (hj.trans hi)] at k
    have := add_lt_add_of_le_of_lt ((gs n).1.2 i hi j hj) k
    rw [sbl hi, sbl (hj.trans hi)] at this; exact RCA0.irrefl _ this
  · obtain ⟨-, q, q1, q2, q3, q4⟩ := (gs n).2 (inv n n le_rfl)
    have e : len (A n) = len (g n) := (As n).2.1
    have e' : len (A (n + 1)) = len (g (n + 1)) := (As (n + 1)).2.1
    refine ⟨q, e ▸ q1, e' ▸ q2, fun i hi => ?_, ?_⟩
    · exact ((As (n + 1)).2.2 i (hi.trans_le q2)).trans ((congrArg (sb M) (q3 i hi)).trans ((As n).2.2 i (hi.trans q1)).symm)
    · rw [e']
      refine q4.imp id fun ⟨h, k⟩ => ⟨h, nlt.mpr ?_⟩
      have x1 : ent (A (n + 1)) q = _ := (As (n + 1)).2.2 q h
      have x2 : ent (A n) q = _ := (As n).2.2 q q1
      rw [x1, x2]
      by_contra c
      have := add_lt_add_of_lt_of_le k (not_lt.mp c)
      rw [sbl h, sbl q1] at this; exact RCA0.irrefl _ this

/-! ### Names below ω^N as tuples of numbers -/

/-- u is the number of entries of the nonincreasing sequence z that are at least e. -/
def Cnt (z e u : 𝔐.N) : Prop := u ≤ len z ∧ (u = len z ∨ ent z u < e) ∧ ∀ j, j < u → e ≤ ent z j
theorem cnt_ex : ∃ U : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => U (v 0) (v 1)) ∧ ∀ z e, Cnt z e (U z e) := by
  have ex (z e : 𝔐.N) : ∃ u, Cnt z e u := by
    obtain ⟨u, h1, h2⟩ := sig_least (P := fun u => u = len z ∨ ent z u < e) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (.inl rfl)
    have ul : u ≤ len z := by
      by_contra c; exact h2 _ (not_le.mp c) (.inl rfl)
    exact ⟨u, ul, h1, fun j hj => not_lt.mp fun q => h2 j hj (.inr q)⟩
  have uq {z e u u' : 𝔐.N} (h : Cnt z e u) (h' : Cnt z e u') : ¬ u < u' := fun q => by
    rcases h.2.1 with k | k
    · exact absurd (q.trans_le h'.1) (k ▸ RCA0.irrefl _)
    · exact absurd k (not_lt.mpr (h'.2.2 u q))
  choose U hU using ex
  refine ⟨U, ⟨(show Sig0 𝔐 fun w : Fin 3 → 𝔐.N => Cnt (w 1) (w 2) (w 0) by simp only [Cnt]; bdd [Fn0.len, Fn0.ent]).of_iff fun w => ?_⟩, hU⟩
  change w 0 = U (w 1) (w 2) ↔ _
  exact Iff.symm ⟨fun h => le_antisymm (not_lt.mp (uq (hU _ _) h)) (not_lt.mp (uq h (hU _ _))), fun h => by rw [h]; exact hU _ _⟩
noncomputable def cnt (z e : 𝔐.N) : 𝔐.N := cnt_ex.choose z e
theorem fn_cnt : Fn fun v : Fin 2 → 𝔐.N => cnt (v 0) (v 1) := cnt_ex.choose_spec.1
theorem cnt_spec (z e : 𝔐.N) : Cnt z e (cnt z e) := cnt_ex.choose_spec.2 z e

theorem cnt_lt {z k : 𝔐.N} (hz : z ∈ Pw Set.univ (NLt 𝔐)) (hk : k < len z) : k < cnt z (ent z k) := by
  by_contra c
  have c := not_lt.mp c
  rcases (cnt_spec z (ent z k)).2.1 with h | h
  · exact absurd (c.trans_lt hk) (h ▸ RCA0.irrefl _)
  · rcases c.eq_or_lt with e | c
    · rw [e] at h; exact RCA0.irrefl _ h
    · exact hz.2.2 k hk _ c (nlt.mpr h)

/-- **More entries above each bound, larger name.** -/
theorem cnt_le {z z' N : 𝔐.N} (hz : z ∈ Pw Set.univ (NLt 𝔐)) (b : ∀ i, i < len z → ent z i < N) (h : ∀ c, c < N → cnt z c ≤ cnt z' c) : ¬ LexS (NLt 𝔐) z' z := by
  rintro ⟨k, k1, k2, k3, k4⟩
  have a := (cnt_lt hz k1).trans_le (h _ (b k k1))
  have c := (cnt_spec z' (ent z k)).2.2 k a
  rcases k4 with e | ⟨-, e⟩
  · exact absurd (a.trans_le (cnt_spec z' (ent z k)).1) (e ▸ RCA0.irrefl _)
  · exact absurd (nlt.mp e) (not_lt.mpr c)

theorem nl_tr {D L : Set 𝔐.N} (l : Lin D L) {a b c : 𝔐.N} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (h : ¬ Less L c b) (k : ¬ Less L b a) : ¬ Less L c a := fun q => by
  rcases l.tot a b ha hb with e | rfl | e
  exacts [h (l.tr _ _ _ hc ha hb q e), h q, k e]

/-- **WO(ω^ω) gives good pairs for k names below ω^ω and N numbers**, k standard, N any number of the model. -/
theorem prod (W : WOo 𝔐) : ∀ (k : ℕ) (N : 𝔐.N) {κ v : 𝔐.N → 𝔐.N}, Fn (fun w : Fin 1 → 𝔐.N => κ (w 0)) → Fn (fun w : Fin 1 → 𝔐.N => v (w 0)) → (∀ n c, c < (k : 𝔐.N) → ent (κ n) c ∈ Pw Set.univ (NLt 𝔐)) →
    ∃ i j, i < j ∧ (∀ c, c < (k : 𝔐.N) → ¬ LexS (NLt 𝔐) (ent (κ j) c) (ent (κ i) c)) ∧ ∀ c, c < N → ent (v i) c ≤ ent (v j) c
  | 0, N, κ, v, _, hv, _ => by
    obtain ⟨i, j, h, k⟩ := dickson W N hv
    exact ⟨i, j, h, fun c hc => absurd ((Nat.cast_zero (R := 𝔐.N)) ▸ hc) (not_lt_zero c), k⟩
  | k + 1, N, κ, v, hκ, hv, hd => by
    have kk : ((k + 1 : ℕ) : 𝔐.N) = (k : 𝔐.N) + 1 := Nat.cast_succ k
    simp only [kk] at hd ⊢
    have hd' (n c : 𝔐.N) (hc : c < (k : 𝔐.N)) := hd n c (hc.trans (lt_succ_self _))
    let z (n : 𝔐.N) : 𝔐.N := ent (κ n) k
    have hz : Fn fun w : Fin 1 → 𝔐.N => z (w 0) := by simp only [z]; rdd [hκ.app1]
    have zd (n : 𝔐.N) : z n ∈ Pw Set.univ (NLt 𝔐) := hd n _ (lt_succ_self _)
    have hL := (nlt_lin (𝔐 := 𝔐)).graph
    have hl : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => LexS (NLt 𝔐) (w 0) (w 1) := Fn0.lexS hL (.var 0) (.var 1)
    have fin {i j : 𝔐.N} (a : ∀ c, c < (k : 𝔐.N) → ¬ LexS (NLt 𝔐) (ent (κ j) c) (ent (κ i) c)) (b : ¬ LexS (NLt 𝔐) (z j) (z i)) : ∀ c, c < (k : 𝔐.N) + 1 → ¬ LexS (NLt 𝔐) (ent (κ j) c) (ent (κ i) c) := fun c hc => by
      rcases (lt_succ _ _).mp hc with q | rfl
      exacts [a c q, b]
    by_cases A : ∃ n, ∀ b, ∃ j, b < j ∧ LexS (NLt 𝔐) (z j) (z n)
    · -- infinitely many names below one name
      obtain ⟨n, A⟩ := A
      obtain ⟨j0, -, h0⟩ := A 0
      obtain ⟨f, hf, -, fs⟩ := rec_fn (R := fun _ y y' => y < y') (by rdd) (P := fun y => LexS (NLt 𝔐) (z y) (z n)) (by rdd [hl.ap2, hz.app1]) h0 fun _ y _ => by obtain ⟨j, a, b⟩ := A y; exact ⟨j, b, a⟩
      have fm := mono hf fun n => (fs n).2
      have bd (x i : 𝔐.N) (hi : i < len (z (f x))) : ent (z (f x)) i < ent (z n) 0 + 1 := by
        obtain ⟨m, m1, m2, m3, m4⟩ := (fs x).1
        have i0 : ent (z (f x)) i ≤ ent (z (f x)) 0 := by
          rcases zero_or_succ i with rfl | ⟨i, rfl⟩
          · exact le_rfl
          · exact not_lt.mp fun q => (zd (f x)).2.2 _ hi 0 (pos_iff_ne_zero.mpr (succ_ne_zero _)) (nlt.mpr q)
        refine (lt_succ_le _ _).mpr (i0.trans ?_)
        rcases zero_or_succ m with rfl | ⟨m, rfl⟩
        · rcases m4 with e | ⟨-, e⟩
          · exact absurd hi (e ▸ not_lt_zero i)
          · exact (nlt.mp e).le
        · exact (m3 0 (pos_iff_ne_zero.mpr (succ_ne_zero _))).le
      generalize ent (z n) 0 + 1 = N' at bd
      classical
      let h (x c : 𝔐.N) : 𝔐.N := if c < N' then cnt (z (f x)) c else ent (v (f x)) (sb c N')
      have hh : Fn fun w : Fin 2 → 𝔐.N => h (w 1) (w 0) := by simp only [h]; rdd [fn_cnt.app2, fn_sb.app2, hz.app1, hv.app1, hf.app1]
      let V (x : 𝔐.N) : 𝔐.N := mkS (N' + N) (h x)
      have hV : Fn fun w : Fin 1 → 𝔐.N => V (w 0) := Fn.mkS (B := fun _ : Fin 1 → 𝔐.N => N' + N) (g := fun w c => h (w 0) c) (.const _) hh
      have Vs (x c : 𝔐.N) (hc : c < N' + N) : ent (V x) c = h x c := (mkS_spec (g := h x) (hh.app2 (F := fun c x => h x c) (.var 0) (.const x)) (N' + N)).2.2 c hc
      obtain ⟨i, j, ij, a, b⟩ := prod W k (N' + N) (κ := fun x => κ (f x)) (v := V) (hκ.app1 hf) hV fun x c hc => hd' _ c hc
      refine ⟨f i, f j, fm j i ij, fin a (cnt_le (zd _) (bd i) fun c hc => ?_), fun c hc => ?_⟩
      · have := b c (hc.trans_le le_self_add)
        rw [Vs _ _ (hc.trans_le le_self_add), Vs _ _ (hc.trans_le le_self_add)] at this
        simpa only [h, if_pos hc] using this
      · have q : N' + c < N' + N := add_lt_add_right hc N'
        have := b _ q
        rw [Vs _ _ q, Vs _ _ q] at this
        simpa only [h, if_neg (not_lt.mpr (le_self_add : N' ≤ N' + c)), sb_left] using this
    · -- each name is below almost all later ones
      have A (n : 𝔐.N) : ∃ b, ∀ j, b < j → ¬ LexS (NLt 𝔐) (z j) (z n) := by
        by_contra c; exact A ⟨n, fun b => by by_contra d; exact c ⟨b, fun j hj q => d ⟨j, hj, q⟩⟩⟩
      obtain ⟨f, hf, -, fs⟩ := rec_fn (R := fun _ y y' => y < y' ∧ ¬ LexS (NLt 𝔐) (z y') (z y)) (by rdd [hl.ap2, hz.app1]) (P := fun y => y = y) (by rdd) (a := 0) rfl fun _ y _ => by
        obtain ⟨b, hb⟩ := A y
        exact ⟨b + y + 1, rfl, (lt_succ_le _ _).mpr le_add_self, hb _ ((lt_succ_le _ _).mpr le_self_add)⟩
      have fm := mono hf fun n => (fs n).2.1
      have L := pw_lin (nlt_lin (𝔐 := 𝔐))
      have zm : ∀ j i, i < j → ¬ LexS (NLt 𝔐) (z (f j)) (z (f i)) := by
        refine indF (P := fun j => ∀ i, i < j → ¬ LexS (NLt 𝔐) (z (f j)) (z (f i))) (by rdd [hl.ap2, hz.app1, hf.app1]) (fun i hi => absurd hi (not_lt_zero i)) fun j ih i hi => ?_
        rcases (lt_succ _ _).mp hi with q | rfl
        · exact lexL.not.mp (nl_tr L (zd _) (zd _) (zd _) (lexL.not.mpr (fs j).2.2) (lexL.not.mpr (ih i q)))
        · exact (fs i).2.2
      obtain ⟨i, j, ij, a, b⟩ := prod W k N (κ := fun x => κ (f x)) (v := fun x => v (f x)) (hκ.app1 hf) (hv.app1 hf) fun x c hc => hd' _ c hc
      exact ⟨f i, f j, fm j i ij, fin a (zm j i ij), b⟩

end LogicUnity.CrossRepo.WeakBase.Res

import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosPat

/-!
# Conditions for the patterns of closed sets

A finite structure with n places, in order, and the relations of the finite language, `Fs n`. `Axs R z o` is a finite list of conditions on such a structure; z is the
first place and o the second. They speak about places only.

* `Fs.N`: (a,b) is the last cut of c. `Fs.P`: (x,m) is the last factoring of y. Both are defined in the structure.
* `Axs`: 0 and 1; each point is built from its parts; the order is computed from the parts; sums, products, marks and "consecutive" are right.
* `axs_of_closed`: **the points of a finite closed set satisfy the conditions.**

The first part has the laws of points that are behind the conditions: `last_glue`, `add_absorb`, `last_lt`, `last_lt_same`, and `fac_glue`, `mul_absorb`, `mul_head`, `fac_lt`,
`fac_lt_same`, `fac_closed`.
-/

namespace LogicUnity.CrossRepo.MainMeasClax
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasClos

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Laws of points -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem ind_name {p : (plus r h).Iter I} (i : Ind r h p) : ∃ t : Nm I, nf t = t ∧ p = pt r h [t] := by
  obtain ⟨t, rfl⟩ := (ind_iff r h p).mp i
  exact ⟨nf t, nf_idem t, (pt_eq_iff r h _ _).mpr (by change put nlt (nf t) [] = put nlt (nf (nf t)) []; rw [nf_idem])⟩

theorem nlt_pt {a b : Nm I} (ha : nf a = a) (hb : nf b = b) : nlt a b = true ↔ pt r h [a] < pt r h [b] := by
  rw [← cmp_iff r h, MainMeasSum.cmp, nrm_one ha, nrm_one hb]
  by_cases l : nlt a b = true
  · simp [ltG, MainMeasSum.step, l]
  · by_cases l' : nlt b a = true <;> simp [ltG, MainMeasSum.step, l, l']

theorem add_assoc' (a b c : (plus r h).Iter I) : iadd r h (iadd r h a b) c = iadd r h a (iadd r h b c) := by
  obtain ⟨A, rfl⟩ := all_named r h a
  obtain ⟨B, rfl⟩ := all_named r h b
  obtain ⟨C, rfl⟩ := all_named r h c
  simp only [iadd_pt, List.append_assoc]

theorem add_zero' (a : (plus r h).Iter I) : iadd r h a (o0 r h) = a := by
  obtain ⟨A, rfl⟩ := all_named r h a
  rw [iadd_pt, List.append_nil]

theorem zero_add' (a : (plus r h).Iter I) : iadd r h (o0 r h) a = a := by
  obtain ⟨A, rfl⟩ := all_named r h a
  rw [iadd_pt, List.nil_append]

theorem last_zero {f : (plus r h).Iter I} (hf : Ind r h f) : Last r h f (o0 r h) f := ⟨hf, zero_add' r h f, fun a _ => zero_le r h a⟩

/-- **A summand that is not larger than the last one is added at the end.** -/
theorem last_glue (z : (plus r h).Iter I) {e f : (plus r h).Iter I} (he : Ind r h e) (hf : Ind r h f) (l : f ≤ e) :
    Last r h (iadd r h (iadd r h z e) f) (iadd r h z e) f := by
  obtain ⟨Z, nZ, rfl⟩ := normal_name r h z
  obtain ⟨t, nt, rfl⟩ := ind_name r h he
  obtain ⟨s, ns, rfl⟩ := ind_name r h hf
  obtain ⟨Z0, Z1, -, e⟩ := nrm_snoc nt Z nZ
  have n0 : nrm (Z0 ++ [t]) = Z0 ++ [t] := by rw [← e]; exact nrm_idem _
  have e1 : iadd r h (pt r h Z) (pt r h [t]) = pt r h (Z0 ++ [t]) := by rw [iadd_pt, pt_eq_iff, n0]; exact e
  rw [e1, iadd_pt]
  refine last_pt r h ((nrm_iff _).mpr ⟨fun u hu => ?_, ?_⟩)
  · rcases List.mem_append.mp hu with hu | hu
    · exact nf_mem n0 hu
    · rw [List.mem_singleton.mp hu]; exact ns
  · have ts : nlt t s = false := by rw [← Bool.not_eq_true, nlt_pt r h nt ns]; exact not_lt.mpr l
    refine List.pairwise_append.mpr ⟨((nrm_iff _).mp n0).2, List.pairwise_singleton _ _, fun u hu s' hs' => ?_⟩
    obtain rfl := List.mem_singleton.mp hs'
    rcases List.mem_append.mp hu with hu | hu
    · have nu := nf_mem n0 (List.mem_append_left _ hu)
      have ut := (List.pairwise_append.mp ((nrm_iff _).mp n0).2).2.2 u hu t (List.mem_singleton_self t)
      rw [← Bool.not_eq_true, nlt_pt r h nu nt, not_lt] at ut
      rw [← Bool.not_eq_true, nlt_pt r h nu ns, not_lt]
      exact l.trans ut
    · rw [List.mem_singleton.mp hu]; exact ts

/-- **A summand that is smaller than the next one disappears.** -/
theorem add_absorb (z : (plus r h).Iter I) {e f : (plus r h).Iter I} (he : Ind r h e) (hf : Ind r h f) (l : e < f) :
    iadd r h (iadd r h z e) f = iadd r h z f := by
  obtain ⟨t, nt, rfl⟩ := ind_name r h he
  obtain ⟨s, ns, rfl⟩ := ind_name r h hf
  rw [add_assoc', iadd_pt]
  congr 1
  refine (pt_eq_iff r h _ _).mpr ?_
  change put nlt (nf t) (nrm [s]) = nrm [s]
  rw [nrm_one ns, nt]
  simp [put, (nlt_pt r h nt ns).mpr l]

theorem last_ne {p a b : (plus r h).Iter I} (H : Last r h p a b) : p ≠ o0 r h := fun e => by
  have := H.2.1 ▸ add_ge r h a b
  rw [e] at this
  exact absurd (H.1.1.trans_le this) (lt_irrefl _)

theorem last_uniq {p a b c d : (plus r h).Iter I} (H : Last r h p a b) (H' : Last r h p c d) : a = c ∧ b = d := by
  rcases split_last r h p with e | ⟨A, t, n, rfl⟩
  · exact absurd e (last_ne r h H)
  · obtain ⟨e1, e2⟩ := last_unique r h n H
    obtain ⟨e3, e4⟩ := last_unique r h n H'
    exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩

theorem last_ex {p : (plus r h).Iter I} (hp : p ≠ o0 r h) : ∃ a b, Last r h p a b := by
  rcases split_last r h p with e | ⟨A, t, n, rfl⟩
  exacts [absurd e hp, ⟨_, _, last_pt r h n⟩]

theorem last_left {p a b : (plus r h).Iter I} (H : Last r h p a b) : a < p := by rw [← H.2.1]; exact add_lt r h H.1.1.ne'

theorem last_right {p a b : (plus r h).Iter I} (H : Last r h p a b) : b ≤ p := by rw [← H.2.1]; exact add_ge r h a b

/-- The last summands do not increase. -/
theorem last_step {p a b a' e : (plus r h).Iter I} (H : Last r h p a b) (H' : Last r h a a' e) : b ≤ e := by
  by_contra l
  have := H.2.2 a' (by rw [← add_absorb r h a' H'.1 H.1 (not_le.mp l), H'.2.1, H.2.1])
  exact absurd (last_left r h H') (not_lt.mpr this)

/-- Between a and a + b, for b indecomposable, adding b gives the same. -/
theorem add_catch {a b c : (plus r h).Iter I} (hb : Ind r h b) (l : a ≤ c) (l' : c < iadd r h a b) : iadd r h c b = iadd r h a b := by
  obtain ⟨A, rfl⟩ := all_named r h a
  obtain ⟨C, rfl⟩ := all_named r h c
  obtain ⟨t, -, rfl⟩ := ind_name r h hb
  obtain ⟨s, g⟩ := fine_nonempty r h (supp (A ++ C ++ [t]))
  have o : ∀ x ∈ A ++ C ++ [t], Over (supp (A ++ C ++ [t])) x := fun x hx => over_supp _ hx
  simp only [List.mem_append] at o
  have oA : ∀ x ∈ A, Over (supp (A ++ C ++ [t])) x := fun x hx => o x (by tauto)
  have oC : ∀ x ∈ C, Over (supp (A ++ C ++ [t])) x := fun x hx => o x (by tauto)
  have oT : ∀ x ∈ [t], Over (supp (A ++ C ++ [t])) x := fun x hx => o x (by tauto)
  have oAT : ∀ x ∈ A ++ [t], Over (supp (A ++ C ++ [t])) x := fun x hx => (List.mem_append.mp hx).elim (oA x) (oT x)
  have oCT : ∀ x ∈ C ++ [t], Over (supp (A ++ C ++ [t])) x := fun x hx => (List.mem_append.mp hx).elim (oC x) (oT x)
  have l := not_lt.mpr l
  rw [lt_at r h g oC oA, not_lt] at l
  rw [iadd_pt, lt_at r h g oC oAT, ev_append] at l'
  have eT : ev s [t] = ω ^ ex s t := by rw [ev_sm h g oT]; exact add_zero _
  have key : ev s (C ++ [t]) = ev s (A ++ [t]) := by
    rw [ev_append, ev_append, eT]
    rw [eT] at l'
    obtain ⟨z, hz⟩ := exists_add_of_le l
    rw [hz] at l' ⊢
    rw [add_assoc, Ordinal.add_of_omega0_opow_le ((add_lt_add_iff_left _).mp l') le_rfl]
  rw [iadd_pt, iadd_pt]
  refine le_antisymm (not_lt.mp ?_) (not_lt.mp ?_)
  · rw [lt_at r h g oAT oCT, key]; exact lt_irrefl _
  · rw [lt_at r h g oCT oAT, key]; exact lt_irrefl _

/-- **The order of two sums with different beginnings.** -/
theorem last_lt {p a b q c d : (plus r h).Iter I} (H : Last r h p a b) (H' : Last r h q c d) (l : a < c) : p < q ↔ p ≤ c := by
  refine ⟨fun pq => ?_, fun pc => pc.trans_lt (last_left r h H')⟩
  by_contra cp
  have cp := not_le.mp cp
  have e : iadd r h c b = p := by rw [add_catch r h H.1 l.le (by rw [H.2.1]; exact cp), H.2.1]
  have c0 : c ≠ o0 r h := fun e0 => absurd l (by rw [e0]; exact not_lt.mpr (zero_le r h a))
  obtain ⟨c', e', K⟩ := last_ex r h c0
  have eb : e' < b := by
    by_contra be
    have G := last_glue r h c' K.1 H.1 (not_lt.mp be)
    rw [K.2.1, e] at G
    exact l.ne (last_uniq r h H G).1
  have := add_mono r h (le_refl c) ((last_step r h H' K).trans eb.le)
  rw [H'.2.1, e] at this
  exact absurd pq (not_lt.mpr this)

/-- **The order of two sums with the same beginning.** -/
theorem last_lt_same {p a b q d : (plus r h).Iter I} (H : Last r h p a b) (H' : Last r h q a d) : p < q ↔ b < d := by
  have go {p q b d : (plus r h).Iter I} (H : Last r h p a b) (H' : Last r h q a d) (l : b ≤ d) : p ≤ q := by
    have := add_mono r h (le_refl a) l
    rwa [H.2.1, H'.2.1] at this
  refine ⟨fun l => not_le.mp fun l' => absurd l (not_lt.mpr (go H' H l')), fun l => lt_of_le_of_ne (go H H' l.le) fun e => ?_⟩
  subst e
  exact l.ne (last_uniq r h H H').2

/-! Products. -/

theorem fac_mul {p x m : (plus r h).Iter I} (H : Fac r h p x m) : ∃ j, m = pow r h j ∧ imul r h j x = p := H.2.1

theorem fac_name {p x m : (plus r h).Iter I} (H : Fac r h p x m) : ∃ (o : Option I) (l : List ℕ) (j : ℕ), nf ((o, l ++ [j]) : Nm I) = (o, l ++ [j]) ∧
    p = pt r h [(o, l ++ [j])] ∧ x = pt r h [(o, l)] ∧ m = pow r h j := by
  rcases split_ind r h H.1 with ⟨o, rfl⟩ | ⟨o, l, j, n, rfl⟩
  · exact (fac_base r h H.2.1).elim
  · obtain ⟨rfl, rfl⟩ := fac_unique r h n H
    exact ⟨o, l, j, n, rfl, rfl, rfl⟩

theorem fac_uniq {p x m y k : (plus r h).Iter I} (H : Fac r h p x m) (H' : Fac r h p y k) : x = y ∧ m = k := by
  obtain ⟨o, l, j, n, rfl, rfl, rfl⟩ := fac_name r h H
  obtain ⟨rfl, rfl⟩ := fac_unique r h n H'
  exact ⟨rfl, rfl⟩

theorem fac_ind {p x m : (plus r h).Iter I} (H : Fac r h p x m) : Ind r h x := by
  obtain ⟨o, l, j, n, -, rfl, -⟩ := fac_name r h H
  exact ind_pt r h _

theorem fac_left {p x m : (plus r h).Iter I} (H : Fac r h p x m) : x < p := by
  obtain ⟨j, -, e⟩ := fac_mul r h H
  rw [← e]; exact lt_mul r h j (fac_ind r h H).1.ne'

theorem fac_right {p x m : (plus r h).Iter I} (H : Fac r h p x m) : m ≤ p := by
  obtain ⟨j, rfl, e⟩ := fac_mul r h H
  rw [← e, ← mul_one']; exact mul_mono r h j (one_le r h (fac_ind r h H).1.ne')

theorem fac_or {p : (plus r h).Iter I} (i : Ind r h p) : ¬ Closed r h p ↔ ∃ x m, Fac r h p x m := by
  rcases split_ind r h i with ⟨o, rfl⟩ | ⟨o, l, j, n, rfl⟩
  · exact iff_of_false (fun c => c (closed_base r h o)) fun ⟨x, m, F⟩ => fac_base r h F.2.1
  · refine iff_of_true (fun c => ?_) ⟨_, _, fac_pt r h n⟩
    rcases closed_cases r h c with e | ⟨o', e⟩
    · exact (pt_pos r h _ _).ne' e
    · rw [e] at i
      exact fac_base r h (o := o') (e ▸ (fac_pt r h n).2.1)

/-- **A factor that is not larger than the last one comes at the end.** -/
theorem fac_glue {z : (plus r h).Iter I} (hz : Ind r h z) {j k : ℕ} (l : k ≤ j) : Fac r h (imul r h k (imul r h j z)) (imul r h j z) (pow r h k) := by
  obtain ⟨⟨o, L⟩, nt, rfl⟩ := ind_name r h hz
  obtain ⟨L0, L1, -, e⟩ := norm_snoc j L (congrArg Prod.snd nt)
  have d : MainMeasCalc.Dec (L0 ++ [j]) := by rw [← e]; exact norm_dec _
  have e1 : imul r h j (pt r h [(o, L)]) = pt r h [(o, L0 ++ [j])] := by
    rw [imul_pt, pt_eq_iff]
    change put nlt (o, norm (L ++ [j])) [] = put nlt (o, norm (L0 ++ [j])) []
    rw [e, norm_of_dec d]
  rw [e1, imul_pt]
  refine fac_pt r h (Prod.ext rfl (norm_of_dec (List.pairwise_append.mpr ⟨d, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩)))
  rw [List.mem_singleton.mp hb]
  rcases List.mem_append.mp ha with ha | ha
  · exact l.trans ((List.pairwise_append.mp d).2.2 a ha j (List.mem_singleton_self j))
  · rw [List.mem_singleton.mp ha]; exact l

theorem fac_closed_mul {x : (plus r h).Iter I} (i : Ind r h x) (c : Closed r h x) (k : ℕ) : Fac r h (imul r h k x) x (pow r h k) := by
  rcases closed_cases r h c with rfl | ⟨o, rfl⟩
  · exact absurd i.1 (lt_irrefl _)
  · rw [imul_pt]; exact fac_pt r h (Prod.ext rfl (norm_of_dec (List.pairwise_singleton _ _)))

/-- **A factor that is smaller than the next one disappears.** -/
theorem mul_absorb {z : (plus r h).Iter I} (hz : Ind r h z) {j k : ℕ} (l : j < k) : imul r h k (imul r h j z) = imul r h k z := by
  obtain ⟨⟨o, L⟩, -, rfl⟩ := ind_name r h hz
  rw [imul_pt, imul_pt, imul_pt, pt_eq_iff]
  change put nlt (o, norm (L ++ [j] ++ [k])) [] = put nlt (o, norm (L ++ [k])) []
  have : ∀ L : List ℕ, norm (L ++ [j] ++ [k]) = norm (L ++ [k]) := by
    intro L
    induction L with
    | nil =>
      change MainMeasCalc.put j (MainMeasCalc.put k []) = MainMeasCalc.put k []
      simp [MainMeasCalc.put, l]
    | cons a L ih =>
      change MainMeasCalc.put a (norm (L ++ [j] ++ [k])) = MainMeasCalc.put a (norm (L ++ [k]))
      rw [ih]
  rw [this]

/-- **The product looks only at the first summand.** -/
theorem mul_head {p a b : (plus r h).Iter I} (H : Last r h p a b) (ha : a ≠ o0 r h) (k : ℕ) : imul r h k p = imul r h k a := by
  rcases split_last r h p with e | ⟨A, t, n, rfl⟩
  · exact absurd e (last_ne r h H)
  obtain ⟨rfl, rfl⟩ := last_unique r h n H
  cases A with
  | nil => exact absurd rfl ha
  | cons s A =>
    have n' := nrm_pre n
    obtain ⟨o, l⟩ := s
    exact (imul_head r h k o l _ ((nrm_iff _).mp n).2).trans (imul_head r h k o l _ ((nrm_iff _).mp n').2).symm

theorem W_le {i j : ℕ} (l : i ≤ j) : W.{u} i ≤ W j := by
  rw [W, W, ← opow_natCast, ← opow_natCast]
  exact opow_le_opow_right omega0_pos (Nat.cast_le.mpr l)

theorem pow_strict : StrictMono (pow r h : ℕ → (plus r h).Iter I) := fun _ _ l => qp_strict r h (Nat.succ_lt_succ l)

/-- **The order of two products with different beginnings.** -/
theorem fac_lt {p x m q y k : (plus r h).Iter I} (H : Fac r h p x m) (H' : Fac r h q y k) (l : x < y) : p < q ↔ p ≤ y := by
  refine ⟨fun pq => ?_, fun pc => pc.trans_lt (fac_left r h H')⟩
  by_contra cp
  have cp := not_le.mp cp
  obtain ⟨i, rfl, ep⟩ := fac_mul r h H
  obtain ⟨j, rfl, eq⟩ := fac_mul r h H'
  have e : imul r h i y = p := by rw [mul_catch r h i l.le (by rw [ep]; exact cp), ep]
  -- otherwise (y, m) would be the last factoring of p
  have no (F : Fac r h (imul r h i y) y (pow r h i)) : False := by
    rw [e] at F; exact l.ne (fac_uniq r h H F).1
  have iy := fac_ind r h H'
  by_cases c : Closed r h y
  · exact no (fac_closed_mul r h iy c i)
  obtain ⟨y', k', K⟩ := (fac_or r h iy).mp c
  obtain ⟨j', rfl, ey⟩ := fac_mul r h K
  have ij : j' < i := by
    by_contra b
    exact no (by have := fac_glue r h (fac_ind r h K) (not_lt.mp b); rwa [ey] at this)
  have jj : j ≤ j' := by
    by_contra b
    have := H'.2.2 y' ⟨j, rfl, by rw [← mul_absorb r h (fac_ind r h K) (not_le.mp b), ey, eq]⟩
    exact absurd (fac_left r h K) (not_lt.mpr this)
  -- so q = y·k ≤ y·m = p
  have le : imul r h j y ≤ imul r h i y := by
    obtain ⟨t, -, rfl⟩ := ind_name r h iy
    obtain ⟨o, L⟩ := t
    rw [imul_pt, imul_pt]
    refine not_lt.mp ?_
    obtain ⟨s, g⟩ := fine_nonempty r h (supp [((o, L) : Nm I)])
    have ov := over_supp [((o, L) : Nm I)] List.mem_cons_self
    rw [one_lt r h g (show Over _ (o, L ++ [i]) from ov) (show Over _ (o, L ++ [j]) from ov), ex_mul s (o, L) i, ex_mul s (o, L) j, not_lt]
    refine add_le_add_right ?_ _
    exact W_le (jj.trans ij.le)
  rw [eq, e] at le
  exact absurd pq (not_lt.mpr le)

/-- **The order of two products with the same beginning.** -/
theorem fac_lt_same {p x m q k : (plus r h).Iter I} (H : Fac r h p x m) (H' : Fac r h q x k) : p < q ↔ m < k := by
  have go {p q : (plus r h).Iter I} {i j : ℕ} (H : Fac r h p x (pow r h i)) (H' : Fac r h q x (pow r h j)) (l : i ≤ j) : p ≤ q := by
    obtain ⟨i', e1, ep⟩ := fac_mul r h H
    obtain ⟨j', e2, eq⟩ := fac_mul r h H'
    obtain rfl := pow_inj r h e1
    obtain rfl := pow_inj r h e2
    obtain ⟨⟨o, L⟩, -, rfl⟩ := ind_name r h (fac_ind r h H)
    rw [← ep, ← eq, imul_pt, imul_pt]
    refine not_lt.mp ?_
    obtain ⟨s, g⟩ := fine_nonempty r h (supp [((o, L) : Nm I)])
    have ov := over_supp [((o, L) : Nm I)] List.mem_cons_self
    rw [one_lt r h g (show Over _ (o, L ++ [j]) from ov) (show Over _ (o, L ++ [i]) from ov), ex_mul s (o, L) i, ex_mul s (o, L) j, not_lt]
    exact add_le_add_right (W_le l) _
  obtain ⟨i, rfl, -⟩ := fac_mul r h H
  obtain ⟨j, rfl, -⟩ := fac_mul r h H'
  rw [(pow_strict r h).lt_iff_lt]
  refine ⟨fun l => not_le.mp fun l' => absurd l (not_lt.mpr (go H' H l')), fun l => lt_of_le_of_ne (go H H' l.le) fun e => ?_⟩
  subst e
  exact l.ne (pow_inj r h (fac_uniq r h H H').2)

/-- **A product and a closed point.** -/
theorem fac_closed {p x m q : (plus r h).Iter I} (H : Fac r h p x m) (c : Closed r h q) : p < q ↔ x < q := by
  refine ⟨fun l => (fac_left r h H).trans l, fun l => ?_⟩
  obtain ⟨j, -, e⟩ := fac_mul r h H
  rw [← e]; exact c j x l

end

/-! ### Finite structures and the conditions -/

/-- **A finite structure for the relations of the finite language.** The order is the order of the places. -/
structure Fs (n : ℕ) where
  /-- a + b = c -/
  S : Fin n → Fin n → Fin n → Prop
  /-- closed -/
  C : Fin n → Prop
  /-- the point 1 -/
  O : Fin n → Prop
  /-- indecomposable -/
  I : Fin n → Prop
  /-- x·m = y for the mark m -/
  T : Fin n → Fin n → Fin n → Prop
  /-- mark -/
  M : Fin n → Prop
  /-- consecutive marks -/
  X : Fin n → Fin n → Prop

/-- (a,b) is the last cut of c. -/
def Fs.N {n : ℕ} (R : Fs n) (a b c : Fin n) : Prop := R.S a b c ∧ R.I b ∧ ∀ a' < a, ¬ R.S a' b c

/-- (x,m) is the last factoring of y. -/
def Fs.P {n : ℕ} (R : Fs n) (x m y : Fin n) : Prop := R.I y ∧ R.T x m y ∧ ∀ x' < x, ¬ R.T x' m y

/-- **The conditions**, with the numbers of the list in the note. -/
structure Axs {n : ℕ} (R : Fs n) (z o : Fin n) : Prop where
  z0 : z.1 = 0
  o1 : o.1 = 1
  one : ∀ p, R.O p ↔ p = o
  oI : R.I o
  zI : ¬ R.I z
  zC : R.C z
  oC : R.C o
  cut : ∀ p, p ≠ z → ∃ a b, R.N a b p
  cut1 : ∀ p a b c d, R.N a b p → R.N c d p → a = c ∧ b = d
  cutL : ∀ p a b, R.N a b p → a < p ∧ b ≤ p
  cI : ∀ p, R.C p → p = z ∨ R.I p
  fac : ∀ p, R.I p → (¬ R.C p ↔ ∃ x m, R.P x m p)
  fac1 : ∀ p x m y k, R.P x m p → R.P y k p → x = y ∧ m = k
  facL : ∀ p x m, R.P x m p → x < p ∧ m ≤ p
  sumL : ∀ p q a b c d, R.N a b p → R.N c d q → a < c → (p < q ↔ p ≤ c)
  sumE : ∀ p q a b d, R.N a b p → R.N a d q → (p < q ↔ b < d)
  mulL : ∀ p q x m y k, R.P x m p → R.P y k q → x < y → (p < q ↔ p ≤ y)
  mulE : ∀ p q x m k, R.P x m p → R.P x k q → (p < q ↔ m < k)
  mulC : ∀ p q x m, R.P x m p → R.C q → q ≠ z → (p < q ↔ x < q)
  s0 : ∀ a c, R.S a z c ↔ c = a
  s1 : ∀ b c, R.I b → (R.S z b c ↔ c = b)
  s2 : ∀ a b c a' e, R.I b → R.N a' e a → e < b → (R.S a b c ↔ R.S a' b c)
  s3 : ∀ a b c a' e, R.I b → R.N a' e a → b ≤ e → (R.S a b c ↔ R.N a b c)
  s4 : ∀ a b c b' f, R.N b' f b → b' ≠ z → (R.S a b c ↔ ∃ c', R.N c' f c ∧ R.S a b' c')
  tM : ∀ x m y, R.T x m y → R.M m
  t0 : ∀ m y, R.M m → (R.T z m y ↔ y = z)
  t1 : ∀ x m y a b, R.M m → R.N a b x → a ≠ z → (R.T x m y ↔ R.T a m y)
  t2 : ∀ x m y, R.M m → R.I x → R.C x → (R.T x m y ↔ R.P x m y)
  t3 : ∀ x m y x' k, R.M m → R.P x' k x → k < m → (R.T x m y ↔ R.T x' m y)
  t4 : ∀ x m y x' k, R.M m → R.P x' k x → m ≤ k → (R.T x m y ↔ R.P x m y)
  mark : ∀ m, R.M m → R.P o m m
  nx : ∀ a b, R.X a b → (a = o ∨ R.M a) ∧ R.M b ∧ a < b ∧ ∀ c, R.M c → a < c → ¬ c < b

/-! ### The points of a closed set satisfy them -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The structure of a tuple of points. -/
def fsT (y : Fin n → (plus r h).Iter I) : Fs n where
  S a b c := iadd r h (y a) (y b) = y c
  C p := Closed r h (y p)
  O p := y p = o1 r h
  I p := Ind r h (y p)
  T x m q := Tim r h (y x) (y m) (y q)
  M p := Mark r h (y p)
  X a b := Next r h (y a) (y b)

variable {y : Fin n → (plus r h).Iter I} (hy : StrictMono y) (H : Cl r h (range y))
include hy H

theorem n_iff {a b c : Fin n} : (fsT r h y).N a b c ↔ Last r h (y c) (y a) (y b) := by
  constructor
  · rintro ⟨e, i, l⟩
    obtain ⟨a0, b0, L⟩ := last_ex r h (p := y c) fun e0 => by
      have := e ▸ add_ge r h (y a) (y b)
      rw [e0] at this
      exact absurd (i.1.trans_le this) (lt_irrefl _)
    refine ⟨i, e, fun a' e' => ?_⟩
    -- the least first part lies in the set
    have ne : y c ≠ o0 r h := last_ne r h L
    have best : ∃ a1, Last r h (y c) a1 (y b) := by
      obtain ⟨a1, b1, K⟩ := last_ex r h ne
      have : b1 = y b := by
        rcases eq_or_ne (y a) (o0 r h) with e0 | ne0
        · have e2 : y b = y c := by have e := e; change iadd r h (y a) (y b) = y c at e; rwa [e0, zero_add'] at e
          exact (last_uniq r h K (show Last r h (y c) (o0 r h) (y b) from e2 ▸ last_zero r h i)).2
        · -- cut off smaller summands
          have : ∀ p : (plus r h).Iter I, ∃ a1, Last r h (iadd r h p (y b)) a1 (y b) := by
            intro p
            obtain ⟨P, nP, rfl⟩ := normal_name r h p
            obtain ⟨t, nt, et⟩ := ind_name r h i
            obtain ⟨P0, P1, -, e1⟩ := nrm_snoc nt P nP
            have n0 : nrm (P0 ++ [t]) = P0 ++ [t] := by rw [← e1]; exact nrm_idem _
            have L0 := last_pt r h n0
            have : iadd r h (pt r h P) (y b) = pt r h (P0 ++ [t]) := by rw [et, iadd_pt, pt_eq_iff, n0]; exact e1
            exact ⟨pt r h P0, by rw [this, et]; exact L0⟩
          obtain ⟨a2, K2⟩ := this (y a)
          have e := e
          change iadd r h (y a) (y b) = y c at e
          rw [e] at K2
          exact (last_uniq r h K K2).2
      exact ⟨a1, this ▸ K⟩
    obtain ⟨a1, K⟩ := best
    obtain ⟨⟨a2, rfl⟩, -⟩ := H.sum _ ⟨c, rfl⟩ _ _ K
    have : y a ≤ y a2 := not_lt.mp fun lt => l a2 (hy.lt_iff_lt.mp lt) K.2.1
    exact this.trans (K.2.2 a' e')
  · intro L
    exact ⟨L.2.1, L.1, fun a' l e => absurd (hy l) (not_lt.mpr (L.2.2 _ e))⟩

theorem p_iff {x m q : Fin n} : (fsT r h y).P x m q ↔ Fac r h (y q) (y x) (y m) := by
  constructor
  · rintro ⟨i, e, l⟩
    have nc : ¬ Closed r h (y q) := fun c => by
      rcases closed_cases r h c with e0 | ⟨o, e0⟩
      · have i : Ind r h (y q) := i
        rw [e0] at i; exact absurd i.1 (lt_irrefl _)
      · have e : Tim r h (y x) (y m) (y q) := e
        rw [e0] at e; exact fac_base r h e
    obtain ⟨x1, m1, K⟩ := (fac_or r h i).mp nc
    obtain ⟨⟨x2, rfl⟩, -⟩ := H.mul _ ⟨q, rfl⟩ _ _ K
    -- the factor is the same
    have em : m1 = y m := by
      obtain ⟨o, L, j, nL, eq, -, rfl⟩ := fac_name r h K
      obtain ⟨X, nX, eX⟩ := normal_name r h (y x)
      have e : Tim r h (y x) (y m) (y q) := e
      rw [eq, ← eX] at e
      obtain ⟨t1, X1, l0, l1, k, -, -, e2, e3⟩ := mul_parts r h nL nX e
      obtain ⟨-, e4⟩ := Prod.mk.inj e2
      obtain ⟨-, e5⟩ := List.append_inj' e4 rfl
      rw [e3, (List.cons.inj e5).1]
    subst em
    refine ⟨i, e, fun x' e' => ?_⟩
    have : y x ≤ y x2 := not_lt.mp fun lt => l x2 (hy.lt_iff_lt.mp lt) K.2.1
    exact this.trans (K.2.2 x' e')
  · intro F
    exact ⟨F.1, F.2.1, fun x' l e => absurd (hy l) (not_lt.mpr (F.2.2 _ e))⟩

/-- **A finite closed set satisfies the conditions.** -/
theorem axs_of_closed : ∃ z o, Axs (fsT r h y) z o := by
  obtain ⟨z, hz⟩ := H.zero
  obtain ⟨o, ho⟩ := H.one
  have inj := hy.injective
  have zle (p : Fin n) : z ≤ p := hy.le_iff_le.mp (by rw [hz]; exact zero_le r h _)
  have ole {p : Fin n} (ne : p ≠ z) : o ≤ p := hy.le_iff_le.mp (by rw [ho]; exact one_le r h fun e => ne (inj (e.trans hz.symm)))
  have oI : Ind r h (y o) := by rw [ho]; exact ind_pt r h _
  have zo : z ≠ o := fun e => (pt_pos r h (none, []) []).ne (hz.symm.trans ((congrArg y e).trans ho))
  have z0 : z.1 = 0 := by
    have := zle ⟨0, by have := z.2; omega⟩
    exact Nat.le_zero.mp this
  have N {a b c} := n_iff r h hy H (a := a) (b := b) (c := c)
  have P {a b c} := p_iff r h hy H (x := a) (m := b) (q := c)
  have yz {p : Fin n} : y p = o0 r h ↔ p = z := ⟨fun e => inj (e.trans hz.symm), fun e => by rw [e, hz]⟩
  have mem {p : (plus r h).Iter I} (hp : p ∈ range y) : ∃ a, y a = p := hp
  have tpow {x m q : Fin n} {j : ℕ} (e : y m = pow r h j) : (fsT r h y).T x m q ↔ imul r h j (y x) = y q := by
    change Tim r h (y x) (y m) (y q) ↔ _
    rw [e, tim_pow]
  refine ⟨z, o, ?_⟩
  exact
    { z0 := z0
      o1 := by
        have h1 : z.1 ≠ o.1 := fun e => zo (Fin.ext e)
        have := ole (p := ⟨1, by have := o.2; omega⟩) (fun e => by have := congrArg Fin.val e; simp only at this; omega)
        have : o.1 ≤ 1 := this
        omega
      one := fun p => ⟨fun e => inj (Eq.trans e ho.symm), fun e => by rw [e]; exact ho⟩
      oI := oI
      zI := fun i => by have i : Ind r h (y z) := i; rw [hz] at i; exact absurd i.1 (lt_irrefl _)
      zC := by change Closed r h (y z); rw [hz]; exact fun j q hq => absurd hq (not_lt.mpr (zero_le r h q))
      oC := by change Closed r h (y o); rw [ho]; exact closed_base r h none
      cut := fun p ne => by
        obtain ⟨a, b, L⟩ := last_ex r h fun e => ne (yz.mp e)
        obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := H.sum _ ⟨p, rfl⟩ _ _ L
        exact ⟨a, b, N.mpr L⟩
      cut1 := fun p a b c d L L' => by
        obtain ⟨e1, e2⟩ := last_uniq r h (N.mp L) (N.mp L')
        exact ⟨inj e1, inj e2⟩
      cutL := fun p a b L => ⟨hy.lt_iff_lt.mp (last_left r h (N.mp L)), hy.le_iff_le.mp (last_right r h (N.mp L))⟩
      cI := fun p c => (closed_ind r h c).imp (fun e => yz.mp e) id
      fac := fun p i => (fac_or r h i).trans ⟨fun ⟨x, m, F⟩ => by
          obtain ⟨⟨x, rfl⟩, ⟨m, rfl⟩⟩ := H.mul _ ⟨p, rfl⟩ _ _ F
          exact ⟨x, m, P.mpr F⟩, fun ⟨x, m, F⟩ => ⟨_, _, P.mp F⟩⟩
      fac1 := fun p a b c d L L' => by
        obtain ⟨e1, e2⟩ := fac_uniq r h (P.mp L) (P.mp L')
        exact ⟨inj e1, inj e2⟩
      facL := fun p a b L => ⟨hy.lt_iff_lt.mp (fac_left r h (P.mp L)), hy.le_iff_le.mp (fac_right r h (P.mp L))⟩
      sumL := fun p q a b c d L L' l => by rw [← hy.lt_iff_lt, ← hy.le_iff_le]; exact last_lt r h (N.mp L) (N.mp L') (hy l)
      sumE := fun p q a b d L L' => by rw [← hy.lt_iff_lt, ← hy.lt_iff_lt (a := b)]; exact last_lt_same r h (N.mp L) (N.mp L')
      mulL := fun p q a b c d L L' l => by rw [← hy.lt_iff_lt, ← hy.le_iff_le]; exact fac_lt r h (P.mp L) (P.mp L') (hy l)
      mulE := fun p q a b d L L' => by rw [← hy.lt_iff_lt, ← hy.lt_iff_lt (a := b)]; exact fac_lt_same r h (P.mp L) (P.mp L')
      mulC := fun p q x m L c _ => by rw [← hy.lt_iff_lt, ← hy.lt_iff_lt (a := x)]; exact fac_closed r h (P.mp L) c
      s0 := fun a c => by
        change iadd r h (y a) (y z) = y c ↔ _
        rw [hz, add_zero']; exact ⟨fun e => (inj e).symm, fun e => by rw [e]⟩
      s1 := fun b c _ => by
        change iadd r h (y z) (y b) = y c ↔ _
        rw [hz, zero_add']; exact ⟨fun e => (inj e).symm, fun e => by rw [e]⟩
      s2 := fun a b c a' e i L l => by
        change iadd r h (y a) (y b) = y c ↔ iadd r h (y a') (y b) = y c
        rw [← (N.mp L).2.1, add_absorb r h _ (N.mp L).1 i (hy l)]
      s3 := fun a b c a' e i L l => by
        have G := last_glue r h (y a') (N.mp L).1 i (hy.monotone l)
        rw [(N.mp L).2.1] at G
        refine ⟨fun e' => N.mpr ?_, fun K => (N.mp K).2.1⟩
        have e' : iadd r h (y a) (y b) = y c := e'
        rwa [e'] at G
      s4 := fun a b c b' f L ne => by
        have L := N.mp L
        obtain ⟨b1, e1, K⟩ := last_ex r h fun e => ne (yz.mp e)
        have G := last_glue r h (iadd r h (y a) b1) K.1 L.1 (last_step r h L K)
        rw [add_assoc' r h (y a) b1, K.2.1, add_assoc', L.2.1] at G
        constructor
        · intro e
          have e : iadd r h (y a) (y b) = y c := e
          rw [e] at G
          obtain ⟨⟨c', e'⟩, -⟩ := H.sum _ ⟨c, rfl⟩ _ _ G
          exact ⟨c', N.mpr (e' ▸ G), e'.symm⟩
        · rintro ⟨c', L', e⟩
          have e : iadd r h (y a) (y b') = y c' := e
          change iadd r h (y a) (y b) = y c
          rw [← L.2.1, ← add_assoc', e, (N.mp L').2.1]
      tM := fun x m q ⟨j, e, _⟩ => ⟨j, e⟩
      t0 := fun m q ⟨j, e⟩ => by
        rw [tpow e, hz, mul_zero']; exact ⟨fun e => yz.mp e.symm, fun e => by rw [e, hz]⟩
      t1 := fun x m q a b ⟨j, e⟩ L ne => by
        rw [tpow e, tpow e, mul_head r h (N.mp L) fun e => ne (yz.mp e)]
      t2 := fun x m q ⟨j, e⟩ i c => by
        rw [tpow e, P]
        have F := fac_closed_mul r h i c j
        rw [e]; exact ⟨fun e' => e' ▸ F, fun F => (tim_pow r h j _ _).mp F.2.1⟩
      t3 := fun x m q x' k ⟨j, e⟩ F l => by
        have F := P.mp F
        obtain ⟨i, ei, ex⟩ := fac_mul r h F
        rw [tpow e, tpow e, ← ex, mul_absorb r h (fac_ind r h F)]
        have := hy l
        rwa [ei, e, (pow_strict r h).lt_iff_lt] at this
      t4 := fun x m q x' k ⟨j, e⟩ F l => by
        have F := P.mp F
        obtain ⟨i, ei, ex⟩ := fac_mul r h F
        have := hy.monotone l
        rw [ei, e, (pow_strict r h).le_iff_le] at this
        have G := fac_glue r h (fac_ind r h F) this
        rw [ex] at G
        rw [tpow e, P, e]; exact ⟨fun e' => e' ▸ G, fun F => (tim_pow r h j _ _).mp F.2.1⟩
      mark := fun m ⟨j, e⟩ => by
        have F := fac_closed_mul r h (ind_pt r h ((none, []) : Nm I) : Ind r h (o1 r h)) (closed_base r h none) j
        rw [mul_one'] at F
        rw [P, e, ho]; exact F
      nx := fun a b ⟨v, e1, e2⟩ => by
        refine ⟨?_, ⟨v, e2⟩, hy.lt_iff_lt.mp (by rw [e1, e2]; exact qp_strict r h (Nat.lt_succ_self v)), fun c ⟨j, e3⟩ l l' => ?_⟩
        · cases v with
          | zero => exact .inl (inj (e1.trans ho.symm))
          | succ v => exact .inr ⟨v, e1⟩
        · have l := hy l
          have l' := hy l'
          rw [e1, e3, show pow r h j = qp r h (j+1) from rfl, (qp_strict r h).lt_iff_lt] at l
          rw [e2, e3, show pow r h j = qp r h (j+1) from rfl, (qp_strict r h).lt_iff_lt] at l'
          omega }

end

end LogicUnity.CrossRepo.MainMeasClax

#print axioms LogicUnity.CrossRepo.MainMeasClax.axs_of_closed

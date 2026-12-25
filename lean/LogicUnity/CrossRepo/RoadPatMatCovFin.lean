import LogicUnity.CrossRepo.RoadPatMatCovTwo
import LogicUnity.CrossRepo.RoadPatMatHunRow

/-!
# A covered standard matrix is not larger, for two rows, by finite combinatorics

No ordinals, no values: only the copy laws (`RoadPatMatCopy`) and the lemmas of `RoadPatMatCovTwo`.
* `shift_in`, `shift_left`, `cross_iff`: the ancestors in the array of all copies, one copy further.
* **`cnt_std`** (all N): in a standard matrix the entry of a column in row m is the number of its ancestors in row m.
* **`mx_std`**: in a standard matrix with two rows, the word of each set of columns is not larger than the matrix.
* **`covOrd_two : CovOrd 2`**. `cov_word`: the same for each pattern covered by a standard matrix.
-/

namespace LogicUnity.CrossRepo.PatMat

open Two

set_option linter.unusedVariables false

section
variable {a : ℕ → ℕ → ℕ} {r L m₀ k p x y : ℕ} (hr : r < L) (hA : Anc a (m₀ + 1) r L)
include hr hA
local notation "e" => Ex a r L m₀

theorem cross_iff {t t' i j : ℕ} (h : t' < t) (hi : i < L - r) (hj : j < L - r) :
    Anc e k (ps r L t' i) (ps r L t j) ↔ k ≤ m₀ ∧ Anc a k (r + i) L ∧ (j = 0 ∨ Anc a k r (r + j)) := by
  refine ⟨copy_cross hr hA h hi hj, fun ⟨c, h1, h2⟩ => ?_⟩
  have h3 := (copy_root hr hA c t' hi).mpr h1
  have h4 : Anc e k (ps r L t' i) (ps r L t 0) := by
    rcases (show t' + 1 ≤ t from h).lt_or_eq with d | d
    · exact h3.trans ((laws hr hA k).chain hr hA c d)
    · rw [← d]; exact h3
  rcases h2 with rfl | h2
  · exact h4
  · exact h4.trans ((copy_within hr hA t (by omega) hj).mpr (by simpa using h2))
omit hr hA in
theorem ps_up (t i : ℕ) : ps r L t i + (L - r) = ps r L (t + 1) i := by simp only [ps, Nat.add_mul]; omega
theorem shift_in (hx : r ≤ x) (hy : r ≤ y) : Anc e k (x + (L - r)) (y + (L - r)) ↔ Anc e k x y := by
  obtain ⟨t', i, hi, rfl⟩ := (ps_cases hr x).resolve_left (by omega)
  obtain ⟨t, j, hj, rfl⟩ := (ps_cases hr y).resolve_left (by omega)
  rw [ps_up, ps_up]
  rcases lt_trichotomy t' t with c | rfl | c
  · rw [cross_iff hr hA c hi hj, cross_iff hr hA (by omega) hi hj]
  · rw [copy_within hr hA _ hi hj, copy_within hr hA _ hi hj]
  · exact iff_of_false (fun h => absurd h.lt (not_lt.mpr (ps_lt (by omega) hj).le)) fun h => absurd h.lt (not_lt.mpr (ps_lt c hj).le)
theorem shift_left (hp : p < r) (hy : r ≤ y) : Anc e k p (y + (L - r)) ↔ Anc e k p y := by
  obtain ⟨t, j, hj, rfl⟩ := (ps_cases hr y).resolve_left (by omega)
  rw [ps_up, copy_left hr hA _ hp hj, copy_left hr hA _ hp hj]
/-- An ancestor among the columns r, …, L − 1 of a column of a later copy is one of C. -/
theorem cross_low (hx : r ≤ x) (hx' : x < L) (hy : L ≤ y) : Anc e k x y → k ≤ m₀ ∧ Anc a k x L := fun h => by
  obtain ⟨t, j, hj, rfl⟩ := (ps_cases hr y).resolve_left (by omega)
  have t0 : 0 < t := by by_contra n; obtain rfl : t = 0 := by omega
                        rw [ps_zero] at hy; omega
  have e1 : x = ps r L 0 (x - r) := by rw [ps_zero]; omega
  rw [e1, cross_iff hr hA t0 (by omega) hj, show r + (x - r) = x by omega] at h
  exact ⟨h.1, h.2.1⟩
end

/-! ### Entries are numbers of ancestors -/

/-- In the first n columns the entry in row m < N is the number of ancestors in row m. -/
def Cnt (N : ℕ) (a : ℕ → ℕ → ℕ) (n : ℕ) : Prop := ∀ p < n, ∀ m < N, a p m = cn (Anc a (m + 1)) (List.range p) p

theorem range_split {n m : ℕ} (h : n ≤ m) : List.range m = List.range n ++ List.range' n (m - n) := by
  have := List.range'_append_1 (s := 0) (m := n) (n := m - n)
  rw [Nat.zero_add] at this
  rw [List.range_eq_range', List.range_eq_range', this]; congr 1; omega
theorem range'_up (s n w : ℕ) : List.range' (s + w) n = (List.range' s n).map (· + w) := by
  rw [Nat.add_comm s w, ← List.map_add_range']
  exact List.map_congr_left fun x _ => Nat.add_comm w x

theorem cn_map {R T : ℕ → ℕ → Prop} {c : List ℕ} {f : ℕ → ℕ} {q x : ℕ} (h : ∀ i ∈ c, T (f i) x ↔ R i q) : cn T (c.map f) x = cn R c q := by
  classical
  unfold cn; rw [List.countP_map]; exact List.countP_congr fun i hi => by simpa using h i hi

theorem Cnt.congr {N n : ℕ} {a b : ℕ → ℕ → ℕ} (h : Cnt N a n) (e : ∀ p < n, ∀ m < N, a p m = b p m) : Cnt N b n := fun p hp m hm => by
  rw [← e p hp m hm, h p hp m hm]
  exact cn_congr fun i _ => anc_congr fun q hq m' hm' => e q (by omega) m' (by omega)

theorem cnt_ex {N : ℕ} {a : ℕ → ℕ → ℕ} {r L m₀ : ℕ} (hr : r < L) (hA : Anc a (m₀ + 1) r L) (h : Cnt N a (L + 1)) (n : ℕ) : Cnt N (Ex a r L m₀) n := by
  suffices ∀ y, ∀ m < N, Ex a r L m₀ y m = cn (Anc (Ex a r L m₀) (m + 1)) (List.range y) y from fun p _ => this p
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro m hm
    rcases Nat.lt_or_ge y L with c | c
    · rw [ex_old c, h y (by omega) m hm]; exact cn_congr fun i _ => (anc_old c _ i).symm
    obtain ⟨y0, rfl⟩ : ∃ y0, y = y0 + (L - r) := ⟨y - (L - r), by omega⟩
    have hy : r ≤ y0 := by omega
    have i0 := ih y0 (by omega) m hm
    obtain ⟨t, j, hj, ey⟩ := (ps_cases hr y0).resolve_left (by omega)
    have s1 : List.range (y0 + (L - r)) = List.range r ++ (List.range' r (L - r) ++ (List.range' r (y0 - r)).map (· + (L - r))) := by
      rw [← range'_up, show r + (L - r) = L by omega, range_split (show r ≤ y0 + (L - r) by omega)]
      congr 1
      rw [show y0 + (L - r) - r = (L - r) + (y0 - r) by omega, ← List.range'_append_1, show r + (L - r) = L by omega]
    rw [range_split hy, cn_app] at i0
    rw [s1, cn_app, cn_app, cn_map (R := Anc (Ex a r L m₀) (m + 1)) (q := y0) fun i hi => shift_in hr hA (List.mem_range'_1.mp hi).1 hy,
      cn_congr (S := Anc (Ex a r L m₀) (m + 1)) (x := y0) fun i hi => shift_left hr hA (List.mem_range.mp hi) hy]
    have key : Ex a r L m₀ (y0 + (L - r)) m = Ex a r L m₀ y0 m + if Asc a r m₀ m j then a L m - a r m else 0 := by
      rw [ey, ps_up, ex_ps hj, ex_ps hj]; split_ifs <;> ring
    have mid : cn (Anc (Ex a r L m₀) (m + 1)) (List.range' r (L - r)) (y0 + (L - r)) = if Asc a r m₀ m j then a L m - a r m else 0 := by
      have q (i : ℕ) (hi : i ∈ List.range' r (L - r)) : Anc (Ex a r L m₀) (m + 1) i (y0 + (L - r)) ↔ m + 1 ≤ m₀ ∧ Anc a (m + 1) i L ∧ (j = 0 ∨ Anc a (m + 1) r (r + j)) := by
        have := List.mem_range'_1.mp hi
        have := cross_iff hr hA (k := m + 1) (show 0 < t + 1 by omega) (show i - r < L - r by omega) hj
        rwa [ps_zero, show r + (i - r) = i by omega, ← ps_up, ← ey] at this
      split_ifs with c1
      · have l1 : Anc a (m + 1) r L := hA.mono (by have := c1.1; omega)
        have h1 := h L (by omega) m hm
        have h2 := h r (by omega) m hm
        rw [range_split hr.le, cn_app, cn_congr (S := Anc a (m + 1)) (x := r) fun i hi => ⟨fun g => g.lin l1 (List.mem_range.mp hi), fun g => g.trans l1⟩, ← h2] at h1
        rw [cn_congr (S := Anc a (m + 1)) (x := L) fun i hi => (q i hi).trans ⟨fun g => g.2.1, fun g => ⟨c1.1, g, c1.2⟩⟩]; omega
      · exact cn_zero.mpr fun i hi g => c1 ⟨((q i hi).mp g).1, ((q i hi).mp g).2.2⟩
    rw [key, mid, i0]; omega

theorem anc_chain_iff {N K k i j : ℕ} (hk : k ≤ N) (hj : j ≤ K) : Anc (ent (chain N K)) k i j ↔ i < j := by
  refine ⟨Anc.lt, fun h => ?_⟩
  induction k generalizing i j with
  | zero => exact h
  | succ k ih =>
    have v {p : ℕ} (hp : p ≤ K) : ent (chain N K) p k = p := by rw [ent_chain, if_pos ⟨hp, by omega⟩]
    refine ⟨ih (by omega) hj h, by rw [v (by omega), v hj]; exact h, fun x h1 h2 _ => by rw [v (by omega), v (by omega)]; exact h2⟩

/-- **In a standard matrix the entries are the numbers of ancestors.** -/
theorem cnt_std {N : ℕ} {A : Mx N} (h : Std N A) : Cnt N (ent A) A.length := by
  induction h with
  | chain K =>
    intro p hp m hm
    rw [length_chain] at hp
    rw [ent_chain, if_pos ⟨by omega, hm⟩]
    have : cn (Anc (ent (chain N K)) (m + 1)) (List.range p) p = (List.range p).length := by
      classical
      exact List.countP_eq_length.mpr fun i hi => by simpa using (anc_chain_iff (by omega) (by omega)).mpr (List.mem_range.mp hi)
    rw [this, List.length_range]
  | @expand A n _ ih =>
    cases hq : root (ent A) (A.length - 1) N with
    | none =>
      rw [expand_none hq]
      exact Cnt.congr (fun p hp => ih p (by rw [List.length_dropLast] at hp; omega)) fun p hp m _ => (ent_prefix (List.dropLast_prefix A) hp m).symm
    | some q =>
      obtain ⟨h1, h2, h3, -⟩ := root_some hq
      have := cnt_ex h2 h3.anc (fun p hp => ih p (by omega)) (expand A n).length
      refine this.congr fun p hp m hm => ?_
      rw [ent_expand_some hq]
      rw [length_expand_some hq] at hp
      rw [if_pos hp]

/-! ### Two rows: the expansion step -/

theorem pt2 (a : ℕ → ℕ → ℕ) : Pt2 (Anc a 1) (Anc a 2) where
  lt := Anc.lt
  tr := Anc.trans
  iv h h1 h2 := h.of_prev (show Anc a 0 _ _ from h2) h1
  sb := Anc.pred
  ts := Anc.trans
  pv h h1 h2 := h.of_prev h1 h2

section words
variable {R S R' S' : ℕ → ℕ → Prop}
theorem wd_map (f : ℕ → ℕ) : ∀ (Z b c : List ℕ), (∀ x ∈ Z, cn R' b (f x) = cn R c x ∧ cn S' b (f x) = cn S c x) →
    (∀ x ∈ Z, ∀ y ∈ Z, (R' (f x) (f y) ↔ R x y) ∧ (S' (f x) (f y) ↔ S x y)) → wd R' S' b (Z.map f) = wd R S c Z
  | [], _, _, _, _ => rfl
  | z :: Z, b, c, h, g => by
    rw [List.map_cons, wd, wd, wd_map f Z (b ++ [f z]) (c ++ [z]) (fun x hx => ?_) fun x hx y hy => g x (by simp [hx]) y (by simp [hy])]
    · obtain ⟨h1, h2⟩ := h z (by simp); simp only [ty, h1, h2]
    · obtain ⟨h1, h2⟩ := h x (by simp [hx])
      obtain ⟨g1, g2⟩ := g z (by simp) x (by simp [hx])
      rw [cn_app, cn_app, cn_app, cn_app, h1, h2]
      exact ⟨congrArg _ (cn_map (c := [z]) (f := f) (R := R) (q := x) (by simpa using g1)), congrArg _ (cn_map (c := [z]) (f := f) (R := S) (q := x) (by simpa using g2))⟩
theorem wd_congr {Z b : List ℕ} (h : ∀ x ∈ Z, ∀ i, (R' i x ↔ R i x) ∧ (S' i x ↔ S i x)) : wd R' S' b Z = wd R S b Z := by
  have := wd_map (R := R) (S := S) (R' := R') (S' := S') id Z b b (fun x hx => ⟨cn_congr fun i _ => (h x hx i).1, cn_congr fun i _ => (h x hx i).2⟩) fun x _ y hy => h y hy x
  simpa using this
theorem cn_lt {b : List ℕ} {r q x : ℕ} (h : ∀ i ∈ b, R' i q → R i x) (hr : r ∈ b) (n : ¬ R' r q) (y : R r x) : cn R' b q < cn R b x := by
  obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hr
  have h1 : cn R' b1 q ≤ cn R b1 x := by
    classical exact List.countP_mono_left fun i hi h' => by simpa using h i (by simp [hi]) (by simpa using h')
  have h2 : cn R' b2 q ≤ cn R b2 x := by
    classical exact List.countP_mono_left fun i hi h' => by simpa using h i (by simp [hi]) (by simpa using h')
  have h3 : cn R' [r] q = 0 := cn_zero.mpr (by simpa using n)
  rw [cn_app, cn_app, show r :: b2 = [r] ++ b2 from rfl, cn_app, cn_app, cn_one y, h3]; omega
theorem cn_le' {b : List ℕ} {q x : ℕ} (h : ∀ i ∈ b, R' i q → R i x) : cn R' b q ≤ cn R b x := by
  classical exact List.countP_mono_left fun i hi h' => by simpa using h i hi (by simpa using h')
end words

section step
variable {a : ℕ → ℕ → ℕ} {r L m₀ : ℕ} (hr : r < L) (hm : m₀ < 2) (hP : Par a m₀ r L) (hM : H (Anc a 1) (Anc a 2) [] (List.range (L + 1)))
include hr hm hP hM

local notation "Ra" => Anc a 1
local notation "Sa" => Anc a 2
local notation "Rx" => Anc (Ex a r L m₀) 1
local notation "Sx" => Anc (Ex a r L m₀) 2

omit hr hm hP hM in
theorem old_wd {Z b : List ℕ} (h : ∀ x ∈ Z, x < L) : wd Rx Sx b Z = wd Ra Sa b Z := wd_congr fun x hx i => ⟨anc_old (h x hx) _ _, anc_old (h x hx) _ _⟩

omit hm hM in
/-- The word of columns moved by one copy. -/
theorem up_wd {Y c : List ℕ} (hY : ∀ x ∈ Y, r ≤ x) (hc : ∀ x ∈ c, x < r) : wd Rx Sx c (Y.map (· + (L - r))) = wd Rx Sx c Y :=
  wd_map _ Y c c (fun x hx => ⟨cn_congr fun i hi => shift_left hr hP.anc (hc i hi) (hY x hx), cn_congr fun i hi => shift_left hr hP.anc (hc i hi) (hY x hx)⟩)
    fun x hx y hy => ⟨shift_in hr hP.anc (hY x hx) (hY y hy), shift_in hr hP.anc (hY x hx) (hY y hy)⟩

/-- **One expansion**: the property is kept. -/
theorem step (n : ℕ) : H Rx Sx [] (List.range (r + (n + 1) * (L - r))) := by
  have hA := hP.anc
  have base : H Rx Sx [] (List.range L) := fun Z hZ => by
    have l : ∀ x ∈ List.range L, x < L := fun x hx => List.mem_range.mp hx
    rw [old_wd fun x hx => l x (hZ.subset hx), old_wd l]
    exact H.left (s := [L]) (by rw [← List.range_succ]; exact hM) Z hZ
  induction n with
  | zero => rw [show r + (0 + 1) * (L - r) = L by omega]; exact base
  | succ n ih =>
    have w1 : (n + 1) * (L - r) + (L - r) = (n + 1 + 1) * (L - r) := by ring
    have e0 : List.range (r + (n + 1) * (L - r)) = List.range r ++ List.range' r ((n + 1) * (L - r)) := by
      rw [range_split (Nat.le_add_right r _)]; congr 2; omega
    have e1 : List.range (r + (n + 1 + 1) * (L - r)) = List.range L ++ (List.range' r ((n + 1) * (L - r))).map (· + (L - r)) := by
      rw [← range'_up, range_split (show L ≤ r + (n + 1 + 1) * (L - r) by omega), show r + (L - r) = L by omega]; congr 2; omega
    have T0 : ∀ x ∈ List.range' r ((n + 1) * (L - r)), r ≤ x := fun x hx => (List.mem_range'_1.mp hx).1
    have r0 : ∀ x ∈ List.range r, x < r := fun x hx => List.mem_range.mp hx
    rw [e0] at ih
    intro K hK
    rw [e1] at hK
    obtain ⟨K0, K1, rfl, h0, h1⟩ := List.sublist_append_iff.mp hK
    obtain ⟨Y, hY, rfl⟩ := List.sublist_map_iff.mp h1
    have Yr : ∀ x ∈ Y, r ≤ x := fun x hx => T0 x (hY.subset hx)
    have KL : ∀ x ∈ K0, x < L := fun x hx => List.mem_range.mp (h0.subset hx)
    by_cases c1 : ∀ x ∈ K0, x < r
    · -- no column of the bad part itself: move down by one copy
      have g0 : K0.Sublist (List.range r) := by
        rw [range_split hr.le] at h0
        exact sub_left h0 fun z hz hz' => by have := c1 z hz; have := (List.mem_range'_1.mp hz').1; omega
      have g1 := ih _ (g0.append hY)
      rw [wd_app K0, List.nil_append] at g1 ⊢
      rw [up_wd hr hP Yr c1]
      refine g1.trans (Wl.of_pre ?_)
      have : List.range (r + (n + 1 + 1) * (L - r)) = (List.range r ++ List.range' r ((n + 1) * (L - r))) ++ List.range' (r + (n + 1) * (L - r)) (L - r) := by
        rw [← e0, range_split (show r + (n + 1) * (L - r) ≤ r + (n + 1 + 1) * (L - r) by omega)]; congr 2; omega
      rw [this, wd_app (List.range r ++ _), wd_app (List.range r), List.nil_append]; exact List.prefix_append _ _
    push Not at c1
    rcases Y with _ | ⟨x0, Y'⟩
    · -- nothing in the later copies
      rw [e1, List.map_nil, List.append_nil, wd_app]
      exact (base K0 h0).trans (wl_nil_app _ _)
    by_cases c2 : K0 = List.range L
    · -- all columns before L
      subst c2
      rw [e1, wd_app, wd_app, wl_app, List.nil_append]
      have rs := range_split hr.le
      have con : ∀ z, L ≤ z → cn Rx (List.range' r (L - r)) z = (if 1 ≤ m₀ then cn Ra (List.range' r (L - r)) L else 0) ∧ cn Sx (List.range' r (L - r)) z = 0 := fun z hz => by
        refine ⟨?_, cn_zero.mpr fun i hi g => ?_⟩
        · obtain ⟨t, j, hj, rfl⟩ := (ps_cases hr z).resolve_left (by omega)
          have t0 : 0 < t := by
            by_contra n; obtain rfl : t = 0 := by omega
            rw [ps_zero] at hz; omega
          have q (i : ℕ) (hi : i ∈ List.range' r (L - r)) : Rx i (ps r L t j) ↔ 1 ≤ m₀ ∧ Ra i L := by
            have hi := List.mem_range'_1.mp hi
            have := cross_iff hr hA (k := 1) t0 (show i - r < L - r by omega) hj
            rw [ps_zero, show r + (i - r) = i by omega] at this
            rw [this]
            refine and_congr_right fun _ => and_iff_left ((Nat.eq_zero_or_pos j).imp id fun h => ?_)
            exact (pt2 a).iv (hA.mono (by omega) : Ra r L) (by omega) (by omega)
          split_ifs with c
          · exact cn_congr fun i hi => (q i hi).trans (and_iff_right c)
          · exact cn_zero.mpr fun i hi g => c ((q i hi).mp g).1
        · have hi := List.mem_range'_1.mp hi
          have := (cross_low hr hA hi.1 (by omega) hz g).1; omega
      have mv (V : List ℕ) (hV : ∀ x ∈ V, r ≤ x) : wd Rx Sx (List.range L) (V.map (· + (L - r))) = (wd Rx Sx (List.range r) V).map (up (if 1 ≤ m₀ then cn Ra (List.range' r (L - r)) L else 0)) := by
        have := wd_shift (R := Rx) (S := Sx) (b := List.range r) (D := List.range' r (L - r)) _ (V.map (· + (L - r))) [] fun z hz => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          have := hV y hy
          exact con _ (by omega)
        rw [List.append_nil, List.append_nil, ← rs, up_wd hr hP hV r0] at this
        exact this
      rw [mv _ Yr, mv _ T0, wl_up]
      exact (H.app (b := []) (c := List.range r) ih) _ hY
    · -- the main case
      have lK : K0.length < L := lt_of_le_of_ne (by simpa using h0.length_le) fun h => c2 (h0.eq_of_length (by simpa using h))
      have hx : L ≤ x0 + (L - r) := by have := Yr x0 (by simp); omega
      rw [e1, wd_app, wd_app, old_wd KL, old_wd (Z := List.range L) fun x hx => List.mem_range.mp hx]
      have hM' : H Ra Sa [] (List.range L ++ [L]) := by rw [← List.range_succ]; exact hM
      rcases (H.left hM' K0 h0).pre_or (by simpa using lK.le) with g | g
      swap
      · exact g _ _
      obtain ⟨v, hv⟩ := g
      obtain ⟨β, w1', rfl⟩ : ∃ β w1', v = β :: w1' := by
        rcases v with _ | ⟨β, w⟩
        · have := congrArg List.length hv; simp at this; omega
        · exact ⟨β, w, rfl⟩
      rw [← hv, List.append_assoc, wl_app, List.map_cons, wd, List.cons_append]
      refine .inl ?_
      rw [List.nil_append]
      by_contra nt
      have pre : wd Ra Sa [] (List.range L ++ [L]) = wd Ra Sa [] K0 ++ β :: (w1' ++ wd Ra Sa (List.range L) [L]) := by rw [wd_app, ← hv]; simp
      have a1 : ¬ Tl β (ty Ra Sa K0 L) := by
        have := hM' (K0 ++ [L]) (h0.append (List.Sublist.refl _))
        rw [pre, wd_app, wl_app, List.nil_append, wd] at this
        rcases this with g | ⟨g, -⟩
        · intro g'; exact Tl.irrefl _ (g.trans g')
        · rw [g]; exact Tl.irrefl _
      obtain ⟨t, j, hj, ex⟩ := (ps_cases hr (x0 + (L - r))).resolve_left (by omega)
      have rL : Ra r L := hA.mono (by omega)
      have rj : j = 0 ∨ Ra r (r + j) := (Nat.eq_zero_or_pos j).imp id fun h => (pt2 a).iv rL (by omega) (by omega)
      have b1 : ∀ i ∈ K0, Rx i (x0 + (L - r)) → Ra i L := fun i hi g => by
        rcases Nat.lt_or_ge i r with c | c
        · rw [ex, copy_left hr hA t c hj] at g
          rcases rj with rfl | rj
          · exact g.trans rL
          · exact ((pt2 a).iv g c (rj.lt)).trans rL
        · exact (cross_low hr hA c (KL i hi) hx g).2
      have b2 : m₀ = 1 → ∀ i ∈ K0, Sx i (x0 + (L - r)) → Sa i L := fun m1 i hi g => by
        have sL : Sa r L := by have := hA; rwa [m1] at this
        rcases Nat.lt_or_ge i r with c | c
        · rw [ex, copy_left hr hA t c hj] at g
          rcases rj with rfl | rj
          · exact g.trans sL
          · exact ((pt2 a).pv g rj c).trans sL
        · have := (cross_low hr hA c (KL i hi) hx g).1; omega
      have l1 := cn_le' b1
      simp only [Tl, ty] at nt a1
      by_cases rK : r ∈ K0
      · rcases (show m₀ = 0 ∨ m₀ = 1 by omega) with m0 | m1
        · have := cn_lt b1 rK (fun g => by have := (cross_low hr hA le_rfl hr hx g).1; omega) rL; omega
        · have := cn_lt (b2 m1) rK (fun g => by have := (cross_low hr hA le_rfl hr hx g).1; omega) (show Sa r L by have := hA; rwa [m1] at this); omega
      · obtain ⟨z, hz, rz⟩ := c1
        have ex1 : ∃ z ∈ K0, r < z := ⟨z, hz, lt_of_le_of_ne rz fun e => rK (e ▸ hz)⟩
        have so : ([] ++ List.range L ++ [L]).Pairwise (· < ·) := by rw [List.nil_append, ← List.range_succ]; exact List.pairwise_lt_range
        rcases (show m₀ = 0 ∨ m₀ = 1 by omega) with rfl | rfl
        · exact gap (pt2 a) [] (List.range L) K0 r so hM' h0 (List.mem_range.mpr hr) rK rL ex1
            (fun z hz l g => absurd g.2.1 (not_lt.mpr (hP.2.2 z g.lt l g.1))) pre (by rw [List.nil_append]; omega)
        · have l2 := cn_le' (b2 rfl)
          have : β = ty Ra Sa ([] ++ K0) L := Prod.ext (by simp only [ty, List.nil_append]; omega) (by simp only [ty, List.nil_append]; omega)
          rw [this] at pre
          exact gap₂ (pt2 a) [] (List.range L) K0 r so hM' h0 (List.mem_range.mpr hr) rK hA ex1
            (fun z hz l g => absurd g.2.1 (not_lt.mpr (hP.2.2 z g.lt l g.1))) pre
end step

/-- **In a standard matrix with two rows the word of each set of columns is not larger than that of the matrix.** -/
theorem mx_std {A : Mx 2} (h : Std 2 A) : H (Anc (ent A) 1) (Anc (ent A) 2) [] (List.range A.length) := by
  induction h with
  | chain K =>
    have key : ∀ (Z V b c : List ℕ), b.length = c.length → Z.length ≤ V.length → (∀ x ∈ V, x ≤ K) → (c ++ V).Pairwise (· < ·) →
        Wl (wd (Anc (ent (chain 2 K)) 1) (Anc (ent (chain 2 K)) 2) b Z) (wd (Anc (ent (chain 2 K)) 1) (Anc (ent (chain 2 K)) 2) c V) := by
      intro Z
      induction Z with
      | nil => intros; trivial
      | cons z Z ih =>
        intro V b c e l hV p
        rcases V with _ | ⟨v, V⟩
        · simp at l
        have cv : ∀ i ∈ c, i < v := fun i hi => (List.pairwise_append.mp p).2.2 i hi v (by simp)
        have f1 : cn (Anc (ent (chain 2 K)) 1) c v = c.length := by
          classical exact List.countP_eq_length.mpr fun i hi => by simpa using (anc_chain_iff (by omega) (hV v (by simp))).mpr (cv i hi)
        have f2 : cn (Anc (ent (chain 2 K)) 2) c v = c.length := by
          classical exact List.countP_eq_length.mpr fun i hi => by simpa using (anc_chain_iff (by omega) (hV v (by simp))).mpr (cv i hi)
        have g1 := cn_le (R := Anc (ent (chain 2 K)) 1) (b := b) (q := z)
        have g2 := cn_le (R := Anc (ent (chain 2 K)) 2) (b := b) (q := z)
        by_cases q : ty (Anc (ent (chain 2 K)) 1) (Anc (ent (chain 2 K)) 2) b z = ty (Anc (ent (chain 2 K)) 1) (Anc (ent (chain 2 K)) 2) c v
        · exact .inr ⟨q, ih V _ _ (by simp [e]) (by simpa using l) (fun x hx => hV x (by simp [hx])) (by simpa using p)⟩
        · refine .inl ?_
          simp only [ty, Prod.mk.injEq] at q
          simp only [Tl, ty]; omega
    intro Z hZ
    exact key Z _ [] [] rfl (by simpa using hZ.length_le) (fun x hx => by have := List.mem_range.mp hx; simp at this; omega) (by simpa using List.pairwise_lt_range)
  | @expand A n hA ih =>
    have move {a : ℕ → ℕ → ℕ} (h : H (Anc a 1) (Anc a 2) [] (List.range (expand A n).length)) (e : ∀ p < (expand A n).length, ∀ m < 2, a p m = ent (expand A n) p m) :
        H (Anc (ent (expand A n)) 1) (Anc (ent (expand A n)) 2) [] (List.range (expand A n).length) := by
      have q {Z : List ℕ} (hZ : ∀ x ∈ Z, x < (expand A n).length) : wd (Anc (ent (expand A n)) 1) (Anc (ent (expand A n)) 2) [] Z = wd (Anc a 1) (Anc a 2) [] Z :=
        wd_congr fun x hx i => ⟨anc_congr fun p hp m hm => (e p (by have := hZ x hx; omega) m (by omega)).symm, anc_congr fun p hp m hm => (e p (by have := hZ x hx; omega) m hm).symm⟩
      intro Z hZ
      rw [q fun x hx => List.mem_range.mp (hZ.subset hx), q fun x hx => List.mem_range.mp hx]; exact h Z hZ
    rcases Nat.eq_zero_or_pos A.length with l0 | l0
    · obtain rfl : A = [] := List.length_eq_zero_iff.mp l0
      rw [expand_nil]; exact ih
    cases hq : root (ent A) (A.length - 1) 2 with
    | none =>
      have e1 := expand_none hq n
      refine move (a := ent A) ?_ fun p hp m _ => by rw [e1] at hp ⊢; exact (ent_prefix (List.dropLast_prefix A) hp m).symm
      rw [e1, List.length_dropLast]
      exact H.left (s := [A.length - 1]) (by rw [← List.range_succ, show (A.length - 1).succ = A.length by omega]; exact ih)
    | some q =>
      obtain ⟨h1, h2, h3, -⟩ := root_some hq
      have e1 := length_expand_some hq n
      refine move (a := Ex (ent A) q.2 (A.length - 1) q.1) ?_ fun p hp m _ => by rw [ent_expand_some hq, if_pos (by rwa [e1] at hp)]
      rw [e1]
      exact step h2 h1 h3 (by rw [show A.length - 1 + 1 = A.length by omega]; exact ih) n

/-! ### Coverings -/

/-- A strictly increasing list of numbers below n is a part of 0, …, n − 1. -/
theorem sub_of_subset : ∀ {l m : List ℕ}, l.Pairwise (· < ·) → m.Pairwise (· < ·) → l ⊆ m → l.Sublist m
  | [], m, _, _, _ => List.nil_sublist m
  | b :: u, [], _, _, h => absurd (h (List.mem_cons_self)) (by simp)
  | b :: u, a :: t, h1, h2, h => by
    have p1 := List.pairwise_cons.mp h1
    have p2 := List.pairwise_cons.mp h2
    rcases List.mem_cons.mp (h (List.mem_cons_self)) with rfl | hb
    · refine (sub_of_subset p1.2 p2.2 fun x hx => ?_).cons_cons b
      exact (List.mem_cons.mp (h (List.mem_cons_of_mem _ hx))).resolve_left (by have := p1.1 x hx; omega)
    · have ab := p2.1 b hb
      refine (sub_of_subset h1 p2.2 fun x hx => ?_).cons a
      refine (List.mem_cons.mp (h hx)).resolve_left ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := p1.1 x hx; omega

/-- More relations give larger words. -/
theorem wl_more {R S R' S' : ℕ → ℕ → Prop} (f : ℕ → ℕ) : ∀ (Z c : List ℕ), (∀ x ∈ Z, ∀ i ∈ c, (R i x → R' (f i) (f x)) ∧ (S i x → S' (f i) (f x))) →
    (∀ x ∈ Z, ∀ y ∈ Z, (R x y → R' (f x) (f y)) ∧ (S x y → S' (f x) (f y))) → Wl (wd R S c Z) (wd R' S' (c.map f) (Z.map f))
  | [], _, _, _ => trivial
  | z :: Z, c, h, g => by
    have key {T T' : ℕ → ℕ → Prop} (q : ∀ i ∈ c, T i z → T' (f i) (f z)) : cn T c z ≤ cn T' (c.map f) (f z) := by
      classical
      unfold cn; rw [List.countP_map]
      exact List.countP_mono_left fun i hi h' => by simpa using q i hi (by simpa using h')
    have k1 := key fun i hi => (h z (by simp) i hi).1
    have k2 := key fun i hi => (h z (by simp) i hi).2
    have more := wl_more f Z (c ++ [z]) (fun x hx i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · exact h x (by simp [hx]) i hi
      · rw [List.mem_singleton.mp hi]; exact g z (by simp) x (by simp [hx])) fun x hx y hy => g x (by simp [hx]) y (by simp [hy])
    rw [List.map_append, List.map_singleton] at more
    rw [List.map_cons, wd, wd]
    by_cases q : ty R S c z = ty R' S' (c.map f) (f z)
    · exact .inr ⟨q, more⟩
    · refine .inl ?_
      simp only [ty, Prod.mk.injEq] at q
      simp only [Tl, ty]; omega

/-- **A pattern covered by a standard matrix with two rows has a word that is not larger.** Here n points with any relations R, S. -/
theorem cov_word {R S : ℕ → ℕ → Prop} {n : ℕ} {B : Mx 2} (hB : Std 2 B) {f : ℕ → ℕ} (f1 : ∀ i j, i < j → j < n → f i < f j) (f2 : ∀ i < n, f i < B.length)
    (f3 : ∀ i j, i < n → j < n → (R i j → Anc (ent B) 1 (f i) (f j)) ∧ (S i j → Anc (ent B) 2 (f i) (f j))) :
    Wl (wd R S [] (List.range n)) (wd (Anc (ent B) 1) (Anc (ent B) 2) [] (List.range B.length)) := by
  refine (wl_more f (List.range n) [] (by simp) fun x hx y hy => f3 x y (List.mem_range.mp hx) (List.mem_range.mp hy)).trans (mx_std hB _ (sub_of_subset ?_ List.pairwise_lt_range fun x hx => ?_))
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n := n)).imp_of_mem fun hi hj h => f1 _ _ h (List.mem_range.mp hj)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (f2 i (List.mem_range.mp hi))

/-- A letter as a column. -/
def col (p : ℕ × ℕ) : Lex (Fin 2 → ℕ) := toLex ![p.1, p.2]
theorem col_lt {p q : ℕ × ℕ} (h : Tl p q) : col p < col q := by
  rcases h with h | ⟨h, h'⟩
  · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
  · refine ⟨1, fun j hj => ?_, h'⟩
    obtain rfl : j = 0 := by omega
    exact h
theorem col_le : ∀ {l m : List (ℕ × ℕ)}, Wl l m → l.map col ≤ m.map col
  | [], [], _ => le_rfl
  | [], _ :: _, _ => (List.nil_lt_cons _ _).le
  | _ :: _, [], h => h.elim
  | a :: l, b :: m, h => by
    rcases h with h | ⟨rfl, h⟩
    · exact (List.cons_lt_cons_iff.mpr (.inl (col_lt h))).le
    · rcases (col_le h).lt_or_eq with h | h
      · exact (List.cons_lt_cons_iff.mpr (.inr ⟨rfl, h⟩)).le
      · rw [List.map_cons, List.map_cons, h]
/-- The word of all columns of a standard matrix is the matrix. -/
theorem lx_word {A : Mx 2} (h : Std 2 A) : lx A = (wd (Anc (ent A) 1) (Anc (ent A) 2) [] (List.range A.length)).map col := by
  have key (R S : ℕ → ℕ → Prop) : ∀ n, wd R S [] (List.range n) = (List.range n).map fun p => ty R S (List.range p) p := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, wd_app, ih, List.map_append]; rfl
  rw [key]
  refine List.ext_getElem (by simp [lx]) fun p h1 h2 => ?_
  have hp : p < A.length := by simpa [lx] using h1
  simp only [lx, List.getElem_map, List.getElem_range]
  refine congrArg toLex (funext fun m => ?_)
  rw [← ent_eq hp m, cnt_std h p hp m m.2]
  fin_cases m <;> rfl

/-- **A standard matrix with two rows that is covered by a standard one is not larger.** Without ordinals. -/
theorem covOrd_two : CovOrd 2 := covOrd_iff.mpr fun A B hA hB ⟨f, f1, f2, f3⟩ => by
  rw [lx_word hA, lx_word hB]
  exact col_le (cov_word hB f1 f2 fun i j _ hj => ⟨f3 1 (by omega) i j hj, f3 2 le_rfl i j hj⟩)

end LogicUnity.CrossRepo.PatMat
#print axioms LogicUnity.CrossRepo.PatMat.cnt_std
#print axioms LogicUnity.CrossRepo.PatMat.cov_word
#print axioms LogicUnity.CrossRepo.PatMat.covOrd_two

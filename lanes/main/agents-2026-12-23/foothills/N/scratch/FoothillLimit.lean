import LogicUnity.CrossRepo.RoadFootBack

/-!
# Termination by limits of copies, as one theorem

Words that change at the end only: the last letter falls away, or a smaller letter `b` takes its
place and an end part `t` is copied with it, any number of times (`Cp`). For each letter `b` a set
`F b` of words says which parts `t` may be copied with `b`.

**`wf_of_rare`.** All runs end, if below each letter there are finitely many, and for each `b`
* a factor of a word in `F b` is in `F b`, and
* `b` is *rare*: if all beginnings of an infinite word are in `F b`, then `b` occurs in it finitely
  often.

These hypotheses can be read off the rules. Without any hypothesis: all runs end if and only if
there is no infinite word of the kind that a run without end leaves behind (`wf_iff`). `RoadFootBack.back_wf` is the case "at most `k` letters
of `t` are not above `b`"; it is enough to count the letters equal to `b` (`count_wf`).

The proof is that of `RoadFootBack`, with the count replaced by the two properties: a run without
end leaves an infinite word behind, an infinite line of copies of copies has a limit, and the limit
is such a word with fewer letters. `FoothillLimitRanks` shows that the method has no ceiling.
-/

namespace LogicUnity.FoothillLimit
open Set LogicUnity.CrossRepo.RoadFootBack

variable {A : Type*} [PartialOrder A]

/-- The part of the infinite word `x` from the place `r` up to, but without, the place `j`. -/
def fac (x : ℕ → A) (r j : ℕ) : List A := (List.range (j - r)).map fun i => x (r + i)

omit [PartialOrder A] in
theorem fac_split (x : ℕ → A) {r r' j' j : ℕ} (h1 : r ≤ r') (h2 : r' ≤ j') (h3 : j' ≤ j) :
    fac x r j = fac x r r' ++ fac x r' j' ++ fac x j' j := by
  refine List.ext_getElem? fun i => ?_
  simp only [fac, List.append_assoc]
  by_cases c1 : i < r' - r
  · rw [List.getElem?_append_left (by simpa using c1)]
    simp [c1, show i < j - r by omega]
  · rw [List.getElem?_append_right (by simpa using c1)]
    simp only [List.length_map, List.length_range]
    by_cases c2 : i - (r' - r) < j' - r'
    · rw [List.getElem?_append_left (by simpa using c2)]
      simp only [List.getElem?_map, List.getElem?_range c2,
        List.getElem?_range (show i < j - r by omega), Option.map_some]
      congr 2; omega
    · rw [List.getElem?_append_right (by simpa using c2)]
      simp only [List.length_map, List.length_range]
      by_cases c3 : i < j - r
      · simp only [List.getElem?_map, List.getElem?_range c3,
          List.getElem?_range (show i - (r' - r) - (j' - r') < j - j' by omega), Option.map_some]
        congr 2; omega
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

omit [PartialOrder A] in
theorem fac_append (x : ℕ → A) {r r' j : ℕ} (h1 : r ≤ r') (h2 : r' ≤ j) :
    fac x r j = fac x r r' ++ fac x r' j := by
  rw [fac_split x h1 h2 le_rfl]
  simp [fac]

omit [PartialOrder A] in
theorem fac_congr {x y : ℕ → A} {r j r' j' : ℕ} (h : j - r = j' - r')
    (h' : ∀ i < j - r, x (r + i) = y (r' + i)) : fac x r j = fac y r' j' := by
  unfold fac
  rw [← h]
  exact List.map_congr_left fun i hi => h' i (List.mem_range.1 hi)

/-- The two properties of the parts that may be copied. -/
structure Rare (F : A → List A → Prop) : Prop where
  factor : ∀ b u v w, F b (u ++ v ++ w) → F b v
  rare : ∀ (x : ℕ → A) b, (range x).Finite → (∀ n, F b (fac x 0 n)) → {i | x i = b}.Finite

variable {F : A → List A → Prop}

omit [PartialOrder A] in
theorem Rare.sub (hF : Rare F) {b : A} {x : ℕ → A} {r r' j' j : ℕ} (h : F b (fac x r j))
    (h1 : r ≤ r') (h2 : r' ≤ j') (h3 : j' ≤ j) : F b (fac x r' j') :=
  hF.factor b _ _ _ (fac_split x h1 h2 h3 ▸ h)

/-- `j < j'` are consecutive last visits of the word `x`: the part from `r` to `j` was copied. -/
structure Q (F : A → List A → Prop) (x : ℕ → A) (r j j' : ℕ) : Prop where
  rj : r ≤ j
  jj : j < j'
  few : F (x j) (fac x r j)
  per : ∀ p, j < p → p < j' → x p = x (p - (j - r + 1))
  low : x j' < x (j' - (j - r + 1))

/-- An infinite word that a run without end leaves behind. -/
def Live (F : A → List A → Prop) (x : ℕ → A) : Prop :=
  ∃ E : Set ℕ, E.Nonempty ∧ ∀ j ∈ E, ∃ j' ∈ E, ∃ r, Q F x r j j'

omit [PartialOrder A] in
theorem few_places (hF : Rare F) {x : ℕ → A} (fin : (range x).Finite) (q : ℕ) :
    {j | F (x j) (fac x q j)}.Finite := by
  by_contra inf
  obtain ⟨b, hb⟩ := pigeon inf x fin
  have h1 : {i | x (q + i) = b}.Finite := by
    refine hF.rare (fun i => x (q + i)) b (fin.subset ?_) fun n => ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · obtain ⟨j, ⟨hj, hjb⟩, hn⟩ := hb.exists_gt (q + n)
      have hj : F (x j) (fac x q j) := hj
      rw [hjb] at hj
      have := hF.sub hj le_rfl (Nat.le_add_right q n) hn.le
      rwa [fac_congr (y := fun i => x (q + i)) (r' := 0) (j' := n) (by omega)
        (fun i _ => by simp)] at this
  refine hb (((finite_lt_nat q).union (h1.image fun i => q + i)).subset fun j hj => ?_)
  by_cases c : j < q
  · exact .inl c
  · exact .inr ⟨j - q, by
      show x (q + (j - q)) = b
      rw [Nat.add_sub_cancel' (not_lt.1 c)]; exact hj.2, by show q + (j - q) = j; omega⟩

section
variable {x : ℕ → A} {e r : ℕ → ℕ} (hF : Rare F) (H : ∀ m, Q F x (r m) (e m) (e (m + 1)))
include H
theorem e_mono : StrictMono e := strictMono_nat_of_lt_succ fun m => (H m).jj

theorem par_ex {p : ℕ} (hp : e 0 < p) : ∃ m p', Par e r m p' p ∧ (∀ u, p + u < e (m + 1) → x (p + u) = x (p' + u)) ∧
    x (e (m + 1)) < x (p' + (e (m + 1) - p)) := by
  obtain ⟨m, h1, h2⟩ : ∃ m, e m < p ∧ p ≤ e (m + 1) := by
    have ex : ∃ m, p ≤ e m := ⟨p, (e_mono H).le_apply⟩
    classical
    have a := Nat.find_spec ex
    have c : Nat.find ex ≠ 0 := by intro h; rw [h] at a; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero c
    refine ⟨m, not_le.1 (Nat.find_min ex (by omega)), ?_⟩
    rw [hm] at a; exact a
  refine ⟨m, ?_⟩
  have hq := H m
  have h0 := hq.rj
  clear hp
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    by_cases c : p - (e m - r m + 1) ≤ e m
    · refine ⟨p - (e m - r m + 1), ⟨by omega, c, h1, h2⟩, fun u hu => ?_, ?_⟩
      · rw [hq.per (p + u) (by omega) hu]; congr 1; omega
      · have := hq.low
        convert this using 2; omega
    · obtain ⟨p', a, b, d⟩ := ih (p - (e m - r m + 1)) (by omega) (by omega) (by omega)
      refine ⟨p', ⟨a.rp, a.pe, h1, h2⟩, fun u hu => ?_, ?_⟩
      · rw [← b u (by omega), hq.per (p + u) (by omega) hu]; congr 1; omega
      · have := hq.low
        rw [show e (m + 1) - (e m - r m + 1) = p - (e m - r m + 1) + (e (m + 1) - p) by omega, b _ (by omega)] at this
        exact this

include hF in
theorem r_far (fin : (range x).Finite) (q : ℕ) : ∃ M, ∀ m, r m ≤ q → m < M := by
  have h : {m | r m ≤ q}.Finite := by
    refine Finite.of_finite_image ((few_places hF fin (q := q)).union (finite_lt_nat q) |>.subset ?_)
      (e_mono H).injective.injOn
    rintro _ ⟨m, hm, rfl⟩
    by_cases c : e m < q
    · exact .inr c
    · exact .inl (hF.sub (H m).few hm (not_lt.1 c) le_rfl)
  obtain ⟨M, hM⟩ := h.bddAbove
  exact ⟨M + 1, fun m hm => Nat.lt_succ_of_le (hM hm)⟩

include hF in
/-- Koenig: an infinite line of copies of copies. -/
theorem path (fin : (range x).Finite) : ∃ (p m : ℕ → ℕ), ∀ i, Par e r (m i) (p i) (p (i + 1)) ∧
    (∀ u, p (i + 1) + u < e (m i + 1) → x (p (i + 1) + u) = x (p i + u)) ∧
    x (e (m i + 1)) < x (p i + (e (m i + 1) - p (i + 1))) := by
  let R : ℕ → ℕ → Prop := fun p' p => ∃ m, Par e r m p' p ∧ (∀ u, p + u < e (m + 1) → x (p + u) = x (p' + u)) ∧
    x (e (m + 1)) < x (p' + (e (m + 1) - p))
  let D : ℕ → Set ℕ := fun q => {p | Relation.ReflTransGen R q p}
  have ch : ∀ q, {p | R q p}.Finite := fun q => by
    obtain ⟨M, hM⟩ := r_far hF H fin q
    refine (finite_le_nat (e M)).subset ?_
    rintro p ⟨m, h, -⟩
    exact h.pe'.trans ((e_mono H).monotone (hM m h.rp))
  have step : ∀ q, (D q).Infinite → ∃ p, R q p ∧ (D p).Infinite := by
    intro q hq
    by_contra h
    push Not at h
    refine hq (((finite_singleton q).union ((ch q).biUnion fun p hp => h p hp)).subset fun p hp => ?_)
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨c, h1, h2⟩
    · exact .inl rfl
    · exact .inr (mem_biUnion h1 h2)
  have root : ∃ q, (D q).Infinite := by
    by_contra h
    push Not at h
    refine infinite_univ (((finite_le_nat (e 0)).biUnion fun q _ => h q).subset fun p _ => ?_)
    have : ∀ p, ∃ q ≤ e 0, Relation.ReflTransGen R q p := by
      intro p
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        by_cases c : p ≤ e 0
        · exact ⟨p, c, .refl⟩
        · obtain ⟨m, p', a, b⟩ := par_ex H (not_le.1 c)
          obtain ⟨q, h1, h2⟩ := ih p' (a.pe.trans_lt a.ep)
          exact ⟨q, h1, h2.tail ⟨m, a, b⟩⟩
    obtain ⟨q, h1, h2⟩ := this p
    exact mem_biUnion h1 h2
  obtain ⟨q, hq⟩ := root
  choose! g g1 g2 using step
  have inf : ∀ i, (D (g^[i] q)).Infinite := fun i => by
    induction i with
    | zero => exact hq
    | succ i ih => rw [Function.iterate_succ_apply']; exact g2 _ ih
  choose m hm using fun i => g1 _ (inf i)
  exact ⟨fun i => g^[i] q, m, fun i => by simpa only [Function.iterate_succ_apply'] using hm i⟩
end

/-- From one infinite word to another one with fewer letters. -/
theorem fewer [WellFoundedLT A] (hF : Rare F) {x : ℕ → A} (fin : (range x).Finite) (h : Live F x) :
    ∃ z, Live F z ∧ range z ⊂ range x := by
  obtain ⟨E0, ⟨j0, hj0⟩, hE⟩ := h
  choose! f f1 g g1 using hE
  have mem : ∀ m, f^[m] j0 ∈ E0 := fun m => by
    induction m with
    | zero => exact hj0
    | succ m ih => rw [Function.iterate_succ_apply']; exact f1 _ ih
  obtain ⟨e, r, H⟩ : ∃ e r : ℕ → ℕ, ∀ m, Q F x (r m) (e m) (e (m + 1)) :=
    ⟨fun m => f^[m] j0, fun m => g (f^[m] j0), fun m => by
      simpa only [Function.iterate_succ_apply'] using g1 _ (mem m)⟩
  obtain ⟨p, m, hp⟩ := path hF H fin
  have em := e_mono H
  let s : ℕ → ℕ → A := fun i u => x (p i + u)
  let l : ℕ → ℕ := fun i => e (m i + 1) - p (i + 1)
  have hl : ∀ i, p (i + 1) + l i = e (m i + 1) := fun i => Nat.add_sub_cancel' (hp i).1.pe'
  have s1 : ∀ i u, u < l i → s (i + 1) u = s i u := fun i u hu => (hp i).2.1 u (by have := hl i; omega)
  have s2 : ∀ i, s (i + 1) (l i) < s i (l i) := fun i => by
    have := (hp i).2.2
    show x (p (i + 1) + l i) < x (p i + l i)
    rw [hl]; exact this
  obtain ⟨far, y, hy⟩ := limit s1 s2
  -- the letter `b` that is new at infinitely many steps along the line
  obtain ⟨b, hb⟩ := pigeon (infinite_univ (α := ℕ)) (fun i => x (e (m i))) (fin.subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
  have low : {u | y u = b}.Finite := by
    have yr : range y ⊆ range x := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨I, hI⟩ := far u
      exact ⟨p I + u, hy I u hI I le_rfl u le_rfl⟩
    refine hF.rare y b (fin.subset yr) fun N => ?_
    obtain ⟨I, hI⟩ := far N
    obtain ⟨i, ⟨-, hi⟩, hiI⟩ := hb.exists_gt I
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi : x (e (m (i + 1))) = b := hi
    have a1 : m i < m (i + 1) := em.lt_iff_lt.1 ((hp i).1.ep.trans_le (hp (i + 1)).1.pe)
    have a2 : e (m i + 1) ≤ e (m (i + 1)) := em.monotone a1
    have a3 := hl i
    have a4 := hI i (by omega)
    have h1 := (H (m (i + 1))).few
    rw [hi] at h1
    have h2 := hF.sub h1 (hp (i + 1)).1.rp (Nat.le_add_right _ N) (by omega)
    rwa [fac_congr (y := y) (r' := 0) (j' := N) (by omega) fun u hu => by
      rw [Nat.zero_add]; exact hy I N hI (i + 1) (by omega) u (by omega)] at h2
  obtain ⟨n, hn⟩ : ∃ n, ∀ u ≥ n, y u ≠ b := by
    obtain ⟨n, hn⟩ := low.bddAbove
    exact ⟨n + 1, fun u hu q => by have := hn q; omega⟩
  let z : ℕ → A := fun u => y (n + u)
  have yx : ∀ u, y u ∈ range x := fun u => by
    obtain ⟨I, hI⟩ := far u
    exact ⟨p I + u, hy I u hI I le_rfl u le_rfl⟩
  have zx : range z ⊆ range x := by rintro _ ⟨u, rfl⟩; exact yx _
  obtain ⟨N, hN⟩ := (few_places hF (fin.subset zx) 0).bddAbove
  refine ⟨z, ⟨{μ | N < μ ∧ ∃ i m', p i + (n + μ) = e m' ∧ ∀ i' ≥ i, n + μ < l i'}, ?_, ?_⟩, zx, fun q => ?_⟩
  · obtain ⟨I, hI⟩ := far (n + N)
    obtain ⟨i0, h0, h1, h2⟩ := last_min far I
    have h3 := hI i0 h0
    refine ⟨l i0 - n, by show N < _; omega, i0 + 1, m i0 + 1, ?_, fun i' hi' => ?_⟩
    · rw [← hl i0]; omega
    · have := h2 i' hi'; omega
  · rintro μ ⟨hμ, i, m', h1, h2⟩
    have hq := H m'
    obtain ⟨i0, h0, h3, h4⟩ := last_min far i
    have h5 := h2 i0 h0
    -- `z` is a part of `x` up to `l i0`
    have zs : ∀ u, n + u < l i0 → x (p i + (n + u)) = z u := fun u hu =>
      hy i (n + u) (fun i' hi' => hu.trans_le (h3 i' hi')) i le_rfl _ le_rfl
    have hrj := hq.rj
    have hjj := hq.jj
    have zμ : x (e m') = z μ := by rw [← h1, zs μ h5]
    have fz : ∀ q ≤ μ, F (z μ) (fac x (p i + (n + q)) (e m')) → F (z μ) (fac z q μ) := by
      intro q hq' h
      rwa [fac_congr (y := z) (r' := q) (j' := μ) (by omega) fun u hu => by
        rw [show p i + (n + q) + u = p i + (n + (q + u)) by omega]; exact zs _ (by omega)] at h
    have nc : p i + n ≤ r m' := by
      by_contra q
      have h6 := hq.few
      rw [zμ] at h6
      have := hN (fz 0 (Nat.zero_le _) (hF.sub h6 (by omega) (by omega) le_rfl))
      omega
    have few : F (z μ) (fac z (r m' - (p i + n)) μ) := by
      refine fz _ (by omega) ?_
      have h6 := hq.few
      rw [zμ] at h6
      rwa [show p i + (n + (r m' - (p i + n))) = r m' by omega]
    have dd : μ - (r m' - (p i + n)) + 1 = e m' - r m' + 1 := by omega
    have per : ∀ q, μ < q → n + q < l i0 → p i + (n + q) < e (m' + 1) → z q = z (q - (μ - (r m' - (p i + n)) + 1)) := by
      intro q q1 q2 q3
      rw [← zs q q2, ← zs _ (by omega), hq.per _ (by omega) q3]; congr 1; omega
    by_cases c : e (m' + 1) < p i + l i0
    · refine ⟨e (m' + 1) - (p i + n), ⟨by omega, i, m' + 1, by omega, fun i' hi' => ?_⟩, r m' - (p i + n),
        by omega, by omega, few, fun q q1 q2 => per q q1 (by omega) (by omega), ?_⟩
      · have := h3 i' hi'; omega
      · rw [← zs _ (by omega), ← zs _ (by omega)]
        have := hq.low
        convert this using 2 <;> omega
    · refine ⟨l i0 - n, ⟨by omega, i0 + 1, m i0 + 1, ?_, fun i' hi' => ?_⟩, r m' - (p i + n),
        by omega, by omega, few, fun q q1 q2 => per q q1 (by omega) (by omega), ?_⟩
      · rw [← hl i0]; omega
      · have := h4 i' hi'; omega
      · have e1 : z (l i0 - n) = s (i0 + 1) (l i0) := by
          have := hy (i0 + 1) (l i0) (fun i' hi' => h4 i' hi') (i0 + 1) le_rfl _ le_rfl
          rw [this]; show y _ = y _; congr 1; omega
        have e2 : ∀ i', i ≤ i' → i' ≤ i0 → s i' (l i0) ≤ s i (l i0) := by
          intro i' hi'
          induction i', hi' using Nat.le_induction with
          | base => intro _; exact le_rfl
          | succ i' hi' im =>
            intro q
            refine le_trans ?_ (im (by omega))
            rcases (h3 i' hi').lt_or_eq with w | w
            · rw [s1 i' _ w]
            · rw [w]; exact (s2 i').le
        have e3 : s i (l i0) ≤ x (p i + l i0 - (e m' - r m' + 1)) := by
          show x (p i + l i0) ≤ _
          rcases (not_lt.1 c).lt_or_eq with w | w
          · exact (hq.per _ (by omega) w).le
          · rw [w]; exact hq.low.le
        rw [e1, ← zs _ (by omega)]
        refine (s2 i0).trans_le ((e2 i0 h0 le_rfl).trans (e3.trans (le_of_eq ?_)))
        congr 1; omega
  · obtain ⟨i, -, hi⟩ := hb.nonempty
    obtain ⟨u, hu⟩ := q ⟨e (m i), hi⟩
    exact hn (n + u) (by omega) hu

/-- **There is no such word over finitely many letters**. -/
theorem no_live [WellFoundedLT A] (hF : Rare F) (x : ℕ → A) (fin : (range x).Finite) : ¬ Live F x := by
  induction hn : (range x).ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h
    obtain ⟨z, h1, h2⟩ := fewer hF fin h
    exact ih _ (hn ▸ ncard_lt_ncard h2 fin) z (fin.subset h2.subset) rfl h1

/-! ### Runs -/

/-- The last letter falls away, or a smaller letter `b` takes its place and an end part `t` in
`F b` is copied with it. -/
inductive Cp (F : A → List A → Prop) : List A → List A → Prop
  | del (u a) : Cp F u (u ++ [a])
  | cp (h t a b) (n : ℕ) : b < a → F b t → Cp F (h ++ cp (t ++ [b]) (n + 1)) (h ++ t ++ [a])

theorem Cp.keep {y w : List A} (h : Cp F y w) {p : ℕ} (hp : p + 1 < w.length) : y[p]? = w[p]? := by
  cases h with
  | del u a =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hp
    rw [List.getElem?_append_left (by omega)]
  | cp h t a b n _ _ =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hp
    have e : h ++ CrossRepo.RoadFootBack.cp (t ++ [b]) (n + 1) = (h ++ t) ++ ([b] ++ CrossRepo.RoadFootBack.cp (t ++ [b]) n) := by rw [cp_succ']; simp
    rw [e, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (l₁ := h ++ t) (l₂ := [a]) (by simp; omega)]
theorem Cp.ne {y w : List A} (h : Cp F y w) : 0 < w.length := by cases h <;> simp
theorem Cp.last {y w : List A} (h : Cp F y w) (hl : w.length ≤ y.length) :
    ∃ h' t a b n, b < a ∧ F b t ∧ w = h' ++ t ++ [a] ∧ y = h' ++ CrossRepo.RoadFootBack.cp (t ++ [b]) (n + 1) := by
  cases h with
  | del u a => simp at hl
  | cp h t a b n h1 h2 => exact ⟨h, t, a, b, n, h1, h2, rfl, rfl⟩
theorem Cp.fall {y w : List A} (h : Cp F y w) {p : ℕ} (hp : w.length = p + 1) (hl : p < y.length) :
    ∃ b a, y[p]? = some b ∧ w[p]? = some a ∧ b < a := by
  obtain ⟨g, t, a, b, n, h1, -, rfl, rfl⟩ := h.last (by omega)
  simp only [List.length_append, List.length_cons, List.length_nil] at hp
  refine ⟨b, a, ?_, ?_, h1⟩
  · rw [cp_succ', ← List.append_assoc, ← List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp [show p - (g.length + t.length) = 0 by omega]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [show p - (g.length + t.length) = 0 by omega]
theorem Cp.letters {y w : List A} (h : Cp F y w) : ∀ c ∈ y, ∃ a ∈ w, c ≤ a := by
  cases h with
  | del u a => intro c hc; exact ⟨c, by simp [hc], le_rfl⟩
  | cp h t a b n h1 _ =>
    intro c hc
    rcases List.mem_append.1 hc with q | q
    · exact ⟨c, by simp [q], le_rfl⟩
    · obtain ⟨l, h2, h3⟩ := List.mem_flatten.1 q
      rw [List.eq_of_mem_replicate h2] at h3
      rcases List.mem_append.1 h3 with q | q
      · exact ⟨c, by simp [q], le_rfl⟩
      · exact ⟨a, by simp, by rw [List.mem_singleton.1 q]; exact h1.le⟩

section
variable [WellFoundedLT A] {f : ℕ → List A} (hf : ∀ i, Cp F (f (i + 1)) (f i))
include hf
theorem settle (L : ℕ) : ∃ I, ∃ a : A, ∀ i ≥ I, (f i)[L]? = some a := by
  have one : ∀ L I, (∀ i ≥ I, L < (f i).length) → ∃ I, ∃ a : A, ∀ i ≥ I, (f i)[L]? = some a := by
    intro L I hI
    obtain ⟨a, ⟨J, hJ, ha⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := A)) {a | ∃ i ≥ I, (f i)[L]? = some a}
      ⟨_, I, le_rfl, List.getElem?_eq_getElem (hI I le_rfl)⟩
    refine ⟨J, a, fun i hi => ?_⟩
    induction i, hi using Nat.le_induction with
    | base => exact ha
    | succ i hi im =>
      rcases (Nat.succ_le_of_lt (hI i (by omega))).lt_or_eq with q | q
      · rw [(hf i).keep q, im]
      · obtain ⟨b, c, h1, h2, h3⟩ := (hf i).fall q.symm (hI (i + 1) (by omega))
        rw [im] at h2; cases h2
        exact absurd h3 (mn b ⟨i + 1, by omega, h1⟩)
  induction L with
  | zero => exact one 0 0 fun i _ => (hf i).ne
  | succ L ih =>
    obtain ⟨I, a, h⟩ := ih
    have len : ∀ i ≥ I, L < (f i).length := fun i hi => by
      by_contra q
      have := h i hi; rw [List.getElem?_eq_none (not_lt.1 q)] at this; cases this
    refine one (L + 1) I fun i hi => ?_
    refine lt_of_le_of_ne (Nat.succ_le_of_lt (len i hi)) fun q => ?_
    obtain ⟨b, c, h1, h2, h3⟩ := (hf i).fall q.symm (len (i + 1) (by omega))
    rw [h i hi] at h2; rw [h (i + 1) (by omega)] at h1
    cases h1; cases h2; exact lt_irrefl _ h3

/-- The word that a run without end leaves behind. -/
theorem run_live : ∃ x : ℕ → A, Live F x ∧ ∀ q, ∃ i, x q ∈ f i := by
  choose F x hx using settle hf
  have mem : ∀ q, ∃ i, x q ∈ f i := fun q => ⟨F q, List.mem_of_getElem? (hx q _ le_rfl)⟩
  have far : ∀ n, ∃ I, ∀ i ≥ I, n < (f i).length := fun n => ⟨F n, fun i hi => by
    by_contra q
    have := hx n i hi; rw [List.getElem?_eq_none (not_lt.1 q)] at this; cases this⟩
  -- what does not lie at the end any more stays
  have stay : ∀ i p, (∀ i' ≥ i, p + 1 < (f i').length) → ∀ i' ≥ i, (f i')[p]? = some (x p) := by
    intro i p h
    have c : ∀ i' ≥ i, (f i')[p]? = (f i)[p]? := fun i' hi' => by
      induction i', hi' using Nat.le_induction with
      | base => rfl
      | succ i' hi' im => rw [(hf i').keep (h i' hi'), im]
    intro i' hi'
    rw [c i' hi', ← c (max i (F p)) (le_max_left _ _), hx p _ (le_max_right _ _)]
  refine ⟨x, ⟨{j | ∃ i, (f i).length = j + 1 ∧ ∀ i' > i, j + 1 < (f i').length}, ?_, ?_⟩, mem⟩
  · obtain ⟨i0, -, -, h⟩ := last_min far 0
    have := (hf i0).ne
    exact ⟨(f i0).length - 1, i0, by omega, fun i' hi' => by have := h i' hi'; omega⟩
  · rintro j ⟨i, h1, h2⟩
    obtain ⟨g, t, a, b, n, ba, few, e1, e2⟩ := (hf i).last (by have := h2 (i + 1) (by omega); omega)
    have lj : g.length + t.length = j := by rw [e1] at h1; simp at h1; omega
    obtain ⟨i0, h0, h3, h4⟩ := last_min far (i + 1)
    have h5 := h2 i0 (by omega)
    obtain ⟨j', hj'⟩ : ∃ j', (f i0).length = j' + 1 := ⟨(f i0).length - 1, by omega⟩
    rw [hj'] at h3 h4
    have xs : ∀ p < j', (f (i + 1))[p]? = some (x p) := fun p hp =>
      stay (i + 1) p (fun i' hi' => by have := h3 i' hi'; omega) _ le_rfl
    have per : ∀ q, j < q → q ≤ j' → (f (i + 1))[q]? = some (x (q - (j - g.length + 1))) := by
      intro q q1 q2
      have := period g (t ++ [b]) n q (by simp; omega) (by rw [← e2]; have := h3 _ le_rfl; omega)
      rw [e2, this, ← e2, xs _ (by simp; omega)]
      congr 2; simp; omega
    have xg : ∀ q, q < t.length → t[q]? = some (x (g.length + q)) := fun q hq => by
      have e3 : f (i + 1) = g ++ (t ++ ([b] ++ CrossRepo.RoadFootBack.cp (t ++ [b]) n)) := by rw [e2, cp_succ']; simp
      have := xs (g.length + q) (by omega)
      rw [e3, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hq] at this
      exact this
    have xj : x j = b := by
      have e3 : f (i + 1) = (g ++ t) ++ ([b] ++ CrossRepo.RoadFootBack.cp (t ++ [b]) n) := by rw [e2, cp_succ']; simp
      have := xs j (by omega)
      rw [e3, List.getElem?_append_right (by simp; omega), List.length_append, show j - (g.length + t.length) = 0 by omega] at this
      simpa using this.symm
    refine ⟨j', ⟨i0, hj', h4⟩, g.length, by omega, by omega, ?_, fun q q1 q2 => ?_, ?_⟩
    · rw [xj]
      have : fac x g.length j = t := by
        refine List.ext_getElem? fun i => ?_
        by_cases c : i < t.length
        · rw [xg i c]; simp [fac, List.getElem?_range (show i < j - g.length by omega)]
        · rw [List.getElem?_eq_none (by simp [fac]; omega), List.getElem?_eq_none (by omega)]
      rw [this]; exact few
    · have := per q q1 q2.le
      rw [xs q q2] at this; exact Option.some.inj this
    · -- the letter at `j'` falls at the last visit
      have down : ∀ i' ≥ i + 1, ∀ c, (f i')[j']? = some c → c ≤ x (j' - (j - g.length + 1)) := by
        intro i' hi'
        induction i', hi' using Nat.le_induction with
        | base => intro c hc; rw [per j' (by omega) le_rfl] at hc; cases hc; exact le_rfl
        | succ i' hi' im =>
          intro c hc
          rcases (h3 i' hi').lt_or_eq with q | q
          · rw [(hf i').keep q] at hc; exact im c hc
          · obtain ⟨b', a', c1, c2, c3⟩ := (hf i').fall q.symm (by have := h3 (i' + 1) (by omega); omega)
            rw [hc] at c1; cases c1; exact c3.le.trans (im a' c2)
      obtain ⟨b', a', c1, c2, c3⟩ := (hf i0).fall hj' (by have := h4 (i0 + 1) (by omega); omega)
      rw [stay (i0 + 1) j' (fun i' hi' => h4 i' (by omega)) _ le_rfl] at c1
      cases c1
      exact c3.trans_le (down i0 h0 a' c2)
end


/-- **A word of this kind gives a run without end.** So all runs end if and only if there is no such
word, over every set of letters (`wf_iff`). -/
theorem step_of_Q {x : ℕ → A} {r j j' : ℕ} (h : Q F x r j j') {a : A} (ha : x j < a) :
    Relation.TransGen (Cp F) (fac x 0 j' ++ [x (j' - (j - r + 1))]) (fac x 0 j ++ [a]) := by
  have hrj := h.rj
  have hjj := h.jj
  set v := fac x r j ++ [x j] with hv
  have lv : v.length = j - r + 1 := by simp [hv, fac]
  set y := fac x 0 r ++ cp v (j' + 1) with hy
  have ly : j' < y.length := by
    simp only [hy, List.length_append, cp_len, lv]
    nlinarith [Nat.zero_le (j - r), Nat.zero_le ((fac x 0 r).length)]
  have base : ∀ q ≤ j, y[q]? = some (x q) := by
    intro q hq
    have e : y = fac x 0 (j + 1) ++ cp v j' := by
      rw [hy, cp_succ', hv, fac_split x (Nat.zero_le r) hrj (Nat.le_succ j)]
      simp [fac]
    rw [e, List.getElem?_append_left (by simp [fac]; omega)]
    simp [fac, List.getElem?_range (show q < j + 1 by omega)]
  have far : ∀ q, q ≤ j' → y[q]? = some (if q < j' then x q else x (j' - (j - r + 1))) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      by_cases c : q ≤ j
      · rw [base q c, if_pos (by omega)]
      · have := period (fac x 0 r) v j' q (by rw [lv]; simp [fac]; omega) (by rw [← hy]; omega)
        rw [← hy, lv] at this
        rw [this, ih _ (by omega) (by omega), if_pos (by omega)]
        rcases hq.lt_or_eq with c' | rfl
        · rw [if_pos c', h.per q (by omega) c']
        · rw [if_neg (lt_irrefl _)]
  have e1 : y.take (j' + 1) = fac x 0 j' ++ [x (j' - (j - r + 1))] := by
    refine List.ext_getElem? fun q => ?_
    by_cases c : q < j' + 1
    · rw [List.getElem?_take_of_lt c, far q (by omega)]
      by_cases c' : q < j'
      · rw [if_pos c', List.getElem?_append_left (by simpa [fac] using c')]
        simp [fac, List.getElem?_range c']
      · obtain rfl : q = j' := by omega
        rw [if_neg c', List.getElem?_append_right (by simp [fac])]
        simp [fac]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [fac]; omega)]
  have h1 : Cp F y (fac x 0 j ++ [a]) := by
    have := Cp.cp (fac x 0 r) (fac x r j) a (x j) j' ha h.few
    rwa [← fac_append x (Nat.zero_le r) hrj] at this
  have h2 : ∀ u w : List A, Relation.ReflTransGen (Cp F) u (u ++ w) := by
    intro u w
    induction w using List.reverseRecOn with
    | nil => simpa using Relation.ReflTransGen.refl
    | append_singleton w _ ih => rw [← List.append_assoc]; exact .tail ih (.del _ _)
  have h3 := h2 (y.take (j' + 1)) (y.drop (j' + 1))
  rw [List.take_append_drop, e1] at h3
  exact Relation.TransGen.tail' h3 h1

/-- **All runs end if and only if there is no infinite word of this kind**, for every well-founded
order of the letters and every `F`. -/
theorem wf_iff [WellFoundedLT A] : WellFounded (Cp F) ↔ ∀ x, ¬ Live F x := by
  refine ⟨fun h x ⟨E, ⟨j0, hj0⟩, hE⟩ => ?_, fun h => ?_⟩
  · have key : ∀ w, ∀ j ∈ E, ∀ a, x j < a → w = fac x 0 j ++ [a] → False := by
      intro w
      induction w using h.transGen.induction with
      | _ w ih =>
        rintro j hj a ha rfl
        obtain ⟨j', hj', r, hq⟩ := hE j hj
        exact ih _ (step_of_Q hq ha) j' hj' _ hq.low rfl
    obtain ⟨j', hj', r, hq⟩ := hE j0 hj0
    exact key _ j' hj' _ hq.low rfl
  · rw [wellFounded_iff_isEmpty_descending_chain]
    exact ⟨fun ⟨f, hf⟩ => by
      obtain ⟨x, h1, -⟩ := run_live hf
      exact h x h1⟩

/-- **Termination by limits of copies.** If the parts that may be copied with `b` are closed under
factors, and `b` is rare in them, then all runs end. -/
theorem wf_of_rare [WellFoundedLT A] (fin : ∀ a : A, (Iic a).Finite) (hF : Rare F) :
    WellFounded (Cp F) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨x, h1, h2⟩ := run_live hf
  have low : ∀ i, ∀ c ∈ f i, ∃ a ∈ f 0, c ≤ a := fun i => by
    induction i with
    | zero => exact fun c hc => ⟨c, hc, le_rfl⟩
    | succ i ih =>
      intro c hc
      obtain ⟨a, ha, h⟩ := (hf i).letters c hc
      obtain ⟨a', ha', h'⟩ := ih a ha
      exact ⟨a', ha', h.trans h'⟩
  refine no_live hF x (((f 0).finite_toSet.biUnion fun a _ => fin a).subset ?_) h1
  rintro _ ⟨q, rfl⟩
  obtain ⟨i, hi⟩ := h2 q
  obtain ⟨a, ha, h⟩ := low i _ hi
  exact mem_biUnion ha h

/-- The first case: `t` contains `b` at most `k` times. Letters below `b` are not counted. -/
theorem count_wf [WellFoundedLT A] [DecidableEq A] (fin : ∀ a : A, (Iic a).Finite) (k : A → ℕ) :
    WellFounded (Cp fun (b : A) t => t.count b ≤ k b) := by
  refine wf_of_rare fin ⟨fun b u v w h => ?_, fun x b _ h => ?_⟩
  · simp only [List.count_append] at h; omega
  · by_contra inf
    obtain ⟨T, hT, Tf, Tc⟩ := Set.Infinite.exists_subset_ncard_eq inf (k b + 1)
    obtain ⟨N, hN⟩ := Tf.bddAbove
    have h1 := h (N + 1)
    have h2 : (fac x 0 (N + 1)).count b = ((Finset.range (N + 1)).filter fun i => x i = b).card := by
      simp only [fac, Nat.sub_zero, Nat.zero_add, List.count_eq_countP, List.countP_map]
      rw [List.countP_eq_length_filter, ← Multiset.coe_card, Finset.card_def]
      simp only [Function.comp_def, Finset.filter_val, Finset.range_val, Multiset.range,
        Multiset.filter_coe, Multiset.coe_card]
      rfl
    have h3 : T ⊆ ((Finset.range (N + 1)).filter fun i => x i = b : Finset ℕ) := fun i hi => by
      simpa using ⟨hN hi, hT hi⟩
    have h4 := ncard_le_ncard h3 (Finset.finite_toSet _)
    rw [ncard_coe_finset, Tc, ← h2] at h4
    omega

end LogicUnity.FoothillLimit


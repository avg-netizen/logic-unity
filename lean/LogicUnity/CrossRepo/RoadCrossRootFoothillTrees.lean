import LogicUnity.CrossRepo.RoadCrossRootFoothillLyndon

/-!
# What an endless run on trees leaves behind

Ordered trees with one kind of node are written as words over `ℕ`: the letters are the heights of
the nodes, from left to right; the parent of a letter is the last smaller letter before it. The last
leaf `a` falls away; or a part `t` that ends just before it is copied, every copy higher than
the one before by `δ`, where the first letter of the first new copy is smaller than `a`:

  `h t a → h t (t+δ) (t+2δ) …`.

`F δ t` says which parts may be copied with which raise; it is arbitrary. (For `δ = 0` and `t` the
tree at the parent of the leaf this is the hydra. For "the part up to an ancestor" let `F` demand
that the first letter of `t` is its only least one.)

* `wf_iff`: all runs end iff there is no live word.
* `top_of_live`: in a live word there is a place whose tail is greater than all later tails, where
  **each tail is measured from its own first letter** and the order is lexicographic.
* `live_of_top`: the converse, if the parts from that place on may be copied.
* `one_over`: plain trees, the leaf falls by one level, the copied part begins at the parent or
  just below it: there is a run without end.
-/

namespace LogicUnity.FoothillTrees
open Set LogicUnity.CrossRepo.RoadFootBack LogicUnity.FoothillLimit

/-- `n` copies of `t`, each higher than the one before by `δ`. -/
def rc (δ : ℕ) (t : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => t ++ (rc δ t n).map (· + δ)

theorem rc_len (δ t n) : (rc δ t n).length = n * t.length := by
  induction n with
  | zero => simp [rc]
  | succ n ih => simp [rc, ih]; ring

theorem rc_period (δ : ℕ) (g t : List ℕ) (n q : ℕ) (h1 : g.length + t.length ≤ q)
    (h2 : q < (g ++ rc δ t (n + 1)).length) :
    (g ++ rc δ t (n + 1))[q]? = ((g ++ rc δ t (n + 1))[q - t.length]?).map (· + δ) := by
  -- the copies from the second on are the copies up to the last but one, raised
  have key : ∀ n q, q < (rc δ t n).length → (rc δ t (n + 1))[q]? = (rc δ t n)[q]? := by
    intro n
    induction n with
    | zero => intro q hq; simp [rc] at hq
    | succ n ih =>
      intro q hq
      show (t ++ (rc δ t (n + 1)).map (· + δ))[q]? = (t ++ (rc δ t n).map (· + δ))[q]?
      by_cases c : q < t.length
      · rw [List.getElem?_append_left c, List.getElem?_append_left c]
      · rw [List.getElem?_append_right (not_lt.1 c), List.getElem?_append_right (not_lt.1 c),
          List.getElem?_map, List.getElem?_map, ih]
        simp [rc] at hq ⊢; omega
  have hl := rc_len δ t n
  have hl' := rc_len δ t (n + 1)
  have e : (n + 1) * t.length = n * t.length + t.length := by ring
  rw [List.length_append] at h2
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  have h3 : (rc δ t (n + 1))[q - g.length]? = ((rc δ t n)[q - g.length - t.length]?).map (· + δ) := by
    rw [rc, List.getElem?_append_right (by omega), List.getElem?_map]
  rw [h3, show q - t.length - g.length = q - g.length - t.length by omega, key n _ (by omega)]

/-- The steps. -/
inductive Cr (F : ℕ → List ℕ → Prop) : List ℕ → List ℕ → Prop
  | del (u a) : Cr F u (u ++ [a])
  | cp (h t : List ℕ) (v a δ n : ℕ) : v + δ < a → F δ (v :: t) →
      Cr F (h ++ rc δ (v :: t) (n + 2)) (h ++ (v :: t) ++ [a])

variable {F : ℕ → List ℕ → Prop}

theorem rc_two (δ v t n) : rc δ (v :: t) (n + 2) =
    (v :: t) ++ ((v + δ) :: ((t ++ (rc δ (v :: t) n).map (· + δ)).map (· + δ))) := by simp [rc]

theorem Cr.ne {y w : List ℕ} (h : Cr F y w) : 0 < w.length := by cases h <;> simp
theorem Cr.keep {y w : List ℕ} (h : Cr F y w) {p : ℕ} (hp : p + 1 < w.length) : y[p]? = w[p]? := by
  cases h with
  | del u a => rw [List.getElem?_append_left (by simpa using hp)]
  | cp h t v a δ n _ _ =>
    have hp' : p < (h ++ v :: t).length := by simp at hp ⊢; omega
    rw [rc_two, ← List.append_assoc h (v :: t) _, List.getElem?_append_left hp',
      List.getElem?_append_left hp']
theorem Cr.last {y w : List ℕ} (h : Cr F y w) (hl : w.length ≤ y.length) :
    ∃ h' t v a δ n, v + δ < a ∧ F δ (v :: t) ∧ w = h' ++ (v :: t) ++ [a] ∧
      y = h' ++ rc δ (v :: t) (n + 2) := by
  cases h with
  | del u a => simp at hl
  | cp h t v a δ n h1 h2 => exact ⟨h, t, v, a, δ, n, h1, h2, rfl, rfl⟩
theorem Cr.fall {y w : List ℕ} (h : Cr F y w) {p : ℕ} (hp : w.length = p + 1) (hl : p < y.length) :
    ∃ b a, y[p]? = some b ∧ w[p]? = some a ∧ b < a := by
  obtain ⟨g, t, v, a, δ, n, h1, -, rfl, rfl⟩ := h.last (by omega)
  have hp' : p = (g ++ v :: t).length := by simp at hp ⊢; omega
  refine ⟨v + δ, a, ?_, ?_, h1⟩
  · rw [rc_two, ← List.append_assoc, List.getElem?_append_right (by omega), hp']; simp
  · rw [List.getElem?_append_right (by omega), hp']; simp

/-- `j < j'` are consecutive last visits of the word `x`: the part from `r` to `j` was copied with
raise `δ`. -/
structure Q (F : ℕ → List ℕ → Prop) (x : ℕ → ℕ) (δ r j j' : ℕ) : Prop where
  rj : r < j
  jj : j < j'
  few : F δ (fac x r j)
  per : ∀ p, j ≤ p → p < j' → x p = x (p - (j - r)) + δ
  low : x j' < x (j' - (j - r)) + δ

def Live (F : ℕ → List ℕ → Prop) (x : ℕ → ℕ) : Prop :=
  ∃ E : Set ℕ, E.Nonempty ∧ ∀ j ∈ E, ∃ j' ∈ E, ∃ δ r, Q F x δ r j j'

section
variable {f : ℕ → List ℕ} (hf : ∀ i, Cr F (f (i + 1)) (f i))
include hf
theorem settle (L : ℕ) : ∃ I, ∃ a : ℕ, ∀ i ≥ I, (f i)[L]? = some a := by
  have one : ∀ L I, (∀ i ≥ I, L < (f i).length) → ∃ I, ∃ a : ℕ, ∀ i ≥ I, (f i)[L]? = some a := by
    intro L I hI
    obtain ⟨a, ⟨J, hJ, ha⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ))
      {a | ∃ i ≥ I, (f i)[L]? = some a} ⟨_, I, le_rfl, List.getElem?_eq_getElem (hI I le_rfl)⟩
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
theorem run_live : ∃ x : ℕ → ℕ, Live F x := by
  choose G x hx using settle hf
  have far : ∀ n, ∃ I, ∀ i ≥ I, n < (f i).length := fun n => ⟨G n, fun i hi => by
    by_contra q
    have := hx n i hi; rw [List.getElem?_eq_none (not_lt.1 q)] at this; cases this⟩
  have stay : ∀ i p, (∀ i' ≥ i, p + 1 < (f i').length) → ∀ i' ≥ i, (f i')[p]? = some (x p) := by
    intro i p h
    have c : ∀ i' ≥ i, (f i')[p]? = (f i)[p]? := fun i' hi' => by
      induction i', hi' using Nat.le_induction with
      | base => rfl
      | succ i' hi' im => rw [(hf i').keep (h i' hi'), im]
    intro i' hi'
    rw [c i' hi', ← c (max i (G p)) (le_max_left _ _), hx p _ (le_max_right _ _)]
  refine ⟨x, {j | ∃ i, (f i).length = j + 1 ∧ ∀ i' > i, j + 1 < (f i').length}, ?_, ?_⟩
  · obtain ⟨i0, -, -, h⟩ := last_min far 0
    have := (hf i0).ne
    exact ⟨(f i0).length - 1, i0, by omega, fun i' hi' => by have := h i' hi'; omega⟩
  · rintro j ⟨i, h1, h2⟩
    obtain ⟨g, t, v, a, δ, n, ba, few, e1, e2⟩ := (hf i).last (by have := h2 (i + 1) (by omega); omega)
    have lj : g.length + (v :: t).length = j := by rw [e1] at h1; simp at h1 ⊢; omega
    have lt0 : 0 < (v :: t).length := by simp
    obtain ⟨i0, h0, h3, h4⟩ := last_min far (i + 1)
    have h5 := h2 i0 (by omega)
    obtain ⟨j', hj'⟩ : ∃ j', (f i0).length = j' + 1 := ⟨(f i0).length - 1, by omega⟩
    rw [hj'] at h3 h4
    have xs : ∀ p < j', (f (i + 1))[p]? = some (x p) := fun p hp =>
      stay (i + 1) p (fun i' hi' => by have := h3 i' hi'; omega) _ le_rfl
    have per : ∀ q, j ≤ q → q ≤ j' → (f (i + 1))[q]? = some (x (q - (j - g.length)) + δ) := by
      intro q q1 q2
      have := rc_period δ g (v :: t) (n + 1) q (by omega)
        (by rw [← e2]; have := h3 _ le_rfl; omega)
      rw [e2, this, ← e2, xs _ (by omega), show (v :: t).length = j - g.length by omega]
      rfl
    have xg : ∀ q, q < (v :: t).length → (v :: t)[q]? = some (x (g.length + q)) := fun q hq => by
      have := xs (g.length + q) (by omega)
      rw [e2, rc_two, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hq] at this
      exact this
    refine ⟨j', ⟨i0, hj', h4⟩, δ, g.length, by omega, by omega, ?_, fun q q1 q2 => ?_, ?_⟩
    · have : fac x g.length j = v :: t := by
        refine List.ext_getElem? fun i => ?_
        by_cases c : i < (v :: t).length
        · rw [xg i c]; simp [fac, List.getElem?_range (show i < j - g.length by omega)]
        · rw [List.getElem?_eq_none (by simp only [fac, List.length_map, List.length_range]; omega),
            List.getElem?_eq_none (by omega)]
      rw [this]; exact few
    · have := per q q1 q2.le
      rw [xs q q2] at this; exact Option.some.inj this
    · have down : ∀ i' ≥ i + 1, ∀ c, (f i')[j']? = some c → c ≤ x (j' - (j - g.length)) + δ := by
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

theorem step_of_Q {x : ℕ → ℕ} {δ r j j' : ℕ} (h : Q F x δ r j j') {a : ℕ} (ha : x j < a) :
    Relation.TransGen (Cr F) (fac x 0 j' ++ [x (j' - (j - r)) + δ]) (fac x 0 j ++ [a]) := by
  have hrj := h.rj
  have hjj := h.jj
  obtain ⟨t, ht⟩ : ∃ t, fac x r j = x r :: t := by
    refine ⟨(fac x r j).tail, ?_⟩
    have : (fac x r j)[0]? = some (x r) := by simp [fac, List.getElem?_range (show 0 < j - r by omega)]
    cases hh : fac x r j with
    | nil => rw [hh] at this; simp at this
    | cons c l => rw [hh] at this; simp at this; simp [this]
  have lv : (fac x r j).length = j - r := by simp [fac]
  have l0 : (fac x 0 r).length = r := by simp [fac]
  set y := fac x 0 r ++ rc δ (fac x r j) (j' + 2) with hy
  have ly : j' < y.length := by
    rw [hy, List.length_append, rc_len, lv]
    have : (j' + 2) * 1 ≤ (j' + 2) * (j - r) := Nat.mul_le_mul_left _ (by omega)
    omega
  have base : ∀ q < j, y[q]? = some (x q) := by
    intro q hq
    have e : y = fac x 0 j ++ (rc δ (fac x r j) (j' + 1)).map (· + δ) := by
      rw [hy, rc, ← List.append_assoc, ← fac_append x (Nat.zero_le r) hrj.le]
    rw [e, List.getElem?_append_left (by simp [fac]; omega)]
    simp [fac, List.getElem?_range (show q < j by omega)]
  have far : ∀ q, q ≤ j' → y[q]? = some (if q < j' then x q else x (j' - (j - r)) + δ) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      by_cases c : q < j
      · rw [base q c, if_pos (by omega)]
      · have := rc_period δ (fac x 0 r) (fac x r j) (j' + 1) q (by omega) (by rw [← hy]; omega)
        rw [← hy, lv] at this
        rw [this, ih _ (by omega) (by omega), if_pos (by omega)]
        rcases hq.lt_or_eq with c' | rfl
        · rw [if_pos c', h.per q (by omega) c']; rfl
        · rw [if_neg (lt_irrefl _)]; rfl
  have e1 : y.take (j' + 1) = fac x 0 j' ++ [x (j' - (j - r)) + δ] := by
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
  have h1 : Cr F y (fac x 0 j ++ [a]) := by
    have hx : x j = x r + δ := by
      have := h.per j le_rfl hjj
      rwa [show j - (j - r) = r by omega] at this
    have := Cr.cp (F := F) (fac x 0 r) t (x r) a δ j' (by omega) (ht ▸ h.few)
    rwa [← ht, ← fac_append x (Nat.zero_le r) hrj.le] at this
  have h2 : ∀ u w : List ℕ, Relation.ReflTransGen (Cr F) u (u ++ w) := by
    intro u w
    induction w using List.reverseRecOn with
    | nil => simpa using Relation.ReflTransGen.refl
    | append_singleton w _ ih => rw [← List.append_assoc]; exact .tail ih (.del _ _)
  have h3 := h2 (y.take (j' + 1)) (y.drop (j' + 1))
  rw [List.take_append_drop, e1] at h3
  exact Relation.TransGen.tail' h3 h1

/-- **All runs end if and only if there is no live word.** -/
theorem wf_iff : WellFounded (Cr F) ↔ ∀ x, ¬ Live F x := by
  refine ⟨fun h x ⟨E, ⟨j0, hj0⟩, hE⟩ => ?_, fun h => ?_⟩
  · have key : ∀ w, ∀ j ∈ E, ∀ a, x j < a → w = fac x 0 j ++ [a] → False := by
      intro w
      induction w using h.transGen.induction with
      | _ w ih =>
        rintro j hj a ha rfl
        obtain ⟨j', hj', δ, r, hq⟩ := hE j hj
        exact ih _ (step_of_Q hq ha) j' hj' _ hq.low rfl
    exact key _ j0 hj0 _ (Nat.lt_succ_self _) rfl
  · rw [wellFounded_iff_isEmpty_descending_chain]
    exact ⟨fun ⟨f, hf⟩ => by
      obtain ⟨x, h1⟩ := run_live hf
      exact h x h1⟩

/-! ### The law -/

/-- The tail of `x` from the place `p` on, measured from its first letter. -/
def rt (x : ℕ → ℕ) (p : ℕ) : Lex (ℕ → ℤ) := toLex fun u => (x (p + u) : ℤ) - x p

theorem rt_lt {x : ℕ → ℕ} {i k : ℕ} : rt x i < rt x k ↔
    ∃ n, (∀ u < n, (x (i + u) : ℤ) - x i = x (k + u) - x k) ∧ (x (i + n) : ℤ) - x i < x (k + n) - x k :=
  Iff.rfl

theorem rt_of_Q {x : ℕ → ℕ} {δ r j j' : ℕ} (h : Q F x δ r j j') {p : ℕ} (h1 : j ≤ p) (h2 : p < j') :
    rt x p < rt x (p - (j - r)) := by
  have hrj := h.rj
  have e := h.per p h1 h2
  refine rt_lt.2 ⟨j' - p, fun u hu => ?_, ?_⟩
  · have := h.per (p + u) (by omega) (by omega)
    rw [show p + u - (j - r) = p - (j - r) + u by omega] at this
    omega
  · have := h.low
    rw [show j' - (j - r) = p - (j - r) + (j' - p) by omega] at this
    rw [show p + (j' - p) = j' by omega]
    omega

/-- **In a live word there is a place whose tail is greater than all later tails**, each tail
measured from its own first letter. -/
theorem top_of_live {x : ℕ → ℕ} (h : Live F x) : ∃ s, ∀ p, s < p → rt x p < rt x s := by
  obtain ⟨E0, ⟨j0, hj0⟩, hE⟩ := h
  choose! f f1 d g g1 using hE
  have mem : ∀ m, f^[m] j0 ∈ E0 := fun m => by
    induction m with
    | zero => exact hj0
    | succ m ih => rw [Function.iterate_succ_apply']; exact f1 _ ih
  have H : ∀ m, Q F x (d (f^[m] j0)) (g (f^[m] j0)) (f^[m] j0) (f^[m + 1] j0) := fun m => by
    simpa only [Function.iterate_succ_apply'] using g1 _ (mem m)
  have mono : StrictMono fun m => f^[m] j0 := strictMono_nat_of_lt_succ fun m => (H m).jj
  have low : ∀ p, j0 ≤ p → ∃ i < j0, rt x p < rt x i := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      obtain ⟨m, h1, h2⟩ : ∃ m, f^[m] j0 ≤ p ∧ p < f^[m + 1] j0 := by
        have ex : ∃ m, p < f^[m] j0 := ⟨p + 1, (Nat.lt_succ_self p).trans_le (mono.le_apply)⟩
        classical
        have a := Nat.find_spec ex
        have c : Nat.find ex ≠ 0 := by
          intro h; rw [h] at a; exact absurd hp (not_le.2 a)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero c
        exact ⟨m, not_lt.1 (Nat.find_min ex (by omega)), by rw [hm] at a; exact a⟩
      have hlt := rt_of_Q (H m) h1 h2
      have hr := (H m).rj
      by_cases q : p - (f^[m] j0 - g (f^[m] j0)) < j0
      · exact ⟨_, q, hlt⟩
      · obtain ⟨i, h3, h4⟩ := ih _ (by omega) (not_lt.1 q)
        exact ⟨i, h3, hlt.trans h4⟩
  have hj : 0 < j0 := lt_of_le_of_lt (Nat.zero_le _) (H 0).rj
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.range j0)
    (fun i => toLex (rt x i, i)) ⟨0, by simpa using hj⟩
  have first : ∀ i < j0, rt x i < rt x s ∨ rt x i = rt x s ∧ i ≤ s := fun i hi =>
    Prod.Lex.toLex_le_toLex.1 (hmax i (by simpa using hi))
  refine ⟨s, fun p hp => ?_⟩
  by_cases c : p < j0
  · rcases first _ c with h | h
    · exact h
    · omega
  · obtain ⟨i, h1, h2⟩ := low _ (not_lt.1 c)
    rcases first i h1 with h | h
    · exact h2.trans h
    · exact h2.trans_eq h.1

/-- **The converse.** If late tails are smaller than the tail from `s`, no late letter lies below
`x s`, and the parts from `s` on may be copied, then `x` is live. -/
theorem live_of_top {x : ℕ → ℕ} {s N : ℕ} (hN : s < N) (h : ∀ p, N ≤ p → rt x p < rt x s)
    (up : ∀ p, N ≤ p → x s ≤ x p) (hF : ∀ j, N ≤ j → F (x j - x s) (fac x s j)) : Live F x := by
  refine ⟨{j | N ≤ j}, ⟨N, le_refl N⟩, fun j hj => ?_⟩
  have hj : N ≤ j := hj
  obtain ⟨n, h1, h2⟩ := rt_lt.1 (h j hj)
  have h3 := up j hj
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at h2
    · exact h
  refine ⟨j + n, (by show N ≤ _; omega), x j - x s, s, by omega, by omega, hF j hj,
    fun p h4 h5 => ?_, ?_⟩
  · have := h1 (p - j) (by omega)
    rw [show j + (p - j) = p by omega] at this
    rw [show p - (j - s) = s + (p - j) by omega]; omega
  · rw [show j + n - (j - s) = s + n by omega]; omega

/-- **One node further than the hydra.** The part that begins at the node below the parent of the
last leaf is copied, and the leaf falls by one level: `0 1 … 1 2` has a run without end. -/
theorem one_over : ¬ WellFounded (Cr fun δ t => δ = 1 ∧ ∃ k, t = 0 :: List.replicate (k + 1) 1) := by
  intro w
  refine wf_iff.1 w (fun i => if i = 0 then 0 else 1) (live_of_top (s := 0) (N := 2) (by omega)
    (fun p hp => ?_) (fun p _ => by simp) fun j hj => ⟨by simp; omega, j - 2, ?_⟩)
  · exact rt_lt.2 ⟨1, fun u hu => by obtain rfl : u = 0 := by omega
                                     simp, by simp; omega⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    simp only [fac, Nat.sub_zero, Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp [List.eq_replicate_iff]

end LogicUnity.FoothillTrees

#print axioms LogicUnity.FoothillTrees.wf_iff
#print axioms LogicUnity.FoothillTrees.top_of_live
#print axioms LogicUnity.FoothillTrees.live_of_top
#print axioms LogicUnity.FoothillTrees.one_over

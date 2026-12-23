import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinCopy

/-!
# What the new relations mean, and that they are needed

* `mark_iff`: the marks are the indecomposable points above 1 that are no seeds and are closed under products with smaller marks. `next_iff`: `Next` is
  "the first mark after x". `tim_value`: `Tim` is the product of ordinals at almost all samples.
* `next_needed`: without `Next` the remaining facts are kept by a map that is no shift. `tim_needed`: the same without `Tim`.
* `open_next`: if a pattern does not decide whether its first mark is the next one after 1, there may be no least copy, although it satisfies all other
  conditions.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val val_lt Nm nf nlt ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-! ### Meaning -/

theorem pow_pos_ne (j : ℕ) : (pow r h j : (plus r h).Iter I) ≠ pt r h [] := ind_ne r h (ind_pt r h _)

theorem pow_open (j : ℕ) : ¬ Closed r h (pow r h j : (plus r h).Iter I) := by
  intro c
  have one : pt r h [((none, []) : Nm I)] < pow r h j := (qp_strict r h) (Nat.succ_pos j)
  have := c j _ one
  rw [mul_one'] at this
  exact lt_irrefl _ this

/-- **The marks without the numbers j.** -/
theorem mark_iff (y : (plus r h).Iter I) :
    Mark r h y ↔ Ind r h y ∧ ¬ Closed r h y ∧ ∀ m < y, Mark r h m → ∀ p < y, ∀ q, Tim r h p m q → q < y := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨ind_pt r h _, pow_open r h k, ?_⟩
    rintro m hm ⟨j, rfl⟩ p hp q hq
    have hq := (tim_pow r h j p q).mp hq
    subst hq
    have jk : j < k := Nat.succ_lt_succ_iff.mp ((qp_strict r h).lt_iff_lt.mp (show qp r h (j+1) < (qp r h (k+1) : (plus r h).Iter I) from hm))
    by_cases z : p = pt r h []
    · rw [z, mul_zero']; exact (ind_pt r h _).1
    obtain ⟨t, a1, -, a3⟩ := head_sample r h z
    rw [a3]
    obtain ⟨s, g⟩ := fine_nonempty r h (supp [t])
    have o := over_supp [t] List.mem_cons_self
    have ok : Over (supp [t]) ((none, [k]) : Nm I) := fun i hi => absurd hi (by simp)
    have l := (one_lt r h g o ok).mp (a1.trans_lt hp)
    have e : ex s ((none, [k]) : Nm I) = W k := by simp [ex, val]
    refine (one_lt r h g (show Over _ (t.1, t.2 ++ [j]) from o) ok).mpr ?_
    rw [ex_mul, e]; rw [e] at l
    exact MainMeasCalc.W_principal k l (MainMeasCalc.W_strict jk)
  · rintro ⟨i, nc, H⟩
    obtain ⟨⟨o, l⟩, rfl⟩ := (ind_iff r h y).mp i
    rcases List.eq_nil_or_concat l with rfl | ⟨l, j, e0⟩
    · exact absurd (closed_base r h o) nc
    rw [List.concat_eq_append] at e0
    subst e0
    by_contra nm
    have e : imul r h j (pt r h [(o, l)]) = pt r h [(o, l ++ [j])] := imul_pt r h j o l
    have lt : pt r h [(o, l)] < pt r h [(o, l ++ [j])] := e ▸ lt_mul r h j (ind_ne r h (ind_pt r h _))
    have le : pow r h j ≤ pt r h [(o, l ++ [j])] := by
      rw [← e, ← mul_one']
      refine mul_mono r h j (not_lt.mp fun c => ?_)
      obtain ⟨s, g⟩ := fine_nonempty r h (supp [((o, l) : Nm I)])
      have := (one_lt r h g (over_supp _ List.mem_cons_self) (fun i hi => absurd hi (by simp))).mp c
      simp [ex, val] at this
    refine lt_irrefl _ (H _ (lt_of_le_of_ne le fun e => nm ⟨j, e.symm⟩) ⟨j, rfl⟩ _ lt _ ((tim_pow r h j _ _).mpr e))

/-- `Next x y`: x is 1 or a mark, and y is the first mark after x. -/
theorem next_iff (x y : (plus r h).Iter I) :
    Next r h x y ↔ (x = pt r h [(none, [])] ∨ Mark r h x) ∧ Mark r h y ∧ x < y ∧ ∀ z, Mark r h z → x < z → y ≤ z := by
  have S := qp_strict r h (I := I)
  constructor
  · rintro ⟨v, rfl, rfl⟩
    refine ⟨?_, ⟨v, rfl⟩, S (Nat.lt_succ_self v), ?_⟩
    · cases v with
      | zero => exact .inl rfl
      | succ v => exact .inr ⟨v, rfl⟩
    · rintro z ⟨k, rfl⟩ l
      have : v < k + 1 := S.lt_iff_lt.mp (show qp r h v < qp r h (k+1) from l)
      exact S.monotone (show v + 1 ≤ k + 1 from this)
  · rintro ⟨hx, ⟨k, rfl⟩, l, H⟩
    obtain ⟨v, rfl⟩ : ∃ v, x = qp r h v := hx.elim (fun e => ⟨0, e⟩) fun ⟨j, e⟩ => ⟨j+1, e⟩
    have a : v < k + 1 := S.lt_iff_lt.mp (show qp r h v < qp r h (k+1) from l)
    have b : k + 1 ≤ v + 1 := S.le_iff_le.mp (show qp r h (k+1) ≤ qp r h (v+1) from H _ ⟨v, rfl⟩ (S (Nat.lt_succ_self v)))
    exact ⟨v, rfl, congrArg (qp r h) (show k + 1 = v + 1 by omega)⟩

/-- At almost all samples `Tim` is the product of ordinals. -/
theorem tim_value {p m q : (plus r h).Iter I} (H : Tim r h p m q) :
    (plus r h).ae {s | ((plus r h).nm q s : Ordinal.{u}) = (plus r h).nm p s * (plus r h).nm m s} := by
  obtain ⟨j, rfl, rfl⟩ := H
  obtain ⟨L, rfl⟩ := all_named r h p
  refine AE.mono (AE.inter (imul_ev r h j L) (AE.inter (nm_ev r h L) (nm_ev r h [(none, [j])]))) fun s m => ?_
  have m1 : ((plus r h).nm (imul r h j (pt r h L)) s : Ordinal.{u}) = ev s L * ω ^ W j := m.1
  have m2 : ((plus r h).nm (pt r h L) s : Ordinal.{u}) = ev s L := m.2.1
  have m3 : ((plus r h).nm (pow r h j) s : Ordinal.{u}) = ev s [((none, [j]) : Nm I)] := m.2.2
  rw [mem_setOf_eq, m1, m2, m3]
  simp [ev, term, val]

/-! ### Maps that are no shifts -/

/-- `tmap_mul_at` with two numbers. -/
theorem tmap_mul_two {J : Type v} [LinearOrder J] {τ : Nm I → Nm J} (hτ : ∀ a b, nlt (τ a) (τ b) = nlt a b) (j j' : ℕ)
    (happ : ∀ o l, τ (o, l ++ [j]) = ((τ (o, l)).1, (τ (o, l)).2 ++ [j'])) (p : (plus r h).Iter I) :
    tmap r h τ (imul r h j p) = imul r h j' (tmap r h τ p) := by
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm]
  have d := ((nrm_iff _).mp (nrm_idem L)).2
  generalize nrm L = N at d ⊢
  cases N with
  | nil => rw [imul_nil, tmap_pt r h hτ, List.map_nil, imul_nil]
  | cons t N =>
    obtain ⟨o, l⟩ := t
    have d' : Down nlt (((o, l) :: N).map τ) := by
      refine List.pairwise_map.mpr (d.imp fun {a b} hab => ?_)
      rw [hτ]; exact hab
    rw [imul_head r h j o l N d, tmap_pt r h hτ, tmap_pt r h hτ, List.map_cons, List.map_nil, happ]
    rw [List.map_cons] at d' ⊢
    exact (imul_head r h j' _ _ _ d').symm

/-- A map of terms that keeps their order and the exponents 0 keeps the facts of the kinds 0 to 4. -/
theorem tmap_low {τ : Nm I → Nm I} (hτ : ∀ a b, nlt (τ a) (τ b) = nlt a b) (h0 : ∀ o, τ (o, []) = (o, [])) {n : ℕ} (x : Fin n → (plus r h).Iter I) :
    Alk r h r h (fun _ => False) x (tmap r h τ ∘ x) := by
  have T := tmap_pt r h hτ
  set g := tmap r h τ
  have mono : StrictMono g := tmap_strict r h hτ
  have add : ∀ p q, g (iadd r h p q) = iadd r h (g p) (g q) := tmap_add r h hτ
  have base (o : Option I) : g (pt r h [(o, [])]) = pt r h [(o, [])] := by rw [T, List.map_cons, h0]; rfl
  have zero : g (pt r h []) = pt r h [] := T _
  rintro ((⟨a, b⟩ | ⟨a, b, c⟩ | a | a) | a | ⟨j, a, b⟩) hN
  · exact mono.lt_iff_lt.symm
  · change iadd r h (x a) (x b) = x c ↔ iadd r h (g (x a)) (g (x b)) = g (x c)
    rw [← add, mono.injective.eq_iff]
  · change Closed r h (x a) ↔ Closed r h (g (x a))
    constructor
    · intro c
      rcases closed_cases r h c with e | ⟨o, e⟩
      · rw [e, zero]; exact closed_zero r h
      · rw [e, base]; exact closed_base r h o
    · intro c
      rcases closed_cases r h c with e | ⟨o, e⟩
      · rw [mono.injective (e.trans zero.symm)]; exact closed_zero r h
      · rw [mono.injective (e.trans (base o).symm)]; exact closed_base r h o
  · change x a = _ ↔ g (x a) = _
    rw [← base none, mono.injective.eq_iff, base]
  · change Ind r h (x a) ↔ Ind r h (g (x a))
    constructor
    · intro i
      obtain ⟨t, e⟩ := (ind_iff r h _).mp i
      rw [e, show g (pt r h [t]) = pt r h [τ t] from T _]
      exact ind_pt r h _
    · rintro ⟨i1, i2⟩
      refine ⟨mono.lt_iff_lt.mp (zero.le.trans_lt i1), fun q hq q' hq' => mono.lt_iff_lt.mp ?_⟩
      rw [add]; exact i2 _ (mono hq) _ (mono hq')
  · exact hN.elim

/-- **Without `Next` there is no recovery**: a map that is no shift keeps all other facts, true or false. It moves ω^(ω^j) to ω^(ω^(j+1)). -/
theorem next_needed (I : Type v) [LinearOrder I] : ∃ g : (plus r h).Iter I → (plus r h).Iter I,
    (∀ (n : ℕ) (x : Fin n → (plus r h).Iter I) (c : Cd) (hc : In n c), c.1 < 7 → (yh r h x c hc ↔ yh r h (g ∘ x) c hc)) ∧
      ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have hτ := raise_nlt (I := I)
  have T := tmap_pt r h hτ
  have mono := tmap_strict r h hτ
  have mul (j : ℕ) := tmap_mul_two r h hτ j (j+1) (fun o l => by simp [MainMeasSum.raise])
  have pw (j : ℕ) : tmap r h MainMeasSum.raise (pow r h j : (plus r h).Iter I) = pow r h (j+1) := T _
  -- no point goes to ω
  have low (p : (plus r h).Iter I) (j : ℕ) (e : tmap r h MainMeasSum.raise p = pow r h j) : ∃ i, j = i + 1 ∧ p = pow r h i := by
    cases j with
    | succ i => exact ⟨i, rfl, mono.injective (e.trans (pw i).symm)⟩
    | zero =>
      exfalso
      have one : tmap r h MainMeasSum.raise (pt r h [((none, []) : Nm I)]) = pt r h [(none, [])] := T _
      have a : pt r h [((none, []) : Nm I)] < p := mono.lt_iff_lt.mp (by rw [one, e]; exact (qp_strict r h) Nat.one_pos)
      have b : p < pow r h 0 := mono.lt_iff_lt.mp (by rw [e, pw]; exact (qp_strict r h) (show 1 < 2 by norm_num))
      -- p lies between 1 and ω, so p is a sum of ones, and its image is p
      have i : Ind r h p := by
        have := (tmap_low r h hτ (fun _ => rfl) (fun _ : Fin 1 => p) (.ind 0) trivial).mpr (show Ind r h (tmap r h MainMeasSum.raise p) by rw [e]; exact ind_pt r h _)
        exact this
      obtain ⟨t, rfl⟩ := (ind_iff r h p).mp i
      obtain ⟨s, g⟩ := fine_nonempty r h (supp [t])
      have o := over_supp [t] List.mem_cons_self
      have oo (l : List ℕ) : Over (supp [t]) ((none, l) : Nm I) := fun i hi => absurd hi (by simp)
      have a := (one_lt r h g (oo _) o).mp a
      have b := (one_lt r h g o (oo _)).mp b
      simp only [ex, val, add_zero, W, pow_zero] at a b
      exact absurd (Order.lt_one_iff.mp b) a.ne'
  refine ⟨tmap r h MainMeasSum.raise, fun n x c hc l => ?_, ?_⟩
  · by_cases l5 : c.1 < 5
    · rw [yh_low r h _ hc l5, yh_low r h _ hc l5]; exact tmap_low r h hτ (fun _ => rfl) x _ (in_low hc l5)
    by_cases l6 : c.1 = 5
    · rw [yh_tim r h _ hc l6, yh_tim r h _ hc l6]
      constructor
      · rintro ⟨j, e1, e2⟩
        exact ⟨j+1, by rw [Function.comp, e1, pw], by rw [Function.comp, Function.comp, ← mul, e2]⟩
      · rintro ⟨j, e1, e2⟩
        obtain ⟨i, rfl, e⟩ := low _ j e1
        refine ⟨i, e, mono.injective ?_⟩
        rw [mul]; exact e2
    · have l7 : c.1 = 6 := by omega
      rw [yh_mark r h _ hc l7, yh_mark r h _ hc l7]
      constructor
      · rintro ⟨j, e⟩; exact ⟨j+1, by rw [Function.comp, e, pw]⟩
      · rintro ⟨j, e⟩
        obtain ⟨i, -, e⟩ := low _ j e
        exact ⟨i, e⟩
  · intro σ hσ e
    have e := congrFun e (pow r h 0)
    rw [pw, show (plus r h).ext hσ (pow r h 0) = pow r h 0 from ext_name r h hσ _] at e
    have := pow_inj r h (i := 1) (j := 0) e
    exact absurd this one_ne_zero

/-- The exponents over seeds are raised, the constants stay. -/
def up (t : Nm I) : Nm I := (t.1, if t.1.isSome then t.2.map (· + 1) else t.2)

theorem up_nlt (a b : Nm I) : nlt (up a) (up b) = nlt a b := by
  have H := raise_nlt a b
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b
  · rfl
  · rfl
  · rfl
  · exact H

/-- **Without `Tim` there is no recovery**: a map that is no shift keeps all other facts, true or false. It fixes all constants and all seeds. -/
theorem tim_needed (I : Type v) [LinearOrder I] [Nonempty I] : ∃ g : (plus r h).Iter I → (plus r h).Iter I,
    (∀ (n : ℕ) (x : Fin n → (plus r h).Iter I) (c : Cd) (hc : In n c), c.1 ≠ 5 → (yh r h x c hc ↔ yh r h (g ∘ x) c hc)) ∧
      ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have hτ := up_nlt (I := I)
  have T := tmap_pt r h hτ
  have mono := tmap_strict r h hτ
  have h0 (o : Option I) : up (o, []) = (o, []) := by cases o <;> rfl
  have fx (v : ℕ) (p : (plus r h).Iter I) : p = qp r h v ↔ tmap r h up p = qp r h v := by
    have : tmap r h up (qp r h v : (plus r h).Iter I) = qp r h v := by cases v <;> exact T _
    conv_rhs => rw [← this]
    exact mono.injective.eq_iff.symm
  refine ⟨tmap r h up, fun n x c hc l => ?_, ?_⟩
  · by_cases l5 : c.1 < 5
    · rw [yh_low r h _ hc l5, yh_low r h _ hc l5]; exact tmap_low r h hτ h0 x _ (in_low hc l5)
    unfold yh
    rw [if_neg l5, if_neg l, if_neg l5, if_neg l]
    split_ifs
    · exact exists_congr fun j => fx (j+1) _
    · exact exists_congr fun j => and_congr (fx j _) (fx (j+1) _)
  · intro σ hσ e
    let i : I := Classical.arbitrary I
    -- the seed is fixed, so σ i = i, and then the product with ω would be fixed
    have e1 := congrFun e (pt r h [(some i, [])])
    have e2 := congrFun e (pt r h [(some i, [0])])
    rw [T, ext_name] at e1 e2
    have e1 := (pt_eq_iff r h _ _).mp e1
    have e2 := (pt_eq_iff r h _ _).mp e2
    have e2 : [((some i, [1]) : Nm I)] = [(some (σ i), [0])] := e2
    simp at e2

/-! ### An open "next" -/

/-- The points 1, m, s, b with 1 < m < s < b, all indecomposable, m a mark, s closed, and s·m ≠ b. Whether m is the next mark after 1 is left open. -/
def opn : Dat := (4, [((3, 0, 0, 0), true), ((4, 0, 0, 0), true), ((4, 1, 1, 1), true), ((4, 2, 2, 2), true), ((4, 3, 3, 3), true),
  ((0, 0, 1, 0), true), ((0, 0, 2, 0), true), ((0, 0, 3, 0), true), ((0, 1, 2, 0), true), ((0, 1, 3, 0), true), ((0, 2, 3, 0), true),
  ((0, 1, 0, 0), false), ((0, 2, 0, 0), false), ((0, 3, 0, 0), false), ((0, 2, 1, 0), false), ((0, 3, 1, 0), false), ((0, 3, 2, 0), false),
  ((6, 1, 1, 1), true), ((2, 2, 2, 2), true), ((5, 2, 1, 3), false)])

/-- The pattern with the question decided, by the sign c. -/
def shut (c : Bool) : Dat := (4, ((7, 0, 1, 1), c) :: opn.2)

theorem opn_cond : IsFull opn ∧ ((3, 0, 0, 0), true) ∈ opn.2 ∧ (∀ f ∈ opn.2, Ok opn f) ∧ ¬ Good opn ∧ Good (shut true) ∧ Good (shut false) := by
  decide +kernel

/-- A tuple 1 < m < s < b as wanted is a copy. -/
theorem opn_copy {j k : ℕ} (i : I) (ne : j ≠ k) : CopY r h opn (![pt r h [(none, [])], pow r h j, pt r h [(some i, [])], pt r h [(some i, [k])]] : Fin 4 → (plus r h).Iter I) := by
  have l1 : pt r h [((none, []) : Nm I)] < pow r h j := (qp_strict r h) (Nat.succ_pos j)
  have l2 : pow r h j < pt r h [((some i, []) : Nm I)] := by
    rw [pow, ← cmp_iff]; rfl
  have l3 : pt r h [((some i, []) : Nm I)] < pt r h [(some i, [k])] := by
    have := lt_mul r h k (ind_ne r h (ind_pt r h ((some i, []) : Nm I)))
    rwa [imul_pt] at this
  have a := l1.trans l2
  have b := l2.trans l3
  have c := a.trans l3
  intro f hf hc
  simp only [opn, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true rfl rfl
  · exact iff_of_true (ind_pt r h _) rfl
  · exact iff_of_true (ind_pt r h _) rfl
  · exact iff_of_true (ind_pt r h _) rfl
  · exact iff_of_true (ind_pt r h _) rfl
  · exact iff_of_true l1 rfl
  · exact iff_of_true a rfl
  · exact iff_of_true c rfl
  · exact iff_of_true l2 rfl
  · exact iff_of_true b rfl
  · exact iff_of_true l3 rfl
  · exact iff_of_false l1.asymm Bool.false_ne_true
  · exact iff_of_false a.asymm Bool.false_ne_true
  · exact iff_of_false c.asymm Bool.false_ne_true
  · exact iff_of_false l2.asymm Bool.false_ne_true
  · exact iff_of_false b.asymm Bool.false_ne_true
  · exact iff_of_false l3.asymm Bool.false_ne_true
  · exact iff_of_true ⟨j, rfl⟩ rfl
  · exact iff_of_true (closed_base r h (some i)) rfl
  · refine iff_of_false (fun t => ?_) Bool.false_ne_true
    have t : Tim r h (pt r h [((some i, []) : Nm I)]) (pow r h j) (pt r h [(some i, [k])]) := t
    rw [tim_pow, imul_pt] at t
    have := (pt_eq_iff r h _ _).mp t
    have : [((some i, [j]) : Nm I)] = [(some i, [k])] := this
    simp at this; exact ne this

/-- **An open "next" may destroy least copies**: along every nonempty well-order this pattern has copies, but no least one. -/
theorem open_next [WellFoundedLT I] [Nonempty I] : (∃ x : Fin 4 → (plus r h).Iter I, CopY r h opn x) ∧
    ¬ ∃ x : Fin 4 → (plus r h).Iter I, CopY r h opn x ∧ ∀ y, CopY r h opn y → x ≤ y := by
  obtain ⟨i, hi⟩ : ∃ i : I, ∀ j, i ≤ j := by
    obtain ⟨i, -, H⟩ := (wellFounded_lt (α := I)).has_min Set.univ ⟨Classical.arbitrary I, trivial⟩
    exact ⟨i, fun j => not_lt.mp (H j trivial)⟩
  refine ⟨⟨_, opn_copy r h (j := 0) (k := 1) i (by norm_num)⟩, ?_⟩
  rintro ⟨x, H, L⟩
  have use {f : Cd × Bool} (hf : f ∈ opn.2) (hc : In 4 f.1) := H f hf hc
  have in4 {a : ℕ} {b c d : ℕ} (hb : b < 4) (hc : c < 4) (hd : d < 4) : In 4 (a, b, c, d) := ⟨hb, hc, hd⟩
  have m1 : Mark r h (x 1) := (use (f := ((6, 1, 1, 1), true)) (by simp [opn]) (in4 (by norm_num) (by norm_num) (by norm_num))).mpr rfl
  have c2 : Closed r h (x 2) := (use (f := ((2, 2, 2, 2), true)) (by simp [opn]) (in4 (by norm_num) (by norm_num) (by norm_num))).mpr rfl
  have i3 : Ind r h (x 3) := (use (f := ((4, 3, 3, 3), true)) (by simp [opn]) (in4 (by norm_num) (by norm_num) (by norm_num))).mpr rfl
  have l12 : x 1 < x 2 := (use (f := ((0, 1, 2, 0), true)) (by simp [opn]) (in4 (by norm_num) (by norm_num) (by norm_num))).mpr rfl
  have l23 : x 2 < x 3 := (use (f := ((0, 2, 3, 0), true)) (by simp [opn]) (in4 (by norm_num) (by norm_num) (by norm_num))).mpr rfl
  have n : ¬ Tim r h (x 2) (x 1) (x 3) := fun t =>
    Bool.false_ne_true ((use (f := ((5, 2, 1, 3), false)) (by simp [opn]) (in4 (by norm_num) (by norm_num) (by norm_num))).mp t)
  have a1 : x 1 ≤ pow r h 0 := L _ (opn_copy r h (j := 0) (k := 1) i (by norm_num)) 1
  have a2 : x 2 ≤ pt r h [(some i, [])] := L _ (opn_copy r h (j := 0) (k := 1) i (by norm_num)) 2
  have a3 : x 3 ≤ pt r h [(some i, [0])] := L _ (opn_copy r h (j := 1) (k := 0) i (by norm_num)) 3
  -- the mark is ω, the closed point is the first seed
  have e1 : x 1 = pow r h 0 := by
    obtain ⟨j, hj⟩ := m1
    rw [hj] at a1 ⊢
    have : j + 1 ≤ 0 + 1 := (qp_strict r h).le_iff_le.mp (show qp r h (j+1) ≤ (qp r h (0+1) : (plus r h).Iter I) from a1)
    rw [show j = 0 by omega]
  have big : pt r h [((none, []) : Nm I)] < x 2 := lt_trans (by rw [e1]; exact (qp_strict r h) Nat.one_pos) l12
  have e2 : x 2 = pt r h [(some i, [])] := by
    rcases (closed_iff r h _).mp c2 with e | e | ⟨j, e⟩
    · rw [e] at big; exact absurd big (not_lt.mpr (MainMeasExp.zero_le r h _))
    · rw [e] at big; exact absurd big (lt_irrefl _)
    · refine le_antisymm a2 ?_
      rw [e, ← pt_seed, ← not_lt, ← cmp_iff]
      have : ¬ j < i := not_lt.mpr (hi j)
      simp [MainMeasSum.cmp, nrm, ltG, MainMeasSum.put, MainMeasSum.step, nf, nlt, MainMeasCalc.norm, MainMeasCalc.ltL, this]
      split_ifs <;> simp
  -- so the last point is the seed times ω
  obtain ⟨t, ht⟩ := (ind_iff r h _).mp i3
  refine n ?_
  rw [e1, e2, tim_pow, imul_pt]
  refine le_antisymm (not_lt.mp fun c => ?_) a3
  rw [ht] at c l23
  rw [e2] at l23
  obtain ⟨s, g⟩ := fine_nonempty r h (supp [t, ((some i, []) : Nm I)])
  have o1 : Over (supp [t, ((some i, []) : Nm I)]) t := over_supp _ (by simp)
  have o2 (l : List ℕ) : Over (supp [t, ((some i, []) : Nm I)]) ((some i, l) : Nm I) :=
    (over_supp [t, ((some i, []) : Nm I)] (t := (some i, [])) (by simp) : Over _ _)
  have c1 : ex s t < ex s ((some i, [0]) : Nm I) := (one_lt r h g o1 (o2 _)).mp c
  have c2 := (one_lt r h g (o2 _) o1).mp l23
  rw [show ex s ((some i, [0]) : Nm I) = ex s (some i, []) + val [0] from ex_append (s := s) (some i) [0]] at c1
  simp only [val, add_zero, W, pow_zero] at c1
  exact absurd c1 (not_lt.mpr (Order.add_one_le_of_lt c2))

end

end LogicUnity.CrossRepo.MainMeasFin

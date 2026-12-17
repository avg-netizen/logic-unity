import LogicUnity.CrossRepo.SubtleOmegaChart

/-! Completion at every depth from one chart homogeneous at every arity.

Fix a chart `X` for the merged assignment `assign` and a strictly increasing sequence `e`
of chart indices.  Suppose the spoiler wins the completion game at the chart list
`Q 0 o`.  The duplicator answers each chosen request with the request chosen at the
window shifted by `l`; flags in the assignment show that the shifted positions are also
spoiler wins with requests of the same length, and the configurations in the assignment
show that the answers are legal (`core_omega`).  So the play stays inside spoiler wins and
its rank decreases at every round, which is impossible (`never_wins`).  Hence every chart
list is a fact of the largest image system, every valid pattern has a certificate in an
image system, and every valid pattern has a rank (`ranked_of_homogOmega`). -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.SubtleCompletion (low lowFull)

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

set_option linter.unusedSectionVars false

local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

section Chart

variable {X : ℕ → Ω} (H : ChartFor assign X)
include H

/-- Type inclusion between the two halves of a chart list. -/
theorem chart_incl {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (lp : 0 < l)
    (fit : l < L.length) :
    InclR Fact (X (L[0]'(by omega))) ((L.map X).drop l) ((L.map X).take ((L.map X).length - l)) := by
  intro p n lo m
  rw [← List.map_drop] at m
  rw [List.length_map, ← List.map_take]
  apply mem0.mp
  refine H.2 (L.take (L.length - l)) (L.drop l) (inc.sublist (List.take_sublist _ _))
    (inc.sublist (List.drop_sublist _ _)) ?_ (L[0]'(by omega)) ?_ p _ lo (mem0.mpr m)
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_drop]
    simp at h1
    exact (List.pairwise_iff_getElem.mp inc i (l + i) (by omega) (by omega) (by omega)).le
  · rw [List.head?_take, if_neg (by omega), List.head?_eq_getElem?, List.getElem?_eq_getElem]

/-- Reflection of a chart list at a top lowered between its last two halves. -/
theorem chart_refl {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (lp : 0 < l)
    (fit : l < L.length) {c : Ω} (cap : X (L[L.length - l - 1]'(by omega)) < c)
    (le : c ≤ X (L[L.length - 1]'(by omega))) :
    Refl (BelowR Fact c) (L.map X).dropLast c l := by
  have top : (L.map X).getLast? = some (X (L[L.length - 1]'(by omega))) := by
    rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem (show L.length - 1 < L.length by omega)]
  exact refl_of_inclR Fact (fun _ _ f => fact_shape f) (zs := L.map X) lp (by simpa using fit) top le
    (by simpa using cap) (by simpa using chart_incl H inc lp fit)

theorem chart_sorted {L : List ℕ} (inc : L.Pairwise (· < ·)) : (L.map X).Pairwise (· < ·) := by
  rw [List.pairwise_map]; exact inc.imp (fun h => H.1 h)

/-- **Chart lists satisfy their basic clauses.** -/
theorem chart_basic {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (lp : 0 < l)
    (fit : l < L.length) :
    Basic (BelowR Fact (X (L[L.length - 1]'(by omega)))) (X (L[L.length - 1]'(by omega)))
      (L.map X) l := by
  refine ⟨⟨chart_sorted H inc, lp, by simpa using fit⟩,
    chart_refl H inc lp fit (H.1 (List.pairwise_iff_getElem.mp inc _ _ _ _ (by omega))) le_rfl,
    fun h3 h6 => ?_⟩
  simp only [List.length_map] at h6
  have inc' := inc.sublist (List.drop_sublist 3 L)
  have ld : (L.drop 3).length = 3 := by simp; omega
  rw [← List.map_drop]
  refine ⟨⟨chart_sorted H inc', by omega, by simp; omega⟩, ?_⟩
  have := chart_refl H (L := L.drop 3) (l := 1) inc' (by omega) (by omega)
    (c := X (L[L.length - 1]'(by omega)))
    (by simp only [List.getElem_drop]; exact H.1 (List.pairwise_iff_getElem.mp inc _ _ _ _ (by omega)))
    (by simp only [List.getElem_drop]; exact le_of_eq (by congr 2; omega))
  exact this

end Chart

/-! ### The last list of a request -/

section Lists

theorem drop_two {xs : List Ω} {l : ℕ} (len : xs.length = 2 * l + 1) :
    xs.drop (2 * l) = [xs[2 * l]'(by omega)] := by
  apply List.ext_getElem (by simp [len])
  intro n h1 h2
  simp at h2
  simp [show n = 0 by omega]

theorem fList_length {xs us ys : List Ω} {l : ℕ} (len : xs.length = 2 * l + 1)
    (yu : ys.length = us.length) :
    (fList xs us ys l).length = 2 * (l + us.length) + 1 := by
  simp [fList, len, yu]; omega

theorem fList_last {xs us ys : List Ω} {l : ℕ} (len : xs.length = 2 * l + 1) :
    (fList xs us ys l).getLast? = xs.getLast? := by
  rw [fList, List.getLast?_append, drop_two len]
  simp [List.getLast?_eq_getElem?, len]

theorem fList_head {xs us ys : List Ω} {l : ℕ} (len : xs.length = 2 * l + 1) (lp : 0 < l) :
    (fList xs us ys l).head? = xs.head? := by
  have ne : xs ≠ [] := by intro h; simp [h] at len
  obtain ⟨a, ha⟩ : ∃ a, xs.head? = some a := ⟨xs.head ne, List.head?_eq_some_head ne⟩
  rw [fList, List.append_assoc, List.append_assoc, List.append_assoc, List.head?_append,
    List.head?_take, if_neg (by omega), ha]
  rfl

theorem fList_take {xs us ys : List Ω} {l : ℕ} (len : xs.length = 2 * l + 1) (lp : 0 < l) :
    (fList xs us ys l).take (l + us.length + 1) = xs.take l ++ us ++ [xs[l]'(by omega)] := by
  have l1 : (xs.take l ++ us).length = l + us.length := by simp; omega
  have C : (xs.drop l).dropLast = [xs[l]'(by omega)] ++ ((xs.drop l).dropLast.drop 1) := by
    apply List.ext_getElem (by simp; omega)
    intro n h1 h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp
      congr 1; omega
  have e : fList xs us ys l = (xs.take l ++ us ++ [xs[l]'(by omega)]) ++
      ((xs.drop l).dropLast.drop 1 ++ ys ++ xs.drop (2 * l)) := by
    rw [fList]
    conv_lhs => rw [C]
    simp [List.append_assoc]
  rw [e, List.take_left' (by simp; omega)]

theorem fList_drop {xs us ys : List Ω} {l : ℕ} :
    (fList xs us ys l).drop ((xs.take l).length + us.length) =
      (xs.drop l).dropLast ++ ys ++ xs.drop (2 * l) := by
  rw [fList, show (xs.take l).length + us.length = (xs.take l ++ us).length by simp]
  simp only [List.append_assoc]
  rw [← List.append_assoc (xs.take l), List.drop_left]

end Lists

/-! ### The copying play -/

section Play

variable {X : ℕ → Ω} (H : ChartFor assign X) {e : ℕ → ℕ} (he : StrictMono e) {l : ℕ}
include H he

theorem flag_step (k o u : ℕ) (h : InS (Q X e l k o) ∧ (ch (Q X e l k o)).length = u) :
    InS (Q X e l k (o + l)) ∧ (ch (Q X e l k (o + l))).length = u := by
  by_contra hn
  have m1 := (mem1 (v := vals X e (o + l) ((k + 2) * l + 1)) (l := l) (k := k) (u := u)).mpr hn
  have := win_homog H he o l _ (by omega) [] _ (by simp) m1
  exact (mem1.mp this) h

theorem flag_iter (k o : ℕ) (h : InS (Q X e l k o)) :
    ∀ m, InS (Q X e l k (o + m * l)) ∧ (ch (Q X e l k (o + m * l))).length = (ch (Q X e l k o)).length := by
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := flag_step H he k (o + m * l) _ ih
    rwa [show o + m * l + l = o + (m + 1) * l by ring] at this

end Play

theorem vals_eq_map (X : ℕ → Ω) (e : ℕ → ℕ) (o n : ℕ) :
    vals X e o n = ((List.range n).map (fun i => e (o + i))).map X := by
  simp [vals, List.map_map, Function.comp_def]

/-- What is known about the position of depth `j` at offset `p`. -/
structure Good (X : ℕ → Ω) (e : ℕ → ℕ) (l j p : ℕ) : Prop where
  sorted : (Q X e l j p).1.Pairwise (· < ·)
  len : (Q X e l j p).1.length = 2 * (Q X e l j p).2 + 1
  stepGe : l + j ≤ (Q X e l j p).2
  top : (Q X e l j p).1.getLast? = some (X (e (p + 2 * l)))
  head : (Q X e l j p).1.head? = some (X (e p))
  basic : Basic (BelowR Fact (X (e (p + 2 * l)))) (X (e (p + 2 * l))) (Q X e l j p).1 (Q X e l j p).2
  alignT : (Q X e l j (p + l)).1.take ((Q X e l j p).2 + 1) = (Q X e l j p).1.drop (Q X e l j p).2
  alignS : (Q X e l j (p + l)).2 = (Q X e l j p).2

section Play2

variable {X : ℕ → Ω} (H : ChartFor assign X) {e : ℕ → ℕ} (he : StrictMono e) {l : ℕ}
include H he

theorem good_zero (l2 : 2 ≤ l) (p : ℕ) : Good X e l 0 p := by
  set L := (List.range (2 * l + 1)).map (fun i => e (p + i)) with hL
  have incL : L.Pairwise (· < ·) := by
    rw [hL, List.pairwise_map]; exact List.pairwise_lt_range.imp (fun h => he (by omega))
  have lenL : L.length = 2 * l + 1 := by simp [hL]
  have q0 : Q X e l 0 p = (L.map X, l) := by rw [Q_zero, vals_eq_map]
  have lastL : L[L.length - 1]'(by omega) = e (p + 2 * l) := by simp [hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q0]; exact chart_sorted H incL
  · rw [q0]; simp [lenL]
  · rw [q0]; simp
  · rw [q0, List.getLast?_eq_getElem?]; simp [hL]
  · rw [q0, List.head?_map, hL, List.head?_map, List.head?_range, if_neg (by omega)]; rfl
  · rw [q0]
    have := chart_basic H incL (l := l) (by omega) (by omega)
    rwa [lastL] at this
  · rw [Q_zero, Q_zero]
    simp only
    rw [vals_take _ _ _ _ _ (by omega), vals_drop]
    congr 1; omega
  · rw [Q_zero, Q_zero]

/-- **One round of the copying play.** -/
theorem step_core (l2 : 2 ≤ l) {j p : ℕ} (gA : Good X e l j p) (gB : Good X e l j (p + l))
    (sA : InS (Q X e l j p)) (sB : InS (Q X e l j (p + l)))
    (lens : (ch (Q X e l j (p + l))).length = (ch (Q X e l j p)).length) :
    Answer (BelowR Fact (X (e (p + 2 * l)))) (Q X e l j p).1 (Q X e l j p).2
        (ch (Q X e l j p)) (ch (Q X e l j (p + l))) ∧
      Basic (BelowR Fact (X (e (p + 2 * l)))) (X (e (p + 2 * l)))
        (Q X e l (j + 1) p).1 (Q X e l (j + 1) p).2 := by
  rw [Q_succ]
  obtain ⟨sortA, lenA, geA, topA, headA, basicA, alT, alS⟩ := gA
  obtain ⟨-, -, -, topB, -, basicB, -, -⟩ := gB
  generalize hB : Q X e l j (p + l) = B at *
  generalize hA : Q X e l j p = A at *
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  simp only at *
  subst alS
  have SA : (a1, b2) ∈ S (X (e (p + 2 * l))) := by
    obtain ⟨c, hc, m⟩ := sA
    rw [topA] at hc; cases hc; exact m
  have SB : (b1, b2) ∈ S (X (e (p + l + 2 * l))) := by
    obtain ⟨c, hc, m⟩ := sB
    rw [topB] at hc; cases hc; exact m
  obtain ⟨suA, rA, -⟩ := choice_spec SA basicA
  obtain ⟨-, rB, -⟩ := choice_spec SB basicB
  rw [← ch_eq topA] at rA
  rw [← ch_eq topB] at rB
  simp only at suA rA rB
  have hd0 : a1[0]'(by omega) = X (e p) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at headA
    exact Option.some.inj headA
  have N0 : 0 < (j + 2) * l + 1 := by omega
  have core := core_omega (s := a1) (t := b1) (l := b2) (us := ch (a1, b2)) (ys := ch (b1, b2))
    suA.2 lenA topA sortA alT rA rB lens ?_ ?_ ?_
  · exact ⟨core.1, core.2⟩
  · intro k hk p' n lo m
    have m' : (p', Nat.pair 2 (Nat.pair (Nat.pair l j) (Nat.pair k n))) ∈
        assign (vals X e (p + l) ((j + 2) * l + 1)) := by
      apply mem2.mpr
      change (p', n) ∈ typesR Fact (low (Q X e l j (p + l)).1 (ch (Q X e l j (p + l)))
        (Q X e l j (p + l)).2 k)
      rw [hB]; exact m
    have := mem2.mp (win_homog H he p l _ N0 p' _ (fun x hx => hd0 ▸ lo x hx) m')
    change (p', n) ∈ typesR Fact (low (Q X e l j p).1 (ch (Q X e l j p)) (Q X e l j p).2 k) at this
    rwa [hA] at this
  · intro p' n lo m
    have m' : (p', Nat.pair 3 (Nat.pair (Nat.pair l j) n)) ∈
        assign (vals X e (p + l) ((j + 2) * l + 1)) := by
      apply mem3.mpr
      change (p', n) ∈ typesR Fact (lowFull (Q X e l j (p + l)).1 (ch (Q X e l j (p + l)))
        (Q X e l j (p + l)).2)
      rw [hB]; exact m
    have := mem3.mp (win_homog H he p l _ N0 p' _ (fun x hx => hd0 ▸ lo x hx) m')
    change (p', n) ∈ typesR Fact (lowFull (Q X e l j p).1 (ch (Q X e l j p)) (Q X e l j p).2) at this
    rwa [hA] at this
  · intro h2 c' h3 h4
    obtain rfl : j = 0 := by omega
    obtain rfl : l = 2 := by omega
    have q0 : (a1, b2) = (vals X e p 5, 2) := by rw [← hA, Q_zero]
    simp only [Prod.mk.injEq] at q0
    obtain ⟨rfl, -⟩ := q0
    set L : List ℕ := [e (p + 2), e (p + 3), e (p + 4)] with hL
    have incL : L.Pairwise (· < ·) := by simp [hL, he.lt_iff_lt]
    have eA (i : ℕ) (hi : i < 5) : (vals X e p 5)[i]'(by simp; omega) = X (e (p + i)) :=
      vals_get _ _ _ _ _ _
    have R := chart_refl H (L := L) (l := 1) incL (by omega) (by simp [hL]) (c := c')
      (by simp [hL]; rw [← eA 3 (by omega)]; exact h3)
      (by simp [hL]; rw [← eA 4 (by omega)]; exact h4)
    simp only [hL, List.map_cons, List.map_nil, List.dropLast_cons_cons,
      List.dropLast_singleton] at R
    rw [eA 2 (by omega), eA 3 (by omega)]
    exact R

/-- The invariant passes from depth `j` to `j+1`. -/
theorem good_succ (l2 : 2 ≤ l) {j p : ℕ} (gA : Good X e l j p) (gB : Good X e l j (p + l))
    (sA : InS (Q X e l j p)) (sB : InS (Q X e l j (p + l)))
    (lens : (ch (Q X e l j (p + l))).length = (ch (Q X e l j p)).length) :
    Good X e l (j + 1) p := by
  have sc := step_core H he l2 gA gB sA sB lens
  have qs' := Q_succ X e l j (p + l)
  have qs := Q_succ X e l j p
  rw [Q_succ] at sc
  obtain ⟨sortA, lenA, geA, topA, headA, basicA, alT, alS⟩ := gA
  obtain ⟨-, lenB, geB, -, -, -, -, -⟩ := gB
  generalize Q X e l j (p + l + l) = C at *
  generalize hB : Q X e l j (p + l) = B at *
  generalize hA : Q X e l j p = A at *
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  simp only at *
  subst alS
  have SA : (a1, b2) ∈ S (X (e (p + 2 * l))) := by
    obtain ⟨c, hc, m⟩ := sA
    rw [topA] at hc; cases hc; exact m
  obtain ⟨-, rA, -⟩ := choice_spec SA basicA
  rw [← ch_eq topA] at rA
  have u1 : 1 ≤ (ch (a1, b2)).length := List.length_pos_iff.mpr rA.1
  have lenF := fList_length (us := ch (a1, b2)) (ys := ch (b1, b2)) lenA lens
  refine ⟨by rw [qs]; exact sc.2.1.1, ?_, ?_, ?_, ?_, by rw [qs]; exact sc.2, ?_, ?_⟩
  · rw [qs]; simp only [ext]; exact lenF
  · rw [qs]; simp only [ext]; omega
  · rw [qs]; simp only [ext]; rw [fList_last lenA]; exact topA
  · rw [qs]; simp only [ext]; rw [fList_head lenA (by omega)]; exact headA
  · rw [qs, qs']; simp only [ext]
    rw [show b2 + (ch (a1, b2)).length + 1 = b2 + (ch (b1, b2)).length + 1 by rw [lens],
      fList_take lenB (by omega)]
    have lt : (a1.take b2).length = b2 := by simp; omega
    have fd := fList_drop (xs := a1) (us := ch (a1, b2)) (ys := ch (b1, b2)) (l := b2)
    rw [lt] at fd
    rw [fd]
    have e1 : b1.take b2 = (a1.drop b2).dropLast := by
      rw [List.dropLast_eq_take, ← alT, List.take_take]
      congr 1; simp; omega
    have e2 : [b1[b2]'(by omega)] = a1.drop (2 * b2) := by
      rw [drop_two lenA]
      congr 1
      have : b1[b2]'(by omega) = (b1.take (b2 + 1))[b2]'(by simp; omega) := by simp
      rw [this]
      simp only [alT, List.getElem_drop]
      congr 1; omega
    rw [e1, e2]
  · rw [qs, qs']; simp only [ext]; rw [lens]

/-- The invariant along a play whose positions at offset `o` are spoiler wins. -/
theorem good_all (l2 : 2 ≤ l) (k o : ℕ) (hist : ∀ j ≤ k, InS (Q X e l j o)) :
    ∀ j ≤ k, ∀ m, Good X e l j (o + m * l) := by
  intro j
  induction j with
  | zero => intro _ m; exact good_zero H he l2 _
  | succ j ih =>
    intro hj m
    have fl := flag_iter H he j o (hist j (by omega))
    have gA := ih (by omega) m
    have gB := ih (by omega) (m + 1)
    rw [show o + (m + 1) * l = o + m * l + l by ring] at gB
    have f0 := fl m
    have f1 := fl (m + 1)
    rw [show o + (m + 1) * l = o + m * l + l by ring] at f1
    exact good_succ H he l2 gA gB f0.1 f1.1 (f1.2.trans f0.2.symm)

/-- **The spoiler never wins at a chart list.** -/
theorem never_wins (l2 : 2 ≤ l) (α : Ordinal.{u}) :
    ∀ k o, (∀ j ≤ k, InS (Q X e l j o)) → rank (X (e (o + 2 * l))) (Q X e l k o) ≤ α → False := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro k o hist hr
  have gs := good_all H he l2 k o hist k le_rfl
  have gA := gs 0
  have gB := gs 1
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at gA gB
  have fl := flag_iter H he k o (hist k le_rfl) 1
  simp only [Nat.one_mul] at fl
  have SA : Q X e l k o ∈ S (X (e (o + 2 * l))) := by
    obtain ⟨c, hc, m⟩ := hist k le_rfl
    rw [gA.top] at hc; cases hc; exact m
  have ans := (step_core H he l2 gA gB (hist k le_rfl) fl.1 fl.2).1
  obtain ⟨-, -, spec⟩ := choice_spec SA gA.basic
  rw [← ch_eq gA.top] at spec
  obtain ⟨fin, lt⟩ := spec _ ans
  have qs : Q X e l (k + 1) o =
      (fList (Q X e l k o).1 (ch (Q X e l k o)) (ch (Q X e l k (o + l))) (Q X e l k o).2,
        (Q X e l k o).2 + (ch (Q X e l k o)).length) := by
    rw [Q_succ]; rfl
  rw [← qs] at fin lt
  refine ih _ (lt_of_lt_of_le lt hr) (k + 1) o ?_ le_rfl
  intro j hj
  rcases Nat.lt_or_ge j (k + 1) with h | h
  · exact hist j (by omega)
  · obtain rfl : j = k + 1 := by omega
    refine ⟨_, ?_, fin⟩
    rw [qs, fList_last gA.len]; exact gA.top

end Play2

/-! ### Chart lists are facts; ranks -/

section Ranks

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient LogicUnity.Lanes.AstraA8

variable {X : ℕ → Ω} (H : ChartFor assign X)
include H

/-- **Every increasing chart list is a fact of every step in the largest image system.** -/
theorem chart_fact {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (lp : 0 < l)
    (fit : l < L.length) : Fact (L.map X) l := by
  have top : (L.map X).getLast? = some (X (L[L.length - 1]'(by omega))) := by
    rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem (show L.length - 1 < L.length by omega)]
  by_cases s : Suitable (L.map X) l
  · apply fact_of_not_mem top
    intro mem
    obtain ⟨lenS, l2⟩ := s
    simp only [List.length_map] at lenS
    let e : ℕ → ℕ := fun i => if h : i < L.length then L[i] else L[L.length - 1] + (i - L.length) + 1
    have he : StrictMono e := by
      intro a b ab
      simp only [e]
      by_cases hb : b < L.length
      · rw [dif_pos (ab.trans hb), dif_pos hb]
        exact List.pairwise_iff_getElem.mp inc _ _ _ _ ab
      · rw [dif_neg hb]
        by_cases ha : a < L.length
        · rw [dif_pos ha]
          have : L[a] ≤ L[L.length - 1] := by
            rcases Nat.lt_or_ge a (L.length - 1) with h | h
            · exact (List.pairwise_iff_getElem.mp inc _ _ _ _ h).le
            · exact le_of_eq (by congr 1; omega)
          omega
        · rw [dif_neg ha]; omega
    have q0 : Q X e l 0 0 = (L.map X, l) := by
      rw [Q_zero]
      congr 1
      apply List.ext_getElem (by simp [lenS])
      intro i h1 h2
      simp only [vals_length] at h1
      rw [vals_get]
      simp [e, show i < L.length by omega]
    have te : X (e (0 + 2 * l)) = X (L[L.length - 1]'(by omega)) := by
      simp [e, show 2 * l < L.length by omega]
      congr 2; omega
    apply never_wins H he l2 (rank (X (e (0 + 2 * l))) (Q X e l 0 0)) 0 0 _ le_rfl
    intro j hj
    obtain rfl : j = 0 := by omega
    refine ⟨X (e (0 + 2 * l)), ?_, ?_⟩
    · rw [q0, te]; exact top
    · rw [q0, te]; exact mem
  · exact fact_of_basic top (chart_basic H inc lp fit) s

end Ranks

open LogicUnity.TrackA LogicUnity.TrackA.Raw in
open RawBLPWellFormed RawMacroLeaves in
/-- **Rank existence from one chart homogeneous at every arity.**  If a well-order carries,
for every assignment, one chart that is regressively homogeneous (inclusion form) for
index lists of every length, then every valid pattern has a rank. -/
theorem ranked_of_homogOmega (supply : HomogOmega Ω) : ∀ P : Pat, Valid P → Ranked P := by
  intro P v
  obtain ⟨X, H⟩ := supply assign
  refine ReflectionCompletion.ranked_of_imageCert (imageSystem Ω) v ⟨fun i j ij _ => H.1 ij, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  exact chart_fact H row.increasing row.step_pos (by have := row.step_fits; omega)

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.never_wins
#print axioms LogicUnity.CrossRepo.SubtleOmega.chart_fact
#print axioms LogicUnity.CrossRepo.SubtleOmega.ranked_of_homogOmega

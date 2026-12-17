import LogicUnity.CrossRepo.SubtleLong

/-! The copying play on a finite chart with long extensions.

The play of `SubtleOmegaMain` uses `l` further chart points in each round, and the spoiler's
rank at the fixed top `c` is below `cap c` and drops each round.  So a finite homogeneous list
that is long for every `α < cap c` is enough: the points are added while the play runs, and
the rank is used up before the extensions are.

`ranked_of_longChart`: if every assignment has a finite chart of `|P|+2` points with long
extensions, the valid pattern `P` has a rank. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.SubtleCompletion (low lowFull)

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

set_option linter.unusedSectionVars false

/-- `X` is a homogeneous chart on the indices below `N`. -/
def ChartUp (A : List Ω → Set (List Ω × ℕ)) (X : ℕ → Ω) (N : ℕ) : Prop :=
  (∀ i j, i < j → j < N → X i < X j) ∧ ∀ I J : List ℕ, I.Pairwise (· < ·) → J.Pairwise (· < ·) →
    (∀ j ∈ I, j < N) → (∀ j ∈ J, j < N) →
    List.Forall₂ (· ≤ ·) I J → ∀ i₀, I.head? = some i₀ → ∀ p n, (∀ x ∈ p, x < X i₀) →
      (p, n) ∈ A (J.map X) → (p, n) ∈ A (I.map X)

theorem ChartUp.le {A : List Ω → Set (List Ω × ℕ)} {X : ℕ → Ω} {N : ℕ} (H : ChartUp A X N)
    {i j : ℕ} (ij : i ≤ j) (hj : j < N) : X i ≤ X j := by
  rcases eq_or_lt_of_le ij with rfl | h
  · exact le_rfl
  · exact (H.1 i j h hj).le

theorem range_map_getD (zs : List Ω) (d : Ω) : (List.range zs.length).map (zs.getD · d) = zs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [h2]

theorem chartUp_of_homogFin {A : List Ω → Set (List Ω × ℕ)} {zs : List Ω} (d : Ω)
    (H : HomogFin A zs) : ChartUp A (zs.getD · d) zs.length := by
  have up : ∀ i j, i < j → j < zs.length → zs.getD i d < zs.getD j d := by
    intro i j ij hj
    rw [List.getD_eq_getElem _ _ (ij.trans hj), List.getD_eq_getElem _ _ hj]
    exact List.pairwise_iff_getElem.mp H.1 _ _ _ _ ij
  have sub : ∀ I : List ℕ, I.Pairwise (· < ·) → (∀ j ∈ I, j < zs.length) →
      (I.map (zs.getD · d)).Sublist zs := by
    intro I pI bI
    have := (sublist_range pI bI).map (zs.getD · d)
    rwa [range_map_getD] at this
  refine ⟨up, fun I J pI pJ bI bJ IJ i₀ hd p n lo mem => ?_⟩
  refine H.2 _ _ (sub I pI bI) (sub J pJ bJ) ?_ (zs.getD i₀ d) (by rw [List.head?_map, hd]; rfl)
    p n lo mem
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  rw [List.forall₂_iff_get] at IJ ⊢
  refine ⟨IJ.1, fun i h1 h2 => ?_⟩
  have le := IJ.2 i h1 h2
  rcases eq_or_lt_of_le le with e | h
  · rw [e]
  · exact (up _ _ h (bJ _ (List.get_mem _ _))).le

section Chart

variable {X : ℕ → Ω} {N : ℕ} (H : ChartUp assign X N)
include H

theorem up_incl {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (bd : ∀ i ∈ L, i < N)
    (lp : 0 < l) (fit : l < L.length) :
    InclR Fact (X (L[0]'(by omega))) ((L.map X).drop l) ((L.map X).take ((L.map X).length - l)) := by
  intro p n lo m
  rw [← List.map_drop] at m
  rw [List.length_map, ← List.map_take]
  apply mem0.mp
  refine H.2 (L.take (L.length - l)) (L.drop l) (inc.sublist (List.take_sublist _ _))
    (inc.sublist (List.drop_sublist _ _)) (fun i hi => bd i (List.mem_of_mem_take hi))
    (fun i hi => bd i (List.mem_of_mem_drop hi)) ?_ (L[0]'(by omega)) ?_ p _ lo (mem0.mpr m)
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_drop]
    simp at h1
    exact (List.pairwise_iff_getElem.mp inc i (l + i) (by omega) (by omega) (by omega)).le
  · rw [List.head?_take, if_neg (by omega), List.head?_eq_getElem?, List.getElem?_eq_getElem]

theorem up_lt {L : List ℕ} (inc : L.Pairwise (· < ·)) (bd : ∀ i ∈ L, i < N) {i j : ℕ}
    (ij : i < j) (hj : j < L.length) : X (L[i]'(ij.trans hj)) < X (L[j]'hj) :=
  H.1 _ _ (List.pairwise_iff_getElem.mp inc _ _ _ _ ij) (bd _ (List.getElem_mem _))

theorem up_refl {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (bd : ∀ i ∈ L, i < N)
    (lp : 0 < l) (fit : l < L.length) {c : Ω} (cap : X (L[L.length - l - 1]'(by omega)) < c)
    (le : c ≤ X (L[L.length - 1]'(by omega))) :
    Refl (BelowR Fact c) (L.map X).dropLast c l := by
  have top : (L.map X).getLast? = some (X (L[L.length - 1]'(by omega))) := by
    rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem (show L.length - 1 < L.length by omega)]
  exact refl_of_inclR Fact (fun _ _ f => fact_shape f) (zs := L.map X) lp (by simpa using fit) top le
    (by simpa using cap) (by simpa using up_incl H inc bd lp fit)

theorem up_sorted {L : List ℕ} (inc : L.Pairwise (· < ·)) (bd : ∀ i ∈ L, i < N) :
    (L.map X).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact inc.imp_of_mem fun _ hb h => H.1 _ _ h (bd _ hb)

theorem up_basic {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (bd : ∀ i ∈ L, i < N)
    (lp : 0 < l) (fit : l < L.length) :
    Basic (BelowR Fact (X (L[L.length - 1]'(by omega)))) (X (L[L.length - 1]'(by omega)))
      (L.map X) l := by
  refine ⟨⟨up_sorted H inc bd, lp, by simpa using fit⟩,
    up_refl H inc bd lp fit (up_lt H inc bd (by omega) (by omega)) le_rfl,
    fun h3 h6 => ?_⟩
  simp only [List.length_map] at h6
  have inc' := inc.sublist (List.drop_sublist 3 L)
  have bd' : ∀ i ∈ L.drop 3, i < N := fun i hi => bd i (List.mem_of_mem_drop hi)
  have ld : (L.drop 3).length = 3 := by simp; omega
  rw [← List.map_drop]
  refine ⟨⟨up_sorted H inc' bd', by omega, by simp; omega⟩, ?_⟩
  have := up_refl H (L := L.drop 3) (l := 1) inc' bd' (by omega) (by omega)
    (c := X (L[L.length - 1]'(by omega)))
    (by simp only [List.getElem_drop]; exact up_lt H inc bd (by omega) (by omega))
    (by simp only [List.getElem_drop]; exact le_of_eq (by congr 2; omega))
  exact this

end Chart

/-! ### The copying play -/

theorem up_win {A : List Ω → Set (List Ω × ℕ)} {X : ℕ → Ω} {N : ℕ} (H : ChartUp A X N)
    (o l n : ℕ) (hn : 0 < n) (fit : o + l + n ≤ N) (p : List Ω) (m : ℕ)
    (low : ∀ x ∈ p, x < X o) (mem : (p, m) ∈ A (vals X id (o + l) n)) :
    (p, m) ∈ A (vals X id o n) := by
  rw [vals_eq_map] at mem ⊢
  refine H.2 _ _ ?_ ?_ ?_ ?_ ?_ o ?_ p m low mem
  · rw [List.pairwise_map]; exact List.pairwise_lt_range.imp (fun h => by simp only [id_eq]; omega)
  · rw [List.pairwise_map]; exact List.pairwise_lt_range.imp (fun h => by simp only [id_eq]; omega)
  · intro j hj; simp at hj; omega
  · intro j hj; simp at hj; omega
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, id_eq]
    omega
  · rw [List.head?_map, List.head?_range, if_neg (by omega)]
    rfl

section Play

variable {X : ℕ → Ω} {N : ℕ} (H : ChartUp assign X N) {l : ℕ}
include H

theorem up_flag (k o u : ℕ) (fit : o + l + ((k + 2) * l + 1) ≤ N)
    (h : InS (Q X id l k o) ∧ (ch (Q X id l k o)).length = u) :
    InS (Q X id l k (o + l)) ∧ (ch (Q X id l k (o + l))).length = u := by
  by_contra hn
  have m1 := (mem1 (v := vals X id (o + l) ((k + 2) * l + 1)) (l := l) (k := k) (u := u)).mpr hn
  have := up_win H o l _ (by omega) fit [] _ (by simp) m1
  exact (mem1.mp this) h

theorem up_flags (k : ℕ) (h : InS (Q X id l k 0)) :
    ∀ m, m * l + ((k + 2) * l + 1) ≤ N → InS (Q X id l k (m * l)) ∧
      (ch (Q X id l k (m * l))).length = (ch (Q X id l k 0)).length := by
  intro m
  induction m with
  | zero => intro _; simpa using h
  | succ m ih =>
    intro fit
    have e : (m + 1) * l = m * l + l := by ring
    rw [e] at fit ⊢
    exact up_flag H k (m * l) _ fit (ih (by omega))

theorem up_good_zero (l2 : 2 ≤ l) (p : ℕ) (fit : p + (3 * l + 1) ≤ N) : Good X id l 0 p := by
  set L := (List.range (2 * l + 1)).map (fun i => id (p + i)) with hL
  have incL : L.Pairwise (· < ·) := by
    rw [hL, List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => by simp only [id_eq]; omega)
  have bdL : ∀ i ∈ L, i < N := by intro i hi; simp [hL] at hi; omega
  have lenL : L.length = 2 * l + 1 := by simp [hL]
  have q0 : Q X id l 0 p = (L.map X, l) := by rw [Q_zero, vals_eq_map]
  have lastL : L[L.length - 1]'(by omega) = id (p + 2 * l) := by simp [hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q0]; exact up_sorted H incL bdL
  · rw [q0]; simp [lenL]
  · rw [q0]; simp
  · rw [q0, List.getLast?_eq_getElem?]; simp [hL]
  · rw [q0, List.head?_map, hL, List.head?_map, List.head?_range, if_neg (by omega)]; rfl
  · rw [q0]
    have := up_basic H incL bdL (l := l) (by omega) (by omega)
    rwa [lastL] at this
  · rw [Q_zero, Q_zero]
    simp only
    rw [vals_take _ _ _ _ _ (by omega), vals_drop]
    congr 1; omega
  · rw [Q_zero, Q_zero]

/-- One round of the copying play, on a finite chart. -/
theorem up_step (l2 : 2 ≤ l) {j p : ℕ} (fit : p + l + ((j + 2) * l + 1) ≤ N)
    (gA : Good X id l j p) (gB : Good X id l j (p + l))
    (sA : InS (Q X id l j p)) (sB : InS (Q X id l j (p + l)))
    (lens : (ch (Q X id l j (p + l))).length = (ch (Q X id l j p)).length) :
    Answer (BelowR Fact (X (id (p + 2 * l)))) (Q X id l j p).1 (Q X id l j p).2
        (ch (Q X id l j p)) (ch (Q X id l j (p + l))) ∧
      Basic (BelowR Fact (X (id (p + 2 * l)))) (X (id (p + 2 * l)))
        (Q X id l (j + 1) p).1 (Q X id l (j + 1) p).2 := by
  rw [Q_succ]
  obtain ⟨sortA, lenA, geA, topA, headA, basicA, alT, alS⟩ := gA
  obtain ⟨-, -, -, topB, -, basicB, -, -⟩ := gB
  generalize hB : Q X id l j (p + l) = B at *
  generalize hA : Q X id l j p = A at *
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  simp only at *
  subst alS
  have SA : (a1, b2) ∈ S (X (id (p + 2 * l))) := by
    obtain ⟨c, hc, m⟩ := sA
    rw [topA] at hc; cases hc; exact m
  have SB : (b1, b2) ∈ S (X (id (p + l + 2 * l))) := by
    obtain ⟨c, hc, m⟩ := sB
    rw [topB] at hc; cases hc; exact m
  obtain ⟨suA, rA, -⟩ := choice_spec SA basicA
  obtain ⟨-, rB, -⟩ := choice_spec SB basicB
  rw [← ch_eq topA] at rA
  rw [← ch_eq topB] at rB
  simp only at suA rA rB
  have hd0 : a1[0]'(by omega) = X p := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at headA
    exact Option.some.inj headA
  have N0 : 0 < (j + 2) * l + 1 := by omega
  have core := core_omega (s := a1) (t := b1) (l := b2) (us := ch (a1, b2)) (ys := ch (b1, b2))
    suA.2 lenA topA sortA alT rA rB lens ?_ ?_ ?_
  · exact ⟨core.1, core.2⟩
  · intro k hk p' n lo m
    have m' : (p', Nat.pair 2 (Nat.pair (Nat.pair l j) (Nat.pair k n))) ∈
        assign (vals X id (p + l) ((j + 2) * l + 1)) := by
      apply mem2.mpr
      change (p', n) ∈ typesR Fact (low (Q X id l j (p + l)).1 (ch (Q X id l j (p + l)))
        (Q X id l j (p + l)).2 k)
      rw [hB]; exact m
    have := mem2.mp (up_win H p l _ N0 fit p' _ (fun x hx => hd0 ▸ lo x hx) m')
    change (p', n) ∈ typesR Fact (low (Q X id l j p).1 (ch (Q X id l j p)) (Q X id l j p).2 k) at this
    rwa [hA] at this
  · intro p' n lo m
    have m' : (p', Nat.pair 3 (Nat.pair (Nat.pair l j) n)) ∈
        assign (vals X id (p + l) ((j + 2) * l + 1)) := by
      apply mem3.mpr
      change (p', n) ∈ typesR Fact (lowFull (Q X id l j (p + l)).1 (ch (Q X id l j (p + l)))
        (Q X id l j (p + l)).2)
      rw [hB]; exact m
    have := mem3.mp (up_win H p l _ N0 fit p' _ (fun x hx => hd0 ▸ lo x hx) m')
    change (p', n) ∈ typesR Fact (lowFull (Q X id l j p).1 (ch (Q X id l j p)) (Q X id l j p).2) at this
    rwa [hA] at this
  · intro h2 c' h3 h4
    obtain rfl : j = 0 := by omega
    obtain rfl : l = 2 := by omega
    have q0 : (a1, b2) = (vals X id p 5, 2) := by rw [← hA, Q_zero]
    simp only [Prod.mk.injEq] at q0
    obtain ⟨rfl, -⟩ := q0
    set L : List ℕ := [p + 2, p + 3, p + 4] with hL
    have incL : L.Pairwise (· < ·) := by simp [hL]
    have bdL : ∀ i ∈ L, i < N := by intro i hi; simp [hL] at hi; omega
    have eA (i : ℕ) (hi : i < 5) : (vals X id p 5)[i]'(by simp; omega) = X (p + i) :=
      vals_get _ _ _ _ _ _
    have R := up_refl H (L := L) (l := 1) incL bdL (by omega) (by simp [hL]) (c := c')
      (by simp [hL]; rw [← eA 3 (by omega)]; exact h3)
      (by simp [hL]; rw [← eA 4 (by omega)]; exact h4)
    simp only [hL, List.map_cons, List.map_nil, List.dropLast_cons_cons,
      List.dropLast_singleton] at R
    rw [eA 2 (by omega), eA 3 (by omega)]
    exact R

theorem up_good_succ (l2 : 2 ≤ l) {j p : ℕ} (fit : p + l + ((j + 2) * l + 1) ≤ N)
    (gA : Good X id l j p) (gB : Good X id l j (p + l))
    (sA : InS (Q X id l j p)) (sB : InS (Q X id l j (p + l)))
    (lens : (ch (Q X id l j (p + l))).length = (ch (Q X id l j p)).length) :
    Good X id l (j + 1) p := by
  have sc := up_step H l2 fit gA gB sA sB lens
  have qs' := Q_succ X id l j (p + l)
  have qs := Q_succ X id l j p
  rw [Q_succ] at sc
  obtain ⟨sortA, lenA, geA, topA, headA, basicA, alT, alS⟩ := gA
  obtain ⟨-, lenB, geB, -, -, -, -, -⟩ := gB
  generalize Q X id l j (p + l + l) = C at *
  generalize hB : Q X id l j (p + l) = B at *
  generalize hA : Q X id l j p = A at *
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  simp only at *
  subst alS
  have SA : (a1, b2) ∈ S (X (id (p + 2 * l))) := by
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

theorem up_good_all (l2 : 2 ≤ l) (k : ℕ) (hist : ∀ j ≤ k, InS (Q X id l j 0)) :
    ∀ j ≤ k, ∀ m, m * l + ((j + 3) * l + 1) ≤ N → Good X id l j (m * l) := by
  intro j
  induction j with
  | zero => intro _ m fit; exact up_good_zero H l2 _ (by simpa using fit)
  | succ j ih =>
    intro hj m fit
    have a1 : (j + 1 + 3) * l = (j + 3) * l + l := by ring
    have a2 : (j + 3) * l = (j + 2) * l + l := by ring
    have a3 : (m + 1) * l = m * l + l := by ring
    have fl := up_flags H j (hist j (by omega))
    have gA := ih (by omega) m (by omega)
    have gB := ih (by omega) (m + 1) (by omega)
    have f0 := fl m (by omega)
    have f1 := fl (m + 1) (by omega)
    rw [a3] at gB f1
    exact up_good_succ H l2 (by omega) gA gB f0.1 f1.1 (f1.2.trans f0.2.symm)

/-- The position after one more round is an answer to the chosen request. -/
theorem up_after (l2 : 2 ≤ l) (k : ℕ) (fit : (k + 4) * l + 1 ≤ N)
    (hist : ∀ j ≤ k, InS (Q X id l j 0)) :
    ∃ q q' : Pos (X (2 * l)), q.1 = Q X id l k 0 ∧ q'.1 = Q X id l (k + 1) 0 ∧
      After (X (2 * l)) q' q ∧ InS (Q X id l (k + 1) 0) := by
  have b1 : (k + 4) * l = (k + 3) * l + l := by ring
  have b2 : (k + 3) * l = (k + 2) * l + l := by ring
  have gA := up_good_all H l2 k hist k le_rfl 0 (by omega)
  have gB := up_good_all H l2 k hist k le_rfl 1 (by omega)
  have fl := up_flags H k (hist k le_rfl) 1 (by omega)
  simp only [Nat.zero_mul, Nat.one_mul] at gA gB fl
  rw [show l = 0 + l by omega] at gB fl
  have SA : Q X id l k 0 ∈ S (X (2 * l)) := by
    obtain ⟨c, hc, m⟩ := hist k le_rfl
    rw [gA.top] at hc
    simp only [Nat.zero_add, id_eq, Option.some.injEq] at hc
    rw [hc]; exact m
  have sc := up_step H l2 (j := k) (p := 0) (by omega) gA (by simpa using gB) (hist k le_rfl)
    (by simpa using fl.1) (by simpa using fl.2)
  have gA' := gA
  obtain ⟨sortA, lenA, -, topA, -, basicA, -, -⟩ := gA'
  simp only [Nat.zero_add, id_eq] at sc topA basicA
  obtain ⟨-, rA, spec⟩ := choice_spec SA basicA
  have ans := sc.1
  rw [ch_eq topA] at ans
  obtain ⟨fin, -⟩ := spec _ ans
  have qs : Q X id l (k + 1) 0 =
      (fList (Q X id l k 0).1 (choice (X (2 * l)) (Q X id l k 0)) (ch (Q X id l k l)) (Q X id l k 0).2,
        (Q X id l k 0).2 + (choice (X (2 * l)) (Q X id l k 0)).length) := by
    rw [Q_succ, ch_eq topA, Nat.zero_add]; rfl
  have topF : (Q X id l (k + 1) 0).1.getLast? = some (X (2 * l)) := by
    rw [qs, fList_last lenA]; exact topA
  have bound : ∀ zs : List Ω, zs.Pairwise (· < ·) → zs.getLast? = some (X (2 * l)) →
      ∀ x ∈ zs, x ≤ X (2 * l) := by
    intro zs pz tz x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at tz
    rw [← Option.some.inj tz]
    rcases Nat.lt_or_ge i (zs.length - 1) with h | h
    · exact (List.pairwise_iff_getElem.mp pz _ _ _ _ h).le
    · exact le_of_eq (by congr 1; omega)
  refine ⟨⟨_, bound _ sortA topA⟩, ⟨_, bound _ sc.2.1.1 topF⟩, rfl, rfl, ?_, X (2 * l), topF, ?_⟩
  · exact ⟨SA, basicA, _, ans, qs⟩
  · rw [qs]; exact fin

end Play

theorem Q_congr {X X' : ℕ → Ω} {l k : ℕ} (h : ∀ i < (k + 2) * l + 1, X i = X' i) :
    Q X id l k 0 = Q X' id l k 0 := by
  have : vals X id 0 ((k + 2) * l + 1) = vals X' id 0 ((k + 2) * l + 1) := by
    apply List.map_congr_left
    intro i hi
    simpa using h i (List.mem_range.mp hi)
  rw [Q, Q, this]

/-- **The spoiler does not win at the start of a homogeneous list with long extensions.** -/
theorem long_never {D : Set Ω} {l : ℕ} (l2 : 2 ≤ l) (d : Ω) (α : Ordinal.{u}) :
    ∀ (k : ℕ) (zs : List Ω), (k + 4) * l + 1 ≤ zs.length → Long assign D (l * α) zs →
      (∀ j ≤ k, InS (Q (zs.getD · d) id l j 0)) →
      (∀ q : Pos (zs.getD (2 * l) d), q.1 = Q (zs.getD · d) id l k 0 → rk q ≤ α) → False := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro k zs fit lng hist hr
  have H := chartUp_of_homogFin d lng.homog
  obtain ⟨q, q', e, e', aft, inS⟩ := up_after H l2 k fit hist
  have lt : rk q' < α := lt_of_lt_of_le (IsWellFounded.rank_lt_of_rel aft) (hr q e)
  have le : (l : Ordinal.{u}) * rk q' + l ≤ l * α := by
    rw [← Ordinal.mul_succ]
    exact mul_le_mul_right (Order.succ_le_of_lt lt) _
  obtain ⟨ys, ly, lng'⟩ := (lng.mono le).ext
  have same : ∀ i < zs.length, (zs ++ ys).getD i d = zs.getD i d := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left hi]
  have b1 : (k + 4) * l = (k + 1 + 2) * l + l := by ring
  have qc : ∀ j ≤ k + 1, Q ((zs ++ ys).getD · d) id l j 0 = Q (zs.getD · d) id l j 0 := by
    intro j hj
    apply Q_congr
    intro i hi
    have := Nat.mul_le_mul_right l (show j + 2 ≤ k + 1 + 2 by omega)
    exact same i (by omega)
  have top : (zs ++ ys).getD (2 * l) d = zs.getD (2 * l) d := by
    have := Nat.mul_le_mul_right l (show 2 ≤ k + 4 by omega)
    exact same _ (by omega)
  refine ih _ lt (k + 1) (zs ++ ys) ?_ lng' ?_ ?_
  · rw [List.length_append, ly]
    have : (k + 1 + 4) * l = (k + 4) * l + l := by ring
    omega
  · intro j hj
    rw [qc j hj]
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact hist j (by omega)
    · obtain rfl : j = k + 1 := by omega
      exact inS
  · rw [top, qc _ le_rfl]
    intro r hr'
    exact le_of_eq (congrArg rk (Subtype.ext (hr'.trans e'.symm)))

/-- **A homogeneous list with long extensions is a fact of every step in the largest image
system.** -/
theorem long_fact {D : Set Ω} {s : List Ω} {l : ℕ} {c : Ω} (top : s.getLast? = some c)
    (lng : ∀ α < cap c, Long assign D α s) (lp : 0 < l) (fit : l < s.length) : Fact s l := by
  have c0 : (0 : Ordinal.{u}) < cap c := by
    have := (Cardinal.lt_ord (o := 0) (c := Order.succ (Cardinal.mk (ℕ ⊕ Set.Iio c)))).mpr
      (by simp)
    exact this
  have hom := (lng 0 c0).homog
  by_cases suit : Suitable s l
  · apply fact_of_not_mem top
    intro mem
    obtain ⟨lenS, l2⟩ := suit
    have srt := hom.1
    have bound : ∀ x ∈ s, x ≤ c := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at top
      rw [← Option.some.inj top]
      rcases Nat.lt_or_ge i (s.length - 1) with h | h
      · exact (List.pairwise_iff_getElem.mp srt _ _ _ _ h).le
      · exact le_of_eq (by congr 1; omega)
    let q : Pos c := ⟨(s, l), bound⟩
    obtain ⟨ys, ly, lng'⟩ := (lng _ (cap_closed c (rk_lt_cap q) l (2 * l))).ext
    have topE : (s ++ ys).getD (2 * l) c = c := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at top
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
      rw [← Option.some.inj top]; congr 1; omega
    have q0 : Q ((s ++ ys).getD · c) id l 0 0 = (s, l) := by
      rw [Q_zero]
      congr 1
      apply List.ext_getElem (by simp [lenS])
      intro i h1 h2
      simp only [vals_length] at h1
      rw [vals_get]
      simp only [id_eq, Nat.zero_add]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
    refine long_never l2 c (rk q) 0 (s ++ ys) (by simp; omega) lng' ?_ ?_
    · intro j hj
      obtain rfl : j = 0 := by omega
      rw [q0]; exact ⟨c, top, mem⟩
    · rw [topE, q0]
      intro r hr
      exact le_of_eq (congrArg rk (Subtype.ext hr))
  · have H := chartUp_of_homogFin c hom
    have b := up_basic H (L := List.range s.length) (l := l) List.pairwise_lt_range
      (by simp) lp (by simpa using fit)
    rw [range_map_getD] at b
    have e : s.getD ((List.range s.length)[(List.range s.length).length - 1]'(by simp; omega)) c = c := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at top
      simp only [List.getElem_range, List.length_range]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact Option.some.inj top
    simp only at b
    rw [e] at b
    exact fact_of_basic top b suit

section Ranks

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawMacroLeaves

/-- **Rank of a pattern from a finite chart with long extensions.** -/
theorem ranked_of_longChart {D : Set Ω} {P : Pat} (v : Valid P)
    (supply : LongChart D (P.length + 2)) : Ranked P := by
  obtain ⟨xs, len, -, lng⟩ := supply assign
  have ne : xs ≠ [] := by intro h; simp [h] at len
  set c := xs.getLast ne with hc
  have top : xs.getLast? = some c := List.getLast?_eq_some_getLast ne
  have c0 : (0 : Ordinal.{u}) < cap c :=
    (Cardinal.lt_ord (o := 0) (c := Order.succ (Cardinal.mk (ℕ ⊕ Set.Iio c)))).mpr (by simp)
  have H := chartUp_of_homogFin c (lng c top 0 c0).homog
  refine ReflectionCompletion.ranked_of_imageCert (imageSystem Ω) (θ := (xs.getD · c)) v
    ⟨fun i j ij hj => H.1 i j ij (by omega), ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  have bd : ∀ x ∈ P[i].1, x < xs.length := fun x hx => by
    have := row.entry_le hx
    omega
  have sub : (P[i].1.map (xs.getD · c)).Sublist xs := by
    have := (sublist_range row.increasing bd).map (xs.getD · c)
    rwa [range_map_getD] at this
  have fits := row.step_fits
  have neR : P[i].1.map (xs.getD · c) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_map, List.length_nil] at this
    omega
  have le : (P[i].1.map (xs.getD · c)).getLast neR ≤ c := by
    have hm := sub.subset (List.getLast_mem neR)
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    rw [← e, hc, List.getLast_eq_getElem]
    rcases Nat.lt_or_ge j (xs.length - 1) with h | h
    · exact (List.pairwise_iff_getElem.mp (lng c top 0 c0).homog.1 _ _ _ _ h).le
    · exact le_of_eq (by congr 1; omega)
  exact long_fact (List.getLast?_eq_some_getLast neR)
    (fun α hα => (lng c top α (hα.trans_le (cap_mono le))).sublist sub) row.step_pos
    (by simpa using (by omega : P[i].2 < P[i].1.length))

/-- **General rank existence from finite charts with long extensions**; each pattern may use its
own well-order. -/
theorem ranked_of_longCharts (supply : ∀ N : ℕ, ∃ (Ω : Type u) (_ : LinearOrder Ω)
    (_ : WellFoundedLT Ω), LongChart (Set.univ : Set Ω) N) : ∀ P : Pat, Valid P → Ranked P := by
  intro P v
  obtain ⟨Ω, o, w, H⟩ := supply (P.length + 2)
  exact ranked_of_longChart v H

end Ranks

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.long_never
#print axioms LogicUnity.CrossRepo.SubtleOmega.long_fact
#print axioms LogicUnity.CrossRepo.SubtleOmega.ranked_of_longChart
#print axioms LogicUnity.CrossRepo.SubtleOmega.ranked_of_longCharts

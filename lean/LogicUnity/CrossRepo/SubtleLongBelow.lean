import LogicUnity.CrossRepo.SubtleLongPlay

/-! Finite charts with long extensions exist strictly below an ω-Erdős well-order.

`longChart_below`: if `Ω → (ω)^{<ω}_2` then for some point `lam` the initial segment below
`lam` has, for every `N` and every assignment, a homogeneous list of `N` points that is long for
all `α` below the `cap` of its last point.

Proof.  Otherwise choose for every `lam` a length `N` and an assignment without such a list.  Take a
chart `X` of `Ω` homogeneous for these choices.  `N` is constant on `X`, the cardinals `|X i|`
increase (`not_small`), and the list `X 0, …, X (n-1)` is homogeneous for the assignment
chosen at `X M`, for `n ≤ M`.  The least failing number of rounds of that list is an ordinal
below `X N`, so by homogeneity it does not depend on `M`; and it drops when `n` grows by one.
That is an infinite descent.

`longChart_strictly_below`: there is a well-order with all the finite charts that is not
ω-Erdős.  So the hypothesis of `ranked_of_longCharts` is met before the first ω-Erdős
cardinal. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.SubtleReflection

universe u

variable {Ω : Type u} [LinearOrder Ω]

theorem HomogOmega.countable (H : HomogOmega Ω) (As : ℕ → List Ω → Set (List Ω × ℕ)) :
    ∃ X : ℕ → Ω, ∀ i, ChartFor (As i) X := by
  obtain ⟨X, hX⟩ := H fun s => {q | (q.1, (Nat.unpair q.2).2) ∈ As (Nat.unpair q.2).1 s}
  refine ⟨X, fun i => ⟨hX.1, fun I J pI pJ IJ i₀ hd p n lo mem => ?_⟩⟩
  have := hX.2 I J pI pJ IJ i₀ hd p (Nat.pair i n) lo (by simpa using mem)
  simpa using this

/-- The points below `b` embed into `ℕ` plus the points below `a`. -/
def Small (a b : Ω) : Prop := Nonempty (Set.Iio b ↪ ℕ ⊕ Set.Iio a)

open Classical in
noncomputable def emb (a b x : Ω) : ℕ ⊕ Set.Iio a :=
  if h : Small a b ∧ x < b then (Classical.choice h.1) ⟨x, h.2⟩ else Sum.inl 0

theorem emb_inj {a b x y : Ω} (s : Small a b) (hx : x < b) (hy : y < b)
    (e : emb a b x = emb a b y) : x = y := by
  unfold emb at e
  rw [dif_pos ⟨s, hx⟩, dif_pos ⟨s, hy⟩] at e
  exact congrArg Subtype.val ((Classical.choice s).injective e)

/-- The order type of the points below `x`. -/
noncomputable def idx [WellFoundedLT Ω] (x : Ω) : Ordinal.{u} :=
  Ordinal.typein (α := Ω) (fun a b => a < b) x

section Below

variable [WellFoundedLT Ω] (Nf : Ω → ℕ) (A : Ω → List Ω → Set (List Ω × ℕ))

/-- The least number of rounds that `xs` does not survive. -/
noncomputable def bad (lam : Ω) (xs : List Ω) : Ordinal.{u} :=
  sInf {α | ¬ Long (A lam) (Set.Iio lam) α xs}

def As : ℕ → List Ω → Set (List Ω × ℕ)
  | 0, s => {q | ∃ lam, s = [lam] ∧ Nf lam = q.2}
  | 1, s => {q | ∃ lam t, s = t ++ [lam] ∧ q ∈ A lam t}
  | 2, s => {q | ∃ lam δ v, s = [lam] ∧ q.1 = δ :: v ∧ bad A lam v = idx δ}
  | 3, s => {_q | ∃ a b, s = [a, b] ∧ ¬ Small a b}
  | 4, s => {q | ∃ a x b, s = [a, x, b] ∧ emb a b x = Sum.inl q.2}
  | 5, s => {q | ∃ a x b δ, s = [a, x, b] ∧ emb a b x = Sum.inr δ ∧ q.1 = [δ.1]}
  | _, _ => ∅

variable {Nf A} {X : ℕ → Ω} (H : ∀ i, ChartFor (As Nf A i) X)
include H

/-- The cardinals of the chart points increase. -/
theorem not_small {i j : ℕ} (ij : i < j) : ¬ Small (X i) (X j) := by
  intro sm
  have up : ∀ a b : ℕ, a < b → X a < X b := fun a b h => (H 0).1 h
  have sm2 : Small (X i) (X (j + 2)) := by
    by_contra no
    have := (H 3).2 [i, j] [i, j + 2] (by simpa using ij) (by simp; omega) (by simp) i rfl [] 0
      (by simp) ⟨X i, X (j + 2), rfl, no⟩
    obtain ⟨a, b, e, h⟩ := this
    simp at e
    rw [← e.1, ← e.2] at h
    exact h sm
  have same : emb (X i) (X (j + 2)) (X j) = emb (X i) (X (j + 2)) (X (j + 1)) := by
    cases hv : emb (X i) (X (j + 2)) (X (j + 1)) with
    | inl m =>
      obtain ⟨a, x, b, e, h⟩ := (H 4).2 [i, j, j + 2] [i, j + 1, j + 2] (by simp; omega)
        (by simp; omega) (by simp) i rfl [] m (by simp) ⟨_, _, _, rfl, hv⟩
      simp at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact h
    | inr δ =>
      obtain ⟨a, x, b, δ', e, h, h'⟩ := (H 5).2 [i, j, j + 2] [i, j + 1, j + 2] (by simp; omega)
        (by simp; omega) (by simp) i rfl [δ.1] 0 (by
          intro x hx; rw [List.mem_singleton.mp hx]; exact δ.2) ⟨_, _, _, δ, rfl, hv, rfl⟩
      simp at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rw [h]
      simp at h'
      rw [Subtype.ext h']
  exact (up _ _ (by omega : j < j + 1)).ne (emb_inj sm2 (up _ _ (by omega)) (up _ _ (by omega)) same)

/-- An ordinal below the `cap` of a chart point is the index of a point below any later one. -/
theorem below_cap {i j : ℕ} (ij : i < j) {α : Ordinal.{u}} (h : α < cap (X i)) :
    ∃ δ < X j, idx δ = α := by
  have c1 : Cardinal.mk (ℕ ⊕ Set.Iio (X i)) < Cardinal.mk (Set.Iio (X j)) := by
    by_contra! le
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp le
    exact not_small H ij ⟨f⟩
  have c2 : cap (X i) ≤ idx (X j) := by
    rw [cap, Cardinal.ord_le]
    exact Order.succ_le_of_lt c1
  have lt := h.trans_le c2
  obtain ⟨δ, hδ⟩ := Ordinal.typein_surj (α := Ω) (fun a b => a < b)
    (lt.trans (Ordinal.typein_lt_type _ _))
  refine ⟨δ, ?_, hδ⟩
  rw [← hδ] at lt
  exact (Ordinal.typein_lt_typein (α := Ω) (fun a b => a < b)).mp lt

theorem init_homog {n M : ℕ} (nM : n ≤ M) : HomogFin (A (X M)) ((List.range n).map X) := by
  have mono := (H 0).1
  refine ⟨by rw [List.pairwise_map]; exact List.pairwise_lt_range.imp fun h => mono h, ?_⟩
  intro s t hs ht st x hx p m lo mem
  obtain ⟨I, hI, rfl⟩ := List.sublist_map_iff.mp hs
  obtain ⟨J, hJ, rfl⟩ := List.sublist_map_iff.mp ht
  have pI := List.pairwise_lt_range.sublist hI
  have pJ := List.pairwise_lt_range.sublist hJ
  have lt : ∀ {K : List ℕ}, K.Sublist (List.range n) → ∀ k ∈ K, k < M := fun h k hk =>
    lt_of_lt_of_le (List.mem_range.mp (h.subset hk)) nM
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at st
  have IJ : List.Forall₂ (· ≤ ·) I J := st.imp fun _ _ h => mono.le_iff_le.mp h
  rw [List.head?_map] at hx
  obtain ⟨i₀, hi, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨lam, t, e, h⟩ := (H 1).2 (I ++ [M]) (J ++ [M])
    (List.pairwise_append.mpr ⟨pI, by simp, fun a ha b hb => by simp at hb; rw [hb]; exact lt hI a ha⟩)
    (List.pairwise_append.mpr ⟨pJ, by simp, fun a ha b hb => by simp at hb; rw [hb]; exact lt hJ a ha⟩)
    (List.rel_append IJ (by simp)) i₀ (by rw [List.head?_append, hi]; rfl) p m lo
    ⟨X M, J.map X, by simp, mem⟩
  rw [List.map_append] at e
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp)
  simp at e2
  rw [e1, e2]; exact h

/-- The contradiction: every chosen assignment fails, on a chart of `Ω`. -/
theorem no_failures (fail : ∀ lam xs, xs.length = Nf lam → (∀ x ∈ xs, x < lam) →
    ∃ c, xs.getLast? = some c ∧ ∃ α < cap c, ¬ Long (A lam) (Set.Iio lam) α xs) : False := by
  have mono := (H 0).1
  set N := Nf (X 0) with hN
  have NM : ∀ M, Nf (X M) = N := by
    intro M
    obtain ⟨lam, e, h⟩ := (H 0).2 [0] [M] (by simp) (by simp) (by simp) 0 rfl [] (Nf (X M)) (by simp)
      ⟨X M, rfl, rfl⟩
    simp at e
    rw [← e] at h
    exact h.symm
  have len : ∀ n, ((List.range n).map X).length = n := by simp
  have under : ∀ {n M}, n ≤ M → ∀ x ∈ (List.range n).map X, x < X M := by
    intro n M h x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact mono (lt_of_lt_of_le (List.mem_range.mp hk) h)
  have N1 : 0 < N := by
    by_contra h
    obtain ⟨c, hc, -⟩ := fail (X 0) ((List.range 0).map X) (by rw [len]; omega) (under le_rfl)
    simp at hc
  -- the failing rounds stay below the cap of the first block and drop with `n`
  have start : ∀ M, N ≤ M → ∃ α < cap (X (N - 1)),
      ¬ Long (A (X M)) (Set.Iio (X M)) α ((List.range N).map X) := by
    intro M hM
    obtain ⟨c, hc, α, hα, h⟩ := fail (X M) ((List.range N).map X) (by rw [len, NM]) (under hM)
    refine ⟨α, ?_, h⟩
    rw [List.getLast?_eq_getElem?, len, List.getElem?_eq_getElem (by rw [len]; omega)] at hc
    simp at hc
    rwa [hc]
  have drop : ∀ n M, n < M → (∃ α, ¬ Long (A (X M)) (Set.Iio (X M)) α ((List.range n).map X)) →
      (∃ α, ¬ Long (A (X M)) (Set.Iio (X M)) α ((List.range (n + 1)).map X)) ∧
        bad A (X M) ((List.range (n + 1)).map X) < bad A (X M) ((List.range n).map X) := by
    intro n M nM ne
    have mem : ¬ Long (A (X M)) (Set.Iio (X M)) (bad A (X M) ((List.range n).map X))
      ((List.range n).map X) := csInf_mem (s := {α | ¬ Long (A (X M)) (Set.Iio (X M)) α _}) ne
    rw [long_iff] at mem
    push Not at mem
    obtain ⟨β, hβ, h⟩ := mem (init_homog H nM.le)
    have no := h (X n) (mono nM) (under le_rfl)
    have e : (List.range n).map X ++ [X n] = (List.range (n + 1)).map X := by
      rw [List.range_succ, List.map_append]; rfl
    rw [e] at no
    exact ⟨⟨β, no⟩, lt_of_le_of_lt (csInf_le' no) hβ⟩
  have all : ∀ k M, N + k ≤ M →
      (∃ α, ¬ Long (A (X M)) (Set.Iio (X M)) α ((List.range (N + k)).map X)) ∧
        bad A (X M) ((List.range (N + k)).map X) < cap (X (N - 1)) := by
    intro k
    induction k with
    | zero =>
      intro M hM
      obtain ⟨α, hα, h⟩ := start M (by omega)
      exact ⟨⟨α, h⟩, lt_of_le_of_lt (csInf_le' h) hα⟩
    | succ k ih =>
      intro M hM
      obtain ⟨h1, h2⟩ := ih M (by omega)
      obtain ⟨h3, h4⟩ := drop (N + k) M (by omega) h1
      exact ⟨h3, h4.trans h2⟩
  have indep : ∀ k M, N + k ≤ M → bad A (X (M + 1)) ((List.range (N + k)).map X) =
      bad A (X M) ((List.range (N + k)).map X) := by
    intro k M hM
    obtain ⟨δ, hδ, e⟩ := below_cap H (show N - 1 < M by omega) (all k (M + 1) (by omega)).2
    obtain ⟨lam, δ', v, e1, e2, h⟩ := (H 2).2 [M] [M + 1] (by simp) (by simp) (by simp) M rfl
      (δ :: (List.range (N + k)).map X) 0 (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hδ
        · exact under hM x hx) ⟨X (M + 1), δ, _, rfl, rfl, e.symm⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e1 e2
    obtain ⟨rfl, rfl⟩ := e2
    rw [← e, ← h, e1]
  have anti : StrictAnti fun k => bad A (X (N + k)) ((List.range (N + k)).map X) := by
    apply strictAnti_nat_of_succ_lt
    intro k
    have h1 := (drop (N + k) (N + k + 1) (by omega) (all k _ (by omega)).1).2
    rw [indep k (N + k) le_rfl] at h1
    exact h1
  exact not_strictAnti_of_wellFoundedLT _ anti

end Below

variable [WellFoundedLT Ω]

/-- **Some initial segment has all finite charts with long extensions.** -/
theorem longChart_below (E : ErdosOmega Ω) : ∃ lam : Ω, ∀ N, LongChart (Set.Iio lam) N := by
  by_contra no
  push Not at no
  choose Nf h using no
  unfold LongChart at h
  push Not at h
  choose A hA using h
  obtain ⟨X, H⟩ := (homogOmega_of_erdosOmega E).countable (As Nf A)
  refine no_failures H fun lam xs len lt => ?_
  obtain ⟨c, hc, α, hα, hn⟩ := hA lam xs len lt
  exact ⟨c, hc, α, hα, hn⟩

/-! ### Passing to the initial segment as a well-order of its own -/

omit [WellFoundedLT Ω] in
theorem long_transfer {lam : Ω} (A' : List (Set.Iio lam) → Set (List (Set.Iio lam) × ℕ))
    (α : Ordinal.{u}) : ∀ xs : List (Set.Iio lam),
    Long (fun s : List Ω => {q | ∃ s' p', s = s'.map Subtype.val ∧ q.1 = p'.map Subtype.val ∧
      (p', q.2) ∈ A' s'}) (Set.Iio lam) α (xs.map Subtype.val) → Long A' Set.univ α xs := by
  have inj : Function.Injective (List.map (Subtype.val : Set.Iio lam → Ω)) :=
    List.map_injective_iff.mpr Subtype.val_injective
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro xs h
  obtain ⟨⟨srt, hom⟩, ex⟩ := long_iff.mp h
  refine long_iff.mpr ⟨⟨(List.pairwise_map.mp srt).imp fun h => h, ?_⟩, fun β hβ => ?_⟩
  · intro s t hs ht st x hx p n lo mem
    obtain ⟨s', p', e1, e2, m⟩ := hom _ _ (hs.map _) (ht.map _) (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact st) x.1
      (by rw [List.head?_map, hx]; rfl) (p.map Subtype.val) n (by
        intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact lo z' hz') ⟨t, p, rfl, rfl, mem⟩
    rw [inj e1, inj e2]; exact m
  · obtain ⟨y, hy, lt, l⟩ := ex β hβ
    refine ⟨⟨y, hy⟩, trivial, fun x hx => lt x.1 (List.mem_map_of_mem hx), ih β hβ _ ?_⟩
    simpa using l

omit [WellFoundedLT Ω] in
theorem longChart_transfer {lam : Ω} {N : ℕ} (h : LongChart (Set.Iio lam) N) :
    LongChart (Set.univ : Set (Set.Iio lam)) N := by
  intro A'
  obtain ⟨xs, len, inD, l⟩ := h fun s => {q | ∃ s' p', s = s'.map Subtype.val ∧
    q.1 = p'.map Subtype.val ∧ (p', q.2) ∈ A' s'}
  obtain ⟨xs', rfl⟩ : ∃ xs' : List (Set.Iio lam), xs = xs'.map Subtype.val :=
    ⟨xs.attach.map fun x => ⟨x.1, inD x.1 x.2⟩, by simp [List.map_map, Function.comp_def]⟩
  refine ⟨xs', by simpa using len, fun _ _ => trivial, fun c hc α hα => ?_⟩
  refine long_transfer A' α xs' (l c.1 (by rw [List.getLast?_map, hc]; rfl) α (hα.trans_le ?_))
  apply Cardinal.ord_le_ord.mpr
  apply Order.succ_le_succ
  refine Cardinal.mk_le_of_injective
    (f := Sum.map id fun x : Set.Iio c => (⟨x.1.1, x.2⟩ : Set.Iio c.1)) ?_
  refine Function.Injective.sumMap Function.injective_id fun x y e => ?_
  simp only [Subtype.mk.injEq] at e
  exact Subtype.ext (Subtype.ext e)

/-- **The finite-chart hypothesis is met strictly before the ω-Erdős property.** -/
theorem longChart_strictly_below (E : ErdosOmega Ω) :
    ∃ (Ω' : Type u) (_ : LinearOrder Ω') (_ : WellFoundedLT Ω'),
      (∀ N, LongChart (Set.univ : Set Ω') N) ∧ ¬ ErdosOmega Ω' := by
  by_cases ex : ∃ lam : Ω, ErdosOmega (Set.Iio lam)
  · obtain ⟨lam, hl, mn⟩ := WellFounded.has_min (wellFounded_lt (α := Ω))
      {lam | ErdosOmega (Set.Iio lam)} ex
    obtain ⟨mu, hmu⟩ := longChart_below (Ω := Set.Iio lam) hl
    refine ⟨Set.Iio mu, inferInstance, inferInstance, fun N => longChart_transfer (hmu N), ?_⟩
    intro bad
    refine mn mu.1 ?_ mu.2
    exact bad.mono (OrderEmbedding.ofStrictMono (fun x : Set.Iio mu =>
      (⟨x.1.1, x.2⟩ : Set.Iio mu.1)) fun x y h => h)
  · obtain ⟨lam, hl⟩ := longChart_below E
    exact ⟨Set.Iio lam, inferInstance, inferInstance, fun N => longChart_transfer (hl N),
      fun h => ex ⟨lam, h⟩⟩

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.longChart_below
#print axioms LogicUnity.CrossRepo.SubtleOmega.longChart_strictly_below

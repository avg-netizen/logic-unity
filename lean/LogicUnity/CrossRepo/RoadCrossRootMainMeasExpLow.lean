import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpPress

/-!
# Low copies, and other index orders, for patterns with the maps x ↦ x·ω^(ω^j)

* `alk_orders`, `alk_infinite`: an n-tuple of points has a copy with the same facts, for all j at once, along every order with at least rb n
  elements; so all infinite orders carry the same patterns.
* `lower`: for a bound N on the numbers j there is a copy along ω with bounded names, and it lies below the given tuple, if the k-th element of the
  order is put for the seed k.
* `minimal_finite'`: along ω every property that depends on the facts with j < N only has finitely many minimal tuples, with one below each tuple.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec val_norm val_inj Nm nf nf_idem nlt ren ltL_iff)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

theorem val_univ (l l' : List ℕ) : val.{0} l < val l' ↔ val.{u} l < val l' := by
  rw [← val_norm.{0} l, ← val_norm.{0} l', ← ltL_iff (norm_dec l) (norm_dec l'), ltL_iff.{u} (norm_dec l) (norm_dec l'), val_norm, val_norm]

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {n : ℕ}

/-- **New seeds and new exponents for a thinned table.** ρ gives the new seeds, l' the new lists of powers. -/
theorem place {S : ℕ → Prop} {T T2 : List (Nm I × (Fin n → ℕ))} (t : Tab T) (sub : T2.Sublist T)
    (run2 : ∀ p, run p 0 T2 = run p 0 T) (hd2 : ∀ a, hd T2 a = hd T a) (f : (Fin n → ℕ) → Fin n → ℕ)
    (hf : ∀ v, Alike (ext0 (f v)) (ext0 v)) (ρ : I → Option J) (h1 : ∀ i ∈ suppT T2, ∃ j, ρ i = some j)
    (h2 : ∀ i ∈ suppT T2, ∀ i' ∈ suppT T2, i < i' → ∀ j j', ρ i = some j → ρ i' = some j' → j < j')
    (l' : Nm I → List ℕ) (k1 : ∀ x ∈ T2, norm (l' x.1) = l' x.1) (k2 : ∀ x ∈ T2, x.1.2 = [] ↔ l' x.1 = [])
    (k3 : ∀ x ∈ T2, ∀ y ∈ T2, val.{0} x.1.2 < val y.1.2 ↔ val.{0} (l' x.1) < val (l' y.1))
    (k4 : ∀ x ∈ T2, ∀ y ∈ T2, ∀ j, S j → (val.{0} x.1.2 + W j = val y.1.2 ↔ val.{0} (l' x.1) + W j = val (l' y.1))) :
    Tab (T2.map fun x => (((x.1.1.bind ρ, l' x.1) : Nm J), f x.2)) ∧
      Alk r h r' h' S (ptT r h T) (ptT r' h' (T2.map fun x => (((x.1.1.bind ρ, l' x.1) : Nm J), f x.2))) := by
  have ov {x} (hx : x ∈ T2) : ∀ i, x.1.1 = some i → i ∈ suppT T2 := over_T (Finset.Subset.refl (suppT T2)) hx
  have n1 {x} (hx : x ∈ T2) := t.1 x (sub.subset hx)
  have n2 {x} (hx : x ∈ T2) : nf (((x.1.1.bind ρ, l' x.1)) : Nm J) = (x.1.1.bind ρ, l' x.1) := Prod.ext rfl (k1 x hx)
  refine same_map r h r' h' t sub run2 hd2 (fun e => ((e.1.bind ρ, l' e) : Nm J)) f hf (fun x hx => n2 hx) (fun x hx => ?_)
    (fun x hx y hy l => ?_) fun x hx y hy j hS => ?_
  · have ox := ov hx
    have k := k2 x hx
    obtain ⟨⟨_ | i, l⟩, v⟩ := x
    · simp only [kind, Option.bind_none, if_true]; simp only [k]
    · obtain ⟨j, e⟩ := h1 i (ox i rfl)
      simp only [kind, Option.bind_some, e, k]; simp
  · have ox := ov hx
    have oy := ov hy
    have k := k3 x hx y hy
    rw [nlt_iff] at l ⊢
    obtain ⟨⟨_ | i, l1⟩, v1⟩ := x <;> obtain ⟨⟨_ | i', l2⟩, v2⟩ := y
    · exact k.mp l
    · obtain ⟨j, e⟩ := h1 i' (oy i' rfl)
      simp only [Option.bind_none, Option.bind_some, e]
    · exact absurd l id
    · obtain ⟨j, e⟩ := h1 i (ox i rfl)
      obtain ⟨j', e'⟩ := h1 i' (oy i' rfl)
      simp only [Option.bind_some, e, e']
      rcases l with l | ⟨rfl, l⟩
      · exact .inl (h2 i (ox i rfl) i' (oy i' rfl) l j j' e e')
      · exact .inr ⟨Option.some.inj (e.symm.trans e'), k.mp l⟩
  · rw [mj_iff (n1 hy), mj_iff (n2 hy), k4 x hx y hy j hS]
    refine and_congr_left fun _ => ?_
    have ox := ov hx
    have oy := ov hy
    obtain ⟨⟨_ | i, l1⟩, v1⟩ := x <;> obtain ⟨⟨_ | i', l2⟩, v2⟩ := y
    · exact iff_of_true rfl rfl
    · obtain ⟨j, e⟩ := h1 i' (oy i' rfl)
      exact iff_of_false (by simp) (by simp [e])
    · obtain ⟨j, e⟩ := h1 i (ox i rfl)
      exact iff_of_false (by simp) (by simp [e])
    · obtain ⟨j, e⟩ := h1 i (ox i rfl)
      obtain ⟨j', e'⟩ := h1 i' (oy i' rfl)
      simp only [Option.bind_some, e, e', Option.some.injEq]
      constructor
      · rintro rfl; exact Option.some.inj (e'.symm.trans e)
      · rintro rfl
        rcases lt_trichotomy i i' with c | c | c
        · exact absurd (h2 i (ox i rfl) i' (oy i' rfl) c j' j' e e') (lt_irrefl _)
        · exact c.symm
        · exact absurd (h2 i' (oy i' rfl) i (ox i rfl) c j' j' e' e) (lt_irrefl _)

/-- The rank of i in A. -/
def rk (A : Finset I) (i : I) : ℕ := (A.filter (· < i)).card

theorem rk_lt {A : Finset I} {i i' : I} (hi : i ∈ A) (l : i < i') : rk A i < rk A i' :=
  Finset.card_lt_card ⟨fun k hk => by rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans l⟩, fun c =>
    lt_irrefl _ (Finset.mem_filter.mp (c (Finset.mem_filter.mpr ⟨hi, l⟩))).2⟩

theorem rk_card {A : Finset I} {i : I} (hi : i ∈ A) : rk A i < A.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun c => lt_irrefl _ (Finset.mem_filter.mp (c hi)).2⟩

theorem suppT_card (T : List (Nm I × (Fin n → ℕ))) : (suppT T).card ≤ T.length := by
  unfold suppT supp
  refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (List.length_map _).le)

theorem ptT_lists {x : Fin n → (plus r h).Iter I} {T T' : List (Nm I × (Fin n → ℕ))} (e : T = T') (hx : x = ptT r h T) : x = ptT r h T' := e ▸ hx

/-- **An n-tuple has a copy along every order with at least rb n elements**, with the same facts for all j at once. -/
theorem alk_orders {c : Fin (rb n) → J} (hc : StrictMono c) (x : Fin n → (plus r h).Iter I) :
    ∃ y : Fin n → (plus r' h').Iter J, Alk r h r' h' (fun _ => True) x y := by
  obtain ⟨T, t, rfl⟩ := exists_table r h x
  obtain ⟨T2, sub, run2, len, hd2⟩ := thin_head T
  have small {i} (hi : i ∈ suppT T2) : rk (suppT T2) i < rb n := (rk_card hi).trans_le ((suppT_card T2).trans len)
  exact ⟨_, (place r h r' h' t sub run2 hd2 id (fun v => alike_refl _)
    (fun i => if hi : rk (suppT T2) i < rb n then some (c ⟨_, hi⟩) else none) (fun i hi => ⟨_, dif_pos (small hi)⟩)
    (fun i hi i' hi' l j j' e e' => by
      rw [dif_pos (small hi)] at e
      rw [dif_pos (small hi')] at e'
      rw [← Option.some.inj e, ← Option.some.inj e']
      exact hc (rk_lt hi l))
    Prod.snd (fun x hx => congrArg Prod.snd (t.1 x (sub.subset hx))) (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    fun _ _ _ _ _ _ => Iff.rfl).2⟩

/-- **All infinite index orders carry the same patterns**, for all j at once. -/
theorem alk_infinite [Infinite J] (x : Fin n → (plus r h).Iter I) : ∃ y : Fin n → (plus r' h').Iter J, Alk r h r' h' (fun _ => True) x y := by
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq J (rb n)
  exact alk_orders r h r' h' (c := F.orderEmbOfFin hF) (F.orderEmbOfFin hF).strictMono x

end

/-! ### Low copies -/

/-- Few rows, small entries, few seeds, short exponents with small powers. -/
def Lw (n N : ℕ) (T : List (Nm ℕ × (Fin n → ℕ))) : Prop :=
  T.length ≤ rb n ∧ ∀ y ∈ T, (∀ i, y.1.1 = some i → i < rb n) ∧ y.1.2.length ≤ lb (rb n) N ∧ (∀ k ∈ y.1.2, k < pb (rb n) N) ∧
    ∀ a, y.2 a ≤ vb n

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

theorem nmT_ren {J : Type w} (f : I → J) (T : List (Nm I × (Fin n → ℕ))) (a : Fin n) :
    nmT (T.map fun x => (ren f x.1, x.2)) a = (nmT T a).map (ren f) := by
  simp only [nmT, List.map_flatMap, List.flatMap_map, List.map_replicate]

/-- en k is the k-th element of a set that starts like the order: en (rank of i in A) ≤ i. -/
def Enum (en : ℕ → I) (A : Finset I) : Prop := (∀ i ∈ A, en (rk A i) ≤ i) ∧ ∀ k < A.card, ∀ m < k, en m < en k

/-- **Low copies.** -/
theorem lower (N : ℕ) (x : Fin n → (plus r h).Iter I) : ∃ (A : Finset I) (T' : List (Nm ℕ × (Fin n → ℕ))), Tab T' ∧ Lw n N T' ∧
    (∀ y ∈ T', ∀ i, y.1.1 = some i → i < A.card) ∧ Alk r h r h (· < N) x (ptT r h T') ∧
    ∀ en : ℕ → I, Enum en A → ∀ a, pt r h ((nmT T' a).map (ren en)) ≤ x a := by
  classical
  obtain ⟨T, t, rfl⟩ := exists_table r h x
  obtain ⟨T2, sub, run2, len, hd2⟩ := thin_head T
  choose f f1 f2 f3 using fun v : Fin n → ℕ => small_vec v
  let A := suppT T2
  have cA : A.card ≤ rb n := (suppT_card T2).trans len
  -- the lists of powers, filled up to rb n lists
  let l : Fin (rb n) → List ℕ := fun i => if hi : i.val < T2.length then (T2[i.val]).1.2 else []
  have ln (i) : norm (l i) = l i := by
    simp only [l]
    split
    · exact congrArg Prod.snd (t.1 _ (sub.subset (List.getElem_mem _)))
    · rfl
  obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := low_pow.{0} (rb n) N l ln
  have ex (e : Nm I) : ∃ i : Option (Fin (rb n)), (∃ x ∈ T2, x.1 = e) → ∃ k, i = some k ∧ l k = e.2 := by
    by_cases c : ∃ x ∈ T2, x.1 = e
    · obtain ⟨x, hx, rfl⟩ := c
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem hx
      exact ⟨some ⟨k, hk.trans_le len⟩, fun _ => ⟨_, rfl, by simp only [l, hk, dif_pos, e]⟩⟩
    · exact ⟨none, fun c' => absurd c' c⟩
  choose ix hix using ex
  let l' : Nm I → List ℕ := fun e => match ix e with | some k => m k | none => []
  have hl {x} (hx : x ∈ T2) : ∃ k, l' x.1 = m k ∧ l k = x.1.2 := by
    obtain ⟨k, e1, e2⟩ := hix x.1 ⟨x, hx, rfl⟩
    exact ⟨k, by simp only [l', e1], e2⟩
  let ρ : I → Option ℕ := fun i => some (rk A i)
  obtain ⟨tab, alk⟩ := place r h r h (S := (· < N)) t sub run2 hd2 f (fun v => fun a b c => ⟨(f2 v a b c).1.symm, (f2 v a b c).2.symm⟩) ρ (fun i _ => ⟨_, rfl⟩)
    (fun i hi i' _ lt j j' e e' => by
      rw [← Option.some.inj e, ← Option.some.inj e']; exact rk_lt hi lt)
    l' (fun x hx => by obtain ⟨k, e, -⟩ := hl hx; rw [e]; exact m1 k)
    (fun x hx => by obtain ⟨k, e, e'⟩ := hl hx; rw [e, ← e']; exact m5 k)
    (fun x hx y hy => by
      obtain ⟨k, e, e'⟩ := hl hx
      obtain ⟨k2, e2, e2'⟩ := hl hy
      rw [e, ← e', e2, ← e2']; exact m3 k k2)
    (fun x hx y hy j hj => by
      obtain ⟨k, e, e'⟩ := hl hx
      obtain ⟨k2, e2, e2'⟩ := hl hy
      rw [e, ← e', e2, ← e2']; exact m4 k k2 j hj)
  set T' := T2.map fun x => (((x.1.1.bind ρ, l' x.1) : Nm ℕ), f x.2) with hT'
  have ov {x} (hx : x ∈ T2) : ∀ i, x.1.1 = some i → i ∈ A := over_T (Finset.Subset.refl A) hx
  have sd : ∀ y ∈ T', ∀ i, y.1.1 = some i → i < A.card := fun y hy i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have ox := ov hx
    obtain ⟨⟨_ | i', l1⟩, v1⟩ := x
    · exact absurd hi (by simp)
    · have : rk A i' = i := by simpa [ρ] using hi
      rw [← this]; exact rk_card (ox i' rfl)
  refine ⟨A, T', tab, ⟨(List.length_map _).trans_le len, fun y hy => ⟨fun i hi => (sd y hy i hi).trans_le cA, ?_⟩⟩, sd, alk, fun en hen a => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k, e, -⟩ := hl hx
    simp only [e]
    exact ⟨(m6 k).1, (m6 k).2, fun a => f3 _ a⟩
  · -- values at a sample
    let F := suppT T ∪ (Finset.range A.card).image en
    obtain ⟨s, g⟩ := fine_nonempty r h F
    have subT : suppT T ⊆ F := Finset.subset_union_left
    have o' : ∀ e ∈ (nmT T' a).map (ren en), Over F e := fun e he i hi => by
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      obtain ⟨y, hy, rfl, -⟩ := mem_nmT he0
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (sd y hy k hk)))
    rw [ptT, ← not_lt, lt_at r h g (over_nmT subT a) o', not_lt, ev_nmT h subT g, ev_sm h g o', ← nmT_ren, sm_nmT]
    refine le_trans ?_ (vl_sublist a sub)
    refine vl_forall₂ a ?_
    rw [hT', List.map_map, List.forall₂_map_left_iff]
    refine List.forall₂_same.mpr fun x hx => ⟨?_, f1 _ a⟩
    have ox := ov hx
    obtain ⟨k, e, e'⟩ := hl hx
    have vle : val.{u} (l' x.1) ≤ val x.1.2 := by
      rw [e, ← e', ← not_lt, ← val_univ, not_lt]; exact m2 k
    obtain ⟨⟨_ | i, l1⟩, v1⟩ := x
    · exact vle
    · have iA := ox i rfl
      have iF : i ∈ F := subT (by
        have := over_T (Finset.Subset.refl (suppT T)) (sub.subset hx) i rfl; exact this)
      have le : (s (en (rk A i)) : Ordinal.{u}) ≤ s i := by
        rcases (hen.1 i iA).eq_or_lt with c | c
        · rw [c]
        · exact (Subtype.coe_lt_coe.mpr (g.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (rk_card iA)))) i iF c)).le
      exact add_le_add le vle

theorem enum_id (A : Finset ℕ) : Enum id A := by
  refine ⟨fun i _ => ?_, fun k _ m l => l⟩
  have : A.filter (· < i) ⊆ Finset.range i := fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  exact (Finset.card_le_card this).trans (Finset.card_range i).le

/-- **Along ω there is a low copy below every tuple.** -/
theorem lower_nat (N : ℕ) (x : Fin n → (plus r h).Iter ℕ) : ∃ T', Tab T' ∧ Lw n N T' ∧ Alk r h r h (· < N) x (ptT r h T') ∧
    ∀ a, ptT r h T' a ≤ x a := by
  obtain ⟨A, T', t, lw, -, al, le⟩ := lower r h N x
  refine ⟨T', t, lw, al, fun a => ?_⟩
  have := le id (enum_id A) a
  rwa [show (ren id : Nm ℕ → Nm ℕ) = id from funext fun ⟨o, l⟩ => by simp [ren], List.map_id] at this

/-- The property depends only on the facts with j in S. -/
def FactS (S : ℕ → Prop) (R : (Fin n → (plus r h).Iter I) → Prop) : Prop := ∀ x y, Alk r h r h S x y → R x → R y

theorem lw_finite (n N : ℕ) : {T : List (Nm ℕ × (Fin n → ℕ)) | Lw n N T}.Finite := by
  let S1 : Set (Option ℕ) := insert none (some '' Set.Iio (rb n))
  let S2 : Set (List ℕ) := {l | l.length ≤ lb (rb n) N ∧ ∀ k ∈ l, k ∈ Set.Iio (pb (rb n) N)}
  let S : Set (Nm ℕ × (Fin n → ℕ)) := (S1 ×ˢ S2) ×ˢ {v | ∀ a, v a ∈ Set.Iic (vb n)}
  have fS : S.Finite := ((((Set.finite_Iio _).image _).insert _).prod (lists_finite (Set.finite_Iio _) _)).prod
    (Set.Finite.pi' fun _ => Set.finite_Iic _)
  refine (lists_finite fS (rb n)).subset fun T hT => ⟨hT.1, fun y hy => ⟨⟨?_, (hT.2 y hy).2.1, (hT.2 y hy).2.2.1⟩, (hT.2 y hy).2.2.2⟩⟩
  cases e : y.1.1 with
  | none => exact .inl rfl
  | some i => exact .inr ⟨i, (hT.2 y hy).1 i e, rfl⟩

/-- **Finitely many minimal tuples along ω, and one below each tuple**, for a property that depends on the facts with j < N only. -/
theorem minimal_finite' (N : ℕ) {R : (Fin n → (plus r h).Iter ℕ) → Prop} (hR : FactS r h (· < N) R) :
    {x | IsMin r h R x}.Finite ∧ (∀ x, IsMin r h R x → ∃ T, Lw n N T ∧ x = ptT r h T) ∧
      ∀ x, R x → ∃ y, IsMin r h R y ∧ ∀ a, y a ≤ x a := by
  have low : ∀ x, IsMin r h R x → ∃ T, Lw n N T ∧ x = ptT r h T := fun x m => by
    obtain ⟨T, -, lw, al, le⟩ := lower_nat r h N x
    exact ⟨T, lw, (m.2 _ (hR _ _ al m.1) le).symm⟩
  have finL : {y : Fin n → (plus r h).Iter ℕ | ∃ T, Lw n N T ∧ y = ptT r h T}.Finite :=
    ((lw_finite n N).image fun T => ptT r h T).subset fun y ⟨T, lw, e⟩ => ⟨T, lw, e.symm⟩
  refine ⟨finL.subset low, low, fun x hx => ?_⟩
  let S : Set (Fin n → (plus r h).Iter ℕ) := {y | R y ∧ (∀ a, y a ≤ x a) ∧ ∃ T, Lw n N T ∧ y = ptT r h T}
  have fS : S.Finite := finL.subset fun y m => m.2.2
  obtain ⟨T, -, lw, al, le⟩ := lower_nat r h N x
  obtain ⟨y, hy⟩ := fS.exists_minimal ⟨_, hR _ _ al hx, le, T, lw, rfl⟩
  refine ⟨y, ⟨hy.prop.1, fun z hz l => ?_⟩, hy.prop.2.1⟩
  obtain ⟨T1, -, lw1, al1, le1⟩ := lower_nat r h N z
  have m : ptT r h T1 ∈ S := ⟨hR _ _ al1 hz, fun a => (le1 a).trans ((l a).trans (hy.prop.2.1 a)), T1, lw1, rfl⟩
  have := hy.le_of_le m fun a => (le1 a).trans (l a)
  exact funext fun a => le_antisymm (l a) ((this a).trans (le1 a))

end

end LogicUnity.CrossRepo.MainMeasExp

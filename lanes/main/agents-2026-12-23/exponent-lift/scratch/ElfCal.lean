import ElfBase

/-!
# Calculi of finite closed sets of ordinals with a ceiling

`Cal γ`: **the interface.** Patterns with a size, copies, least copies, a program that compares their points, finite hulls, finitely many names together in one least copy, embeddings, and: each copy is the
image of the least copy under an embedding of γ.

* `Cal.passes`, `Cal.few_level`: its level has the five parts for all α, and finitely many kinds for each size. `Cal.names`: the points of least copies are the ordinals below γ.
* `Cal.from_below`, `Cal.ceiling`: a property of finite tuples that the embeddings keep and reflect occurs below γ if at all.
* `Cal.determined`: a pattern is determined by its least copy.
* `ord`: **the first example: order alone, γ = ω.**
-/

namespace LogicUnity.CrossRepo.MainBenchElf
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (Right)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u v

/-- The first n values. -/
def rng (n : ℕ) (c : ℕ → Ordinal.{u}) : Set Ordinal.{u} := {z | ∃ i < n, c i = z}

theorem rng_congr {n : ℕ} {c c' : ℕ → Ordinal.{u}} (h : ∀ i < n, c i = c' i) : rng n c = rng n c' :=
  Set.ext fun _ => exists_congr fun i => and_congr_right fun hi => by rw [h i hi]

theorem rng_fin (n : ℕ) (c : ℕ → Ordinal.{u}) : (rng n c).Finite := ((Set.finite_Iio n).image c).subset fun _ ⟨i, hi, e⟩ => ⟨i, hi, e⟩

/-- **A calculus of finite closed sets with ceiling γ.** -/
structure Cal (γ : Ordinal.{u}) where
  Pat : Type
  [code : Primcodable Pat]
  size : Pat → ℕ
  size_prim : Primrec size
  few : ∀ n, {D | size D = n}.Finite
  /-- The first `size D` values of the function are a copy of D. -/
  Copy : Pat → (ℕ → Ordinal.{u}) → Prop
  congr : ∀ {D c c'}, Copy D c → (∀ i < size D, c i = c' i) → Copy D c'
  mono : ∀ {D c}, Copy D c → ∀ {i j}, i < j → j < size D → c i < c j
  /-- The least copy. -/
  low : Pat → ℕ → Ordinal.{u}
  low_copy : ∀ D, Copy D (low D)
  low_le : ∀ {D c}, Copy D c → ∀ i < size D, low D i ≤ c i
  low_lt : ∀ D, ∀ i < size D, low D i < γ
  /-- The program. -/
  lt : Pat × ℕ → Pat × ℕ → Bool
  lt_prim : Primrec₂ lt
  lt_iff : Right lt (fun p => low p.1 p.2) fun p => p.2 < size p.1
  hull : ∀ F : Set Ordinal.{u}, F.Finite → ∃ D c, Copy D c ∧ F ⊆ rng (size D) c ∧ (∀ i < size D, ∃ y ∈ F, c i ≤ y) ∧ ∀ D' c', Copy D' c' → F ⊆ rng (size D') c' → rng (size D) c ⊆ rng (size D') c'
  joint : ∀ F : Set Ordinal.{u}, F.Finite → F ⊆ Iio γ → ∃ D, F ⊆ rng (size D) (low D)
  /-- The embeddings, defined on a set of points. -/
  Emb : Set Ordinal.{u} → (Ordinal.{u} → Ordinal.{u}) → Prop
  emb_iff : ∀ {A g}, IsLowerSet A → (Emb A g ↔ ∀ D c, Copy D c → (∀ i < size D, c i ∈ A) → Copy D (g ∘ c))
  embed : ∀ {D c}, Copy D c → ∃ g, Emb (Iio γ) g ∧ ∀ i < size D, g (low D i) = c i
  uniq : ∀ {D D'}, size D = size D' → (∀ i < size D, low D i = low D' i) → D = D'

attribute [instance] Cal.code

/-- Two increasing enumerations of one set are equal. -/
theorem enum_uniq {k k' : ℕ} {e e' : ℕ → Ordinal.{u}} (h : ∀ {i j}, i < j → j < k → e i < e j) (h' : ∀ {i j}, i < j → j < k' → e' i < e' j) (H : rng k e = rng k' e') :
    k = k' ∧ ∀ i < k, e i = e' i := by
  have key {k k' : ℕ} {e e' : ℕ → Ordinal.{u}} (h : ∀ {i j}, i < j → j < k → e i < e j) (h' : ∀ {i j}, i < j → j < k' → e' i < e' j) (H : rng k e = rng k' e') :
      ∀ i, i < k → i < k' ∧ e i = e' i := by
    have le {k : ℕ} {e : ℕ → Ordinal.{u}} (h : ∀ {i j}, i < j → j < k → e i < e j) {i j : ℕ} (ij : i ≤ j) (hj : j < k) : e i ≤ e j := by
      rcases ij.eq_or_lt with rfl | l
      exacts [le_rfl, (h l hj).le]
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      obtain ⟨m, hm, em⟩ := H.subset ⟨i, hi, rfl⟩
      have im : i ≤ m := not_lt.mp fun l => by
        have := (ih m l (l.trans hi)).2
        rw [em] at this; exact (h l hi).ne this
      have hi' := im.trans_lt hm
      obtain ⟨n, hn, en⟩ := H.symm.subset ⟨i, hi', rfl⟩
      have ni : i ≤ n := not_lt.mp fun l => by
        have := (ih n l (l.trans hi)).2
        rw [en] at this; exact (h' l hi').ne this.symm
      exact ⟨hi', le_antisymm ((le h ni hn).trans en.le) ((le h' im hm).trans em.le)⟩
  refine ⟨le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_), fun i hi => (key h h' H i hi).2⟩
  · exact lt_irrefl _ (key h h' H k' l).1
  · exact lt_irrefl _ (key h' h H.symm k l).1

namespace Cal
variable {γ : Ordinal.{u}} (C : Cal γ)

/-- S is closed: it is the set of points of a copy. -/
def Closed (S : Set Ordinal.{u}) : Prop := ∃ D c, C.Copy D c ∧ rng (C.size D) c = S

theorem emb_mono {A : Set Ordinal.{u}} {g : Ordinal.{u} → Ordinal.{u}} (hA : IsLowerSet A) (h : C.Emb A g) : StrictMonoOn g A := by
  intro a ha b hb l
  obtain ⟨D, c, hc, sub, bd, -⟩ := C.hull {a, b} (Set.toFinite _)
  have inA : ∀ i < C.size D, c i ∈ A := fun i hi => by
    obtain ⟨y, hy, k⟩ := bd i hi
    rcases hy with rfl | rfl
    exacts [hA k ha, hA k hb]
  obtain ⟨i, hi, rfl⟩ := sub (Or.inl rfl)
  obtain ⟨j, hj, rfl⟩ := sub (Or.inr rfl)
  have ij : i < j := by
    by_contra q
    rcases (not_lt.mp q).eq_or_lt with rfl | q
    exacts [lt_irrefl _ l, lt_asymm l (C.mono hc q hi)]
  exact C.mono ((C.emb_iff hA).mp h D c hc inA) ij hj

/-- Each finite set below a bound lies in a copy below it. -/
theorem hull_in {A : Set Ordinal.{u}} (hA : IsLowerSet A) {F : Set Ordinal.{u}} (hF : F.Finite) (FA : F ⊆ A) : ∃ D c, C.Copy D c ∧ F ⊆ rng (C.size D) c ∧ ∀ i < C.size D, c i ∈ A := by
  obtain ⟨D, c, hc, sub, bd, -⟩ := C.hull F hF
  exact ⟨D, c, hc, sub, fun i hi => by obtain ⟨y, hy, l⟩ := bd i hi; exact hA l (FA hy)⟩

/-! ### The level -/

/-- A map between worlds, as a map of ordinals. -/
noncomputable def ex {α β : Ordinal.{u}} (g : Iio α → Iio β) (z : Ordinal.{u}) : Ordinal.{u} := by
  classical exact if h : z < α then (g ⟨z, h⟩ : Ordinal.{u}) else 0

theorem ex_val {α β : Ordinal.{u}} (g : Iio α → Iio β) (z : Iio α) : ex g z = g z := by
  unfold ex; exact dif_pos z.2

/-- A finite tuple, as a function. -/
noncomputable def tu {α : Ordinal.{u}} {n : ℕ} (c : Fin n → Iio α) (i : ℕ) : Ordinal.{u} := if h : i < n then (c ⟨i, h⟩ : Ordinal.{u}) else 0

theorem tu_val {α : Ordinal.{u}} {n : ℕ} (c : Fin n → Iio α) {i : ℕ} (h : i < n) : tu c i = c ⟨i, h⟩ := dif_pos h

/-- **The level of a calculus.** Worlds are all ordinals. -/
noncomputable def level : Level.{u+1, u+1} where
  Pat := C.Pat
  code := C.code
  size := C.size
  size_comp := C.size_prim.to_comp
  World := Ordinal.{u}
  Pt α := Iio α
  Copy D _ c := C.Copy D (tu c)
  Emb α _ g := C.Emb (Iio α) (ex g)

variable {C}

theorem occurs_iff {D : C.Pat} {α : Ordinal.{u}} : C.level.Occurs D α ↔ ∀ i < C.size D, C.low D i < α := by
  constructor
  · rintro ⟨(c : Fin (C.size D) → Iio α), hc⟩ i hi
    refine (C.low_le hc i hi).trans_lt ?_
    rw [tu_val c hi]; exact (c ⟨i, hi⟩).2
  · intro h
    exact ⟨fun i => ⟨C.low D i, h i i.2⟩, C.congr (C.low_copy D) fun i hi => (tu_val (α := α) (fun i : Fin (C.size D) => ⟨C.low D i, h i i.2⟩) hi).symm⟩

theorem least_copy {D : C.Pat} {α : Ordinal.{u}} (o : C.level.Occurs D α) : ∃ c : Fin (C.size D) → Iio α, C.level.LeastCopy D α c ∧ ∀ i, (c i : Ordinal.{u}) = C.low D i.val := by
  have h := occurs_iff.mp o
  refine ⟨fun i => ⟨C.low D i.val, h i.val i.2⟩, ⟨C.congr (C.low_copy D) fun i hi => (tu_val (α := α) (fun i : Fin (C.size D) => ⟨C.low D i, h i i.2⟩) hi).symm, fun (d : Fin (C.size D) → Iio α) hd (i : Fin (C.size D)) => ?_⟩, fun _ => rfl⟩
  have := C.low_le hd i.val i.2
  rw [tu_val d i.2] at this; exact this

theorem least_val {D : C.Pat} {α : Ordinal.{u}} {c : Fin (C.size D) → Iio α} (h : C.level.LeastCopy D α c) (i : Fin (C.size D)) : (c i : Ordinal.{u}) = C.low D i.val := by
  obtain ⟨d, hd, e⟩ := least_copy ⟨c, h.1⟩
  rw [← e]; exact congrArg Subtype.val (le_antisymm (h.2 d hd.1 i) (hd.2 c h.1 i))

variable (C)

theorem uniform : C.level.Uniform := by
  have le_iff (D D' : C.Pat) (i j : ℕ) (hi : i < C.size D) (hj : j < C.size D') : (!C.lt (D', j) (D, i)) = true ↔ C.low D i ≤ C.low D' j := by
    rw [← not_lt, ← C.lt_iff (D', j) (D, i) hj hi]; simp
  refine ⟨fun p => !C.lt p.2 p.1, (Primrec.not.comp (C.lt_prim.comp Primrec.snd Primrec.fst)).to_comp, fun w D D' o o' => ?_⟩
  obtain ⟨c, hc, ec⟩ := least_copy o
  obtain ⟨d, hd, ed⟩ := least_copy o'
  refine ⟨c, d, hc, hd, fun (i : Fin (C.size D)) (j : Fin (C.size D')) => (le_iff D D' i j i.2 j.2).trans ?_⟩
  rw [← ec i, ← ed j]; exact Iff.rfl

/-- In every world it is decidable which patterns occur: if α < γ, then α has a name. -/
theorem occ (α : Ordinal.{u}) : C.level.Occ α := by
  classical
  by_cases h : γ ≤ α
  · exact computablePred_of (Computable.const true) fun D => iff_of_true rfl (occurs_iff.mpr fun i hi => (C.low_lt D i hi).trans_le h)
  · obtain ⟨E, hE⟩ := C.joint {α} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr (not_le.mp h))
    obtain ⟨j, hj, e⟩ := hE rfl
    have R : PrimrecPred fun D : C.Pat => ∀ i < C.size D, C.lt (D, i) (E, j) = true :=
      pr_all_lt (P := fun (D : C.Pat) i => C.lt (D, i) (E, j) = true) C.size_prim (Primrec.eq.comp (C.lt_prim.comp (Primrec.pair Primrec.fst Primrec.snd) (Primrec.const (E, j))) (Primrec.const true))
    obtain ⟨_, k⟩ := R
    refine computablePred_of k.to_comp fun (D : C.Pat) => decide_eq_true_iff.trans (Iff.trans ?_ occurs_iff.symm)
    exact forall₂_congr fun i hi => by rw [C.lt_iff (D, i) (E, j) hi hj]; beta_reduce; rw [e]

theorem recover (α β : Ordinal.{u}) : C.level.Recover α β := by
  intro g
  refine Iff.trans ?_ (C.emb_iff (isLowerSet_Iio α)).symm
  have same {D : C.Pat} (c : Fin (C.size D) → Iio α) : ∀ i < C.size D, tu (g ∘ c) i = (ex g ∘ tu c) i := fun i hi => by
    rw [Function.comp, tu_val c hi, ex_val, tu_val _ hi]; rfl
  constructor
  · intro H D c hc b
    let c' : Fin (C.size D) → Iio α := fun i => ⟨c i, b i i.2⟩
    have e : ∀ i < C.size D, c i = tu c' i := fun i hi => (tu_val c' hi).symm
    refine C.congr (H D c' (C.congr hc e)) fun i hi => (same c' i hi).trans ?_
    rw [Function.comp, Function.comp, e i hi]
  · intro H D c hc
    exact C.congr (H D (tu c) hc fun i hi => by rw [tu_val c hi]; exact (c _).2) fun i hi => (same c i hi).symm

/-- **The level of a calculus passes the five parts of the test, for all α.** -/
theorem passes : C.level.Passes := Level.passes_of C.occ C.uniform C.recover

/-- **Finitely many kinds for each size.** -/
theorem few_level : C.level.Few := by
  intro n
  refine ((C.few n).image fun D => fun w : Ordinal.{u} => {c : Fin n → Iio w | C.Copy D (tu c)}).subset ?_
  rintro K ⟨D, e, rfl⟩
  subst e
  exact ⟨D, rfl, rfl⟩

/-- **The points with names are the ordinals below γ.** -/
theorem names (z : Ordinal.{u}) : (∃ D, z ∈ rng (C.size D) (C.low D)) ↔ z < γ := by
  constructor
  · rintro ⟨D, i, hi, rfl⟩; exact C.low_lt D i hi
  · intro h
    obtain ⟨D, hD⟩ := C.joint {z} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr h)
    exact ⟨D, hD rfl⟩

/-- **A pattern is determined by the points of its least copy.** -/
theorem determined {D D' : C.Pat} (h : rng (C.size D) (C.low D) = rng (C.size D') (C.low D')) : D = D' := by
  obtain ⟨e, k⟩ := enum_uniq (C.mono (C.low_copy D)) (C.mono (C.low_copy D')) h
  exact C.uniq e k

/-! ### The ceiling -/

/-- **Each finite tuple is the image of a tuple below γ under an embedding of γ.** -/
theorem from_below {m : ℕ} (ρ : Fin m → Ordinal.{u}) : ∃ (g : Ordinal.{u} → Ordinal.{u}) (ρ' : Fin m → Ordinal.{u}), C.Emb (Iio γ) g ∧ (∀ i, ρ' i < γ) ∧ ρ = g ∘ ρ' := by
  obtain ⟨D, c, hc, sub, -⟩ := C.hull (Set.range ρ) (Set.finite_range ρ)
  obtain ⟨g, hg, k⟩ := C.embed hc
  choose s hs e using fun i => sub ⟨i, rfl⟩
  exact ⟨g, fun i => C.low D (s i), hg, fun i => C.low_lt D _ (hs i), funext fun i => ((k _ (hs i)).trans (e i)).symm⟩

/-- **The ceiling**: a property of m-tuples that the embeddings of γ keep and reflect has an example below γ if it has one at all. -/
theorem ceiling {m : ℕ} {R : (Fin m → Ordinal.{u}) → Prop} (H : ∀ g, C.Emb (Iio γ) g → ∀ ρ, (∀ i, ρ i < γ) → (R (g ∘ ρ) ↔ R ρ)) {ρ : Fin m → Ordinal.{u}} (h : R ρ) :
    ∃ ρ', (∀ i, ρ' i < γ) ∧ R ρ' := by
  obtain ⟨g, ρ', hg, l, rfl⟩ := C.from_below ρ
  exact ⟨ρ', l, (H g hg ρ' l).mp h⟩

end Cal

/-! ### Order alone -/

theorem exists_enum {F : Set Ordinal.{u}} (hF : F.Finite) : ∃ (n : ℕ) (c : ℕ → Ordinal.{u}), (∀ {i j}, i < j → j < n → c i < c j) ∧ rng n c = F := by
  let x := hF.toFinset.orderEmbOfFin rfl
  have rx : Set.range x = F := by rw [Finset.range_orderEmbOfFin]; simp
  refine ⟨hF.toFinset.card, fun i => if h : i < hF.toFinset.card then x ⟨i, h⟩ else 0, fun {i j} l hj => ?_, Set.ext fun z => ?_⟩
  · beta_reduce; rw [dif_pos hj, dif_pos (l.trans hj)]; exact x.strictMono (Fin.mk_lt_mk.mpr l)
  · refine Iff.trans ?_ (Set.ext_iff.mp rx z)
    constructor
    · rintro ⟨i, hi, rfl⟩; beta_reduce; rw [dif_pos hi]; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, i.2, dif_pos i.2⟩

/-- Copies for order alone: increasing sequences. -/
def Inc (n : ℕ) (c : ℕ → Ordinal.{u}) : Prop := ∀ i j, i < j → j < n → c i < c j

theorem inc_le {n : ℕ} {c : ℕ → Ordinal.{u}} (h : Inc n c) : ∀ i < n, (i : Ordinal.{u}) ≤ c i := by
  intro i
  induction i with
  | zero => intro _; rw [Nat.cast_zero]; exact zero_le
  | succ i ih => intro hi; rw [Nat.cast_succ, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt ((ih (by omega)).trans_lt (h i (i+1) (by omega) hi))

/-- **Order alone**: a pattern is a number, all finite sets are closed, the ceiling is ω. -/
noncomputable def ord : Cal.{u} ω where
  Pat := ℕ
  size n := n
  size_prim := Primrec.id
  few n := Set.finite_singleton n
  Copy := Inc
  congr h e i j l hj := by rw [← e i (l.trans hj), ← e j hj]; exact h i j l hj
  mono h _ _ l hj := h _ _ l hj
  low _ i := i
  low_copy _ i j l _ := by beta_reduce; exact_mod_cast l
  low_le h := inc_le h
  low_lt _ i _ := natCast_lt_omega0 i
  lt p q := decide (p.2 < q.2)
  lt_prim := Primrec₂.mk (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).decide
  lt_iff p q _ _ := by simp
  hull F hF := by
    obtain ⟨n, c, h, rfl⟩ := exists_enum hF
    exact ⟨n, c, fun _ _ => h, subset_rfl, fun i hi => ⟨_, ⟨i, hi, rfl⟩, le_rfl⟩, fun _ _ _ k => k⟩
  joint F hF h := by
    rcases F.eq_empty_or_nonempty with rfl | ne
    · exact ⟨0, Set.empty_subset _⟩
    · obtain ⟨m, hm, k⟩ := Set.exists_max_image F id hF ne
      obtain ⟨n, rfl⟩ := lt_omega0.mp (h hm)
      refine ⟨n+1, fun z hz => ?_⟩
      obtain ⟨i, rfl⟩ := lt_omega0.mp (h hz)
      exact ⟨i, Nat.lt_succ_of_le (by have := k _ hz; simp only [id] at this; exact_mod_cast this), rfl⟩
  Emb A g := StrictMonoOn g A
  emb_iff {A g} hA := by
    constructor
    · intro H D c hc b i j l hj
      exact H (b i (l.trans hj)) (b j hj) (hc i j l hj)
    · intro H a ha b hb l
      have := H 2 (fun i => if i = 0 then a else b) (fun i j ij hj => by
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        simpa using l) (fun i _ => by split; exacts [ha, hb]) 0 1 (by omega) (by omega)
      simpa using this
  embed {n c} hc := by
    classical
    obtain ⟨B, hB⟩ := (rng_fin n c).bddAbove
    let g : Ordinal.{u} → Ordinal.{u} := fun z => if h : ∃ i < n, (i : Ordinal.{u}) = z then c h.choose else Order.succ B + z
    have g1 (i : ℕ) (hi : i < n) : g i = c i := by
      have h : ∃ j < n, (j : Ordinal.{u}) = i := ⟨i, hi, rfl⟩
      change dite _ _ _ = _
      rw [dif_pos h]; exact congrArg c (by exact_mod_cast h.choose_spec.2)
    have g2 (i : ℕ) (hi : ¬ i < n) : g i = Order.succ B + i := dif_neg (by
      rintro ⟨j, hj, e⟩
      have : j = i := by exact_mod_cast e
      omega)
    refine ⟨g, fun a ha b hb l => ?_, g1⟩
    obtain ⟨i, rfl⟩ := lt_omega0.mp ha
    obtain ⟨j, rfl⟩ := lt_omega0.mp hb
    have l : i < j := by exact_mod_cast l
    by_cases hj : j < n
    · rw [g1 j hj, g1 i (l.trans hj)]; exact hc i j l hj
    · rw [g2 j hj]
      by_cases hi : i < n
      · rw [g1 i hi]; exact (Order.lt_succ_of_le (hB ⟨i, hi, rfl⟩)).trans_le le_self_add
      · rw [g2 i hi]; exact (add_lt_add_iff_left _).mpr (by exact_mod_cast l)
  uniq h _ := h

theorem ord_closed (S : Set Ordinal.{u}) : ord.Closed S ↔ S.Finite := by
  constructor
  · rintro ⟨D, c, -, rfl⟩; exact rng_fin _ _
  · intro h
    obtain ⟨n, c, k, e⟩ := exists_enum h
    exact ⟨n, c, fun _ _ => k, e⟩

#print axioms Cal.passes
#print axioms Cal.few_level
#print axioms Cal.ceiling
#print axioms ord

end LogicUnity.CrossRepo.MainBenchElf

import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcName

/-!
# Finite patterns of points and the shifts of seeds

A pattern with n points is a tuple of points over the finite index order `Fin m`, all of whose indices are
used (`Full`). Its copies along I are its images under increasing maps Fin m → I.

* `exists_origin`, `origin_unique`: every finite tuple is the copy of exactly one pattern.
* `same_iff`: two tuples have the same pattern iff they have the same labels (the constant, or the distance to
  the seed) and the same order of seeds.
* `occurs_iff`: a pattern occurs along I iff I has at least m elements. `agree`: whether a name is below
  another does not depend on θ, on I, or on the copy.
* `least_copy`: along a well-order, a pattern that occurs has a pointwise least copy.
* `recover`: a map that keeps the patterns of all pairs comes from exactly one increasing map of the indices.
* `marks_do_not_recover`: a map can keep the order, the seeds and the constants without being such a map.
-/

namespace LogicUnity.CrossRepo.MainMeasCalc
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

variable {θ : Cardinal.{u}} {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

/-- The index of the seed at or below a point; none for a constant. -/
def idx : Pos θ I → Option I
  | .inl _ => none
  | .inr (i, _) => some i

/-- The constant, or the distance to the seed. -/
def lab : Pos θ I → Pt θ ⊕ Dl.{u}
  | .inl c => .inl c
  | .inr (_, δ) => .inr δ

/-- The seed of p comes before the seed of q. -/
def Before (p q : Pos θ I) : Prop := ∃ i j, idx p = some i ∧ idx q = some j ∧ i < j

theorem pos_ext {p q : Pos θ I} (h : idx p = idx q) (h' : lab p = lab q) : p = q := by
  rcases p with c | ⟨i, δ⟩ <;> rcases q with c' | ⟨j, δ'⟩
  · exact congrArg _ (Sum.inl.inj h')
  · exact absurd h' Sum.inl_ne_inr
  · exact absurd h' Sum.inr_ne_inl
  · obtain rfl : i = j := Option.some.inj h
    obtain rfl : δ = δ' := Sum.inr.inj h'
    rfl

theorem lab_none {p : Pos θ I} : idx p = none ↔ ∃ c, lab p = .inl c := by
  rcases p with c | ⟨i, δ⟩
  · exact iff_of_true rfl ⟨c, rfl⟩
  · exact iff_of_false (by simp [idx]) (by rintro ⟨c, h⟩; exact Sum.inr_ne_inl h)

theorem idx_move (σ : I → J) (p : Pos θ I) : idx (move σ p) = (idx p).map σ := by
  rcases p with c | ⟨i, δ⟩ <;> rfl

theorem lab_move (σ : I → J) (p : Pos θ I) : lab (move σ p) = lab p := by
  rcases p with c | ⟨i, δ⟩ <;> rfl

theorem before_move {σ : I → J} (hσ : StrictMono σ) (p q : Pos θ I) :
    Before (move σ p) (move σ q) ↔ Before p q := by
  rcases p with c | ⟨i, δ⟩ <;> rcases q with c' | ⟨j, δ'⟩
  · exact iff_of_false (fun ⟨_, _, h, _⟩ => nomatch h) (fun ⟨_, _, h, _⟩ => nomatch h)
  · exact iff_of_false (fun ⟨_, _, h, _⟩ => nomatch h) (fun ⟨_, _, h, _⟩ => nomatch h)
  · exact iff_of_false (fun ⟨_, _, _, h, _⟩ => nomatch h) (fun ⟨_, _, _, h, _⟩ => nomatch h)
  · constructor
    · rintro ⟨_, _, h1, h2, l⟩
      obtain rfl := Option.some.inj h1
      obtain rfl := Option.some.inj h2
      exact ⟨i, j, rfl, rfl, hσ.lt_iff_lt.mp l⟩
    · rintro ⟨_, _, h1, h2, l⟩
      obtain rfl := Option.some.inj h1
      obtain rfl := Option.some.inj h2
      exact ⟨_, _, rfl, rfl, hσ l⟩

theorem move_strict {σ : I → J} (hσ : StrictMono σ) : StrictMono (move (θ := θ) σ) := by
  intro p q l
  rcases p with c | ⟨i, δ⟩ <;> rcases q with c' | ⟨j, δ'⟩
  · exact Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mp l)
  · exact Sum.Lex.inl_lt_inr _ _
  · exact absurd l Sum.Lex.not_inr_lt_inl
  · refine Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr ?_)
    rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp l) with k | ⟨k, l⟩
    · exact .inl (hσ k)
    · exact .inr ⟨congrArg σ k, l⟩

theorem move_mono {σ τ : I → J} (h : ∀ i, σ i ≤ τ i) (p : Pos θ I) : move σ p ≤ move τ p := by
  rcases p with c | ⟨i, δ⟩
  · exact le_rfl
  · refine Sum.Lex.inr_le_inr_iff.mpr (Prod.Lex.toLex_le_toLex.mpr ?_)
    rcases (h i).lt_or_eq with l | e
    · exact .inl l
    · exact .inr ⟨e, le_rfl⟩

/-! ### Patterns -/

variable {n : ℕ}

/-- All indices are used. -/
def Full {m : ℕ} (o : Fin n → Pos θ (Fin m)) : Prop := ∀ a, ∃ x, idx (o x) = some a

/-- **Every finite tuple of points is a copy of a pattern.** -/
theorem exists_origin (p : Fin n → Pos θ I) : ∃ (m : ℕ) (o : Fin n → Pos θ (Fin m)) (σ : Fin m → I),
    StrictMono σ ∧ Full o ∧ p = move σ ∘ o := by
  classical
  let K : Finset I := Finset.univ.biUnion fun x => (idx (p x)).toFinset
  have mem (i : I) : i ∈ K ↔ ∃ x, idx (p x) = some i := by simp [K, Option.mem_toFinset]
  let σ := K.orderEmbOfFin rfl
  have ran (i : I) : (∃ a, σ a = i) ↔ ∃ x, idx (p x) = some i := by
    rw [← mem, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin K rfl]; rfl
  have ex (x : Fin n) : ∃ q : Pos θ (Fin K.card), move σ q = p x := by
    rcases e : p x with c | ⟨i, δ⟩
    · exact ⟨.inl c, rfl⟩
    · obtain ⟨a, rfl⟩ := (ran i).mpr ⟨x, by rw [e]; rfl⟩
      exact ⟨.inr (a, δ), rfl⟩
  choose o ho using ex
  refine ⟨_, o, σ, σ.strictMono, fun a => ?_, funext fun x => (ho x).symm⟩
  obtain ⟨x, hx⟩ := (ran _).mp ⟨a, rfl⟩
  refine ⟨x, ?_⟩
  rw [← ho x, idx_move] at hx
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp hx
  rw [hb, σ.injective e]

/-- **The pattern is unique.** -/
theorem origin_unique {m m' : ℕ} {o : Fin n → Pos θ (Fin m)} {o' : Fin n → Pos θ (Fin m')} {σ : Fin m → I}
    {σ' : Fin m' → I} (hσ : StrictMono σ) (hσ' : StrictMono σ') (f : Full o) (f' : Full o')
    (e : move σ ∘ o = move σ' ∘ o') :
    (⟨m, o⟩ : Σ m : ℕ, Fin n → Pos θ (Fin m)) = ⟨m', o'⟩ ∧ range σ = range σ' := by
  have ix (x : Fin n) : (idx (o x)).map σ = (idx (o' x)).map σ' := by
    rw [← idx_move, ← idx_move]; exact congrArg idx (congrFun e x)
  have ran : range σ = range σ' := by
    ext i
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨x, hx⟩ := f a
      have := ix x
      rw [hx] at this
      obtain ⟨b, -, h⟩ := Option.map_eq_some_iff.mp this.symm
      exact ⟨b, h⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨x, hx⟩ := f' a
      have := ix x
      rw [hx] at this
      obtain ⟨b, -, h⟩ := Option.map_eq_some_iff.mp this
      exact ⟨b, h⟩
  have card : m = m' := by
    have h1 := Nat.card_range_of_injective hσ.injective
    have h2 := Nat.card_range_of_injective hσ'.injective
    rw [ran, h2] at h1
    simpa using h1.symm
  subst card
  have es : σ = σ' := (StrictMono.range_inj hσ hσ').mp ran
  subst es
  refine ⟨?_, rfl⟩
  have : o = o' := funext fun x =>
    pos_ext (Option.map_injective hσ.injective (ix x)) (by
      rw [← lab_move σ, ← lab_move σ (o' x)]; exact congrArg lab (congrFun e x))
  rw [this]

/-- The same pattern: copies of one tuple over a finite index order. -/
def Same (p : Fin n → Pos θ I) (q : Fin n → Pos θ J) : Prop :=
  ∃ (m : ℕ) (o : Fin n → Pos θ (Fin m)) (σ : Fin m → I) (τ : Fin m → J),
    StrictMono σ ∧ StrictMono τ ∧ p = move σ ∘ o ∧ q = move τ ∘ o

/-- **Two tuples have the same pattern iff they have the same labels and the same order of seeds.** -/
theorem same_iff (p : Fin n → Pos θ I) (q : Fin n → Pos θ J) :
    Same p q ↔ (∀ x, lab (p x) = lab (q x)) ∧ ∀ x y, Before (p x) (p y) ↔ Before (q x) (q y) := by
  constructor
  · rintro ⟨m, o, σ, τ, hσ, hτ, rfl, rfl⟩
    exact ⟨fun x => by simp only [Function.comp, lab_move],
      fun x y => (before_move hσ _ _).trans (before_move hτ _ _).symm⟩
  · rintro ⟨hl, hb⟩
    obtain ⟨m, o, σ, hσ, f, rfl⟩ := exists_origin p
    choose x hx using f
    have lb (y : Fin n) : lab (o y) = lab (q y) := by rw [← hl y, Function.comp, lab_move]
    have bf (y z : Fin n) : Before (o y) (o z) ↔ Before (q y) (q z) := (before_move hσ _ _).symm.trans (hb y z)
    have some_of {y : Fin n} {a : Fin m} (h : idx (o y) = some a) : ∃ j, idx (q y) = some j := by
      refine Option.ne_none_iff_exists'.mp fun no => ?_
      have := lab_none.mpr ((lb y) ▸ lab_none.mp no)
      rw [h] at this
      exact absurd this (Option.some_ne_none _)
    choose τ hτ using fun a => some_of (hx a)
    refine ⟨m, o, σ, τ, hσ, fun a b l => ?_, rfl, funext fun y => ?_⟩
    · obtain ⟨i, j, h1, h2, l⟩ := (bf _ _).mp ⟨a, b, hx a, hx b, l⟩
      rw [hτ] at h1 h2
      rwa [Option.some.inj h1, Option.some.inj h2]
    · refine pos_ext ?_ (by rw [Function.comp, lab_move, lb])
      rw [Function.comp, idx_move]
      cases e : idx (o y) with
      | none =>
        exact (lab_none.mpr (lb y ▸ lab_none.mp e)).trans rfl
      | some a =>
        obtain ⟨j, hj⟩ := some_of e
        rw [hj]
        refine congrArg some (le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_))
        · obtain ⟨c, d, h1, h2, l⟩ := (bf (x a) y).mpr ⟨_, _, hτ a, hj, l⟩
          rw [hx] at h1; rw [e] at h2
          exact l.ne ((Option.some.inj h1).symm.trans (Option.some.inj h2))
        · obtain ⟨c, d, h1, h2, l⟩ := (bf y (x a)).mpr ⟨_, _, hj, hτ a, l⟩
          rw [hx] at h2; rw [e] at h1
          exact l.ne ((Option.some.inj h1).symm.trans (Option.some.inj h2))

/-- p is a copy of the pattern o. -/
def Copy {m : ℕ} (o : Fin n → Pos θ (Fin m)) (p : Fin n → Pos θ I) : Prop :=
  ∃ σ : Fin m → I, StrictMono σ ∧ p = move σ ∘ o

/-- **Which patterns occur along I**: those with at most as many seeds as I has elements. -/
theorem occurs_iff {m : ℕ} (o : Fin n → Pos θ (Fin m)) :
    (∃ p : Fin n → Pos θ I, Copy o p) ↔ (m : Cardinal.{v}) ≤ #I := by
  constructor
  · rintro ⟨_, σ, hσ, -⟩
    have := Cardinal.mk_le_of_injective (f := fun a : ULift.{v} (Fin m) => σ a.down)
      fun a b e => ULift.ext _ _ (hσ.injective e)
    simpa using this
  · intro h
    obtain ⟨s, hs⟩ : ∃ s : Finset I, s.card = m := by
      rcases finite_or_infinite I with f | f
      · have := Fintype.ofFinite I
        rw [Cardinal.mk_fintype, Nat.cast_le] at h
        obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I)) (n := m)
          (by simpa using h)
        exact ⟨s, hs⟩
      · exact Infinite.exists_subset_card_eq I m
    exact ⟨_, _, (s.orderEmbOfFin hs).strictMono, rfl⟩

/-- **Least copies.** Along a well-order a pattern that occurs has a copy that is pointwise below all others. -/
theorem least_copy [WellFoundedLT I] {m : ℕ} (o : Fin n → Pos θ (Fin m))
    (h : ∃ p : Fin n → Pos θ I, Copy o p) :
    ∃ p : Fin n → Pos θ I, Copy o p ∧ ∀ q : Fin n → Pos θ I, Copy o q → ∀ x, p x ≤ q x := by
  obtain ⟨-, σ₁, h₁, -⟩ := h
  let V (a : Fin m) : Set I := {i | ∃ σ : Fin m → I, StrictMono σ ∧ σ a = i}
  have ne (a : Fin m) : (V a).Nonempty := ⟨_, σ₁, h₁, rfl⟩
  let σ₀ (a : Fin m) : I := wellFounded_lt.min (V a) (ne a)
  have le (σ : Fin m → I) (hσ : StrictMono σ) (a : Fin m) : σ₀ a ≤ σ a :=
    not_lt.mp (wellFounded_lt.not_lt_min (V a) ⟨σ, hσ, rfl⟩)
  have h₀ : StrictMono σ₀ := by
    intro a b l
    obtain ⟨σ, hσ, e⟩ : σ₀ b ∈ V b := wellFounded_lt.min_mem (V b) (ne b)
    rw [← e]
    exact (le σ hσ a).trans_lt (hσ l)
  refine ⟨_, ⟨σ₀, h₀, rfl⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩ x
  exact move_mono (le σ hσ) _

/-- A least copy is unique. -/
theorem least_unique {p q : Fin n → Pos θ I} (h : ∀ x, p x ≤ q x) (h' : ∀ x, q x ≤ p x) : p = q :=
  funext fun x => le_antisymm (h x) (h' x)

/-! ### Agreement between iterates -/

theorem nlt_ren {σ : I → J} (hσ : StrictMono σ) (t t' : Nm I) : nlt (ren σ t) (ren σ t') = nlt t t' := by
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t' <;> try rfl
  simp only [nlt, ren, Option.map_some, hσ.lt_iff_lt, hσ.injective.eq_iff]

theorem nf_ren {K : Type w} {ρ : I → K} (i : Function.Injective ρ) (t t' : Nm I) :
    nf (ren ρ t) = nf (ren ρ t') ↔ nf t = nf t' := by
  obtain ⟨a, l⟩ := t
  obtain ⟨b, l'⟩ := t'
  simp only [nf, ren, Prod.mk.injEq, (Option.map_injective i).eq_iff]

/-- **The patterns of names do not depend on θ, on the index order, or on the copy.** -/
theorem agree (r : θ.IsRegular) (h : ℵ₀ < θ) {θ' : Cardinal.{w}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {m : ℕ}
    {σ : Fin m → I} {τ : Fin m → J} (hσ : StrictMono σ) (hτ : StrictMono τ) (t t' : Nm (Fin m)) :
    (pt r h (ev h (ren σ t)) < pt r h (ev h (ren σ t')) ↔
      pt r' h' (ev h' (ren τ t)) < pt r' h' (ev h' (ren τ t'))) ∧
    (pt r h (ev h (ren σ t)) = pt r h (ev h (ren σ t')) ↔
      pt r' h' (ev h' (ren τ t)) = pt r' h' (ev h' (ren τ t'))) := by
  constructor
  · rw [← nlt_iff, ← nlt_iff, nlt_ren hσ, nlt_ren hτ]
  · rw [pt_eq_iff, pt_eq_iff, nf_ren hσ.injective, nf_ren hτ.injective]

/-! ### What the patterns recover -/

/-- The distance 0. -/
abbrev zd : Dl.{u} := ⟨0, opow_pos _ omega0_pos⟩

theorem same_move {σ : I → J} (hσ : StrictMono σ) (p : Fin n → Pos θ I) : Same p (move σ ∘ p) :=
  (same_iff _ _).mpr ⟨fun _ => (lab_move σ _).symm, fun _ _ => (before_move hσ _ _).symm⟩

/-- **Recovery.** A map of the points that keeps the pattern of every pair is the map of exactly one
increasing map of the indices. -/
theorem recover (g : Pos θ I → Pos θ J) (H : ∀ p q, Same ![p, q] ![g p, g q]) :
    ∃! σ : I → J, StrictMono σ ∧ g = move σ := by
  have hl (p : Pos θ I) : lab p = lab (g p) := ((same_iff _ _).mp (H p p)).1 0
  have hb (p q : Pos θ I) : Before p q ↔ Before (g p) (g q) := ((same_iff _ _).mp (H p q)).2 0 1
  have ex (i : I) : ∃ j, idx (g (Pos.at i zd)) = some j := by
    refine Option.ne_none_iff_exists'.mp fun no => ?_
    have := lab_none.mpr ((hl _) ▸ lab_none.mp no)
    exact absurd this (Option.some_ne_none i)
  choose σ hσ using ex
  have mono : StrictMono σ := fun i j l => by
    obtain ⟨a, b, h1, h2, l⟩ := (hb (Pos.at i zd) (Pos.at j zd)).mp ⟨i, j, rfl, rfl, l⟩
    rw [hσ] at h1 h2
    rwa [Option.some.inj h1, Option.some.inj h2]
  have eq : g = move σ := by
    funext p
    refine pos_ext ?_ (by rw [lab_move, hl])
    rw [idx_move]
    cases e : idx p with
    | none => exact lab_none.mpr (hl p ▸ lab_none.mp e)
    | some i =>
      have ne : idx (g p) ≠ none := fun no => by
        have := lab_none.mpr (hl p ▸ lab_none.mp no)
        rw [e] at this
        exact absurd this (Option.some_ne_none i)
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp ne
      rw [hj]
      refine congrArg some (le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_))
      · obtain ⟨a, b, h1, h2, l⟩ := (hb (Pos.at i zd) p).mpr ⟨_, _, hσ i, hj, l⟩
        rw [e] at h2
        exact l.ne ((Option.some.inj h1).symm.trans (Option.some.inj h2))
      · obtain ⟨a, b, h1, h2, l⟩ := (hb p (Pos.at i zd)).mpr ⟨_, _, hj, hσ i, l⟩
        rw [e] at h1
        exact l.ne ((Option.some.inj h1).symm.trans (Option.some.inj h2))
  refine ⟨σ, ⟨mono, eq⟩, ?_⟩
  rintro τ ⟨-, e⟩
  funext i
  have := hσ i
  rw [e] at this
  exact Option.some.inj this

/-- The same for maps between the iterates. -/
theorem recover_iter {J : Type v} [LinearOrder J] (r : θ.IsRegular) (h : ℵ₀ < θ)
    (g : (order r h).Iter I → (order r h).Iter J)
    (H : ∀ p q, Same ![(iterIso r h).symm p, (iterIso r h).symm q]
      ![(iterIso r h).symm (g p), (iterIso r h).symm (g q)]) :
    ∃ (σ : I → J) (hσ : StrictMono σ), g = (order r h).ext hσ := by
  obtain ⟨σ, ⟨hσ, e⟩, -⟩ := recover (fun p => (iterIso r h).symm (g (iterIso r h p))) fun p q => by
    simpa using H (iterIso r h p) (iterIso r h q)
  refine ⟨σ, hσ, funext fun p => ?_⟩
  obtain ⟨p, rfl⟩ := (iterIso r h).surjective p
  have := congrFun e p
  rw [OrderIso.symm_apply_eq] at this
  exact this.trans (ext_pt r h hσ p).symm

/-! ### Only the order and the seeds -/

/-- The point is a seed. -/
def Mark (p : Pos θ I) : Prop := ∃ i, p = Pos.at i zd

theorem mul_dl (δ : Dl.{u}) : ω * (δ : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by
  obtain ⟨k, l⟩ := dl_lt δ
  refine W_dl (k := k+1) ?_
  rw [W, pow_succ']
  exact mul_lt_mul_of_pos_left l omega0_pos

/-- Seed i plus δ goes to seed i plus ω·δ. -/
noncomputable def stretch : Pos θ I → Pos θ I
  | .inl c => .inl c
  | .inr (i, δ) => .inr (i, ⟨_, mul_dl δ⟩)

/-- **The order, the seeds and the constants do not determine the map**: `stretch` keeps them, fixes every
seed, and is not the map of any map of the indices. -/
theorem marks_do_not_recover [Nonempty I] : StrictMono (stretch (θ := θ) (I := I)) ∧
    (∀ p : Pos θ I, Mark (stretch p) ↔ Mark p) ∧ (∀ i : I, stretch (Pos.at i zd : Pos θ I) = Pos.at i zd) ∧
    (∀ c, stretch (Pos.con c : Pos θ I) = Pos.con c) ∧ ∀ σ : I → I, stretch (θ := θ) ≠ move σ := by
  have z : (⟨ω * ((zd : Dl.{u}) : Ordinal.{u}), mul_dl zd⟩ : Dl.{u}) = zd := Subtype.ext (mul_zero _)
  refine ⟨?_, ?_, ?_, fun _ => rfl, ?_⟩
  · intro p q l
    rcases p with c | ⟨i, δ⟩ <;> rcases q with c' | ⟨j, δ'⟩
    · exact l
    · exact Sum.Lex.inl_lt_inr _ _
    · exact absurd l Sum.Lex.not_inr_lt_inl
    · refine Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr ?_)
      rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp l) with k | ⟨k, l⟩
      · exact .inl k
      · exact .inr ⟨k, mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.mpr l) omega0_pos⟩
  · rintro (c | ⟨i, δ⟩)
    · exact iff_of_false (fun ⟨_, e⟩ => Sum.inl_ne_inr e) (fun ⟨_, e⟩ => Sum.inl_ne_inr e)
    · constructor
      · rintro ⟨j, e⟩
        have e := Sum.inr.inj e
        have e2 : ω * (δ : Ordinal.{u}) = 0 :=
          congrArg (fun q : I × Dl.{u} => (q.2 : Ordinal.{u})) e
        have : δ = zd := Subtype.ext ((mul_eq_zero.mp e2).resolve_left omega0_ne_zero)
        exact ⟨i, by rw [this]; rfl⟩
      · rintro ⟨j, e⟩
        have e := Sum.inr.inj e
        have e2 : δ = zd := congrArg (fun q : I × Dl.{u} => q.2) e
        subst e2
        exact ⟨i, congrArg (fun d => Sum.inr (i, d)) z⟩
  · exact fun i => congrArg (fun d => Sum.inr (i, d)) z
  · intro σ e
    obtain ⟨i⟩ := ‹Nonempty I›
    have one : (1 : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := W_dl (k := 1) (by simp [W])
    have := congrArg lab (congrFun e (Pos.at i ⟨1, one⟩))
    rw [lab_move] at this
    have := congrArg Subtype.val (Sum.inr.inj this)
    have : ω * (1 : Ordinal.{u}) = 1 := this
    rw [mul_one] at this
    exact one_lt_omega0.ne' this

end LogicUnity.CrossRepo.MainMeasCalc

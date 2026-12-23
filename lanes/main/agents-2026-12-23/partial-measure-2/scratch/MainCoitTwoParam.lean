import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartIterate
import Mathlib.Order.Hom.Lex

/-!
# Names with parameters

A function of n further variables with parameters from the iterate along I is given by a name over the index
set I ⊕ₗ Fin n: the first part is the sample point, the second part the variables. This file has what is
needed about such names: substitution, amenability, pressing down and choice in the last variable.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open MixedIter (srt srt_snoc Sup)
open Set

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- A sample point and values of further variables. -/
def join {Ω : Type u} {I : Type v} {J : Type w} (s : I → Ω) (t : J → Ω) : I ⊕ₗ J → Ω :=
  fun k => Sum.elim s t (ofLex k)

section
variable {Ω : Type u} {I : Type v} {J : Type w}

@[simp] theorem join_inl (s : I → Ω) (t : J → Ω) (i : I) : join s t (Sum.inlₗ i) = s i := rfl
@[simp] theorem join_inr (s : I → Ω) (t : J → Ω) (j : J) : join s t (Sum.inrₗ j) = t j := rfl

theorem join_eta (s : I ⊕ₗ J → Ω) : join (fun i => s (Sum.inlₗ i)) (fun j => s (Sum.inrₗ j)) = s := by
  funext k
  rcases h : ofLex k with i | j
  · have : k = Sum.inlₗ i := by rw [← toLex_ofLex k, h]
    subst this; rfl
  · have : k = Sum.inrₗ j := by rw [← toLex_ofLex k, h]
    subst this; rfl

theorem lex_cases (k : I ⊕ₗ J) : (∃ i, k = Sum.inlₗ i) ∨ ∃ j, k = Sum.inrₗ j := by
  rcases h : ofLex k with i | j
  · exact .inl ⟨i, by rw [← toLex_ofLex k, h]⟩
  · exact .inr ⟨j, by rw [← toLex_ofLex k, h]⟩
end

namespace Measured
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω)

section Sets
variable {I : Type v} [LinearOrder I] {J : Type w} [LinearOrder J]

/-- A finite tuple can be put in increasing order. -/
theorem sorted {n : ℕ} (a : Fin n → I) : ∃ (m : ℕ) (c : Fin m → I) (i : Fin n → Fin m), StrictMono c ∧
    a = c ∘ i := by
  let K := Finset.univ.image a
  let c := K.orderEmbOfFin rfl
  have ex (k : Fin n) : ∃ j, c j = a k := by
    have : a k ∈ range c := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem a (Finset.mem_univ k)
    exact this
  choose i hi using ex
  exact ⟨_, c, i, c.strictMono, funext fun k => (hi k).symm⟩

theorem names_increasing {f : (I → Ω) → Ω} (h : f ∈ M.names I) : ∃ (n : ℕ) (g : (Fin n → Ω) → Ω)
    (a : Fin n → I), g ∈ M.fn n ∧ StrictMono a ∧ f = fun s => g (s ∘ a) := by
  obtain ⟨n, g, a, hg, rfl⟩ := h
  obtain ⟨m, c, i, hc, rfl⟩ := sorted a
  exact ⟨m, _, c, M.comp (g := fun k t => t (i k)) hg fun k => M.coord _, hc, rfl⟩

variable {M}

theorem Tame.compl {T : Set (I → Ω)} (h : M.Tame T) : M.Tame Tᶜ := by
  obtain ⟨n, R, a, hR, rfl⟩ := h
  exact ⟨n, _, a, M.compl hR, rfl⟩

/-- Substitution of names in a set. -/
theorem Tame.subst {T : Set (I → Ω)} (h : M.Tame T) {q : I → (J → Ω) → Ω} (hq : ∀ i, q i ∈ M.names J) :
    M.Tame {s | (fun i => q i s) ∈ T} := by
  obtain ⟨n, R, a, hR, rfl⟩ := h
  exact M.tame_names hR (fun k => q (a k)) fun k => hq _

theorem Tame.inter {T T' : Set (I → Ω)} (h : M.Tame T) (h' : M.Tame T') : M.Tame (T ∩ T') := by
  obtain ⟨n, R, a, hR, rfl⟩ := h
  obtain ⟨m, R', a', hR', rfl⟩ := h'
  refine ⟨n + m, _, Fin.append a a', M.inter (M.pull (g := fun k t => t (Fin.castAdd m k)) hR fun k => M.coord _)
    (M.pull (g := fun k t => t (Fin.natAdd n k)) hR' fun k => M.coord _), ?_⟩
  ext s
  have e1 : (fun k => (s ∘ Fin.append a a') (Fin.castAdd m k)) = s ∘ a := by funext k; simp
  have e2 : (fun k => (s ∘ Fin.append a a') (Fin.natAdd n k)) = s ∘ a' := by funext k; simp
  change (s ∘ a ∈ R ∧ s ∘ a' ∈ R') ↔ (fun k => (s ∘ Fin.append a a') (Fin.castAdd m k)) ∈ R ∧
    (fun k => (s ∘ Fin.append a a') (Fin.natAdd n k)) ∈ R'
  rw [e1, e2]

/-- Substitution of names in a name. -/
theorem names_subst {f : (I → Ω) → Ω} (h : f ∈ M.names I) {q : I → (J → Ω) → Ω}
    (hq : ∀ i, q i ∈ M.names J) : (fun s => f fun i => q i s) ∈ M.names J := by
  obtain ⟨n, g, a, hg, rfl⟩ := h
  exact M.comp_names hg (fun k => q (a k)) fun k => hq _

theorem names_reindex {f : (I → Ω) → Ω} (h : f ∈ M.names I) (σ : I → J) :
    (fun s : J → Ω => f fun i => s (σ i)) ∈ M.names J := names_subst h fun i => M.coord_names (σ i)

/-! ### The last variable -/

/-- One further variable. -/
abbrev put {I : Type v} (s : I → Ω) (x : Ω) : I ⊕ₗ Fin 1 → Ω := join s fun _ => x

/-- An increasing tuple in I ⊕ₗ Fin 1 uses the last place at its end only, or not at all. -/
theorem last_cases {n : ℕ} {a : Fin n → I ⊕ₗ Fin 1} (ha : StrictMono a) :
    (∃ b : Fin n → I, a = fun k => Sum.inlₗ (b k)) ∨ ∃ (m : ℕ) (e : n = m + 1) (b : Fin m → I),
      ∀ (s : I → Ω) (x : Ω), (put s x ∘ a) ∘ Fin.cast e.symm = sn (s ∘ b) x := by
  by_cases h : ∃ k, ∃ j, a k = Sum.inrₗ j
  · right
    obtain ⟨k, j, hk⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.2; omega⟩
    have hl : a (Fin.last m) = Sum.inrₗ 0 := by
      rcases lex_cases (a (Fin.last m)) with ⟨i, e⟩ | ⟨j', e⟩
      · have := ha.monotone (Fin.le_last k)
        rw [hk, e] at this
        exact absurd this (Sum.Lex.not_inr_le_inl)
      · rw [e, Subsingleton.elim j' 0]
    have low (k : Fin m) : ∃ i, a k.castSucc = Sum.inlₗ i := by
      rcases lex_cases (a k.castSucc) with e | ⟨j', e⟩
      · exact e
      · have := ha (Fin.castSucc_lt_last k)
        rw [hl, e, Subsingleton.elim j' 0] at this
        exact absurd this (lt_irrefl _)
    choose b hb using low
    refine ⟨m, rfl, b, fun s x => ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · change put s x (a (Fin.last m)) = _
      rw [hl]; simp [sn]
    · change put s x (a k.castSucc) = _
      rw [hb]; simp [sn]
  · left
    have low (k : Fin n) : ∃ i, a k = Sum.inlₗ i :=
      (lex_cases (a k)).resolve_right fun ⟨j, e⟩ => h ⟨k, j, e⟩
    choose b hb using low
    exact ⟨b, funext hb⟩

/-- A set with one more variable: either the variable does not occur, or it is the last place of a relation. -/
theorem Tame.last {T : Set (I ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) :
    (∃ T' : Set (I → Ω), M.Tame T' ∧ ∀ s x, put s x ∈ T ↔ s ∈ T') ∨
      ∃ (m : ℕ) (R : Set (Fin (m+1) → Ω)) (b : Fin m → I), R ∈ M.rel (m+1) ∧
        ∀ s x, put s x ∈ T ↔ sn (s ∘ b) x ∈ R := by
  obtain ⟨n, R, a, hR, ha, rfl⟩ := h.increasing
  rcases last_cases (Ω := Ω) ha with ⟨b, rfl⟩ | ⟨m, rfl, b, e⟩
  · exact .inl ⟨_, ⟨n, R, b, hR, rfl⟩, fun s x => Iff.rfl⟩
  · refine .inr ⟨m, R, b, hR, fun s x => ?_⟩
    rw [← e s x]; rfl

/-- **Amenability with parameters.** -/
theorem Tame.amen {T : Set (I ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) : M.Tame {s : I → Ω | {x | put s x ∈ T} ∈ M.D} := by
  rcases h.last with ⟨T', h', e⟩ | ⟨m, R, b, hR, e⟩
  · convert h' using 1
    ext s
    simp only [e, mem_setOf_eq]
    constructor
    · intro m
      obtain ⟨x, hx⟩ := Filter.nonempty_of_mem m
      exact hx
    · intro m
      exact Filter.mem_of_superset Filter.univ_mem fun _ _ => m
  · refine ⟨m, _, b, M.amen hR, ?_⟩
    ext s
    simp only [e, mem_setOf_eq]

/-- The sections are decided. -/
theorem Tame.decide {T : Set (I ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) (s : I → Ω) :
    {x | put s x ∈ T} ∈ M.D ∨ {x | put s x ∈ T}ᶜ ∈ M.D := by
  rcases h.last with ⟨T', h', e⟩ | ⟨m, R, b, hR, e⟩
  · by_cases m : s ∈ T'
    · exact .inl (Filter.mem_of_superset Filter.univ_mem fun x _ => (e s x).mpr m)
    · exact .inr (Filter.mem_of_superset Filter.univ_mem fun x _ hx => m ((e s x).mp hx))
  · simp only [e]; exact M.decide hR _

theorem names_last {f : (I ⊕ₗ Fin 1 → Ω) → Ω} (h : f ∈ M.names (I ⊕ₗ Fin 1)) :
    (∃ f' ∈ M.names I, ∀ s x, f (put s x) = f' s) ∨
      ∃ (m : ℕ) (g : (Fin (m+1) → Ω) → Ω) (b : Fin m → I), g ∈ M.fn (m+1) ∧
        ∀ s x, f (put s x) = g (sn (s ∘ b) x) := by
  obtain ⟨n, g, a, hg, ha, rfl⟩ := M.names_increasing h
  rcases last_cases (Ω := Ω) ha with ⟨b, rfl⟩ | ⟨m, rfl, b, e⟩
  · exact .inl ⟨_, ⟨n, g, b, hg, rfl⟩, fun s x => rfl⟩
  · exact .inr ⟨m, g, b, hg, fun s x => by rw [← e s x]; rfl⟩

/-- **Pressing down with parameters.** -/
theorem names_press {f : (I ⊕ₗ Fin 1 → Ω) → Ω} (h : f ∈ M.names (I ⊕ₗ Fin 1)) : ∃ g ∈ M.names I, ∀ s,
    {x | f (put s x) < x} ∈ M.D → {x | f (put s x) = g s} ∈ M.D := by
  rcases names_last h with ⟨f', h', e⟩ | ⟨m, g, b, hg, e⟩
  · exact ⟨f', h', fun s _ => Filter.mem_of_superset Filter.univ_mem fun x _ => e s x⟩
  · obtain ⟨k, hk, p⟩ := M.press hg
    refine ⟨_, ⟨m, k, b, hk, rfl⟩, fun s l => ?_⟩
    simp only [e] at l ⊢
    exact p _ l

theorem choice_nonempty (ch : M.Choice) (n : ℕ) : ∃ f, f ∈ M.fn n := by
  obtain ⟨f, hf, -⟩ := ch (M.lt (M.coord (0 : Fin 1)) (M.coord 0))
  exact ⟨_, M.comp (g := fun k : Fin 0 => k.elim0) hf fun k => k.elim0⟩

/-- **Choice with parameters.** -/
theorem names_choice (ch : M.Choice) {T : Set (I ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) : ∃ g ∈ M.names I, ∀ s x,
    put s x ∈ T → put s (g s) ∈ T := by
  rcases h.last with ⟨T', h', e⟩ | ⟨m, R, b, hR, e⟩
  · obtain ⟨f, hf⟩ := choice_nonempty ch 0
    exact ⟨_, ⟨0, f, Fin.elim0, hf, rfl⟩, fun s x hx => (e _ _).mpr ((e _ _).mp hx)⟩
  · obtain ⟨g, hg, c⟩ := ch hR
    exact ⟨_, ⟨m, g, b, hg, rfl⟩, fun s x hx => (e _ _).mpr (c _ _ ((e _ _).mp hx))⟩

end Sets
end Measured
end LogicUnity.CrossRepo.MainCoitPart

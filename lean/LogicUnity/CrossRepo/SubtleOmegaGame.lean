import LogicUnity.CrossRepo.SubtleOmegaSystem

/-! The completion game at a top `c`.

The spoiler names a request at a list; the duplicator answers.  The spoiler wins at once
if the list fails its basic clauses, and otherwise if it has a request all of whose
answers lead to lists where it wins.  `W c α` is the set of positions it wins within
stage `α` (ordinal stages; the branching is over lists of points, so stages in
`Ordinal.{u}` suffice).  `S c` is the union.

* `fact_of_not_mem`: a list with top `c` outside `S c` is a fact of the largest image
  system (coinduction).
* `choice`, `choice_spec`: at a winning position satisfying the basic clauses, a request
  whose answers all lead to winning positions of strictly smaller rank. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.SubtleReflection

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- One stage of spoiler wins. -/
def Ψ (c : Ω) (Y : Set (List Ω × ℕ)) : Set (List Ω × ℕ) :=
  {q | ¬ Basic (BelowR Fact c) c q.1 q.2 ∨ (Suitable q.1 q.2 ∧ ∃ us, ReqAt q.1 q.2 us ∧
    ∀ ys, Answer (BelowR Fact c) q.1 q.2 us ys → (fList q.1 us ys q.2, q.2 + us.length) ∈ Y)}

theorem Ψ_mono (c : Ω) {Y Y' : Set (List Ω × ℕ)} (h : Y ⊆ Y') : Ψ c Y ⊆ Ψ c Y' := by
  rintro q (b | ⟨s, us, r, a⟩)
  · exact Or.inl b
  · exact Or.inr ⟨s, us, r, fun ys hy => h (a ys hy)⟩

noncomputable def W (c : Ω) : Ordinal.{u} → Set (List Ω × ℕ) :=
  wellFounded_lt.fix (fun α prev => {q | ∃ β, ∃ h : β < α, q ∈ Ψ c (prev β h)})

theorem W_eq (c : Ω) (α : Ordinal.{u}) : W c α = {q | ∃ β < α, q ∈ Ψ c (W c β)} := by
  rw [W, wellFounded_lt.fix_eq]
  ext q
  simp only [Set.mem_setOf_eq, exists_prop]

theorem W_mono (c : Ω) {α α' : Ordinal.{u}} (h : α ≤ α') : W c α ⊆ W c α' := by
  intro q hq
  rw [W_eq] at hq ⊢
  obtain ⟨β, lt, m⟩ := hq
  exact ⟨β, lt.trans_le h, m⟩

def S (c : Ω) : Set (List Ω × ℕ) := {q | ∃ α, q ∈ W c α}

theorem mem_W_succ (c : Ω) {α : Ordinal.{u}} {q : List Ω × ℕ} (h : q ∈ Ψ c (W c α)) :
    q ∈ W c (Order.succ α) := by
  rw [W_eq]
  exact ⟨α, Order.lt_succ α, h⟩

/-- `S c` is closed under one more stage. -/
theorem mem_S_of {c : Ω} {q : List Ω × ℕ} (h : q ∈ Ψ c (S c)) : q ∈ S c := by
  classical
  rcases h with b | ⟨s, us, r, a⟩
  · exact ⟨_, mem_W_succ c (α := 0) (Or.inl b)⟩
  · let f : List Ω → Ordinal.{u} := fun ys =>
      if hy : Answer (BelowR Fact c) q.1 q.2 us ys then Classical.choose (a ys hy) else 0
    have bdd : BddAbove (Set.range f) := Ordinal.bddAbove_range f
    refine ⟨_, mem_W_succ c (α := ⨆ ys, f ys) (Or.inr ⟨s, us, r, fun ys hy => ?_⟩)⟩
    have m := Classical.choose_spec (a ys hy)
    have le : f ys ≤ ⨆ ys, f ys := le_ciSup bdd ys
    simp only [f, dif_pos hy] at le
    exact W_mono c le m

/-- **A list with top `c` where the spoiler does not win is a fact.** -/
theorem fact_of_not_mem {c : Ω} {zs : List Ω} {l : ℕ} (e : zs.getLast? = some c)
    (h : (zs, l) ∉ S c) : Fact zs l := by
  apply coinduct c {q | q.1.getLast? = some c ∧ q ∉ S c} _ (zs, l) ⟨e, h⟩
  rintro q ⟨top, out⟩
  have basic : Basic (BelowR Fact c) c q.1 q.2 := by
    by_contra b
    exact out (mem_S_of (Or.inl b))
  refine ⟨top, basic, fun s us r => ?_⟩
  by_contra no
  push_neg at no
  apply out
  apply mem_S_of
  refine Or.inr ⟨s, us, r, fun ys a => ?_⟩
  by_contra m
  apply no ys a
  refine ⟨?_, m⟩
  rw [fList]
  obtain ⟨len, -⟩ := s
  have : q.1.drop (2 * q.2) = [c] := by
    have ne : q.1 ≠ [] := by intro h; simp [h] at len
    rw [List.getLast?_eq_some_getLast ne] at top
    have ec := Option.some.inj top
    apply List.ext_getElem (by simp [len])
    intro n h1 h2
    simp at h1 h2
    obtain rfl : n = 0 := by omega
    simp [← ec, List.getLast_eq_getElem, len]
  rw [this, List.getLast?_append]
  simp

/-- The rank of a winning position. -/
noncomputable def rank (c : Ω) (q : List Ω × ℕ) : Ordinal.{u} := sInf {α | q ∈ W c α}

theorem mem_rank {c : Ω} {q : List Ω × ℕ} (h : q ∈ S c) : q ∈ W c (rank c q) :=
  csInf_mem h

theorem spec_at {c : Ω} {q : List Ω × ℕ} (h : q ∈ S c) (b : Basic (BelowR Fact c) c q.1 q.2) :
    Suitable q.1 q.2 ∧ ∃ us, ReqAt q.1 q.2 us ∧ ∀ ys, Answer (BelowR Fact c) q.1 q.2 us ys →
      (fList q.1 us ys q.2, q.2 + us.length) ∈ S c ∧
        rank c (fList q.1 us ys q.2, q.2 + us.length) < rank c q := by
  have m := mem_rank h
  rw [W_eq] at m
  obtain ⟨β, lt, (nb | ⟨s, us, r, a⟩)⟩ := m
  · exact absurd b nb
  · refine ⟨s, us, r, fun ys hy => ⟨⟨β, a ys hy⟩, lt_of_le_of_lt (csInf_le' (a ys hy)) lt⟩⟩

open Classical in
/-- The spoiler's chosen request. -/
noncomputable def choice (c : Ω) (q : List Ω × ℕ) : List Ω :=
  if h : q ∈ S c ∧ Basic (BelowR Fact c) c q.1 q.2 then Classical.choose (spec_at h.1 h.2).2
  else []

theorem choice_spec {c : Ω} {q : List Ω × ℕ} (h : q ∈ S c) (b : Basic (BelowR Fact c) c q.1 q.2) :
    Suitable q.1 q.2 ∧ ReqAt q.1 q.2 (choice c q) ∧
      ∀ ys, Answer (BelowR Fact c) q.1 q.2 (choice c q) ys →
        (fList q.1 (choice c q) ys q.2, q.2 + (choice c q).length) ∈ S c ∧
          rank c (fList q.1 (choice c q) ys q.2, q.2 + (choice c q).length) < rank c q := by
  have hb : q ∈ S c ∧ Basic (BelowR Fact c) c q.1 q.2 := ⟨h, b⟩
  have := Classical.choose_spec (spec_at h b).2
  simp only [choice, dif_pos hb]
  exact ⟨(spec_at h b).1, this⟩

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.fact_of_not_mem
#print axioms LogicUnity.CrossRepo.SubtleOmega.choice_spec

import LogicUnity.CrossRepo.ImageInvariance

/-! Countable closed suborders for the image system with completion.

`hull`: a countable set closed under countably many operations on finite lists.
`hull_closed`: every countable set of points of a well-order lies in a countable set `B` such
that the inclusion of `B` is closed in the sense of `ImageInvariance.ClosedI`; so the facts of
the largest image system of `B` are exactly the facts of the big order on lists from `B`
(`hull_fact`).  `B` has no greatest point if the big order has none. -/

namespace LogicUnity.CrossRepo.ImageInvariance

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.CompletionLos (Resp pick pick_spec bad bad_spec ansPick ansPick_spec
  fList_top)

set_option linter.unusedSectionVars false

universe v

local notation "Fct" => SubtleOmega.Fact

theorem lift_list {α : Type*} {p : α → Prop} (L : List α) (h : ∀ x ∈ L, p x) :
    ∃ L' : List {x // p x}, L'.map Subtype.val = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons a L ih =>
    obtain ⟨L', e⟩ := ih fun x hx => h x (by simp [hx])
    exact ⟨⟨a, h a (by simp)⟩ :: L', by simp [e]⟩

section Hull

variable {Λ : Type*} {ι : Type*} [Countable ι] (op : ι → List Λ → List Λ → List Λ → List Λ)

/-- One round of closure. -/
def next (X : Set Λ) : Set Λ :=
  X ∪ {y | ∃ i L₁ L₂ L₃, (∀ x ∈ L₁, x ∈ X) ∧ (∀ x ∈ L₂, x ∈ X) ∧ (∀ x ∈ L₃, x ∈ X) ∧
    y ∈ op i L₁ L₂ L₃}

theorem next_countable {X : Set Λ} (hX : X.Countable) : (next op X).Countable := by
  haveI := hX.to_subtype
  refine hX.union ?_
  have cover : {y | ∃ i L₁ L₂ L₃, (∀ x ∈ L₁, x ∈ X) ∧ (∀ x ∈ L₂, x ∈ X) ∧ (∀ x ∈ L₃, x ∈ X) ∧
      y ∈ op i L₁ L₂ L₃} ⊆ ⋃ q : ι × List X × List X × List X,
        {y | y ∈ op q.1 (q.2.1.map Subtype.val) (q.2.2.1.map Subtype.val)
          (q.2.2.2.map Subtype.val)} := by
    rintro y ⟨i, L₁, L₂, L₃, h₁, h₂, h₃, hy⟩
    obtain ⟨M₁, rfl⟩ := lift_list L₁ h₁
    obtain ⟨M₂, rfl⟩ := lift_list L₂ h₂
    obtain ⟨M₃, rfl⟩ := lift_list L₃ h₃
    exact Set.mem_iUnion.mpr ⟨(i, M₁, M₂, M₃), hy⟩
  exact (Set.countable_iUnion fun q => (List.finite_toSet _).countable).mono cover

/-- **A countable set closed under countably many operations on finite lists.** -/
theorem hull {A : Set Λ} (hA : A.Countable) :
    ∃ B : Set Λ, A ⊆ B ∧ B.Countable ∧ ∀ i (L₁ L₂ L₃ : List Λ), (∀ x ∈ L₁, x ∈ B) →
      (∀ x ∈ L₂, x ∈ B) → (∀ x ∈ L₃, x ∈ B) → ∀ y ∈ op i L₁ L₂ L₃, y ∈ B := by
  let grow : ℕ → Set Λ := fun k => (next op)^[k] A
  have gc : ∀ k, (grow k).Countable := by
    intro k
    induction k with
    | zero => exact hA
    | succ k ih =>
      change ((next op)^[k + 1] A).Countable
      rw [Function.iterate_succ_apply']
      exact next_countable op ih
  have gs : ∀ k, grow k ⊆ grow (k + 1) := by
    intro k x hx
    change x ∈ (next op)^[k + 1] A
    rw [Function.iterate_succ_apply']
    exact Or.inl hx
  have gm : Monotone grow := monotone_nat_of_le_succ gs
  have stage : ∀ L : List Λ, (∀ x ∈ L, x ∈ ⋃ k, grow k) → ∃ k, ∀ x ∈ L, x ∈ grow k := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons a L ih =>
      intro h
      obtain ⟨k, hk⟩ := ih fun x hx => h x (by simp [hx])
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (h a (by simp))
      refine ⟨max k m, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact gm (le_max_right _ _) hm
      · exact gm (le_max_left _ _) (hk x hx)
  refine ⟨⋃ k, grow k, fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩, Set.countable_iUnion gc, ?_⟩
  intro i L₁ L₂ L₃ h₁ h₂ h₃ y hy
  obtain ⟨k₁, hk₁⟩ := stage L₁ h₁
  obtain ⟨k₂, hk₂⟩ := stage L₂ h₂
  obtain ⟨k₃, hk₃⟩ := stage L₃ h₃
  let k := max k₁ (max k₂ k₃)
  refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
  change y ∈ (next op)^[k + 1] A
  rw [Function.iterate_succ_apply']
  exact Or.inr ⟨i, L₁, L₂, L₃, fun x hx => gm (le_max_left _ _) (hk₁ x hx),
    fun x hx => gm ((le_max_left _ _).trans (le_max_right _ _)) (hk₂ x hx),
    fun x hx => gm ((le_max_right _ _).trans (le_max_right _ _)) (hk₃ x hx), hy⟩

end Hull

section Ops

variable {Λ : Type v} [LinearOrder Λ] [WellFoundedLT Λ]

open Classical in
/-- The choices of the image system, as operations on finite lists. -/
noncomputable def op (q : ℕ × ℕ) (L₁ L₂ L₃ : List Λ) : List Λ :=
  if q.1 = 0 then
    match L₂.head? with
    | some c => L₃.map (pick (BelowR Fct c) L₁ c q.2 L₃.toFinset)
    | none => []
  else if q.1 = 1 then
    match L₂.head? with
    | some c => (bad (BelowR Fct c) L₁ c q.2).toList
    | none => []
  else if q.1 = 2 then
    match L₁.getLast? with
    | some c => ansPick c L₁ q.2 L₂
    | none => []
  else if q.1 = 3 then
    match L₁.getLast? with
    | some c => choice c (L₁, q.2)
    | none => []
  else
    match L₁.head? with
    | some x => if h : ∃ y, x < y then [h.choose] else []
    | none => []

/-- The closure criterion for the image system is independent of the
cardinality of the suborder. -/
theorem closed_of_ops {B : Set Λ}
    (cl : ∀ i (L₁ L₂ L₃ : List Λ), (∀ x ∈ L₁, x ∈ B) →
      (∀ x ∈ L₂, x ∈ B) → (∀ x ∈ L₃, x ∈ B) → ∀ y ∈ op i L₁ L₂ L₃, y ∈ B) :
    ClosedI (Subtype.val : B → Λ) ∧ ∀ x ∈ B, (∃ y, x < y) → ∃ y ∈ B, x < y := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro xs c l F hex
    refine ⟨_, pick_spec hex, fun p hp => ?_⟩
    have mem := cl (0, l) (xs.map Subtype.val) [c.1] (F.toList.map Subtype.val)
      (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact b.2)
      (by intro x hx; rw [List.mem_singleton] at hx; rw [hx]; exact c.2)
      (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact b.2)
    have eF : (F.toList.map Subtype.val).toFinset = F.image Subtype.val := by
      ext x
      simp
    have e : op (0, l) (xs.map Subtype.val) [c.1] (F.toList.map Subtype.val) =
        (F.toList.map Subtype.val).map (pick (BelowR Fct c.1) (xs.map Subtype.val) c.1 l
          (F.image Subtype.val)) := by
      simp only [op, if_pos, List.head?_cons, eF]
    rw [e] at mem
    exact ⟨⟨_, mem _ (List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.mpr hp)))⟩, rfl⟩
  · intro xs c l nr
    obtain ⟨lt, no⟩ := bad_spec nr
    have mem := cl (1, l) (xs.map Subtype.val) [c.1] []
      (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact b.2)
      (by intro x hx; rw [List.mem_singleton] at hx; rw [hx]; exact c.2)
      (by intro x hx; simp at hx)
    have e : op (1, l) (xs.map Subtype.val) [c.1] [] =
        (bad (BelowR Fct c.1) (xs.map Subtype.val) c.1 l).toList := by
      simp [op]
    rw [e] at mem
    let F' := bad (BelowR Fct c.1) (xs.map Subtype.val) c.1 l
    have inB : ∀ y ∈ F', y ∈ B := fun y hy => mem y (Finset.mem_toList.mpr hy)
    let F : Finset B := F'.subtype (· ∈ B)
    have eF : F.image Subtype.val = F' := by
      ext y
      simp only [F, Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inB y h, h⟩⟩
    refine ⟨F, fun y hy => ?_, ?_⟩
    · exact lt y.1 (Finset.mem_subtype.mp hy)
    · rw [eF]
      exact no
  · intro ws us c k tp suit hex
    have tp' : (ws.map Subtype.val).getLast? = some c.1 := top_map tp
    have hex' : ∃ ys', Answer (BelowR Fct c.1) (ws.map Subtype.val) k (us.map Subtype.val) ys' ∧
        Fct (fList (ws.map Subtype.val) (us.map Subtype.val) ys' k)
          (k + (us.map Subtype.val).length) := by
      rw [List.length_map]
      exact hex
    have sp := ansPick_spec hex'
    rw [List.length_map] at sp
    have mem := cl (2, k) (ws.map Subtype.val) (us.map Subtype.val) []
      (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact b.2)
      (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact b.2)
      (by intro x hx; simp at hx)
    have e : op (2, k) (ws.map Subtype.val) (us.map Subtype.val) [] =
        ansPick c.1 (ws.map Subtype.val) k (us.map Subtype.val) := by
      have tp'' : ws.unattach.getLast? = some c.1 := tp'
      simp [op, tp'']
    rw [e] at mem
    obtain ⟨ys, eys⟩ := lift_list _ mem
    refine ⟨ys, ?_⟩
    rw [eys]
    exact sp
  · intro ws c k tp inS basic
    have tp' : (ws.map Subtype.val).getLast? = some c.1 := top_map tp
    have mem := cl (3, k) (ws.map Subtype.val) [] []
      (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact b.2)
      (by intro x hx; simp at hx) (by intro x hx; simp at hx)
    have e : op (3, k) (ws.map Subtype.val) [] [] = choice c.1 (ws.map Subtype.val, k) := by
      have tp'' : ws.unattach.getLast? = some c.1 := tp'
      simp [op, tp'']
    rw [e] at mem
    exact lift_list _ mem
  · intro x hx hex
    have mem := cl (4, 0) [x] [] [] (by intro z hz; rw [List.mem_singleton] at hz; rw [hz]; exact hx)
      (by intro z hz; simp at hz) (by intro z hz; simp at hz)
    have e : op (4, 0) [x] [] [] = [hex.choose] := by
      simp [op, hex]
    rw [e] at mem
    exact ⟨hex.choose, mem _ (by simp), hex.choose_spec⟩

/-- **Every countable set lies in a countable closed suborder.** -/
theorem hull_closed {A : Set Λ} (hA : A.Countable) :
    ∃ B : Set Λ, A ⊆ B ∧ B.Countable ∧ ClosedI (Subtype.val : B → Λ) ∧
      ∀ x ∈ B, (∃ y, x < y) → ∃ y ∈ B, x < y := by
  classical
  obtain ⟨B, AB, Bc, cl⟩ := hull (op (Λ := Λ)) hA
  exact ⟨B, AB, Bc, closed_of_ops cl⟩

/-- **The facts of a closed suborder are the facts of the big order.** -/
theorem hull_fact {B : Set Λ} (cl : ClosedI (Subtype.val : B → Λ)) (zs : List B) (l : ℕ) :
    Fct zs l ↔ Fct (zs.map Subtype.val) l :=
  fact_closed' (f := (Subtype.val : B → Λ)) (fun _ _ h => h) cl zs l

end Ops

end LogicUnity.CrossRepo.ImageInvariance

#print axioms LogicUnity.CrossRepo.ImageInvariance.hull
#print axioms LogicUnity.CrossRepo.ImageInvariance.hull_closed

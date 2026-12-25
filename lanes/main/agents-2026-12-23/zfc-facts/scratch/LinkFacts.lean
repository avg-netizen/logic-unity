import LinkStage

/-! `Facts` for the diagram D, field by field, from the outside theorems `acc030` and `sound030`
(`Sound` with the added law `Ways`), and the rank of D. -/
namespace LogicUnity.CrossRepo.IblpLink

open Finset RoadIblpRows RoadIblpDiagram RoadIblpNative RoadIblpMarks RoadIblpScan
open IBLP.WF030 (Sound)

/-- our diagram D is the translation of the outside one -/
theorem D_T : TX IBLP.D = RoadIblpD.D := by
  simp only [TX, IBLP.D, IBLP.B, IBLP.four, IBLP.base, RoadIblpD.D, List.map, List.append_eq, List.cons_append,
    List.nil_append, T]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]

/-- everything reached is the translation of a sound diagram -/
theorem reach_T {X₀ : IBLP.Diagram} (S : Sound X₀) {Y : Diagram} (h : RoadIblpFacts.Reach (TX X₀) Y) :
    ∃ X, Sound X ∧ Y = TX X := by
  induction h with
  | here => exact ⟨X₀, S, rfl⟩
  | next _ n ih =>
    obtain ⟨X, s, rfl⟩ := ih
    exact ⟨_, s.next n, op_T s n⟩

/-- field `acc` -/
theorem acc_T {X : IBLP.Diagram} (S : Sound X) : Acc RoadIblpFacts.Child (TX X) := by
  have a := S.acc
  induction a with
  | intro X _ ih =>
    constructor
    rintro _ ⟨ne, n, rfl⟩
    have ne' : X ≠ [] := fun e => ne (by rw [e]; rfl)
    rw [op_T S n]
    exact ih _ ⟨ne', n, rfl⟩ (S.next n)

variable {X : IBLP.Diagram}

/-- field `shape` -/
theorem shapes_T (S : Sound X) (v : ℕ) (a : 0 < v) (b : v ≤ (TX X).length) : RoadIblpFacts.Shape (row (TX X) v) v := by
  rw [TX_length] at b; rw [row_T]; exact shape_T (S.rows v a b)

/-- field `marks` -/
theorem marks_T (S : Sound X) (v : ℕ) (a : 0 < v) (b : v ≤ (TX X).length) :
    (row (TX X) v).marks ⊆ (row (TX X) v).pts := by
  rw [TX_length] at b; rw [row_T]
  intro x hx
  exact (window_T (S.rows v a b) ((S.indexed v a b).window x (List.mem_toFinset.mp hx))).1

theorem active_ok (S : Sound X) : OK (IBLP.active X) := by
  rw [← IBLP.activeLine]; exact line_ok S.rows _

theorem pivot_last (S : Sound X) : Row.pivot (last (TX X)) = (IBLP.active X).pivot := by
  rw [last_T]; exact pivot_ok (active_ok S)

theorem ready_one {m : ℕ} (h : IBLP.Bare X m) : RoadIblpFacts.Ready (TX X) := by
  have F := h.toFrame
  have c := F.ctrl
  have e : Row.pivot (last (TX X)) = (IBLP.active X).pivot := by rw [last_T, pivot_T c]
  refine ⟨by rw [e]; exact F.pos, by rw [e, TX_length]; exact F.room, ?_⟩
  intro v lo hi x hx l1 l2
  rw [e] at lo l2
  rw [TX_length] at hi
  rw [last_T, low_T c] at l1
  rw [row_T] at hx
  rw [last_T]
  have q := F.dom lo hi (List.mem_toFinset.mp hx) l1 l2
  have mem := List.mem_of_mem_take q
  refine ⟨List.mem_toFinset.mpr mem, ?_⟩
  have := c.oldLoc mem l2
  have := c.sum
  rw [cnt_idx c mem]; change (IBLP.active X).period ≤ _; omega

/-- field `ready` -/
theorem ready_T (S : Sound X) (p : 0 < Row.pivot (last (TX X))) (m : ℕ) : RoadIblpFacts.Ready (copies (TX X) m) := by
  rw [pivot_last S] at p
  have h := bareX S p
  rw [copies_T h]; exact ready_one (h.all m)

/-- field `ways`; `Sound.ways` is an added statement of the private copy -/
theorem ways_T (S : Sound X) : Ways (TX X) := by
  have key : ∀ {v y}, IBLP.WF030.OnWay X v y → OnWay (TX X) v y := by
    intro v y h
    induction h with
    | here v => exact .here v
    | step a b _ ih =>
      refine .step a (by rw [TX_length]; exact b) ?_
      rwa [row_T, father_T (S.rows _ a b)]
  intro v a b x hx
  rw [TX_length] at b; rw [row_T] at hx
  exact key (S.ways v a b x (List.mem_toFinset.mp hx))

/-- **All outside facts, for every sound diagram.** -/
theorem facts_of_sound {X₀ : IBLP.Diagram} (S : Sound X₀) : RoadIblpFacts.Facts (TX X₀) where
  acc := acc_T S
  shape := fun Y r => by obtain ⟨X, s, rfl⟩ := reach_T S r; exact shapes_T s
  marks := fun Y r => by obtain ⟨X, s, rfl⟩ := reach_T S r; exact marks_T s
  ready := fun Y r => by obtain ⟨X, s, rfl⟩ := reach_T S r; exact ready_T s
  stage := fun Y r p k _ => by
    obtain ⟨X, s, rfl⟩ := reach_T S r
    exact stage_T s (by rwa [pivot_last s] at p) k
  ways := fun Y r => by obtain ⟨X, s, rfl⟩ := reach_T S r; exact ways_T s

/-- **`Facts D`, without assumption.** -/
theorem facts_D : RoadIblpFacts.Facts RoadIblpD.D := D_T ▸ facts_of_sound IBLP.WF030.sound030

end LogicUnity.CrossRepo.IblpLink

import LogicUnity.Lanes.AstraA6.BlockAmplification

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 BlockAmplification

/-- Entries are bounded by the next row address. Completion addresses on
suitable rows are bounded by the row's own address. -/
def BlockRowBounded (i : ℕ) (r : Row × ℕ) : Prop :=
  (∀ x ∈ r.1, x ≤ i+2) ∧ (suitable r.1 = true → r.1.getD r.2 0 ≤ i+1)

def BlockRowsBounded (P : Pat) : Prop :=
  ∀ i (hi : i < P.length), BlockRowBounded i P[i]

theorem blockRowsBounded_append_iff {P Q : Pat} : BlockRowsBounded (P ++ Q) ↔
    BlockRowsBounded P ∧ ∀ i (hi : i < Q.length), BlockRowBounded (P.length+i) Q[i] := by
  constructor
  · intro h
    constructor
    · intro i hi
      have got := h i (by simp; omega)
      change BlockRowBounded i ((P ++ Q)[i]'(by simp; omega)) at got
      rwa [List.getElem_append_left hi] at got
    · intro i hi
      have got := h (P.length+i) (by simp; omega)
      change BlockRowBounded (P.length+i) ((P ++ Q)[P.length+i]'(by simp; omega)) at got
      rw [List.getElem_append_right (show P.length ≤ P.length+i by omega)] at got
      simpa only [Nat.add_sub_cancel_left] using got
  · rintro ⟨hP,hQ⟩ i hi
    by_cases h : i < P.length
    · simpa only [List.getElem_append_left h] using hP i h
    · have hiQ : i-P.length < Q.length := by simp at hi; omega
      have eq : P.length + (i-P.length) = i := by omega
      simpa only [List.getElem_append_right (by omega : P.length ≤ i),eq] using hQ (i-P.length) hiQ

theorem blockRowsBounded_prefix {P Q : Pat} (h : BlockRowsBounded P) (hp : Q <+: P) :
    BlockRowsBounded Q := by
  obtain ⟨tail,rfl⟩ := hp
  exact (blockRowsBounded_append_iff.mp h).1

theorem blockRowsBounded_entries {P : Pat} (h : BlockRowsBounded P) :
    ∀ r ∈ P, ∀ x ∈ r.1, x ≤ P.length+1 := by
  intro r hr x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ((h i hi).1 x hx).trans (by omega)

theorem blockRowsBounded_addresses {P : Pat} (h : BlockRowsBounded P) :
    ∀ r ∈ P, suitable r.1 = true → r.1.getD r.2 0 ≤ P.length := by
  intro r hr hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ((h i hi).2 hs).trans (by omega)

theorem BlockRowsBounded.snoc {P : Pat} (hP : BlockRowsBounded P) {r : Row × ℕ}
    (hr : BlockRowBounded P.length r) : BlockRowsBounded (P ++ [r]) := by
  apply blockRowsBounded_append_iff.mpr
  refine ⟨hP,?_⟩
  intro i hi
  have eq : i = 0 := by simp at hi; omega
  subst i
  simpa using hr

private theorem blockRowBounded_shift {i h d : ℕ} (hh : 0 < h) {r : Row × ℕ}
    (hr : BlockRowBounded i r) : BlockRowBounded (i+d) (mapRow (sh h d) r) := by
  have shifts {x n : ℕ} (hx : x ≤ i+n) : sh h d x ≤ i+d+n := by
    unfold sh
    split <;> omega
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact shifts (hr.1 y hy)
  · intro hs
    have zero : sh h d 0 = 0 := by simp [sh,hh]
    have get : (r.1.map (sh h d)).getD r.2 0 = sh h d (r.1.getD r.2 0) := by
      conv_lhs => rw [← zero]
      rw [List.getD_map]
    change (r.1.map (sh h d)).getD r.2 0 ≤ i+d+1
    rw [get]
    exact shifts (hr.2 (by simpa [mapRow,suitable] using hs))

theorem blockRowsBounded_shift_append {h : ℕ} {U D B : Pat} (hu : U.length+1 = h)
    (hD : BlockRowsBounded (U++D)) (hB : BlockRowsBounded (U++B)) :
    BlockRowsBounded ((U++D) ++ B.map (mapRow (sh h D.length))) := by
  apply blockRowsBounded_append_iff.mpr
  refine ⟨hD,?_⟩
  intro i hi
  have hiB : i < B.length := by simpa using hi
  have H := blockRowBounded_shift (by omega : 0 < h)
    ((blockRowsBounded_append_iff.mp hB).2 i hiB) (d := D.length)
  simpa only [List.length_append,List.getElem_map,add_assoc,add_comm i D.length] using H

theorem blockRowsBounded_blocks {h : ℕ} {U B : Pat} (hu : U.length+1 = h)
    (pos : 0 < B.length) (bd : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h+B.length)
    (hU : BlockRowsBounded U) (hB : BlockRowsBounded (U++B)) (k : ℕ) :
    BlockRowsBounded (U ++ (suffixLayout h B pos bd).blocks h k) := by
  let layout := suffixLayout h B pos bd
  change BlockRowsBounded (U ++ layout.blocks h k)
  induction k with
  | zero => simpa [Layout.blocks] using hU
  | succ k ih =>
    have len : (layout.blocks h k).length = B.length*k := layout.blocks_len le_rfl k
    have step := blockRowsBounded_shift_append hu ih hB
    rw [Layout.blocks,← List.append_assoc]
    rw [len] at step
    change BlockRowsBounded ((U ++ layout.blocks h k) ++
      B.map (mapRow (sh h (h+B.length*k-h))))
    simpa only [Nat.add_sub_cancel_left] using step

end LogicUnity.Lanes.AstraA6

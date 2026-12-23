import LogicUnity.CrossRepo.DotWitnessReverseAlignedWindow
import LogicUnity.CrossRepo.RealizeTapePointwise
import LogicUnity.CrossRepo.RealizeCompletionConverse

namespace LogicUnity.CrossRepo.DotWitnessReverseChartTranslation

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppFiniteCriticalAction
open RawBLPWellFormed RealizeTapePointwise RealizeTapeRecognition RealizeFiniteOrbits
open RoadmapFront (MinimalChart)
open RealizeRowSolver (witness)
open RoadWitnessRigid (same_residue)
open DotWitnessReverseAlignedWindow (Window)

def tr (a : ℕ) (xs : List ℕ) := xs.map (a+·)

private theorem bounds_tr {a N : ℕ} {xs : List ℕ}
    (B : ∀ i∈xs, i < N) : ∀ i∈tr a xs, i < a+N := by
  intro q Q
  obtain ⟨i,I,rfl⟩ := List.mem_map.mp Q
  exact Nat.add_lt_add_left (B i I) a

/-- An entire row, with arbitrary width and overlap, reflects through
the exact aligned window. This includes all high-critical realizing
words of the translated row, not just previously selected transports. -/
theorem witness_translate {a N : ℕ} (Wn : Window a N)
    {xs : List ℕ} (B : ∀ i∈xs, i < N) (l : ℕ) :
    (witness (tr a xs) l).isSome = true ↔ (witness xs l).isSome = true := by
  rw [witness_at (bounds_tr B) l,witness_at B l]
  constructor
  · rintro ⟨z,C,Z⟩
    have P : 0 < xs.length := by simpa [tr] using C.1
    have C1 : sigN (a+N) z = a+xs[0] := by
      simpa only [tr,List.getElem_map] using C.2
    obtain ⟨w,W⟩ := Wn.onto z (by rw [C1]; omega)
    have S := (same_residue W).1
    rw [Wn.signature,C1] at S
    refine ⟨w,⟨P,by omega⟩,?_⟩
    intro i I
    have E := Z i (by simpa only [tr,List.length_map] using I)
    simp only [tr,List.getElem_map] at E
    have M := (same_residue W).2 (a+xs[i]'(by omega))
    rw [Wn.action _ _ (B _ (List.getElem_mem (by omega))).le,E] at M
    omega
  · rintro ⟨w,C,W⟩
    refine ⟨.dot Wn.g w,⟨by simpa [tr] using C.1,?_⟩,?_⟩
    · rw [Wn.signature,C.2]
      simp [tr]
    · intro i I
      have I' : i+l < xs.length := by simpa only [tr,List.length_map] using I
      simp only [tr,List.getElem_map]
      rw [Wn.action _ _ (B _ (List.getElem_mem (by omega))).le,W i I']

private theorem translated_read {a : ℕ} {xs : List ℕ} {i : ℕ}
    (I : i < xs.length) : read (tr a xs) i = a+read xs i := by
  rw [read_pos (by simpa [tr] using I),read_pos I]
  simp [tr]

private theorem chart_row_tr {P : Pat} {a : ℕ} {xs : List ℕ}
    (V : Valid P) (L : xs.length=P.length+2) {r : Row×ℕ} (M : r∈P) :
    r.1.map (read (tr a xs)) = tr a (r.1.map (read xs)) := by
  unfold tr
  rw [List.map_map]
  apply List.map_congr_left
  intro i I
  obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp M
  have E := (V.rows j J).entry_le I
  exact translated_read (by omega)

/-- Exact chart existence commutes with translation in an aligned
window. Minimality here is relative to the window; a lower chart
outside the window is not ruled out. -/
theorem admitted_translate {a N : ℕ} (Wn : Window a N)
    {P : Pat} {xs : List ℕ} (B : ∀ i∈xs, i < N) :
    Admitted P (tr a xs) ↔ Admitted P xs := by
  constructor
  · intro X
    have L : xs.length=P.length+2 := by simpa [tr] using X.length
    refine ⟨X.valid,L,?_,?_⟩
    · have S := List.pairwise_map.mp X.sorted
      exact S.imp (fun T => Nat.add_lt_add_iff_left.mp T)
    · intro q Q
      have W := X.rows q Q
      change (witness (q.1.map (read (tr a xs))) q.2).isSome = true at W
      rw [chart_row_tr X.valid L Q] at W
      apply (witness_translate Wn ?_ _).mp W
      intro y Y
      obtain ⟨i,I,rfl⟩ := List.mem_map.mp Y
      obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp Q
      have E := (X.valid.rows j J).entry_le I
      have Ip : i < xs.length := by omega
      rw [read_pos Ip]
      exact B _ (List.getElem_mem _)
  · intro X
    have L := X.length
    refine ⟨X.valid,by simpa [tr] using L,List.pairwise_map.mpr
      (X.sorted.imp (fun H => Nat.add_lt_add_left H a)),?_⟩
    intro q Q
    change (witness (q.1.map (read (tr a xs))) q.2).isSome = true
    rw [chart_row_tr X.valid L Q]
    apply (witness_translate Wn ?_ _).mpr (X.rows q Q)
    intro y Y
    obtain ⟨i,I,rfl⟩ := List.mem_map.mp Y
    obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp Q
    have E := (X.valid.rows j J).entry_le I
    have Ip : i < xs.length := by omega
    rw [read_pos Ip]
    exact B _ (List.getElem_mem _)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

def LowerBounded (a : ℕ) (xs : List ℕ) : Prop := ∀ i ∈ xs, a ≤ i

def MinimalAbove (P : Pat) (a : ℕ) (xs : List ℕ) : Prop :=
  Admitted P xs ∧ ∀ ys, Admitted P ys → LowerBounded a ys → ys ⊑ xs → ys=xs

private theorem tr_order {a : ℕ} {xs zs : List ℕ} :
    tr a xs ⊑ tr a zs ↔ xs ⊑ zs := by
  constructor
  · intro L
    have M : xs.length=zs.length := by simpa [tr] using L.length_eq
    apply (pointwise_iff M).mpr
    intro i I
    have B := (pointwise_iff L.length_eq).mp L i (by simpa [tr] using I)
    rw [translated_read I,translated_read (I.trans_eq M)] at B
    omega
  · intro L
    have M : (tr a xs).length=(tr a zs).length := by simp [tr,L.length_eq]
    apply (pointwise_iff M).mpr
    intro i I
    have I' : i < xs.length := by simpa [tr] using I
    rw [translated_read I',translated_read (I'.trans_eq L.length_eq)]
    exact Nat.add_le_add_left ((pointwise_iff L.length_eq).mp L i I') a

private theorem cap_down {N : ℕ} {xs zs : List ℕ}
    (L : zs ⊑ xs) (B : ∀ i∈xs, i < N) : ∀ i∈zs, i < N := by
  intro x X
  obtain ⟨i,I,rfl⟩ := List.mem_iff_getElem.mp X
  have II := I.trans_eq L.length_eq
  have W := (pointwise_iff L.length_eq).mp L i I
  rw [read_pos I,read_pos II] at W
  exact W.trans_lt (B _ (List.getElem_mem _))

/-- Pointwise minimality among charts above the aligned block start
is exactly ordinary pointwise minimality in the normalized coordinates.
Competitors starting below the block are intentionally not compared. -/
theorem min_translate {a N : ℕ} (Wn : Window a N)
    {P : Pat} {xs : List ℕ} (B : ∀ i∈xs, i < N) :
    MinimalAbove P a (tr a xs) ↔ MinimalChart P xs := by
  constructor
  · rintro ⟨Y,F⟩
    refine ⟨(admitted_translate Wn B).mp Y,?_⟩
    intro zs Z L
    have Zt := (admitted_translate Wn (cap_down L B)).mpr Z
    have LB : LowerBounded a (tr a zs) := by
      intro q Q
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp Q
      omega
    have E := F _ Zt LB (tr_order.mpr L)
    have K : tr a xs ⊑ tr a zs := by
      rw [E]
      exact (pointwise_iff rfl).mpr (fun _ _ => le_rfl)
    exact RealizeCompletion.antisymm L (tr_order.mp K)
  · rintro ⟨X,F⟩
    refine ⟨(admitted_translate Wn B).mpr X,?_⟩
    intro zs Z LB L
    let ys := zs.map (fun i => i-a)
    have E : tr a ys=zs := by
      unfold tr
      simp only [ys,List.map_map]
      nth_rw 2 [←List.map_id zs]
      apply List.map_congr_left
      intro j J
      have M := LB j J
      dsimp [Function.comp_apply]
      omega
    have K : ys ⊑ xs := tr_order.mp (E.symm ▸ L)
    have Y : Admitted P ys := (admitted_translate Wn (cap_down K B)).mp (E.symm ▸ Z)
    have Q := F _ Y K
    rw [←E,Q]

/-- A globally minimal chart cannot be wholly contained in a positive
aligned block. Subtracting the block's start lowers every coordinate
and preserves every row, without requiring the chart to have been
constructed as a copy. -/
theorem lower_aligned_chart {a N : ℕ} (Wn : Window a N) (AP : 0 < a)
    {P : Pat} {ys : List ℕ} (Y : Admitted P ys)
    (Band : ∀ i∈ys, a ≤ i ∧ i < a+N) :
    ∃ xs, Admitted P xs ∧
      (∀ j < ys.length, read xs j < read ys j) ∧ xs ⊑ ys ∧ xs≠ys := by
  let xs := ys.map (fun i => i-a)
  have EQ : tr a xs=ys := by
    unfold tr
    simp only [xs,List.map_map]
    nth_rw 2 [←List.map_id ys]
    apply List.map_congr_left
    intro j J
    have M := (Band j J).1
    dsimp [Function.comp_apply]
    omega
  have Upper : ∀ i∈xs, i < N := by
    intro i I
    obtain ⟨j,J,rfl⟩ := List.mem_map.mp I
    have M := Band j J
    omega
  have XL : xs.length=ys.length := by simp [xs]
  have Lower (j : ℕ) (J : j < ys.length) : read xs j < read ys j := by
    rw [read_pos (J.trans_eq XL.symm),read_pos J]
    change (ys.map (fun i => i-a))[j] < ys[j]
    rw [List.getElem_map]
    have P := (Band _ (List.getElem_mem J)).1
    omega
  refine ⟨xs,(admitted_translate Wn Upper).mp (EQ.symm ▸ Y),Lower,
    (pointwise_iff XL).mpr (fun j J => (Lower _ (J.trans_eq XL)).le),?_⟩
  intro Q
  have L := Lower 0 (by rw [Y.length];omega)
  rw [Q] at L
  omega

theorem minimal_exits_aligned {p n : ℕ} (P0 : 0 < p) (D : 2^n ∣ p)
    {P : Pat} {ys : List ℕ} (Y : MinimalChart P ys) :
    ∃ i∈ys, i < p ∨ p+2^n ≤ i := by
  classical
  by_contra! No
  obtain ⟨W⟩ := DotWitnessReverseAlignedWindow.make P0 (Nat.two_pow_pos n)
    (Slide.divides D)
  obtain ⟨xs,X,_,L,N⟩ := lower_aligned_chart W P0 Y.1 No
  exact N (Y.2 xs X L)

#print axioms lower_aligned_chart
#print axioms minimal_exits_aligned
#print axioms min_translate
#print axioms witness_translate
#print axioms admitted_translate

end LogicUnity.CrossRepo.DotWitnessReverseChartTranslation


import LogicUnity.CrossRepo.JointPinsCardinalOrder

/-!
# Signed finite tests in the first coordinate

On any fixed finite set, almost every first coordinate preserves the
whole signed diagram. This works with all ambient formula quantifiers.
The simultaneous test on an initial segment of a base-indexed family
then follows by diagonal intersection over finite lists.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

variable {F : Set (IterUlt M)} {f g : IterUlt M → IterUlt M}

theorem slice_fm (φ : Fm) (x : ℕ → I) :
    {a | Sat φ x ↔ Sat φ (fun i => slice (x i) a)} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (ae_fm φ x)) ?_
  intro a ha
  change AE M _ at ha
  let X i := slice (x i) a
  have w := AE.list (M:=M) (List.range (bd φ))
    (fun i => {t | val (X i) t = val (x i) (push a t)}) fun i _ => val_slice (x i) a
  obtain ⟨t,⟨h,l⟩,u⟩ := ((ha.inter (ae_fm φ X)).inter w).nonempty
  have e : Sat φ x ↔ Sat φ (vals x (push a t)) := h
  have b : Sat φ X ↔ Sat φ (vals X t) := l
  exact e.trans ((sat_congr φ (fun i hi => u i (List.mem_range.mpr hi))).symm.trans b.symm)

theorem slice_row (n : ℕ) (x y : ℕ → I) :
    {a | E n x y ↔ E n (fun i => slice (x i) a) (fun i => slice (y i) a)} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (ae_row n x y)) ?_
  intro a ha
  change AE M _ at ha
  let X i := slice (x i) a
  let Y i := slice (y i) a
  have A := AE.list (M:=M) (List.range (n+1))
    (fun i => {t | val (X i) t = val (x i) (push a t)}) fun i _ => val_slice (x i) a
  have B := AE.list (M:=M) (List.range (n+1))
    (fun i => {t | val (Y i) t = val (y i) (push a t)}) fun i _ => val_slice (y i) a
  obtain ⟨t,⟨h,l⟩,u,v⟩ := ((ha.inter (ae_row n X Y)).inter (A.inter B)).nonempty
  have e : E n x y ↔ E n (vals x (push a t)) (vals y (push a t)) := h
  have b : E n X Y ↔ E n (vals X t) (vals Y t) := l
  have eqx (i) (hi : i ≤ n) : vals X t i = vals x (push a t) i :=
    u i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have eqy (i) (hi : i ≤ n) : vals Y t i = vals y (push a t) i :=
    v i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact e.trans (Iff.trans ⟨fun r => E.congr r (fun i h => (eqx i h).symm)
    (fun i h => (eqy i h).symm), fun r => E.congr r eqx eqy⟩ b.symm)

theorem all_countable {α : Type v} [Countable α] (T : α → Set Ω)
    (h : ∀ i, T i ∈ M.U) : {a | ∀ i, a ∈ T i} ∈ M.U := by
  rcases isEmpty_or_nonempty α with e|v
  · exact Filter.mem_of_superset Filter.univ_mem fun _ _ i => (e.false i).elim
  obtain ⟨f,hf⟩ := exists_surjective_nat α
  refine Filter.mem_of_superset (M.countable (fun n => T (f n)) (fun n => h _)) ?_
  intro a ha i
  obtain ⟨n,rfl⟩ := hf i
  exact Set.mem_iInter.mp ha n

theorem from_finite (h : ∀ B : Finset I, (B : Set I) ⊆ F → DiagramOn (B : Set I) f) :
    DiagramOn F f := by
  classical
  constructor
  · intro φ x u
    let B := ((List.range (bd φ)).map x).toFinset
    have sub : (B : Set I) ⊆ F := by
      intro y hy
      obtain ⟨i,w,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact u _ (List.mem_range.mp w)
    exact (h B sub).formulas φ x fun i hi =>
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_range.mpr hi))
  intro n x y v
  let B := ((List.range (n+1)).map x ++ (List.range (n+1)).map y).toFinset
  have sub : (B : Set I) ⊆ F := by
    intro p hp
    rcases List.mem_append.mp (List.mem_toFinset.mp hp) with w|w
    · obtain ⟨i,l,rfl⟩ := List.mem_map.mp w
      exact (v i (Nat.le_of_lt_succ (List.mem_range.mp l))).1
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp w
    exact (v i (Nat.le_of_lt_succ (List.mem_range.mp l))).2
  apply (h B sub).rows n x y
  intro i hi
  have t := List.mem_range.mpr (Nat.lt_succ_of_le hi)
  exact ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem t)),
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem t))⟩

theorem diagram_congr (u : DiagramOn F f) (e : ∀ p ∈ F, f p = g p) : DiagramOn F g := by
  constructor
  · intro φ x w
    exact (u.formulas _ _ w).trans (sat_congr _ fun i hi => e _ (w i hi))
  intro n x y w
  have a (i) (hi : i ≤ n) := e _ (w i hi).1
  have b (i) (hi : i ≤ n) := e _ (w i hi).2
  exact (u.rows n x y w).trans ⟨fun r => E.congr r a b,
    fun r => E.congr r (fun i h => (a i h).symm) (fun i h => (b i h).symm)⟩

theorem slice_finite (B : Finset I) :
    {a | DiagramOn (B : Set I) (fun p => slice p a)} ∈ M.U := by
  classical
  rcases B.eq_empty_or_nonempty with rfl|⟨b,hb⟩
  · refine Filter.mem_of_superset Filter.univ_mem fun a _ => ⟨?_,?_⟩
    · exact fun φ x w => sat_congr φ fun i h => (Finset.notMem_empty _ (w i h)).elim
    exact fun n x y w => (Finset.notMem_empty _ (w 0 (Nat.zero_le n)).1).elim
  let d : B := ⟨b,hb⟩
  let read (L : List B) (i : ℕ) : I := (L.getD i d).val
  have code {x : ℕ → I} {n : ℕ} (h : ∀ i < n, x i ∈ B) :
      ∃ L : List B, ∀ i < n, read L i = x i := by
    let r (i : ℕ) : B := if e : i < n then ⟨x i,h i e⟩ else d
    refine ⟨(List.range n).map r,fun i l => ?_⟩
    unfold read
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range l]
    change (r i).val = x i
    simp only [r,dif_pos l]
  have a := all_countable (M:=M) (fun q : List B × Fm =>
    {a | Sat q.2 (read q.1) ↔ Sat q.2 (fun i => slice (read q.1 i) a)})
    fun _ => slice_fm _ _
  have c := all_countable (M:=M) (fun q : List B × List B × ℕ =>
    {a | E q.2.2 (read q.1) (read q.2.1) ↔ E q.2.2 (fun i => slice (read q.1 i) a)
      (fun i => slice (read q.2.1 i) a)}) fun _ => slice_row _ _ _
  refine Filter.mem_of_superset (M.U.inter_mem a c) ?_
  rintro t ⟨u,v⟩
  constructor
  · intro φ x w
    obtain ⟨L,l⟩ := code w
    have h : Sat φ (read L) ↔ Sat φ (fun i => slice (read L i) t) := u (L,φ)
    exact (sat_congr φ l).symm.trans (h.trans (sat_congr φ fun i hi =>
      congrArg (fun p => slice p t) (l i hi)))
  intro n x y w
  obtain ⟨L,l⟩ := code (n:=n+1) (x:=x) fun i hi => (w i (Nat.le_of_lt_succ hi)).1
  obtain ⟨R,r⟩ := code (n:=n+1) (x:=y) fun i hi => (w i (Nat.le_of_lt_succ hi)).2
  have h : E n (read L) (read R) ↔ E n (fun i => slice (read L i) t)
      (fun i => slice (read R i) t) := v (L,R,n)
  have l' (i) (w : i ≤ n) := l i (Nat.lt_succ_of_le w)
  have r' (i) (w : i ≤ n) := r i (Nat.lt_succ_of_le w)
  have a' (i) (w : i ≤ n) := congrArg (fun p => slice p t) (l' i w)
  have b' (i) (w : i ≤ n) := congrArg (fun p => slice p t) (r' i w)
  exact ⟨fun p => (h.mp (E.congr p (fun i hi => (l' i hi).symm)
      (fun i hi => (r' i hi).symm))).congr a' b',
    fun p => (h.mpr (E.congr p (fun i hi => (a' i hi).symm)
      (fun i hi => (b' i hi).symm))).congr l' r'⟩


theorem slice_diagonal (Y : Ω → I) :
    {a | DiagramOn (Y '' Set.Iio a) (fun p => slice p a)} ∈ M.U := by
  classical
  have dg := M.diag_list (fun L : List Ω =>
    {a | DiagramOn ((L.map Y).toFinset : Set I) (fun p => slice p a)})
    (fun _ => slice_finite _)
  refine Filter.mem_of_superset dg fun a ha => from_finite ?_
  intro B w
  choose c hc ec using fun b : B => w b.property
  let L := B.attach.toList.map c
  have l : ∀ i ∈ L, i < a := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    exact hc v
  have t : DiagramOn ((L.map Y).toFinset : Set I) (fun p => slice p a) := ha L l
  refine t.restrict ?_
  intro p hp
  have m : c ⟨p,hp⟩ ∈ L := List.mem_map_of_mem
    (Finset.mem_toList.mpr (Finset.mem_attach _ _))
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,ec _⟩)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_fm
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.from_finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.diagram_congr
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_diagonal

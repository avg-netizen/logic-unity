import LogicUnity.CrossRepo.ImageCoreCofinalLiftTerminalRoofs
import Mathlib.Logic.Small.List

/-!
# Diagram hulls of set size

A countable hull suffices for the finite diagrams over each fixed
parameter list. Close a set-sized collection of points under those
countable hulls, the operations for completion, and every set-sized
initial segment. This permits a shift over the class of all small
ordinals before applying the countable collapse.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageInvariance

variable {Λ : Type 1} [LinearOrder Λ] [WellFoundedLT Λ]
variable {a b x y : Λ} {F G : Finset Λ} {A B X : Set Λ}

structure SetHull (B : Set Λ) : Prop where
  small : _root_.Small.{0} B
  closed : ClosedI (Subtype.val : B → Λ)
  down : ∀ x ∈ B, _root_.Small.{0} (Set.Iio x) → ∀ y < x, y ∈ B
  diagram : ∀ F : Finset Λ, ∃ f : Λ → Λ,
    (∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q) ∧ (∀ x ∈ F, f x ∈ B) ∧
    (∀ x ∈ F, x ∈ B → f x = x) ∧
    ∀ zs l, (∀ x ∈ zs, x ∈ F) → (Fact zs l ↔ Fact (zs.map f) l)

namespace SetHull

private theorem small_count {Y : Type 1} {s : Set Y} (h : s.Countable) : _root_.Small.{0} s := by
  obtain ⟨e,t⟩ := h
  exact small_of_injective t

open Classical in
private noncomputable def downSet (x : Λ) : Set Λ :=
  if _root_.Small.{0} (Set.Iio x) then Set.Iio x else ∅

omit [WellFoundedLT Λ] in
private theorem down_small (x : Λ) : _root_.Small.{0} (downSet x) := by
  unfold downSet
  split
  · assumption
  exact small_count Set.countable_empty

private theorem next_small (v : _root_.Small.{0} X) :
    _root_.Small.{0} (ImageInvariance.next ImageInvariance.op X) := by
  let J := (ℕ × ℕ) × List X × List X × List X
  let S (q : J) := {y | y ∈ ImageInvariance.op q.1 (q.2.1.map Subtype.val)
    (q.2.2.1.map Subtype.val) (q.2.2.2.map Subtype.val)}
  haveI c (q : J) : _root_.Small.{0} (S q) := small_count (List.finite_toSet _).countable
  have sub : ImageInvariance.next ImageInvariance.op X ⊆ X ∪ ⋃ q : J, S q := by
    rintro y (i|⟨k,L₁,L₂,L₃,h₁,h₂,h₃,t⟩)
    · exact Or.inl i
    obtain ⟨M₁,rfl⟩ := lift_list L₁ h₁
    obtain ⟨M₂,rfl⟩ := lift_list L₂ h₂
    obtain ⟨M₃,rfl⟩ := lift_list L₃ h₃
    exact Or.inr (Set.mem_iUnion.mpr ⟨(k,M₁,M₂,M₃),t⟩)
  exact small_subset sub

private noncomputable def patch (a : Λ) (P : List Λ) : Set Λ :=
  (exists_diagramHull (A:={x | x ∈ P}) a (List.finite_toSet _).countable).choose

private theorem patch_spec (a : Λ) (P : List Λ) :
    {x | x ∈ P} ⊆ patch a P ∧ DiagramHull (patch a P) :=
  (exists_diagramHull a (List.finite_toSet _).countable).choose_spec

private noncomputable def step (a : Λ) (X : Set Λ) :=
  ImageInvariance.next ImageInvariance.op X ∪
    (⋃ q : X, downSet q.1) ∪ ⋃ L : List X, patch a (L.map Subtype.val)

private theorem step_small (a : Λ) (v : _root_.Small.{0} X) : _root_.Small.{0} (step a X) := by
  haveI := next_small v
  haveI (q : X) : _root_.Small.{0} (downSet q.1) := down_small _
  haveI (L : List X) : _root_.Small.{0} (patch a (L.map Subtype.val)) :=
    small_count (patch_spec _ _).2.count
  unfold step
  infer_instance

theorem exists_above (a : Λ) (v : _root_.Small.{0} A) :
    ∃ B : Set Λ, A ⊆ B ∧ SetHull B := by
  classical
  let grow (n : ℕ) := (step a)^[n] A
  let B := ⋃ n, grow n
  have succ (n) : grow (n+1) = step a (grow n) := by simp [grow,Function.iterate_succ_apply']
  haveI small (n) : _root_.Small.{0} (grow n) := by
    induction n with
    | zero => exact v
    | succ n ih => rw [succ]; exact step_small a ih
  have mono : Monotone grow := by
    apply monotone_nat_of_le_succ
    intro n x i
    rw [succ]
    exact Or.inl (Or.inl (Or.inl i))
  have inc (n) : grow n ⊆ B := Set.subset_iUnion grow n
  have add (n) : step a (grow n) ⊆ B := by rw [← succ];exact inc _
  have stage (L : List Λ) (sub : ∀ x ∈ L, x ∈ B) : ∃ k, ∀ x ∈ L, x ∈ grow k := by
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons y L ih =>
      obtain ⟨k,t⟩ := ih (fun _ j => sub _ (List.mem_cons_of_mem _ j))
      obtain ⟨n,u⟩ := Set.mem_iUnion.mp (sub _ List.mem_cons_self)
      refine ⟨max k n,?_⟩
      intro x i
      rcases List.mem_cons.mp i with rfl|j
      exacts [mono (le_max_right _ _) u,mono (le_max_left _ _) (t _ j)]
  refine ⟨B,inc 0,?_,?_,?_,?_⟩
  · unfold B; infer_instance
  · refine (closed_of_ops ?_).1
    intro i L M N s t u y h
    obtain ⟨r,p⟩ := stage L s
    obtain ⟨q,b⟩ := stage M t
    obtain ⟨j,d⟩ := stage N u
    exact add (max r (max q j)) (Or.inl (Or.inl (Or.inr ⟨i,L,M,N,
      fun _ e => mono (le_max_left _ _) (p _ e),
      fun _ e => mono ((le_max_left _ _).trans (le_max_right _ _)) (b _ e),
      fun _ e => mono ((le_max_right _ _).trans (le_max_right _ _)) (d _ e),h⟩)))
  · intro x i h y l
    obtain ⟨n,j⟩ := Set.mem_iUnion.mp i
    have k : y ∈ downSet x := by rw [downSet,if_pos h];exact l
    exact add n (.inl (.inr (Set.mem_iUnion.mpr ⟨⟨x,j⟩,k⟩)))
  intro F
  let L := (F.filter (· ∈ B)).toList
  obtain ⟨n,t⟩ := stage L (fun _ i => (Finset.mem_filter.mp (Finset.mem_toList.mp i)).2)
  obtain ⟨M,q⟩ := lift_list L t
  obtain ⟨u,w⟩ := patch_spec a L
  obtain ⟨f,p,b,m,h⟩ := w.diagram F
  refine ⟨f,p,?_,fun x i e => m _ i (u (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨i,e⟩))),h⟩
  exact fun x i => add n (Or.inr (Set.mem_iUnion.mpr ⟨M,by rw [q]; exact b _ i⟩))

end SetHull
theorem SetHull.no_max (k : SetHull B) (u : ∀ x : Λ, ∃ y, x < y) :
    ∀ p : B, ∃ q : B, p < q := by
  intro p
  obtain ⟨y,e⟩ := u p
  obtain ⟨f,m,v,h,_⟩ := k.diagram {p.1,y}
  exact ⟨⟨f y,v _ (by simp)⟩,show p.1 < f y from
    (h _ (by simp) p.2).symm.trans_lt (m _ (by simp) _ (by simp) e)⟩


private abbrev O := Ordinal.{0}

theorem SetHull.collapse (v : SetHull B) (u : ∀ x : Λ, ∃ y, x < y) :
    ∃ f : Λ → O, Collapse B f := by
  classical
  haveI := v.small
  rcases InitialSeg.total (α:=B) (β:=O) (· < ·) (· < ·) with h|h
  · let f (x : Λ) := if i : x ∈ B then h ⟨x,i⟩ else 0
    have fe (x) (i : x ∈ B) : f x = h ⟨x,i⟩ := dif_pos i
    have mono : StrictMono h := fun _ _ e => h.map_rel_iff.mpr e
    have ini : ∀ x a, a < h x → a ∈ Set.range h := fun _ _ e => h.mem_range_of_rel e
    refine ⟨f,?_,?_,?_⟩
    · intro x i y j l
      rw [fe _ i,fe _ j]
      exact mono l
    · intro x i a e
      rw [fe _ i] at e
      obtain ⟨y,k⟩ := ini _ _ e
      exact ⟨y,y.2,(fe _ y.2).trans k⟩
    intro zs l w
    obtain ⟨ys,e⟩ := lift_list zs w
    have k : zs.map f = ys.map h := by
      rw [← e,List.map_map]
      exact List.map_congr_left fun z _ => fe z z.2
    rw [k,← e,← hull_fact v.closed ys l]
    exact fact_initial mono ini (v.no_max u) ys l
  exact (not_small_ordinal.{0,0} (small_of_injective h.injective)).elim

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SetHull.exists_above
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SetHull.collapse

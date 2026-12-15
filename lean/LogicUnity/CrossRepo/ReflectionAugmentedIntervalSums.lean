import LogicUnity.CrossRepo.ReflectionRepeatHeadGame

/-! Decompose an exact native open diagram into genuine ordered sums
at aligned, non-crossed interval boundaries. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AugmentedIntervalSums

open Ordinal Order AllFiniteScales PoweredCuts VaryingSumGame TaggedSumGame
open ExceptionalScaleCore
abbrev O := Ordinal.{0}

structure Partition (I : Type*) [LinearOrder I] (c : O) where
  lo : I → O
  hi : I → O
  upper : ∀ i, hi i≤c
  separated : ∀ i j, i<j → hi i≤lo j
  covers : ∀ z<c, ∃ i, lo i≤z ∧ z<hi i
  no_cross : ∀ i {a b}, a<lo i → AugPair a b → b<lo i

variable {I : Type*} [LinearOrder I] {c : O}
abbrev Fiber (p : Partition I c) (i : I) := ↥(Set.Ico (p.lo i) (p.hi i))

def eval (p : Partition I c) (x : Pos (Fiber p)) : Set.Iio c :=
  ⟨x.val.val,x.val.prop.2.trans_le (p.upper _)⟩

theorem eval_strict (p : Partition I c) {x y : Pos (Fiber p)} (ij : x.idx<y.idx) :
    (eval p x).val<(eval p y).val :=
  x.val.prop.2.trans_le ((p.separated _ _ ij).trans y.val.prop.1)

theorem eval_order (p : Partition I c) (x y : Pos (Fiber p)) :
    x<y ↔ eval p x<eval p y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact iff_of_true (Or.inl lt) (eval_strict p lt)
  · rw [mk_lt]
    simp only [lt_irrefl, false_or]
    exact ⟨fun ⟨_,g⟩ => g,fun g => ⟨trivial,g⟩⟩
  · rw [mk_lt]
    refine iff_of_false ?_ (not_lt_of_ge (eval_strict p gt).le)
    exact fun e => e.elim (not_lt_of_ge gt.le) (fun ⟨eq,_⟩ => (ne_of_gt gt) eq)

theorem eval_inj (p : Partition I c) : Function.Injective (eval p) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((ne_of_lt (eval_strict p lt)) (congrArg Subtype.val eq)).elim
  · exact (mk_inj _ _).mpr (Subtype.ext (congrArg (fun a : Set.Iio c => a.val) eq))
  · exact ((ne_of_gt (eval_strict p gt)) (congrArg Subtype.val eq)).elim

theorem eval_surj (p : Partition I c) : Function.Surjective (eval p) := by
  intro x
  obtain ⟨i,l,h⟩ := p.covers x.val x.prop
  exact ⟨⟨i,⟨x.val,l,h⟩⟩,rfl⟩

theorem pair_one_fiber (p : Partition I c) {x z : Pos (Fiber p)}
    (q : AugPair (eval p x).val (eval p z).val) : x.idx=z.idx := by
  rcases lt_trichotomy x.idx z.idx with lt|eq|gt
  · have a := x.val.prop.2.trans_le (p.separated _ _ lt)
    exact (not_lt_of_ge z.val.prop.1 (p.no_cross z.idx a q)).elim
  · exact eq
  · have lt : (eval p x).val<(eval p z).val := q.elim FivePieceBraces.finite_increasing (fun ⟨a,b⟩ =>
      a.symm ▸ b.symm ▸ FirstDoubleLimit.source_lt)
    exact ((not_lt_of_ge (eval_strict p gt).le) lt).elim

theorem index_between (p : Partition I c) {x y z : Pos (Fiber p)}
    (eq : x.idx=z.idx) (lo : (eval p x).val≤(eval p y).val)
    (hi : (eval p y).val≤(eval p z).val) : y.idx=x.idx := by
  rcases lt_trichotomy y.idx x.idx with lt|same|gt
  · exact ((not_lt_of_ge lo) (eval_strict p lt)).elim
  · exact same
  · exact ((not_lt_of_ge hi) (eval_strict p (eq ▸ gt))).elim

private theorem between {a b z : O} {xs : List O} (inc : (a::xs).Pairwise (· < ·))
    (last : (a::xs).getLast?=some z) (bm : b∈xs) : a≤b ∧ b≤z := by
  refine ⟨((List.pairwise_cons.mp inc).1 _ bm).le,?_⟩
  obtain ⟨ps,eq⟩ := List.getLast?_eq_some_iff.mp last
  have mem := List.mem_cons_of_mem a bm
  rw [eq] at inc mem
  rcases List.mem_append.mp mem with left|right
  · exact ((List.pairwise_append.mp inc).2.2 _ left _ (by simp)).le
  · have e : b=z := by simpa using right
    exact e.le

omit [LinearOrder I] in
private theorem list_of_same_index {U : I → Type*} (i : I) (xs : List (Pos U))
    (same : ∀ x∈xs, x.idx=i) : ∃ ys : List (U i), xs=ys.map (Pos.mk i) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,eq⟩ := ih (fun y hy => same y (List.mem_cons_of_mem _ hy))
    obtain ⟨j,a⟩ := x
    have id : j=i := same ⟨j,a⟩ (by simp)
    subst j
    exact ⟨a::ys,by rw [List.map_cons,←eq]⟩

def FiberRows (p : Partition I c) (i : I) (xs : List (Fiber p i)) (l : ℕ) : Prop :=
  Fact (xs.map Subtype.val) l

theorem eval_rows (p : Partition I c) (exact : ∀ z<c, ExceptionalScaleCore.Exact z)
    (xs : List (Pos (Fiber p))) (l : ℕ) :
    rows (FiberRows p) xs l ↔ OpenRows c (xs.map (eval p)) l := by
  constructor
  · rintro ⟨i,ys,rfl,f⟩
    unfold OpenRows
    rw [List.map_map,List.map_map]
    exact f
  · intro f
    cases xs with
    | nil => simp [OpenRows,Fact] at f
    | cons x xs =>
      let val := fun y : Pos (Fiber p) => (eval p y).val
      have fa : Fact ((x::xs).map val) l := by simpa only [OpenRows,List.map_map,val,Function.comp_def] using f
      obtain ⟨z,zl⟩ : ∃ z, (x::xs).getLast?=some z := Option.isSome_iff_exists.mp (by simp)
      have last : ((x::xs).map val).getLast?=some (val z) := by rw [List.getLast?_map,zl]; rfl
      obtain ⟨inc,_,_,a,ha,pair⟩ := (exact _ (eval p z).prop _ _ last).mp fa
      have ea : val x=a := Option.some.inj ha
      have same : x.idx=z.idx := by
        apply pair_one_fiber p
        change AugPair (val x) (val z)
        rw [ea]; exact pair
      obtain ⟨ys,eq⟩ := list_of_same_index x.idx (x::xs) (by
        intro y ym
        rcases List.mem_cons.mp ym with rfl|mem
        · rfl
        · have w := between (a:=val x) (xs:=xs.map val) inc last
            (List.mem_map.mpr ⟨y,mem,rfl⟩)
          exact index_between p same w.1 w.2)
      refine ⟨x.idx,ys,eq,?_⟩
      rw [eq,List.map_map] at fa
      exact fa

noncomputable def partitionIso (p : Partition I c) (exact : ∀ z<c, ExceptionalScaleCore.Exact z) :
    RowIso (rows (FiberRows p)) (OpenRows c) :=
  ⟨Equiv.ofBijective (eval p) ⟨eval_inj p,eval_surj p⟩,eval_order p,eval_rows p exact⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AugmentedIntervalSums

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AugmentedIntervalSums.partitionIso

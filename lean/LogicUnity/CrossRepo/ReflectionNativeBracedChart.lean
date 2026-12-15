import LogicUnity.CrossRepo.ReflectionTripleLimitSource
import LogicUnity.CrossRepo.ReflectionBracketGames

/-! Model a single exceptional bracket as one cross-component
relation over an otherwise separated exact native diagram. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeBracedChart

open Ordinal Order AllFiniteScales PoweredCuts VaryingSumGame TaggedSumGame BracketGames
abbrev O := Ordinal.{0}

structure Cover (I : Type*) [LinearOrder I] (c : O) where
  lo : I → O
  hi : I → O
  upper : ∀ i, hi i≤c
  separated : ∀ i j, i<j → hi i≤lo j
  covers : ∀ z<c, ∃ i, lo i≤z ∧ z<hi i

variable {I : Type*} [LinearOrder I] {c : O}
abbrev Fiber (p : Cover I c) (i : I) := ↥(Set.Ico (p.lo i) (p.hi i))

def eval (p : Cover I c) (x : Pos (Fiber p)) : Set.Iio c :=
  ⟨x.val.val,x.val.prop.2.trans_le (p.upper _)⟩

theorem eval_strict (p : Cover I c) {x y : Pos (Fiber p)} (ij : x.idx<y.idx) :
    (eval p x).val<(eval p y).val :=
  x.val.prop.2.trans_le ((p.separated _ _ ij).trans y.val.prop.1)

theorem eval_order (p : Cover I c) (x y : Pos (Fiber p)) :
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

theorem eval_inj (p : Cover I c) : Function.Injective (eval p) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((ne_of_lt (eval_strict p lt)) (congrArg Subtype.val eq)).elim
  · exact (mk_inj _ _).mpr (Subtype.ext (congrArg (fun a : Set.Iio c => a.val) eq))
  · exact ((ne_of_gt (eval_strict p gt)) (congrArg Subtype.val eq)).elim

theorem eval_surj (p : Cover I c) : Function.Surjective (eval p) := by
  intro x
  obtain ⟨i,l,h⟩ := p.covers x.val x.prop
  exact ⟨⟨i,⟨x.val,l,h⟩⟩,rfl⟩

theorem index_between (p : Cover I c) {x y z : Pos (Fiber p)}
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

def FiberRows (p : Cover I c) (i : I) (xs : List (Fiber p i)) (l : ℕ) : Prop :=
  Fact (xs.map Subtype.val) l

def BarePairShape (P : O → O → Prop) (z : O) (xs : List O) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
    ∃ x, xs.head?=some x ∧ P x z

theorem pair_same_fiber (p : Cover I c) {P : O → O → Prop}
    (increasing : ∀ {a b}, P a b → a<b)
    (nc : ∀ i {a b}, a<p.lo i → P a b → b<p.lo i)
    {x z : Pos (Fiber p)} (q : P (eval p x).val (eval p z).val) : x.idx=z.idx := by
  rcases lt_trichotomy x.idx z.idx with lt|eq|gt
  · have a := x.val.prop.2.trans_le (p.separated _ _ lt)
    exact ((not_lt_of_ge z.val.prop.1) (nc z.idx a q)).elim
  · exact eq
  · exact ((not_lt_of_ge (eval_strict p gt).le) (increasing q)).elim

theorem eval_braced (p : Cover I c) {P : O → O → Prop} {u v : O} {head roof : I}
    (exact : ∀ z<c, ∀ xs l, xs.getLast?=some z →
      (Fact xs l ↔ BarePairShape (fun a b => P a b ∨ (a=u ∧ b=v)) z xs l))
    (incP : ∀ {a b}, P a b → a<b)
    (nc : ∀ i {a b}, a<p.lo i → P a b → b<p.lo i)
    (headPt : ∀ x : Pos (Fiber p), x.idx=head ↔ (eval p x).val=u)
    (roofPt : ∀ x : Pos (Fiber p), x.idx=roof ↔ (eval p x).val=v)
    (xs : List (Pos (Fiber p))) (l : ℕ) :
    bracedRows (FiberRows p) head roof xs l ↔ OpenRows c (xs.map (eval p)) l := by
  cases xs with
  | nil =>
    constructor
    · rintro (⟨i,ys,eq,f⟩|⟨_,len,_,_,_⟩)
      · have emp : ys=[] := by simpa using eq.symm
        subst ys
        exact f
      · simp at len
    · intro f
      exact Or.inl ⟨head,[],rfl,f⟩
  | cons x xs =>
    let val := fun y : Pos (Fiber p) => (eval p y).val
    let ys := x::xs
    obtain ⟨z,zl⟩ : ∃ z, ys.getLast?=some z := Option.isSome_iff_exists.mp (by simp [ys])
    have last : (ys.map val).getLast?=some (val z) := by rw [List.getLast?_map,zl]; rfl
    have ha : ys.head?=some x := rfl
    change bracedRows (FiberRows p) head roof ys l ↔ _
    unfold OpenRows
    rw [List.map_map]
    change _ ↔ Fact (ys.map val) l
    constructor
    · rintro (⟨i,ws,e,f⟩|⟨inc,len,step,hx,hz⟩)
      · rw [e,List.map_map]
        exact f
      · rw [List.head?_map,ha] at hx
        rw [List.getLast?_map,zl] at hz
        have xi := Option.some.inj hx
        have zi := Option.some.inj hz
        apply (exact _ (eval p z).prop _ _ last).mpr
        refine ⟨?_,by simpa only [List.length_map] using len,step,val x,?_,Or.inr
          ⟨(headPt x).mp xi,(roofPt z).mp zi⟩⟩
        · rw [List.pairwise_map]
          exact inc.imp (fun {a b} lt => (eval_order p a b).mp lt)
        · rw [List.head?_map,ha]; rfl
    · intro f
      obtain ⟨inc,len,step,a,ah,ep⟩ := (exact _ (eval p z).prop _ _ last).mp f
      have eq : val x=a := Option.some.inj ah
      rcases ep with core|⟨au,zv⟩
      · have same : x.idx=z.idx := by
          apply pair_same_fiber p incP nc
          change P (val x) (val z)
          rw [eq]; exact core
        obtain ⟨ws,es⟩ := list_of_same_index x.idx ys (by
          intro y ym
          rcases List.mem_cons.mp ym with rfl|mem
          · rfl
          · have w := between (a:=val x) (xs:=xs.map val) inc last
              (List.mem_map.mpr ⟨y,mem,rfl⟩)
            exact index_between p same w.1 w.2)
        refine Or.inl ⟨x.idx,ws,es,?_⟩
        rw [es,List.map_map] at f
        exact f
      · refine Or.inr ⟨?_,by simpa only [List.length_map] using len,step,?_,?_⟩
        · rw [List.pairwise_map] at inc
          exact inc.imp (fun {a b} lt => (eval_order p a b).mpr lt)
        · rw [List.head?_map,ha]
          exact congrArg some ((headPt x).mpr (eq.trans au))
        · rw [List.getLast?_map,zl]
          exact congrArg some ((roofPt z).mpr zv)

noncomputable def bracedIso (p : Cover I c) {P : O → O → Prop} {u v : O} {head roof : I}
    (exact : ∀ z<c, ∀ xs l, xs.getLast?=some z →
      (Fact xs l ↔ BarePairShape (fun a b => P a b ∨ (a=u ∧ b=v)) z xs l))
    (incP : ∀ {a b}, P a b → a<b)
    (nc : ∀ i {a b}, a<p.lo i → P a b → b<p.lo i)
    (headPt : ∀ x : Pos (Fiber p), x.idx=head ↔ (eval p x).val=u)
    (roofPt : ∀ x : Pos (Fiber p), x.idx=roof ↔ (eval p x).val=v) :
    RowIso (bracedRows (FiberRows p) head roof) (OpenRows c) :=
  ⟨Equiv.ofBijective (eval p) ⟨eval_inj p,eval_surj p⟩,eval_order p,
    eval_braced p exact (fun h => incP h) nc headPt roofPt⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeBracedChart

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeBracedChart.bracedIso

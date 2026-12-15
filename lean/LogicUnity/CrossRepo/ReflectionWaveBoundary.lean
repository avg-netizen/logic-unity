import LogicUnity.CrossRepo.ReflectionDiagramFirstCore

/-! Capped views can recognize accumulation boundaries even when a
step-two roof at the cap would be masked. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary

open FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType Ordinal Order

abbrev Unary := language.BoundedFormula Empty 1

def roof : Unary :=
  (BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 2),.var (.inr 1),.var (.inr 0)] :
    language.BoundedFormula Empty 3).ex.ex

def boundary : Unary := roof ⊔ cofinalBelow Symbol.lt roof

def Roof (z : Ordinal.{0}) : Prop := ∃ x y, Fact [x,y,z] 2

def LimitRoof (z : Ordinal.{0}) : Prop := ∀ q < z, ∃ y, q < y ∧ y < z ∧ Roof y

theorem roof_realize {c : Ordinal.{0}} (R : List (Point c) → ℕ → Prop) (z : Point c) :
    letI := structureOf R
    Holds roof (Empty.elim : Empty → Point c) z ↔ ∃ x y, R [x,y,z] 2 := by
  letI := structureOf R
  unfold roof Holds
  simp only [BoundedFormula.realize_ex]
  constructor
  · rintro ⟨y,x,h⟩
    exact ⟨x,y,h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨y,x,h⟩

/-- The roof predicate in either mask really sees exactly the earlier
step-two roofs; it never leaks a roof at its own cap. -/
theorem roof_view {c z : Ordinal.{0}} (high : Bool) (zc : z≤c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) roof Empty.elim ⟨z,zc⟩ ↔
      z<c ∧ Roof z := by
  letI := structureOf (view Fact c high)
  rw [roof_realize (view Fact c high)]
  constructor
  · rintro ⟨x,y,hr,mask⟩
    have zlt : z<c := by
      rcases mask with h|h
      · exact h ⟨z,zc⟩ (by simp)
      · omega
    exact ⟨zlt,x.val,y.val,hr⟩
  · rintro ⟨zlt,x,y,hr⟩
    have inc := (fact_shape hr).1.1
    have xz := (List.pairwise_cons.mp inc).1 z (by simp)
    have yz := (List.pairwise_cons.mp inc.of_cons).1 z (by simp)
    refine ⟨⟨x,(xz.trans_le zc).le⟩,⟨y,(yz.trans_le zc).le⟩,hr,Or.inl ?_⟩
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    exacts [xz.trans zlt,yz.trans zlt,zlt]

/-- Full closed-boundary formula: visible isolated roofs together
with their left accumulation points. The least point 0 is included
by the vacuous cofinality condition. -/
theorem boundary_view {c z : Ordinal.{0}} (high : Bool) (zc : z≤c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) boundary Empty.elim ⟨z,zc⟩ ↔
      (z<c ∧ Roof z) ∨ LimitRoof z := by
  letI := structureOf (view Fact c high)
  change (boundary.Realize Empty.elim (fun _ => (⟨z,zc⟩ : Point c))) ↔ _
  rw [boundary,BoundedFormula.realize_sup]
  change (@Holds language Empty (Point c) _ roof Empty.elim ⟨z,zc⟩ ∨
    @Holds language Empty (Point c) _ (cofinalBelow Symbol.lt roof) Empty.elim ⟨z,zc⟩) ↔ _
  rw [roof_view high zc,holds_cofinalBelow]
  apply or_congr Iff.rfl
  constructor
  · intro h q qz
    obtain ⟨y,qy,yz,hy⟩ := h ⟨q,qz.le.trans zc⟩ qz
    exact ⟨y.val,qy,yz,((roof_view high y.prop).mp hy).2⟩
  · intro h q (qz : q.val<z)
    obtain ⟨y,qy,yz,hy⟩ := h q.val qz
    exact ⟨⟨y,yz.le.trans zc⟩,qy,yz,(roof_view high _).mpr ⟨yz.trans_le zc,hy⟩⟩

/-- An elementary map preserves an arbitrary closed unary test. -/
theorem map_test {e c : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (p : Unary) (x : Point e) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) p Empty.elim (f.fn x) ↔
    @Holds language Empty (Point e) (structureOf (view Fact e high)) p Empty.elim x := by
  letI E := structureOf (view Fact e high)
  letI C := structureOf (view Fact c high)
  have env : f ∘ (Empty.elim : Empty → Point e) = (Empty.elim : Empty → Point c) :=
    funext (fun z => nomatch z)
  have h := @ElementaryEmbedding.map_boundedFormula language _ _ E C f _ _
    p Empty.elim (fun _ => x)
  rwa [env] at h

/-- A uniquely identified boundary common to both views is fixed,
including the case where it is the source cap. -/
theorem fixed_of_unique_test {e c z : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (ze : z≤e) (p : Unary)
    (source : @Holds language Empty (Point e) (structureOf (view Fact e high)) p Empty.elim ⟨z,ze⟩)
    (target : ∀ x : Point c,
      @Holds language Empty (Point c) (structureOf (view Fact c high)) p Empty.elim x → x.val=z) :
    (f.fn ⟨z,ze⟩).val=z := target _ ((map_test f p _).mpr source)


/-- Restrict the lower challenge to a definable suborder. In the
closed boundary order this computes divisibility of the index by
successive powers of omega, rather than ambient cofinality. -/
def relativeCofinal (base p : Unary) : Unary :=
  let test : language.BoundedFormula Empty 3 :=
    BoundedFormula.rel Symbol.lt ![.var (.inr 1),.var (.inr 2)] ⊓
    BoundedFormula.rel Symbol.lt ![.var (.inr 2),.var (.inr 0)] ⊓
    p.relabel (n := 2) Sum.inl
  let lower : language.BoundedFormula Empty 2 :=
    BoundedFormula.rel Symbol.lt ![.var (.inr 1),.var (.inr 0)] ⊓ base.relabel (n := 1) Sum.inl
  (lower.imp test.ex).all

theorem relative_realize {c : Ordinal.{0}} (R : List (Point c) → ℕ → Prop)
    (base p : Unary) (x : Point c) :
    letI := structureOf R
    Holds (relativeCofinal base p) Empty.elim x ↔
    ∀ q : Point c, q.val<x.val → Holds base Empty.elim q →
      ∃ y : Point c, q.val<y.val ∧ y.val<x.val ∧ Holds p Empty.elim y := by
  letI := structureOf R
  unfold relativeCofinal Holds
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro q
  rw [BoundedFormula.realize_imp,BoundedFormula.realize_inf,BoundedFormula.realize_ex]
  let S : Fin 2 → Point c := Fin.snoc (fun _ : Fin 1 => x) q
  have e : S ∘ Fin.natAdd 1 = (fun _ : Fin 1 => q) := by
    funext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  have em : (Sum.elim Empty.elim (S ∘ Fin.castAdd 1) ∘ Sum.inl : Empty → Point c) =
      Empty.elim := funext (fun w => nomatch w)
  change (_ ∧ (base.relabel (n:=1) Sum.inl).Realize Empty.elim S → _) ↔ _
  rw [BoundedFormula.realize_relabel,e,em]
  rw [and_imp]
  apply imp_congr Iff.rfl
  apply imp_congr Iff.rfl
  apply exists_congr
  intro y
  rw [BoundedFormula.realize_inf,BoundedFormula.realize_inf]
  let T : Fin 3 → Point c := Fin.snoc S y
  have et : T ∘ Fin.natAdd 2 = (fun _ : Fin 1 => y) := by
    funext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  have emt : (Sum.elim Empty.elim (T ∘ Fin.castAdd 1) ∘ Sum.inl : Empty → Point c) =
      Empty.elim := funext (fun w => nomatch w)
  change ((_ ∧ _) ∧ (p.relabel (n:=2) Sum.inl).Realize Empty.elim T) ↔ _
  rw [BoundedFormula.realize_relabel,et,emt]
  exact and_assoc

def boundaryLevel : ℕ → Unary
  | 0 => boundary
  | k+1 => boundaryLevel k ⊓ relativeCofinal boundary (boundaryLevel k)

def ClosedRoof (z : Ordinal.{0}) : Prop := Roof z ∨ LimitRoof z

def RoofIndexLevel : ℕ → Ordinal.{0} → Prop
  | 0, z => ClosedRoof z
  | k+1, z => RoofIndexLevel k z ∧
    ∀ q < z, ClosedRoof q → ∃ y, q < y ∧ y < z ∧ RoofIndexLevel k y

/-- Every finite boundary test is local strictly below the cap.
This locality is what converts transported pins to the same
underlying ordinal rather than just another realization of the type. -/
theorem boundaryLevel_local {c z : Ordinal.{0}} (high : Bool) (zc : z<c) (k : ℕ) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (boundaryLevel k) Empty.elim ⟨z,zc.le⟩ ↔ RoofIndexLevel k z := by
  letI := structureOf (view Fact c high)
  induction k generalizing z with
  | zero =>
    simp only [boundaryLevel,RoofIndexLevel,ClosedRoof,boundary_view high,zc,true_and]
  | succ k ih =>
    change Holds (boundaryLevel k ⊓ relativeCofinal boundary (boundaryLevel k))
      Empty.elim (⟨z,zc.le⟩ : Point c) ↔ _
    unfold Holds
    rw [BoundedFormula.realize_inf]
    change (Holds (boundaryLevel k) Empty.elim (⟨z,zc.le⟩ : Point c) ∧
      Holds (relativeCofinal boundary (boundaryLevel k)) Empty.elim
        (⟨z,zc.le⟩ : Point c)) ↔ _
    rw [RoofIndexLevel]
    apply and_congr (ih zc)
    rw [relative_realize (view Fact c high)]
    constructor
    · intro h q qz hq
      have qc := qz.trans zc
      obtain ⟨y,qy,yz,hy⟩ := h ⟨q,qc.le⟩ qz
        ((boundary_view high qc.le).mpr (by simpa [qc,ClosedRoof] using hq))
      exact ⟨y.val,qy,yz,(ih (yz.trans zc)).mp hy⟩
    · intro h q qz hq
      have qc : q.val<c := qz.trans zc
      obtain ⟨y,qy,yz,hy⟩ := h q.val qz
        (by simpa [qc,ClosedRoof] using (boundary_view high q.prop).mp hq)
      exact ⟨⟨y,yz.le.trans zc.le⟩,qy,yz,(ih (yz.trans zc)).mpr hy⟩


/-- At a genuine accumulation boundary the finite tests survive
even if the tested point is the cap. -/
theorem boundaryLevel_at_limit {c z : Ordinal.{0}} (high : Bool) (zc : z≤c)
    (lim : LimitRoof z) (k : ℕ) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (boundaryLevel k) Empty.elim ⟨z,zc⟩ ↔ RoofIndexLevel k z := by
  letI := structureOf (view Fact c high)
  induction k with
  | zero =>
    simp [boundaryLevel,RoofIndexLevel,ClosedRoof,boundary_view high,lim]
  | succ k ih =>
    change Holds (boundaryLevel k ⊓ relativeCofinal boundary (boundaryLevel k))
      Empty.elim (⟨z,zc⟩ : Point c) ↔ _
    unfold Holds
    rw [BoundedFormula.realize_inf]
    change (Holds (boundaryLevel k) Empty.elim (⟨z,zc⟩ : Point c) ∧
      Holds (relativeCofinal boundary (boundaryLevel k)) Empty.elim
        (⟨z,zc⟩ : Point c)) ↔ _
    rw [RoofIndexLevel]
    apply and_congr ih
    rw [relative_realize (view Fact c high)]
    constructor
    · intro h q qz hq
      have qc := qz.trans_le zc
      obtain ⟨y,qy,yz,hy⟩ := h ⟨q,qc.le⟩ qz
        ((boundary_view high qc.le).mpr (by simpa [qc,ClosedRoof] using hq))
      exact ⟨y.val,qy,yz,(boundaryLevel_local high (yz.trans_le zc) k).mp hy⟩
    · intro h q qz hq
      have qc : q.val<c := qz.trans_le zc
      obtain ⟨y,qy,yz,hy⟩ := h q.val qz
        (by simpa [qc,ClosedRoof] using (boundary_view high q.prop).mp hq)
      exact ⟨⟨y,yz.le.trans zc⟩,qy,yz,(boundaryLevel_local high (yz.trans_le zc) k).mpr hy⟩


theorem zero_fixed {e c : Ordinal.{0}} {high : Bool} (f : Map Fact e c high) :
    (f.fn ⟨0,(show 0≤e from zero_le)⟩).val=0 := by
  by_contra h
  have p := positive_first_move f ((show 0≤e from zero_le)) (lt_of_le_of_ne zero_le (Ne.symm h))
  exact (lt_irrefl 0) p

private theorem reflect_between {e c : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (p : Unary) (x v : Point e) :
    (∃ y : Point c, (f.fn x).val < y.val ∧ y.val < (f.fn v).val ∧
      @Holds language Empty (Point c) (structureOf (view Fact c high)) p Empty.elim y) ↔
    (∃ y : Point e, x.val < y.val ∧ y.val < v.val ∧
      @Holds language Empty (Point e) (structureOf (view Fact e high)) p Empty.elim y) := by
  letI E := structureOf (view Fact e high)
  letI C := structureOf (view Fact c high)
  have env : f ∘ (Empty.elim : Empty → Point e) = (Empty.elim : Empty → Point c) :=
    funext (fun z => nomatch z)
  have h := @exists_between_map language (Point e) (Point c) Empty E C f Symbol.lt
    p Empty.elim x v
  rw [env] at h
  exact h

/-- A next-boundary instruction with finite derivative index k.
If its target lies strictly below the target cap, it must also lie
strictly below the source cap and is fixed. This encodes the
successive steps in a finite Cantor-normal-form boundary name. -/
theorem next_local_fixed {e c x y : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c) (xe : x≤e)
    (fix : (f.fn ⟨x,xe⟩).val=x) (p : Unary) (P' : Ordinal.{0} → Prop)
    (loc0 : ∀ {w z : Ordinal.{0}}, ∀ h : z<w,
      @Holds language Empty (Point w) (structureOf (view Fact w high)) p Empty.elim ⟨z,h.le⟩ ↔ P' z)
    (xy : x<y) (yc : y<c) (mark : P' y)
    (least : ∀ z, x<z → z<y → ¬ P' z) :
    ∃ ye : y<e, (f.fn ⟨y,ye.le⟩).val=y := by
  let X : Point e := ⟨x,xe⟩
  let V : Point e := ⟨e,(show e≤e from le_rfl)⟩
  let Y : Point c := ⟨y,yc.le⟩
  let P : Set Ordinal.{0} := {z | x<z ∧ z<e ∧ P' z}
  have nonempty : P.Nonempty := by
    have ⟨u,xu,ue,hu⟩ :=
      (reflect_between f (p) X V).mp
        ⟨Y,by simpa only [X,fix] using xy,by simpa only [V,cap] using yc,
          (loc0 yc).mpr mark⟩
    exact ⟨u.val,xu,ue,(loc0 ue).mp hu⟩
  obtain ⟨q,⟨xq,qe,hq⟩,minimum⟩ := (wellFounded_lt (α:=Ordinal.{0})).has_min P nonempty
  let Q : Point e := ⟨q,qe.le⟩
  have yq : y≤q := by
    by_contra! qy
    exact least q xq qy hq
  have p' : @Holds language Empty (Point c) (structureOf (view Fact c high))
      (p) Empty.elim (f.fn Q) :=
    (map_test f _ Q).mpr ((loc0 qe).mpr hq)
  have fq : (f.fn Q).val<c := by
    letI E := structureOf (view Fact e high)
    letI C := structureOf (view Fact c high)
    have ne : (f.fn Q).val≠c := by
      intro h
      apply (ne_of_lt qe)
      have e : f.fn Q = f.fn V := Subtype.ext (h.trans cap.symm)
      exact congrArg Subtype.val (f.injective e)
    exact lt_of_le_of_ne (f.fn Q).prop ne
  have fy : (f.fn Q).val≤y := by
    by_contra! yf
    have ⟨r,xr,rq,pr⟩ :=
      (reflect_between f (p) X Q).mp
        ⟨Y,by simpa only [X,fix] using xy,yf,
          (loc0 yc).mpr mark⟩
    have re : r.val<e := rq.trans qe
    exact (minimum r.val ⟨xr,re,(loc0 re).mp pr⟩) rq
  have xf : x < (f.fn Q).val := by
    letI E := structureOf (view Fact e high)
    letI C := structureOf (view Fact c high)
    have hf := (f.map_rel (Symbol.lt : language.Relations 2) ![X,Q]).mpr xq
    change (f.fn X).val < (f.fn Q).val at hf
    simpa only [X,fix] using hf
  have eq : (f.fn Q).val = y := by
    rcases lt_or_eq_of_le fy with lt|eq
    · exact (least _ xf lt ((loc0 fq).mp p')).elim
    · exact eq
  have ye : y<e := yq.trans_lt qe
  have eq' : q=y := le_antisymm (le_of_not_gt (minimum y ⟨xy,ye,mark⟩)) yq
  refine ⟨ye,?_⟩
  have same : Q=(⟨y,ye.le⟩ : Point e) := Subtype.ext eq'
  rwa [←same]


theorem next_level_fixed {e c x y : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c) (xe : x≤e)
    (fix : (f.fn ⟨x,xe⟩).val=x) {k : ℕ}
    (xy : x<y) (yc : y<c) (mark : RoofIndexLevel k y)
    (least : ∀ z, x<z → z<y → ¬ RoofIndexLevel k z) :
    ∃ ye : y<e, (f.fn ⟨y,ye.le⟩).val=y :=
  next_local_fixed f cap xe fix (boundaryLevel k) (RoofIndexLevel k)
    (fun h => boundaryLevel_local high h k) xy yc mark least

/-- If the head lies beyond the last protected boundary and the
target cap is inside the next two gap-lengths, every pin except
the cap pin must be passive, and both endpoints are forced. -/
theorem terminal_after_boundary {d a c : Ordinal.{0}} {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (head : xs.head?=some a) (last : xs.getLast?=some c)
    (da : d<a) (upper : c≤d+ω^(ω:Ordinal)+ω^(ω:Ordinal)) :
    a=d+ω^(ω:Ordinal) ∧ c=d+ω^(ω:Ordinal)+ω^(ω:Ordinal) ∧ xs.length=l+1 ∧ 2≤l := by
  obtain ⟨⟨inc,pos,fit⟩,enough,a',e,head',source,_,f,pins⟩ :=
    (fact_iff_candidate last).mp fact
  have ea : a'=a := Option.some.inj (head'.symm.trans head)
  subst a'
  have zero : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
  have xa : xs[0]=a := (List.getElem?_eq_some_iff.mp zero).2
  let k := xs.length-1-l
  have kfit : k<xs.length := by dsimp [k]; omega
  have xk : xs[k]=e := (List.getElem?_eq_some_iff.mp source).2
  have ae : a≤e := by
    rcases Nat.eq_zero_or_pos k with eq | h
    · have he : xs[k]?=xs[0]? := congrArg (fun i => xs[i]?) eq
      rw [source,zero] at he
      exact (Option.some.inj he).symm.le
    · rw [← xa,← xk]
      exact (List.pairwise_iff_getElem.mp inc 0 k (by omega) kfit h).le
  have endpoint : xs[xs.length-1]'(by omega)=c := (List.getElem?_eq_some_iff.mp (by
    simpa only [List.getLast?_eq_getElem?] using last)).2
  have le : xs[l]≤c := by
    rcases eq_or_lt_of_le (show l≤xs.length-1 by omega) with eq | lt
    · have he : xs[l]? = xs[xs.length-1]? := congrArg (fun i => xs[i]?) eq
      rw [List.getElem?_eq_getElem fit,List.getElem?_eq_getElem (by omega)] at he
      exact (Option.some.inj he).le.trans_eq endpoint
    · rw [←endpoint]
      exact (List.pairwise_iff_getElem.mp inc l (xs.length-1) fit (by omega) lt).le
  change Map Fact e c (l != 1) at f
  have pin : (f.fn ⟨a,ae⟩).val=xs[l] :=
    pins.row 0 ⟨a,ae⟩ _ zero (by simp only [Nat.zero_add,List.getElem?_eq_getElem fit])
  have move : a<(f.fn ⟨a,ae⟩).val := by
    rw [pin,←xa]
    exact List.pairwise_iff_getElem.mp inc 0 l (by omega) fit pos
  have b := critical_two_gaps f da ae move pins.fixed
  rw [pin] at b
  have ec := le_antisymm upper (b.trans le)
  have ec' : xs[l]=c := le_antisymm le (upper.trans b)
  have len : xs.length=l+1 := by
    by_contra h
    have hh := List.pairwise_iff_getElem.mp inc l (xs.length-1) fit (by omega) (by omega)
    rw [ec',endpoint] at hh
    exact (lt_irrefl _) hh
  have sl := critical_source_has_gap f ae move pins.fixed d da
  have ae' : a=d+ω^(ω:Ordinal) := by
    apply le_antisymm ?_ sl
    by_contra! n
    have kk := critical_source_has_gap f ae move pins.fixed _ n
    have lt : a<d+ω^(ω:Ordinal)+ω^(ω:Ordinal) := by rw [← ec,← ec',← pin]; exact move
    exact (not_lt_of_ge kk) lt
  exact ⟨ae',ec,len,by omega⟩


/-- Each finite Cantor word in the boundary indices becomes a finite
chain of next-boundary instructions of this form. -/
inductive Reachable (c : Ordinal.{0}) : Ordinal.{0} → Prop
  | zero : Reachable c 0
  | next {x y : Ordinal.{0}} (k : ℕ) : Reachable c x → x<y → y<c →
      RoofIndexLevel k y →
      (∀ z, x<z → z<y → ¬ RoofIndexLevel k z) → Reachable c y

theorem reachable_fixed {e c z : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c) (hz : Reachable c z) :
    ∃ ze : z≤e, (f.fn ⟨z,ze⟩).val=z := by
  induction hz with
  | zero => exact ⟨zero_le,zero_fixed f⟩
  | next k _ xy yc mark least ih =>
    obtain ⟨xe,fix⟩ := ih
    obtain ⟨le,fixed⟩ := next_level_fixed f cap xe fix xy yc mark least
    exact ⟨le.le,fixed⟩

/-- Once an initial sequence of boundaries is reachable by finite
instructions, every point before its last reachable boundary is
protected from being the head of a new moving window. -/
theorem head_after_protected {e c a d : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c)
    (ae : a≤e) (move : a<(f.fn ⟨a,ae⟩).val)
    (fix : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (cover : ∀ z≤d, Reachable c z ∨ ∃ lo hi,
      lo<z ∧ z<hi ∧ hi≤lo+ω^(ω:Ordinal)+ω^(ω:Ordinal) ∧ Reachable c hi) :
    d<a := by
  by_contra! h
  rcases cover a h with ha|⟨lo,hi,la,ah,bound,hh⟩
  · obtain ⟨ae',eq⟩ := reachable_fixed f cap ha
    exact (lt_irrefl a) (by simpa only [eq] using move)
  · obtain ⟨he,hfix⟩ := reachable_fixed f cap hh
    have lt : (f.fn ⟨a,ae⟩).val<hi := by
      letI E := structureOf (view Fact e high)
      letI C := structureOf (view Fact c high)
      let x : Point e := ⟨a,ae⟩
      let y : Point e := ⟨hi,he⟩
      have order := (f.map_rel (Symbol.lt : language.Relations 2) ![x,y]).mpr ah
      change (f.fn x).val<(f.fn y).val at order
      simpa only [x,y,hfix] using order
    exact (not_lt_of_ge (bound.trans (critical_two_gaps f la ae move fix))) lt


def greatestBoundary : Unary :=
  boundary ⊓
    ((BoundedFormula.rel Symbol.lt ![.var (.inr 0),.var (.inr 1)] :
      language.BoundedFormula Empty 2).imp (boundary.relabel (n:=1) Sum.inl).not).all

theorem greatest_realize {c : Ordinal.{0}} (R : List (Point c) → ℕ → Prop) (x : Point c) :
    letI := structureOf R
    Holds greatestBoundary Empty.elim x ↔
    Holds boundary Empty.elim x ∧ ∀ q : Point c, x.val<q.val → ¬ Holds boundary Empty.elim q := by
  letI := structureOf R
  unfold greatestBoundary Holds
  rw [BoundedFormula.realize_inf]
  apply and_congr Iff.rfl
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro q
  rw [BoundedFormula.realize_imp,BoundedFormula.realize_not]
  let S : Fin 2 → Point c := Fin.snoc (fun _ : Fin 1 => x) q
  have e : S ∘ Fin.natAdd 1 = (fun _ : Fin 1 => q) := by
    funext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  have em : (Sum.elim Empty.elim (S ∘ Fin.castAdd 1) ∘ Sum.inl : Empty → Point c) =
      Empty.elim := funext (fun w => nomatch w)
  change (_ → ¬ (boundary.relabel (n:=1) Sum.inl).Realize Empty.elim S) ↔ _
  rw [BoundedFormula.realize_relabel,e,em]
  rfl

/-- A terminal map (moving just its cap) fixes the greatest closed
boundary whenever it lies strictly below the target cap. This
does not require the boundary's ordinal index to be finitely
nameable in the absolute boundary order. -/
theorem last_boundary_fixed {e c d : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c)
    (fix : ∀ x : Point e, x.val<e → (f.fn x).val=x.val)
    (dc : d<c) (hd : ClosedRoof d)
    (greatest : ∀ q : Ordinal.{0}, d<q → q≤c →
      ¬ ((q<c ∧ Roof q) ∨ LimitRoof q)) : d<e := by
  let D : Point c := ⟨d,dc.le⟩
  let V : Point e := ⟨e,(show e≤e from le_rfl)⟩
  have hz : ∀ q : Point c,
      @Holds language Empty (Point c) (structureOf (view Fact c high))
        greatestBoundary Empty.elim q → q.val=d := by
    intro q hq
    obtain ⟨pre,up⟩ := (greatest_realize (view Fact c high) q).mp hq
    apply le_antisymm
    · by_contra! lt
      exact greatest q.val lt q.prop ((boundary_view high q.prop).mp pre)
    · by_contra! lt
      exact up D lt ((boundary_view high dc.le).mpr (by simpa [dc,ClosedRoof] using hd))
  by_cases h : d=0
  · rw [h]
    by_contra! ee
    have e0 : e=0 := le_antisymm ee zero_le
    have fe : (f.fn V).val=0 := by
      have ve : V=(⟨0,(show 0≤e from zero_le)⟩ : Point e) := Subtype.ext e0
      rw [ve,zero_fixed f]
    exact (ne_of_gt (h ▸ dc)) (cap.symm.trans fe)
  · let X : Point e := ⟨0,(show 0≤e from zero_le)⟩
    have hD : @Holds language Empty (Point c) (structureOf (view Fact c high))
        greatestBoundary Empty.elim D := by
      apply (greatest_realize (view Fact c high) D).mpr
      refine ⟨(boundary_view high dc.le).mpr (by simpa [dc,ClosedRoof] using hd),?_⟩
      exact fun q l hq => greatest q.val l q.prop ((boundary_view high q.prop).mp hq)
    obtain ⟨q,_,qe,hq⟩ := (reflect_between f greatestBoundary X V).mp
      ⟨D,by simpa only [X,zero_fixed] using (lt_of_le_of_ne zero_le (Ne.symm h)),
        by simpa only [V,cap] using dc,hD⟩
    have d' := hz (f.fn q) ((map_test f _ _).mpr hq)
    rw [fix q qe] at d'
    exact d' ▸ qe


/-- Any truly nonterminal row forces cofinally many distinct
singleton-source heads at its critical source, already below
its own roof. A region with only one head per earlier roof
cannot produce the first nonterminal row. -/
theorem nonterminal_head_cofinal {a c : Ordinal.{0}} {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (head : xs.head?=some a) (last : xs.getLast?=some c)
    (wide : l+1<xs.length) :
    0<a ∧ a<c ∧ ∀ q<a, ∃ x y, q<x ∧ x<y ∧ y<a ∧ Fact [x,y,a] 2 := by
  obtain ⟨b,hb,ap,ab,bc,_,_⟩ := nonterminal_first_slots fact head last wide
  obtain ⟨⟨inc,_,fit⟩,_,a',e,head',source,_,f,pins⟩ := (fact_iff_candidate last).mp fact
  have aa : a'=a := Option.some.inj (head'.symm.trans head)
  subst a'
  let k := xs.length-1-l
  have kfit : k<xs.length := by dsimp [k]; omega
  have kpos : 0<k := by dsimp [k]; omega
  have xk : xs[k]=e := (List.getElem?_eq_some_iff.mp source).2
  have zero : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
  have xa : xs[0]=a := (List.getElem?_eq_some_iff.mp zero).2
  have ae : a<e := by
    rw [←xa,←xk]
    exact List.pairwise_iff_getElem.mp inc 0 k (by omega) kfit kpos
  change Map Fact e c (l != 1) at f
  have pin : (f.fn ⟨a,ae.le⟩).val=b :=
    pins.row 0 ⟨a,ae.le⟩ b zero (by simpa only [Nat.zero_add] using hb)
  exact ⟨ap,ab.trans bc,
    earlier_singletons_of_interior_image f ae.le ae (pin.symm ▸ ab) (pin.symm ▸ bc) pins.fixed⟩

theorem not_nonterminal_of_unique_earlier_heads {c : Ordinal.{0}} {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (last : xs.getLast?=some c)
    (unique : ∀ {a x y u v : Ordinal.{0}}, a<c →
      Fact [x,y,a] 2 → Fact [u,v,a] 2 → x=u) :
    xs.length=l+1 := by
  have fit := (fact_shape fact).1.2.2
  by_contra h
  have wide : l+1<xs.length := by omega
  obtain ⟨a,ha⟩ : ∃ a, xs.head?=some a := by
    cases xs with
    | nil => simp at wide
    | cons a as => exact ⟨a,rfl⟩
  obtain ⟨ap,ac,cof⟩ := nonterminal_head_cofinal fact ha last wide
  obtain ⟨x,y,_,xy,ya,hf⟩ := cof 0 ap
  obtain ⟨u,v,xu,_,_,hg⟩ := cof x (xy.trans ya)
  exact (ne_of_lt xu) (unique ac hf hg)


/-- Terminal roofs distinguishable from ordinary wave roofs: the
roof is itself a left accumulation point of earlier visible roofs. -/
def macroRoof : Unary := roof ⊓ cofinalBelow Symbol.lt roof
def MacroRoof (z : Ordinal.{0}) : Prop := Roof z ∧ LimitRoof z
def LimitMacro (z : Ordinal.{0}) : Prop :=
  ∀ q<z, ∃ y, q<y ∧ y<z ∧ MacroRoof y

private theorem cofinal_semantics {c z : Ordinal.{0}} {high : Bool} (zc : z≤c)
    (p : Unary) (P : Ordinal.{0} → Prop)
    (loc : ∀ {y : Ordinal.{0}}, ∀ yz : y<z,
      @Holds language Empty (Point c) (structureOf (view Fact c high))
        p Empty.elim ⟨y,yz.le.trans zc⟩ ↔ P y) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (cofinalBelow Symbol.lt p) Empty.elim ⟨z,zc⟩ ↔ ∀ q<z, ∃ y, q<y ∧ y<z ∧ P y := by
  letI := structureOf (view Fact c high)
  rw [holds_cofinalBelow]
  constructor
  · intro h q qz
    obtain ⟨y,qy,yz,hy⟩ := h ⟨q,qz.le.trans zc⟩ qz
    exact ⟨y.val,qy,yz,(loc yz).mp hy⟩
  · intro h q qz
    obtain ⟨y,qy,yz,hy⟩ := h q.val qz
    exact ⟨⟨y,yz.le.trans zc⟩,qy,yz,(loc yz).mpr hy⟩

theorem macroRoof_view {c z : Ordinal.{0}} (high : Bool) (zc : z≤c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      macroRoof Empty.elim ⟨z,zc⟩ ↔ z<c ∧ MacroRoof z := by
  letI := structureOf (view Fact c high)
  unfold macroRoof Holds
  rw [BoundedFormula.realize_inf]
  change (Holds roof Empty.elim (⟨z,zc⟩ : Point c) ∧
    Holds (cofinalBelow Symbol.lt roof) Empty.elim (⟨z,zc⟩ : Point c)) ↔ _
  rw [roof_view high zc,cofinal_semantics zc roof Roof (fun yz => by
    simp [roof_view high,yz.trans_le zc]),MacroRoof,LimitRoof,and_assoc]

def macroBoundary : Unary := macroRoof ⊔ cofinalBelow Symbol.lt macroRoof

theorem macroBoundary_view {c z : Ordinal.{0}} (high : Bool) (zc : z≤c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      macroBoundary Empty.elim ⟨z,zc⟩ ↔ (z<c ∧ MacroRoof z) ∨ LimitMacro z := by
  letI := structureOf (view Fact c high)
  unfold macroBoundary Holds
  rw [BoundedFormula.realize_sup]
  change (Holds macroRoof Empty.elim (⟨z,zc⟩ : Point c) ∨
    Holds (cofinalBelow Symbol.lt macroRoof) Empty.elim (⟨z,zc⟩ : Point c)) ↔ _
  rw [macroRoof_view high zc,cofinal_semantics zc macroRoof MacroRoof (fun yz => by
    simp [macroRoof_view high,yz.trans_le zc]),LimitMacro]

def macroLevel : ℕ → Unary
  | 0 => macroBoundary
  | k+1 => macroLevel k ⊓ relativeCofinal macroBoundary (macroLevel k)

def MacroClosed (z : Ordinal.{0}) : Prop := MacroRoof z ∨ LimitMacro z

def MacroIndexLevel : ℕ → Ordinal.{0} → Prop
  | 0, z => MacroClosed z
  | k+1, z => MacroIndexLevel k z ∧
    ∀ q<z, MacroClosed q → ∃ y, q<y ∧ y<z ∧ MacroIndexLevel k y

theorem macroLevel_local {c z : Ordinal.{0}} (high : Bool) (zc : z<c) (k : ℕ) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (macroLevel k) Empty.elim ⟨z,zc.le⟩ ↔ MacroIndexLevel k z := by
  letI := structureOf (view Fact c high)
  induction k generalizing z with
  | zero =>
    simp only [macroLevel,MacroIndexLevel,MacroClosed,macroBoundary_view high,zc,true_and]
  | succ k ih =>
    change Holds (macroLevel k ⊓ relativeCofinal macroBoundary (macroLevel k))
      Empty.elim (⟨z,zc.le⟩ : Point c) ↔ _
    unfold Holds
    rw [BoundedFormula.realize_inf]
    change (Holds (macroLevel k) Empty.elim (⟨z,zc.le⟩ : Point c) ∧
      Holds (relativeCofinal macroBoundary (macroLevel k)) Empty.elim
        (⟨z,zc.le⟩ : Point c)) ↔ _
    rw [MacroIndexLevel]
    apply and_congr (ih zc)
    rw [relative_realize (view Fact c high)]
    constructor
    · intro h q qz hq
      have qc := qz.trans zc
      obtain ⟨y,qy,yz,hy⟩ := h ⟨q,qc.le⟩ qz
        ((macroBoundary_view high qc.le).mpr (by simpa [qc,MacroClosed] using hq))
      exact ⟨y.val,qy,yz,(ih (yz.trans zc)).mp hy⟩
    · intro h q qz hq
      have qc : q.val<c := qz.trans zc
      obtain ⟨y,qy,yz,hy⟩ := h q.val qz
        (by simpa [qc,MacroClosed] using (macroBoundary_view high q.prop).mp hq)
      exact ⟨⟨y,yz.le.trans zc.le⟩,qy,yz,(ih (yz.trans zc)).mpr hy⟩

inductive MacroReachable (c : Ordinal.{0}) : Ordinal.{0} → Prop
  | zero : MacroReachable c 0
  | next {x y : Ordinal.{0}} (k : ℕ) : MacroReachable c x → x<y → y<c →
      MacroIndexLevel k y → (∀ z, x<z → z<y → ¬ MacroIndexLevel k z) → MacroReachable c y

theorem macro_reachable_fixed {e c z : Ordinal.{0}} {high : Bool} (f : Map Fact e c high)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c) (hz : MacroReachable c z) :
    ∃ ze : z≤e, (f.fn ⟨z,ze⟩).val=z := by
  induction hz with
  | zero => exact ⟨zero_le,zero_fixed f⟩
  | next k _ xy yc mark least ih =>
    obtain ⟨xe,fix⟩ := ih
    obtain ⟨le,fixed⟩ := next_local_fixed f cap xe fix (macroLevel k) (MacroIndexLevel k)
      (fun h => macroLevel_local high h k) xy yc mark least
    exact ⟨le.le,fixed⟩


/-- A unique-head cut protects more than its own initial segment:
the critical source must be strictly above the cut, and the two
strong gaps add another two θ intervals before the roof. -/
theorem nonterminal_beyond_unique_cut {D c : Ordinal.{0}} {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (last : xs.getLast?=some c) (wide : l+1<xs.length)
    (unique : ∀ {a x y u v : Ordinal.{0}}, a≤D →
      Fact [x,y,a] 2 → Fact [u,v,a] 2 → x=u) :
    D + ω^((ω:Ordinal)+ω) + ω^((ω:Ordinal)+ω) < c := by
  obtain ⟨a,ha⟩ : ∃ a, xs.head?=some a := by
    cases xs with
    | nil => simp at wide
    | cons a as => exact ⟨a,rfl⟩
  obtain ⟨ap,_,cof⟩ := nonterminal_head_cofinal fact ha last wide
  have da : D<a := by
    by_contra! aD
    obtain ⟨x,y,_,xy,ya,hf⟩ := cof 0 ap
    obtain ⟨u,v,xu,_,_,hg⟩ := cof x (xy.trans ya)
    exact (ne_of_lt xu) (unique aD hf hg)
  obtain ⟨b,_,_,ab,bc,ga,gb⟩ := nonterminal_first_slots fact ha last wide
  exact ((add_le_add_left (ga D da) _).trans (gb a ab)).trans_lt bc

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.roof_view
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.boundary_view
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.fixed_of_unique_test

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.boundaryLevel_local

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.next_level_fixed

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.terminal_after_boundary

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.reachable_fixed
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.head_after_protected

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.last_boundary_fixed

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.boundaryLevel_at_limit

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.nonterminal_head_cofinal
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.not_nonterminal_of_unique_earlier_heads

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.macroRoof_view
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.macroBoundary_view
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.macroLevel_local
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.macro_reachable_fixed

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.WaveBoundary.nonterminal_beyond_unique_cut

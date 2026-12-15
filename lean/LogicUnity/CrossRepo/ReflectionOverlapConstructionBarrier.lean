import LogicUnity.CrossRepo.ReflectionFirstMovingShape
import LogicUnity.CrossRepo.ReflectionDiagramVirtualHullExists

/-! G35: clipping and exact condensation have precise limits. A
successor-cap disjoint seed is not an overlapping chart. Condensation
can reduce the size of an existing virtual overlap, but does not supply it. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OverlapConstructionBarrier

open Ordinal Order
open CountableNativeCuts (Ω)
abbrev O := Ordinal.{0}

theorem no_odd_at_first_moving_roof {c a : O} {xs : List O} {l : ℕ}
    (prior : ∀ z<c, ¬CountableNativeMotion.MovingRoof z)
    (f : Fact xs l) (head : xs.head?=some a) (last : xs.getLast?=some c)
    (l2 : 2≤l) (odd : xs.length=2*l+1) : False := by
  have wide : l+1<xs.length := by omega
  have len := (FirstMovingShape.first_shape prior f head last wide).2.1
  omega

theorem overlap_cap_limit {a e c : O} {high : Bool} (ae : a<e)
    (f : Map Fact e c high)
    (fixed : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val=e) : IsSuccLimit e := by
  have move : a<(f.fn ⟨a,ae.le⟩).val := hit.symm ▸ ae
  rw [← hit]
  exact (CriticalClip.critical_limit ae f fixed move).2

theorem overlap_cap_not_successor {a e c p : O} {high : Bool} (ae : a<e)
    (f : Map Fact e c high)
    (fixed : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val=e) (capSucc : e=p+1) : False := by
  have hh := overlap_cap_limit ae f fixed hit
  rw [capSucc] at hh
  have no := hh.isSuccPrelimit.succ_lt (lt_add_one p)
  exact (lt_irrefl (p+1)) (by simpa only [succ_eq_add_one] using no)

/-- In any suitable row, the shared-role pin is necessarily a limit,
not merely distinct from the first moving source. -/
theorem odd_middle_limit {xs : List O} {l : ℕ} (fact : Fact xs l)
    (sz : xs.length=2*l+1) (l2 : 2≤l) :
    ∃ e, xs[l]? = some e ∧ IsSuccLimit e := by
  obtain ⟨c,last⟩ : ∃ c, xs.getLast? = some c := by
    cases eq : xs.getLast? with
    | some c => exact ⟨c,rfl⟩
    | none => simp [List.getLast?_eq_none_iff.mp eq] at sz
  obtain ⟨⟨sorted,pos,fit⟩,_,a,e,first,cut,ec,f,pins⟩ :=
    (fact_iff_candidate last).1 fact
  have il : xs.length-1-l=l := by omega
  rw [il] at cut
  have af : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have i0 : 0 < xs.length := (List.getElem?_eq_some_iff.mp af).1
  have a0 : xs[0] = a := (List.getElem?_eq_some_iff.mp af).2
  have el : xs[l] = e := (List.getElem?_eq_some_iff.mp cut).2
  have ae : a < e := by
    rw [←a0,←el]
    exact List.pairwise_iff_getElem.mp sorted 0 l i0 fit pos
  have hit := pins.row 0 ⟨a,ae.le⟩ e af (by simpa using cut)
  exact ⟨e,cut,overlap_cap_limit ae f pins.fixed hit⟩

/-- No moved image of the separated source can be a retained
source pin. The result holds for arbitrary pin deletions and any
common injective relabeling, not just prefixes or order isomorphisms. -/
theorem separated_incidence {α : Type*} {a e c : O} {high : Bool} (ae : a≤e)
    (f : Map Fact e c high)
    (fixed : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (gap : e<(f.fn ⟨a,ae⟩).val) (relabel : O → α) (inj : Function.Injective relabel)
    (x y : Point e) (moves : (f.fn x).val≠x.val) :
    relabel (f.fn x).val ≠ relabel y.val := by
  have ax : a≤x.val := le_of_not_gt (fun lt => moves (fixed x lt))
  have below : (f.fn ⟨a,ae⟩).val ≤ (f.fn x).val := by
    rcases lt_or_eq_of_le ax with lt|eq
    · exact ((Clipping.map_lt f _ _).mpr lt).le
    · exact le_of_eq (congrArg (fun z : Point e => (f.fn z).val) (Subtype.ext eq))
  exact fun eq => (not_lt_of_ge y.prop) ((gap.trans_le below).trans_eq (inj eq))

/-- Separate source and target collapses do not bypass separation
when the retained source is included in the target carrier. Its whole
order type embeds below the new image, not just its marked cap.
Countability is not required. -/
theorem nested_collapses_gap {S T : Set O} {α β : O} (includeS : S ⊆ T)
    (src : S ≃o Set.Iio α) (dst : T ≃o Set.Iio β)
    (b : T) (prior : ∀ x : S, x.val<b.val) (x : S) :
    (src x).val < (dst b).val := by
  let f (i : Set.Iio α) : Set.Iio (dst b).val :=
    ⟨(dst ⟨(src.symm i).val,includeS (src.symm i).prop⟩).val,
      dst.strictMono (prior (src.symm i))⟩
  have strict : StrictMono f := by
    intro i j lt
    exact dst.strictMono (src.symm.strictMono lt)
  have le : typeLT (Set.Iio α) ≤ typeLT (Set.Iio (dst b).val) :=
    type_le_iff'.2 ⟨⟨⟨f,strict.injective⟩,strict.lt_iff_lt⟩⟩
  rw [type_lt_Iio,type_lt_Iio,Ordinal.lift_le] at le
  exact (src x).prop.trans_le le

/-- In an exact closed subdiagram even a reselected map cannot
produce a new suitable-row fact absent on its ambient pins. -/
theorem closed_hull_fact_iff {X : Type*} [LinearOrder X] [WellFoundedLT X]
    {A : Set X} [Countable A] (H : DiagramVirtual.Closed (DiagramVirtual.Fact (Ω:=X)) A)
    (xs : List A) (l : ℕ) : Fact xs l ↔ DiagramVirtual.Fact (xs.map Subtype.val) l := by
  change Fact xs l ↔ DiagramVirtual.induced DiagramVirtual.Fact A xs l
  rw [DiagramVirtual.induced_ordinary H]

private theorem lift_list {A : Set O} (xs : List O) (h : ∀ x∈xs, x∈A) :
    ∃ ys : List A, ys.map Subtype.val=xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,eq⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨⟨x,h x (by simp)⟩::ys,by simp [eq]⟩

/-- Exact countable condensation is lossless for existence of each
literal finite row shape. In particular this applies to 2l+1, l≥2.
The ambient predicate is virtual, not an assertion of an ordinary map
at an arbitrary uncountable roof. -/
theorem countable_native_iff_virtual (n l : ℕ) (hn : 0<n) :
    (∃ xs : List O, xs.length=n ∧ DiagramVirtual.Fact xs l) ↔
    (∃ xs : List O, xs.length=n ∧ Fact xs l ∧ ∃ c<Ω, xs.getLast?=some c) := by
  constructor
  · rintro ⟨xs,len,fact⟩
    classical
    let B : Set O := {x | x∈xs}
    have small : B.Countable := by simpa [B] using xs.toFinset.finite_toSet.countable
    obtain ⟨A,inc,count,eq⟩ := DiagramVirtual.exists_countable_exact small
    letI : Countable A := count
    obtain ⟨ys,ysEq⟩ := lift_list xs (fun x hx => inc hx)
    have native : DiagramVirtual.induced DiagramVirtual.Fact A ys l := by
      simpa only [DiagramVirtual.induced,ysEq] using fact
    rw [eq] at native
    have ly : ys.length=n := by simpa [len] using congrArg List.length ysEq
    obtain ⟨zs,zlen,native,roof⟩ :=
      CountableNativeMotion.native_of_countable_row native (by intro e; simp [e] at ly; omega)
    exact ⟨zs,zlen.trans ly,native,roof⟩
  · rintro ⟨xs,len,fact,c,small,last⟩
    exact ⟨xs,len,(CountableNativeMotion.local_native_iff small last l).mpr fact⟩

#print axioms no_odd_at_first_moving_roof
#print axioms odd_middle_limit
#print axioms overlap_cap_not_successor
#print axioms separated_incidence
#print axioms nested_collapses_gap
#print axioms closed_hull_fact_iff
#print axioms countable_native_iff_virtual

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.OverlapConstructionBarrier

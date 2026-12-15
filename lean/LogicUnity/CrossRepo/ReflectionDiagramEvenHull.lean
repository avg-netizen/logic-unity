import LogicUnity.CrossRepo.ReflectionDiagramVirtualHullExists
import LogicUnity.CrossRepo.ReflectionDiagramVirtualIso
import LogicUnity.CrossRepo.ReflectionDiagramEvenRibbon

/-! The hull bridge for the balanced even construction: two nested
closed countable suborders give elementary inclusions of old views,
and moving the source by an actual order isomorphism changes no rows. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

open FirstOrder FirstOrder.Language DiagramRecursion Order Cardinal Ordinal Set

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem ordinary_initial {A : Set Ω} [Countable Ω] [Countable A]
    (down : ∀ x ∈ A, ∀ y < x, y ∈ A) :
    induced (DiagramRecursion.Fact (Ω := Ω)) A = DiagramRecursion.Fact := by
  rw [← (fact_eq (Ω := Ω))]
  exact induced_ordinary (closed_downward _ down)

theorem ordinary_iso {Ξ : Type u} [LinearOrder Ξ] [WellFoundedLT Ξ]
    [Countable Ω] [Countable Ξ] (f : Ω ≃o Ξ) :
    pullback f DiagramRecursion.Fact = DiagramRecursion.Fact := by
  rw [← (fact_eq (Ω := Ω)), ← (fact_eq (Ω := Ξ))]
  exact fact_iso f

private def capIncl {A B : Set Ω} {d : A} (inj : A ⊆ B) (x : Point d) :
    Point (⟨d.val,inj d.prop⟩ : B) := ⟨⟨x.val.val,inj x.val.prop⟩,x.prop⟩

/-- Elementary inclusions between two closed hulls with the same named
cap, as ordinary diagram views when the hulls are countable. -/
noncomputable def nestedView {A B : Set Ω} [Countable A] [Countable B]
    (ha : Closed (DiagramVirtual.Fact (Ω := Ω)) A) (hb : Closed (DiagramVirtual.Fact (Ω := Ω)) B)
    (inc : A ⊆ B) (d : A) (mode : Bool) :
    @ElementaryEmbedding DiagramLanguage.language (Point d) (Point (⟨d.val,inc d.prop⟩ : B))
      (DiagramLanguage.structureOf (view DiagramRecursion.Fact d mode))
      (DiagramLanguage.structureOf (view DiagramRecursion.Fact (⟨d.val,inc d.prop⟩ : B) mode)) := by
  let R := DiagramVirtual.Fact (Ω := Ω)
  let z : B := ⟨d.val,inc d.prop⟩
  have eA : induced R A = DiagramRecursion.Fact := induced_ordinary ha
  have eB : induced R B = DiagramRecursion.Fact := induced_ordinary hb
  let i := viewElementary ha.1 d mode
  let j := viewElementary hb.1 z mode
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact d mode)
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact z mode)
  refine ⟨capIncl inc,?_⟩
  intro n φ x
  change @Formula.Realize _ (Point z) (DiagramLanguage.structureOf (view DiagramRecursion.Fact z mode)) _
      φ (capIncl inc ∘ x) ↔
    @Formula.Realize _ (Point d) (DiagramLanguage.structureOf (view DiagramRecursion.Fact d mode)) _ φ x
  rw [← eA,← eB]
  letI := DiagramLanguage.structureOf (view (induced R A) d mode)
  letI := DiagramLanguage.structureOf (view (induced R B) z mode)
  letI := DiagramLanguage.structureOf (view R d.val mode)
  exact (j.map_formula φ (capIncl inc ∘ x)).symm.trans (i.map_formula φ x)

/-- Renaming an initial cap of one countable carrier as a cap of another
preserves the low/high relational view and its maximum point. -/
noncomputable def isoView {Ξ : Type u} [LinearOrder Ξ] [WellFoundedLT Ξ]
    [Countable Ω] [Countable Ξ] {e : Ω} {d : Ξ} (f : Point e ≃o Point d) (mode : Bool) :
    @ElementaryEmbedding DiagramLanguage.language (Point e) (Point d)
      (DiagramLanguage.structureOf (view DiagramRecursion.Fact e mode))
      (DiagramLanguage.structureOf (view DiagramRecursion.Fact d mode)) := by
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact e mode)
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact d mode)
  have cap : f ⟨e,le_rfl⟩ = ⟨d,le_rfl⟩ := by
    apply Subtype.ext
    apply le_antisymm (f ⟨e,le_rfl⟩).prop
    have le : f.symm ⟨d,le_rfl⟩ ≤ ⟨e,le_rfl⟩ := (f.symm ⟨d,le_rfl⟩).prop
    have h : (⟨d,le_rfl⟩ : Point d) ≤ f ⟨e,le_rfl⟩ := by
      simpa only [f.apply_symm_apply] using f.monotone le
    exact h
  have rows (xs : List (Point e)) (l : ℕ) :
      view DiagramRecursion.Fact d mode (xs.map f) l ↔ view DiagramRecursion.Fact e mode xs l := by
    have eA : induced (DiagramRecursion.Fact (Ω := Ω)) (Iic e) = DiagramRecursion.Fact :=
      ordinary_initial (fun _ hx _ h => h.le.trans hx)
    have eB : induced (DiagramRecursion.Fact (Ω := Ξ)) (Iic d) = DiagramRecursion.Fact :=
      ordinary_initial (fun _ hx _ h => h.le.trans hx)
    have eqFacts : pullback f DiagramRecursion.Fact = DiagramRecursion.Fact := ordinary_iso f
    unfold view
    change induced DiagramRecursion.Fact (Iic d) (xs.map f) l ∧ _ ↔
      induced DiagramRecursion.Fact (Iic e) xs l ∧ _
    rw [eA,eB]
    change pullback f DiagramRecursion.Fact xs l ∧ _ ↔ _
    rw [eqFacts]
    simp only [List.forall_mem_map]
    have eq (x : Point e) : (f x).val < d ↔ x.val < e := by
      have h : f x < (⟨d,le_rfl⟩ : Point d) ↔ x < (⟨e,le_rfl⟩ : Point e) := by
        rw [← cap,f.lt_iff_lt]
      exact h
    simp only [eq]
  let E : Point e ≃[DiagramLanguage.language] Point d := {
    toEquiv := f.toEquiv
    map_fun' := fun g _ => Empty.elim g
    map_rel' := by
      intro n rel x
      cases rel with
      | lt => exact f.lt_iff_lt
      | row n l =>
        change view DiagramRecursion.Fact d mode (List.ofFn (f ∘ x)) l ↔ _
        rw [← List.map_ofFn]
        exact rows _ _ }
  exact E.toElementaryEmbedding

private noncomputable def b : Ordinal.{0} := (Order.succ (ℵ₀ : Cardinal.{0})).ord

private theorem add_nat_lt_b {x : Ordinal.{0}} (h : x < b) (n : ℕ) : x+n < b := by
  apply Cardinal.lt_ord.mpr
  rw [Ordinal.card_add]
  apply add_lt_of_lt (le_of_lt (Order.lt_succ ℵ₀)) (Cardinal.lt_ord.mp h)
  rw [(Ordinal.card_eq_nat).mpr (rfl : (n : Ordinal) = n)]
  exact natCast_lt_aleph0.trans (Order.lt_succ ℵ₀)

/-- Two countable closed hulls with the same finite named tail. The first
gap of the smaller hull and the whole translated left block lie in the
larger hull, still strictly below the original right block. -/
theorem exists_anchored_hulls (p : Ordinal.{0}) (pb : p<b) (n : ℕ) :
    ∃ (u : Ordinal.{0}) (A B : Set Ordinal.{0}), Countable A ∧ Countable B ∧ A ⊆ B ∧ Set.Iic p ⊆ A ∧
      Closed DiagramVirtual.Fact A ∧ Closed DiagramVirtual.Fact B ∧ p<u ∧ u < b ∧
      (∀ x < b, x ∈ A ↔ x < u) ∧ (∀ i : Fin (n+1), b+i.val ∈ A ∧ u+i.val ∈ B) ∧
      (∀ k : ℕ, (k : Ordinal) ∈ A ∧ (k : Ordinal) < u ∧ b+k ∈ A) := by
  classical
  let k : Cardinal.{0} := Order.succ ℵ₀
  let C := Cardinal.lift.{1} k
  have reg : C.IsRegular := (Cardinal.isRegular_succ (le_rfl : (ℵ₀ : Cardinal.{0}) ≤ ℵ₀)).lift
  have unc : ℵ₀ < C := by
    have h : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} k :=
      Cardinal.lift_lt.mpr (Order.lt_succ _)
    rwa [Cardinal.lift_aleph0] at h
  have below (x : Ordinal.{0}) (xb : x < b) : #(Iio x) < C := by
    rw [Cardinal.mk_Iio_ordinal,show C = Cardinal.lift.{1} k from rfl,Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp xb
  have size_b : #(Iio b) = C := by
    rw [Cardinal.mk_Iio_ordinal]
    change Cardinal.lift.{1} k.ord.card = Cardinal.lift.{1} k
    rw [Cardinal.card_ord]
  have countable {D : Set Ordinal.{0}} (h : #D < C) : Countable D := by
    apply mk_le_aleph0_iff.mp
    apply Order.lt_succ_iff.mp
    unfold C k at h
    rwa [Cardinal.lift_succ,Cardinal.lift_aleph0] at h
  let T : Set Ordinal.{0} := (Set.range (fun i : ℕ => b+(i : Ordinal)) ∪ Set.range (fun i : ℕ => (i : Ordinal))) ∪ Set.Iic p
  have cp : (Set.Iic p).Countable := by
    have eq : Set.Iic p=Set.Iio (p+1) := by ext x; exact (lt_add_one_iff (x:=x) (y:=p)).symm
    rw [eq]
    have lt : p+1<b := by simpa using add_nat_lt_b pb 1
    have q := below (p+1) lt
    apply mk_le_aleph0_iff.mp
    change #(Iio (p+1)) < Cardinal.lift.{1} (Order.succ (ℵ₀:Cardinal.{0})) at q
    rw [Cardinal.lift_succ,Cardinal.lift_aleph0] at q
    exact Order.lt_succ_iff.mp q
  have smT : #T < C := (mk_le_aleph0_iff.mpr (((Set.countable_range _).union (Set.countable_range _)).union cp)).trans_lt unc
  obtain ⟨A,incA,smA,ha,down⟩ := exists_closed_hull DiagramVirtual.Fact reg unc below smT
  have misses : (Iio b \ A).Nonempty := by
    by_contra H
    have all : Iio b ⊆ A := by
      intro x hx
      by_contra notA
      exact H ⟨x,hx,notA⟩
    have h := mk_le_mk_of_subset all
    rw [size_b] at h
    exact (not_lt_of_ge h) smA
  let u : Ordinal.{0} := wellFounded_lt.min (Iio b \ A) misses
  have uh : u ∈ Iio b \ A := wellFounded_lt.prop_min misses
  have initial (x : Ordinal.{0}) (xb : x < b) : x ∈ A ↔ x < u := by
    constructor
    · intro ax
      by_contra H
      rcases lt_or_eq_of_le (le_of_not_gt H) with h | e
      · exact uh.2 (down x ax xb u h)
      · exact uh.2 (e ▸ ax)
    · intro xu
      by_contra H
      exact (wellFounded_lt.not_lt_min (Iio b \ A) (show x ∈ Iio b \ A from ⟨xb,H⟩)) xu
  let D : Set Ordinal.{0} := Set.range (fun i : Fin (n+1) => u+(i.val : Ordinal))
  have smD : #D < C := (mk_le_aleph0_iff.mpr (Set.countable_range _)).trans_lt unc
  have sm : #(↥(A ∪ D : Set Ordinal.{0})) < C := (mk_union_le _ _).trans_lt (add_lt_of_lt unc.le smA smD)
  obtain ⟨B,incB,smB,hb,-⟩ := exists_closed_hull DiagramVirtual.Fact reg unc below sm
  have retained : Set.Iic p ⊆ A := fun _ h => incA (Or.inr h)
  have pu : p<u := (initial p pb).mp (retained (Set.mem_Iic.mpr le_rfl))
  refine ⟨u,A,B,countable smA,countable smB,fun _ x => incB (Or.inl x),retained,ha,hb,pu,uh.1,
    initial,fun i => ⟨incA (Or.inl (Or.inl (Set.mem_range_self i.val))),incB (Or.inr (Set.mem_range_self i))⟩,?_⟩
  intro k
  have kb : (k : Ordinal) < b := (Ordinal.natCast_lt_omega0 k).trans
    (Cardinal.omega0_lt_ord.mpr (Order.lt_succ ℵ₀))
  have kA := incA (Or.inl (Or.inr (Set.mem_range_self k)))
  exact ⟨kA,(initial _ kb).mp kA,incA (Or.inl (Or.inl (Set.mem_range_self k)))⟩

theorem exists_even_hulls (n : ℕ) :
    ∃ (u : Ordinal.{0}) (A B : Set Ordinal.{0}), Countable A ∧ Countable B ∧ A ⊆ B ∧
      Closed DiagramVirtual.Fact A ∧ Closed DiagramVirtual.Fact B ∧ u < b ∧
      (∀ x < b, x ∈ A ↔ x < u) ∧ (∀ i : Fin (n+1), b+i.val ∈ A ∧ u+i.val ∈ B) ∧
      (∀ k : ℕ, (k : Ordinal) ∈ A ∧ (k : Ordinal) < u ∧ b+k ∈ A) := by
  have b0 : (0 : Ordinal.{0}) < b := omega0_pos.trans
    (Cardinal.omega0_lt_ord.mpr (Order.lt_succ ℵ₀))
  obtain ⟨u,A,B,cA,cB,inc,_,hA,hB,_,ub,ini,mem,nat⟩ := exists_anchored_hulls 0 b0 n
  exact ⟨u,A,B,cA,cB,inc,hA,hB,ub,ini,mem,nat⟩

private noncomputable def shift (u v z : Ordinal.{0}) : Ordinal.{0} :=
  if z < u then z else v+(z-u)

private theorem shift_low {u v z : Ordinal.{0}} (zu : z < u) : shift u v z = z := if_pos zu

private theorem shift_right (u v η : Ordinal.{0}) : shift u v (u+η) = v+η := by
  rw [shift,if_neg (not_lt_of_ge le_self_add),Ordinal.add_sub_cancel]

private theorem shift_strict {u v : Ordinal.{0}} (uv : u < v) : StrictMono (shift u v) := by
  intro x y xy
  by_cases ylow : y < u
  · rw [shift_low ylow,shift_low (xy.trans ylow)]
    exact xy
  · by_cases xlow : x < u
    · rw [shift_low xlow,shift,if_neg ylow]
      exact (xlow.trans uv).trans_le le_self_add
    · rw [shift,if_neg xlow,shift,if_neg ylow,add_lt_add_iff_left]
      exact Ordinal.lt_sub.mpr (by rwa [Ordinal.add_sub_cancel_of_le (le_of_not_gt xlow)])

private theorem tail_index {v z : Ordinal.{0}} {n : ℕ} (vz : v ≤ z) (cap : z ≤ v+n) :
    ∃ i : Fin (n+1), z = v+i.val := by
  have t : z-v ≤ (n : Ordinal) := Ordinal.sub_le.mpr cap
  obtain ⟨k,hk⟩ := Ordinal.lt_omega0.mp (t.trans_lt (Ordinal.natCast_lt_omega0 n))
  have kn : k ≤ n := by rw [hk] at t; exact_mod_cast t
  exact ⟨⟨k,Nat.lt_succ_of_le kn⟩,by rw [← hk,Ordinal.add_sub_cancel_of_le vz]⟩

private noncomputable def leftChart {A B : Set Ordinal.{0}} {u : Ordinal.{0}} {n : ℕ}
    (mem : ∀ i : Fin (n+1), b+i.val ∈ A ∧ u+i.val ∈ B)
    (i : Fin (n+1)) : B := ⟨u+i.val,(mem i).2⟩

private noncomputable def rightChart {A B : Set Ordinal.{0}} {u : Ordinal.{0}} {n : ℕ}
    (mem : ∀ i : Fin (n+1), b+i.val ∈ A ∧ u+i.val ∈ B)
    (i : Fin (n+1)) : A := ⟨b+i.val,(mem i).1⟩

private theorem tail_mono (u : Ordinal.{0}) (n : ℕ) :
    StrictMono (fun i : Fin (n+1) => u+(i.val : Ordinal)) := by
  intro i j ij
  apply (add_lt_add_iff_left u).2
  exact_mod_cast ij

private noncomputable def shiftPoint {u : Ordinal.{0}} {A B : Set Ordinal.{0}} {n : ℕ}
    (ub : u < b) (initial : ∀ x < b, x ∈ A ↔ x < u)
    (mem : ∀ i : Fin (n+1), b+i.val ∈ A ∧ u+i.val ∈ B)
    (x : Point (leftChart mem (Fin.last n))) : Point (rightChart mem (Fin.last n)) := by
  let z := x.val.val
  have cap : z ≤ u+n := x.prop
  refine ⟨⟨shift u b z,?_⟩,?_⟩
  · by_cases low : z < u
    · rw [shift_low low]
      exact (initial z (low.trans ub)).2 low
    · obtain ⟨i,hi⟩ := tail_index (le_of_not_gt low) cap
      rw [hi,shift_right]
      exact (mem i).1
  · change shift u b z ≤ b+n
    exact (shift_strict ub).monotone cap |>.trans (shift_right u b n).le

private theorem shiftPoint_onto {u : Ordinal.{0}} {A B : Set Ordinal.{0}} {n : ℕ}
    (ub : u < b) (inc : A ⊆ B) (initial : ∀ x < b, x ∈ A ↔ x < u)
    (mem : ∀ i : Fin (n+1), b+i.val ∈ A ∧ u+i.val ∈ B) :
    Function.Surjective (shiftPoint ub initial mem) := by
  intro y
  let z := y.val.val
  by_cases zb : z < b
  · have zu := (initial z zb).1 y.val.prop
    have cap : (⟨z,inc y.val.prop⟩ : B) ≤ leftChart mem (Fin.last n) :=
      zu.le.trans (le_self_add : u ≤ u+n)
    refine ⟨⟨⟨z,inc y.val.prop⟩,cap⟩,Subtype.ext (Subtype.ext ?_)⟩
    exact shift_low zu
  · have cap : z ≤ b+n := y.prop
    obtain ⟨i,hi⟩ := tail_index (le_of_not_gt zb) cap
    have ib : leftChart mem i ≤ leftChart mem (Fin.last n) :=
      (tail_mono u n).monotone (Fin.le_last i)
    refine ⟨⟨leftChart mem i,ib⟩,Subtype.ext (Subtype.ext ?_)⟩
    exact (shift_right u b i.val).trans hi.symm

private noncomputable def shiftIso {u : Ordinal.{0}} {A B : Set Ordinal.{0}} {n : ℕ}
    (ub : u < b) (inc : A ⊆ B) (initial : ∀ x < b, x ∈ A ↔ x < u)
    (mem : ∀ i : Fin (n+1), b+i.val ∈ A ∧ u+i.val ∈ B) :
    Point (leftChart mem (Fin.last n)) ≃o Point (rightChart mem (Fin.last n)) :=
  RelIso.ofSurjective (OrderEmbedding.ofStrictMono (shiftPoint ub initial mem)
    (fun _ _ h => shift_strict ub h)) (shiftPoint_onto ub inc initial mem)

/-- The disjoint-tail construction supplies a genuine balanced even
fact of any prescribed width, on a countable canonical diagram. -/
theorem exists_anchored_even_fact (p : Ordinal.{0}) (pb : p<b) (n : ℕ) (wide : 1 ≤ n) :
    ∃ B : Set Ordinal.{0}, Countable B ∧ Set.Iic p ⊆ B ∧
      ∃ L R : List B, L.length = n+1 ∧ R.length = n+1 ∧
        (L++R).Pairwise (· < ·) ∧ (∀ x∈L++R, p<x.val) ∧
          DiagramRecursion.Fact (L++R) (n+1) := by
  classical
  obtain ⟨u,A,B,cA,cB,inc,pre,ha,hb,pu,ub,initial,mem,-⟩ := exists_anchored_hulls p pb n
  letI := cA
  letI := cB
  let U := leftChart mem
  let V (i : Fin (n+1)) : B := ⟨(rightChart mem i).val,inc (rightChart mem i).prop⟩
  let a := U 0
  let e := U (Fin.last n)
  let d := rightChart mem (Fin.last n)
  let c := V (Fin.last n)
  have ec : e < c := (add_nat_lt_b ub n).trans_le le_self_add
  let J := nestedView ha hb inc d true
  let I := isoView (shiftIso ub inc initial mem) true
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact e true)
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact d true)
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact c true)
  let f : Map DiagramRecursion.Fact e c true := J.comp I
  have eq (x : Point e) : (f.fn x).val.val = shift u b x.val.val := rfl
  have fixed (x : Point e) (xa : x.val < a) : (f.fn x).val = x.val := by
    apply Subtype.ext
    rw [eq]
    apply shift_low
    change x.val.val < u+0 at xa
    simpa only [add_zero] using xa
  have move (i : Fin (n+1)) (h : U i ≤ e) : (f.fn ⟨U i,h⟩).val = V i :=
    Subtype.ext ((eq ⟨U i,h⟩).trans (shift_right u b i.val))
  let L := List.ofFn U
  let R := List.ofFn V
  have lenL : L.length = n+1 := List.length_ofFn
  have lenR : R.length = n+1 := List.length_ofFn
  have sorted : (L++R).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_ofFn.mpr (tail_mono u n),List.pairwise_ofFn.mpr (tail_mono b n),?_⟩
    intro x hx y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact (add_nat_lt_b ub i.val).trans_le le_self_add
  have atL (i : Fin (n+1)) : L[i.val]? = some (U i) := by
    unfold L
    rw [List.getElem?_ofFn,dif_pos i.isLt]
  have atR (i : Fin (n+1)) : R[i.val]? = some (V i) := by
    unfold R
    rw [List.getElem?_ofFn,dif_pos i.isLt]
  have head : L.head? = some a := by rw [List.head?_eq_getElem?]; exact atL 0
  have endL : L.getLast? = some e := by
    rw [List.getLast?_eq_getElem?,lenL]
    exact atL (Fin.last n)
  have endR : R.getLast? = some c := by
    rw [List.getLast?_eq_getElem?,lenR]
    exact atR (Fin.last n)
  have flow (i : ℕ) (x : Point e) (y : B) (hx : L[i]? = some x.val) (hy : R[i]? = some y) :
      (f.fn x).val = y := by
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    let k : Fin (n+1) := ⟨i,lenL ▸ lt⟩
    have lx := Option.some.inj ((atL k).symm.trans hx)
    have ry := Option.some.inj ((atR k).symm.trans hy)
    have ex : x = ⟨U k,lx.symm ▸ x.prop⟩ := Subtype.ext lx.symm
    rw [ex,move k,ry]
  have above (x : B) (h : x∈L++R) : p<x.val := by
    rcases List.mem_append.mp h with left|right
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp left
      exact pu.trans_le le_self_add
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp right
      exact pb.trans_le le_self_add
  refine ⟨B,cB,pre.trans inc,L,R,lenL,lenR,sorted,above,?_⟩
  rw [← lenL]
  exact even_fact_of_common_tail (lenL.trans lenR.symm) (lenL.symm ▸ (by omega : 2 ≤ n+1))
    sorted head endL endR ec f fixed flow (move (Fin.last n) le_rfl)


/-- The original unanchored statement is the specialization to a
trivial prescribed initial prefix. -/
theorem exists_even_fact (n : ℕ) (wide : 1 ≤ n) :
    ∃ B : Set Ordinal.{0}, Countable B ∧
      ∃ L R : List B, L.length = n+1 ∧ R.length = n+1 ∧
        (L++R).Pairwise (· < ·) ∧ DiagramRecursion.Fact (L++R) (n+1) := by
  have b0 : (0 : Ordinal.{0}) < b := omega0_pos.trans
    (Cardinal.omega0_lt_ord.mpr (Order.lt_succ ℵ₀))
  obtain ⟨B,hB,_,L,R,ll,rr,inc,_,row⟩ := exists_anchored_even_fact 0 b0 n wide
  exact ⟨B,hB,L,R,ll,rr,inc,row⟩

theorem exists_anchored_even_fact_omega (p : Ordinal.{0}) (pb : p<(ω₁:Ordinal.{0}))
    (n : ℕ) (wide : 1≤n) :
    ∃ B : Set Ordinal.{0}, Countable B ∧ Set.Iic p ⊆ B ∧
      ∃ L R : List B, L.length=n+1 ∧ R.length=n+1 ∧
        (L++R).Pairwise (· < ·) ∧ (∀ x∈L++R, p<x.val) ∧
          DiagramRecursion.Fact (L++R) (n+1) := by
  apply exists_anchored_even_fact p _ n wide
  change p<(Order.succ (ℵ₀:Cardinal.{0})).ord
  rw [Cardinal.succ_aleph0,Cardinal.ord_aleph]
  exact pb

open LogicUnity.TrackA.Raw RawMacroLeaves

private def recastMap {Ω : Type*} [LinearOrder Ω] {D : Data Ω} {e c e' c' : Ω}
    (f : Map D e c true) (hE : e' = e) (hC : c' = c) : Map D e' c' true :=
  hE.symm ▸ hC.symm ▸ f

private theorem recastMap_val {Ω : Type*} [LinearOrder Ω] {D : Data Ω} {e c e' c' : Ω}
    (f : Map D e c true) (hE : e' = e) (hC : c' = c) (x : Point e') :
    ((recastMap f hE hC).fn x).val = (f.fn ⟨x.val,hE ▸ x.prop⟩).val := by
  subst e' c'
  rfl

/-- The wide balanced Clean ribbons now have wholly checked
unconditional rank certificates, not just a conditional tail adapter. -/
theorem ranked_evenRibbon (n : ℕ) (wide : 2 ≤ n) :
    Ranked (EvenRibbon.ribbon (n+1)) := by
  classical
  obtain ⟨u,A,B,cA,cB,inc,ha,hb,ub,initial,mem,more⟩ := exists_even_hulls n
  letI := cA
  letI := cB
  let U := leftChart mem
  let V (i : Fin (n+1)) : B := ⟨(rightChart mem i).val,inc (rightChart mem i).prop⟩
  let e := U (Fin.last n)
  let d := rightChart mem (Fin.last n)
  let c := V (Fin.last n)
  let J := nestedView ha hb inc d true
  let I := isoView (shiftIso ub inc initial mem) true
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact e true)
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact d true)
  letI := DiagramLanguage.structureOf (view DiagramRecursion.Fact c true)
  let f : Map DiagramRecursion.Fact e c true := J.comp I
  have eq (x : Point e) : (f.fn x).val.val = shift u b x.val.val := rfl
  have move (i : Fin (n+1)) (h : U i ≤ e) : (f.fn ⟨U i,h⟩).val = V i :=
    Subtype.ext ((eq ⟨U i,h⟩).trans (shift_right u b i.val))
  have subBound (i : ℕ) (hi : i < (n+1)+3) : i-3 < n+1 := by omega
  let X (i : ℕ) : B := if i < 3 then ⟨i,inc (more i).1⟩
    else if mid : i < (n+1)+3 then U ⟨i-3,subBound i mid⟩
    else ⟨b+(i-((n+1)+3) : ℕ),inc (more (i-((n+1)+3))).2.2⟩
  have low (i : ℕ) (lo : i < 3) : (X i).val = i := by simp [X,lo]
  have middle (i : ℕ) (lo : 3 ≤ i) (hi : i < (n+1)+3) :
      X i = U ⟨i-3,subBound i hi⟩ := by simp [X,not_lt_of_ge lo,hi]
  have high (i : ℕ) (hi : (n+1)+3 ≤ i) : (X i).val = b+(i-((n+1)+3) : ℕ) := by
    unfold X
    rw [if_neg (by omega),dif_neg (not_lt_of_ge hi)]
  have left (i : Fin (n+1)) : X (3+i.val) = U i := by
    rw [middle _ (by omega) (by have := i.isLt; omega)]
    congr 1
    simp
  have right (i : Fin (n+1)) : X ((n+1)+3+i.val) = V i := by
    apply Subtype.ext
    rw [high _ (by omega)]
    change b+(((n+1)+3+i.val)-((n+1)+3) : ℕ) = b+i.val
    rw [Nat.add_sub_cancel_left]
  have increasing : StrictMono X := by
    intro i j ij
    change (X i).val < (X j).val
    by_cases j0 : j < 3
    · rw [low i (ij.trans j0),low j j0]
      exact_mod_cast ij
    by_cases j1 : j < (n+1)+3
    · rw [middle j (by omega) j1]
      by_cases i0 : i < 3
      · rw [low i i0]
        exact (more i).2.1.trans_le le_self_add
      · rw [middle i (by omega) (ij.trans j1)]
        exact tail_mono u n (show i-3 < j-3 by omega)
    · rw [high j (by omega)]
      by_cases i0 : i < 3
      · rw [low i i0]
        exact ((more i).2.1.trans ub).trans_le le_self_add
      by_cases i1 : i < (n+1)+3
      · rw [middle i (by omega) i1]
        exact (add_nat_lt_b ub (i-3)).trans_le le_self_add
      · rw [high i (by omega),add_lt_add_iff_left]
        have h : i-((n+1)+3) < j-((n+1)+3) := by omega
        exact_mod_cast h
  have first : X 3 = U 0 := by simpa only [Fin.val_zero,add_zero] using left 0
  have endL : X (3+((n+1)-1)) = e := left (Fin.last n)
  have endR : X ((n+1)+3+((n+1)-1)) = c := right (Fin.last n)
  apply EvenRibbon.ranked_of_tailMap (by omega : 3 ≤ n+1) increasing
    (recastMap f endL endR)
  · intro x H
    rw [recastMap_val]
    apply Subtype.ext
    rw [eq]
    rw [first] at H
    apply shift_low
    change x.val.val < u+0 at H
    simpa only [add_zero] using H
  · intro i hi h
    rw [recastMap_val]
    let k : Fin (n+1) := ⟨i,hi⟩
    rw [right k]
    have aeq : X (3+i) = U k := left k
    have point : (⟨X (3+i),endL ▸ h⟩ : Point e) = ⟨U k,aeq ▸ endL ▸ h⟩ :=
      Subtype.ext aeq
    rw [point]
    exact move k _

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.exists_even_fact

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.ranked_evenRibbon

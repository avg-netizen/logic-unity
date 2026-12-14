import LogicUnity.CrossRepo.ReflectionTernaryHullOverlap
import LogicUnity.CrossRepo.ReflectionTernaryMarkedLadder

/-! The bounded-tail construction via ordinary small exact hulls.
Both hulls contain the same entire small tail and are initial below
its base. Comparing their collapses proves actual canonical marks,
with no infinitary satisfaction construction needed. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

open Ordinal Cardinal Set Order

abbrev Point (k : Ordinal.{0}) := ↥(Set.Iio k)

private theorem cut_card {k : Ordinal.{0}} (a : Point k) :
    #(Set.Iio a) = Cardinal.lift.{1} a.val.card := by
  let e : Set.Iio a ≃ Set.Iio a.val := {
    toFun x := ⟨x.val.val,x.prop⟩
    invFun x := ⟨⟨x.val,(show x.val < a.val from x.prop).trans a.prop⟩,x.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Cardinal.mk_congr e).trans (Cardinal.mk_Iio_ordinal _)

private theorem ord_add_lt_of_lt {d : Cardinal.{0}} (unc : ℵ₀<d)
    {a b : Ordinal.{0}} (ha : a<d.ord) (hb : b<d.ord) : a+b<d.ord := by
  rw [Cardinal.lt_ord,Ordinal.card_add]
  exact Cardinal.add_lt_of_lt unc.le (Cardinal.lt_ord.mp ha) (Cardinal.lt_ord.mp hb)

private noncomputable def shortened (a k x : Ordinal.{0}) : Ordinal.{0} :=
  if x<k then x else a+(x-k)

private theorem shortened_low {a k x : Ordinal.{0}} (h : x<k) :
    shortened a k x=x := if_pos h

private theorem shortened_tail {a k x : Ordinal.{0}} (h : k≤x) :
    shortened a k x=a+(x-k) := if_neg (not_lt_of_ge h)

private theorem shortened_base (a k : Ordinal.{0}) : shortened a k k=a := by
  simp [shortened]

private theorem low_or_tail {a k u : Ordinal.{0}} {A : Set (Point (k+u))}
    (shape : ∀ x, x∈A ↔ x.val<a ∨ k≤x.val) (x : A) (h : x.val.val<k) :
    x.val.val<a := ((shape x.val).1 x.prop).resolve_right (not_le_of_gt h)

private theorem shortened_bound {a k u : Ordinal.{0}} {A : Set (Point (k+u))}
    (shape : ∀ x, x∈A ↔ x.val<a ∨ k≤x.val) (x : A) :
    shortened a k x.val.val<a+u := by
  by_cases xl : x.val.val<k
  · rw [shortened_low xl]
    exact (low_or_tail shape x xl).trans_le (le_self_add ..)
  · have h := le_of_not_gt xl
    rw [shortened_tail h,add_lt_add_iff_left]
    apply (add_lt_add_iff_left (a := k)).1
    rw [Ordinal.add_sub_cancel_of_le h]
    exact x.val.prop

private theorem shorten_strict {a k u : Ordinal.{0}} {A : Set (Point (k+u))}
    (shape : ∀ x, x∈A ↔ x.val<a ∨ k≤x.val) :
    StrictMono (fun x : A => shortened a k x.val.val) := by
  intro x y hxy
  have xy : x.val.val<y.val.val := hxy
  change shortened a k x.val.val < shortened a k y.val.val
  by_cases yk : y.val.val<k
  · rwa [shortened_low yk,shortened_low (xy.trans yk)]
  · rw [shortened_tail (le_of_not_gt yk)]
    by_cases xk : x.val.val<k
    · rw [shortened_low xk]
      exact (low_or_tail shape x xk).trans_le (le_self_add ..)
    · rw [shortened_tail (le_of_not_gt xk),add_lt_add_iff_left]
      apply (add_lt_add_iff_left (a := k)).1
      rwa [Ordinal.add_sub_cancel_of_le (le_of_not_gt xk),Ordinal.add_sub_cancel_of_le (le_of_not_gt yk)]

private noncomputable def tailCollapse {a k u : Ordinal.{0}} {A : Set (Point (k+u))}
    (ak : a<k) (cu : a+u<k+u) (shape : ∀ x, x∈A ↔ x.val<a ∨ k≤x.val) :
    A ≃o Set.Iio (⟨a+u,cu⟩ : Point (k+u)) := by
  let F (x : A) : Set.Iio (⟨a+u,cu⟩ : Point (k+u)) :=
    ⟨⟨shortened a k x.val.val,(shortened_bound shape x).trans cu⟩,shortened_bound shape x⟩
  have strict : StrictMono F := shorten_strict shape
  have surj : Function.Surjective F := by
    intro y
    by_cases ya : y.val.val<a
    · have yk := ya.trans ak
      have inA := (shape y.val).2 (Or.inl ya)
      exact ⟨⟨y.val,inA⟩,Subtype.ext (Subtype.ext (shortened_low yk))⟩
    · have ale := le_of_not_gt ya
      have rd : y.val.val-a<u := by
        apply (add_lt_add_iff_left (a := a)).1
        rw [Ordinal.add_sub_cancel_of_le ale]
        exact y.prop
      let x : Point (k+u) := ⟨k+(y.val.val-a),(add_lt_add_iff_left (a := k)).2 rd⟩
      have kx : k≤x.val := le_self_add ..
      have inA := (shape x).2 (Or.inr kx)
      refine ⟨⟨x,inA⟩,Subtype.ext (Subtype.ext ?_)⟩
      change shortened a k x.val = y.val.val
      rw [shortened_tail kx]
      change a+(k+(y.val.val-a)-k)=y.val.val
      rw [Ordinal.add_sub_cancel,Ordinal.add_sub_cancel_of_le ale]
  exact ⟨Equiv.ofBijective F ⟨strict.injective,surj⟩,strict.le_iff_le⟩


private theorem tailCollapse_val {a k u : Ordinal.{0}} {A : Set (Point (k+u))}
    (ak : a<k) (cu : a+u<k+u) (shape : ∀ x, x∈A ↔ x.val<a ∨ k≤x.val) (x : A) :
    ((tailCollapse ak cu shape x).val).val=shortened a k x.val.val := rfl

private theorem nonzero_tail_lt {u : Ordinal.{0}} (un : u≠0) (k : Ordinal.{0}) : k<k+u := by
  simpa only [add_zero] using ((add_lt_add_iff_left (a := k)).2 (zero_lt_iff.mpr un))

private theorem exact_tail_cut {d : Cardinal.{0}} {u q : Ordinal.{0}}
    (reg : d.IsRegular) (unc : ℵ₀<d) (uu : 0<u) (ud : u<d.ord) (qd : q<d.ord) :
    ∃ a : Ordinal.{0}, q<a ∧ a<d.ord ∧
      ∃ A : Set (Point (d.ord+u)), Closed A ∧ (∀ cap, Samples A cap) ∧
        ∀ x, x∈A ↔ x.val<a ∨ d.ord≤x.val := by
  classical
  let k := d.ord
  let P := Point (k+u)
  have ku := nonzero_tail_lt uu.ne' k
  let K : P := ⟨k,ku⟩
  let Q : P := ⟨q,qd.trans ku⟩
  let C := Cardinal.lift.{1} d
  have unc' : ℵ₀<C := by
    have h : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} d := Cardinal.lift_lt.mpr unc
    rwa [Cardinal.lift_aleph0] at h
  have localSize (x : P) (h : x<K) : #(Iio x)<C := by
    rw [cut_card,show C=Cardinal.lift.{1} d from rfl,Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp h
  let B : Set P := (Iio Q ∪ {Q}) ∪ Ici K
  let tag (x : Set.Ici K) : Set.Iio u := ⟨x.val.val-k,by
    apply (add_lt_add_iff_left (a := k)).1
    rw [Ordinal.add_sub_cancel_of_le (show k≤x.val.val from x.prop)]
    exact x.val.prop⟩
  have inj : Function.Injective tag := by
    intro x y eq
    have e : x.val.val-k=y.val.val-k := congrArg Subtype.val eq
    have xx : k≤x.val.val := x.prop
    have yy : k≤y.val.val := y.prop
    have a := congrArg (fun o => k+o) e
    rw [Ordinal.add_sub_cancel_of_le xx,Ordinal.add_sub_cancel_of_le yy] at a
    exact Subtype.ext (Subtype.ext a)
  have tailSmall : #(Ici K)<C := by
    apply (Cardinal.mk_le_of_injective inj).trans_lt
    rw [Cardinal.mk_Iio_ordinal,show C=Cardinal.lift.{1} d from rfl,Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp ud
  have QK : Q<K := qd
  have single : #({Q} : Set P)<C := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans unc'
  have seed : #B<C := (mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le
    ((mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le (localSize Q QK) single)) tailSmall)
  obtain ⟨A,inc,sm,close,samples,down⟩ := exists_ternary_hull reg.lift unc' localSize seed (by simp [B])
  have full : #(Iio K)=C := by rw [cut_card,show K.val=d.ord from rfl,Cardinal.card_ord]
  have miss : (Iio K \ A).Nonempty := by
    by_contra h
    have sub : Iio K ⊆ A := by
      intro x xb
      by_contra no
      exact h ⟨x,xb,no⟩
    have ge := mk_le_mk_of_subset sub
    rw [full] at ge
    exact (not_lt_of_ge ge) sm
  let a := wellFounded_lt.min (Iio K \ A) miss
  have am : a∈Iio K \ A := wellFounded_lt.prop_min miss
  have cut (z : P) (zb : z<K) : z∈A ↔ z<a := by
    refine ⟨?_,?_⟩
    · intro zh
      by_contra no
      rcases lt_or_eq_of_le (le_of_not_gt no) with h | h
      · exact am.2 (down z zh zb a h)
      · exact am.2 (h ▸ zh)
    · intro za
      by_contra bad
      exact wellFounded_lt.not_lt_min _
        (show z∈Iio K \ A from ⟨zb,bad⟩) za
  have qa : Q<a := (cut Q QK).1 (inc (by simp [B]))
  refine ⟨a.val,qa,am.1,A,close,samples,?_⟩
  intro x
  by_cases h : x<K
  · have e : ¬ d.ord≤x.val := not_le_of_gt h
    rw [or_iff_left e]
    exact cut x h
  · have e : d.ord≤x.val := le_of_not_gt h
    exact ⟨fun _ => Or.inr e,fun _ => inc (Or.inr e)⟩

theorem canonical_fixed_lim_tail {d : Cardinal.{0}} {u q : Ordinal.{0}}
    (reg : d.IsRegular) (unc : ℵ₀<d) (lim : IsSuccLimit u)
    (ud : u<d.ord) (qd : q<d.ord) :
    ∃ a b c : Point (d.ord+u), q<a.val ∧ a.val+u≤b.val ∧
      c.val=b.val+u ∧ c.val<d.ord ∧ T a b c := by
  classical
  have uu := lim.pos
  let k := d.ord
  have ku : k<k+u := nonzero_tail_lt uu.ne' k
  obtain ⟨a,qa,ak,A,ca,sa,hA⟩ := exact_tail_cut reg unc uu ud qd
  have au : a+u<k := ord_add_lt_of_lt unc ak ud
  obtain ⟨b,ab,bk,B,cb,_,hB⟩ := exact_tail_cut reg unc uu ud au
  have bu : b+u<k := ord_add_lt_of_lt unc bk ud
  let A0 : Point (k+u) := ⟨a,ak.trans ku⟩
  let B0 : Point (k+u) := ⟨b,bk.trans ku⟩
  let C0 : Point (k+u) := ⟨b+u,bu.trans ku⟩
  let Q0 : Point (k+u) := ⟨a+u,au.trans ku⟩
  let K : Point (k+u) := ⟨k,ku⟩
  let φ : A ≃o Set.Iio Q0 := tailCollapse ak (au.trans ku) hA
  let ψ : B ≃o Set.Iio C0 := tailCollapse bk (bu.trans ku) hB
  have aB : a<b := (le_self_add ..).trans_lt ab
  have bC : b<b+u := nonzero_tail_lt uu.ne' b
  refine ⟨A0,B0,C0,qa,ab.le,rfl,bu,?_⟩
  apply top_between_hulls ca cb (a := A0) (b := B0) (c := C0) (q := Q0)
    aB bC ab.le φ ψ sa
  · intro F
    let G := insert K F
    let m := G.max' (by simp [G])
    let M : Point (k+u) := ⟨m.val+1,(isSuccLimit_add k lim).add_one_lt m.prop⟩
    exact ⟨M,fun x hx => (show x.val≤m.val from
      Finset.le_max' G x (Finset.mem_insert_of_mem hx)).trans_lt (lt_add_one _)⟩
  · intro x xa
    have xlt : x.val<a := xa
    have xk := xlt.trans ak
    have xb := xlt.trans aB
    have xA := (hA x).2 (Or.inl xlt)
    have xB := (hB x).2 (Or.inl xb)
    refine ⟨xA,xB,Subtype.ext ?_,Subtype.ext ?_⟩
    · exact (tailCollapse_val ak (au.trans ku) hA ⟨x,xA⟩).trans (shortened_low xk)
    · exact (tailCollapse_val bk (bu.trans ku) hB ⟨x,xB⟩).trans (shortened_low xk)
  · have KA := (hA K).2 (Or.inr le_rfl)
    have KB := (hB K).2 (Or.inr le_rfl)
    refine ⟨K,KA,KB,Subtype.ext ?_,Subtype.ext ?_⟩
    · exact (tailCollapse_val ak (au.trans ku) hA ⟨K,KA⟩).trans (shortened_base a k)
    · exact (tailCollapse_val bk (bu.trans ku) hB ⟨K,KB⟩).trans (shortened_base b k)

theorem canonical_fixed_tail {d : Cardinal.{0}} {u q : Ordinal.{0}}
    (reg : d.IsRegular) (unc : ℵ₀<d) (uu : 0<u) (ud : u<d.ord) (qd : q<d.ord) :
    ∃ a b c : Point (d.ord+(u+ω)), q<a.val ∧ a.val+u≤b.val ∧
      c.val=b.val+u ∧ c.val<d.ord ∧ T a b c := by
  have o : (ω : Ordinal.{0}) < d.ord := Cardinal.lt_ord.mpr (by simpa using unc)
  have big := ord_add_lt_of_lt unc ud o
  obtain ⟨a,b,c,qa,ab,rc,cv,t⟩ := canonical_fixed_lim_tail reg unc (isSuccLimit_add _ isSuccLimit_omega0) big qd
  have bup : b.val<b.val+u := nonzero_tail_lt uu.ne' b.val
  have cdown : b.val+u<c.val := by
    exact (nonzero_tail_lt omega0_ne_zero (b.val+u)).trans_eq ((add_assoc ..).trans rc.symm)
  let c' : Point (d.ord+(u+ω)) := ⟨b.val+u,cdown.trans c.prop⟩
  have aa : a.val+u≤b.val := ((add_le_add_iff_left (a := a.val)).2 (show u≤u+ω from le_self_add ..)).trans ab
  exact ⟨a,b,c',qa,aa,rfl,cdown.trans cv,top_down t bup cdown⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.canonical_fixed_tail
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.canonical_fixed_lim_tail

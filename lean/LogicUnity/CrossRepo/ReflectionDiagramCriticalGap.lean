import LogicUnity.CrossRepo.ReflectionDiagramTailOrbit
import LogicUnity.CrossRepo.ReflectionPinnedType
import LogicUnity.CrossRepo.ReflectionForestHeight

/-! A short overlap is impossible already in the order reduct.
The finite first-order derivatives force a gap of ω^ω at a moved image. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open FirstOrder FirstOrder.Language Ordinal Order
open DiagramLanguage ReflectionPinnedType ForestHeight

private def Derivative : ℕ → Ordinal.{0} → Prop
  | 0, _ => True
  | n+1, a => Derivative n a ∧ ∀ q < a, ∃ y, q < y ∧ y < a ∧ Derivative n y

private abbrev unary (n : ℕ) : language.BoundedFormula Empty 1 :=
  (thick Symbol.lt)^[n] ⊤

private theorem derivative_iff {c : Ordinal.{0}} (R : List (Point c) → ℕ → Prop)
    (n : ℕ) (x : Point c) :
    letI := structureOf R
    Holds (unary n) (Empty.elim : Empty → Point c) x ↔ Derivative n x.val := by
  letI := structureOf R
  induction n generalizing x with
  | zero => simp [unary,Holds,Derivative]
  | succ n ih =>
    have IH (z : Point c) : Holds (unary n) (Empty.elim : Empty → Point c) z ↔
        Derivative n z.val := ih z
    rw [show unary (n+1) = thick Symbol.lt (unary n) from
      Function.iterate_succ_apply' _ _ _, holds_thick, Derivative, IH x]
    apply and_congr_right
    intro _
    constructor
    · intro h q qx
      obtain ⟨y,qy,yx,step⟩ := h ⟨q,qx.le.trans x.prop⟩ qx
      exact ⟨y.val,qy,yx,(ih y).1 step⟩
    · intro h q qx
      obtain ⟨y,qy,yx,step⟩ := h q.val qx
      let Y : Point c := ⟨y,yx.le.trans x.prop⟩
      exact ⟨Y,qy,yx,(ih Y).2 step⟩

private theorem derivative_gap {x : Ordinal.{0}} (n : ℕ) (h : Derivative n x) :
    Gap x (ω ^ (n : Ordinal)) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,opow_zero]
    exact fun _ qx => add_one_le_iff.mpr qx
  | succ n ih =>
    rw [Nat.cast_succ,opow_add_one]
    apply gap_mul_omega
    intro q qx
    obtain ⟨y,qy,yx,d⟩ := h.2 q qx
    exact ⟨y,qy,yx,ih d⟩

private theorem all_gap {x : Ordinal.{0}} (h : ∀ n, Derivative n x) :
    Gap x (ω ^ (ω : Ordinal)) := by
  intro q qx
  letI : Nonempty (Set.Iio (ω : Ordinal.{0})) := ⟨⟨0,omega0_pos⟩⟩
  rw [opow_limit omega0_ne_zero isSuccLimit_omega0,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro i
  obtain ⟨n,en⟩ := lt_omega0.mp i.prop
  rw [en]
  exact derivative_gap n (h n) q qx

private theorem critical_deriv {e c u : Ordinal.{0}} {high : Bool}
    (f : Map Fact e c high) (ue : u ≤ e)
    (move : u < (f.fn ⟨u,ue⟩).val)
    (fixed : ∀ x : Point e, x.val < u → (f.fn x).val = x.val) :
    ∀ n, Derivative n u := by
  letI E := structureOf (view Fact e high)
  letI C := structureOf (view Fact c high)
  let a : Point e := ⟨u,ue⟩
  let b : Point c := ⟨u,move.le.trans (f.fn a).prop⟩
  have H := @all_derivatives language (Point e) (Point c) Empty E C f
    Symbol.lt ⊤ Empty.elim a b move
    (by
      intro x (hx : x.val < u)
      change (f.fn x).val < u
      rwa [fixed x hx])
    (by
      intro q (hq : q.val < u)
      let q0 : Point e := ⟨q.val,hq.le.trans ue⟩
      exact ⟨q0,Subtype.ext (fixed q0 hq)⟩)
    (by simp [Holds])
  have he : f ∘ (Empty.elim : Empty → Point e) = (Empty.elim : Empty → Point c) :=
    funext (fun x => nomatch x)
  intro n
  exact (derivative_iff (view Fact c high) n b).1 (he ▸ H n)

/-- Any elementary capped diagram map that moves u and fixes everything
below u moves it by at least ω^ω. This does not use any row facts. -/
theorem critical_image_has_gap {e c u : Ordinal.{0}} {high : Bool}
    (f : Map Fact e c high) (ue : u ≤ e)
    (move : u < (f.fn ⟨u,ue⟩).val)
    (fixed : ∀ x : Point e, x.val < u → (f.fn x).val = x.val) :
    Gap (f.fn ⟨u,ue⟩).val (ω ^ (ω : Ordinal)) := by
  letI E := structureOf (view Fact e high)
  letI C := structureOf (view Fact c high)
  let a : Point e := ⟨u,ue⟩
  have he : f ∘ (Empty.elim : Empty → Point e) = (Empty.elim : Empty → Point c) :=
    funext (fun x => nomatch x)
  have movedD (n : ℕ) : Derivative n (f.fn a).val := by
    have source := (derivative_iff (view Fact e high) n a).2 (critical_deriv f ue move fixed n)
    have moved := (@ElementaryEmbedding.map_boundedFormula language _ _ E C f _ _
      (unary n) Empty.elim (fun _ => a)).2 source
    rw [he] at moved
    exact (derivative_iff (view Fact c high) n (f.fn a)).1 moved
  exact all_gap movedD

theorem critical_image_gap {e c u : Ordinal.{0}} {high : Bool}
    (f : Map Fact e c high) (ue : u ≤ e)
    (move : u < (f.fn ⟨u,ue⟩).val)
    (fixed : ∀ x : Point e, x.val < u → (f.fn x).val = x.val) :
    u + ω ^ (ω : Ordinal) ≤ (f.fn ⟨u,ue⟩).val :=
  critical_image_has_gap f ue move fixed u move

/-- A moved ordinal is not zero, since zero is the least point of both views. -/
theorem positive_first_move {e c u : Ordinal.{0}} {high : Bool}
    (f : Map Fact e c high) (ue : u ≤ e) (move : u < (f.fn ⟨u,ue⟩).val) : 0 < u := by
  letI E := structureOf (view Fact e high)
  letI C := structureOf (view Fact c high)
  let a : Point e := ⟨u,ue⟩
  let p : language.Formula (Unit ⊕ Unit) := orderFormula (.inr ()) (.inl ())
  have ht : (p.iExs Unit).Realize (fun _ => f.fn a) := by
    apply Formula.realize_iExs.mpr
    refine ⟨fun _ => ⟨0,show 0 ≤ c from zero_le⟩,?_⟩
    apply (realize_order (view Fact c high) _ _ _).2
    exact zero_le.trans_lt move
  have ex := (@ElementaryEmbedding.map_formula language _ _ E C f _ (p.iExs Unit)
    (fun _ => a)).1 ht
  obtain ⟨w,hw⟩ := Formula.realize_iExs.mp ex
  have lt := (realize_order (view Fact e high) (Sum.elim (fun _ => a) w) (.inr ()) (.inl ())).1 hw
  exact zero_le.trans_lt (show (w ()).val < u from lt)

/-- No elementary map can overlap its first moved pin inside a source
cap closer than ω^ω, even if its other pins are not consecutive. -/
theorem no_short_overlap {e c u : Ordinal.{0}} {high : Bool}
    (f : Map Fact e c high) (ue : u ≤ e) (close : e < u + ω ^ (ω : Ordinal))
    (move : u < (f.fn ⟨u,ue⟩).val)
    (fixed : ∀ x : Point e, x.val < u → (f.fn x).val = x.val) :
    e < (f.fn ⟨u,ue⟩).val :=
  close.trans_le (critical_image_gap f ue move fixed)

/-- In particular the common-tail overlap criterion cannot use a tail
of length below ω^ω. -/
theorem short_translated_tail_disjoint {u v τ : Ordinal.{0}}
    (f : Map Fact (u+τ) (v+τ) true) (uv : u < v)
    (short : τ < ω ^ (ω : Ordinal))
    (fixed : ∀ x : Point (u+τ), x.val < u → (f.fn x).val = x.val)
    (first : ∀ h : u ≤ u+τ, (f.fn ⟨u,h⟩).val = v) : u+τ < v := by
  have close : u+τ < u + ω ^ (ω : Ordinal) := (isNormal_add_right u).strictMono short
  have inf : u ≤ u+τ := le_self_add
  exact (first inf) ▸ no_short_overlap f inf close ((first inf).symm ▸ uv) fixed

/-- A high map with an interior first image cannot be the first nonempty stage for
one-source step-two facts. At its actual critical point it forces such
facts with heads cofinal below that point, and with that point as top. -/
theorem earlier_singletons_of_visible_image {e c u : Ordinal.{0}}
    (f : Map Fact e c true) (ue : u ≤ e)
    (move : u < (f.fn ⟨u,ue⟩).val)
    (room : (f.fn ⟨u,ue⟩).val < c)
    (fixed : ∀ x : Point e, x.val < u → (f.fn x).val = x.val) :
    ∀ q < u, ∃ x y, q < x ∧ x < y ∧ y < u ∧ Fact [x,y,u] 2 := by
  intro q qu
  let a : Point e := ⟨u,ue⟩
  let v := (f.fn a).val
  let w := u+1
  have uw : u < w := lt_add_one _
  have wv : w < v := by
    have gap := critical_image_gap f ue move fixed
    exact ((isNormal_add_right u).strictMono (show (1 : Ordinal) < ω ^ (ω : Ordinal) from
      one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0))).trans_le gap
  let g : Map Fact u v true := Clipping.restrictView f a true
  have cap : (g.fn ⟨u,show u ≤ u from le_rfl⟩).val = v := Clipping.restrictView_apply f a true _
  have base : Fact [u,w,v] 2 := by
    apply (fact_iff_candidate (show ([u,w,v] : List Ordinal).getLast? = some v from rfl)).2
    change candidate Fact v [u,w,v] 2 true
    refine ⟨⟨by simp [uw,wv,uw.trans wv],by decide,by simp⟩,by simp,u,u,rfl,rfl,move,g,
      ⟨?_ ,?_ ,cap⟩⟩
    · intro x xu
      change (g.fn x).val = x.val
      simpa [g,Clipping.liftPoint] using (fixed (Clipping.liftPoint a x) xu)
    · intro i x y hx hy
      have hi := (List.getElem?_eq_some_iff.mp hy).1
      have iz : i = 0 := by simp only [List.length_cons,List.length_nil] at hi; omega
      subst i
      have e₀ : u = x.val := Option.some.inj hx
      have e₁ : v = y := Option.some.inj hy
      have xx : x = ⟨u,show u ≤ u from le_rfl⟩ := Subtype.ext e₀.symm
      change (g.fn x).val = y
      exact (congrArg (fun t : Point u => (g.fn t).val) xx).trans (cap.trans e₁)
  have vc : v < c := room
  let A : Point c := ⟨u,move.le.trans (f.fn a).prop⟩
  let W : Point c := ⟨w,wv.le.trans (f.fn a).prop⟩
  let Q : Point c := ⟨q,qu.le.trans A.prop⟩
  let V : Point c := f.fn a
  let val : Fin 4 → Point c := ![Q,A,W,V]
  have live : view Fact c true [A,W,V] 2 := by
    refine ⟨base,Or.inl ?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [move.trans vc,wv.trans vc,vc]
  have shaped (zs : List (Point c)) (k : ℕ) (h : view Fact c true zs k) :
      zs.Pairwise (· < ·) ∧ k < zs.length := by
    have H := fact_shape h.1
    have hs := H.1.1
    rw [List.pairwise_map] at hs
    exact ⟨hs,by simpa using H.1.2.2⟩
  obtain ⟨r,ord,pinned,keep⟩ := DiagramLanguage.reflect_shaped_diagram
    (view Fact e true) (view Fact c true) f val shaped
  let Q0 : Point e := ⟨q,qu.le.trans ue⟩
  have e0 : val 0 = f.fn Q0 := Subtype.ext (fixed Q0 qu).symm
  have p0 := pinned 0 _ e0
  have p3 := pinned 3 a (show val 3 = f.fn a from rfl)
  have lo := ord 0 1 (show val 0 < val 1 from qu)
  have mid := ord 1 2 (show val 1 < val 2 from uw)
  have hi := ord 2 3 (show val 2 < val 3 from wv)
  have row := keep [1,2,3] 2 (show view Fact c true ([1,2,3].map val) 2 from live)
  refine ⟨(r 1).val,(r 2).val,?_ ,mid,?_ ,?_⟩
  · rw [p0] at lo
    exact lo
  · rw [p3] at hi
    exact hi
  · have out := row.1
    change Fact [(r 1).val,(r 2).val,(r 3).val] 2 at out
    rwa [p3] at out

theorem singleton_head_gap {x y z : Ordinal.{0}} (h : Fact [x,y,z] 2) :
    Gap x (ω ^ (ω : Ordinal)) := by
  obtain ⟨_,_,a,b,ae,be,ab,f,pins⟩ := (fact_iff_candidate (show
    ([x,y,z] : List Ordinal).getLast? = some z from rfl)).1 h
  have ea : x = a := Option.some.inj ae
  have eb : x = b := Option.some.inj be
  subst a
  subst b
  change Map Fact x z true at f
  have vcap : (f.fn ⟨x,show x ≤ x from le_rfl⟩).val = z := pins.cap
  have movement : x < (f.fn ⟨x,show x ≤ x from le_rfl⟩).val := vcap.symm ▸ ab
  exact all_gap (critical_deriv f le_rfl movement pins.fixed)

private abbrev SingleTopFormula : language.BoundedFormula Empty 1 :=
  (BoundedFormula.rel (Symbol.row 3 2) ![
    .var (.inr 1), .var (.inr 2), .var (.inr 0)]).ex.ex

private theorem holds_singleTop {c : Ordinal.{0}} (R : List (Point c) → ℕ → Prop)
    (z : Point c) :
    letI := structureOf R
    Holds SingleTopFormula (Empty.elim : Empty → Point c) z ↔
      ∃ x y, R [x,y,z] 2 := by
  letI := structureOf R
  unfold Holds
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro x
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro y
  rfl

private theorem singleton_top_gap {x y z : Ordinal.{0}} (h : Fact [x,y,z] 2) :
    Gap z (ω ^ (ω : Ordinal)) := by
  obtain ⟨_,_,a,b,ae,be,ab,f,pins⟩ := (fact_iff_candidate (show
    ([x,y,z] : List Ordinal).getLast? = some z from rfl)).1 h
  have ea : x = a := Option.some.inj ae
  have eb : x = b := Option.some.inj be
  subst a
  subst b
  change Map Fact x z true at f
  have vcap : (f.fn ⟨x,show x ≤ x from le_rfl⟩).val = z := pins.cap
  have movement : x < (f.fn ⟨x,show x ≤ x from le_rfl⟩).val := vcap.symm ▸ ab
  exact vcap ▸ critical_image_has_gap f le_rfl movement pins.fixed

private theorem gap_of_thick {c g : Ordinal.{0}} (R : List (Point c) → ℕ → Prop)
    (p : language.BoundedFormula Empty 1)
    (base : letI := structureOf R
      ∀ x, Holds p (Empty.elim : Empty → Point c) x → Gap x.val g)
    (n : ℕ) (x : Point c)
    (fact : letI := structureOf R
      Holds ((thick Symbol.lt)^[n] p) (Empty.elim : Empty → Point c) x) :
    Gap x.val (g * ω ^ (n : Ordinal)) := by
  letI := structureOf R
  induction n generalizing x with
  | zero => simpa using base x fact
  | succ n ih =>
    have ff : Holds (thick Symbol.lt ((thick Symbol.lt)^[n] p))
        (Empty.elim : Empty → Point c) x := by
      simpa only [Function.iterate_succ_apply'] using fact
    have H := (holds_thick Symbol.lt ((thick Symbol.lt)^[n] p)
      (Empty.elim : Empty → Point c) x).1 ff
    rw [Nat.cast_succ,opow_add_one,← mul_assoc]
    apply gap_mul_omega
    intro q qx
    obtain ⟨y,qy,yx,pre⟩ := H.2 ⟨q,qx.le.trans x.prop⟩ qx
    exact ⟨y.val,qy,yx,ih y pre⟩

private theorem singleTop_iff_below {c z : Ordinal.{0}} (zc : z < c) :
    letI := structureOf (view Fact c true)
    Holds SingleTopFormula (Empty.elim : Empty → Point c) ⟨z,zc.le⟩ ↔
      ∃ x y, Fact [x,y,z] 2 := by
  letI := structureOf (view Fact c true)
  rw [holds_singleTop]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨x.val,y.val,h.1⟩
  · rintro ⟨x,y,h⟩
    have sorted := (fact_shape h).1.1
    have xz : x < z := (List.pairwise_cons.mp sorted).1 z (by simp)
    have yz : y < z := (List.pairwise_cons.mp sorted.of_cons).1 z (by simp)
    let X : Point c := ⟨x,(xz.trans zc).le⟩
    let Y : Point c := ⟨y,(yz.trans zc).le⟩
    refine ⟨X,Y,h,Or.inl ?_⟩
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [xz.trans zc,yz.trans zc,zc]

private theorem singleTop_derivatives_agree {e c z : Ordinal.{0}} (ze : z < e) (zc : z < c)
    (n : ℕ) :
    @Holds language Empty (Point c) (structureOf (view Fact c true))
      ((thick Symbol.lt)^[n] SingleTopFormula) Empty.elim ⟨z,zc.le⟩ ↔
    @Holds language Empty (Point e) (structureOf (view Fact e true))
      ((thick Symbol.lt)^[n] SingleTopFormula) Empty.elim ⟨z,ze.le⟩ := by
  induction n generalizing z with
  | zero => exact (singleTop_iff_below zc).trans (singleTop_iff_below ze).symm
  | succ n ih =>
    letI := structureOf (view Fact c true)
    letI := structureOf (view Fact e true)
    rw [Function.iterate_succ_apply', holds_thick, holds_thick, ih ze zc]
    apply and_congr_right
    intro _
    constructor
    · intro hc q (hq : q.val < z)
      obtain ⟨y,qy,yz,hy⟩ := hc ⟨q.val,hq.le.trans zc.le⟩ hq
      have yz' : y.val < z := yz
      let y' : Point e := ⟨y.val,yz'.le.trans ze.le⟩
      exact ⟨y',qy,yz,(ih (yz'.trans ze) (yz'.trans zc)).1 hy⟩
    · intro he q (hq : q.val < z)
      obtain ⟨y,qy,yz,hy⟩ := he ⟨q.val,hq.le.trans ze.le⟩ hq
      have yz' : y.val < z := yz
      let y' : Point c := ⟨y.val,yz'.le.trans zc.le⟩
      exact ⟨y',qy,yz,(ih (yz'.trans ze) (yz'.trans zc)).2 hy⟩

private theorem gap_of_singleTop_derivatives {c : Ordinal.{0}} (b : Point c)
    (H : letI := structureOf (view Fact c true)
      ∀ n, Holds ((thick Symbol.lt)^[n] SingleTopFormula)
        (Empty.elim : Empty → Point c) b) :
    Gap b.val (ω ^ ((ω : Ordinal)+ω)) := by
  letI := structureOf (view Fact c true)
  let R := view Fact c true
  have base (x : Point c) (hx : Holds SingleTopFormula (Empty.elim : Empty → Point c) x) :
      Gap x.val (ω ^ (ω : Ordinal)) := by
    obtain ⟨y,z,rel⟩ := (holds_singleTop R x).1 hx
    exact singleton_top_gap rel.1
  intro q qu
  letI : Nonempty (Set.Iio (ω : Ordinal.{0})) := ⟨⟨0,omega0_pos⟩⟩
  rw [opow_add]
  nth_rw 2 [opow_limit omega0_ne_zero isSuccLimit_omega0]
  rw [Ordinal.mul_iSup,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro i
  obtain ⟨n,en⟩ := lt_omega0.mp i.prop
  rw [en]
  exact gap_of_thick R SingleTopFormula base n b (H n) q qu

/-- The earlier one-source facts are first-order visible. Repeating
the finite-type argument with that nontrivial unary test, rather than
with truth, gives a stronger absolute lower bound on overlap heads. -/
theorem interior_strong_gaps {e c u : Ordinal.{0}}
    (f : Map Fact e c true) (ue : u ≤ e)
    (move : u < (f.fn ⟨u,ue⟩).val)
    (interior : u < e) (room : (f.fn ⟨u,ue⟩).val < c)
    (fixed : ∀ x : Point e, x.val < u → (f.fn x).val = x.val) :
    Gap u (ω ^ ((ω : Ordinal)+ω)) ∧ Gap (f.fn ⟨u,ue⟩).val (ω ^ ((ω : Ordinal)+ω)) := by
  letI E := structureOf (view Fact e true)
  letI C := structureOf (view Fact c true)
  let a : Point e := ⟨u,ue⟩
  let b : Point c := ⟨u,(move.trans room).le⟩
  have uc : u < c := move.trans room
  let R := view Fact c true
  have single : Holds SingleTopFormula (Empty.elim : Empty → Point c) b := by
    have pos := positive_first_move f ue move
    obtain ⟨x,y,_,xy,yu,xyu⟩ := earlier_singletons_of_visible_image f ue move room fixed 0 pos
    let X : Point c := ⟨x,(xy.trans yu).le.trans b.prop⟩
    let Y : Point c := ⟨y,yu.le.trans b.prop⟩
    apply (holds_singleTop R b).2
    refine ⟨X,Y,xyu,Or.inl ?_⟩
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    exacts [xy.trans (yu.trans uc),yu.trans uc,uc]
  have he : f ∘ (Empty.elim : Empty → Point e) = (Empty.elim : Empty → Point c) :=
    funext (fun x => nomatch x)
  have H := @all_derivatives language (Point e) (Point c) Empty E C f
    Symbol.lt SingleTopFormula Empty.elim a b move
    (by
      intro x (hx : x.val < u)
      change (f.fn x).val < u
      rwa [fixed x hx])
    (by
      intro q (hq : q.val < u)
      let q0 : Point e := ⟨q.val,hq.le.trans ue⟩
      exact ⟨q0,Subtype.ext (fixed q0 hq)⟩)
    (he.symm ▸ single)
  refine ⟨gap_of_singleTop_derivatives b (fun n => he ▸ H n),
    gap_of_singleTop_derivatives (f.fn a) ?_⟩
  intro n
  let p : language.BoundedFormula Empty 1 := (thick Symbol.lt)^[n] SingleTopFormula
  have src : @Holds language Empty (Point e) E p Empty.elim a :=
    (singleTop_derivatives_agree interior uc n).1 (he ▸ H n)
  have out := (@ElementaryEmbedding.map_boundedFormula language _ _ E C f _ _
    p Empty.elim (fun _ => a)).2 src
  rw [he] at out
  exact out

/-- A visible first image forces a strictly stronger *left* gap than
mere movement by ω^ω. Its head is a limit of heads with ω^ω gaps. -/
theorem visible_image_head_gap {e c u : Ordinal.{0}}
    (f : Map Fact e c true) (ue : u ≤ e)
    (move : u < (f.fn ⟨u,ue⟩).val)
    (room : (f.fn ⟨u,ue⟩).val < c)
    (fixed : ∀ x : Point e, x.val < u → (f.fn x).val = x.val) :
    Gap u (ω ^ ((ω : Ordinal)+1)) := by
  rw [opow_add_one]
  apply gap_mul_omega
  intro q hq
  obtain ⟨x,y,less,xy,yu,his⟩ := earlier_singletons_of_visible_image f ue move room fixed q hq
  exact ⟨x,less,xy.trans yu,singleton_head_gap his⟩

/-- A suitable odd fact needs the stronger head gap and the full
ω^ω displacement to its middle pin. These conditions do not
follow from disjoint-tail even facts. -/
theorem suitable_gap {a b : Ordinal.{0}} {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (sz : xs.length = 2*l+1) (l2 : 2 ≤ l)
    (first : xs.head? = some a) (middle : xs[l]? = some b) :
    0 < a ∧ Gap a (ω ^ ((ω : Ordinal)+ω)) ∧ a + ω ^ ((ω : Ordinal)+ω) ≤ b := by
  obtain ⟨c,cap⟩ : ∃ c, xs.getLast? = some c := by
    cases e : xs.getLast? with
    | some c => exact ⟨c,rfl⟩
    | none => simp [List.getLast?_eq_none_iff.mp e] at sz
  obtain ⟨⟨sorted,positive,fit⟩,_,u,e,hd,cut,ec,f,pin⟩ :=
    (fact_iff_candidate cap).1 fact
  have ua : u = a := Option.some.inj (hd.symm.trans first)
  have il : xs.length-1-l = l := by omega
  rw [il] at cut
  have eb : e = b := Option.some.inj (cut.symm.trans middle)
  subst u
  subst e
  have af : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have i0 : 0 < xs.length := (List.getElem?_eq_some_iff.mp af).1
  have a0 : xs[0] = a := (List.getElem?_eq_some_iff.mp af).2
  have bl : xs[l] = b := (List.getElem?_eq_some_iff.mp middle).2
  have ab : a < b := by
    rw [← a0,← bl]
    exact List.pairwise_iff_getElem.mp sorted 0 l i0 fit positive
  have image := pin.row 0 ⟨a,ab.le⟩ b af (by simpa using middle)
  have high : (l != 1) = true := bne_iff_ne.mpr (by omega)
  revert f pin image
  rw [high]
  intro f pin image
  have gaps := interior_strong_gaps f ab.le (image.symm ▸ ab)
    ab (image.symm ▸ ec) pin.fixed
  exact ⟨positive_first_move f ab.le (image.symm ▸ ab),gaps.1,(image ▸ gaps.2) a ab⟩

/-- A translated tail that actually overlaps the source needs a
displacement at least ω^(ω+ω), even if both caps are the same ordinal. -/
theorem translated_overlap_requires_long_displacement {u v τ ξ : Ordinal.{0}}
    (f : Map Fact (u+τ) (v+τ) true) (gap : v = u+ξ)
    (pos : 0 < ξ) (room : ξ < τ)
    (fixed : ∀ x : Point (u+τ), x.val < u → (f.fn x).val = x.val)
    (first : ∀ h : u ≤ u+τ, (f.fn ⟨u,h⟩).val = v) :
    ω ^ ((ω : Ordinal)+ω) ≤ ξ := by
  have ue : u ≤ u+τ := le_self_add
  have mv : u < v := by rw [gap]; simpa using (isNormal_add_right u).strictMono pos
  have ov : v ≤ u+τ := gap ▸ (isNormal_add_right u).monotone room.le
  have tv : v < v+τ := by simpa using (isNormal_add_right v).strictMono (pos.trans room)
  have G := (interior_strong_gaps f ue ((first ue).symm ▸ mv)
    (mv.trans_le ov) ((first ue).symm ▸ tv) fixed).2
  have bound : u + ω ^ ((ω : Ordinal)+ω) ≤ u+ξ := gap ▸ ((first ue ▸ G) u mv)
  exact (isNormal_add_right u).strictMono.le_iff_le.mp bound

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.critical_image_gap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.no_short_overlap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.short_translated_tail_disjoint
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.earlier_singletons_of_visible_image
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.visible_image_head_gap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.suitable_gap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.interior_strong_gaps
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.translated_overlap_requires_long_displacement

import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullReach

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCharts
open Ordinal Order
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_refl)
open DotWilkenHeight (rel2_refl)
open RelativeKappaWallRecurrence
open HeightStopsTerminalCaps (nextEps lt_nextEps)
open NativeMuFirstLevel (belowNextRelative)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullArithmetic
open DotWilkenBridgeEpsilonHullWalls DotWilkenBridgeEpsilonHullReach DotWilkenBridgeRelativeWallAdd

noncomputable section
set_option maxHeartbeats 1200000

theorem linked_point_of_support {a b k x : O} (A : (ω:O)^a=a) (B : (ω:O)^b=b)
    (K : k≤b) (H : ∃ t : Code, Fits a k t ∧ atBase a t=x) :
    ∃ z, Linked a b b x z := by
  obtain ⟨t,T,X⟩ := H
  exact ⟨atBase b t,t,fits_weaken K T,X,rfl⟩

theorem linked_lt_next {a b k x y : O} (S : Setup a b k) (L : Linked a b k x y) :
    x<nextEps a ∧ y<nextEps b := by
  obtain ⟨t,T,rfl,rfl⟩ := L
  exact ⟨below_next S.KA T,below_next S.KB (moves S.A S.B S.k0 S.KA S.KB T)⟩

theorem linked_le {a b k x x' y y' : O} (S : Setup a b k)
    (X : Linked a b k x x') (Y : Linked a b k y y') : x≤y ↔ x'≤y' := by
  rw [←not_lt,←not_lt,linked_compare S Y X]

/-- Joint marked heredity: for each actual relative row-one test
there is a fixed lower support bound. All lower epsilon donors above
that bound give the same verdict, with no bound on the ordinal depth
of the input chart other than the next epsilon itself. -/
theorem row_one_support {a : O} (A : (ω:O)^a=a) :
    ∀ x y : O, x≤y → y<nextEps a →
      ∃ m<a, ∀ b : O, (ω:O)^b=b → m≤b → b≤a →
        ∀ x' y', Linked a b b x x' → Linked a b b y y' → (rel1 a x y ↔ rel1 b x' y') := by
  suffices H : ∀ y x : O, x≤y → y<nextEps a →
      ∃ m<a, ∀ b : O, (ω:O)^b=b → m≤b → b≤a →
        ∀ x' y', Linked a b b x x' → Linked a b b y y' → (rel1 a x y ↔ rel1 b x' y') by
    intro x y
    exact H y x
  intro y
  induction y using WellFoundedLT.induction with
  | ind y IH =>
    intro x XY Y
    have a0 : 0<a := by rw [←A]; exact opow_pos _ omega0_pos
    obtain ⟨i,I,UX,XW⟩ := initial_root A (XY.trans_lt Y)
    let u := relKappa a i
    let w := relativeWallIndex a i
    let d := x-u
    let e := y-u
    have UY : u≤y := UX.trans XY
    have DX : u+d=x := Ordinal.add_sub_cancel_of_le UX
    have EY : u+e=y := Ordinal.add_sub_cancel_of_le UY
    have dY : d<nextEps a := (Ordinal.sub_le_self _ _).trans_lt (XY.trans_lt Y)
    have eY : e<nextEps a := (Ordinal.sub_le_self _ _).trans_lt Y
    have de : d≤e := Ordinal.sub_le.2 (XY.trans_eq EY.symm)
    have F : ∃ n<a, (u<x ∧ y≤w) →
        ∀ b : O, (ω:O)^b=b → n≤b → b≤a →
          ∀ d' e', Linked a b b d d' → Linked a b b e e' → (rel1 a d e ↔ rel1 b d' e') := by
      by_cases T : u<x ∧ y≤w
      · obtain ⟨n,N,H⟩ := IH e (within_initial_offset_decreases A I T.1 XY T.2) d de eY
        exact ⟨n,N,fun _=>H⟩
      · exact ⟨0,a0,fun h=>False.elim (T h)⟩
    obtain ⟨n,N,F⟩ := F
    obtain ⟨k,_,K,C⟩ := bounded_support_for_finite_set A {i,d,e}
      (by intro z hz; rcases (by simpa using hz : z=i ∨ z=d ∨ z=e) with rfl|rfl|rfl
          · exact I
          · exact dY
          · exact eY)
    refine ⟨max n k,max_lt N K,?_⟩
    intro b B Mb Ba x' y' LX LY
    let S : Setup a b b := ⟨A,B,B,Ba,le_rfl⟩
    have Kb := (le_max_right n k).trans Mb
    have Nb := (le_max_left n k).trans Mb
    obtain ⟨j,J⟩ := linked_point_of_support A B Kb (C i (by simp))
    obtain ⟨d',D⟩ := linked_point_of_support A B Kb (C d (by simp))
    obtain ⟨e',E⟩ := linked_point_of_support A B Kb (C e (by simp))
    have LR := linked_kappa S J
    have LW := linked_wall S J
    let u' := relKappa b j
    let w' := relativeWallIndex b j
    have X' : u'+d'=x' := (linked_eq S (linked_add S LR D) LX).1 DX
    have Y' : u'+e'=y' := (linked_eq S (linked_add S LR E) LY).1 EY
    have D' : d'=x'-u' := by rw [←X',Ordinal.add_sub_cancel]
    have E' : e'=y'-u' := by rw [←Y',Ordinal.add_sub_cancel]
    have Ju : u'≤x' := (linked_le S LR LX).1 UX
    have Jw : x'≤w' := (linked_le S LX LW).1 XW
    have Jxy : x'≤y' := (linked_le S LX LY).1 XY
    have Jlt := (linked_lt_next S J).2
    have Wcmp : y≤w ↔ y'≤w' := linked_le S LY LW
    have Rcmp : x=u ↔ x'=u' := linked_eq S LX LR
    rw [initial_reach_iff A I UX XW XY,initial_reach_iff B Jlt Ju Jw Jxy]
    change (y≤w ∧ (x=u ∨ rel1 a d e)) ↔ (y'≤w' ∧ (x'=u' ∨ rel1 b (x'-u') (y'-u')))
    rw [←D',←E',←Wcmp,←Rcmp]
    constructor
    · rintro ⟨H,L|L⟩
      · exact ⟨H,Or.inl L⟩
      · by_cases G : x=u
        · exact ⟨H,Or.inl G⟩
        · exact ⟨H,Or.inr ((F ⟨UX.lt_of_ne (Ne.symm G),H⟩ b B Nb Ba d' e' D E).1 L)⟩
    · rintro ⟨H,L|L⟩
      · exact ⟨H,Or.inl L⟩
      · by_cases G : x=u
        · exact ⟨H,Or.inl G⟩
        · exact ⟨H,Or.inr ((F ⟨UX.lt_of_ne (Ne.symm G),H⟩ b B Nb Ba d' e' D E).2 L)⟩

theorem linked_row_two {a b k x x' y y' : O} (S : Setup a b k)
    (X : Linked a b k x x') (Y : Linked a b k y y') :
    rel2 a x y ↔ rel2 b x' y' := by
  have P := linked_eq S X Y
  have hA : rel2 a x y ↔ x=y := by
    refine ⟨fun E=>?_ ,fun E=>E ▸ rel2_refl a x⟩
    have L := rel2_le E
    refine L.eq_or_lt.resolve_right ?_
    exact fun h=>((linked_lt_next S X).1).not_ge ((belowNextRelative S.A).no_pair_below _ _ h E)
  have hB : rel2 b x' y' ↔ x'=y' := by
    refine ⟨fun E=>?_ ,fun E=>E ▸ rel2_refl b x'⟩
    have L := rel2_le E
    refine L.eq_or_lt.resolve_right ?_
    exact fun h=>((linked_lt_next S X).2).not_ge ((belowNextRelative S.B).no_pair_below _ _ h E)
  exact hA.trans (P.trans hB.symm)

#print axioms row_one_support
#print axioms linked_row_two
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCharts

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCharts
open Ordinal Order
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le)
open HeightStopsTerminalCaps (nextEps)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullArithmetic
noncomputable section

theorem all_row_one_support {a x y : O} (A : (ω:O)^a=a) (Y : y<nextEps a) :
    ∃ m<a, ∀ b : O, (ω:O)^b=b → m≤b → b≤a →
      ∀ x' y', Linked a b b x x' → Linked a b b y y' → (rel1 a x y ↔ rel1 b x' y') := by
  rcases le_or_gt x y with L|L
  · exact row_one_support A _ _ L Y
  · have a0 : 0<a := by rw [←A]; exact opow_pos _ omega0_pos
    refine ⟨0,a0,?_⟩
    intro b B _ Ba x' y' X Y
    exact iff_of_false (fun h=>L.not_ge (rel1_le h)) (fun h=>
      ((linked_compare ⟨A,B,B,Ba,le_rfl⟩ Y X).1 L).not_ge (rel1_le h))

structure FiniteSignedChart (a b : O) (F : Finset O) (f : O→O) : Prop where
  inside : ∀ x∈F,f x<nextEps b
  moves_mark : a∈F → f a=b
  order : ∀ x∈F,∀ y∈F, x<y ↔ f x<f y
  first : ∀ x∈F,∀ y∈F, rel1 a x y ↔ rel1 b (f x) (f y)
  second : ∀ x∈F,∀ y∈F, rel2 a x y ↔ rel2 b (f x) (f y)
  fixes : ∀ x∈F, x<b → f x=x

/-- Every finite signed diagram strictly below the first relative
epsilon has exact copies at *every* sufficiently high lower epsilon.
The support bound is uniform over all pairs in the requested chart. -/
theorem finite_signed_chart {a : O} (A : (ω:O)^a=a) (F : Finset O)
    (H : ∀ x∈F,x<nextEps a) :
    ∃ m<a, ∀ b : O, (ω:O)^b=b → m≤b → b≤a → ∃ f, FiniteSignedChart a b F f := by
  classical
  obtain ⟨k,_,Ka,C⟩ := bounded_support_for_finite_set A F H
  suffices D : ∃ m<a, k≤m ∧ ∀ x∈F,∀ y∈F, ∀ b : O, (ω:O)^b=b → m≤b → b≤a →
      ∀ x' y', Linked a b b x x' → Linked a b b y y' → (rel1 a x y ↔ rel1 b x' y') by
    obtain ⟨m,M,KM,Q⟩ := D
    refine ⟨m,M,?_⟩
    intro b B Mb Ba
    let S : Setup a b b := ⟨A,B,B,Ba,le_rfl⟩
    have ExistsCode (x : O) (hx : x∈F) : ∃ z, Linked a b b x z :=
      linked_point_of_support A B (KM.trans Mb) (C x hx)
    let f : O→O := fun x=>if hx : x∈F then (ExistsCode x hx).choose else 0
    have G (x : O) (hx : x∈F) : Linked a b b x (f x) := by
      simp only [f,dif_pos hx]
      exact (ExistsCode x hx).choose_spec
    refine ⟨f,⟨fun x hx=>(linked_lt_next S (G x hx)).2,?_ ,
      fun x hx y hy=>linked_compare S (G x hx) (G y hy),
      fun x hx y hy=>Q x hx y hy b B Mb Ba _ _ (G x hx) (G y hy),
      fun x hx y hy=>linked_row_two S (G x hx) (G y hy),?_⟩⟩
    · intro ha
      exact (linked_eq S (G a ha) linked_mark).1 rfl
    · intro x hx xb
      exact (linked_eq S (G x hx) (linked_const xb)).1 rfl
  let W : O × O → O := fun xy =>
    if h : xy.2∈F then (all_row_one_support A (x:=xy.1) (H xy.2 h)).choose else 0
  have Wa : ∀ xy∈F.product F,W xy<a := by
    intro xy hx
    have Y := (Finset.mem_product.1 hx).2
    simpa only [W,dif_pos Y] using (all_row_one_support A (x:=xy.1) (H xy.2 Y)).choose_spec.1
  let m := max k ((F.product F).sup W)
  have a0 : 0<a := by rw [←A]; exact opow_pos _ omega0_pos
  have M : m<a := max_lt Ka ((Finset.sup_lt_iff a0).2 Wa)
  refine ⟨m,M,le_max_left _ _,?_⟩
  intro x hx y hy b B Mb Ba x' y' X Y
  have Wm : W (x,y)≤m :=
    (Finset.le_sup (f:=W) (Finset.mem_product.2 ⟨hx,hy⟩)).trans (le_max_right _ _)
  change (if h : y∈F then (all_row_one_support A (x:=x) (H y h)).choose else 0)≤m at Wm
  rw [dif_pos hy] at Wm
  exact (all_row_one_support A (x:=x) (H y hy)).choose_spec.2 b B (Wm.trans Mb) Ba _ _ X Y

#print axioms finite_signed_chart
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCharts

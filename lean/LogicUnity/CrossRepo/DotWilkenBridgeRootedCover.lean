import LogicUnity.CrossRepo.DotWilkenBridgeNativeCover
import LogicUnity.CrossRepo.RnCoreConverse313
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy

namespace LogicUnity.CrossRepo.DotWilkenBridgeRootedCover
open Classical Ordinal OriginalProblems.Patterns
open Alexander313.Carlson (FirstCondition coreBound)
open RnCarlsonRecurrence (AddIndecomp addIndecomp_opow_omega)
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnCarlsonIncompressible RnKappaRecursion
open RnKappaIndex (Min1 laws)
open RnSerialCalibration (rows2_rows1)
open HeightStopsTerminalCaps (nextEps)
noncomputable section
set_option maxHeartbeats 1200000

def CoverInto (R : Rows) (Y : Finset O) (a : O) : Prop :=
  ∃ f : O → O, IsCovering R Y f ∧ ∀ y ∈ Y, f y<a

def Rooted (R : Rows) (Y : Finset O) : Prop :=
  ∃ r ∈ Y, ∀ y ∈ Y, R 1 r y

theorem cover_cut_from_unanchored {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (ab : a≤b) (bC : b<coreBound)
    (C : ∀ Y : Finset O, (∀ y ∈ Y, a≤y ∧ y<b) → CoverInto R Y a) :
    R 1 a b := by
  have H := laws hR
  have a1 := (admissible_epsilon E).1
  have ap := a1.pos
  have M : Min1 (R 1) a := K ▸ (kappaVal_spec hR aA).1
  have I : AddIndecomp a := E ▸ addIndecomp_opow_omega a
  apply ((RnCoreConverse313.clauses hR bC a).1).2
  refine ⟨ab,?_⟩
  intro Z Zb
  let X := Z.filter (·<a)
  let Y := Z.filter (a≤·)
  have Xb (x : O) (xX : x∈X) : x<a := (Finset.mem_filter.1 xX).2
  have Yb (y : O) (yY : y∈Y) : a≤y ∧ y<b := ⟨(Finset.mem_filter.1 yY).2,Zb _ (Finset.mem_filter.1 yY).1⟩
  obtain ⟨f,F,Fb⟩ := C Y Yb
  let d := if N : X.Nonempty then X.max' N else 0
  have da : d<a := by
    unfold d
    split_ifs with N
    · exact Xb _ (Finset.max'_mem X N)
    · exact ap
  have xd (x : O) (xX : x∈X) : x≤d := by
    unfold d
    split_ifs with N
    · exact Finset.le_max' X x xX
    · exact (N ⟨x,xX⟩).elim
  obtain ⟨g,G,Gb⟩ := lemma_6_1 hR a1 aA I (Y.image f) (by
    intro y hy; obtain ⟨x,xY,rfl⟩ := Finset.mem_image.1 hy
    rw [K]; exact Fb _ xY) d (K.symm ▸ da)
  have N := F.comp G.toCovering
  let t := fun z : O => if z<a then z else (g ∘ f) z
  have low (z : O) (za : z<a) : t z=z := if_pos za
  have high (z : O) (za : a≤z) : t z=(g ∘ f) z := if_neg za.not_gt
  have ybd (y : O) (yY : y∈Y) : d<t y ∧ t y<a := by
    rw [high y (Yb y yY).1,←K]
    exact Gb _ (Finset.mem_image_of_mem f yY)
  have parts (x : O) (xZ : x∈Z) : x∈X ∨ x∈Y := by
    exact (lt_or_ge x a).imp (fun l=>Finset.mem_filter.2 ⟨xZ,l⟩)
      (fun l=>Finset.mem_filter.2 ⟨xZ,l⟩)
  have origin (x y : O) (xX : x∈X) (yY : y∈Y) : x<y := (Xb x xX).trans_le (Yb y yY).1
  have no (x y : O) (xX : x∈X) (yY : y∈Y) : ¬ R 1 x y := by
    intro L
    exact M x (Xb x xX) (H.between L (Xb x xX).le (Yb y yY).1)
  refine ⟨t,?_,fun z _ za=>low z za,?_,?_,?_⟩
  · intro z zZ; rcases parts z zZ with zX|zY
    · rw [low z (Xb z zX)]; exact Xb z zX
    · exact (ybd z zY).2
  · intro x xZ y yZ xy
    rcases parts x xZ with xX|xY <;> rcases parts y yZ with yX|yY
    · simpa only [low x (Xb x xX),low y (Xb y yX)]
    · rw [low x (Xb x xX)]; exact (xd x xX).trans_lt (ybd y yY).1
    · exact (xy.not_gt (origin y x yX xY)).elim
    · simpa only [high x (Yb x xY).1,high y (Yb y yY).1] using N.1 x xY y yY xy
  · intro x xZ y yZ rr
    rcases parts x xZ with xX|xY <;> rcases parts y yZ with yX|yY
    · simpa only [low x (Xb x xX),low y (Xb y yX)]
    · exact (no x y xX yY rr).elim
    · exact ((origin y x yX xY).not_ge (H.le rr)).elim
    · simpa only [high x (Yb x xY).1,high y (Yb y yY).1] using N.2.1 x xY y yY rr
  · intro x xZ y yZ rr
    have r1 := rows2_rows1 hR rr
    rcases parts x xZ with xX|xY <;> rcases parts y yZ with yX|yY
    · simpa only [low x (Xb x xX),low y (Xb y yX)]
    · exact (no x y xX yY r1).elim
    · exact ((origin y x yX xY).not_ge (H.le r1)).elim
    · simpa only [high x (Yb x xY).1,high y (Yb y yY).1] using N.2.2 x xY y yY rr


/-- Order-separated positive diagrams with no crossing edge can
be copied into the same initial segment without either copy
using up the room required by the other. -/
theorem merge_disjoint_covers {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    {X Y : Finset O}
    (sep : ∀ x ∈ X, ∀ y ∈ Y, x<y ∧ ¬R 1 x y)
    (FX : CoverInto R X a) (FY : CoverInto R Y a) :
    CoverInto R (X ∪ Y) a := by
  obtain ⟨f,F,fb⟩ := FX
  obtain ⟨g,G,gb⟩ := FY
  let Q := X.image f
  let d := if N : Q.Nonempty then Q.max' N else 0
  have a1 := (admissible_epsilon E).1
  have da : d<a := by
    unfold d
    split_ifs with N
    · obtain ⟨x,xX,XE⟩ := Finset.mem_image.1 (Finset.max'_mem Q N)
      rw [←XE]; exact fb _ xX
    · exact a1.pos
  have fd (x : O) (xX : x∈X) : f x≤d := by
    unfold d
    have q : f x∈Q := Finset.mem_image_of_mem _ xX
    split_ifs with N
    · exact Finset.le_max' Q _ q
    · exact (N ⟨_,q⟩).elim
  obtain ⟨h,J,jb⟩ := lemma_6_1 hR a1 aA (E ▸ addIndecomp_opow_omega a)
    (Y.image g) (by intro y hy; obtain ⟨z,zY,rfl⟩ := Finset.mem_image.1 hy
                    rw [K]; exact gb _ zY) d (K.symm ▸ da)
  have T := G.comp J.toCovering
  let u : O → O := fun z=>if z∈X then f z else (h ∘ g) z
  have ux (x : O) (xX : x∈X) : u x=f x := if_pos xX
  have uy (y : O) (yY : y∈Y) : u y=(h ∘ g) y :=
    if_neg (fun yX=>(lt_irrefl _ (sep y yX y yY).1))
  have ub (y : O) (yY : y∈Y) : d<u y ∧ u y<a := by
    rw [uy y yY,←K]; exact jb _ (Finset.mem_image_of_mem g yY)
  refine ⟨u,⟨?_,?_,?_⟩,?_⟩
  · intro x xU y yU xy
    rcases Finset.mem_union.1 xU with xX|xY <;> rcases Finset.mem_union.1 yU with yX|yY
    · simpa only [ux x xX,ux y yX] using F.1 x xX y yX xy
    · rw [ux x xX]; exact (fd x xX).trans_lt (ub y yY).1
    · exact (xy.not_gt (sep y yX x xY).1).elim
    · simpa only [uy x xY,uy y yY] using T.1 x xY y yY xy
  · intro x xU y yU rr
    rcases Finset.mem_union.1 xU with xX|xY <;> rcases Finset.mem_union.1 yU with yX|yY
    · simpa only [ux x xX,ux y yX] using F.2.1 x xX y yX rr
    · exact ((sep x xX y yY).2 rr).elim
    · exact ((sep y yX x xY).1.not_ge ((laws hR).le rr)).elim
    · simpa only [uy x xY,uy y yY] using T.2.1 x xY y yY rr
  · intro x xU y yU rr
    have r := rows2_rows1 hR rr
    rcases Finset.mem_union.1 xU with xX|xY <;> rcases Finset.mem_union.1 yU with yX|yY
    · simpa only [ux x xX,ux y yX] using F.2.2 x xX y yX rr
    · exact ((sep x xX y yY).2 r).elim
    · exact ((sep y yX x xY).1.not_ge ((laws hR).le r)).elim
    · simpa only [uy x xY,uy y yY] using T.2.2 x xY y yY rr
  · intro z zU
    rcases Finset.mem_union.1 zU with zX|zY
    · rw [ux z zX]; exact fb z zX
    · exact (ub z zY).2

theorem cover_cut_of_rooted_diagrams {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (ab : a≤b) (bC : b<coreBound)
    (C : ∀ Y : Finset O, (∀ y ∈ Y, a≤y ∧ y<b) → Rooted R Y → CoverInto R Y a) :
    R 1 a b := by
  refine cover_cut_from_unanchored hR aA E K ab bC ?_
  intro Z
  induction n : Z.card using Nat.strong_induction_on generalizing Z with
  | h n IH =>
    intro zb
    by_cases N : Z.Nonempty
    · let r := Z.min' N
      let F := Z.filter (R 1 r)
      let G := Z.filter (fun x=>¬ R 1 r x)
      have H := laws hR
      have rZ : r∈Z := Finset.min'_mem Z N
      have rF : r∈F := Finset.mem_filter.2 ⟨rZ,H.refl r⟩
      have GB (x : O) (hx : x∈G) : x∈Z ∧ ¬R 1 r x := Finset.mem_filter.1 hx
      have FB (x : O) (hx : x∈F) : x∈Z ∧ R 1 r x := Finset.mem_filter.1 hx
      have sep (x : O) (xF : x∈F) (y : O) (yG : y∈G) : x<y ∧ ¬R 1 x y := by
        refine ⟨?_,fun rr=>(GB y yG).2 (H.trans (FB x xF).2 rr)⟩
        by_contra! L
        exact (GB y yG).2 (H.between (FB x xF).2 (Finset.min'_le Z y (GB y yG).1) L)
      have sG : G ⊂ Z := Finset.ssubset_iff_subset_ne.2
        ⟨fun x hx=>(GB x hx).1, fun e=>(GB r (e.symm ▸ rZ)).2 (FB r rF).2⟩
      have cG := (Finset.card_lt_card sG).trans_eq n
      have CG := IH G.card cG G rfl (fun x hx=>zb x (GB x hx).1)
      have CF := C F (fun x hx=>zb x (FB x hx).1) ⟨r,rF,fun x hx=>(FB x hx).2⟩
      have union : F∪G=Z := Finset.filter_union_filter_not_eq _ _
      rw [←union]
      exact merge_disjoint_covers hR aA E K sep CF CG
    · have z := Finset.not_nonempty_iff_eq_empty.1 N
      subst Z
      exact ⟨id,isCovering_id R _,fun _ h=>by simp at h⟩

theorem row_one_iff_rooted_diagram_transfer {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (ab : a≤b) (bC : b<coreBound) :
    R 1 a b ↔ ∀ Y : Finset O, (∀ y ∈ Y, a≤y ∧ y<b) →
      Rooted R Y → CoverInto R Y a := by
  refine ⟨?_,cover_cut_of_rooted_diagrams hR aA E K ab bC⟩
  intro r Y Yb _
  obtain ⟨f,F,Fb,_⟩ := covering_lt_of_rowOne hR r (fun y hy=>(Yb y hy).2)
  exact ⟨f,F,Fb⟩


/-- Any failure of the relation has an actual incompressible
rooted witness entirely in the test interval. Minimality of
its top matters: minimizing individual component indices
alone would not justify leaving the image in this interval. -/
theorem not_row_one_iff_rooted_incompressible {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (ab : a≤b) (bC : b<coreBound) :
    ¬ R 1 a b ↔ ∃ Y : Finset O, (∀ y ∈ Y, a≤y ∧ y<b) ∧ Rooted R Y ∧
      IsIncompressible R Y := by
  rw [row_one_iff_rooted_diagram_transfer hR aA E K ab bC]
  constructor
  · intro N
    push Not at N
    obtain ⟨Y,Yb,⟨r,rY,rr⟩,bad⟩ := N
    obtain ⟨f,F⟩ := lemma_6_5 hR Y
    let J := Y.image f
    have root : Rooted R J := by
      refine ⟨f r,Finset.mem_image_of_mem _ rY,?_⟩
      intro z zJ
      obtain ⟨y,yY,rfl⟩ := Finset.mem_image.1 zJ
      exact F.1.2.1 r rY y yY (rr _ yY)
    have nY : Y.Nonempty := ⟨r,rY⟩
    let t := Y.max' nY
    have tY : t∈Y := Finset.max'_mem Y nY
    have ft : f t<b :=
      ((incompressibleCovering_max_eq_lhVal hR nY F).2.2 id (isCovering_id R Y)).trans_lt (Yb _ tY).2
    have G : a≤f t := by
      by_contra! Z
      exact bad ⟨f,F.1,fun y yY=>
        ((F.1.le_iff yY tY).2 (Finset.le_max' Y _ yY)).trans_lt Z⟩
    have rf : a≤f r := by
      by_contra! Z
      have M : Min1 (R 1) a := K ▸ (kappaVal_spec hR aA).1
      exact M _ Z ((laws hR).between (F.1.2.1 _ rY _ tY (rr _ tY)) Z.le G)
    refine ⟨J,?_,root,F.range_incompressible⟩
    intro z zJ
    obtain ⟨y,yY,rfl⟩ := Finset.mem_image.1 zJ
    exact ⟨rf.trans ((laws hR).le (F.1.2.1 _ rY _ yY (rr _ yY))),
      ((F.1.le_iff yY tY).2 (Finset.le_max' Y _ yY)).trans_lt ft⟩
  · rintro ⟨Y,Yb,⟨r,rY,rr⟩,I⟩ F
    obtain ⟨g,G,Gb⟩ := F Y Yb ⟨r,rY,rr⟩
    have nY : Y.Nonempty := ⟨r,rY⟩
    let t := Y.max' nY
    have tY : t∈Y := Finset.max'_mem Y nY
    have L := (incompressibleCovering_max_eq_lhVal hR nY I).2.2 g G
    exact (Gb _ tY).not_ge ((Yb _ tY).1.trans L)

/-- A κ-fixed epsilon's exact native wall is the least
maximum of a rooted incompressible diagram above that epsilon. -/
theorem native_wall_is_least_rooted_obstruction {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) :
    IsLeast {t : O | ∃ Y : Finset O, t∈Y ∧ (∀ y ∈ Y, a≤y ∧ y≤t) ∧
      Rooted R Y ∧ IsIncompressible R Y} (lhVal a) := by
  have W := (kappaVal_spec hR aA).2.1
  have reach : R 1 a (lhVal a) := by
    have T : R 1 (kappaVal R a) (lhVal a) := W.1
    rwa [K] at T
  have aL := (laws hR).le reach
  have Wb : lhVal a+1<coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (lhVal_lt_coreBound aA)
  have N : ¬R 1 a (lhVal a+1) := by
    intro L
    exact (lt_add_one _).not_ge (W.2 (K.symm ▸ L))
  obtain ⟨Y,Yb,⟨r,rY,rr⟩,I⟩ :=
    (not_row_one_iff_rooted_incompressible hR aA E K (aL.trans le_self_add) Wb).1 N
  have lower {Y : Finset O} {t : O} (tY : t∈Y) (Yb : ∀ y ∈ Y, a≤y ∧ y≤t)
      (I : IsIncompressible R Y) : lhVal a≤t := by
    by_contra! Z
    have NY : Y.Nonempty := ⟨t,tY⟩
    have T : Y.max' NY=t := le_antisymm (Finset.max'_le _ _ _ (fun y hy=>(Yb y hy).2))
      (Finset.le_max' Y _ tY)
    obtain ⟨g,G,Gb,_⟩ := covering_lt_of_rowOne hR reach (fun y hy=>(Yb y hy).2.trans_lt Z)
    have H := (incompressibleCovering_max_eq_lhVal hR NY I).2.2 g G
    rw [T] at H
    exact (Gb _ tY).not_ge ((Yb _ tY).1.trans H)
  refine ⟨?_,?_⟩
  · let NY : Y.Nonempty := ⟨r,rY⟩
    let t := Y.max' NY
    have tY : t∈Y := Finset.max'_mem Y NY
    have J (y : O) (yY : y∈Y) : a≤y ∧ y≤t := ⟨(Yb y yY).1,Finset.le_max' Y _ yY⟩
    have T : t=lhVal a := (Order.lt_add_one_iff.1 (Yb _ tY).2).antisymm (lower tY J I)
    exact ⟨Y,T ▸ tY,fun y hy=>⟨(J y hy).1,(J y hy).2.trans_eq T⟩,⟨r,rY,rr⟩,I⟩
  · rintro t ⟨Y,tY,Yb,_,I⟩
    exact lower tY Yb I


/-- At the least obstruction the root can be pinned at the
base itself, with every point inside the native component. -/
theorem native_wall_has_base_rooted_obstruction {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) :
    ∃ Y : Finset O, a∈Y ∧ lhVal a∈Y ∧ IsIncompressible R Y ∧
      (∀ y ∈ Y, a≤y ∧ y≤lhVal a ∧ R 1 a y) := by
  obtain ⟨Y,Ly,Yb,_,I⟩ := (native_wall_is_least_rooted_obstruction hR aA E K).1
  let Z := insert a Y
  have Min : Min1 (R 1) a := K ▸ (kappaVal_spec hR aA).1
  have r : R 1 a (lhVal a) := by
    have T : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    rwa [K] at T
  have rZ : ∀ y ∈ Z, a≤y ∧ y≤lhVal a ∧ R 1 a y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl|hy
    · exact ⟨le_rfl,(Yb _ Ly).1,(laws hR).refl _⟩
    · exact ⟨(Yb y hy).1,(Yb y hy).2,(laws hR).between r (Yb y hy).1 (Yb y hy).2⟩
  have inc : IsIncompressible R Z := by
    refine ⟨isCovering_id R _,?_⟩
    intro g G z zZ
    have F := G.mono_set (Finset.subset_insert a Y)
    have NY : Y.Nonempty := ⟨_,Ly⟩
    have max : Y.max' NY=lhVal a :=
      le_antisymm (Finset.max'_le _ _ _ (fun y hy=>(Yb y hy).2)) (Finset.le_max' _ _ Ly)
    have survives := (incompressibleCovering_max_eq_lhVal hR NY I).2.2 g F
    rw [max] at survives
    rcases Finset.mem_insert.1 zZ with zz|zY
    · subst z
      have aa : a≤g a := by
        by_contra! Z
        exact Min _ Z ((laws hR).between (G.2.1 _ (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_of_mem Ly) r) Z.le ((Yb _ Ly).1.trans survives))
      have idx : kIndex a=a := by
        have J := kIndex_kappaVal hR aA
        rwa [K] at J
      change kIndex a≤kIndex (g a)
      rw [idx]
      by_contra! L
      have N := (lt_kappaVal_iff_kIndex_lt hR aA).2 L
      rw [K] at N
      exact N.not_ge aa
    · exact I.2 g F z zY
  exact ⟨Z,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem Ly,inc,rZ⟩

theorem row_one_iff_no_marked_obstruction {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) (ab : a≤b) :
    R 1 a b ↔ ¬∃ Y : Finset O, a∈Y ∧ IsIncompressible R Y ∧
      (∀ y ∈ Y, y<b ∧ R 1 a y) := by
  constructor
  · rintro r ⟨Y,aY,I,Yb⟩
    have NY : Y.Nonempty := ⟨a,aY⟩
    let t := Y.max' NY
    have tY : t∈Y := Finset.max'_mem Y NY
    obtain ⟨g,G,Gb,_⟩ := covering_lt_of_rowOne hR r (fun y hy=>(Yb y hy).1)
    exact (Gb _ tY).not_ge ((Finset.le_max' Y _ aY).trans
      ((incompressibleCovering_max_eq_lhVal hR NY I).2.2 g G))
  · intro no
    have W := (kappaVal_spec hR aA).2.1.1
    rw [K] at W
    by_contra! N
    have L : lhVal a<b := lt_of_not_ge (fun h=>
      N ((laws hR).between W ab h))
    obtain ⟨Y,aY,_,I,Yb⟩ := native_wall_has_base_rooted_obstruction hR aA E K
    exact no ⟨Y,aY,I,fun y hy=>⟨(Yb y hy).2.1.trans_lt L,(Yb y hy).2.2⟩⟩

#print axioms row_one_iff_rooted_diagram_transfer
#print axioms not_row_one_iff_rooted_incompressible
#print axioms native_wall_has_base_rooted_obstruction
#print axioms row_one_iff_no_marked_obstruction
end
end LogicUnity.CrossRepo.DotWilkenBridgeRootedCover

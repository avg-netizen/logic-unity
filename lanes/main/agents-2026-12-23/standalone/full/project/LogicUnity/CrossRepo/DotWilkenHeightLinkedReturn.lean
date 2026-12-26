-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightLinkedReturn; 156 of 171 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightBarGeometry
import LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred

/-! # DotWilkenHeightLinkedReturn

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`nu_reflects_to_earlier_block_linked`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_le rows_refl rows2_rows1)

open RnCarlson2016BasicLemmasDeferred (rows1_imp_rel1 rows2_imp_rel2Down)

private theorem native_second_trans {rows : Rows} (hR : presents (·≤2) false rows)
    {x y z : O} (a : rows 2 x y) (b : rows 2 y z) : rows 2 x z := by
  have p := (hR.2 2 (by decide) (by decide) x y).1 a
  have q := (hR.2 2 (by decide) (by decide) y z).1 b
  exact (hR.2 2 (by decide) (by decide) x z).2
    ⟨p.1.trans q.1,fun b hb n P hs u hu => (p.2 b hb n P hs u hu).trans
      (q.2 b hb n P hs u fun i hi=>(hu i hi).trans_le p.1)⟩

theorem nu_reflects_to_earlier_block_linked {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ t : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (proper : nuVal rows α ξ<t) (r : rows 2 (nuVal rows α ξ) t)
    (Y : Finset O) (base : nuVal rows α ξ∈Y)
    (byY : ∀ y∈Y,nuVal rows α ξ≤y ∧ y<t) :
    ∃ η, 0<η ∧ η<ξ ∧ ∃ h : O→O, IsCovering rows Y h ∧
      h (nuVal rows α ξ)=nuVal rows α η ∧ (∀ y∈Y,h y∈blockJBar rows α η) ∧
      ∀ y∈Y,rows 1 y t → rows 1 (h y) (nuVal rows α (η+1)) := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have hv := nuVal_mem_nuSet hR a1 aa ai ξμ
  have tJ := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).1 r
  have ξ1 : 1<ξ := by
    by_contra! le
    rcases le.lt_or_eq with lt|eq
    · have eq : ξ=0 := Order.lt_one_iff.mp lt
      have bd : t≤lh2 rows v := tJ.1.2
      have mx : lh2 rows v=v := by
        change lh2 rows (nuVal rows α ξ)=nuVal rows α ξ
        rw [eq,lh2_nuVal_zero hR a1 aa ai,nuVal_zero hR a1 aa ai]
      exact proper.not_ge (bd.trans_eq mx)
    · have mx : lh2 rows v=v := by
        change lh2 rows (nuVal rows α ξ)=nuVal rows α ξ
        rw [eq,show (1:O)=0+1 by simp]
        exact lh2_nuVal_succ_eq_self hR a1 aa ai (zero_lt_one.trans_le (eq ▸ ξμ))
      exact proper.not_ge (tJ.1.2.trans_eq mx)
  have low : nuVal rows α 1<v := (nuVal_lt_nuVal_iff hR a1 aa ai (ξ1.le.trans ξμ) ξμ).2 ξ1
  obtain ⟨f,⟨F,_⟩,sep,fb,linked⟩ := (rows2_imp_rel2Down hR r).2
    {nuVal rows α 1} Y (by simpa using low) byY
  have fcv := sep (nuVal rows α 1) (Finset.mem_singleton_self _) v base
  have fvl := fb v base
  have fvk : k∣f v := dvd_of_rowOne_dvd hR a1 aa ai hv.2.1
    (linked v base (rows2_rows1 hR r))
  have fComp : f v∈RnCarlsonRecurrence.CompI rows α :=
    ⟨(nuVal_mem_nuSet hR a1 aa ai (ξ1.le.trans ξμ)).1.1.trans fcv.le,fvl.le.trans hv.1.2⟩
  obtain ⟨η,ημ,hfJ⟩ := (mem_compI_iff_exists_blockJBar hR a1 aa ai).1 fComp
  have hη : η<ξ := (nuVal_lt_nuVal_iff hR a1 aa ai ημ ξμ).1 ((bar_left hfJ).trans_lt fvl)
  have hη0 : 0<η := pos_iff_ne_zero.mpr fun eq=>by
    subst η
    unfold blockJBar at hfJ
    rw [if_pos (zero_lt_one.trans (ξ1.trans_le ξμ))] at hfJ
    exact fcv.not_ge (by simpa using hfJ.2.le)
  let u := nuVal rows α η
  have u2 : rows 2 u (f v) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ημ).2 ⟨hfJ,fvk⟩
  let g : O→O := fun y=>if y=v then u else f y
  have gv : g v=u := if_pos rfl
  have ge : ∀ y, y≠v → g y=f y := fun _ h=>if_neg h
  have imY (y : O) (hy : y∈Y) := Finset.mem_union_right ({nuVal rows α 1}:Finset O) hy
  have gC : IsCovering rows Y g := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy lt
      have yn : y≠v := fun e=>lt.not_ge (e ▸ (byY x hx).1)
      rw [ge y yn]
      by_cases e : x=v
      · subst x
        rw [gv]
        exact (bar_left hfJ).trans_lt (F.1 _ (imY _ hx) _ (imY _ hy) lt)
      · rw [ge x e]
        exact F.1 _ (imY _ hx) _ (imY _ hy) lt
    · intro x hx y hy xy
      rcases (rows_le hR (by decide) xy).lt_or_eq with lt|rfl
      · have yn : y≠v := fun e=>lt.not_ge (e ▸ (byY x hx).1)
        rw [ge y yn]
        by_cases e : x=v
        · subst x
          rw [gv]
          exact (laws hR).trans (rows2_rows1 hR u2) (F.2.1 _ (imY _ hx) _ (imY _ hy) xy)
        · rw [ge x e]
          exact F.2.1 _ (imY _ hx) _ (imY _ hy) xy
      · exact rows_refl hR (by decide) (by decide) _
    · intro x hx y hy xy
      rcases (rows_le hR (by decide) xy).lt_or_eq with lt|rfl
      · have yn : y≠v := fun e=>lt.not_ge (e ▸ (byY x hx).1)
        rw [ge y yn]
        by_cases e : x=v
        · subst x
          rw [gv]
          exact native_second_trans hR u2 (F.2.2 _ (imY _ hx) _ (imY _ hy) xy)
        · rw [ge x e]
          exact F.2.2 _ (imY _ hx) _ (imY _ hy) xy
      · exact rows_refl hR (by decide) (by decide) _
  let U := nuVal rows α (η+1)
  have ηs : η+1≤ξ := Order.add_one_le_of_lt hη
  have ηsμ := ηs.trans ξμ
  have Uv : U≤v := (nuVal_le_nuVal_iff hR a1 aa ai ηsμ ξμ).2 ηs
  have uU : u<U := (nuVal_lt_nuVal_iff hR a1 aa ai ημ ηsμ).2 (lt_add_one _)
  have hU := nuVal_mem_nuSet hR a1 aa ai ηsμ
  have rr : rows 1 U v := (laws hR).between
    (isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai hU.1 hU.2.1 hU.2.2).1 Uv hv.1.2
  let Z := Y.image g
  have ub : u∈Z := gv ▸ Finset.mem_image_of_mem _ base
  have Zb (z : O) (hz : z∈Z) : z<v := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    by_cases e:y=v
    · rw [e,gv]
      exact uU.trans_le Uv
    · rw [ge y e]
      exact fb y hy
  let I := Z.filter (· < U)
  let J := Z.filter (U ≤ ·)
  have eqZ : I∪J=Z := by
    ext z
    simp only [I,J,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h=>h.elim And.left And.left,fun h=>(lt_or_ge z U).imp (And.intro h) (And.intro h)⟩
  obtain ⟨j,⟨Jc,Jx⟩,_,jb⟩ := (rows1_imp_rel1 hR rr).2 I J
    (fun z hz=>(Finset.mem_filter.mp hz).2)
    (fun z hz=>⟨(Finset.mem_filter.mp hz).2,Zb z (Finset.mem_filter.mp hz).1⟩)
  rw [eqZ] at Jc
  have j0 := Jx u (Finset.mem_filter.mpr ⟨ub,uU⟩)
  refine ⟨η,hη0,hη,j ∘ g,gC.comp Jc,by change j (g v)=u; rw [gv,j0],?_,?_⟩
  · intro y hy
    have theY := Finset.mem_image_of_mem g hy
    have lowP : u≤j (g y) := by
      have mono : StrictMonoOn j (↑Z:Set O) := Jc.1
      have gmono : StrictMonoOn g (↑Y:Set O) := gC.1
      have le : u≤g y := gv ▸ gmono.monotoneOn base hy (byY y hy).1
      have h := mono.monotoneOn ub theY le
      rwa [j0] at h
    have hiP : j (g y)<U := by
      rcases lt_or_ge (g y) U with l|r
      · rwa [Jx _ (Finset.mem_filter.mpr ⟨theY,l⟩)]
      · exact jb _ (Finset.mem_filter.mpr ⟨theY,r⟩)
    unfold blockJBar
    rw [if_pos (hη.trans_le ξμ)]
    exact ⟨lowP,hiP⟩
  · intro y hy yt
    by_cases yy : y=v
    · subst y
      change rows 1 (j (g v)) U
      rw [gv,j0]
      have uC := nuVal_mem_nuSet hR a1 aa ai ημ
      exact (laws hR).between (isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai uC.1 uC.2.1 uC.2.2).1 uU.le hU.1.2
    · have r₂ : rows 2 v y := R3FirstLaws.row_succ_respects hR zero_lt_one
        (by decide) (by decide) (byY y hy).1 r yt
      have f₂ := F.2.2 _ (imY _ base) _ (imY _ hy) r₂
      have temp := native_second_trans hR u2 f₂
      have b1 := linked y hy yt
      have dat := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ημ).1 temp
      have mlt : f y<U := by
        have h := dat.1
        unfold blockJBar at h
        rw [if_pos (hη.trans_le ξμ)] at h
        exact h.2
      have img : g y∈I := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy,(ge y yy).trans_lt mlt⟩
      change rows 1 (j (g y)) U
      rw [Jx _ img,ge y yy]
      exact (laws hR).between b1 mlt.le Uv

end LogicUnity.CrossRepo.DotWilkenHeight

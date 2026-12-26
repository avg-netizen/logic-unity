-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightNuUp; 109 of 125 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallLimitTag
import LogicUnity.CrossRepo.DotWilkenHeightPure
import LogicUnity.CrossRepo.RnCarlson2016BasicLemmas
import LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred
import LogicUnity.CrossRepo.RnCarlsonRow2Recurrence

/-! # DotWilkenHeightNuUp

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`nu_successor_up`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A Up admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnCarlson2016BasicLemmas (CofinalCovers SetCoversFixed)

open RnCarlson2016BasicLemmasDeferred (rows1_imp_rel1)

open RnCarlsonRecurrence (smallInterval_recurrence)

theorem nu_successor_up {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ<muVal rows α) :
    Up 1 (rows 1) (rows 2) (nuVal rows α ξ) (nuVal rows α (ξ+1)) := by
  classical
  let v := nuVal rows α ξ
  let V := nuVal rows α (ξ+1)
  let L := lh2 rows v
  let k := kappaVal rows α
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have hv := nuVal_mem_nuSet hR a1 aa ai ξμ.le
  have hV := nuVal_mem_nuSet hR a1 aa ai (Order.add_one_le_of_lt ξμ)
  have vV : v≤V := (nuVal_le_nuVal_iff hR a1 aa ai ξμ.le (Order.add_one_le_of_lt ξμ)).2 (lt_add_one _).le
  have r1V : rows 1 v V := (laws hR).between
    (isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai hv.1 hv.2.1 hv.2.2).1 vV hV.1.2
  have r1k : rows 1 k v := (laws hR).between (kappaVal_spec hR aa).2.1.1 hv.1.1 hv.1.2
  have Ve : V=L+k := nuVal_succ_eq_lh2_add_kappa hR a1 aa ai ξμ
  have Ld := (nuVal_le_lh2_le_lhVal hR a1 aa ai ξμ.le).2.2
  intro X Y xv yv _ _ xy C u uv
  have CO : CofinalCovers rows X Y v := by
    intro d dv
    obtain ⟨g,G,h⟩ := C d dv
    obtain ⟨m,e,fx⟩ := DotWilkenHeightPure.cover_one.1 G
    refine ⟨Y.image g,fun z hz=>by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact h _ hy,g,⟨⟨m,fun x hx y hy=>(e x hx y hy).1,fun x hx y hy=>(e x hx y hy).2⟩,fx⟩,rfl⟩
  have noout (x : O) (hx : x∈X) (y : O) (hy : y∈Y) : ¬ rows 2 x y := by
    intro h
    let T := {z : O | z<v ∧ rows 2 x z}
    have ne : T.Nonempty := ⟨y,yv y hy,h⟩
    have bd : BddAbove T := ⟨v,fun z hz=>hz.1.le⟩
    have eq : sSup T=v := by
      apply le_antisymm (csSup_le ne fun z hz=>hz.1.le)
      apply le_of_forall_lt
      intro d dv
      obtain ⟨Z,zB,f,⟨hf,fx⟩,im⟩ := CO d dv
      have fz : f y∈Z := im ▸ Finset.mem_image_of_mem _ hy
      have e := hf.2.2 _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_right _ hy) h
      rw [fx _ hx] at e
      exact ((zB _ fz).1.trans_le (le_csSup bd ⟨(zB _ fz).2,e⟩))
    have H := RnCarlson2016BasicLemmas.lemma_3_8_3 hR ne bd (fun _ hz=>hz.2)
    rw [eq] at H
    exact hv.2.2 _ (xv x hx) H
  let X' := X.filter fun x=>∃ y∈Y,rows 2 x y
  have X'0 : X'=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx=>by
    obtain ⟨xX,y,hy,r⟩ := Finset.mem_filter.mp hx
    exact noout x xX y hy r
  let w := max u (X.sup id)
  have wV : w<V := max_lt uv ((Finset.sup_lt_iff (kp.trans_le (hv.1.1.trans vV))).2
    (fun x hx=>(xv x hx).trans_le vV))
  let d := w-L
  have dk : d<k := by
    by_cases e : L≤w
    · exact (add_lt_add_iff_left L).1 ((Ordinal.add_sub_cancel_of_le e).trans_lt (wV.trans_eq Ve))
    · change w-L<k
      rw [Ordinal.sub_eq_zero_iff_le.2 (not_le.mp e).le]
      exact kp
  have baseCover : ∃ f : O→O, IsCovering rows Y f ∧ ∀ y∈Y,d<f y ∧ f y<k := by
    rcases hv.1.1.lt_or_eq with kv|kv
    · obtain ⟨Z,zB,g,⟨hg,_⟩,im⟩ := CO k kv
      obtain ⟨f,⟨fc,ff⟩,sep,fb⟩ := (rows1_imp_rel1 hR r1k).2 {d} Z
        (by simpa using dk) (fun z hz=>⟨(zB z hz).1.le,(zB z hz).2⟩)
      have gfc : IsCovering rows Y g := hg.mono_set fun _ hz=>Finset.mem_union_right _ hz
      have gfield : Y.image g⊆{d}∪Z := fun z hz=>Finset.mem_union_right _ (im ▸ hz)
      exact ⟨f ∘ g,gfc.comp (fc.mono_set gfield),fun y hy=>⟨sep d (Finset.mem_singleton_self _) _
        (im ▸ Finset.mem_image_of_mem _ hy),fb _ (im ▸ Finset.mem_image_of_mem _ hy)⟩⟩
    · obtain ⟨Z,zB,f,⟨fc,_⟩,im⟩ := CO d (dk.trans_eq kv)
      exact ⟨f,fc.mono_set (fun _ hz=>Finset.mem_union_right _ hz),fun y hy=>
        ⟨(zB _ (im ▸ Finset.mem_image_of_mem _ hy)).1,
          ((zB _ (im ▸ Finset.mem_image_of_mem _ hy)).2.trans_eq kv.symm)⟩⟩
  obtain ⟨f,F,fb⟩ := baseCover
  let g : O→O := fun y=>L+f y
  obtain ⟨q,eq'⟩ := Ld
  have eq : L=k*q := eq'
  have gCov : IsCovering rows Y g := by
    refine ⟨fun x hx y hy h=>(add_lt_add_iff_left _).2 (F.1 _ hx _ hy h),?_,?_⟩
    · intro x hx y hy h
      change rows 1 (L+f x) (L+f y)
      rw [eq]
      have q1 := F.2.1 _ hx _ hy h
      exact (smallInterval_recurrence hR a1 aa ai q _ _
        (zero_le.trans_lt (fb _ hx).1) ((laws hR).le q1) (fb _ hy).2.le).1.2 q1
    · intro x hx y hy h
      change rows 2 (L+f x) (L+f y)
      rw [eq]
      have q2 := F.2.2 _ hx _ hy h
      exact (smallInterval_recurrence hR a1 aa ai q _ _
        (zero_le.trans_lt (fb _ hx).1) ((laws hR).le (RnSerialCalibration.rows2_rows1 hR q2))
        (fb _ hy).2.le).2.2 q2
  let T := Y.image g
  have Tspan (z : O) (hz : z∈T) : w<z ∧ z<V := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    have e : w≤L+d := by
      rcases le_total L w with h|h
      · exact (Ordinal.add_sub_cancel_of_le h).ge
      · exact h.trans le_self_add
    exact ⟨e.trans_lt ((add_lt_add_iff_left _).2 (fb _ hy).1),
      ((add_lt_add_iff_left _).2 (fb _ hy).2).trans_eq Ve.symm⟩
  have xc : RnCarlson2016BasicLemmas.SetCoversFixed rows X' Y T := by
    rw [X'0]
    exact ⟨g,⟨by simpa using gCov,by simp⟩,rfl⟩
  obtain ⟨h,⟨hc,hx⟩,im⟩ := RnCarlson2016BasicLemmas.lemma_3_10 hR xy yv r1V
    (fun x hx z hz=>((Finset.le_sup (f:=id) hx).trans (le_max_right _ _)).trans_lt (Tspan z hz).1)
    (fun z hz=>(Tspan z hz).2) CO xc
  refine ⟨h,DotWilkenHeightPure.cover_one.2
    ⟨hc.1,fun x hx y hy=>⟨hc.2.1 x hx y hy,hc.2.2 x hx y hy⟩,hx⟩,?_⟩
  intro y hy
  have ht : h y∈T := im ▸ Finset.mem_image_of_mem _ hy
  exact ⟨(le_max_left _ _).trans_lt (Tspan _ ht).1,(Tspan _ ht).2⟩

end LogicUnity.CrossRepo.DotWilkenHeight
